/-
The one-dimensional graded vector spaces as a realisation of their group of degrees.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Canon.ModifiedTrace

/-!
# The one-dimensional graded vector spaces

Let `k` be a field and `G` an abelian group, with torsion or without.  In the symmetric ribbon
category of the finite-dimensional `G`-graded vector spaces over `k` the one-dimensional spaces
`line t`, one for each degree `t`, multiply as the degrees add, coherently
(`ComplementaryLemmas.GradedLines.nonempty_monoidal_line`); their double braidings and their twists are
identities and their dimension is `1`.

Tensoring with `line t` moves every simple object to one that is not isomorphic to it, for `t ≠ 0`
(`ComplementaryLemmas.GradedLines.eq_zero_of_tensor_iso`), and every object that is not zero if `t` has
infinite order (`ComplementaryLemmas.GradedLines.isOfFinAddOrder_of_tensor_iso`).  If `t` has finite order
it does not move every object: the sum of the lines over a finite group is isomorphic to its product
with each line (`ComplementaryLemmas.GradedLines.nonempty_tensor_iso_regular`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG groupCohomology

universe u v

namespace ComplementaryLemmas.GradedLines

variable (k : Type u) [Field k] (G : Type v) [CommGroup G]

/-- The associator scalars `1`. -/
abbrev assocOne : mulCocycles₃ G kˣ := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)

/-- The finite-dimensional `G`-graded vector spaces, with trivial associator and trivial braiding
scalars. -/
abbrev GVect : Type (max 1 v) := VecG k (assocOne k G)

variable {G}

/-- The one-dimensional space of degree `t`. -/
abbrev line (t : Additive G) : GVect k G := single k (assocOne k G) t.toMul

/-- The identity is a ribbon structure on the graded vector spaces. -/
theorem isRibbon_refl : IsRibbon (Iso.refl (𝟭 (GVect k G))) :=
  VecG.isRibbon_refl 1 fun _ _ => mul_one 1

/-- The double braidings are identities. -/
theorem braiding_braiding (X Y : GVect k G) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  double_braiding_eq_id 1 (fun _ _ => mul_one 1) X Y

/-- The lines have dimension `1`. -/
theorem ribbonDim_line (t : Additive G) :
    ribbonDim (Iso.refl (𝟭 (GVect k G))) (line k t) = 𝟙 (𝟙_ (GVect k G)) := by
  have h1 : twist (k := k) (1 : mulAbelianCocycles₃ G kˣ) = Iso.refl (𝟭 (GVect k G)) := by
    ext X
    exact (mono_refl_eq_id_iff _ _).2 fun _ => rfl
  rw [← h1, ribbonDim_twist]
  exact (congrArg (fun n : ℕ => (n : k) • 𝟙 (𝟙_ (GVect k G))) Fintype.card_punit).trans
    (by rw [Nat.cast_one, one_smul])

/-! ### The lines multiply as the degrees add -/

theorem degPreserving_refl {s t : Additive G} (h : s = t) :
    Obj.DegPreserving (line k s) (line k t) (Equiv.refl PUnit) :=
  fun _ => congrArg Additive.toMul h.symm

theorem degPreserving_add (s t : Additive G) :
    Obj.DegPreserving (line k s ⊗ line k t) (line k (s + t)) (Equiv.prodPUnit PUnit) :=
  fun _ => rfl

theorem degPreserving_zero :
    Obj.DegPreserving (𝟙_ (GVect k G)) (line k (0 : Additive G)) (Equiv.refl PUnit) :=
  fun _ => rfl

/-- An equality of degrees gives the monomial isomorphism with the entry `1`. -/
theorem eqToHom_line {s t : Additive G} (h : s = t) (h' : line k s = line k t) :
    eqToHom h' = mono (Equiv.refl PUnit) (degPreserving_refl k h) fun _ => 1 := by
  subst h
  exact id_eq_mono _

/-- The lines are the values of a monoidal functor on the group of degrees. -/
theorem nonempty_monoidal_line :
    Nonempty (Discrete.functor fun t : Additive G => line k t).Monoidal := by
  refine Discrete.nonempty_monoidal_functor (fun t : Additive G => line k t)
    (monoIso (Equiv.refl PUnit) (degPreserving_zero k) fun _ => 1)
    (fun s t => monoIso (Equiv.prodPUnit PUnit) (degPreserving_add k s t) fun _ => 1) ?_ ?_ ?_
  · intro s t u
    rw [eqToHom_line k (add_assoc s t u), associator_hom_eq, monoIso_hom, monoIso_hom, monoIso_hom,
      monoIso_hom, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun _ => by simp; rfl
  · intro s
    rw [eqToHom_line k (zero_add s), leftUnitor_hom_eq, monoIso_hom, monoIso_hom,
      mono_whiskerRight, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun _ => by simp; rfl
  · intro s
    rw [eqToHom_line k (add_zero s), rightUnitor_hom_eq, monoIso_hom, monoIso_hom,
      whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun _ => by simp; rfl

/-! ### Freeness -/

/-- Tensoring an object with one basis vector by `line t` changes its class, for `t ≠ 0`. -/
theorem eq_zero_of_tensor_iso_of_subsingleton {V : GVect k G} [Nonempty V.ι] [Subsingleton V.ι]
    {t : Additive G} (e : V ⊗ line k t ≅ V) : t = 0 := by
  obtain ⟨i⟩ := ‹Nonempty V.ι›
  by_contra ht
  have h0 : e.inv = 0 := by
    apply hom_ext
    rintro j ⟨l, p⟩
    refine mat_eq_zero e.inv fun h => ht ?_
    rw [Subsingleton.elim l j] at h
    exact (mul_eq_left (a := V.deg j) (b := t.toMul)).1 h.symm
  have h1 := congrFun (congrFun (congrArg mat e.inv_hom_id) i) i
  rw [h0, zero_comp, mat_zero, mat_id, Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

/-- Tensoring with `line t` moves each object whose endomorphisms are the scalars to one that is
not isomorphic to it, for `t ≠ 0`. -/
theorem eq_zero_of_tensor_iso {V : GVect k G} (hV : ModifiedTrace.IsSimple k V) {t : Additive G}
    (e : V ⊗ line k t ≅ V) : t = 0 := by
  have : Nonempty V.ι := nonempty_ι_of_not_isZero fun h => zero_ne_one (α := k) <|
    hV.1 (h.eq_of_src _ _)
  have : Subsingleton V.ι := by
    refine ⟨fun i j => by_contra fun hij => ?_⟩
    obtain ⟨a, ha⟩ := hV.2 (mono (Equiv.refl V.ι) (Obj.DegPreserving.refl V)
      fun l => if l = i then 1 else 0)
    have h (l : V.ι) : a = if l = i then 1 else 0 := by
      have h1 := congrFun (congrFun (congrArg mat ha) l) l
      rw [mat_mono_apply, Equiv.refl_apply, if_pos rfl] at h1
      rw [← h1, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact zero_ne_one (((if_neg (Ne.symm hij)).symm.trans (h j).symm).trans
      ((h i).trans (if_pos rfl)))
  exact eq_zero_of_tensor_iso_of_subsingleton k e

/-- Tensoring with `line t` moves each object that is not zero to one that is not isomorphic to it,
if `t` has infinite order. -/
theorem isOfFinAddOrder_of_tensor_iso {V : GVect k G} (hV : ¬IsZero V) {t : Additive G}
    (e : V ⊗ line k t ≅ V) : IsOfFinAddOrder t := by
  obtain ⟨i⟩ := nonempty_ι_of_not_isZero hV
  -- the degrees of `V` are permuted
  have step (l : V.ι) : ∃ j, V.deg j = V.deg l * t.toMul := by
    by_contra! hl
    have h1 := congrFun (congrFun (congrArg mat e.hom_inv_id) (l, ⟨⟩)) (l, ⟨⟩)
    rw [mat_comp_apply, Finset.sum_eq_zero fun j _ => by rw [mat_eq_zero e.inv (hl j), mul_zero],
      mat_id, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  choose p hp using step
  have hiter (m : ℕ) : V.deg (p^[m] i) = V.deg i * t.toMul ^ m := by
    induction m with
    | zero => rw [Function.iterate_zero_apply, pow_zero, mul_one]
    | succ m ih => rw [Function.iterate_succ_apply', hp, ih, pow_succ, mul_assoc]
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1
    (not_injective_infinite_finite fun m : ℕ => p^[m] i)
  by_contra ht
  refine hne (injective_nsmul_iff_not_isOfFinAddOrder.2 ht (Additive.toMul.injective ?_))
  exact mul_left_cancel ((hiter a).symm.trans ((congrArg V.deg hab).trans (hiter b)))

/-- The sum of all lines over a finite group is isomorphic to its product with each line. -/
theorem nonempty_tensor_iso_regular {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    (t : Additive H) :
    Nonempty (Obj.of k (assocOne k H) H id ⊗ line k t ≅ Obj.of k (assocOne k H) H id) :=
  ⟨monoIso ((Equiv.prodPUnit H).trans (Equiv.mulRight t.toMul)) (fun _ => rfl) fun _ => 1⟩

end ComplementaryLemmas.GradedLines
