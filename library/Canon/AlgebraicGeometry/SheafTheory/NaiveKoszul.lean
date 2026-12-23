import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Modules over a polynomial algebra and over its Koszul dual

Let `S = k[x]` with `x` in cohomological degree `2` and `Λ = k[y]` with `y` in cohomological degree
`-1`, so `y² = 0`, both with zero differential.  The field `k` has the resolution `S ⊕ S ε → k` by
free `S`-modules, with `dε = x`, and `Λ` acts on it by `y ε = 1`.  So the derived tensor product of
an `S`-module `M` with `k` is the `Λ`-module `M ⊕ M ε`.

Degrees are homological, as for all differential graded modules of the library: `x` has degree `-2`
and `y` has degree `1`.

## Main definitions

All names are in `ComplementaryLemmas.KoszulLine`.

* `polynomialAlgebra k`, `exteriorAlgebra k`: the algebras `S` and `Λ`.
* `Derived A`: the derived category of the differential graded modules over `A`.
* `tensorAug k`: the functor `- ⊗_S k` from the derived category of `S` to that of `Λ`.
* `augmentationModule`: the field `k` as a module over an augmented algebra.
-/

universe u

open CategoryTheory DerivedGeometry TrivSqZeroExt

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable (k : Type u) [Field k]

/-- The elements `c₀ + c₁ y` of degree `n`, where `y` has degree `1`. -/
def exteriorDegree (n : ℤ) : Submodule k (DualNumber k) where
  carrier := {z | (n ≠ 0 → z.fst = 0) ∧ (n ≠ 1 → z.snd = 0)}
  add_mem' h h' := ⟨fun hn => by simp [h.1 hn, h'.1 hn], fun hn => by simp [h.2 hn, h'.2 hn]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c z h := ⟨fun hn => by simp [h.1 hn], fun hn => by simp [h.2 hn]⟩

/-- The parts of degrees `0` and `1` of an element. -/
def exteriorParts : DualNumber k →+ DirectSum ℤ fun n => exteriorDegree k n :=
  (DirectSum.of (fun n => exteriorDegree k n) 0).comp (AddMonoidHom.mk' (fun z =>
      ⟨inl z.fst, fun h => (h rfl).elim, fun _ => rfl⟩) fun _ _ => Subtype.ext (inl_add k _ _)) +
    (DirectSum.of (fun n => exteriorDegree k n) 1).comp (AddMonoidHom.mk' (fun z =>
      ⟨inr z.snd, fun _ => rfl, fun h => (h rfl).elim⟩) fun _ _ => Subtype.ext (inr_add k _ _))

theorem exteriorParts_coe (n : ℤ) (z : exteriorDegree k n) :
    exteriorParts k z = DirectSum.of (fun n => exteriorDegree k n) n z := by
  have h₀ : n ≠ 0 → (AddMonoidHom.mk' (fun z : DualNumber k =>
      (⟨inl z.fst, fun h => (h rfl).elim, fun _ => rfl⟩ : exteriorDegree k 0))
        fun _ _ => Subtype.ext (inl_add k _ _)) z = 0 := fun h =>
    Subtype.ext (congrArg inl (z.2.1 h))
  have h₁ : n ≠ 1 → (AddMonoidHom.mk' (fun z : DualNumber k =>
      (⟨inr z.snd, fun _ => rfl, fun h => (h rfl).elim⟩ : exteriorDegree k 1))
        fun _ _ => Subtype.ext (inr_add k _ _)) z = 0 := fun h =>
    Subtype.ext (congrArg inr (z.2.2 h))
  rw [exteriorParts, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h₁ zero_ne_one, map_zero, add_zero]
    exact congrArg _ (Subtype.ext (TrivSqZeroExt.ext rfl (z.2.2 zero_ne_one).symm))
  · rw [h₀ hn, map_zero, zero_add]
    rcases eq_or_ne n 1 with rfl | hn'
    · exact congrArg _ (Subtype.ext (TrivSqZeroExt.ext (z.2.1 hn).symm rfl))
    · rw [h₁ hn', map_zero, show z = 0 from
        Subtype.ext (TrivSqZeroExt.ext (z.2.1 hn) (z.2.2 hn')), map_zero]

instance : GradedAlgebra (exteriorDegree k) where
  one_mem := ⟨fun h => (h rfl).elim, fun _ => rfl⟩
  mul_mem m n z w hz hw := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases ne_or_eq m 0 with hm | rfl
      · simp [hz.1 hm]
      · simp [hw.1 (by simpa using h)]
    · rcases ne_or_eq m 0 with hm | rfl
      · rcases ne_or_eq n 0 with hn | rfl
        · simp [hz.1 hm, hw.1 hn]
        · simp [hz.1 hm, hz.2 (by simpa using h)]
      · simp [hz.2 zero_ne_one, hw.2 (by simpa using h)]
  toDecomposition := .ofAddHom _ (exteriorParts k)
    (AddMonoidHom.ext fun z => by
      rw [AddMonoidHom.comp_apply, exteriorParts, AddMonoidHom.add_apply, map_add]
      exact (congrArg₂ (· + ·) (DirectSum.coeAddMonoidHom_of _ _ _)
        (DirectSum.coeAddMonoidHom_of _ _ _)).trans (inl_fst_add_inr_snd_eq z))
    (DirectSum.addHom_ext fun n z => (congrArg _ (DirectSum.coeAddMonoidHom_of _ _ _)).trans
      (exteriorParts_coe k n z))


/-- The exterior algebra `Λ = k[y]`, `y² = 0`, on a generator `y` of homological degree `1`, with
zero differential.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §A.1.4.
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
def exteriorAlgebra : DGAlgCat.{u} k where
  carrier := DualNumber k
  deg := exteriorDegree k
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

/-- The polynomial algebra `S^♮ = k[x]` on a generator `x` of cohomological degree `2`, that is of
homological degree `-2`, with zero differential.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §A.1.3.
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
def polynomialAlgebra : DGAlgCat.{u} k where
  carrier := AddMonoidAlgebra k ℕ
  deg := AddMonoidAlgebra.gradeBy k
    ((AddMonoidHom.mulLeft (-2 : ℤ)).comp (Nat.castAddMonoidHom ℤ) : ℕ →+ ℤ)
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

/-- The generator `x` of `S^♮`. -/
def x : (polynomialAlgebra k).carrier := AddMonoidAlgebra.single 1 1

theorem x_mem : x k ∈ (polynomialAlgebra k).deg (-2) := AddMonoidAlgebra.single_mem_gradeBy _ _ _

/-- The action of `k[y]` on `V ⊕ V` with `y (a, b) = (b, 0)`. -/
abbrev pairModule (V : Type u) [AddCommGroup V] [Module k V] : Module (DualNumber k) (V × V) where
  smul z p := (z.fst • p.1 + z.snd • p.2, z.fst • p.2)
  one_smul p := Prod.ext ((congrArg₂ (· + ·) (one_smul k _) (zero_smul k _)).trans (add_zero _))
    (one_smul k _)
  mul_smul z w p := Prod.ext (by
    change (z.fst * w.fst) • p.1 + (z * w).snd • p.2 =
      z.fst • (w.fst • p.1 + w.snd • p.2) + z.snd • w.fst • p.2
    rw [DualNumber.snd_mul]
    module) (mul_smul z.fst w.fst p.2)
  smul_zero z := Prod.ext ((congrArg₂ (· + ·) (smul_zero _) (smul_zero _)).trans (add_zero _))
    (smul_zero _)
  smul_add z p q := Prod.ext (by
    change z.fst • (p.1 + q.1) + z.snd • (p.2 + q.2) =
      z.fst • p.1 + z.snd • p.2 + (z.fst • q.1 + z.snd • q.2)
    module) (smul_add _ _ _)
  add_smul z w p := Prod.ext (by
    change (z.fst + w.fst) • p.1 + (z.snd + w.snd) • p.2 =
      z.fst • p.1 + z.snd • p.2 + (w.fst • p.1 + w.snd • p.2)
    module) (add_smul z.fst w.fst p.2)
  zero_smul p := Prod.ext ((congrArg₂ (· + ·) (zero_smul k _) (zero_smul k _)).trans (add_zero _))
    (zero_smul k _)

section Module

variable {k} (M : DGModule (polynomialAlgebra k))

theorem x_smul_mem {n : ℤ} {m : M.carrier} (hm : m ∈ M.deg (n + 1)) :
    x k • m ∈ M.deg (n - 1) := by
  have h := M.smul_mem (x_mem k) hm
  rwa [show -2 + (n + 1) = n - 1 by ring] at h

theorem d_x_smul (m : M.carrier) : M.d (x k • m) = x k • M.d m := by
  rw [M.d_smul m (x_mem k), show (polynomialAlgebra k).d (x k) = 0 from rfl, zero_smul, zero_add,
    show ((-2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul]

/-- The scalars act on a differential graded module through the algebra. -/
abbrev scalarModule {A : DGAlgCat.{u} k} (N : DGModule A) : Module k N.carrier :=
  Module.compHom N.carrier (algebraMap k A.carrier)

theorem isInternal_pairs :
    DirectSum.IsInternal fun n => (M.deg n).prod (M.deg (n + 1)) := by
  let D := fun n => (M.deg n).prod (M.deg (n + 1))
  have key (y : DirectSum ℤ fun n => D n) (n : ℤ) : ((M.component n).prodMap (M.component (n + 1)))
      (DirectSum.coeAddMonoidHom D y) = y n := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz, DirectSum.add_apply, AddSubgroup.coe_add]
    | of m y =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne m n with rfl | h
      · rw [DirectSum.of_eq_same]
        exact Prod.ext (M.component_of_mem y.2.1) (M.component_of_mem y.2.2)
      · rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
        exact Prod.ext (M.component_of_mem_ne y.2.1 h)
          (M.component_of_mem_ne y.2.2 fun e => h (add_right_cancel e))
  have h (p : M.carrier × M.carrier) : p ∈ (DirectSum.coeAddMonoidHom D).range := by
    rw [← Prod.fst_add_snd p]
    refine add_mem (M.induction_on (C := fun a => (a, 0) ∈ (DirectSum.coeAddMonoidHom D).range) p.1
      (zero_mem _) (fun n a ha => ?_) fun a b ha hb => ?_) (M.induction_on
        (C := fun b => (0, b) ∈ (DirectSum.coeAddMonoidHom D).range) p.2 (zero_mem _)
        (fun n b hb => ?_) fun a b ha hb => ?_)
    · exact ⟨_, DirectSum.coeAddMonoidHom_of D n (⟨(a, 0), ha, zero_mem _⟩ : D n)⟩
    · simpa using add_mem ha hb
    · exact ⟨_, DirectSum.coeAddMonoidHom_of D (n - 1) (⟨(0, b), zero_mem _, by
        rwa [sub_add_cancel]⟩ : D (n - 1))⟩
    · simpa using add_mem ha hb
  exact ⟨(injective_iff_map_eq_zero _).2 fun y hy => DFinsupp.ext fun n => Subtype.ext (by
    rw [← key, hy, map_zero]; rfl), h⟩

theorem scalar_smul_mem {A : DGAlgCat.{u} k} (N : DGModule A) (c : k) {n : ℤ} {y : N.carrier}
    (hy : y ∈ N.deg n) : algebraMap k A.carrier c • y ∈ N.deg n := by
  have h := N.smul_mem (SetLike.algebraMap_mem_graded A.deg c) hy
  rwa [zero_add] at h

theorem d_scalar_smul (c : k) (m : M.carrier) :
    M.d (algebraMap k (polynomialAlgebra k).carrier c • m) =
      algebraMap k (polynomialAlgebra k).carrier c • M.d m := by
  rw [M.d_smul m (SetLike.algebraMap_mem_graded (polynomialAlgebra k).deg c),
    show (polynomialAlgebra k).d _ = 0 from rfl, zero_smul, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul]

/-- The `Λ`-module `M ⊗_S k = M ⊕ ε M`, for the resolution `S ⊕ ε S` of `k` by free `S`-modules. The
element `ε` has degree `-1`, `d (a + ε b) = d a + x b - ε d b` and `y (a + ε b) = b`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.1).
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
def tensorObj : DGModule (exteriorAlgebra k) where
  carrier := M.carrier × M.carrier
  module := letI := scalarModule M; pairModule k M.carrier
  deg n := (M.deg n).prod (M.deg (n + 1))
  isInternal := isInternal_pairs M
  smul_mem {m n z p} hz hp := by
    let _ := scalarModule M
    have h (c : k) {n : ℤ} {y : M.carrier} (hy : y ∈ M.deg n) : c • y ∈ M.deg n :=
      scalar_smul_mem M c hy
    refine ⟨add_mem ?_ ?_, ?_⟩
    · rcases ne_or_eq m 0 with hm | rfl
      · rw [show (z : DualNumber k).fst = 0 from hz.1 hm, zero_smul]
        exact zero_mem _
      · rw [zero_add]
        exact h _ hp.1
    · rcases ne_or_eq m 1 with hm | rfl
      · rw [show (z : DualNumber k).snd = 0 from hz.2 hm, zero_smul]
        exact zero_mem _
      · rw [add_comm]
        exact h _ hp.2
    · rcases ne_or_eq m 0 with hm | rfl
      · change (z : DualNumber k).fst • p.2 ∈ M.deg _
        rw [show (z : DualNumber k).fst = 0 from hz.1 hm, zero_smul]
        exact zero_mem _
      · rw [zero_add]
        exact h _ hp.2
  d := AddMonoidHom.mk' (fun p => (M.d p.1 + x k • p.2, -M.d p.2)) fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, neg_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  d_mem {n p} hp := ⟨add_mem (M.d_mem hp.1) (x_smul_mem M hp.2), by
    have := M.d_mem hp.2
    rw [add_sub_right_comm] at this
    exact (M.deg _).neg_mem this⟩
  d_d p := Prod.ext (by simp [M.d_d, d_x_smul]) (by simp [M.d_d])
  d_smul {m z} p hz := by
    let _ := scalarModule M
    let _ := pairModule k M.carrier
    have hd (c : k) (y : M.carrier) : M.d (c • y) = c • M.d y := d_scalar_smul M c y
    have hx (c : k) (y : M.carrier) : x k • c • y = c • x k • y := by
      change x k • algebraMap k (polynomialAlgebra k).carrier c • y =
        algebraMap k (polynomialAlgebra k).carrier c • x k • y
      rw [smul_smul, smul_smul, Algebra.commutes]
    obtain ⟨z, rfl⟩ : ∃ w : DualNumber k, w = z := ⟨z, rfl⟩
    change _ = (0 : DualNumber k) • p + (m.negOnePow : ℤ) •
      (z • ((M.d p.1 + x k • p.2, -M.d p.2) : M.carrier × M.carrier))
    rw [zero_smul, zero_add]
    refine Prod.ext ?_ ?_
    · change M.d ((z : DualNumber k).fst • p.1 + (z : DualNumber k).snd • p.2) +
        x k • (z : DualNumber k).fst • p.2 = (m.negOnePow : ℤ) •
          ((z : DualNumber k).fst • (M.d p.1 + x k • p.2) + (z : DualNumber k).snd • -M.d p.2)
      rw [map_add, hd, hd, hx, smul_add]
      rcases ne_or_eq m 0 with hm | rfl
      · rw [show (z : DualNumber k).fst = 0 from hz.1 hm]
        rcases ne_or_eq m 1 with hm' | rfl
        · simp [show (z : DualNumber k).snd = 0 from hz.2 hm']
        · simp
      · simp [show (z : DualNumber k).snd = 0 from hz.2 zero_ne_one]
    · change -M.d ((z : DualNumber k).fst • p.2) =
        (m.negOnePow : ℤ) • ((z : DualNumber k).fst • -M.d p.2)
      rw [hd]
      rcases ne_or_eq m 0 with hm | rfl
      · simp [show (z : DualNumber k).fst = 0 from hz.1 hm]
      · simp

/-- The functor `M ↦ M ⊕ ε M` from differential graded `S`-modules to those over `Λ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.1).
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
def tensorFunctor : DGModule (polynomialAlgebra k) ⥤ DGModule (exteriorAlgebra k) where
  obj := tensorObj
  map {M N} f :=
    { toLinearMap :=
        { toFun := Prod.map f.toLinearMap f.toLinearMap
          map_add' p q := Prod.ext (map_add _ _ _) (map_add _ _ _)
          map_smul' z p := Prod.ext ((map_add f.toLinearMap _ _).trans
            (congrArg₂ (· + ·) (map_smul f.toLinearMap _ _) (map_smul f.toLinearMap _ _)))
            (map_smul f.toLinearMap _ _) }
      map_mem h := ⟨f.map_mem h.1, f.map_mem h.2⟩
      map_d p := Prod.ext (by
        change f.toLinearMap (M.d p.1 + x k • p.2) =
          N.d (f.toLinearMap p.1) + x k • f.toLinearMap p.2
        rw [map_add, f.map_d, map_smul]) (by
        change f.toLinearMap (-M.d p.2) = -N.d (f.toLinearMap p.2)
        rw [map_neg, f.map_d]) }

theorem x_smul_mem_self {n : ℤ} {m : M.carrier} (hm : m ∈ M.deg (n + 1 + 1)) :
    x k • m ∈ M.deg n := by
  have h := x_smul_mem M hm
  rwa [add_sub_cancel_right] at h

/-- The functor `M ↦ M ⊕ ε M` preserves quasi-isomorphisms. -/
theorem quasiIsomorphisms_tensorFunctor_map {M N : DGModule (polynomialAlgebra k)} {f : M ⟶ N}
    (hf : DGModule.quasiIsomorphisms _ f) :
    DGModule.quasiIsomorphisms _ (tensorFunctor.map f) := by
  set φ := f.toLinearMap
  have hx (m : M.carrier) : φ (x k • m) = x k • φ m := map_smul φ _ _
  have hd (m : M.carrier) : φ (M.d m) = N.d (φ m) := f.map_d m
  intro n
  constructor
  · rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, h⟩
    obtain ⟨h₁, h₂⟩ : N.d a' + x k • b' = 0 ∧ -N.d b' = 0 := Prod.ext_iff.1 h
    obtain ⟨b, ⟨hb, hb₀⟩, c, hc, hbc⟩ := (hf (n + 1)).1 b' ⟨hb', neg_eq_zero.1 h₂⟩
    have hw : x k • c - a' ∈ N.deg n := (N.deg n).sub_mem (x_smul_mem_self N hc) ha'
    have hw' : N.d (x k • c - a') = φ (x k • b) := by
      rw [map_sub, d_x_smul, hbc, hx, smul_sub, sub_sub, add_comm (x k • b'), h₁, sub_zero]
    obtain ⟨e, he, hbe⟩ := (hf (n - 1)).2 (x k • b)
      ⟨x_smul_mem M hb, (d_x_smul M b).trans (by rw [show M.d b = 0 from hb₀, smul_zero])⟩
      ⟨_, by rwa [sub_add_cancel], hw'⟩
    rw [sub_add_cancel] at he
    obtain ⟨r, ⟨hr, hr₀⟩, s, hs, hrs⟩ := (hf n).1 (x k • c - a' - φ e)
      ⟨(N.deg n).sub_mem hw (f.map_mem he), by
        show N.d _ = 0
        rw [map_sub, hw', ← hd, hbe, sub_self]⟩
    refine ⟨(-e - r, b), ⟨⟨(M.deg n).sub_mem ((M.deg n).neg_mem he) hr, hb⟩, Prod.ext ?_ ?_⟩,
      (-s, -c), ⟨(N.deg _).neg_mem hs, (N.deg _).neg_mem hc⟩, Prod.ext ?_ ?_⟩
    · show M.d (-e - r) + x k • b = 0
      rw [map_sub, map_neg, hbe, show M.d r = 0 from hr₀, sub_zero, neg_add_cancel]
    · show -M.d b = 0
      rw [show M.d b = 0 from hb₀, neg_zero]
    · show N.d (-s) + x k • -c = φ (-e - r) - a'
      rw [map_neg, hrs, map_sub, map_neg, smul_neg]
      abel
    · show -N.d (-c) = φ b - b'
      rw [map_neg, neg_neg, hbc]
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, h⟩ ⟨⟨u', v'⟩, ⟨hu', hv'⟩, h'⟩
    obtain ⟨h₁, h₂⟩ : M.d a + x k • b = 0 ∧ -M.d b = 0 := Prod.ext_iff.1 h
    obtain ⟨h₁', h₂'⟩ : N.d u' + x k • v' = φ a ∧ -N.d v' = φ b := Prod.ext_iff.1 h'
    obtain ⟨w, hw, hwb⟩ := (hf (n + 1)).2 b ⟨hb, neg_eq_zero.1 h₂⟩
      ⟨-v', (N.deg _).neg_mem hv', by rw [map_neg, h₂']⟩
    obtain ⟨w₀, ⟨hw₀, hw₀'⟩, t, ht, htw⟩ := (hf (n + 1 + 1)).1 (φ w + v')
      ⟨(N.deg _).add_mem (f.map_mem hw) hv', by
        show N.d _ = 0
        rw [map_add, ← hd, hwb, ← h₂', neg_add_cancel]⟩
    obtain ⟨u, hu, hua⟩ := (hf n).2 (a - x k • (w₀ - w)) 
      ⟨(M.deg n).sub_mem ha (x_smul_mem_self M ((M.deg _).sub_mem hw₀ hw)), by
        show M.d _ = 0
        rw [map_sub, d_x_smul, map_sub, show M.d w₀ = 0 from hw₀', zero_sub, hwb, smul_neg,
          sub_neg_eq_add, h₁]⟩
      ⟨u' - x k • t, (N.deg _).sub_mem hu' (x_smul_mem_self N ht), by
        rw [map_sub, d_x_smul, htw, map_sub, hx, map_sub, ← h₁', smul_sub, smul_sub, smul_add]
        abel⟩
    refine ⟨(u, w₀ - w), ⟨hu, (M.deg _).sub_mem hw₀ hw⟩, Prod.ext ?_ ?_⟩
    · show M.d u + x k • (w₀ - w) = a
      rw [hua, sub_add_cancel]
    · show -M.d (w₀ - w) = b
      rw [map_sub, show M.d w₀ = 0 from hw₀', zero_sub, neg_neg, hwb]

end Module

/-- The derived category of the differential graded modules over `A`. -/
abbrev Derived {k : Type u} [Field k] (A : DGAlgCat.{u} k) : Type _ :=
  (DGModule.quasiIsomorphisms A).Localization

/-- The functor `- ⊗_{S^♮} k`, from the derived category of `S^♮`-modules to that of `Λ`-modules.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.1).
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
def tensorAug : Derived (polynomialAlgebra k) ⥤ Derived (exteriorAlgebra k) :=
  Localization.Construction.lift (tensorFunctor ⋙ (DGModule.quasiIsomorphisms _).Q)
    fun _ _ _ hf => (DGModule.quasiIsomorphisms _).Q_inverts _
      (quasiIsomorphisms_tensorFunctor_map hf)

/-- The field `k` as a module over a differential graded algebra with an augmentation `ε`, in degree
zero. -/
def augmentationModule {k : Type u} [Field k] {A : DGAlgCat.{u} k} (ε : A.carrier →+* k)
    (hε : ∀ n ≠ 0, ∀ a ∈ A.deg n, ε a = 0) (hd : ∀ a, ε (A.d a) = 0) : DGModule A where
  carrier := k
  module := Module.compHom k ε
  deg := DGModule.zeroDeg k
  isInternal := DGModule.isInternal_zeroDeg k
  smul_mem {m n a c} ha hc := by
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne m 0 with rfl | hm
      · exact DGModule.mem_zeroDeg_zero k _
      · change ε a * c ∈ _
        rw [hε m hm a ha, zero_mul]
        exact zero_mem _
    · rw [DGModule.eq_zero_of_mem_zeroDeg k hn hc]
      change ε a * 0 ∈ _
      rw [mul_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul {m a} c _ := by
    change (0 : k) = ε (A.d a) * c + (m.negOnePow : ℤ) • (ε a * 0)
    rw [hd, zero_mul, mul_zero, smul_zero, add_zero]

/-- The field `k` as an `S^♮`-module, on which `x` acts by zero. -/
def augS : DGModule (polynomialAlgebra k) :=
  augmentationModule (AddMonoidAlgebra.lift k k ℕ (powersHom k 0)).toRingHom
    (fun n hn a ha => (AddMonoidAlgebra.lift_apply _ _).trans (Finset.sum_eq_zero fun i hi => by
      have h : -2 * (i : ℤ) = n := ha i hi
      have hi' : i ≠ 0 := by
        rintro rfl
        exact hn (h.symm.trans (by simp))
      exact (congrArg (a.coeff i • ·) (zero_pow hi')).trans (smul_zero _)))
    fun _ => map_zero _

/-- The field `k` as a `Λ`-module, on which `y` acts by zero. -/
def augΛ : DGModule (exteriorAlgebra k) :=
  augmentationModule (fstHom k k k).toRingHom (fun _ hn _ ha => ha.1 hn) fun _ => map_zero _

end ComplementaryLemmas.KoszulLine
