import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.Homotopy

/-!
# Maps out of a projective resolution into a complex with acyclic homology

Let `R` be a projective resolution of `X` and `C` a chain complex in degrees `≥ 0`.  If the groups
`Ext X (C.homology n) q` vanish for `q > 0`, the homotopy classes of maps `R.complex ⟶ C` are the
maps `X ⟶ C.opcycles 0`.

## Main results

* `CategoryTheory.ProjectiveResolution.exists_hom_of_acyclic`
* `CategoryTheory.ProjectiveResolution.nullHomotopic_of_acyclic`
-/

universe w v u

namespace CategoryTheory.ProjectiveResolution

open Limits Abelian

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {X : A}
  (R : ProjectiveResolution X) {C : ChainComplex A ℕ}

/-- A cocycle with values in an object without higher `Ext` is a coboundary. -/
theorem exists_d_comp_eq {Y : A} {p : ℕ} (hY : Subsingleton (Ext X Y (p + 1)))
    (f : R.complex.X (p + 1) ⟶ Y) (hf : R.complex.d (p + 2) (p + 1) ≫ f = 0) :
    ∃ g : R.complex.X p ⟶ Y, R.complex.d (p + 1) p ≫ g = f :=
  (R.extMk_eq_zero_iff f (p + 2) rfl hf p rfl).1 (Subsingleton.elim _ _)

omit [HasExt.{w} A] in
/-- A cycle whose homology class vanishes is a boundary. -/
theorem exists_comp_d_eq {P : A} [Projective P] {n : ℕ} (z : P ⟶ C.cycles n)
    (hz : z ≫ C.homologyπ n = 0) :
    ∃ t : P ⟶ C.X (n + 1), t ≫ C.d (n + 1) n = z ≫ C.iCycles n := by
  let S := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n) (C.toCycles_comp_homologyπ _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel (n + 1) n (by simp))
  exact ⟨hS.liftFromProjective z hz, by
    conv_rhs => rw [← hS.liftFromProjective_comp z hz, Category.assoc]
    exact congrArg (hS.liftFromProjective z hz ≫ ·) (C.toCycles_i (n + 1) n).symm⟩

/-- A map of degree `p + 1` whose restriction to the boundaries is a cycle differs, by a cycle
pulled back along the differential, from a map to boundaries. -/
theorem exists_add_comp_d_eq {p n : ℕ} (hH : Subsingleton (Ext X (C.homology n) (p + 1)))
    (g : R.complex.X (p + 1) ⟶ C.cycles n)
    (hg : R.complex.d (p + 2) (p + 1) ≫ g ≫ C.homologyπ n = 0) :
    ∃ (v : R.complex.X p ⟶ C.cycles n) (t : R.complex.X (p + 1) ⟶ C.X (n + 1)),
      g ≫ C.iCycles n = R.complex.d (p + 1) p ≫ v ≫ C.iCycles n + t ≫ C.d (n + 1) n := by
  obtain ⟨u, hu⟩ := R.exists_d_comp_eq hH _ hg
  have : Epi (C.homologyπ n) := inferInstance
  let v := Projective.factorThru u (C.homologyπ n)
  obtain ⟨t, ht⟩ := exists_comp_d_eq (C := C) (g - R.complex.d (p + 1) p ≫ v) (by
    rw [Preadditive.sub_comp, Category.assoc, Projective.factorThru_comp, hu, sub_self])
  refine ⟨v, t, ?_⟩
  rw [ht, Preadditive.sub_comp, Category.assoc]
  abel

/-- One more step of a chain map, after changing the last one. -/
theorem exists_step {n : ℕ} (hH : Subsingleton (Ext X (C.homology (n + 1)) (n + 1 + 1)))
    (a : R.complex.X n ⟶ C.X n)
    (t : R.complex.X (n + 1) ⟶ C.X (n + 1))
    (ht : t ≫ C.d (n + 1) n = R.complex.d (n + 1) n ≫ a) :
    ∃ (b : R.complex.X (n + 1) ⟶ C.X (n + 1)) (t' : R.complex.X (n + 2) ⟶ C.X (n + 2)),
      b ≫ C.d (n + 1) n = R.complex.d (n + 1) n ≫ a ∧
        t' ≫ C.d (n + 2) (n + 1) = R.complex.d (n + 2) (n + 1) ≫ b := by
  let g : R.complex.X (n + 2) ⟶ C.cycles (n + 1) :=
    C.liftCycles (R.complex.d (n + 2) (n + 1) ≫ t) n (by simp) (by
      rw [Category.assoc, ht, HomologicalComplex.d_comp_d_assoc, zero_comp])
  have hg : R.complex.d (n + 3) (n + 2) ≫ g = 0 := by
    rw [← cancel_mono (C.iCycles (n + 1)), Category.assoc, HomologicalComplex.liftCycles_i,
      HomologicalComplex.d_comp_d_assoc, zero_comp, zero_comp]
  obtain ⟨v, t', h⟩ := R.exists_add_comp_d_eq (p := n + 1) hH g
    (by rw [reassoc_of% hg, zero_comp])
  rw [HomologicalComplex.liftCycles_i] at h
  refine ⟨t - v ≫ C.iCycles (n + 1), t', ?_, ?_⟩
  · rw [Preadditive.sub_comp, Category.assoc, HomologicalComplex.iCycles_d, comp_zero, sub_zero,
      ht]
  · rw [Preadditive.comp_sub, h]
    abel

/-- Maps of the resolution to a complex with acyclic homology realise each map to the opcycles in
degree zero. -/
theorem exists_hom_of_acyclic
    (hC : ∀ n, Subsingleton (Ext X (C.homology (n + 1)) (n + 1 + 1)))
    (φ : X ⟶ C.opcycles 0) :
    ∃ f : R.complex ⟶ C, f.f 0 ≫ C.pOpcycles 0 = R.π.f 0 ≫ φ := by
  let a₀ : R.complex.X 0 ⟶ C.X 0 := Projective.factorThru (R.π.f 0 ≫ φ) (C.pOpcycles 0)
  let S := ShortComplex.mk (C.d 1 0) (C.pOpcycles 0) (C.d_pOpcycles _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.opcyclesIsCokernel 1 0 (by simp))
  have hd : (R.complex.d 1 0 ≫ a₀) ≫ S.g = 0 := by
    change (R.complex.d 1 0 ≫ a₀) ≫ C.pOpcycles 0 = 0
    rw [Category.assoc, Projective.factorThru_comp]
    exact (reassoc_of% R.complex_d_comp_π_f_zero) φ |>.trans zero_comp
  let T (n : ℕ) := {a : R.complex.X n ⟶ C.X n //
    ∃ t : R.complex.X (n + 1) ⟶ C.X (n + 1), t ≫ C.d (n + 1) n = R.complex.d (n + 1) n ≫ a}
  have step : ∀ (n : ℕ) (a : T n), ∃ b : T (n + 1),
      b.1 ≫ C.d (n + 1) n = R.complex.d (n + 1) n ≫ a.1 := fun n a => by
    obtain ⟨t, ht⟩ := a.2
    obtain ⟨b, t', hb, ht'⟩ := R.exists_step (hC n) a.1 t ht
    exact ⟨⟨b, t', ht'⟩, hb⟩
  choose next hnext using step
  let seq : ∀ n, T n := fun n => n.rec
    ⟨a₀, hS.liftFromProjective _ hd, hS.liftFromProjective_comp _ hd⟩ next
  refine ⟨{ f := fun n => (seq n).1, comm' := fun i j hij => ?_ }, Projective.factorThru_comp _ _⟩
  obtain rfl : j + 1 = i := hij
  exact hnext j (seq j)

/-- One more step of a null homotopy, after changing the last one. -/
theorem exists_homotopy_step {n : ℕ} (hH : Subsingleton (Ext X (C.homology (n + 1)) (n + 1)))
    (f : R.complex ⟶ C) (a : R.complex.X n ⟶ C.X (n + 1)) (e : R.complex.X n ⟶ C.X n)
    (he : R.complex.d (n + 1) n ≫ e = 0)
    (ha : f.f n = e + a ≫ C.d (n + 1) n) :
    ∃ (b : R.complex.X n ⟶ C.X (n + 1)) (t : R.complex.X (n + 1) ⟶ C.X (n + 2)),
      f.f n = e + b ≫ C.d (n + 1) n ∧
        f.f (n + 1) = R.complex.d (n + 1) n ≫ b + t ≫ C.d (n + 2) (n + 1) := by
  have hcyc : (f.f (n + 1) - R.complex.d (n + 1) n ≫ a) ≫ C.d (n + 1) n = 0 := by
    rw [Preadditive.sub_comp, f.comm, ha, Preadditive.comp_add, he, zero_add, Category.assoc,
      sub_self]
  let g : R.complex.X (n + 1) ⟶ C.cycles (n + 1) :=
    C.liftCycles (f.f (n + 1) - R.complex.d (n + 1) n ≫ a) n (by simp) hcyc
  have hg : R.complex.d (n + 2) (n + 1) ≫ g ≫ C.homologyπ (n + 1) = 0 := by
    have : R.complex.d (n + 2) (n + 1) ≫ g = f.f (n + 2) ≫ C.toCycles (n + 2) (n + 1) := by
      rw [← cancel_mono (C.iCycles (n + 1)), Category.assoc, HomologicalComplex.liftCycles_i,
        Category.assoc, HomologicalComplex.toCycles_i, f.comm, Preadditive.comp_sub,
        HomologicalComplex.d_comp_d_assoc, zero_comp, sub_zero]
    rw [reassoc_of% this, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  obtain ⟨v, t, h⟩ := R.exists_add_comp_d_eq (p := n) hH g hg
  rw [HomologicalComplex.liftCycles_i, sub_eq_iff_eq_add] at h
  refine ⟨a + v ≫ C.iCycles (n + 1), t, ?_, ?_⟩
  · rw [Preadditive.add_comp, Category.assoc, HomologicalComplex.iCycles_d, comp_zero, add_zero,
      ha]
  · rw [h, Preadditive.comp_add]
    abel

/-- A map of the resolution to a complex with acyclic homology which is zero on opcycles in degree
zero is null homotopic. -/
theorem nullHomotopic_of_acyclic
    (hC : ∀ n, Subsingleton (Ext X (C.homology (n + 1)) (n + 1)))
    (f : R.complex ⟶ C) (hf : f.f 0 ≫ C.pOpcycles 0 = 0) :
    Nonempty (Homotopy f 0) := by
  let S := ShortComplex.mk (C.d 1 0) (C.pOpcycles 0) (C.d_pOpcycles _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.opcyclesIsCokernel 1 0 (by simp))
  -- the homotopy in degree `n` together with the value it leaves to the previous one
  let T (n : ℕ) := {p : (R.complex.X n ⟶ C.X n) × (R.complex.X n ⟶ C.X (n + 1)) //
    R.complex.d (n + 1) n ≫ p.1 = 0 ∧ f.f n = p.1 + p.2 ≫ C.d (n + 1) n ∧
      ∃ t, f.f (n + 1) = R.complex.d (n + 1) n ≫ p.2 + t ≫ C.d (n + 2) (n + 1)}
  have step : ∀ (n : ℕ) (p : T n), ∃ p' : T (n + 1),
      p'.1.1 = R.complex.d (n + 1) n ≫ p.1.2 := fun n p => by
    obtain ⟨-, -, t, ht⟩ := p.2
    have he : R.complex.d (n + 2) (n + 1) ≫ R.complex.d (n + 1) n ≫ p.1.2 = 0 := by
      rw [HomologicalComplex.d_comp_d_assoc, zero_comp]
    obtain ⟨b, t', hb, ht'⟩ := R.exists_homotopy_step (hC (n + 1)) f t _ he ht
    exact ⟨⟨⟨_, b⟩, he, hb, t', ht'⟩, rfl⟩
  have base : ∃ p : T 0, p.1.1 = 0 := by
    obtain ⟨b, t, hb, ht⟩ := R.exists_homotopy_step (hC 0) f (hS.liftFromProjective _ hf) 0
      comp_zero ((hS.liftFromProjective_comp _ hf).symm.trans (zero_add _).symm)
    exact ⟨⟨⟨0, b⟩, comp_zero, hb, t, ht⟩, rfl⟩
  obtain ⟨p₀, hp₀⟩ := base
  choose next hnext using step
  let seq : ∀ n, T n := fun n => n.rec p₀ next
  refine ⟨{
    hom := fun i j => if h : i + 1 = j then (seq i).1.2 ≫ eqToHom (by rw [h]) else 0
    zero := fun i j hij => dif_neg hij
    comm := fun i => ?_ }⟩
  cases i with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
      HomologicalComplex.zero_f, add_zero, zero_add]
    simp only [dif_pos, eqToHom_refl, Category.comp_id]
    exact (seq 0).2.2.1.trans (by rw [show (seq 0).1.1 = 0 from hp₀, zero_add])
  | succ i =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
      HomologicalComplex.zero_f, add_zero]
    simp only [dif_pos, eqToHom_refl, Category.comp_id]
    exact (seq (i + 1)).2.2.1.trans (by
      rw [show (seq (i + 1)).1.1 = _ from hnext i (seq i)])

end CategoryTheory.ProjectiveResolution
