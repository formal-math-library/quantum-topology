import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.NonAbelianStatistics
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled
import Canon.Models.HilbZ2

noncomputable section

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

namespace NonAbelianStatisticsTests

open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The basis vector `e` of `Hom(𝟙, (𝟙 ⊗ f) ⊗ f)` in `sVec`, `f` the odd line. -/
local notation "eFF" =>
  GMat.basisVec (tensorPow SVecFD.odd 2) ((PUnit.unit, PUnit.unit), PUnit.unit)

/-- On the vector `e` spanning `Hom(𝟙, (𝟙 ⊗ f) ⊗ f)` in `sVec`, the form is `⟨e, e⟩ = 1`. -/
theorem anyonForm_odd_two_basis :
    (anyonForm SVecFD.odd (𝟙_ SVecFD) 2 eFF eFF).1 PUnit.unit PUnit.unit = 1 := by
  simp only [anyonForm]
  refine (GMat.self_comp_dag_apply _).trans ?_
  show (((∑ a : (PUnit.{1} × PUnit.{1}) × PUnit.{1},
    Complex.normSq (if a = ((PUnit.unit, PUnit.unit), PUnit.unit) then 1 else 0)) : ℝ) : ℂ) = 1
  simp

/-- The form is conjugate-linear in its second slot: `⟨i e, i e⟩ = i · conj(i) = 1`, not the
`i² = -1` of a bilinear form. -/
theorem anyonForm_odd_two_I_smul :
    (anyonForm SVecFD.odd (𝟙_ SVecFD) 2 (Complex.I • eFF) (Complex.I • eFF)).1
      PUnit.unit PUnit.unit = 1 := by
  simp only [anyonForm]
  refine (GMat.self_comp_dag_apply _).trans ?_
  show (((∑ a : (PUnit.{1} × PUnit.{1}) × PUnit.{1}, Complex.normSq
    (Complex.I * if a = ((PUnit.unit, PUnit.unit), PUnit.unit) then 1 else 0)) : ℝ) : ℂ) = 1
  simp

/-- The form is quadratic under scaling: `⟨2 e, 2 e⟩ = 4`. -/
theorem anyonForm_odd_two_two_smul :
    (anyonForm SVecFD.odd (𝟙_ SVecFD) 2 ((2 : ℂ) • eFF) ((2 : ℂ) • eFF)).1
      PUnit.unit PUnit.unit = 4 := by
  simp only [anyonForm]
  refine (GMat.self_comp_dag_apply _).trans ?_
  show (((∑ a : (PUnit.{1} × PUnit.{1}) × PUnit.{1}, Complex.normSq
    ((2 : ℂ) * if a = ((PUnit.unit, PUnit.unit), PUnit.unit) then 1 else 0)) : ℝ) : ℂ) = 4
  simp
  norm_num

/-- The scalar form on `Hom(𝟙, (𝟙 ⊗ f) ⊗ f)`: `⟨e, e⟩ = 1` as a complex number. -/
theorem anyonInner_odd_two_basis :
    anyonInner SVecFD.odd (𝟙_ SVecFD) 2 eFF eFF = 1 := by
  simp only [anyonInner]
  rw [GMat.scalar_eq]
  exact anyonForm_odd_two_basis

/-- `U(V)` is not all of `GL(V)`: doubling is not unitary on `Hom(𝟙, (𝟙 ⊗ f) ⊗ f)`. -/
theorem two_smul_not_mem_anyonUnitaryGroup :
    LinearEquiv.smulOfNeZero ℂ (anyonSpace SVecFD.odd (𝟙_ SVecFD) 2) 2 two_ne_zero ∉
      anyonUnitaryGroup SVecFD.odd (𝟙_ SVecFD) 2 := by
  intro h
  have h5 := congrArg (fun φ : 𝟙_ SVecFD ⟶ 𝟙_ SVecFD => φ.1 PUnit.unit PUnit.unit) (h eFF eFF)
  change (anyonForm SVecFD.odd (𝟙_ SVecFD) 2 ((2 : ℂ) • eFF) ((2 : ℂ) • eFF)).1
      PUnit.unit PUnit.unit =
    (anyonForm SVecFD.odd (𝟙_ SVecFD) 2 eFF eFF).1 PUnit.unit PUnit.unit at h5
  rw [anyonForm_odd_two_two_smul, anyonForm_odd_two_basis] at h5
  norm_num at h5

/-- The fermion's braiding is the scalar `-1`. -/
theorem braiding_odd_eq_smul :
    (β_ SVecFD.odd SVecFD.odd).hom = (-1 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  rw [SVecFD.braiding_odd, neg_one_smul]

/-- The unitary statistics of the fermion on two strands: `σ_1` sends `e` to `-e`. -/
theorem braidGroupUnitaryStatistics_odd_two_sigma :
    (braidGroupUnitaryStatistics SVecFD.odd (𝟙_ SVecFD) 2 (BraidGroup.sigma ⟨0, by decide⟩) :
        anyonSpace SVecFD.odd (𝟙_ SVecFD) 2 ≃ₗ[ℂ] anyonSpace SVecFD.odd (𝟙_ SVecFD) 2) eFF =
      -eFF :=
  (braidGroupStatistics_sigma_of_braiding_eq_smul (-1) braiding_odd_eq_smul (𝟙_ SVecFD) 2
    ⟨0, by decide⟩ eFF).trans (neg_one_smul ℂ _)

/-- The fermion `f` of `sVec` is not non-abelian (its self-braiding is `-1`), although its
statistics are not trivial: `ρ_{f,2}(σ_1) ≠ 1`. -/
theorem odd_statistics_ne_one_and_not_isNonAbelianAnyon :
    braidGroupStatistics SVecFD.odd (𝟙_ SVecFD) 2 (BraidGroup.sigma ⟨0, by decide⟩) ≠ 1 ∧
      ¬ IsNonAbelianAnyon SVecFD.odd := by
  refine ⟨fun h => ?_, not_isNonAbelianAnyon_of_braiding_eq_smul (-1) braiding_odd_eq_smul⟩
  have h1 := braidGroupStatistics_sigma_of_braiding_eq_smul (-1) braiding_odd_eq_smul
    (𝟙_ SVecFD) 2 ⟨0, by decide⟩ eFF
  rw [h] at h1
  have h2 : (eFF : anyonSpace SVecFD.odd (𝟙_ SVecFD) 2) = -eFF := h1.trans (neg_one_smul ℂ _)
  have h3 : (eFF : anyonSpace SVecFD.odd (𝟙_ SVecFD) 2) + eFF = 0 :=
    eq_neg_iff_add_eq_zero.mp h2
  have h4 : (2 : ℂ) • (eFF : anyonSpace SVecFD.odd (𝟙_ SVecFD) 2) = 0 := by
    rw [two_smul]
    exact h3
  rcases smul_eq_zero.mp h4 with h5 | h5
  · norm_num at h5
  · exact GMat.basisVec_ne_zero _ _ h5

/-- In `Rep(ℤ/2)` the odd line braids trivially with itself and is not non-abelian. Degenerate
(trivial braiding, `z = 1`); the fermion above is the instance with `z = -1`. -/
theorem repZ2_odd_not_isNonAbelianAnyon : ¬ IsNonAbelianAnyon RepZ2FD.odd :=
  not_isNonAbelianAnyon_of_braiding_eq_smul 1 (by rw [RepZ2FD.braiding_odd, one_smul])

/-- The object `ℂ^{1|1}` of `sVec`: basis `e_0, e_1` of degrees `0, 1`. -/
local notation "sQubit" =>
  (GMat.mk (σ := superSign) (HMat.mk (ZMod 2)) id : SVecFD)

/-- Unitarity at a closed instance with a four-dimensional ground state space: `ℂ^{1|1}` in
`sVec` on three strands, total charge `𝟙`; every braid acts unitarily. On this space `σ_1`,
`σ_2` do not commute (`superQubit_three_sigma_not_commute` below). -/
theorem braidGroupStatistics_superQubit_three_mem (g : BraidGroup 3) :
    braidGroupStatistics sQubit (𝟙_ SVecFD) 3 g ∈ anyonUnitaryGroup sQubit (𝟙_ SVecFD) 3 :=
  braidGroupStatistics_mem_anyonUnitaryGroup _ _ 3 g

/-- On `Hom(𝟙, X^{⊗3})`, `X = ℂ^{1|1}`: `σ_1 σ_2` sends `e_0 ⊗ e_1 ⊗ e_1` to
`-e_1 ⊗ e_0 ⊗ e_1`, whose coefficient on `e_1 ⊗ e_1 ⊗ e_0` is `0`. -/
theorem superQubit_sigma_two_then_one_entry :
    (braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨0, by decide⟩)
      (braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨1, by decide⟩)
        (GMat.basisVec (MonoidalCategory.tensorPow sQubit 3) (((PUnit.unit, 0), 1), 1)))).1
      PUnit.unit (((PUnit.unit, 1), 1), 0) = 0 := by
  have hm : (((braidAt (β_ sQubit sQubit) 3 1).hom ≫ (braidAt (β_ sQubit sQubit) 3 0).hom).1
      (((PUnit.unit, 0), 1), 1) (((PUnit.unit, 1), 1), 0) : ℂ) = 0 := by
    rw [braidAt_hom_of_ne _ 1 0 (by decide), braidAt_hom_top _ 0, braidAt_hom_top _ 1]
    erw [GMat.comp_val, GMat.comp_val, GMat.comp_val, GMat.whiskerRight_val, GMat.comp_val,
      GMat.comp_val, GMat.whiskerLeft_val, GMat.whiskerLeft_val]
    erw [GMat.associator_hom_val, GMat.associator_inv_val, GMat.associator_hom_val,
      GMat.associator_inv_val, GMat.braiding_hom_val]
    simp only [HMat.id_eq_wperm, HMat.perm_eq_wperm]
    simp only [HMat.kron_wperm]
    simp only [HMat.wperm_comp]
    erw [HMat.kron_wperm]
    erw [HMat.wperm_comp]
    unfold HMat.wperm
    refine if_neg fun h => ?_
    have h2 := congrArg (fun p => p.2) h
    change (1 : ZMod 2) = 0 at h2
    exact absurd h2 (by decide)
  have hb := GMat.basisVec_comp_apply (Y := MonoidalCategory.tensorPow sQubit 3)
    (((PUnit.unit, 0), 1), 1)
    ((braidAt (β_ sQubit sQubit) 3 1).hom ≫ (braidAt (β_ sQubit sQubit) 3 0).hom)
    PUnit.unit (((PUnit.unit, 1), 1), 0)
  have hρ : ∀ (i : Fin (3 - 1)) (f : anyonSpace sQubit (𝟙_ SVecFD) 3),
      braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma i) f =
        f ≫ (braidAt (β_ sQubit sQubit) 3 i).hom := fun i f => by
    rw [braidGroupStatistics_sigma]
    simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
  have hc := (hρ ⟨0, by decide⟩ _).trans
    ((congrArg (· ≫ (braidAt (β_ sQubit sQubit) 3 0).hom) (hρ ⟨1, by decide⟩
      (GMat.basisVec (MonoidalCategory.tensorPow sQubit 3) (((PUnit.unit, 0), 1), 1)))).trans
      (Category.assoc _ _ _))
  exact (congrArg (fun φ : 𝟙_ SVecFD ⟶ MonoidalCategory.tensorPow sQubit 3 =>
    φ.1 PUnit.unit (((PUnit.unit, 1), 1), 0)) hc).trans (hb.trans hm)

/-- On `Hom(𝟙, X^{⊗3})`, `X = ℂ^{1|1}`: `σ_2 σ_1` sends `e_0 ⊗ e_1 ⊗ e_1` to
`e_1 ⊗ e_1 ⊗ e_0` (both crossings meet a factor `e_0`: no sign). -/
theorem superQubit_sigma_one_then_two_entry :
    (braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨1, by decide⟩)
      (braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨0, by decide⟩)
        (GMat.basisVec (MonoidalCategory.tensorPow sQubit 3) (((PUnit.unit, 0), 1), 1)))).1
      PUnit.unit (((PUnit.unit, 1), 1), 0) = 1 := by
  have hm : (((braidAt (β_ sQubit sQubit) 3 0).hom ≫ (braidAt (β_ sQubit sQubit) 3 1).hom).1
      (((PUnit.unit, 0), 1), 1) (((PUnit.unit, 1), 1), 0) : ℂ) = 1 := by
    rw [braidAt_hom_of_ne _ 1 0 (by decide), braidAt_hom_top _ 0, braidAt_hom_top _ 1]
    erw [GMat.comp_val, GMat.comp_val, GMat.comp_val, GMat.whiskerRight_val, GMat.comp_val,
      GMat.comp_val, GMat.whiskerLeft_val, GMat.whiskerLeft_val]
    erw [GMat.associator_hom_val, GMat.associator_inv_val, GMat.associator_hom_val,
      GMat.associator_inv_val, GMat.braiding_hom_val]
    simp only [HMat.id_eq_wperm, HMat.perm_eq_wperm]
    simp only [HMat.kron_wperm]
    simp only [HMat.wperm_comp]
    erw [HMat.kron_wperm]
    erw [HMat.wperm_comp]
    unfold HMat.wperm
    refine (if_pos rfl).trans ?_
    simp [GMat.bc, superSign]
    intro h1 _
    change (0 : ZMod 2) = 1 at h1
    exact absurd h1 (by decide)
  have hb := GMat.basisVec_comp_apply (Y := MonoidalCategory.tensorPow sQubit 3)
    (((PUnit.unit, 0), 1), 1)
    ((braidAt (β_ sQubit sQubit) 3 0).hom ≫ (braidAt (β_ sQubit sQubit) 3 1).hom)
    PUnit.unit (((PUnit.unit, 1), 1), 0)
  have hρ : ∀ (i : Fin (3 - 1)) (f : anyonSpace sQubit (𝟙_ SVecFD) 3),
      braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma i) f =
        f ≫ (braidAt (β_ sQubit sQubit) 3 i).hom := fun i f => by
    rw [braidGroupStatistics_sigma]
    simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
  have hc := (hρ ⟨1, by decide⟩ _).trans
    ((congrArg (· ≫ (braidAt (β_ sQubit sQubit) 3 1).hom) (hρ ⟨0, by decide⟩
      (GMat.basisVec (MonoidalCategory.tensorPow sQubit 3) (((PUnit.unit, 0), 1), 1)))).trans
      (Category.assoc _ _ _))
  exact (congrArg (fun φ : 𝟙_ SVecFD ⟶ MonoidalCategory.tensorPow sQubit 3 =>
    φ.1 PUnit.unit (((PUnit.unit, 1), 1), 0)) hc).trans (hb.trans hm)

/-- On `Hom(𝟙, X^{⊗3})`, `X = ℂ^{1|1}` in `sVec`, the generators `σ_1`, `σ_2` of `B_3` act by
non-commuting unitaries: the image of `B_3` is not abelian, although `X` braids with itself
by a symmetry. `X` is not simple, so this says nothing of `IsNonAbelianAnyon`: it is the object
that a predicate over every object (not only anyons) would count as non-abelian. -/
theorem superQubit_three_sigma_not_commute :
    braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨0, by decide⟩) *
        braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨1, by decide⟩) ≠
      braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨1, by decide⟩) *
        braidGroupStatistics sQubit (𝟙_ SVecFD) 3 (BraidGroup.sigma ⟨0, by decide⟩) := by
  intro h
  have h1 := congrArg (fun u : anyonSpace sQubit (𝟙_ SVecFD) 3 ≃ₗ[ℂ]
      anyonSpace sQubit (𝟙_ SVecFD) 3 =>
    (u (GMat.basisVec (MonoidalCategory.tensorPow sQubit 3) (((PUnit.unit, 0), 1), 1))).1
      PUnit.unit (((PUnit.unit, 1), 1), 0)) h
  exact zero_ne_one (superQubit_sigma_two_then_one_entry.symm.trans
    (h1.trans superQubit_sigma_one_then_two_entry))

section Positive

open scoped HilbZ2.HMat HilbZ2.GMat ComplexOrder

/-- Positivity at the vacuum charge in the unitary fusion category `Hilb_{ℤ/2}`: on the nonzero
vector spanning `Hom(𝟙, (𝟙 ⊗ f) ⊗ f)`, `f` the odd line, `⟨e, e⟩ > 0`. -/
theorem anyonInner_hilbZ2_odd_two_pos :
    0 < anyonInner (HilbZ2.GMat.simpleObj 1) (𝟙_ HilbZ2.GMat) 2
      (HilbZ2.GMat.basisVec (tensorPow (HilbZ2.GMat.simpleObj 1) 2)
        ((PUnit.unit, PUnit.unit), PUnit.unit))
      (HilbZ2.GMat.basisVec (tensorPow (HilbZ2.GMat.simpleObj 1) 2)
        ((PUnit.unit, PUnit.unit), PUnit.unit)) :=
  anyonInner_self_pos _ _ 2 _ (HilbZ2.GMat.basisVec_ne_zero _ _)

/-- The odd line of `Hilb_{ℤ/2}` is absolutely simple: its endomorphisms are the scalars. -/
theorem hilbZ2_odd_isAbsolutelySimple : IsAbsolutelySimple ℂ (HilbZ2.GMat.simpleObj 1) :=
  { toSimple := HilbZ2.GMat.simple_simpleObj 1
    surjective_algebraMap := fun f => ⟨f.1 PUnit.unit PUnit.unit, by
      refine Subtype.ext (HilbZ2.HMat.hom_ext fun a b => ?_)
      rw [Algebra.algebraMap_eq_smul_one]
      cases a; cases b
      change f.1 PUnit.unit PUnit.unit * 1 = _
      rw [mul_one]⟩ }

/-- Positivity at a total charge other than the vacuum: in `Hilb_{ℤ/2}`, `t = f` the odd line,
`X = f`, one strand; on the nonzero vector spanning `Hom(f, 𝟙 ⊗ f)`, `⟨e, e⟩ > 0`. -/
theorem anyonInner_hilbZ2_odd_charge_pos :
    letI := hilbZ2_odd_isAbsolutelySimple
    0 < anyonInner (HilbZ2.GMat.simpleObj 1) (HilbZ2.GMat.simpleObj 1) 1
      (HilbZ2.GMat.basisVec (tensorPow (HilbZ2.GMat.simpleObj 1) 1) (PUnit.unit, PUnit.unit))
      (HilbZ2.GMat.basisVec (tensorPow (HilbZ2.GMat.simpleObj 1) 1) (PUnit.unit, PUnit.unit)) :=
  letI := hilbZ2_odd_isAbsolutelySimple
  anyonInner_self_pos _ _ 1 _ (HilbZ2.GMat.basisVec_ne_zero _ _)

end Positive

end NonAbelianStatisticsTests

end MonoidalCategory

end CategoryTheory
