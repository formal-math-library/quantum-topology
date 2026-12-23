/-
The overlap of the charts of the projective line.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints

/-!
# The overlap of the charts of the projective line

A point of one chart lies in the other where the coordinate is invertible, and inverse units give
the same point in the two charts.
-/

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.projectiveLine

variable {k : Type u} [CommRing k]

/-- The point of a chart lies in the other one where the coordinate is invertible. -/
theorem chart_mem_opensRange_iff {i j : Fin 2} (hij : j = i + 1)
    (v : Spec (.of (MvPolynomial (Fin 1) k))) :
    chart k i v ∈ (chart k j).opensRange ↔ (X 0 : MvPolynomial (Fin 1) k) ∉ v.asIdeal := by
  subst hij
  rw [opensRange_chart]
  change (Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos) v ∈
      Proj.basicOpen (grading 1 k) (X (i + 1)) ↔ _
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k i) one_pos
      (coordinate_mem 1 k (i + 1)) one_pos]
  have e : Away.isLocalizationElem (coordinate_mem 1 k i) (coordinate_mem 1 k (i + 1)) =
      chartEquiv k i (X 0) := by
    rw [show chartEquiv k i (X 0) = chartHom k i (X 0) from rfl,
      chartHom, eval₂Hom_X', coordinateFraction]
  change (chartEquiv k i).symm _ ∉ v.asIdeal ↔ _
  rw [e, RingEquiv.symm_apply_apply]

/-- On inverse units the two charts give the same point. -/
theorem map_chart_eq_map_chart {T : Type u} [CommRing T] [Algebra k T] {a b : T} (h : a * b = 1) :
    Spec.map (CommRingCat.ofHom (aeval (R := k) fun _ : Fin 1 => a).toRingHom) ≫ chart k 0 =
      Spec.map (CommRingCat.ofHom (aeval (R := k) fun _ : Fin 1 => b).toRingHom) ≫ chart k 1 := by
  let d0 := coordinate_mem 1 k 0
  let d1 := coordinate_mem 1 k 1
  let x : MvPolynomial (Fin 2) k := X 0 * X 1
  let m₀ := awayMap (grading 1 k) d1 (rfl : x = X 0 * X 1)
  let m₁ := awayMap (grading 1 k) d0 (mul_comm (X 0) (X 1) : x = X 1 * X 0)
  let φ₀ := (aeval (R := k) fun _ : Fin 1 => a).toRingHom.comp (chartEquiv k 0).symm.toRingHom
  let φ₁ := (aeval (R := k) fun _ : Fin 1 => b).toRingHom.comp (chartEquiv k 1).symm.toRingHom
  let := m₀.toAlgebra
  let := Away.isLocalization_mul d0 d1 (rfl : x = X 0 * X 1) one_ne_zero
  have e₀ : Away.isLocalizationElem d0 d1 = chartEquiv k 0 (X 0) := by
    rw [show chartEquiv k 0 (X 0) = chartHom k 0 (X 0) from rfl, chartHom, eval₂Hom_X']
    rfl
  have hu : IsUnit (φ₀ (Away.isLocalizationElem d0 d1)) := by
    rw [e₀]
    simpa [φ₀] using IsUnit.of_mul_eq_one _ h
  let ψ : Away (grading 1 k) x →+* T :=
    IsLocalization.Away.lift (Away.isLocalizationElem d0 d1) hu
  have h₀ : ψ.comp m₀ = φ₀ := IsLocalization.Away.lift_comp _ hu
  have hC : ∀ c : k, m₀ (chartEquiv k 0 (C c)) = m₁ (chartEquiv k 1 (C c)) := fun c => by
    refine HomogeneousLocalization.val_injective _ ?_
    simp only [m₀, m₁, chartEquiv, RingEquiv.coe_ofBijective, chartHom, eval₂Hom_C,
      RingHom.comp_apply, val_awayMap]
    change Localization.awayLift _ _ _ (Localization.mk _ 1) =
      Localization.awayLift _ _ _ (Localization.mk _ 1)
    simp [x, Localization.mk_one_eq_algebraMap, Localization.awayLift, IsLocalization.Away.lift]
  have hX : m₀ (chartEquiv k 0 (X 0)) * m₁ (chartEquiv k 1 (X 0)) = 1 := by
    refine HomogeneousLocalization.val_injective _ ?_
    simp only [m₀, m₁, chartEquiv, RingEquiv.coe_ofBijective, chartHom, eval₂Hom_X', val_mul,
      val_one, coordinateFraction, Away.isLocalizationElem, zero_add, Fin.isValue,
      show (1 + 1 : Fin 2) = 0 from rfl]
    rw [awayMap_mk, awayMap_mk]
    simp only [Away.val_mk, Localization.mk_mul]
    rw [← Localization.mk_self (⟨x ^ 2, 2, rfl⟩ : Submonoid.powers x)]
    refine Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, ?_⟩)
    simp [x]
    ring
  have h₁ : ψ.comp m₁ = φ₁ := by
    have key : (ψ.comp m₁).comp (chartEquiv k 1).toRingHom =
        (aeval (R := k) fun _ : Fin 1 => b).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · change ψ (m₁ (chartEquiv k 1 (C c))) = _
        rw [← hC, ← RingHom.comp_apply ψ m₀, h₀]
        simp [φ₀]
      · rw [Subsingleton.elim i 0]
        change ψ (m₁ (chartEquiv k 1 (X 0))) = _
        have := congrArg ψ hX
        rw [map_mul, map_one, ← RingHom.comp_apply ψ m₀, h₀,
          show φ₀ (chartEquiv k 0 (X 0)) = a by simp [φ₀]] at this
        simpa using left_inv_eq_right_inv ((mul_comm b a).trans h) this |>.symm
    refine RingHom.ext fun z => ?_
    obtain ⟨w, rfl⟩ := (chartEquiv k 1).surjective z
    simpa [φ₁] using congr($key w)
  have key₀ := Proj.SpecMap_awayMap_awayι (grading 1 k) (f_deg := d0) (g_deg := d1)
    (hm := one_pos) (rfl : x = X 0 * X 1)
  have key₁ := Proj.SpecMap_awayMap_awayι (grading 1 k) (f_deg := d1) (g_deg := d0)
    (hm := one_pos) (mul_comm (X 0) (X 1) : x = X 1 * X 0)
  have key : Spec.map (CommRingCat.ofHom φ₀) ≫ Proj.awayι (grading 1 k) (X 0) d0 one_pos =
      Spec.map (CommRingCat.ofHom φ₁) ≫ Proj.awayι (grading 1 k) (X 1) d1 one_pos := by
    rw [← h₀, ← h₁, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (key₀.trans key₁.symm)
  have side : ∀ (i : Fin 2) (f : MvPolynomial (Fin 1) k →+* T),
      Spec.map (CommRingCat.ofHom (f.comp (chartEquiv k i).symm.toRingHom)) ≫
          Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos =
        Spec.map (CommRingCat.ofHom f) ≫
          (show Spec (.of (MvPolynomial (Fin 1) k)) ⟶ Proj (grading 1 k) from chart k i) := by
    intro i f
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rfl
  exact (side 0 _).symm.trans (key.trans (side 1 _))

end AlgebraicGeometry.projectiveLine
