import Canon.Export.CGP.IsotopyOff
import Canon.Lemmas.Export.CGP.PunctureTwist
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for maps isotopic to the identity off a set

* The identity is isotopic to the identity off every set; a rotation of the circle is off the
  empty set and is not off a point that it moves.
* In three-space some map off the closed half-space `x₀ ≤ 0` pushes one point of its complement to
  another.
* Such a map fixes the set pointwise, is a diffeomorphism, and on the line it is no translation.
* A full turn of the plane about a point is the end of an isotopy that fixes the point and is not
  isotopic to the identity off the point.
-/

noncomputable section

namespace Export.IsotopyOffTest

open scoped Manifold ContDiff

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {W : Set N} {h : N → N}

/-- The identity is isotopic to the identity off every set. -/
theorem isotopicOff_id (W : Set N) : IsIsotopicToIdOff IN W id :=
  ⟨fun _ => Diffeomorph.refl IN N ∞,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
    ⟨∅, isCompact_empty, Set.empty_disjoint W, fun _ _ _ => rfl⟩, rfl⟩

/-- A map isotopic to the identity off a set fixes each of its points. -/
theorem isotopicOff_fix (hh : IsIsotopicToIdOff IN W h) {x : N} (hx : x ∈ W) : h x = x := by
  obtain ⟨ψ, -, ⟨K, -, hKW, hfix⟩, rfl⟩ := hh
  exact hfix 1 x fun hK => Set.disjoint_left.1 hKW hK hx

/-- A map isotopic to the identity off a set is smooth and bijective. -/
theorem isotopicOff_diffeo (hh : IsIsotopicToIdOff IN W h) :
    ContMDiff IN IN ∞ h ∧ Function.Bijective h := by
  obtain ⟨ψ, -, -, rfl⟩ := hh
  exact ⟨(ψ 1).contMDiff, (ψ 1).bijective⟩

/-- A map isotopic to the identity off a set moves only points of a compact set. -/
theorem isotopicOff_support (hh : IsIsotopicToIdOff IN W h) :
    ∃ K : Set N, IsCompact K ∧ ∀ x ∉ K, h x = x := by
  obtain ⟨ψ, -, ⟨K, hK, -, hfix⟩, rfl⟩ := hh
  exact ⟨K, hK, hfix 1⟩

/-- A translation of the line is not isotopic to the identity off any set. -/
theorem not_isotopicOff_translation (W : Set ℝ) :
    ¬ IsIsotopicToIdOff 𝓘(ℝ, ℝ) W fun x => x + 1 := fun hh => by
  obtain ⟨K, hK, hfix⟩ := isotopicOff_support hh
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).1 fun h => noncompact_univ ℝ (h ▸ hK)
  linarith [hfix x hx]

/-- The rotation of the circle by one radian is isotopic to the identity off the empty set, and
not off the point one, which it moves. -/
theorem isotopicOff_rotation :
    IsIsotopicToIdOff (𝓡 1) ∅ (fun z : Circle => Circle.exp 1 * z) ∧
      ¬ IsIsotopicToIdOff (𝓡 1) {1} fun z : Circle => Circle.exp 1 * z := by
  constructor
  · let ψ : ℝ → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle := fun t =>
      { toFun := fun z => Circle.exp t * z
        invFun := fun z => (Circle.exp t)⁻¹ * z
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        contMDiff_toFun := contMDiff_const.mul contMDiff_id
        contMDiff_invFun := contMDiff_const.mul contMDiff_id }
    refine ⟨ψ, ⟨(contMDiff_circleExp.comp contMDiff_fst).mul contMDiff_snd, ?_, Set.univ,
      isCompact_univ, fun t x hx => (hx (Set.mem_univ x)).elim⟩,
      ⟨Set.univ, isCompact_univ, Set.disjoint_empty _, fun t x hx => (hx (Set.mem_univ x)).elim⟩,
      rfl⟩
    refine Diffeomorph.ext fun z => ?_
    change Circle.exp 0 * z = z
    simp
  · intro hh
    have h1 := isotopicOff_fix hh (Set.mem_singleton 1)
    rw [mul_one, Circle.exp_eq_one] at h1
    obtain ⟨m, hm⟩ := h1
    rcases lt_trichotomy m 0 with hm' | rfl | hm'
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
      nlinarith [Real.pi_gt_three]
    · simp at hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
      nlinarith [Real.pi_gt_three]

/-- In three-space a map that pushes one point of an open half-space to another is isotopic to the
identity off the complementary closed half-space. -/
theorem exists_isotopicOff_halfSpace :
    ∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsIsotopicToIdOff (𝓡 3) {p | p 0 ≤ 0} h ∧
        h (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 2 := by
  have hc : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | 0 < p 0} :=
    ((convex_Ioi (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap).isPreconnected
  obtain ⟨ψ, hψ, -, h0, h1, K, hK, hKU, hfix⟩ := Manifold.exists_supported_isotopy_apply_eq
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 3))) hc
    (x := EuclideanSpace.single 0 1) (y := EuclideanSpace.single 0 2) (by simp) (by simp)
  exact ⟨ψ 1, ⟨ψ, ⟨hψ, h0, K, hK, hfix⟩,
    ⟨K, hK, Set.disjoint_left.2 fun p hp hp' =>
      not_le_of_gt (show 0 < p 0 from hKU hp) (show p 0 ≤ 0 from hp'), hfix⟩, rfl⟩, h1⟩

/-- A full turn about the origin of the plane, undone far away, is the end of a compactly supported
isotopy all of whose stages fix the origin, and it is not isotopic to the identity off the origin:
it is not enough that an isotopy fixes the set. -/
theorem exists_isotopy_not_isotopicOff :
    ∃ ψ : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, ℂ) ψ ∧
      (∀ t, ψ t 0 = 0) ∧ ¬ IsIsotopicToIdOff 𝓘(ℝ, ℂ) {0} (ψ 1) :=
  exists_isotopy_not_isIsotopicToIdOff

end Export.IsotopyOffTest

end
