/-
The twists in the collars of the holes are twist moves.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Model
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary

/-!
# The twist of a hole in a parametrised surface

In a parametrisation `Φ` of an e-surface by the model, the full turn in the collar of a hole,
read through `Φ`, is inverse to a left-handed Dehn twist about a circle parallel to the boundary.
So it moves every class of standard markings within its component of the graph of moves.

## Main results

* `BordismPresentation.GenusZero.exists_isLeftDehnTwist_collar`.
* `BordismPresentation.GenusZero.exists_reachable_holeTwist`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Function

noncomputable section

namespace BordismPresentation.GenusZero

open Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S}

/-- The collar of a hole lies in the closed model. -/
theorem annulus_subset_modelDisc (hk : 2 ≤ k) {j : ℕ} (hj : j < k) :
    annulus (holeCentre k j) (1 / 2) (3 / 5) ⊆ modelDisc k := by
  intro z hz
  rcases hz.1.lt_or_eq with h | h
  · exact modelRegion_subset_modelDisc (mem_modelRegion_of_collar hk hj h hz.2)
  · exact circle_subset_modelDisc hk (holeCircle_mem_modelCircles hj)
      (mem_sphere_iff_norm.2 h.symm)

/-- A point of the closed model outside the collar of a hole is at least `3/5` from its centre. -/
theorem le_norm_sub_of_notMem_collar {j : ℕ} (hj : j < k) {z : ℂ} (hz : z ∈ modelDisc k)
    (hzK : z ∉ annulus (holeCentre k j) (1 / 2) (3 / 5)) : 3 / 5 ≤ ‖z - holeCentre k j‖ := by
  refine le_of_not_ge fun h => hzK ⟨?_, h⟩
  refine le_of_not_gt fun h' => hz.2 (mem_iUnion₂.2 ⟨_, mem_holeCentres.2 ⟨j, hj, rfl⟩, ?_⟩)
  rwa [mem_ball, dist_eq_norm]

/-- A turn in the collar of a hole preserves the closed model. -/
theorem turn_mem_modelDisc (hk : 2 ≤ k) {j : ℕ} (hj : j < k) (θ : ℝ) {z : ℂ}
    (hz : z ∈ modelDisc k) :
    Planar.turn (holeCentre k j) θ (1 / 2) (3 / 5) z ∈ modelDisc k := by
  by_cases hzK : z ∈ annulus (holeCentre k j) (1 / 2) (3 / 5)
  · rw [← rotate_profile]
    exact annulus_subset_modelDisc hk hj (rotate_mem_annulus _ hzK)
  · rwa [Planar.turn_of_ge (by norm_num) (le_norm_sub_of_notMem_collar hj hz hzK)]

omit [FiniteDimensional ℝ E] in
/-- The circle of radius `23/40` about a hole cobounds an annulus with the circle of the hole. -/
theorem coboundAnnulus_collar [T2Space S] (hP : IsParam X k Φ) (hk : 2 ≤ k) {j : ℕ} (hj : j < k) :
    CoboundAnnulus (Φ '' sphere (holeCentre k j) (23 / 40))
      (Φ '' sphere (holeCentre k j) (1 / 2)) := by
  set c := holeCentre k j
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hrs : (1 / 2 : ℝ) < 23 / 40 := by norm_num
  have hsub : ∀ p, band c (1 / 2) (23 / 40) p ∈ modelDisc k := fun p => by
    have h := (range_band c hr hrs).subset (mem_range_self p)
    exact annulus_subset_modelDisc hk hj ⟨h.1, h.2.trans (by norm_num)⟩
  have hc : Continuous (Φ ∘ band c (1 / 2) (23 / 40)) :=
    hP.continuousOn.comp_continuous (contMDiff_band c _ _).continuous hsub
  have hi : Injective (Φ ∘ band c (1 / 2) (23 / 40)) := fun p q h =>
    injective_band c hr hrs (hP.injOn (hsub p) (hsub q) h)
  have hside : ∀ (t : unitInterval) (ρ : ℝ), (23 / 40 : ℝ) - (23 / 40 - 1 / 2) * t = ρ →
      band c (1 / 2) (23 / 40) '' {p | p.2 = t} = sphere c ρ := by
    intro t ρ hρ
    ext z
    constructor
    · rintro ⟨p, rfl, rfl⟩
      rw [mem_sphere_iff_norm, norm_band_sub c hr hrs, hρ]
    · intro hz
      rw [mem_sphere_iff_norm] at hz
      obtain ⟨p, hp⟩ : z ∈ range (band c (1 / 2) (23 / 40)) := by
        rw [range_band c hr hrs]
        constructor <;> nlinarith [t.2.1, t.2.2]
      refine ⟨p, Subtype.ext ?_, hp⟩
      have h := norm_band_sub c hr hrs p
      rw [hp, hz, ← hρ] at h
      linarith
  refine ⟨Φ ∘ band c (1 / 2) (23 / 40), (hc.isClosedEmbedding hi).isEmbedding, ?_, ?_⟩
  · rw [image_comp, hside 0 (23 / 40) (by norm_num)]
  · rw [image_comp, hside 1 (1 / 2) (by norm_num)]

/-- **The twist of a hole.**  Some homeomorphism fixing the boundary is the turn by `-2π` of the
collar of the hole, read through the parametrisation, and is a left-handed Dehn twist about a
circle which cobounds an annulus with the circle of the hole. -/
theorem exists_isLeftDehnTwist_collar [T2Space S] (hP : IsParam X k Φ) (hk : 2 ≤ k) {j : ℕ}
    (hj : j < k) :
    ∃ h : homeoGroup X.orientation (∅ : Set S),
      (∀ z ∈ modelDisc k, (h : S ≃ₜ S) (Φ z) = Φ ((holeTwist k j).symm z)) ∧
      ∃ c, CoboundAnnulus c (Φ '' sphere (holeCentre k j) (1 / 2)) ∧
        IsLeftDehnTwist X.orientation c (HomeoMod.mk h) := by
  have : CompactSpace S := X.compactSpace
  set c := holeCentre k j with hc
  set K := annulus c (1 / 2) (3 / 5)
  set K₁ := annulus c (11 / 20) (3 / 5)
  have hKd : K ⊆ modelDisc k := annulus_subset_modelDisc hk hj
  have hK₁r : K₁ ⊆ modelRegion k := fun z hz =>
    mem_modelRegion_of_collar hk hj (lt_of_lt_of_le (by norm_num) hz.1) hz.2
  have hrd : modelRegion k ⊆ modelDisc k := modelRegion_subset_modelDisc
  have hψK : ContinuousOn Φ K := hP.continuousOn.mono hKd
  have hiK : InjOn Φ K := hP.injOn.mono hKd
  obtain ⟨h₀, htw, hval, hid⟩ := exists_isLeftDehnTwist_turn X c (r := 11 / 20) (s := 3 / 5)
    (by norm_num) (by norm_num) isOpen_modelRegion hK₁r (hP.continuousOn.mono hrd)
    (hP.injOn.mono hrd) (fun z hz => hP.isInteriorPoint hk hz) hP.preserves
  have hopen : IsOpen (Φ '' {z | 1 / 2 < ‖z - c‖ ∧ ‖z - c‖ < 3 / 5}) := by
    have hsub : {z | 1 / 2 < ‖z - c‖ ∧ ‖z - c‖ < 3 / 5} ⊆ modelRegion k := fun z hz =>
      mem_modelRegion_of_collar hk hj hz.1 hz.2.le
    refine isOpen_image X.finrank_eq_two ?_ (hP.continuousOn.mono (hsub.trans hrd))
      (hP.injOn.mono (hsub.trans hrd)) fun z hz => hP.isInteriorPoint hk (hsub hz)
    exact (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  -- the two linear profiles and their difference
  set f : ℝ → ℝ := fun ρ => -2 * Real.pi * Planar.profile (1 / 2) (3 / 5) ρ with hf
  set f₁ : ℝ → ℝ := fun ρ => -2 * Real.pi * Planar.profile (11 / 20) (3 / 5) ρ with hf₁
  set δ : ℝ → ℝ := f - f₁ with hδ
  have hδc : Continuous δ := (continuous_const.mul (Planar.continuous_profile _ _)).sub
    (continuous_const.mul (Planar.continuous_profile _ _))
  have h1 : Circle.exp (-2 * Real.pi) = 1 := by
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  have hδr : δ (1 / 2) = 0 := by
    simp only [hδ, hf, hf₁, Pi.sub_apply]
    rw [Planar.profile_eq_one (by norm_num) le_rfl,
      Planar.profile_eq_one (by norm_num) (by norm_num), sub_self]
  have hδs : δ (3 / 5) = 0 := by
    simp only [hδ, hf, hf₁, Pi.sub_apply]
    rw [Planar.profile_eq_zero (by norm_num) le_rfl, Planar.profile_eq_zero (by norm_num) le_rfl,
      sub_self]
  have hur : ∀ u : unitInterval, Circle.exp (((u : ℝ) • δ) (1 / 2)) = 1 := fun u => by
    rw [Pi.smul_apply, hδr, smul_zero, Circle.exp_zero]
  have hus : ∀ u : unitInterval, Circle.exp (((u : ℝ) • δ) (3 / 5)) = 1 := fun u => by
    rw [Pi.smul_apply, hδs, smul_zero, Circle.exp_zero]
  let D : unitInterval → S ≃ₜ S := fun u =>
    carryHomeo hψK hiK hopen ((u : ℝ) • δ) (hδc.const_smul (u : ℝ)) (hur u) (hus u)
  have hDc : Continuous fun p : unitInterval × S => D p.1 p.2 :=
    continuous_carry_family hψK hiK hopen (fun u : unitInterval => (u : ℝ) • δ)
      ((continuous_subtype_val.comp continuous_fst).smul (hδc.comp continuous_snd)) hur hus
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => by
    show carry Φ c (1 / 2) (3 / 5) (((0 : unitInterval) : ℝ) • δ) x = x
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, carry_zero hiK]
  have hfix : ∀ u, ∀ x ∈ I.boundary S, D u x = x := by
    intro u x hx
    show carry Φ c (1 / 2) (3 / 5) _ x = x
    by_cases hxK : x ∈ Φ '' K
    · obtain ⟨z, hz, rfl⟩ := hxK
      rw [carry_apply hiK _ hz, rotate_eq_self]
      rcases hz.1.lt_or_eq with h | h
      · exact absurd hx (notMem_boundary
          (hP.isInteriorPoint hk (mem_modelRegion_of_collar hk hj h hz.2)))
      · rw [← h]
        exact hur u
    · exact carry_of_notMem _ hxK
  have hDm := Surface.mem_homeoGroup_of_isotopy (o := X.orientation) hDc hD0 hfix
  let d : homeoGroup X.orientation (∅ : Set S) := ⟨D 1, hDm 1⟩
  have hd : (HomeoMod.mk d : HomeoMod X.orientation (∅ : Set S)) = 1 := by
    refine (HomeoMod.mk_eq_mk_iff (f := 1).2 ?_).symm.trans (QuotientGroup.mk_one _)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D p.1 p.2, hDc⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hDm u, fun x => rfl⟩⟩
  refine ⟨d * h₀, fun z hz => ?_, _, coboundAnnulus_collar hP hk hj, ?_⟩
  · show carry Φ c (1 / 2) (3 / 5) (((1 : unitInterval) : ℝ) • δ) ((h₀ : S ≃ₜ S) (Φ z)) =
      Φ (Planar.turn c (-(2 * Real.pi)) (1 / 2) (3 / 5) z)
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul,
      show -(2 * Real.pi) = -2 * Real.pi by ring]
    by_cases hzK : z ∈ K
    · have hh₀ : (h₀ : S ≃ₜ S) (Φ z) = Φ (rotate c f₁ z) := by
        by_cases hz₁ : z ∈ K₁
        · rw [hval z hz₁, ← rotate_profile]
        · rw [hid _ fun ⟨w, hw, e⟩ => hz₁ (hP.injOn (hrd (hK₁r hw)) hz e ▸ hw), rotate_eq_self]
          have : ‖z - c‖ ≤ 11 / 20 := le_of_not_ge fun h => hz₁ ⟨h, hzK.2⟩
          simp only [hf₁, Planar.profile_eq_one (show (11 / 20 : ℝ) < 3 / 5 by norm_num) this,
            mul_one, h1]
      rw [hh₀, carry_apply hiK _ (rotate_mem_annulus _ hzK), rotate_rotate, hδ, sub_add_cancel,
        ← rotate_profile]
    · have hz₁ : z ∉ K₁ := fun h => hzK ⟨le_trans (by norm_num) h.1, h.2⟩
      rw [hid _ fun ⟨w, hw, e⟩ => hz₁ (hP.injOn (hrd (hK₁r hw)) hz e ▸ hw),
        carry_of_notMem _ fun ⟨w, hw, e⟩ => hzK (hP.injOn (hKd hw) hz e ▸ hw),
        Planar.turn_of_ge (by norm_num) (le_norm_sub_of_notMem_collar hj hz hzK)]
  · convert htw using 1
    · norm_num [hc]
    · show (QuotientGroup.mk (d * h₀) : HomeoMod X.orientation (∅ : Set S)) = HomeoMod.mk h₀
      rw [QuotientGroup.mk_mul]
      exact (congrArg (· * HomeoMod.mk h₀) hd).trans (one_mul _)

/-- The twist of a hole is a twist about a curve parallel to a boundary circle. -/
theorem exists_isLeftDehnTwist_holeTwist [T2Space S] (hP : IsParam X k Φ) (hk : 2 ≤ k) {j : ℕ}
    (hj : j < k) :
    ∃ h : homeoGroup X.orientation (∅ : Set S),
      (∀ z ∈ modelDisc k, (h : S ≃ₜ S) (Φ z) = Φ ((holeTwist k j).symm z)) ∧
      ∃ c d, IsBoundaryCircle I d ∧ CoboundAnnulus c d ∧
        IsLeftDehnTwist X.orientation c (HomeoMod.mk h) :=
  let ⟨h, hh, c, hc, ht⟩ := exists_isLeftDehnTwist_collar hP hk hj
  ⟨h, hh, c, _, hP.isBoundaryCircle hk (holeCircle_mem_modelCircles hj), hc, ht⟩

/-- The turn in the collar of a hole, read through the parametrisation, moves every class of
standard markings within its component of the graph of moves. -/
theorem exists_reachable_holeTwist [T2Space S] (hP : IsParam X k Φ) (hk : 2 ≤ k) {j : ℕ}
    (hj : j < k) :
    ∃ h : homeoGroup X.orientation (∅ : Set S),
      (∀ z ∈ modelDisc k, (h : S ≃ₜ S) (Φ z) = Φ (holeTwist k j z)) ∧
      ∀ a : StandardMarkingClass X, (planarMoveGraph X).Reachable a (classImage h a) := by
  obtain ⟨t, ht, c, d, hd, hcd, htw⟩ := exists_isLeftDehnTwist_holeTwist hP hk hj
  refine ⟨t⁻¹, fun z hz => ?_, fun a => ?_⟩
  · show (t : S ≃ₜ S).symm (Φ z) = _
    rw [Homeomorph.symm_apply_eq, ht _ ?_, Homeomorph.symm_apply_apply]
    exact turn_mem_modelDisc hk hj _ hz
  · obtain ⟨M, hM, -⟩ := (classImage t⁻¹ a).2
    have h := reachable_classImage_of_isLeftDehnTwist
      (SimpleGraph.Reachable.refl (classImage t⁻¹ a))
      hM (Or.inr ⟨d, hd, hcd⟩) htw
    rw [← classImage_mul, mul_inv_cancel, classImage_one] at h
    exact h.symm

end BordismPresentation.GenusZero
