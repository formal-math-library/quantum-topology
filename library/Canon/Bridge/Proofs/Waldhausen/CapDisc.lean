/-
The cap of a reducing cut as an open disc of the surface of the summand.
-/
import Canon.Bridge.Proofs.Waldhausen.CapChart
import Canon.Bridge.Proofs.Waldhausen.ReducingCut
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The cap of a reducing cut

Above the middle plane and below a height `t` the edge of the cut is the cap: an open disc of the
surface of the summand, with one point on the axis.  A compact set that is an open disc and one
point more is a sphere.

## Main definitions

* `WaldhausenSphere.ReducingCut.cap t`: the cap below the height `t`.

## Main results

* `WaldhausenSphere.ReducingCut.exists_centre`: the point of the axis, and its uniqueness.
* `WaldhausenSphere.ReducingCut.nonempty_homeomorph_cap`: the cap is a plane.
* `WaldhausenSphere.nonempty_homeomorph_sphere_of_plane`: a plane and a point more.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- A compact set that is a plane and one point more is a sphere. -/
theorem nonempty_homeomorph_sphere_of_plane {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {P : Set Y} (hP : IsCompact P) {p : Y} (hp : p ∈ P) (e : ℂ ≃ₜ ↥(P \ {p})) :
    Nonempty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  let f : ℂ → P := fun z => ⟨e z, (e z).2.1⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.inclusion (sdiff_subset (s := P) (t := {p}))).comp e.isEmbedding
  have hr : range f = {⟨p, hp⟩}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ hz
      exact (e z).2.2 (congrArg Subtype.val hz)
    · exact fun hx => ⟨e.symm ⟨x, x.2, fun h => hx (Subtype.ext h)⟩, Subtype.ext (by simp [f])⟩
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq _ f hf hr).symm.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp))⟩

namespace ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  (R : ReducingCut h)

/-- The edge of the cut above the middle plane and below the height `t`. -/
def cap (t : ℝ) : Set N :=
  R.chart '' {p : ℂ × ℝ | 0 < p.2 ∧ p.2 < t ∧ handleModel R.τ p = 0}

/-- The model is positive only inside the cylinder. -/
theorem norm_le_one {p : ℂ × ℝ} (hp : 0 ≤ handleModel R.τ p) : ‖p.1‖ ≤ 1 := by
  nlinarith [hp.trans (handleModel_le R.τ p), norm_nonneg p.1]

/-- The zeros of the model at heights in the taller slab lie in the chart. -/
theorem mem_source_of_eq_zero {p : ℂ × ℝ} (h₀ : |p.2| ≤ R.T) (hp : handleModel R.τ p = 0) :
    p ∈ R.chart.source :=
  R.mem_source ((R.norm_le_one hp.ge).trans (by linarith [R.T_pos])) h₀

/-- The cap lies in the edge of the summand. -/
theorem cap_subset {f : N → ℝ} (hs : R.IsSummand f) {t : ℝ} (ht : t ≤ R.T) :
    R.cap t ⊆ {x | f x = 0} := by
  rintro _ ⟨p, ⟨h0, h1, h2⟩, rfl⟩
  have hsrc := R.mem_source_of_eq_zero (by rw [abs_of_pos h0]; linarith) h2
  exact hs.eq_zero (R.mem_side h0 (h1.le.trans ht) h2.ge)
    ((R.isHandleCut.eq_zero_iff_chart p hsrc).2 h2)

/-- The cylinder above the cut lies in both surfaces. -/
theorem eq_zero_of_rim {f : N → ℝ} (hs : R.IsSummand f) {p : ℂ × ℝ} (hp : ‖p.1‖ = 1)
    (h₀ : R.τ ≤ p.2) (h₁ : p.2 ≤ R.T) : f (R.chart p) = 0 ∧ h (R.chart p) = 0 := by
  have hpos : 0 < p.2 := R.τ_pos.trans_le h₀
  have hm : handleModel R.τ p = 0 := by
    rw [handleModel_of_le R.τ_pos (by rwa [abs_of_pos hpos]), hp, one_pow, sub_self]
  have hsrc := R.mem_source_of_eq_zero (by rwa [abs_of_pos hpos]) hm
  exact ⟨hs.eq_zero (R.mem_side hpos h₁ hm.ge) ((R.isHandleCut.eq_zero_iff_chart p hsrc).2 hm),
    (R.isMeridianChart.eq_zero_iff p hsrc).2 hp⟩

/-- The cap meets the axis in exactly one point, below the height of the cut, and the axis below
it is outside. -/
theorem exists_centre : ∃ σ ∈ Ioo 0 R.τ, handleModel R.τ (0, σ) = 0 ∧
    (∀ s, |s| ≤ σ → handleModel R.τ (0, s) ≤ 0) ∧
    ∀ p : ℂ × ℝ, p.1 = 0 → 0 < p.2 → p.2 < R.T → handleModel R.τ p = 0 → p = (0, σ) := by
  have hτ := R.τ_pos
  have hc : Continuous fun s : ℝ => handleModel R.τ ((0 : ℂ), s) :=
    (contDiff_handleModel R.τ).continuous.comp (by fun_prop)
  have h1 : handleModel R.τ ((0 : ℂ), R.τ) = 1 := by
    rw [handleModel_of_le hτ (by simp [abs_of_pos hτ])]
    simp
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Ioo hτ.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (handleModel R.τ (0, 0)) (handleModel R.τ (0, R.τ)) from
      ⟨handleModel_neg 0, h1 ▸ one_pos⟩)
  refine ⟨σ, hσ, hσ0, fun s hs => hσ0 ▸ handleModel_le_handleModel le_rfl
    (hs.trans (le_abs_self σ)), fun p hp h0 hT hm => ?_⟩
  obtain ⟨X, hXs, hX, -⟩ := exists_capChart (T := R.T) hτ
  refine X.injOn (by rw [hXs]; exact ⟨h0, hT, by simp [hp]; linarith [R.T_pos], by linarith⟩)
    (by rw [hXs]; exact ⟨hσ.1, hσ.2.trans R.lt, by simp; linarith [R.T_pos],
      hσ0.trans_lt (by norm_num)⟩) ?_
  rw [hX, hX, hm, show handleModel R.τ (0, σ) = 0 from hσ0, hp, smul_zero, smul_zero]

/-- The cap is a plane. -/
theorem nonempty_homeomorph_cap {t : ℝ} (h₀ : R.τ < t) (h₁ : t ≤ R.T) :
    Nonempty (ℂ ≃ₜ R.cap t) := by
  have hτ := R.τ_pos
  obtain ⟨X, hXs, hX, -⟩ := exists_capChart (T := R.T) hτ
  have hr : (0 : ℝ) < Real.exp t := Real.exp_pos t
  set D := {p : ℂ × ℝ | 0 < p.2 ∧ p.2 < t ∧ handleModel R.τ p = 0}
  have hDs : ∀ p ∈ D, p ∈ R.chart.source ∧ p ∈ X.source := fun p hp => by
    refine ⟨R.mem_source_of_eq_zero (by rw [abs_of_pos hp.1]; linarith [hp.2.1]) hp.2.2, ?_⟩
    rw [hXs]
    exact ⟨hp.1, hp.2.1.trans_le h₁, (R.norm_le_one hp.2.2.ge).trans_lt (by linarith [R.T_pos]),
      hp.2.2.trans_lt (by norm_num)⟩
  have hnorm : ∀ p ∈ D, Real.exp p.2 • p.1 ∈ ball (0 : ℂ) (Real.exp t) := fun p hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp p.2 * ‖p.1‖ ≤ Real.exp p.2 * 1 :=
          mul_le_mul_of_nonneg_left (R.norm_le_one hp.2.2.ge) (Real.exp_pos _).le
      _ < Real.exp t := by rw [mul_one]; exact Real.exp_lt_exp.2 hp.2.1
  have hback : ∀ q ∈ ball (0 : ℂ) (Real.exp t), (q, (0 : ℝ)) ∈ X.target ∧ X.symm (q, 0) ∈ D :=
    fun q hq => by
    have hc : Continuous fun u : ℝ => handleModel R.τ (Real.exp (-u) • q, u) :=
      (contDiff_handleModel R.τ).continuous.comp (by fun_prop)
    have he : 0 < handleModel R.τ (Real.exp (-t) • q, t) := by
      rw [handleModel_of_le hτ (by rw [abs_of_pos (hτ.trans h₀)]; exact h₀.le), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, sub_pos, sq_lt_one_iff_abs_lt_one,
        abs_of_nonneg (by positivity), Real.exp_neg, ← div_eq_inv_mul, div_lt_one hr]
      exact mem_ball_zero_iff.1 hq
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo (hτ.trans h₀).le hc.continuousOn
      (show (0 : ℝ) ∈ Ioo (handleModel R.τ (Real.exp (-0) • q, 0))
        (handleModel R.τ (Real.exp (-t) • q, t)) from ⟨handleModel_neg _, he⟩)
    have hp : ((Real.exp (-u) • q, u) : ℂ × ℝ) ∈ D := ⟨hu.1, hu.2, hu0⟩
    have hXp : X (Real.exp (-u) • q, u) = (q, 0) := by
      rw [hX, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
        show handleModel R.τ (Real.exp (-u) • q, u) = 0 from hu0]
    have hs := (hDs _ hp).2
    exact ⟨hXp ▸ X.map_source hs, by rw [← hXp, X.left_inv hs]; exact hp⟩
  have hmem : ∀ x ∈ R.cap t, x ∈ R.chart.target ∧ R.chart.symm x ∈ D := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨R.chart.map_source (hDs p hp).1, by rwa [R.chart.left_inv (hDs p hp).1]⟩
  let E : ball (0 : ℂ) (Real.exp t) ≃ₜ R.cap t :=
    { toFun := fun q => ⟨R.chart (X.symm (q, 0)), mem_image_of_mem _ (hback q q.2).2⟩
      invFun := fun x => ⟨_, hnorm _ (hmem x x.2).2⟩
      left_inv := fun q => Subtype.ext (by
        obtain ⟨h1, h2⟩ := hback q q.2
        simp only [R.chart.left_inv (hDs _ h2).1]
        exact congrArg Prod.fst ((hX _).symm.trans (X.right_inv h1)))
      right_inv := fun x => Subtype.ext (by
        obtain ⟨h1, h2⟩ := hmem x x.2
        dsimp only
        rw [← show X (R.chart.symm x) = (_, (0 : ℝ)) by rw [hX, h2.2.2],
          X.left_inv (hDs _ h2).2, R.chart.right_inv h1])
      continuous_toFun := (R.chart.continuousOn.comp_continuous
        (X.continuousOn_symm.comp_continuous (continuous_subtype_val.prodMk (continuous_const (y
            := (0 : ℝ))))
          fun (q : ball (0 : ℂ) (Real.exp t)) => (hback q q.2).1) fun (q : ball (0 : ℂ) (Real.exp
            t)) =>
            (hDs _ (hback q q.2).2).1).subtype_mk _
      continuous_invFun := by
        have hsymm : Continuous fun x : R.cap t => R.chart.symm x :=
          R.chart.continuousOn_symm.comp_continuous continuous_subtype_val fun x => (hmem x x.2).1
        exact ((Real.continuous_exp.comp (continuous_snd.comp hsymm)).smul
          (continuous_fst.comp hsymm)).subtype_mk _ }
  exact ⟨(Homeomorph.unitBall.trans (((Homeomorph.smulOfNeZero (Real.exp t) hr.ne').subtype
    fun z => by
      simp [mul_lt_iff_lt_one_right hr] :
      ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) (Real.exp t)))).trans E⟩

end ReducingCut

end WaldhausenSphere
