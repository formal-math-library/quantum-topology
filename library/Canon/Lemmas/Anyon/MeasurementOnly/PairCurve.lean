/-
The pairs of a braid and an index are the curves around two of the points.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.HalfTwist
import Canon.Lemmas.Braid.PairCircleExistence

/-!
# The curves of pairwise measurements

A pair `(g, j)` of a braid and an index stands for the curve in the disc that `g` makes of the small
circle around the points `j` and `j + 1`.  Every simple closed curve around two of the points is
given by a pair, two pairs give isotopic curves exactly when they have one half twist
`g σ_j g⁻¹`, and a curve has exactly one projection.

## Main results

* `Anyon.PairCurve.exists_isCurve`: every curve around two points is given by a pair.
* `Anyon.PairCurve.exists_curve`, `Anyon.PairCurve.IsCurve.isJordanCurve`: every pair gives one.
* `Anyon.PairCurve.isotopic_iff`: pairs of isotopic curves.
* `Anyon.existsUnique_curveProj`: the projection of a curve.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Metric

open Braid (BraidGroup DiscBraidGroup discHomeoGroup halfTwist pairCircle punctures
  standardCoord standardMid standardPunctures)
open Braid.BraidGroup (σ)

namespace Anyon

namespace PairCurve

variable {N : ℕ}

/-- `J` is a curve given by the pair `(g, j)`: a homeomorphism of the disc that keeps the points and
has the braid `g` carries the circle around the points `j` and `j + 1` to `J`.  The braid of a
homeomorphism is read off by the isomorphism that sends the generators to the half twists. -/
def IsCurve (γ : PairCurve N) (J : Set ℂ) : Prop :=
  ∃ (f : BraidGroup N →* DiscBraidGroup (standardPunctures N))
    (φ : discHomeoGroup (standardPunctures N)),
    (∀ i, f (σ i) = QuotientGroup.mk (halfTwist N i)) ∧ f γ.1 = QuotientGroup.mk φ ∧
      (fun z => (φ.1 z : ℂ)) '' pairCircle N γ.2 = J

/-- **Every simple closed curve around two of the points is given by a pair.** -/
theorem exists_isCurve {J : Set ℂ} (hJ : Jordan.IsJordanCurve J) (hJ1 : J ⊆ ball 0 1)
    (hJP : Disjoint J (punctures (standardPunctures N)))
    (h2 : (Jordan.inside J ∩ punctures (standardPunctures N)).ncard = 2) :
    ∃ γ : PairCurve N, γ.IsCurve J := by
  have hN : 2 ≤ N := by
    rw [← h2]
    refine (Set.ncard_le_ncard Set.inter_subset_right (Braid.finite_punctures _)).trans ?_
    have e : punctures (standardPunctures N) =
        Set.range fun j : Fin N => (Braid.standardCoord N j : ℂ) :=
      Set.ext fun w => Braid.mem_punctures_standardPunctures
    rw [e, ← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  obtain ⟨φ, hφ⟩ := Braid.exists_image_pairCircle_eq hJ hJ1 hJP h2 ⟨0, by omega⟩
  obtain ⟨f, hf, hσ⟩ := Braid.exists_braidGroup_hom_bijective N
  obtain ⟨g, hg⟩ := hf.2 (QuotientGroup.mk φ)
  exact ⟨(g, ⟨0, by omega⟩), f, φ, hσ, hg, hφ⟩

/-- **Every pair gives a curve.** -/
theorem exists_curve (γ : PairCurve N) : ∃ J : Set ℂ, γ.IsCurve J := by
  obtain ⟨f, -, hσ⟩ := Braid.exists_braidGroup_hom_bijective N
  obtain ⟨φ, hφ⟩ := QuotientGroup.mk_surjective (f γ.1)
  exact ⟨_, f, φ, hσ, hφ.symm, rfl⟩

/-- The curves of the pairs are simple closed curves around two of the points. -/
theorem IsCurve.isJordanCurve {γ : PairCurve N} {J : Set ℂ} (h : γ.IsCurve J) :
    Jordan.IsJordanCurve J ∧ J ⊆ ball 0 1 ∧ Disjoint J (punctures (standardPunctures N)) ∧
      (Jordan.inside J ∩ punctures (standardPunctures N)).ncard = 2 := by
  obtain ⟨-, φ, -, -, rfl⟩ := h
  have hj := γ.2.isLt
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set m : ℂ := ((standardMid N γ.2 : ℝ) : ℂ) with hm
  set ρ : ℝ := 2 / ((N : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hB : ∀ z ∈ closedBall m ρ, z ∈ ball (0 : ℂ) 1 := fun z hz => by
    have h3 := Braid.norm_standardMid_add_le hj (le_refl (3 / ((N : ℝ) + 1)))
    have h4 : ρ < 3 / ((N : ℝ) + 1) := by rw [hρdef]; gcongr; norm_num
    have h5 := norm_sub_norm_le z m
    have h6 := mem_closedBall_iff_norm.1 hz
    rw [mem_ball_zero_iff]
    linarith
  have hx : ∀ x : ℂ, ‖m + ρ * x - m‖ = ρ * ‖x‖ := fun x => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hx' : ∀ x ∈ closedBall (0 : ℂ) 1, m + ρ * x ∈ closedBall m ρ := fun x h => by
    rw [mem_closedBall_iff_norm, hx]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 h)
  have hs : ∀ z : ℂ, m + ρ * ((z - m) / ρ) = z := fun z => by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel]
  have hs' : ∀ z : ℂ, ‖(z - m) / ρ‖ = ‖z - m‖ / ρ := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  -- the curve is the rim of an embedded disc
  let F : closedBall (0 : ℂ) 1 → ℂ := fun x =>
    φ.1 ⟨m + ρ * x, ball_subset_closedBall (hB _ (hx' x x.2))⟩
  have hFc : Continuous F := continuous_subtype_val.comp
    (φ.1.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  have hFi : Function.Injective F := fun x y e => by
    have e := congrArg Subtype.val (φ.1.injective (Subtype.ext e))
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel e))
  classical
  let δ : ℂ → ℂ := fun x => if h : x ∈ closedBall (0 : ℂ) 1 then F ⟨x, h⟩ else 0
  have hδ : ∀ x (h : x ∈ closedBall (0 : ℂ) 1), δ x = F ⟨x, h⟩ := fun x h => dif_pos h
  have hc : ContinuousOn δ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hFc.congr fun x => (hδ x x.2).symm
  have hi : Set.InjOn δ (closedBall 0 1) := fun x h y h' e => by
    rw [hδ x h, hδ y h'] at e
    exact congrArg Subtype.val (hFi e)
  have hJ : (fun z => (φ.1 z : ℂ)) '' pairCircle N γ.2 = δ '' sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖((z : ℂ) - m) / ρ‖ = 1 := by
        rw [hs', show ‖(z : ℂ) - m‖ = ρ from hz, div_self hρ.ne']
      refine ⟨((z : ℂ) - m) / ρ, mem_sphere_zero_iff_norm.2 hz1, ?_⟩
      rw [hδ _ (mem_closedBall_zero_iff.2 hz1.le)]
      exact congrArg (fun z => (φ.1 z : ℂ)) (Subtype.ext (hs z))
    · rintro ⟨x, hx1, rfl⟩
      rw [hδ x (sphere_subset_closedBall hx1)]
      refine ⟨_, ?_, rfl⟩
      change ‖m + ρ * x - m‖ = ρ
      rw [hx, mem_sphere_zero_iff_norm.1 hx1, mul_one]
  have hφ1 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 →
      (φ.1 z : ℂ) ∈ ball (0 : ℂ) 1 := fun z hz => by
    by_contra hc
    have h1 : ‖(φ.1 z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 (φ.1 z).2)
      (not_lt.1 fun h => hc (mem_ball_zero_iff.2 h))
    rw [φ.1.injective (φ.2.1 _ h1)] at h1
    exact absurd (mem_ball_zero_iff.1 hz) h1.not_lt
  have hP := Braid.closedBall_inter_punctures (n := N) hj
  have hin : ∀ z ∈ closedBall m ρ ∩ punctures (standardPunctures N), ‖z - m‖ < ρ := fun z hz => by
    rw [hP] at hz
    rw [hm, hρdef]
    rcases hz with rfl | rfl <;> rw [Braid.norm_standardCoord_sub_standardMid] <;> gcongr <;>
      push_cast <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨hJ ▸ (Jordan.isJordanCurve_image_sphere hc hi).1, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hφ1 z (hB z (mem_closedBall_iff_norm.2 (le_of_eq hz)))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    have h' : (z : ℂ) ∈ closedBall m ρ ∩ punctures (standardPunctures N) :=
      ⟨mem_closedBall_iff_norm.2 (le_of_eq hz), (φ.2.2 z).1 h⟩
    exact absurd hz (hin z h').ne
  · have e : Jordan.inside (δ '' sphere 0 1) ∩ punctures (standardPunctures N) =
        (fun z => (φ.1 z : ℂ)) '' {z | (z : ℂ) ∈ ball m ρ ∩ punctures (standardPunctures N)} := by
      rw [Jordan.inside_image_sphere hc hi]
      ext w
      constructor
      · rintro ⟨⟨x, hx1, rfl⟩, h⟩
        rw [hδ x (ball_subset_closedBall hx1)] at h ⊢
        refine ⟨_, ⟨?_, (φ.2.2 _).1 h⟩, rfl⟩
        rw [mem_ball_iff_norm, hx]
        exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hx1)
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        have hz1 : ‖((z : ℂ) - m) / ρ‖ < 1 := by
          rw [hs', div_lt_one hρ]
          exact mem_ball_iff_norm.1 hz
        refine ⟨⟨((z : ℂ) - m) / ρ, mem_ball_zero_iff.2 hz1, ?_⟩, (φ.2.2 z).2 h⟩
        rw [hδ _ (mem_closedBall_zero_iff.2 hz1.le)]
        exact congrArg (fun z => (φ.1 z : ℂ)) (Subtype.ext (hs z))
    have e' : Subtype.val '' {z : closedBall (0 : ℂ) 1 |
        (z : ℂ) ∈ ball m ρ ∩ punctures (standardPunctures N)} =
          {(standardCoord N γ.2 : ℂ), (standardCoord N (γ.2 + 1) : ℂ)} := by
      rw [← hP]
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ball_subset_closedBall hz.1, hz.2⟩
      · exact fun hz => ⟨⟨z, ball_subset_closedBall (hB z hz.1)⟩,
          ⟨mem_ball_iff_norm.2 (hin z hz), hz.2⟩, rfl⟩
    rw [hJ, e, Set.ncard_image_of_injective _ fun x y h => φ.1.injective (Subtype.ext h),
      ← Set.ncard_image_of_injective _ Subtype.val_injective, e', Set.ncard_pair]
    intro h
    have h' := Complex.ofReal_injective h
    rw [standardCoord, standardCoord, div_left_inj' hN.ne'] at h'
    push_cast at h'
    linarith

/-- **Two pairs give isotopic curves exactly when they have one half twist.** -/
theorem isotopic_iff {γ γ' : PairCurve N} {J J' : Set ℂ} (h : γ.IsCurve J) (h' : γ'.IsCurve J') :
    (∃ k ∈ Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures N)),
        (fun z => (k.1 z : ℂ)) '' {z | (z : ℂ) ∈ J} = J') ↔
      γ.1 * σ γ.2 * γ.1⁻¹ = γ'.1 * σ γ'.2 * γ'.1⁻¹ := by
  obtain ⟨f, φ, hσ, hφ, rfl⟩ := h
  obtain ⟨f', φ', hσ', hφ', rfl⟩ := h'
  obtain rfl : f = f' := PresentedGroup.ext fun i => (hσ i).trans (hσ' i).symm
  rw [← Braid.exists_isotopy_image_pairCircle_iff hσ hφ hφ']
  have e : ∀ (ψ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (S : Set (closedBall (0 : ℂ) 1)),
      (fun z => (ψ z : ℂ)) '' S = Subtype.val '' (ψ '' S) := fun ψ S => Set.image_comp _ _ _
  refine exists_congr fun k => and_congr_right fun _ => ?_
  have e1 : {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ (fun z => (φ.1 z : ℂ)) '' pairCircle N γ.2} =
      φ.1 '' pairCircle N γ.2 := by
    rw [e φ.1]
    exact Set.preimage_image_eq _ Subtype.val_injective
  rw [e1, e k.1, e φ'.1, Subtype.val_injective.image_injective.eq_iff]

end PairCurve

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- **A curve has exactly one projection**: for each outcome and all charges of the points, the
pairs that give a simple closed curve around two of the points have one and the same projection. -/
theorem existsUnique_curveProj {N : ℕ} {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hJ1 : J ⊆ ball 0 1) (hJP : Disjoint J (punctures (standardPunctures N)))
    (h2 : (Jordan.inside J ∩ punctures (standardPunctures N)).ncard = 2) (z : SimpleClass C)
    (x : Fin N → C) :
    ∃! p : chargeObj x ⟶ chargeObj x, ∀ γ : PairCurve N, γ.IsCurve J → curveProj z γ x = p := by
  obtain ⟨γ, hγ⟩ := PairCurve.exists_isCurve hJ hJ1 hJP h2
  refine ⟨curveProj z γ x, fun γ' hγ' => curveProj_eq_of_halfTwist_eq
    ((PairCurve.isotopic_iff hγ' hγ).1 ⟨1, one_mem _, ?_⟩) z x, fun p hp => (hp γ hγ).symm⟩
  ext w
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hw => ⟨⟨w, ball_subset_closedBall (hJ1 hw)⟩, hw, rfl⟩⟩

end Anyon
