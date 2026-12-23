/-
Round balls of Euclidean space and the diffeomorphisms which move two or three of them.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoBalls
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundModel
import Canon.Lemmas.Bordism.BallMinusTwoBalls
import Canon.Lemmas.Bordism.GluckCriterion.FusionTube
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Round balls

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.hom c s`, `mirror c s`: the affine parametrisations,
  positive and
  negative, of the round ball of radius `s` about `c`.
* `BordismB.HandleCalculus.RoundAlgebra.IsRound γ c s`: `γ` is such a parametrisation.
* `BordismB.HandleCalculus.RoundAlgebra.IsMove h`: `h` is an orientation-preserving diffeomorphism
  of `ℝⁿ`
  supported in the open unit ball.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.exists_isMove_two`, `exists_isMove_three`: the disc theorem
  for two and
  for three round balls.
-/

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

variable {n : ℕ}

/-- The map `v ↦ c + s • v`. -/
def hom (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  c + s • v

variable [NeZero n]

/-- The reflection in the hyperplane orthogonal to the first axis. -/
def flipAxis : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ.reflection

/-- The map `v ↦ c + s • v̄`, with `v̄` the mirror image of `v`. -/
def mirror (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  c + s • flipAxis v

/-- The point `a` of the first axis. -/
abbrev pt (a : ℝ) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 a

/-- The distance between two points of the first axis. -/
theorem dist_pt (a b : ℝ) : dist (pt a : EuclideanSpace ℝ (Fin n)) (pt b) = |a - b| := by
  rw [dist_eq_norm, pt, pt, ← PiLp.single_sub, PiLp.norm_single 2 (fun _ : Fin n => ℝ),
    Real.norm_eq_abs]

/-- The origin on the first axis. -/
theorem pt_zero : (pt 0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [pt]

/-- The norm of a point of the first axis. -/
theorem norm_pt (a : ℝ) : ‖(pt a : EuclideanSpace ℝ (Fin n))‖ = |a| := by
  rw [pt, PiLp.norm_single 2 (fun _ : Fin n => ℝ), Real.norm_eq_abs]

/-- A map which multiplies distances from a centre and is onto. -/
def IsRound (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Prop :=
  0 < s ∧ (∀ v, dist (γ v) c = s * ‖v‖) ∧ Surjective γ

omit [NeZero n] in
/-- The homothety is round. -/
theorem isRound_hom (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    IsRound (hom c s) c s :=
  ⟨hs, fun v => by
    rw [hom, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le],
    fun x => ⟨s⁻¹ • (x - c), by simp [hom, smul_smul, hs.ne']⟩⟩

/-- The mirrored homothety is round. -/
theorem isRound_mirror (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    IsRound (mirror c s) c s :=
  ⟨hs, fun v => by
    rw [mirror, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le,
      LinearIsometryEquiv.norm_map],
    fun x => ⟨flipAxis.symm (s⁻¹ • (x - c)), by
      simp only [mirror, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs.ne',
        one_smul, add_sub_cancel]⟩⟩

omit [NeZero n] in
/-- The image of a set given by the radius. -/
theorem IsRound.image_setOf {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : IsRound γ c s) (S : Set ℝ) :
    γ '' {v | ‖v‖ ∈ S} = {x | dist x c / s ∈ S} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    show dist (γ v) c / s ∈ S
    rwa [h.2.1, mul_div_cancel_left₀ _ h.1.ne']
  · obtain ⟨v, rfl⟩ := h.2.2 x
    refine ⟨v, ?_, rfl⟩
    have hx' : dist (γ v) c / s ∈ S := hx
    rwa [h.2.1, mul_div_cancel_left₀ _ h.1.ne'] at hx'

omit [NeZero n] in
/-- The image of an open ball. -/
theorem IsRound.image_ball {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : IsRound γ c s) :
    γ '' Metric.ball 0 1 = Metric.ball c s := by
  rw [show Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 = {v | ‖v‖ ∈ Iio 1} from
    Set.ext fun v => mem_ball_zero_iff, h.image_setOf]
  ext x
  exact div_lt_one h.1

omit [NeZero n] in
/-- The image of a closed ball. -/
theorem IsRound.image_closedBall {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : IsRound γ c s) :
    γ '' Metric.closedBall 0 1 = Metric.closedBall c s := by
  rw [show Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = {v | ‖v‖ ∈ Iic 1} from
    Set.ext fun v => mem_closedBall_zero_iff, h.image_setOf]
  ext x
  exact div_le_one h.1

omit [NeZero n] in
/-- The image of the unit sphere. -/
theorem IsRound.image_sphere {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : IsRound γ c s) :
    γ '' Metric.sphere 0 1 = Metric.sphere c s := by
  rw [show Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = {v | ‖v‖ ∈ ({1} : Set ℝ)} from
    Set.ext fun v => mem_sphere_zero_iff_norm, h.image_setOf]
  ext x
  exact div_eq_one_iff_eq h.1.ne'

omit [NeZero n] in
/-- The homothety is a positive embedding. -/
theorem isEmb_hom (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    IsEmb (Manifold.Orientation.euclidean n) (hom c s) :=
  Manifold.homothety_translate_spec c hs

omit [NeZero n] in
/-- The composite of two embeddings, the first positive. -/
theorem IsEmb.comp {o' : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsEmb (Manifold.Orientation.euclidean n) g) (hf : IsEmb o' f)
    (ho : ∀ v, o'.PreservesAt o' g v) : IsEmb o' (g ∘ f) :=
  ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hf.1 v) (hg.1 _), hg.2.1.comp hf.2.1,
    fun v => Manifold.Orientation.PreservesAt.comp (ho _) (hf.2.2 v)
      ((hg.1 _).contMDiffAt.mdifferentiableAt (by simp))
      ((hf.1 v).contMDiffAt.mdifferentiableAt (by simp))⟩

omit [NeZero n] in
/-- The composite of two positive embeddings. -/
theorem IsEmb.comp_pos {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsEmb (Manifold.Orientation.euclidean n) g)
    (hf : IsEmb (Manifold.Orientation.euclidean n) f) :
    IsEmb (Manifold.Orientation.euclidean n) (g ∘ f) :=
  hg.comp hf hg.2.2

omit [NeZero n] in
/-- A positive embedding after a negative one is negative. -/
theorem IsEmb.comp_neg {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsEmb (Manifold.Orientation.euclidean n) g)
    (hf : IsEmb (-Manifold.Orientation.euclidean n) f) :
    IsEmb (-Manifold.Orientation.euclidean n) (g ∘ f) :=
  hg.comp hf fun v => (hg.2.2 v).neg

/-- The reflection is a negative embedding. -/
theorem isEmb_flipAxis :
    IsEmb (-Manifold.Orientation.euclidean n)
      (flipAxis : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine ⟨flipAxis.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph, flipAxis.injective,
    fun v => Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_⟩
  have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simp
  rw [show fderiv ℝ (flipAxis : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) v =
      ((flipAxis (n := n)).toLinearEquiv.toLinearMap.toContinuousLinearMap) from
    (flipAxis (n := n)).toLinearEquiv.toLinearMap.toContinuousLinearMap.fderiv]
  show LinearMap.det (flipAxis (n := n)).toLinearEquiv.toLinearMap < 0
  rw [flipAxis]
  refine (Submodule.det_reflection _).trans_lt ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hne]
  norm_num

/-- The mirrored homothety is a negative embedding. -/
theorem isEmb_mirror (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    IsEmb (-Manifold.Orientation.euclidean n) (mirror c s) :=
  (isEmb_hom c hs).comp_neg isEmb_flipAxis

/-- An orientation-preserving diffeomorphism of `ℝⁿ` supported in the open unit ball. -/
def IsMove (h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) : Prop :=
  (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n) h ∧
    ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x = x

omit [NeZero n] in
/-- A move is a positive embedding. -/
theorem IsMove.isEmb {h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hh : IsMove h) : IsEmb (Manifold.Orientation.euclidean n) h :=
  ⟨h.isLocalDiffeomorph, h.injective, hh.1⟩

omit [NeZero n] in
/-- A move keeps the open unit ball. -/
theorem IsMove.mapsTo {h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hh : IsMove h) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    h x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  by_contra hc
  have e : h x = x := h.injective (hh.2 _ hc)
  exact hc (e.symm ▸ hx)

omit [NeZero n] in
/-- A move keeps the closed unit ball. -/
theorem IsMove.image_closedBall
    {h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)} (hh : IsMove h) :
    h '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact ball_subset_closedBall (hh.mapsTo hb)
    · rwa [hh.2 x hb]
  · obtain ⟨x, hxy⟩ := h.surjective y
    have hxy' : h x = y := hxy
    refine ⟨x, ?_, hxy'⟩
    by_contra hc
    rw [← hxy', hh.2 x fun hb => hc (ball_subset_closedBall hb)] at hy
    exact hc hy

omit [NeZero n] in
/-- Composites of moves. -/
theorem IsMove.trans {g h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hg : IsMove g) (hh : IsMove h) : IsMove (g.trans h) :=
  ⟨hh.1.comp hg.1 (h.contMDiff.mdifferentiable (by simp)) (g.contMDiff.mdifferentiable (by simp)),
    fun x hx => (congrArg h (hg.2 x hx)).trans (hh.2 x hx)⟩

omit [NeZero n] in
/-- Inverses of moves. -/
theorem IsMove.symm {g : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hg : IsMove g) : IsMove g.symm :=
  ⟨hg.1.diffeomorph_symm, fun x hx =>
    (congrArg g.symm (hg.2 x hx).symm).trans (g.symm_apply_apply x)⟩

omit [NeZero n] in
/-- An embedded ball agreeing with a round one on the unit ball, and with image in twice it. -/
theorem exists_ball_round (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    ∃ b, IsEmb (Manifold.Orientation.euclidean n) b ∧ range b ⊆ Metric.ball c (2 * s) ∧
      ∀ v, ‖v‖ ≤ 1 → b v = hom c s v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨σ, hd, hi, ho, hσ, hσ1⟩ := Manifold.exists_ballShrink (n := k)
  refine ⟨hom c s ∘ σ, (isEmb_hom c hs).comp_pos ⟨hd, hi, ho⟩, range_subset_iff.2 fun v => ?_,
    fun v hv => congrArg (hom c s) (hσ1 v hv)⟩
  rw [mem_ball, comp_apply, (isRound_hom c hs).2.1, mul_comm 2 s]
  exact mul_lt_mul_of_pos_left (hσ v) hs

omit [NeZero n] in
/-- A ball of twice a radius lies in the unit ball. -/
theorem ball_subset_unit {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : ‖c‖ + 2 * s ≤ 1) :
    Metric.ball c (2 * s) ⊆ Metric.ball 0 1 :=
  Metric.ball_subset_ball' (by rw [dist_zero_right]; linarith)

/-- The open shell less a closed ball is connected. -/
theorem isPreconnected_shell_diff_closedBall (hn : 2 ≤ n) {a r s : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (has : |a| + s < 1) :
    IsPreconnected ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.closedBall 0 r) \
      Metric.closedBall (pt a) s) := by
  have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := fun h => by simpa using congrArg Fin.val h
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1 with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, PiLp.norm_single 2 (fun _ : Fin n => ℝ), norm_one]
  have hav : inner ℝ (pt a : EuclideanSpace ℝ (Fin n)) v = 0 := by
    rw [hv, pt, EuclideanSpace.inner_single_left]
    simp [h01]
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  set R := max r (|a| + s) with hR
  have hR1 : R < 1 := max_lt hr1 has
  set W := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.closedBall 0 r) \
    Metric.closedBall (pt a) s
  set T := {x : EuclideanSpace ℝ (Fin n) | R < ‖x‖ ∧ ‖x‖ < 1} with hT
  have hTW : T ⊆ W := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨⟨mem_ball_zero_iff.2 hx2, fun h => ?_⟩, fun h => ?_⟩
    · linarith [mem_closedBall_zero_iff.1 h, le_max_left r (|a| + s)]
    · have h2 := norm_sub_norm_le x (pt a)
      rw [norm_pt] at h2
      rw [mem_closedBall, dist_eq_norm] at h
      linarith [le_max_right r (|a| + s)]
  have hpT : IsPreconnected T :=
    Schoenflies.isPreconnected_shell hrk (hr.trans (le_max_left _ _))
  obtain ⟨x₀, hx₀⟩ : T.Nonempty := by
    refine ⟨((R + 1) / 2) • v, ?_⟩
    have hpos : 0 ≤ (R + 1) / 2 := by linarith [hr.trans (le_max_left r (|a| + s))]
    rw [hT, mem_ofPred_eq, norm_smul, hv1, mul_one, Real.norm_of_nonneg hpos]
    constructor <;> linarith
  refine isPreconnected_of_forall x₀ fun x hx => ?_
  obtain ⟨w, hw, hxw, haw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ 0 ≤ inner ℝ x w ∧
      inner ℝ (pt a : EuclideanSpace ℝ (Fin n)) w = 0 := by
    rcases le_total 0 (inner ℝ x v) with h | h
    · exact ⟨v, hv1, h, hav⟩
    · refine ⟨-v, (norm_neg v).trans hv1, ?_, by rw [inner_neg_right, hav, neg_zero]⟩
      rw [inner_neg_right]
      exact neg_nonneg.2 h
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.1.1
  set ρ := (max R ‖x‖ + 1) / 2 with hρ
  have hρR : R < ρ ∧ ‖x‖ < ρ ∧ ρ < 1 := by
    have := le_max_left R ‖x‖
    have := le_max_right R ‖x‖
    have : max R ‖x‖ < 1 := max_lt hR1 hx1
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 2, ‖x + t • w‖ = ρ := by
    have hcont : Continuous fun t : ℝ => ‖x + t • w‖ := by fun_prop
    refine intermediate_value_Icc (zero_le_two (α := ℝ)) hcont.continuousOn ⟨?_, ?_⟩
    · simpa using hρR.2.1.le
    · have h2 : ‖(2 : ℝ) • w‖ ≤ ‖x + (2 : ℝ) • w‖ + ‖x‖ := by
        simpa using norm_sub_le (x + (2 : ℝ) • w) x
      rw [norm_smul, hw] at h2
      norm_num at h2 ⊢
      linarith [hρR.2.2]
  have hy : x + t • w ∈ T := by
    rw [hT, mem_ofPred_eq, ht1]
    exact ⟨hρR.1, hρR.2.2⟩
  refine ⟨T ∪ segment ℝ x (x + t • w), union_subset hTW ?_, Or.inl hx₀,
    Or.inr (left_mem_segment ℝ x _),
    IsPreconnected.union (x + t • w) hy (right_mem_segment ℝ x _) hpT
      (convex_segment x _).isPreconnected⟩
  intro z hz
  have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).segment_subset hx.1.1 (hTW hy).1.1 hz
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  dsimp only at hz1 ⊢
  rw [add_sub_cancel_left, smul_smul] at hz1 ⊢
  have ha : 0 ≤ θ * t := mul_nonneg hθ.1 ht.1
  refine ⟨⟨hz1, fun h => hx.1.2 ?_⟩, fun h => hx.2 ?_⟩
  · exact mem_closedBall.2
      ((dist_le_dist_add_smul ha hxw (inner_zero_left w)).trans (mem_closedBall.1 h))
  · exact mem_closedBall.2 ((dist_le_dist_add_smul ha hxw haw).trans (mem_closedBall.1 h))

omit [NeZero n] in
/-- Two positive balls in the unit ball go to a round ball about the origin and any other. -/
theorem exists_isMove_pair (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {b₁ b₂ b₁' b₂' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsEmb (Manifold.Orientation.euclidean n) b₁)
    (h₂ : IsEmb (Manifold.Orientation.euclidean n) b₂) (hd : Disjoint (range b₁) (range b₂))
    (hr₁ : range b₁ ⊆ Metric.ball 0 1) (hr₂ : range b₂ ⊆ Metric.ball 0 1)
    (h₁' : IsEmb (Manifold.Orientation.euclidean n) b₁')
    (h₂' : IsEmb (Manifold.Orientation.euclidean n) b₂') (hd' : Disjoint (range b₁') (range b₂'))
    (hr₁' : range b₁' ⊆ Metric.ball 0 1) (hr₂' : range b₂' ⊆ Metric.ball 0 1)
    (him : b₁' '' Metric.closedBall 0 1 = Metric.closedBall 0 r) :
    ∃ h, IsMove h ∧ (∀ v, ‖v‖ ≤ 1 → h (b₁ v) = b₁' v) ∧ ∀ v, ‖v‖ ≤ 1 → h (b₂ v) = b₂' v := by
  obtain ⟨h, ⟨K, -, hKB, hK⟩, ho, e₁, e₂⟩ := Manifold.exists_diffeomorph_eqOn_two_balls hn hr
    h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2 hd hr₁ hr₂ h₁'.1 h₁'.2.1 h₁'.2.2 h₂'.1 h₂'.2.1 h₂'.2.2
    hd' hr₁' hr₂' him
  exact ⟨h, ⟨ho, fun x hx => hK x fun h' => hx (hKB h')⟩,
    fun v hv => e₁ v (mem_closedBall_zero_iff.2 hv), fun v hv => e₂ v (mem_closedBall_zero_iff.2 hv)⟩

/-- Two round balls, far enough apart, go to the standard pair. -/
theorem exists_isMove_two_std (hn : 2 ≤ n) {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : ‖c₁‖ + 2 * s₁ ≤ 1) (hc₂ : ‖c₂‖ + 2 * s₂ ≤ 1)
    (hd : 2 * s₁ + 2 * s₂ ≤ dist c₁ c₂) :
    ∃ h, IsMove h ∧ (∀ v, ‖v‖ ≤ 1 → h (hom c₁ s₁ v) = hom 0 (1 / 16) v) ∧
      ∀ v, ‖v‖ ≤ 1 → h (hom c₂ s₂ v) = hom (pt (1 / 4)) (1 / 16) v := by
  obtain ⟨b₁, hb₁, hr₁, he₁⟩ := exists_ball_round hn c₁ hs₁
  obtain ⟨b₂, hb₂, hr₂, he₂⟩ := exists_ball_round hn c₂ hs₂
  obtain ⟨a₁, ha₁, hq₁, hf₁⟩ :=
    exists_ball_round hn (0 : EuclideanSpace ℝ (Fin n)) (s := 1 / 16) (by norm_num)
  obtain ⟨a₂, ha₂, hq₂, hf₂⟩ :=
    exists_ball_round hn (pt (1 / 4) : EuclideanSpace ℝ (Fin n)) (s := 1 / 16) (by norm_num)
  obtain ⟨h, hh, e₁, e₂⟩ := exists_isMove_pair hn (r := 1 / 16) (by norm_num) hb₁ hb₂
    ((Metric.ball_disjoint_ball hd).mono hr₁ hr₂) (hr₁.trans (ball_subset_unit hc₁))
    (hr₂.trans (ball_subset_unit hc₂)) ha₁ ha₂
    ((Metric.ball_disjoint_ball (by rw [← pt_zero, dist_pt]; norm_num)).mono hq₁ hq₂)
    (hq₁.trans (ball_subset_unit (by rw [norm_zero]; norm_num)))
    (hq₂.trans (ball_subset_unit (by rw [norm_pt]; norm_num)))
    (by
      rw [image_congr fun v hv => hf₁ v (mem_closedBall_zero_iff.1 hv),
        (isRound_hom (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 16)).image_closedBall])
  exact ⟨h, hh, fun v hv => by rw [← he₁ v hv, e₁ v hv, hf₁ v hv],
    fun v hv => by rw [← he₂ v hv, e₂ v hv, hf₂ v hv]⟩

/-- **Two round balls in the unit ball go to two others.** -/
theorem exists_isMove_two (hn : 2 ≤ n) {c₁ c₂ d₁ d₂ : EuclideanSpace ℝ (Fin n)}
    {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : ‖c₁‖ + 2 * s₁ ≤ 1)
    (hc₂ : ‖c₂‖ + 2 * s₂ ≤ 1) (hd : 2 * s₁ + 2 * s₂ ≤ dist c₁ c₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hd₁ : ‖d₁‖ + 2 * t₁ ≤ 1) (hd₂ : ‖d₂‖ + 2 * t₂ ≤ 1) (hd' : 2 * t₁ + 2 * t₂ ≤ dist d₁ d₂) :
    ∃ h, IsMove h ∧ (∀ v, ‖v‖ ≤ 1 → h (hom c₁ s₁ v) = hom d₁ t₁ v) ∧
      ∀ v, ‖v‖ ≤ 1 → h (hom c₂ s₂ v) = hom d₂ t₂ v := by
  obtain ⟨g, hg, g₁, g₂⟩ := exists_isMove_two_std hn hs₁ hs₂ hc₁ hc₂ hd
  obtain ⟨k, hk, k₁, k₂⟩ := exists_isMove_two_std hn ht₁ ht₂ hd₁ hd₂ hd'
  exact ⟨g.trans k.symm, hg.trans hk.symm,
    fun v hv => (congrArg k.symm ((g₁ v hv).trans (k₁ v hv).symm)).trans (k.symm_apply_apply _),
    fun v hv => (congrArg k.symm ((g₂ v hv).trans (k₂ v hv).symm)).trans (k.symm_apply_apply _)⟩

/-- Three round balls, far enough apart, go to the standard triple. -/
theorem exists_isMove_three_std (hn : 2 ≤ n) {c : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {s : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) (hc : ∀ i, ‖c i‖ + 2 * s i ≤ 1)
    (hd : ∀ i j, i ≠ j → 2 * s i + 2 * s j ≤ dist (c i) (c j)) :
    ∃ h, IsMove h ∧ ∀ i v, ‖v‖ ≤ 1 →
      h (hom (c i) (s i) v) = hom (![0, pt (1 / 4), pt (-1 / 4)] i) (1 / 16) v := by
  obtain ⟨g, hg, g₁, g₂⟩ := exists_isMove_two_std hn (hs 0) (hs 1) (hc 0) (hc 1)
    (hd 0 1 (by decide))
  obtain ⟨b, hb, hbr, hbe⟩ := exists_ball_round hn (c 2) (hs 2)
  obtain ⟨a, ha, har, hae⟩ :=
    exists_ball_round hn (pt (-1 / 4) : EuclideanSpace ℝ (Fin n)) (s := 1 / 16) (by norm_num)
  set U := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.closedBall 0 (1 / 16)) \
    Metric.closedBall (pt (1 / 4)) (1 / 16)
  have hUo : IsOpen U :=
    (isOpen_ball.sdiff isClosed_closedBall).sdiff isClosed_closedBall
  have himg : ∀ (e : EuclideanSpace ℝ (Fin n)) (i : Fin 3),
      (∀ v, ‖v‖ ≤ 1 → g (hom (c i) (s i) v) = hom e (1 / 16) v) → i ≠ 2 →
      ∀ x ∈ range b, g x ∉ Metric.closedBall e (1 / 16) := fun e i hi hne x hx hmem => by
    obtain ⟨v, hv, hve⟩ :=
      (isRound_hom e (by norm_num : (0 : ℝ) < 1 / 16)).image_closedBall.symm.subset hmem
    rw [mem_closedBall_zero_iff] at hv
    have hx' : x = hom (c i) (s i) v := g.injective (hve.symm.trans (hi v hv).symm)
    have h1 : dist x (c 2) < 2 * s 2 := mem_ball.1 (hbr hx)
    have h2 : dist (c i) x ≤ s i := by
      rw [hx', dist_comm, (isRound_hom _ (hs i)).2.1]
      exact mul_le_of_le_one_right (hs i).le hv
    linarith [hd i 2 hne, dist_triangle (c i) x (c 2), hs i]
  have hgU : range (g ∘ b) ⊆ U := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨hg.mapsTo (ball_subset_unit (hc 2) (hbr (mem_range_self v))),
      himg 0 0 g₁ (by decide) _ (mem_range_self v)⟩,
      himg _ 1 g₂ (by decide) _ (mem_range_self v)⟩
  have haU : range a ⊆ U := fun x hx => by
    have h1 : dist x (pt (-1 / 4)) < 2 * (1 / 16) := mem_ball.1 (har hx)
    refine ⟨⟨ball_subset_unit (by rw [norm_pt]; norm_num) (har hx), fun h => ?_⟩, fun h => ?_⟩
    · rw [← pt_zero, mem_closedBall] at h
      have h3 := dist_triangle (pt 0 : EuclideanSpace ℝ (Fin n)) x (pt (-1 / 4))
      rw [dist_pt, dist_comm _ x] at h3
      norm_num at h3
      linarith
    · rw [mem_closedBall] at h
      have h3 := dist_triangle (pt (1 / 4) : EuclideanSpace ℝ (Fin n)) x (pt (-1 / 4))
      rw [dist_pt, dist_comm _ x] at h3
      norm_num at h3
      linarith
  obtain ⟨k, ⟨K, -, hKU, hkK⟩, hko, hke⟩ := Manifold.exists_diffeomorph_eqOn_ball hUo
    (isPreconnected_shell_diff_closedBall hn (by norm_num) (by norm_num) (by norm_num))
    (hg.isEmb.comp_pos hb).1 (hg.isEmb.comp_pos hb).2.1 (hg.isEmb.comp_pos hb).2.2 hgU
    ha.1 ha.2.1 ha.2.2 haU
  have hkm : IsMove k := ⟨hko, fun x hx => hkK x fun h => hx (hKU h).1.1⟩
  refine ⟨g.trans k, hg.trans hkm, fun i v hv => ?_⟩
  show k (g (hom (c i) (s i) v)) = _
  have hmem : ∀ e : EuclideanSpace ℝ (Fin n),
      hom e (1 / 16) v ∈ Metric.closedBall e (1 / 16) := fun e => by
    rw [mem_closedBall, (isRound_hom e (by norm_num : (0 : ℝ) < 1 / 16)).2.1]
    linarith
  fin_cases i
  · exact (congrArg k (g₁ v hv)).trans (hkK _ fun h => (hKU h).1.2 (hmem 0))
  · exact (congrArg k (g₂ v hv)).trans (hkK _ fun h => (hKU h).2 (hmem _))
  · show k (g (hom (c 2) (s 2) v)) = hom (pt (-1 / 4)) (1 / 16) v
    rw [← hbe v hv, ← hae v hv]
    exact hke v (mem_closedBall_zero_iff.2 hv)

/-- **Three round balls in the unit ball go to three others.** -/
theorem exists_isMove_three (hn : 2 ≤ n) {c d : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {s t : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) (hc : ∀ i, ‖c i‖ + 2 * s i ≤ 1)
    (hcd : ∀ i j, i ≠ j → 2 * s i + 2 * s j ≤ dist (c i) (c j)) (ht : ∀ i, 0 < t i)
    (hd : ∀ i, ‖d i‖ + 2 * t i ≤ 1)
    (hdd : ∀ i j, i ≠ j → 2 * t i + 2 * t j ≤ dist (d i) (d j)) :
    ∃ h, IsMove h ∧ ∀ i v, ‖v‖ ≤ 1 → h (hom (c i) (s i) v) = hom (d i) (t i) v := by
  obtain ⟨g, hg, ge⟩ := exists_isMove_three_std hn hs hc hcd
  obtain ⟨k, hk, ke⟩ := exists_isMove_three_std hn ht hd hdd
  exact ⟨g.trans k.symm, hg.trans hk.symm, fun i v hv =>
    (congrArg k.symm ((ge i v hv).trans (ke i v hv).symm)).trans (k.symm_apply_apply _)⟩

end HandleCalculus.RoundAlgebra

end BordismB
