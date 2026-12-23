import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.AxisStratification
import Mathlib.Topology.LocallyClosed

/-!
# The half plane without a diagonal ray

The half plane `0 ≤ x` without the ray `x = t > 0` is not locally closed in the plane. It is
stratified by the axis `x = 0` and an open set, these strata satisfy Whitney's condition, and the
line `t = 0` is transverse to both. But the half plane without the ray is not a bundle of lines over
its half line `t = 0`: near the origin the ray meets all fibres but one. So a normally nonsingular
inclusion has to ask that the ambient space is locally closed.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.not_isLocallyClosed_cutHalfPlane`: it is not locally closed.
* `ComplementaryLemmas.NormallyNonsingular.cutStratification`: the stratification.
* `ComplementaryLemmas.NormallyNonsingular.whitneyCondition_cutStratification`: Whitney's condition.
-/

open Set Filter Topology
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.NormallyNonsingular

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open subset of a vector space is a submanifold of codimension `0`. -/
theorem isSubmanifoldAt_of_isOpen {U : Set E} (hU : IsOpen U) {y : E} (hy : y ∈ U) :
    IsSubmanifoldAt ℝ E ∞ 0 U y := by
  have h := isSubmanifoldAt_ker (φ := (0 : E →ₗ[ℝ] PUnit.{u + 1})) (fun _ => ⟨0, rfl⟩) (d := 0)
    (by simp) y
  refine isSubmanifoldAt_congr h hU hy ?_
  rw [inter_self]
  exact inter_eq_left.2 fun _ _ => rfl

/-- The tangent plane of an open subset of a vector space is the whole space. -/
theorem tangentPlaneIn_of_isOpen {U : Set E} (hU : IsOpen U) (x : E) {y : E} (hy : y ∈ U) :
    tangentPlaneIn ℝ (chartAt E x) U y = ⊤ := by
  rw [tangentPlaneIn_eq_span, ← univ_inter U, tangentConeAt_inter_nhds (hU.mem_nhds hy),
    tangentConeAt_univ, Submodule.span_univ]

/-- An open stratum satisfies Whitney's condition over every other stratum. -/
theorem whitneyCondition_of_isOpen {U : Set E} (hU : IsOpen U) (T : Set E) :
    WhitneyCondition ℝ E U T := by
  intro x _ a b ℓ τ hτ _ hb _ _ _ h v _
  refine mem_of_tendsto_gap hτ h (w := fun _ => v) (fun n => ?_) tendsto_const_nhds
  rw [tangentPlaneIn_of_isOpen hU x (hb n).1]
  trivial

/-- Every stratum satisfies Whitney's condition over an open one, as it does not reach it. -/
theorem whitneyCondition_of_disjoint {S U : Set E} (hU : IsOpen U) (h : Disjoint S U) :
    WhitneyCondition ℝ E S U := by
  intro x hx a b ℓ τ _ _ hb _ hbx _ _
  obtain ⟨n, hn⟩ := (hbx.eventually (hU.mem_nhds hx)).exists
  exact (disjoint_left.1 h (hb n).1 hn).elim

end General

/-- The half plane `0 ≤ x` without the ray `x = t > 0`. -/
def cutHalfPlane : Set (ℝ × ℝ) := {p | p.1 = 0 ∨ 0 < p.1 ∧ p.1 ≠ p.2}

/-- The half plane without the ray is not locally closed at the origin. -/
theorem not_isLocallyClosed_cutHalfPlane : ¬ IsLocallyClosed cutHalfPlane := by
  rintro ⟨U, Z, hU, hZ, h⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ U := (h ▸ (Or.inl rfl : ((0 : ℝ), (0 : ℝ)) ∈ cutHalfPlane) :
    ((0 : ℝ), (0 : ℝ)) ∈ U ∩ Z).1
  have h1 : Tendsto (fun x : ℝ => (x, x)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((continuous_id.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨x, hxU, hx⟩ := ((h1.eventually (hU.mem_nhds h0)).and self_mem_nhdsWithin).exists
  have h2 : Tendsto (fun t : ℝ => (x, t)) (𝓝[≠] x) (𝓝 (x, x)) :=
    ((continuous_const.prodMk continuous_id).tendsto x).mono_left nhdsWithin_le_nhds
  have h3 : (x, x) ∈ Z := by
    refine hZ.mem_of_frequently_of_tendsto (Eventually.frequently ?_) h2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h ▸ (Or.inr ⟨hx, fun e => ht e.symm⟩ : (x, t) ∈ cutHalfPlane) : (x, t) ∈ U ∩ Z).2
  rcases (h ▸ ⟨hxU, h3⟩ : (x, x) ∈ cutHalfPlane) with h4 | ⟨-, h4⟩
  · exact hx.ne' h4
  · exact h4 rfl

/-- The points off the axis form an open subset of the plane. -/
theorem isOpen_offAxis : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≠ p.2} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_ne_fun continuous_fst continuous_snd)

/-- The points of the axis form a closed subset. -/
theorem isClosed_cutAxis : IsClosed {p : cutHalfPlane | p.1.1 = 0} :=
  isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

/-- The points off the axis are dense. -/
theorem dense_cut_offAxis : Dense {p : cutHalfPlane | p.1.1 ≠ 0} := by
  intro p
  by_cases hp : p.1.1 = 0
  swap
  · exact subset_closure hp
  rw [closure_subtype]
  have h1 : Tendsto (fun x : ℝ => (x, p.1.2)) (𝓝[>] 0) (𝓝 (0, p.1.2)) :=
    ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [show ((0 : ℝ), p.1.2) = p.1 from Prod.ext hp.symm rfl] at h1
  refine mem_closure_of_frequently_of_tendsto (Eventually.frequently ?_) h1
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≠ p.1.2 := by
    rcases eq_or_ne 0 p.1.2 with h0 | h0
    · exact h0 ▸ eventually_mem_nhdsWithin.mono fun x hx => ne_of_gt hx
    · exact (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with x hx hx0
  exact ⟨⟨(x, p.1.2), Or.inr ⟨hx0, hx⟩⟩, ne_of_gt hx0, rfl⟩

/-- The half plane without the ray, with the axis and the rest as strata. -/
noncomputable def cutStratification : Stratification cutHalfPlane Bool where
  strat p := decide (p.1.1 = 0)
  surjective_strat := by
    rintro (_ | _)
    · exact ⟨⟨(1, 0), Or.inr ⟨one_pos, one_ne_zero⟩⟩, by simp⟩
    · exact ⟨⟨(0, 0), Or.inl rfl⟩, by simp⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed := by
    rintro (_ | _)
    · have h : (fun p : cutHalfPlane => decide (p.1.1 = 0)) ⁻¹' {false} = {p | p.1.1 = 0}ᶜ := by
        ext p; simp
      exact h ▸ isClosed_cutAxis.isOpen_compl.isLocallyClosed
    · have h : (fun p : cutHalfPlane => decide (p.1.1 = 0)) ⁻¹' {true} = {p | p.1.1 = 0} := by
        ext p; simp
      exact h ▸ isClosed_cutAxis.isLocallyClosed
  frontier_axiom := by
    rintro (_ | _)
    · have h : (fun p : cutHalfPlane => decide (p.1.1 = 0)) ⁻¹' {false} = {p | p.1.1 ≠ 0} := by
        ext p; simp
      exact ⟨univ, by rw [h, dense_cut_offAxis.closure_eq, preimage_univ]⟩
    · have h : (fun p : cutHalfPlane => decide (p.1.1 = 0)) ⁻¹' {true} = {p | p.1.1 = 0} := by
        ext p; simp
      exact ⟨{true}, by rw [h, isClosed_cutAxis.closure_eq]⟩

/-- The first stratum is the axis. -/
theorem image_cutStratification_true :
    (Subtype.val '' (cutStratification.strat ⁻¹' {true}) : Set (ℝ × ℝ)) = {p | p.1 = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [cutStratification] using hq
  · intro h
    exact ⟨⟨p, Or.inl h⟩, by simpa [cutStratification] using h, rfl⟩

/-- The second stratum is the part off the axis, which is open in the plane. -/
theorem image_cutStratification_false :
    (Subtype.val '' (cutStratification.strat ⁻¹' {false}) : Set (ℝ × ℝ)) =
      {p | 0 < p.1 ∧ p.1 ≠ p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact q.2.resolve_left (by simpa [cutStratification] using hq)
  · intro h
    exact ⟨⟨p, Or.inr h⟩, by simpa [cutStratification] using h.1.ne', rfl⟩

/-- The vertical axis is a submanifold of codimension `1`. -/
theorem isSubmanifoldAt_verticalAxis (y : ℝ × ℝ) :
    IsSubmanifoldAt ℝ (ℝ × ℝ) ∞ 1 {p | p.1 = 0} y :=
  isSubmanifoldAt_ker (φ := LinearMap.fst ℝ ℝ ℝ) (fun q => ⟨(q, 0), rfl⟩) (d := 1) (by simp) y

/-- The horizontal axis is a submanifold of codimension `1`. -/
theorem isSubmanifoldAt_horizontalAxis (y : ℝ × ℝ) :
    IsSubmanifoldAt ℝ (ℝ × ℝ) ∞ 1 {p | p.2 = 0} y :=
  isSubmanifoldAt_ker (φ := LinearMap.snd ℝ ℝ ℝ) (fun q => ⟨(0, q), rfl⟩) (d := 1) (by simp) y

/-- Both strata are smooth submanifolds. -/
theorem isSubmanifold_cutStratification (α : Bool) : IsSubmanifold ℝ (ℝ × ℝ) ∞
    (Subtype.val '' (cutStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ)) := by
  rcases α with _ | _
  · rw [image_cutStratification_false]
    exact fun y hy => ⟨0, isSubmanifoldAt_of_isOpen isOpen_offAxis hy⟩
  · rw [image_cutStratification_true]
    exact fun y _ => ⟨1, isSubmanifoldAt_verticalAxis y⟩

/-- The two strata satisfy Whitney's condition. -/
theorem whitneyCondition_cutStratification (α β : Bool) (h : α ≠ β) : WhitneyCondition ℝ (ℝ × ℝ)
    (Subtype.val '' (cutStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ))
    (Subtype.val '' (cutStratification.strat ⁻¹' {β})) := by
  rcases α with _ | _
  · rw [image_cutStratification_false]
    exact whitneyCondition_of_isOpen isOpen_offAxis _
  · rw [image_cutStratification_true, Bool.eq_false_iff.2 h.symm, image_cutStratification_false]
    exact whitneyCondition_of_disjoint isOpen_offAxis
      (disjoint_left.2 fun p (hp : p.1 = 0) hp' => hp'.1.ne' hp)

/-- The horizontal axis is transverse to both strata. -/
theorem isTransverseTo_cutStratification (α : Bool) : IsTransverseTo ℝ (ℝ × ℝ)
    {p | p.2 = 0} (Subtype.val '' (cutStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ)) := by
  rcases α with _ | _
  · rw [image_cutStratification_false]
    rintro y ⟨-, hy⟩
    rw [tangentPlaneIn_of_isOpen isOpen_offAxis y hy, sup_top_eq]
  · rw [image_cutStratification_true]
    rintro y ⟨hy, hy1⟩
    rw [tangentPlaneIn_eq_span, tangentPlaneIn_eq_span, eq_top_iff]
    intro v _
    have h1 : (v.1, (0 : ℝ)) ∈ tangentConeAt ℝ {p : ℝ × ℝ | p.2 = 0} y :=
      subset_tangentConeAt_submodule (F := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) hy rfl
    have h2 : ((0 : ℝ), v.2) ∈ tangentConeAt ℝ {p : ℝ × ℝ | p.1 = 0} y :=
      subset_tangentConeAt_submodule (F := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)) hy1 rfl
    have h3 : v = (v.1, (0 : ℝ)) + ((0 : ℝ), v.2) := by simp
    rw [h3]
    exact Submodule.add_mem_sup (Submodule.subset_span h1) (Submodule.subset_span h2)

end ComplementaryLemmas.NormallyNonsingular
