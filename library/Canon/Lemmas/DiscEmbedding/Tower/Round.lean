/-
Rounds of the node step.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Rounds of the node step

A round over a set `X` is a storey on framed circles over `X`, with rows on each family of its
caps, and a storey of given height on the circles of the corners over `X`, the storey and the
filled corners, whose caps have null double point loops there and off its body.  The next round
starts from this upper storey.

## Main definitions

* `DiscEmbedding.Round`: rounds.
* `DiscEmbedding.Round.circle`, `DiscEmbedding.Round.top`: the circles and the set over which
  the upper storey stands.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A round over `X` on the circles `C`: a storey of height `n`, rows on its caps and a storey of
height `m` on the circles of the corners. -/
structure Round (J : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] (X : Set M) {κ : Type}
    (C : κ → ℂ × ℂ → M) (n m : ℕ) where
  /-- The caps. -/
  caps : Set (Σ ι : Type, PlumbedDiscs J M ι)
  /-- The lower storey. -/
  body : Set M
  storey : IsStorey J X C n caps body
  /-- The rows on the caps. -/
  plan : ∀ d : {d // d ∈ caps}, d.1.2.CornerPlan
  /-- The circles of the corners, indexed in the universe of the storeys. -/
  index : Type
  /-- The pair of a circle. -/
  slot : index ≃ Σ d : {d // d ∈ caps}, {pq // pq ∈ d.1.2.pairs}
  disjoint_fins : ∀ d, Disjoint (plan d).fins (X ∪ storeyBody caps body)
  pairwise_fins : Pairwise fun d d' : {d // d ∈ caps} =>
    Disjoint (plan d).fins ((plan d').fins ∪ d'.1.2.support)
  /-- The width of the circles. -/
  width : ℝ
  width_pos : 0 < width
  isTube_circle : ∀ k, IsTube J circlePeriods ((plan (slot k).1).circle width (slot k).2.1)
  /-- The caps of the upper storey. -/
  upperCaps : Set (Σ ι : Type, PlumbedDiscs J M ι)
  /-- The upper storey. -/
  upperBody : Set M
  upper : IsStorey J (X ∪ body ∪ ⋃ d, (plan d).fins)
    (fun k => (plan (slot k).1).circle width (slot k).2.1) m upperCaps upperBody
  null : ∀ d ∈ upperCaps, d.2.HasNullDoubleLoops
    ((J.interior M \ (X ∪ body ∪ ⋃ d, (plan d).fins)) \ storeyBody upperCaps upperBody)
  isPathConnected : IsPathConnected (J.interior M \ (X ∪ body ∪ ⋃ d, (plan d).fins))

namespace Round

variable {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n m : ℕ} (R : Round J X C n m)

/-- The set over which the upper storey stands. -/
def top : Set M := X ∪ R.body ∪ ⋃ d, (R.plan d).fins

/-- The circle of a corner. -/
def circle (k : R.index) : ℂ × ℂ → M := (R.plan (R.slot k).1).circle R.width (R.slot k).2.1

/-- The filled corners lie in the interior. -/
theorem fins_subset_interior (d : {d // d ∈ R.caps}) : (R.plan d).fins ⊆ J.interior M := by
  refine iUnion₂_subset fun pq hpq => ?_
  rintro _ ⟨u, hu, rfl⟩
  exact d.1.2.mem_interior _ _ ((R.plan d).box_subset_domain hpq
    (((R.plan d).smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt
      (by linarith [(R.plan d).scale_pos.1])))

/-- The filled corners on a family of caps are compact. -/
theorem isCompact_fins (d : {d // d ∈ R.caps}) : IsCompact (R.plan d).fins :=
  d.1.2.pairs.finite_toSet.isCompact_biUnion fun _ h => (R.plan d).isCompact_fin h

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- There are finitely many families of caps. -/
theorem finite_caps : Finite {d // d ∈ R.caps} :=
  let ⟨_, _, _, _, _, _, hP, _⟩ := R.storey.exists_components
  hP.to_subtype

/-- There are finitely many circles of corners. -/
theorem finite_index : Finite R.index :=
  have := R.finite_caps
  Finite.of_equiv _ R.slot.symm

/-- The set under the upper storey is closed. -/
theorem isClosed_top (hX : IsClosed X) : IsClosed R.top :=
  have := R.finite_caps
  (hX.union R.storey.isCompact.isClosed).union
    (isClosed_iUnion_of_finite fun d => (R.isCompact_fins d).isClosed)

end Round

end DiscEmbedding

end
