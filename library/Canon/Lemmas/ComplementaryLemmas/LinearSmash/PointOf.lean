import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Points

/-!
# The points of the levels of an `𝕃`-spectrum

## Main definitions

* `ComplementaryLemmas.LinearSmash.pointOf`: a point of a level, as a point of the point system.

## Main results

* `ComplementaryLemmas.LinearSmash.push_pointOf`, `ComplementaryLemmas.LinearSmash.act_pointOf`,
  `ComplementaryLemmas.LinearSmash.isFamily_pointOf`: the structure of the point system on these points.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A vector outside a level. -/
theorem exists_notMem [IsUniverse U] (V : Level U) : ∃ a, a ∉ V.1 := by
  have : FiniteDimensional ℝ V.1 := V.2
  have hV : V.1 ≠ ⊤ := fun h => by
    have h₁ : Module.rank ℝ V.1 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ V.1
    rw [h, rank_top, IsUniverse.rank_eq_aleph0] at h₁
    exact h₁.false
  obtain ⟨a, -, ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hV)
  exact ⟨a, ha⟩

variable {𝕃 : LinearIsometriesMonad.{u, u} U} (M : LSpectrum 𝕃) {V W : Level U}

/-- A point of the level `V`. -/
def pointOf (x : M.A.obj.space V) : (pointSystem M).Point :=
  ⟨V, x⟩

variable {M}

theorem level_pointOf (x : M.A.obj.space V) : (pointSystem M).level (pointOf M x) = V :=
  rfl

/-- Every point of the level `V` comes from one of `M(V)`. -/
theorem exists_pointOf {x : (pointSystem M).Point} (h : (pointSystem M).level x = V) :
    ∃ y : M.A.obj.space V, pointOf M y = x := by
  subst h
  exact ⟨x.2, rfl⟩

/-- Every point comes from a point of a level. -/
theorem exists_eq_pointOf (x : (pointSystem M).Point) :
    ∃ (V : Level U) (y : M.A.obj.space V), x = pointOf M y :=
  ⟨x.1, x.2, rfl⟩

theorem pointOf_injective : Function.Injective (pointOf M (V := V)) :=
  sigma_mk_injective

/-- Points of equal levels. -/
theorem pointOf_eq {x : M.A.obj.space V} {y : M.A.obj.space W} (h : V = W) (h' : x ≍ y) :
    pointOf M x = pointOf M y :=
  Sigma.ext h h'

/-- Structure maps on points. -/
theorem push_pointOf (h : V.1 ≤ W.1) (x : M.A.obj.space V) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    (pointSystem M).push W a (pointOf M x) =
      pointOf M (M.A.obj.structureMap V W h (x, OnePoint.some a)) :=
  push_of_mem M.A.obj h x a

/-- Vectors outside the complement give the base point. -/
theorem push_eq_base {x : (pointSystem M).Point} {a : U}
    (h : ¬(((pointSystem M).level x).1 ≤ W.1 ∧ a ∈ W.1 ⊓ ((pointSystem M).level x).1ᗮ)) :
    (pointSystem M).push W a x = pointOf M (M.A.obj.base W) :=
  push_of_not M.A.obj h x.2

/-- Composites of structure maps. -/
theorem push_push {V' : Level U} (h : V.1 ≤ V'.1) (h' : V'.1 ≤ W.1) {a b : U} (ha : a ∈ V'.1 ⊓ V.1ᗮ)
    (hb : b ∈ W.1 ⊓ V'.1ᗮ) (x : M.A.obj.space V) :
    (pointSystem M).push W b ((pointSystem M).push V' a (pointOf M x)) =
      (pointSystem M).push W (a + b) (pointOf M x) := by
  rw [push_pointOf h x ⟨a, ha⟩, push_pointOf h' _ ⟨b, hb⟩]
  refine (congrArg (pointOf M) (M.A.obj.structureMap_trans V V' W h h' x ⟨a, ha⟩ ⟨b, hb⟩)).trans ?_
  exact (push_pointOf _ _ _).symm

/-- Structure maps take base points to base points. -/
theorem push_base (V W : Level U) (a : U) :
    (pointSystem M).push W a (pointOf M (M.A.obj.base V)) = pointOf M (M.A.obj.base W) := by
  by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
  · rw [push_pointOf h.1 _ ⟨a, h.2⟩, M.A.obj.structureMap_base]
  · exact push_eq_base h

/-- Points with the same images under a structure map are equal. -/
theorem eq_of_push_eq {x y : (pointSystem M).Point}
    (h : (pointSystem M).level x = (pointSystem M).level y)
    (hW : ((pointSystem M).level x).1 ≤ W.1)
    (H : ∀ a ∈ W.1 ⊓ ((pointSystem M).level x).1ᗮ,
      (pointSystem M).push W a x = (pointSystem M).push W a y) : x = y := by
  obtain ⟨V, x, rfl⟩ := exists_eq_pointOf x
  obtain ⟨y, rfl⟩ := exists_pointOf h.symm
  refine congrArg (pointOf M) ((M.A.property V W hW).injective
    (Subtype.ext (ContinuousMap.ext fun a => ?_)))
  induction a using OnePoint.rec with
  | infty =>
    exact (M.A.obj.structureMap_infty V W hW x).trans (M.A.obj.structureMap_infty V W hW y).symm
  | coe a =>
    exact pointOf_injective ((push_pointOf hW x a).symm.trans
      ((H a a.2).trans (push_pointOf hW y a)))

/-- Vectors outside the complement give the base point. -/
theorem push_pointOf_of_not {a : U} (h : ¬(V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ)) (x : M.A.obj.space V) :
    (pointSystem M).push W a (pointOf M x) = pointOf M (M.A.obj.base W) :=
  push_eq_base h

/-- The action on points. -/
theorem act_pointOf (k : U →ₗᵢ[ℝ] U) (x : M.A.obj.space V) :
    (pointSystem M).act k (pointOf M x) = pointOf M (LSpectrum.act M ⟨k⟩ V x) :=
  rfl

/-- The action on base points. -/
theorem act_base (k : U →ₗᵢ[ℝ] U) (V : Level U) :
    (pointSystem M).act k (pointOf M (M.A.obj.base V)) =
      pointOf M (M.A.obj.base (mapIsometry k V)) :=
  congrArg (pointOf M) (SAlgebra.act_base M ⟨k⟩ V)

/-- A family of points of one level is continuous if and only if it is so as a map to the level. -/
theorem isFamily_pointOf {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {x : K → M.A.obj.space V} :
    (pointSystem M).IsFamily (fun k => pointOf M (x k)) ↔ Continuous x := by
  refine ⟨fun ⟨W, y, h⟩ => ?_, fun h => ⟨V, ⟨x, h⟩, fun _ => rfl⟩⟩
  obtain hK | ⟨⟨k⟩⟩ := isEmpty_or_nonempty K
  · exact continuous_of_const fun k => hK.elim k
  · obtain rfl : V = W := congrArg Sigma.fst (h k)
    exact y.continuous.congr fun k => (sigma_mk_injective (h k)).symm

end ComplementaryLemmas.LinearSmash
