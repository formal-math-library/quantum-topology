import Canon.AlgebraicTopology.KTheory.Noncommutative.Additive
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.Quasicategory

/-!
# Stable ∞-categories and exact functors form an ∞-category

A simplicial set has fewer than `ℵ₀` nondegenerate simplices exactly when it is finite, so the
functors that preserve `ℵ₀`-small colimits are the right exact ones.  The simplicial subset
`SSet.catEx` of the ∞-category of ∞-categories consists of the simplices whose edges are such
functors between small stable ∞-categories.  These edges are closed under composition, so `catEx`
is an ∞-category.

See more: Blumberg, Gepner and Tabuada, *A universal characterization of higher algebraic
K-theory*, Section 2.

## Main results

* `ComplementaryLemmas.preservesCardinalSmallColimits_aleph0_iff`
* `ComplementaryLemmas.catEx_eq_edgeSubcomplex`
* `ComplementaryLemmas.quasicategory_catEx`
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas

/-- A simplicial set has fewer than `ℵ₀` nondegenerate simplices when it is finite. -/
theorem lift_mk_nonDegenerate_lt_aleph0_iff {K : SSet.{u}} :
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) <
      Cardinal.lift.{u} Cardinal.aleph0.{w} ↔ K.Finite := by
  rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0, Cardinal.lt_aleph0_iff_finite]
  refine ⟨fun h => ⟨?_⟩, fun h => ?_⟩
  · refine Finite.of_surjective (fun x : Σ n : ℕ, K.nonDegenerate n => N.mk x.2.1 x.2.2) fun y => ?_
    obtain ⟨n, x, rfl⟩ := y.mk_surjective
    exact ⟨⟨n, x⟩, rfl⟩
  · refine Finite.of_injective (fun x : Σ n : ℕ, K.nonDegenerate n => N.mk x.2.1 x.2.2) ?_
    rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩ h
    rw [N.ext_iff, S.ext_iff'] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : n = m := h₁
    obtain rfl : x = y := h₂
    rfl

/-- A functor preserves `ℵ₀`-small colimits when it is right exact. -/
theorem preservesCardinalSmallColimits_aleph0_iff {X Y : SSet.{u}} {F : X ⟶ Y} :
    PreservesCardinalSmallColimits Cardinal.aleph0.{w} F ↔ IsRightExact F :=
  ⟨fun h K _ p c hc => h K p c (lift_mk_nonDegenerate_lt_aleph0_iff.2 ‹_›) hc,
    fun h K p c hK hc =>
      have := lift_mk_nonDegenerate_lt_aleph0_iff.1 hK
      h K p c hc⟩

/-- The edges of `catEx`: the right exact functors between its objects. -/
def catExEdges : Set (quasicategoryOfQuasicategories.{u + 1} _⦋1⦌) :=
  {s | CatEx.Obj.{u, u + 1} Cardinal.aleph0 (s.obj ⟨⟨0⟩⟩).obj ∧
    CatEx.Obj.{u, u + 1} Cardinal.aleph0 (s.obj ⟨⟨1⟩⟩).obj ∧
    IsRightExact (quasicategoryOfQuasicategories.edgeFunctor s)}

/-- `catEx` consists of the simplices all of whose edges are right exact functors between small
stable ∞-categories. -/
theorem catEx_eq_edgeSubcomplex :
    catEx.{u} = edgeSubcomplex quasicategoryOfQuasicategories catExEdges := by
  ext ⟨n⟩ σ
  refine ⟨fun h e => ⟨?_, ?_, preservesCardinalSmallColimits_aleph0_iff.1 (h.2 e)⟩,
    fun h => ⟨fun i => ?_, fun e => preservesCardinalSmallColimits_aleph0_iff.2 (h e).2.2⟩⟩
  · exact h.1 (SimplexCategory.δ 1 ≫ e)
  · exact h.1 (SimplexCategory.δ 0 ≫ e)
  · exact (h (SimplexCategory.σ 0 ≫ i)).1

/-- `catEx` is a quasi-category. -/
theorem quasicategory_catEx : Quasicategory (catEx.{u} : SSet.{u + 2}) := by
  have := FoundationalLemmas.quasicategory_quasicategoryOfQuasicategories.{u + 1}
  rw [catEx_eq_edgeSubcomplex]
  exact quasicategory_edgeSubcomplex _ fun t h₂ h₀ =>
    ⟨h₂.1, h₀.2.1, FoundationalLemmas.isRightExact_of_triangle t h₂.2.2 h₀.2.2⟩

end ComplementaryLemmas
