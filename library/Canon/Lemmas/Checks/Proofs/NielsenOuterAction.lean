/-
Nielsen's theorem for the outer action of orientation-preserving mapping classes.
-/
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.DehnNielsenBaer.Proofs
import Canon.Surface.HomeoModOuterAction

/-!
# Nielsen's theorem for `Mod(S)`

Goldman's mapping class group acts on the classes of representations because it is the group of
outer automorphisms of the fundamental group.  For orientation-preserving classes this reads: the
action `Surface.HomeoMod.outerAction` of a closed surface of positive genus is injective, and its
values are the outer classes that fix the second homology, a subgroup of index two.

## Main results

* `Checks.NielsenOuterAction.toExtended_injective`: without boundary, `Mod(S)` is a subgroup of the
  extended mapping class group.
* `Checks.NielsenOuterAction.outerAction_injective`, `range_outerAction`, `index_range_outerAction`.
-/

open scoped Manifold ContDiff
open Homeomorph Surface

namespace Checks.NielsenOuterAction

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]
  [BoundarylessManifold J S] (o : Manifold.Orientation J S)

omit [T2Space S] in
/-- Without boundary every homeomorphism that preserves the orientation represents a class. -/
theorem mem_homeoGroup {f : S ≃ₜ S} (hf : o.HomeomorphPreserves o f) : f ∈ homeoGroup o ∅ :=
  ⟨hf, fun x hx => ((J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
    BoundarylessManifold.isInteriorPoint).elim, Set.image_empty _⟩

/-- Without boundary an isotopy to the identity runs through homeomorphisms that preserve the
orientation. -/
theorem isotopicThrough_homeoGroup {f : S ≃ₜ S} (h : IsotopicThrough ⊤ f 1) :
    IsotopicThrough (homeoGroup o ∅) f 1 := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h.symm
  choose k _ hk using hF
  exact (isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ⟨k t, mem_homeoGroup o
    (homeomorphPreserves_of_isotopy (F.continuous.congr fun p => (hk p.1 p.2).symm)
      (Homeomorph.ext fun x => (hk 0 x).trans (h0 x))
      (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t), hk t⟩⟩).symm

/-- Without boundary the orientation-preserving mapping classes are among the extended ones. -/
theorem toExtended_injective : Function.Injective (HomeoMod.toExtended o) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff _).2
    (isotopicThrough_homeoGroup o ((QuotientGroup.eq_one_iff _).1 ha))

end General

section Closed

variable {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hg : 1 ≤ g) (hS : IsOfType S g 0 0) (x : S)

include hg hS

/-- **Nielsen's theorem, first part**: different mapping classes act by different outer classes. -/
theorem outerAction_injective : Function.Injective (HomeoMod.outerAction o x) := by
  obtain ⟨_, _, -, -, -, -, ⟨e⟩⟩ := id hS
  have := e.symm.t2Space
  exact (toOuterMulAut_injective_proved hg hS x).2.comp (toExtended_injective o)

/-- **Nielsen's theorem, second part**: the values are the outer classes that fix the second
homology. -/
theorem range_outerAction : (HomeoMod.outerAction o x).range =
    OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x) := by
  ext c
  rw [(range_orientationPreserving_toOuterMulAut_proved hg hS x).2.2.2.2.2.2 o c]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨f, f.2.1, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨HomeoMod.mk ⟨f, mem_homeoGroup o hf⟩, rfl⟩

/-- They are half of all outer classes. -/
theorem index_range_outerAction : (HomeoMod.outerAction o x).range.index = 2 :=
  range_outerAction o hg hS x ▸
    (range_orientationPreserving_toOuterMulAut_proved hg hS x).2.2.2.2.1

end Closed

end Checks.NielsenOuterAction
