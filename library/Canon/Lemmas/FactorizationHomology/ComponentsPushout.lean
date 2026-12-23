import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Connected components of a union of two open sets

Let a space `M` be the union of two open sets `A` and `B` in which every point has a connected
open neighbourhood.  Then the set of connected components of `M` is the pushout of the sets of
connected components of `A` and of `B` along the set of connected components of `A ∩ B`: a
function on the components of `M` is a pair of functions on the components of `A` and of `B`
that agree on the components of `A ∩ B`
(`FactorizationHomology.existsUnique_connectedComponents_lift`,
`FactorizationHomology.isPushout_connectedComponentsMap`).
-/

universe u

open CategoryTheory Set

namespace FactorizationHomology

variable {M : Type u} [TopologicalSpace M] {A B : Set M}

/-- Two points of a subspace that lie in a connected subset of it have the same connected
component in the subspace. -/
theorem connectedComponents_mk_eq_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {N : Set X} (hN : IsPreconnected N) {x y : X} (hx : x ∈ N) (hy : y ∈ N) :
    (ConnectedComponents.mk x) = ConnectedComponents.mk y :=
  ConnectedComponents.coe_eq_coe'.2 (hN.subset_connectedComponent hy hx)

/-- **Functions on the connected components of a union of two open sets.**  Let `M` be the union
of the open sets `A` and `B`, in each of which every point has a connected open neighbourhood.
Two functions on the connected components of `A` and of `B` that agree on the components of the
points of `A ∩ B` come from exactly one function on the connected components of `M`. -/
theorem existsUnique_connectedComponents_lift (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ)
    (hA' : ∀ x : A, ∃ N : Set A, IsOpen N ∧ x ∈ N ∧ IsPreconnected N)
    (hB' : ∀ x : B, ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ IsPreconnected N) {S : Type*}
    (a : ConnectedComponents A → S) (b : ConnectedComponents B → S)
    (hab : ∀ (z : M) (hz : z ∈ A ∩ B),
      a (ConnectedComponents.mk ⟨z, hz.1⟩) = b (ConnectedComponents.mk ⟨z, hz.2⟩)) :
    ∃! d : ConnectedComponents M → S,
      (∀ z : A, d (ConnectedComponents.mk z.1) = a (ConnectedComponents.mk z)) ∧
        ∀ z : B, d (ConnectedComponents.mk z.1) = b (ConnectedComponents.mk z) := by
  classical
  have hmem : ∀ z : M, z ∉ A → z ∈ B := fun z hz =>
    ((hAB ▸ mem_univ z : z ∈ A ∪ B)).resolve_left hz
  -- the function on the points of `M`
  let h : M → S := fun z =>
    if hz : z ∈ A then a (ConnectedComponents.mk ⟨z, hz⟩)
    else b (ConnectedComponents.mk ⟨z, hmem z hz⟩)
  have hhA : ∀ z : A, h z.1 = a (ConnectedComponents.mk z) := fun z => dif_pos z.2
  have hhB : ∀ z : B, h z.1 = b (ConnectedComponents.mk z) := fun z => by
    by_cases hz : z.1 ∈ A
    · exact (dif_pos hz).trans (hab z.1 ⟨hz, z.2⟩)
    · exact dif_neg hz
  -- it is locally constant
  have hloc : IsLocallyConstant h := by
    refine (IsLocallyConstant.iff_exists_open h).2 fun x => ?_
    by_cases hx : x ∈ A
    · obtain ⟨N, hNo, hxN, hNc⟩ := hA' ⟨x, hx⟩
      refine ⟨Subtype.val '' N, hA.isOpenMap_subtype_val N hNo, ⟨_, hxN, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hhA y, hhA ⟨x, hx⟩, connectedComponents_mk_eq_of_isPreconnected hNc hy hxN]
    · obtain ⟨N, hNo, hxN, hNc⟩ := hB' ⟨x, hmem x hx⟩
      refine ⟨Subtype.val '' N, hB.isOpenMap_subtype_val N hNo, ⟨_, hxN, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hhB y, hhB ⟨x, hmem x hx⟩, connectedComponents_mk_eq_of_isPreconnected hNc hy hxN]
  -- so it is a function of the connected component
  have hconst : ∀ x y : M, connectedComponent x = connectedComponent y → h x = h y :=
    fun x y hxy => hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent (hxy ▸ mem_connectedComponent)
  refine ⟨Quotient.lift h hconst, ⟨fun z => hhA z, fun z => hhB z⟩, fun d' hd' => ?_⟩
  funext c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  by_cases hz : z ∈ A
  · exact (hd'.1 ⟨z, hz⟩).trans (hhA ⟨z, hz⟩).symm
  · exact (hd'.2 ⟨z, hmem z hz⟩).trans (hhB ⟨z, hmem z hz⟩).symm

/-- **The connected components of a union of two open sets form a pushout.**  Let `M` be the
union of the open sets `A` and `B`, in each of which every point has a connected open
neighbourhood.  The square of the sets of connected components of `A ∩ B`, `A`, `B` and `M`,
with the maps induced by the inclusions, is a pushout of sets. -/
theorem isPushout_connectedComponentsMap (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)
    (hA' : ∀ x : A, ∃ N : Set A, IsOpen N ∧ x ∈ N ∧ IsPreconnected N)
    (hB' : ∀ x : B, ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ IsPreconnected N) :
    IsPushout
      (↾(continuous_inclusion (inter_subset_left : A ∩ B ⊆ A)).connectedComponentsMap)
      (↾(continuous_inclusion (inter_subset_right : A ∩ B ⊆ B)).connectedComponentsMap)
      (↾(continuous_subtype_val : Continuous (Subtype.val : A → M)).connectedComponentsMap)
      (↾(continuous_subtype_val : Continuous (Subtype.val : B → M)).connectedComponentsMap) := by
  have hw : (↾(continuous_inclusion (inter_subset_left : A ∩ B ⊆ A)).connectedComponentsMap) ≫
      (↾(continuous_subtype_val : Continuous (Subtype.val : A → M)).connectedComponentsMap) =
      (↾(continuous_inclusion (inter_subset_right : A ∩ B ⊆ B)).connectedComponentsMap) ≫
      (↾(continuous_subtype_val : Continuous (Subtype.val : B → M)).connectedComponentsMap) := by
    ext c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  have key : ∀ s : Limits.PushoutCocone
      (↾(continuous_inclusion (inter_subset_left : A ∩ B ⊆ A)).connectedComponentsMap)
      (↾(continuous_inclusion (inter_subset_right : A ∩ B ⊆ B)).connectedComponentsMap),
      ∃! d : ConnectedComponents M → s.pt,
        (∀ z : A, d (ConnectedComponents.mk z.1) = s.inl (ConnectedComponents.mk z)) ∧
          ∀ z : B, d (ConnectedComponents.mk z.1) = s.inr (ConnectedComponents.mk z) :=
    fun s => existsUnique_connectedComponents_lift hA hB hAB hA' hB' _ _ fun z hz =>
      congrArg (fun φ => φ (ConnectedComponents.mk (⟨z, hz⟩ : ↥(A ∩ B)))) s.condition
  refine ⟨⟨hw⟩, ⟨Limits.PushoutCocone.IsColimit.mk hw (fun s => ↾(key s).choose) (fun s => ?_)
    (fun s => ?_) fun s m hl hr => ?_⟩⟩
  · ext c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (key s).choose_spec.1.1 z
  · ext c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (key s).choose_spec.1.2 z
  · have := (key s).choose_spec.2 (fun c => m c)
      ⟨fun z => congrArg (fun φ => φ (ConnectedComponents.mk z)) hl,
        fun z => congrArg (fun φ => φ (ConnectedComponents.mk z)) hr⟩
    ext c
    exact congrFun this c

end FactorizationHomology
