/-
The connected covering of the kernel of a surjection of the fundamental group.
-/
import Canon.Lemmas.Covering.InfiniteCyclic

/-!
# The covering that belongs to the kernel of a homomorphism of the fundamental group

Let `X` be a path-connected, locally path-connected and semilocally simply connected space and
`β` a homomorphism of its fundamental group at `x` onto a group `Q`.  Then `β` is the holonomy of
a connected quotient covering map `p : E → X` for an action of `Q`, and `p` identifies the
fundamental group of `E` with the kernel of `β`.

* `IsQuotientCoveringMap.injective_mapOfEq`, `IsQuotientCoveringMap.range_mapOfEq`: the map of
  fundamental groups induced by a quotient covering map is injective, with the kernel of the
  holonomy as image.
* `IsQuotientCoveringMap.fundamentalGroupMulEquivKer`: the fundamental group of the total space is
  the kernel of the holonomy.
* `exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker`: the covering of a surjection.
-/

universe u v

open Topology

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type*} [Group G]
  [MulAction G E]

/-- The map of fundamental groups induced by a quotient covering map is injective. -/
theorem injective_mapOfEq (hp : IsQuotientCoveringMap p G) {x : X} {e : E}
    (hx : (⟨p, hp.continuous⟩ : C(E, X)) e = x) :
    Function.Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx) := by
  intro a b hab
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hab
  have h2 : Path.Homotopic.Quotient.map a ⟨p, hp.continuous⟩ ≍
      Path.Homotopic.Quotient.map b ⟨p, hp.continuous⟩ :=
    ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq hab)).trans
      (Path.Homotopic.Quotient.cast_heq _ _)
  exact hp.isCoveringMap.injective_path_homotopic_map e e (eq_of_heq h2)

/-- The image of the fundamental group of the total space of a quotient covering map is the
kernel of the holonomy homomorphism. -/
theorem range_mapOfEq (hp : IsQuotientCoveringMap p G) {x : X} (e : p ⁻¹' {x})
    (hx : (⟨p, hp.continuous⟩ : C(E, X)) e.1 = x) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx).range =
      (hp.fundamentalGroupToMulOpposite e).ker :=
  ((hp.ker_fundamentalGroupToMulOpposite e).trans (hp.ker_monodromyPerm e)).symm

/-- A quotient covering map identifies the fundamental group of its total space at `e` with the
kernel of the holonomy homomorphism at `e`. -/
noncomputable def fundamentalGroupMulEquivKer (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) : FundamentalGroup E e.1 ≃* (hp.fundamentalGroupToMulOpposite e).ker :=
  have hx : (⟨p, hp.continuous⟩ : C(E, X)) e.1 = x := e.2
  (MonoidHom.ofInjective (hp.injective_mapOfEq hx)).trans
    (MulEquiv.subgroupCongr (hp.range_mapOfEq e hx))

theorem coe_fundamentalGroupMulEquivKer (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (hx : (⟨p, hp.continuous⟩ : C(E, X)) e.1 = x) (γ : FundamentalGroup E e.1) :
    (hp.fundamentalGroupMulEquivKer e γ : FundamentalGroup X x) =
      FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx γ :=
  rfl

end IsQuotientCoveringMap

/-- **The covering of a kernel.**  Over a path-connected, locally path-connected and semilocally
simply connected space, a homomorphism `β` of the fundamental group at `x` onto a group `Q` is
the holonomy of a path-connected quotient covering map for an action of `Q`, and the covering map
identifies the fundamental group of the total space with the kernel of `β`: the class of a loop
in the total space goes to the class of its image. -/
theorem exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x : X) {Q : Type v} [Group Q]
    (β : FundamentalGroup X x →* Q) (hβ : Function.Surjective β) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction Q E) (p : E → X)
      (hp : IsQuotientCoveringMap p Q) (e : p ⁻¹' {x})
      (hx : (⟨p, hp.continuous⟩ : C(E, X)) e.1 = x) (φ : FundamentalGroup E e.1 ≃* β.ker),
      PathConnectedSpace E ∧
      ∀ γ, (φ γ : FundamentalGroup X x) = FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx γ := by
  obtain ⟨E, tE, aE, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (β := (MulEquiv.inv' Q).toMonoidHom.comp β) hX
  have hker : (hp.fundamentalGroupToMulOpposite e).ker = β.ker := by
    rw [he]
    ext γ
    simp [MonoidHom.mem_ker]
  refine ⟨E, tE, aE, p, hp, e, e.2,
    (hp.fundamentalGroupMulEquivKer e).trans (MulEquiv.subgroupCongr hker), ?_, fun γ => rfl⟩
  refine hp.pathConnectedSpace_of_surjective e ?_
  rw [he]
  exact (MulEquiv.inv' Q).surjective.comp hβ
