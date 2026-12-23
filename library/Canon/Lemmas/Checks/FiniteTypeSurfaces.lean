/-
Surfaces of finite type as closed oriented surfaces without finitely many points.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.FiniteType

/-!
# Surfaces of finite type

`Surface.IsFiniteType` asks for finitely many connected components, each a connected closed
surface of some genus without finitely many points.  The source removes finitely many points from
a closed oriented surface.  The two agree, for surfaces with any number of components.

* `Checks.FiniteTypeSurface.isFiniteType_iff`: the definition in the form of the source.
-/

open BordismB Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.FiniteTypeSurface

universe u

open scoped Classical in
/-- The points of a part `K` of a space that are off a finite set `V`, inside `K` and inside the
complement of `V`. -/
def complPart {S : Type*} [TopologicalSpace S] (K : Set S) (V : Finset S) :
    {x : K // x ∉ V.subtype (· ∈ K)} ≃ₜ ↥(Subtype.val ⁻¹' K : Set {x : S // x ∉ V}) where
  toFun x := ⟨⟨x.1.1, fun h => x.2 (Finset.mem_subtype.2 h)⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 ((Finset.mem_subtype (p := (· ∈ K))).1 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Removing finitely many points from a space with open components, each of them a closed
surface, removes them from each component. -/
theorem connectedComponent_compl_finset {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    (h : ∀ x : S, ∃ g, Surface.IsOfType (connectedComponent x) g 0 0) (V : Finset S)
    (y : {x : S // x ∉ V}) :
    connectedComponent y = Subtype.val ⁻¹' connectedComponent (y : S) ∧
      ∃ g p : ℕ, Surface.IsOfType (connectedComponent y) g 0 p := by
  classical
  obtain ⟨g, hg⟩ := h y
  have hW := hg.compl_finset (V.subtype (· ∈ connectedComponent (y : S)))
  have hconn : IsPreconnected
      (Subtype.val ⁻¹' connectedComponent (y : S) : Set {x : S // x ∉ V}) := by
    have := hW.connectedSpace
    have := (complPart (connectedComponent (y : S)) V).surjective.connectedSpace
      (complPart (connectedComponent (y : S)) V).continuous
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have heq : connectedComponent y = Subtype.val ⁻¹' connectedComponent (y : S) :=
    Subset.antisymm
      ((isClopen_connectedComponent.preimage continuous_subtype_val).connectedComponent_subset
        mem_connectedComponent)
      (hconn.subset_connectedComponent mem_connectedComponent)
  exact ⟨heq, g, _, hW.of_homeomorph
    ((complPart (connectedComponent (y : S)) V).trans (Homeomorph.setCongr heq.symm))⟩

/-- What is left of a closed oriented surface after removing finitely many points is a surface of
finite type. -/
theorem isFiniteType_compl_finset (S : ClosedOrientedManifold 2) (V : Finset S.carrier) :
    Surface.IsFiniteType {x : S.carrier // x ∉ V} := by
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have key := connectedComponent_compl_finset
    (FurtherTheory.OddTheory.exists_isOfType_connectedComponent S) V
  refine ⟨Finite.of_injective (Continuous.connectedComponentsMap (continuous_subtype_val :
    Continuous (Subtype.val : {x : S.carrier // x ∉ V} → S.carrier))) fun c c' h => ?_,
    fun y => (key y).2⟩
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c'
  refine ConnectedComponents.coe_eq_coe'.2 ?_
  rw [(key b).1]
  exact ConnectedComponents.coe_eq_coe'.1 h

/-- A connected surface of finite type is a closed oriented surface without finitely many
points. -/
theorem exists_of_isOfType {X : Type u} [TopologicalSpace X] {g p : ℕ}
    (h : Surface.IsOfType X g 0 p) : ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (X ≃ₜ {x : S.carrier // x ∉ V}) := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  have := (isCompact_iff_compactSpace.1 (Surface.isCompact_standard g))
  exact ⟨{ carrier := Surface.standard g, orientation := Surface.standardOrientation g }, P,
    ⟨e.trans ((Homeomorph.refl _).subtype fun x => by simp)⟩⟩

/-- A part of a disjoint union is the disjoint union of its two parts. -/
def sumPart {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (p : S ⊕ T → Prop) :
    {x : S // p (Sum.inl x)} ⊕ {y : T // p (Sum.inr y)} ≃ₜ {z : S ⊕ T // p z} :=
  Equiv.subtypeSum.symm.toHomeomorphOfContinuousOpen
    (continuous_sum_dom.2 ⟨(continuous_inl.comp continuous_subtype_val).subtype_mk fun x => x.2,
      (continuous_inr.comp continuous_subtype_val).subtype_mk fun x => x.2⟩)
    (isOpenMap_sum.2 ⟨fun U hU => by
      obtain ⟨O, hO, rfl⟩ := hU
      refine ⟨Sum.inl '' O, isOpenMap_inl O hO, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hz⟩, hx, rfl⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x.1, hx, congrArg Subtype.val h⟩, fun U hU => by
      obtain ⟨O, hO, rfl⟩ := hU
      refine ⟨Sum.inr '' O, isOpenMap_inr O hO, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hz⟩, hx, rfl⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x.1, hx, congrArg Subtype.val h⟩⟩)

/-- The disjoint union of two closed oriented surfaces without finitely many points is of this
kind. -/
theorem exists_sum {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (X ≃ₜ {x : S.carrier // x ∉ V}))
    (hY : ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (Y ≃ₜ {x : S.carrier // x ∉ V})) :
    ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (X ⊕ Y ≃ₜ {x : S.carrier // x ∉ V}) := by
  obtain ⟨S, V, ⟨e⟩⟩ := hX
  obtain ⟨T, W, ⟨f⟩⟩ := hY
  exact ⟨S.sum T, V.disjSum W, ⟨(e.sumCongr f).trans
    ((((Homeomorph.refl _).subtype fun x => by simp).sumCongr
      ((Homeomorph.refl _).subtype fun x => by simp)).trans
      (sumPart fun z : S.carrier ⊕ T.carrier => z ∉ V.disjSum W))⟩⟩

/-- A space is the disjoint union of a part that is open and closed and of the rest. -/
def sumCompl {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClopen K) : K ⊕ ↥Kᶜ ≃ₜ X :=
  haveI : DecidablePred (· ∈ K) := Classical.decPred _
  (Equiv.Set.sumCompl K).toHomeomorphOfContinuousOpen
    (continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_subtype_val⟩)
    (isOpenMap_sum.2 ⟨hK.isOpen.isOpenMap_subtype_val, hK.compl.isOpen.isOpenMap_subtype_val⟩)

/-- Off a component of a space the components are those of the space. -/
theorem connectedComponent_compl {X : Type*} [TopologicalSpace X] {x : X}
    (y : ↥(connectedComponent x)ᶜ) :
    Subtype.val '' connectedComponent y = connectedComponent (y : X) := by
  have hsub : connectedComponent (y : X) ⊆ (connectedComponent x)ᶜ := fun z hz hzx =>
    y.2 (((connectedComponent_eq hz).trans (connectedComponent_eq hzx).symm).subset
      mem_connectedComponent)
  refine Subset.antisymm (continuous_subtype_val.image_connectedComponent_subset y) fun z hz => ?_
  have himage : Subtype.val '' (Subtype.val ⁻¹' connectedComponent (y : X) :
      Set ↥(connectedComponent x)ᶜ) = connectedComponent (y : X) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  have hconn : IsPreconnected (Subtype.val ⁻¹' connectedComponent (y : X) :
      Set ↥(connectedComponent x)ᶜ) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himage]
    exact isPreconnected_connectedComponent
  exact ⟨⟨z, hsub hz⟩, hconn.subset_connectedComponent mem_connectedComponent hz, rfl⟩

/-- Every surface of finite type is a closed oriented surface without finitely many points. -/
theorem exists_of_isFiniteType (n : ℕ) {X : Type u} [TopologicalSpace X]
    (h : Surface.IsFiniteType X) (hn : Nat.card (ConnectedComponents X) = n) :
    ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (X ≃ₜ {x : S.carrier // x ∉ V}) := by
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact ⟨ClosedOrientedManifold.empty 2, ∅, ⟨Homeomorph.empty⟩⟩
    · obtain ⟨hfin, htype⟩ := h
      have hopen : IsOpen (connectedComponent x) :=
        ConnectedComponents.discreteTopology_iff.1 inferInstance x
      let φ : ConnectedComponents ↥(connectedComponent x)ᶜ → ConnectedComponents X :=
        Continuous.connectedComponentsMap continuous_subtype_val
      have hφ : Function.Injective φ := fun c c' h => by
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c'
        have h' : (a : X) ∈ connectedComponent (b : X) := ConnectedComponents.coe_eq_coe'.1 h
        rw [← connectedComponent_compl b] at h'
        obtain ⟨a', ha', haa⟩ := h'
        exact ConnectedComponents.coe_eq_coe'.2 (Subtype.ext haa ▸ ha')
      have hx : (x : ConnectedComponents X) ∉ range φ := by
        rintro ⟨c, hc⟩
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
        exact a.2 (ConnectedComponents.coe_eq_coe'.1 hc)
      have hfin' : Finite (ConnectedComponents ↥(connectedComponent x)ᶜ) := Finite.of_injective φ hφ
      have hlt : Nat.card (ConnectedComponents ↥(connectedComponent x)ᶜ) < n := by
        have := Fintype.ofFinite (ConnectedComponents X)
        have := Fintype.ofFinite (ConnectedComponents ↥(connectedComponent x)ᶜ)
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem φ hφ hx
      have hrest : Surface.IsFiniteType ↥(connectedComponent x)ᶜ := by
        refine ⟨hfin', fun y => ?_⟩
        obtain ⟨g, p, hgp⟩ := htype y
        exact ⟨g, p, hgp.of_homeomorph ((Topology.IsEmbedding.subtypeVal.homeomorphImage
          (connectedComponent y)).trans (Homeomorph.setCongr (connectedComponent_compl y))).symm⟩
      obtain ⟨g, p, hgp⟩ := htype x
      obtain ⟨S, V, ⟨e⟩⟩ := exists_sum (exists_of_isOfType hgp) (ih _ hlt hrest rfl)
      exact ⟨S, V, ⟨(sumCompl ⟨isClosed_connectedComponent, hopen⟩).symm.trans e⟩⟩

/-- Being of finite type is invariant under homeomorphisms. -/
theorem isFiniteType_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Surface.IsFiniteType Y) : Surface.IsFiniteType X := by
  have himage (x : X) : e '' connectedComponent x = connectedComponent (e x) := by
    have h := e.image_connectedComponentIn (mem_univ x)
    rwa [image_univ, e.range_coe, connectedComponentIn_univ, connectedComponentIn_univ] at h
  obtain ⟨hfin, htype⟩ := h
  refine ⟨Finite.of_injective (Continuous.connectedComponentsMap e.continuous)
    fun c c' h => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c'
    have h' : e a ∈ connectedComponent (e b) := ConnectedComponents.coe_eq_coe'.1 h
    rw [← himage, e.injective.mem_set_image] at h'
    exact ConnectedComponents.coe_eq_coe'.2 h'
  · obtain ⟨g, p, hgp⟩ := htype (e x)
    exact ⟨g, p, hgp.of_homeomorph ((e.image _).trans (Homeomorph.setCongr (himage x))).symm⟩

/-- The source's form: a surface is of finite type exactly when it is what is left of a closed
oriented surface, with any number of components, after removing finitely many points. -/
theorem isFiniteType_iff {X : Type u} [TopologicalSpace X] :
    Surface.IsFiniteType X ↔ ∃ (S : ClosedOrientedManifold 2) (V : Finset S.carrier),
      Nonempty (X ≃ₜ {x : S.carrier // x ∉ V}) :=
  ⟨fun h => exists_of_isFiniteType _ h rfl, fun ⟨S, V, ⟨e⟩⟩ =>
    isFiniteType_of_homeomorph e (isFiniteType_compl_finset S V)⟩

end Checks.FiniteTypeSurface
