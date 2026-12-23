/-
The values of closed cobordisms follow from those of connected ones.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Monoidal
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.DGGPR.EmptyCobordism

/-!
# Closed values from connected values

A closed decorated cobordism is glued from its components, and one without points is a power of
the empty cobordism of weight one.  So two graph functors with the same numbers on connected closed
cobordisms, one of which is not zero, have the same numbers on all closed cobordisms.

## Main results

* `DefectTQFT.closed_induction`: induction over the components of closed cobordisms.
* `DefectTQFT.closed_eq_of_connected`: the values agree.
* `DefectTQFT.exists_monoidalIso_of_connected`: the theory is unique up to monoidal isomorphism.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {obj' : DecoratedSurface C → ModuleCat.{w} k}
  {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
  {μ' : ∀ S T : DecoratedSurface C, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
  {ε' : 𝟙_ (ModuleCat.{w} k) ≅ obj' DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) (hZ' : IsGraphFunctor obj' map' μ' ε')

/-- **Induction over the components of closed cobordisms**: a property of the empty cobordisms
and of the connected ones which passes to composites along the empty surface holds for all. -/
theorem closed_induction {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {motive : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → Prop}
    (hempty : ∀ Y, IsEmpty Y.toBordismB.carrier → motive Y)
    (hconn : ∀ Y, ConnectedSpace Y.toBordismB.carrier → motive Y)
    (hglue : ∀ P Q Y, DecoratedCobordism.IsGluing P Q Y → motive P → motive Q → motive Y)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :
    motive X := by
  have key : ∀ (n : ℕ) (Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (F : Finset Y.toBordismB.carrier), F.card ≤ n →
        (∀ z, ∃ y ∈ F, z ∈ connectedComponent y) → motive Y := by
    intro n
    induction n with
    | zero =>
      intro Y F hF hcov
      refine hempty Y ⟨fun z => ?_⟩
      obtain ⟨y, hy, -⟩ := hcov z
      simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)] at hy
    | succ n ih =>
      intro Y F hF hcov
      by_cases hY : IsEmpty Y.toBordismB.carrier
      · exact hempty Y hY
      obtain ⟨z₀⟩ := not_isEmpty_iff.1 hY
      obtain ⟨x, hx, -⟩ := hcov z₀
      have : LocallyConnectedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
        inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
      have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
        collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
      have : LocallyConnectedSpace Y.toBordismB.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
      let U : TopologicalSpace.Opens Y.toBordismB.carrier :=
        ⟨connectedComponent x, isOpen_connectedComponent⟩
      let V : TopologicalSpace.Opens Y.toBordismB.carrier :=
        ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
      obtain ⟨P, j, hP, hjr, hPw⟩ := Y.exists_isPart U isClosed_connectedComponent 0
      obtain ⟨Q, i, hQ, hir, hQw⟩ :=
        Y.exists_isPart V isOpen_connectedComponent.isClosed_compl Y.weight
      have hg : P.IsGluing Q Y := DecoratedCobordism.isGluing_of_isPart hP hQ
        (by rw [hir, hjr]; rfl) (by rw [hPw, hQw, zero_add])
      have hjo : Topology.IsOpenEmbedding j := .of_continuous_injective_isOpenMap
        hP.isLocalDiffeomorph.contMDiff.continuous hP.injective
        hP.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
      have hio : Topology.IsOpenEmbedding i := .of_continuous_injective_isOpenMap
        hQ.isLocalDiffeomorph.contMDiff.continuous hQ.injective
        hQ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
      have hPc : ConnectedSpace P.toBordismB.carrier := by
        have h1 : IsConnected (j ⁻¹' connectedComponent x) :=
          isConnected_connectedComponent.preimage_of_isOpenMap hP.injective hjo.isOpenMap
            (hjr ▸ subset_rfl)
        rw [show j ⁻¹' connectedComponent x = univ from eq_univ_of_forall fun p =>
          hjr.subset (mem_range_self p)] at h1
        exact connectedSpace_iff_univ.2 h1
      classical
      let F' : Finset Q.toBordismB.carrier := F.preimage i hQ.injective.injOn
      have hF' : F'.card ≤ n := by
        have h1 : F'.image i ⊆ F.erase x := fun y hy => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_erase.2 ⟨fun h => hir.subset (mem_range_self q)
            (show i q ∈ connectedComponent x from h ▸ mem_connectedComponent),
            Finset.mem_preimage.1 hq⟩
        have h2 := Finset.card_le_card h1
        rw [Finset.card_image_of_injective _ hQ.injective, Finset.card_erase_of_mem hx] at h2
        omega
      have hQcov : ∀ q, ∃ p ∈ F', q ∈ connectedComponent p := fun q => by
        obtain ⟨y, hy, hqy⟩ := hcov (i q)
        have hyx : y ∈ (V : Set Y.toBordismB.carrier) := fun h => hir.subset (mem_range_self q)
          (show i q ∈ connectedComponent x by rw [connectedComponent_eq h]; exact hqy)
        obtain ⟨p, rfl⟩ := hir.ge hyx
        have hsub : connectedComponent (i p) ⊆ range i :=
          (show IsClopen (range i) from ⟨(isCompact_range hio.continuous).isClosed,
            hio.isOpen_range⟩).connectedComponent_subset (mem_range_self p)
        exact ⟨p, Finset.mem_preimage.2 hy,
          (isPreconnected_connectedComponent.preimage_of_isOpenMap hQ.injective hio.isOpenMap
            hsub).subset_connectedComponent mem_connectedComponent hqy⟩
      exact hglue P Q Y hg (hconn P hPc) (ih Q F' hF' hQcov)
  have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace X.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : X.toBordismB.carrier => connectedComponent x)
    (fun x _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  refine key F.card X F le_rfl fun z => ?_
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hF (mem_univ z))
  exact ⟨x, hx, hz⟩


include hZ

/-- An empty closed cobordism has the power of the factor of the weight. -/
theorem map_of_isEmpty {c : kˣ}
    (hc : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (n : ℤ),
        map (MappingCylinder.reweight X n) = ((c ^ (n - X.weight) : kˣ) : k) • map X)
    (Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hY : IsEmpty Y.toBordismB.carrier) :
    ε.hom ≫ map Y ≫ ε.inv = ((c ^ Y.weight : kˣ) : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) := by
  let e : (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier := Diffeomorph.refl _ _ _
  let E := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0
  have hE : E.IsMappingCylinder e := DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _
  have hd : Y.IsDiffeomorphic (MappingCylinder.reweight E Y.weight) := by
    have : IsEmpty (EuclideanHalfSpace 1 ×
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
    have : IsEmpty (MappingCylinder.reweight E Y.weight).toBordismB.carrier :=
      DecoratedCobordism.isEmpty_carrier_ofIsEmpty _ _ 0
    refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ E.toBordismB.carrier
              contMDiff_toFun := fun x => isEmptyElim x
              contMDiff_invFun := fun x => isEmptyElim x },
      ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _, ⟨1, one_pos, fun p => isEmptyElim p⟩,
        ⟨1, one_pos, fun p => isEmptyElim p⟩⟩, ?_, rfl⟩
    refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim (α := E.toBordismB.carrier) z.1
    · ext w
      exact isEmptyElim (α := E.toBordismB.carrier)
        (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  have hw : E.weight = 0 := hE.choose_spec.2.2
  rw [hZ.map_congr _ _ hd, hc, hZ.map_id _ E hE, hw, sub_zero]
  simp

include hZ'

/-- **Closed values from connected values.** -/
theorem closed_eq_of_connected
    (hconn : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier →
        ε.hom ≫ map X ≫ ε.inv = ε'.hom ≫ map' X ≫ ε'.inv)
    (hne : ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier ∧
        ε.hom ≫ map X ≫ ε.inv ≠ 0)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) :
    ε.hom ≫ map X ≫ ε.inv = ε'.hom ≫ map' X ≫ ε'.inv := by
  obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor hZ
  obtain ⟨c', hc'⟩ := MappingCylinder.exists_weightFactor hZ'
  have hcc : c = c' := by
    obtain ⟨Y, hY, hY0⟩ := hne
    have h1 := hconn (MappingCylinder.reweight Y (Y.weight + 1)) hY
    rw [hc, hc', add_sub_cancel_left, zpow_one, zpow_one, Linear.smul_comp, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, ← hconn Y hY, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at h1
    exact Units.ext (h1.resolve_right hY0)
  refine closed_induction (fun Y hY => ?_) hconn (fun P Q Y hg hP hQ => ?_) X
  · rw [map_of_isEmpty hZ (fun X n => hc X n) Y hY, map_of_isEmpty hZ' (fun X n => hc' X n) Y hY,
      hcc]
  · have h3 : (ε.hom ≫ map P ≫ ε.inv) ≫ ε.hom ≫ map Q ≫ ε.inv =
        (ε'.hom ≫ map' P ≫ ε'.inv) ≫ ε'.hom ≫ map' Q ≫ ε'.inv := by rw [hP, hQ]
    rw [hZ.map_comp P Q Y hg, hZ'.map_comp P Q Y hg]
    simpa using h3

/-- **Uniqueness of a theory of the universal construction**: it is determined up to a natural
monoidal isomorphism by its numbers on connected closed cobordisms, one of which is not zero. -/
theorem exists_monoidalIso_of_connected
    {τ τ' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hU : ReshetikhinTuraev.IsUniversalConstruction k τ obj map ε)
    (hU' : ReshetikhinTuraev.IsUniversalConstruction k τ' obj' map' ε')
    (hconn : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier →
        ε.hom ≫ map X ≫ ε.inv = ε'.hom ≫ map' X ≫ ε'.inv)
    (hne : ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier ∧
        ε.hom ≫ map X ≫ ε.inv ≠ 0) :
    ∃ Φ : ∀ S : DecoratedSurface C, obj S ≅ obj' S,
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        map M ≫ (Φ T).hom = (Φ S).hom ≫ map' M) ∧
      (∀ S T : DecoratedSurface C, (μ S T).hom ≫ (Φ (S.sum T)).hom =
        ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (μ' S T).hom) ∧
      ε.hom ≫ (Φ DecoratedSurface.empty).hom = ε'.hom :=
  exists_monoidalIso_of_closed hZ hZ' (closed_eq_of_connected hZ hZ' hconn hne) hU hU'

end DefectTQFT

end
