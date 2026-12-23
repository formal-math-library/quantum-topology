/-
Colimits over slices that split into the slices of the coordinates, and the extension they give.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.ProductColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Values
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Extensions by colimits over split slices

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration and `P` a property of vertices kept by
coCartesian lifts.  Suppose that at a vertex over `⟨n⟩` the pushes along edges over the
projections to `⟨1⟩` map the simplices over the identity cofinally to the product of those at the
`n` coordinates.  A section on the vertices with `P` that inverts their coCartesian edges then has,
on the slice over the vertex, a colimit computed coordinate by coordinate, and it extends to all
of `X` by these colimits.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20; *Higher topos theory*, 4.3.2.13.

## Main definitions and results

* `InfinityCat.DiskKanExtension.invertsCoCartesian_liftPartialSection`
* `InfinityCat.DiskKanExtension.IsCoordinatePush`, `InfinityCat.DiskKanExtension.SplitsInto`
* `InfinityCat.DiskKanExtension.exists_isColimitCylinder_slice`
* `InfinityCat.DiskKanExtension.exists_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.Rectification (idPart toSegalNerve)
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X : SSet.{u}} (π : X ⟶ NFin.{u}) (P : X _⦋0⦌ → Prop)

/-- The map `r` of the simplices over the identities in the slices *is a push to the coordinate*
`i`: it is one along an edge from `x` to `y` over the projection of the index of `x` to that
coordinate. -/
def IsCoordinatePush {x y : X _⦋0⦌} (i : Fin (vertexObj (π ≫ toSegalNerve) x).card)
    (r : (idPart π P x : SSet.{u}) ⟶ (idPart π P y : SSet.{u})) : Prop :=
  ∃ (e : X _⦋1⦌) (h₀ : X.map (vertexMap (0 : Fin 2)).op e = x)
    (_ : X.map (vertexMap (1 : Fin 2)).op e = y)
    (r' : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⟶
      (idPart π P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u}))
    (h : (baseChain (π ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ SegalGamma.mk 1),
    IsPush π P e r' ∧ r' ≍ r ∧
      restrictHom (π ≫ toSegalNerve) (vertexMap (0 : Fin 2)).op e ≫ h =
        eqToHom (congrArg (vertexObj (π ≫ toSegalNerve)) h₀) ≫ SegalGamma.proj _ i

/-- The simplices over the identity in the slice over `x` *split into* shapes with `Q`: pushes to
all coordinates map them cofinally to the product of those over vertices, which have `Q`. -/
def SplitsInto (Q : SSet.{u} → Prop) (x : X _⦋0⦌) : Prop :=
  ∃ (y : Fin (vertexObj (π ≫ toSegalNerve) x).card → X _⦋0⦌)
    (r : ∀ i, (idPart π P x : SSet.{u}) ⟶ (idPart π P (y i) : SSet.{u})),
    (∀ i, IsCoordinatePush π P i (r i)) ∧ SSet.IsCofinal (Pi.lift r) ∧
      ∀ i, Q (idPart π P (y i) : SSet.{u})

variable {π P} {C : Canon.SymmetricMonoidalQuasicategory.{u}}
  {Φ : PartialSection (π ≫ toSegalNerve) C.diagram fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m}

/-- Along a push to a coordinate, the coordinate of the diagram of a section which inverts
coCartesian edges is the pushed diagram of the coordinate. -/
theorem IsCoordinatePush.exists_areEquivalentMaps (hΦ : InvertsCoCartesian π Φ) {x y : X _⦋0⦌}
    {i : Fin (vertexObj (π ≫ toSegalNerve) x).card}
    {r : (idPart π P x : SSet.{u}) ⟶ (idPart π P y : SSet.{u})}
    (hr : IsCoordinatePush π P i r) :
    ∃ a : (idPart π P y : SSet.{u}) ⟶ C.underlying,
      AreEquivalentMaps (((idPart π P x).ι ≫ sliceDiagram _ Φ x (𝟙 _)) ≫ C.projMap i) (r ≫ a) := by
  obtain ⟨e, rfl, rfl, r', h, hp, hr', hh⟩ := hr
  obtain rfl := eq_of_heq hr'
  have hh : restrictHom (π ≫ toSegalNerve) (vertexMap (0 : Fin 2)).op e ≫ h =
      SegalGamma.proj _ i := hh.trans (Category.id_comp _)
  have : Quasicategory (C.diagram.obj (SegalGamma.mk 1)) := C.isQuasicategory _
  refine ⟨_, AreEquivalentMaps.trans (.of_eq ?_) (hp.areEquivalentMaps_sliceDiagram hΦ h)⟩
  refine (Category.assoc _ _ _).trans (congrArg ((idPart π P _).ι ≫ ·) ?_)
  exact (sliceDiagram_comp Φ _ (𝟙 _) (SegalGamma.proj _ i)).symm.trans
    (congrArg (sliceDiagram _ Φ _) ((Category.id_comp _).trans hh.symm))

/-- A section which inverts coCartesian edges has, on a split slice whose simplices over the
identity are right anodyne, a colimit kept by all maps of the diagram. -/
theorem exists_isColimitCylinder_slice {Q : SSet.{u} → Prop} (hQ : C.IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ C.underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hΦ : InvertsCoCartesian π Φ) {x : X _⦋0⦌} (hx : SplitsInto π P Q x)
    (hi : rightAnodyne (idPart π P x).ι) :
    ∃ k z, ι₀ ≫ k = sliceDiagram _ Φ x (𝟙 _) ∧
      ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
        IsColimitCylinder (k ≫ C.diagram.map h) ((C.diagram.map h).app _ z) := by
  have := C.isQuasicategory
  obtain ⟨y, r, hr, hcof, hQy⟩ := hx
  choose a ha using fun i ↦ (hr i).exists_areEquivalentMaps hΦ
  let L := fun i ↦ (idPart π P (y i) : SSet.{u})
  let d := (idPart π P x).ι ≫ sliceDiagram _ Φ x (𝟙 _)
  obtain ⟨d', hd'⟩ := C.exists_proj_equivalent fun i ↦ Pi.π L i ≫ a i
  have hd : AreEquivalentMaps d (Pi.lift r ≫ d') := C.areEquivalentMaps_of_proj fun i ↦
    (ha i).trans (AreEquivalentMaps.trans (.of_eq (congrArg (· ≫ a i) (Pi.lift_π r i)).symm)
      ((AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
        (((hd' i).symm.precomp (Pi.lift r)).trans (.of_eq (Category.assoc _ _ _).symm))))
  obtain ⟨k', z', hk', hc'⟩ := C.exists_isColimitCylinder_of_factors hQ L hQy a
    (fun i ↦ hQc (hQy i) (a i)) d' hd'
  obtain ⟨H', eH', -⟩ := hc'.exists_homotopy
  have hk'₁ : ι₁ ≫ k' = SSet.const z' := eH' ▸ H'.h₁
  have hg := (hcof.isColimitCylinder_precomp_iff hk'₁).2 hc'
  obtain ⟨k₀, z, hk₀, hc₀⟩ := InfinityCat.exists_isColimitCylinder_congr hd.symm
    (by rw [ι₀_comp_assoc, hk']) hg
  obtain ⟨H₀, eH₀, -⟩ := hc₀.exists_homotopy
  have : Mono (idPart π P x).ι := rightAnodyne_le_monomorphisms _ hi
  obtain ⟨k, hk, hk₁, hkk⟩ := exists_cylinder_extension_rightAnodyne _ hi
    (sliceDiagram _ Φ x (𝟙 _)) hk₀ (eH₀ ▸ H₀.h₁)
  refine ⟨k, z, hk, fun c h ↦ ?_⟩
  have hpres : PreservesColimitOf (C.diagram.map h) (Pi.lift r ≫ d') := by
    refine PreservesColimitOf.of_isColimitCylinder (k := Pi.lift r ▷ Δ[1] ≫ k')
      (by rw [ι₀_comp_assoc, hk']) hg ?_
    rw [Category.assoc]
    refine (hcof.isColimitCylinder_precomp_iff
      (by rw [← Category.assoc, hk'₁, SSet.const_comp])).2 ?_
    exact C.preservesColimitOf_map_of_factors hQ h L hQy a (fun i ↦ hQc (hQy i) (a i)) d' hd'
      k' z' hk' hc'
  refine (IsColimitCylinder.precomp_iff_rightAnodyne
    (by rw [← Category.assoc, hk₁, SSet.const_comp]) _ hi).1 ?_
  rw [← Category.assoc, hkk]
  exact hpres.congr_diagram hd.symm k₀ z hk₀ hc₀

section Extension

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The partial section of a map on the vertices with a property which sends their coCartesian
edges to coCartesian edges inverts these. -/
theorem invertsCoCartesian_liftPartialSection (hq : IsSymmetricMonoidal q)
    {g₀ : (X.fullSubcomplex_o P : SSet.{u}) ⟶ V}
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π e.1 → IsCoCartesianEdge q (g₀.app _ e))
    (l : (X.fullSubcomplex_o P : SSet.{u}) ⟶ Rectification.elements q)
    (hl : l ≫ Rectification.elementsBase q = (X.fullSubcomplex_o P).ι ≫ π)
    (hl₀ : l ≫ Rectification.elementsToTotal q = g₀) :
    InvertsCoCartesian π (Rectification.liftPartialSection π l hl) := by
  intro e he hcc c h
  have : ∀ i, Quasicategory ((Rectification.straighten q).obj i) := fun _ ↦
    Rectification.quasicategory_straightenObj hq.isCoCartesianFibration _
  have hfib : IsEquivalenceEdge_o (Edge.mk' ((l.app _ ⟨e, he⟩).fibre 1)) := by
    refine (Rectification.isCoCartesianEdge_value_iff hq.isCoCartesianFibration _).1 ?_
    subst hl₀
    exact hA ⟨e, he⟩ hcc
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_mk'_app
    (isEquivalenceEdge_mk'_app hfib ((FinPtd.ofSegal.{u} ⋙ Rectification.straighten q).map
      (eqToHom (Functor.congr_obj (Rectification.base_liftToRelative π hl ⟨e, he⟩) (Fin.last 1)))))
    ((FinPtd.ofSegal.{u} ⋙ Rectification.straighten q).map h))
  exact (PartialSection.ofMapVal_mk _ (fun σ ↦ Rectification.base_liftToRelative π hl σ) e h he).symm

/-- A map over finite pointed sets on the vertices with a property, which sends their coCartesian
edges to coCartesian edges, extends by colimits over the slices if these are split. -/
theorem exists_extension (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    (hq : IsSymmetricMonoidal q) {Q : SSet.{u} → Prop}
    (hQ : (Rectification.symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (Rectification.symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    {g₀ : (X.fullSubcomplex_o P : SSet.{u}) ⟶ V} (hg₀ : g₀ ≫ q = (X.fullSubcomplex_o P).ι ≫ π)
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π e.1 → IsCoCartesianEdge q (g₀.app _ e)) :
    ∃ (Φ : PartialSection (π ≫ toSegalNerve)
        (FinPtd.ofSegal.{u} ⋙ Rectification.straighten q) fun {_} _ ↦ True)
      (g : X ⟶ Rectification.elements q),
      (∀ (x : X _⦋0⦌) (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
        IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h)) ∧
      (g ≫ Rectification.elementsToTotal q) ≫ q = π ∧
      AreNaturallyEquivalentOver (Rectification.relativeNerveBase (Rectification.straighten q))
        (g ≫ Rectification.elementsToRelativeNerve q)
        (Φ.toMap ≫ (Rectification.segalReindexIso (Rectification.straighten q)).hom) ∧
      AreNaturallyEquivalentOver q
        ((X.fullSubcomplex_o P).ι ≫ g ≫ Rectification.elementsToTotal q) g₀ := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ := Rectification.exists_extension_over hq g₀ hg₀
    fun l hl hl₀ x hx ↦ exists_isColimitCylinder_slice
      (C := Rectification.symmetricMonoidal hq) hQ hQc
      (invertsCoCartesian_liftPartialSection hq hA l hl hl₀) (hsplit x hx)
      (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP)
  refine ⟨Φ, g, fun x c h ↦ ?_, hgq, hg, hgA⟩
  by_cases hx : P x
  · have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ Rectification.straighten q).obj c) :=
      Rectification.quasicategory_straightenObj hq.isCoCartesianFibration _
    exact isColimitCylinder_sliceCocone_of_prop Φ hx h
  · exact hΦc x hx c h

end Extension

end InfinityCat.DiskKanExtension
