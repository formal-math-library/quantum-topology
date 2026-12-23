/-
The entries of diagrams read between relabellings of their codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeEdges
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DottedBigon
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelInverse

/-!
# Entries read between relabelled codes

Relabellings of the codes of two diagrams identify the morphisms between their states with the
dotted morphisms between the copies of these states.  Composites, identities and edges correspond,
and the entries of a map read from one of the codes between the relabellings are those of that map.
So identities between composites summed over states may be checked on the relabelled codes.

## Main definitions and results

* `ClarkMorrisonWalker.relabelledHom`: the identification;
* `ClarkMorrisonWalker.relabelledHom_edgeMap`, `relabelledHom_chainEntry_readChainMap`;
* `ClarkMorrisonWalker.sum_relabelledHom`: sums over states.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (DisorientedLocalCob dottedDisorientedRelations dottedMap mapEntry
  disorientedComplex)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}
  {D E F : Canon.LinkDiagram}

/-- The state as a state of a relabelling of the code. -/
abbrev imageState (M : X.linkCode.Relabelling D) (a : Fin X.numCrossings → Bool) :
    Finset (Fin D.numCrossings) :=
  (X.toCode.1.stateFinset a).image M.crossing

/-- States and states of the relabelled code correspond. -/
theorem imageState_bijective (M : X.linkCode.Relabelling D) :
    Function.Bijective (imageState M) :=
  Function.Bijective.comp
    (g := fun B : Finset (Fin X.linkCode.numCrossings) => B.image M.crossing)
    ⟨Finset.image_injective M.crossing.injective, fun B => ⟨B.image M.crossing.symm, by
      show (B.image M.crossing.symm).image M.crossing = B
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩⟩
    X.toCode.1.stateFinset.bijective

variable (R ω) in
/-- The smoothing of a code at a state, as an object of the dotted category. -/
abbrev dottedObject (D : Canon.LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    DisorientedLocalCob (dottedDisorientedRelations R ω) :=
  DisorientedLocalCob.of (Canon.ClarkMorrisonWalker.disorientedSmoothing D B)

variable (R ω) in
/-- The cylinder between a state and its copy. -/
def imageIso (M : X.linkCode.Relabelling D) (a : Fin X.numCrossings → Bool) :
    dottedObject R ω X.linkCode (X.toCode.1.stateFinset a) ≅
      dottedObject R ω D (imageState M a) :=
  letI := Canon.ClarkMorrisonWalker.isIso_dottedMap_disorientedRelabelEntry (R := R) (ω := ω) M
    (B := X.toCode.1.stateFinset a) (B₁ := imageState M a) rfl
  asIso (dottedMap (disorientedRelabelEntry R ω M (X.toCode.1.stateFinset a) (imageState M a)))

variable (R ω) in
/-- Morphisms between states as dotted morphisms between their copies. -/
def relabelledHom (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E)
    (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool) :
    (stateObject R ω X a ⟶ stateObject R ω Y a') ≃ₗ[R]
      (dottedObject R ω D (imageState M a) ⟶ dottedObject R ω E (imageState N a')) :=
  (recordHom R ω X Y a a').trans
    (Linear.homCongr R (imageIso R ω M a) (imageIso R ω N a'))

theorem relabelledHom_apply (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E)
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    (x : stateObject R ω X a ⟶ stateObject R ω Y a') :
    relabelledHom R ω M N a a' x =
      (imageIso R ω M a).inv ≫ recordHom R ω X Y a a' x ≫ (imageIso R ω N a').hom := by
  simp [relabelledHom, Linear.homCongr_apply]

/-- Composites correspond. -/
theorem relabelledHom_comp (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E)
    (P : Z.linkCode.Relabelling F) {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool} {a'' : Fin Z.numCrossings → Bool}
    (x : stateObject R ω X a ⟶ stateObject R ω Y a')
    (y : stateObject R ω Y a' ⟶ stateObject R ω Z a'') :
    relabelledHom R ω M P a a'' (x ≫ y) =
      relabelledHom R ω M N a a' x ≫ relabelledHom R ω N P a' a'' y := by
  rw [relabelledHom_apply, relabelledHom_apply, relabelledHom_apply,
    homEquivOfRelabellings_comp _ (Y.toCode.1.codeRelabelling Y.toCode.2
      (Y.toCode.1.mem_stateFinset a')) _ x y]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Identities correspond. -/
theorem relabelledHom_id (M : X.linkCode.Relabelling D) (a : Fin X.numCrossings → Bool) :
    relabelledHom R ω M M a a (𝟙 _) = 𝟙 _ := by
  have h : recordHom R ω X X a a (𝟙 (stateObject R ω X a)) = 𝟙 _ :=
    (homEquivOfRelabellings_apply _ _ _).trans
      (((congrArg (fun z => _ ≫ z ≫ _) ((toOtherDisCob R ω).map_id _)).trans
        (congrArg (_ ≫ ·) (Category.id_comp _))).trans (otherClass_lower_upper _))
  rw [relabelledHom_apply]
  exact ((congrArg (fun z => _ ≫ z ≫ _) h).trans (congrArg (_ ≫ ·) (Category.id_comp _))).trans
    (imageIso R ω M a).inv_hom_id

/-- **Edges correspond.** -/
theorem relabelledHom_edgeMap (M : X.linkCode.Relabelling D) (a a' : Fin X.numCrossings → Bool) :
    relabelledHom R ω M M a a' (X.toCode.1.edgeMap X.toCode.2 R ω a a') =
      dottedMap (Canon.ClarkMorrisonWalker.edgeMap ω D (imageState M a) (imageState M a')) := by
  rw [relabelledHom_apply, Iso.inv_comp_eq]
  refine (congrArg (· ≫ _) (X.toCode.1.codeHom_edgeMap X.toCode.2 a a')).trans ?_
  refine ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans (congrArg dottedMap
    (Canon.ClarkMorrisonWalker.disorientedRelabelEntry_comp_edgeMap M rfl rfl).symm)).trans ?_
  exact Canon.ClarkMorrisonWalker.dottedMap_comp _ _

/-- The cylinder back is the entry of the inverse relabelling. -/
theorem imageIso_inv (M : X.linkCode.Relabelling D) (a : Fin X.numCrossings → Bool) :
    (imageIso R ω M a).inv = dottedMap (disorientedRelabelEntry R ω M.inverse (imageState M a)
      (X.toCode.1.stateFinset a)) := by
  refine Iso.inv_ext ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans ?_)
  exact (congrArg dottedMap (Canon.ClarkMorrisonWalker.relabelEntry_comp_inverse M _)).trans
    (CategoryTheory.Functor.map_id _ _)

/-- **The entries of a read map are those of the map between the relabellings.** -/
theorem relabelledHom_chainEntry_readChainMap
    {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω X.linkCode}
    {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω Y.linkCode}
    {hD : Canon.ClarkMorrisonWalker.IsSquareZero R ω D}
    {hE : Canon.ClarkMorrisonWalker.IsSquareZero R ω E}
    (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E)
    {ρ : disorientedComplex X.linkCode hX' ⟶ disorientedComplex D hD}
    (f : disorientedComplex D hD ⟶ disorientedComplex E hE)
    {ρ' : disorientedComplex E hE ⟶ disorientedComplex Y.linkCode hY'}
    (hρ : (Canon.LinkHomology.MovieStep.relabel M).IsDisorientedStepMap ρ)
    (hρ' : (Canon.LinkHomology.MovieStep.relabel N.inverse).IsDisorientedStepMap ρ')
    (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool) :
    relabelledHom R ω M N a a'
        (chainEntry (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) a a') =
      dottedMap (mapEntry f (imageState M a) (imageState N a')) := by
  have e : (Y.toCode.1.stateFinset a').image N.inverse.crossing.symm = imageState N a' := by
    refine Finset.image_congr fun c _ => N.inverse.crossing.symm_apply_eq.2 ?_
    exact ((Canon.LinkDiagram.Relabelling.crossing_inverse N _).trans
      (N.crossing.symm_apply_apply c)).symm
  rw [relabelledHom_apply, recordHom_chainEntry_readChainMap,
    Canon.ClarkMorrisonWalker.mapEntry_dressed M N.inverse f hρ hρ', e,
    Canon.ClarkMorrisonWalker.dottedMap_comp, Canon.ClarkMorrisonWalker.dottedMap_comp,
    ← imageIso_inv N a']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (imageIso R ω M a).inv_hom_id_assoc _

/-- **Sums of composites over states** are those of the composites of the copies. -/
theorem sum_relabelledHom (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E)
    (P : Z.linkCode.Relabelling F) {a : Fin X.numCrossings → Bool}
    {a'' : Fin Z.numCrossings → Bool} (kept : (Fin Y.numCrossings → Bool) → Prop)
    [DecidablePred kept] (kept' : Finset (Fin E.numCrossings) → Prop) [DecidablePred kept']
    (hk : ∀ v, kept v ↔ kept' (imageState N v))
    {x : ∀ v, stateObject R ω X a ⟶ stateObject R ω Y v}
    {y : ∀ v, stateObject R ω Y v ⟶ stateObject R ω Z a''}
    {x' : ∀ B, dottedObject R ω D (imageState M a) ⟶ dottedObject R ω E B}
    {y' : ∀ B, dottedObject R ω E B ⟶ dottedObject R ω F (imageState P a'')}
    (hx : ∀ v, kept v → x' (imageState N v) = relabelledHom R ω M N a v (x v))
    (hy : ∀ v, kept v → y' (imageState N v) = relabelledHom R ω N P v a'' (y v)) :
    relabelledHom R ω M P a a'' (∑ v ∈ Finset.univ.filter kept, x v ≫ y v) =
      ∑ B ∈ Finset.univ.filter kept', x' B ≫ y' B := by
  rw [map_sum]
  refine Finset.sum_bij (fun v _ => imageState N v)
    (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hk v).1 (Finset.mem_filter.1 hv).2⟩)
    (fun _ _ _ _ h => (imageState_bijective N).1 h) (fun B hB => ?_) fun v hv => ?_
  · obtain ⟨v, rfl⟩ := (imageState_bijective N).2 B
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hk v).2 (Finset.mem_filter.1 hB).2⟩, rfl⟩
  · rw [relabelledHom_comp M N P, hx v (Finset.mem_filter.1 hv).2,
      hy v (Finset.mem_filter.1 hv).2]

end ClarkMorrisonWalker

end
