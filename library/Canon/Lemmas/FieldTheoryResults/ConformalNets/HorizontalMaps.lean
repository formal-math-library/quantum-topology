/-
Horizontal composition of defects on isomorphisms lying over isomorphisms of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedHom
import Canon.Lemmas.VonNeumann.ConnesFusion.PullMiddle
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# Horizontal composition of defects on morphisms

A fusion of defects is carried along isomorphisms of the three nets: the realisation on two
vacuum sectors is pulled back along the isomorphism of the middle nets. So two isomorphisms of
defects over isomorphisms of nets that agree on the middle one have exactly one fusion, and for
chosen fusions the composition of composable defects is functorial, strictly compatible with
sources and targets.

## Main definitions

* `FieldTheoryResults.ConformalNets.transportFusion`: a fusion carried along isomorphisms of nets.
* `FieldTheoryResults.ConformalNets.Operations.compObj`, `FieldTheoryResults.ConformalNets.Operations.compMap`: the
  composition of composable defects and of their morphisms.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_fusedIso`: the fusion of two isomorphisms of defects.
* `FieldTheoryResults.ConformalNets.Operations.compMap_id`, `FieldTheoryResults.ConformalNets.Operations.compMap_comp`:
  composition is functorial.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A A' B B' C C' : Net} {D : BicolouredNet A B} {E : BicolouredNet B C}
  {F : BicolouredNet A C}

/-- A transported bicoloured net is the old one over the isomorphisms of the nets. -/
def transportNetIso (α : NetIso A' A) (β : NetIso B' B) (D : BicolouredNet A B) :
    DefectIsoOver α β (transportNet α β D) D :=
  ⟨fun I => NormalStarAlgHom.id (D.alg I).alg, fun _ => Function.bijective_id, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- A fusion carried along isomorphisms of the three nets, with the same two maps. -/
def transportFusion (α : NetIso A' A) (β : NetIso B' B) (γ : NetIso C' C)
    (φ : BicolouredNet.Fusion D E F) :
    BicolouredNet.Fusion (transportNet α β D) (transportNet β γ E) (transportNet α γ F) where
  left := φ.left
  right := φ.right
  left_natural := φ.left_natural
  right_natural := φ.right_natural
  left_white g g' hg x := φ.left_white g g' hg (α.hom _ x)
  right_black g g' hg x := φ.right_black g g' hg (γ.hom _ x)
  generate := φ.generate
  realised := by
    obtain ⟨H, K, ⟨S, hS⟩, ⟨T, hT⟩, G, π, hinj, hn, h₁, h₂⟩ := φ.realised
    let H' := transportSector rfl rfl (transportNetIso α β D) (transportNetIso α β D) H
    let K' := transportSector rfl rfl (transportNetIso β γ E) (transportNetIso β γ E) K
    let G' : Sector.Gluing H' K' :=
      ⟨_, G.product.pullMiddle (X' := H'.firstBimodule) (Y' := K'.secondBimodule)
        (β.hom gluingInterval) (β.bijective gluingInterval) (LinearIsometryEquiv.refl ℂ H.space)
        (fun _ _ => rfl)
        (fun y v => congrArg (fun z => H.black _ isBlack_gluingBlack z v)
          (β.natural toGluingBlack y))
        (LinearIsometryEquiv.refl ℂ K.space)
        (fun y v => congrArg (fun z => K.white _ isWhite_gluingWhite z v)
          (β.natural toGluingWhite y))
        (fun _ _ => rfl)⟩
    refine ⟨H', K', ⟨S, hS⟩, ⟨T, hT⟩, G', π, hinj, hn, fun x ξ ξ' η h => ?_,
      fun y ξ η => h₂ y _ η⟩
    exact h₁ x _ _ η h

/-- An isomorphism over isomorphisms of nets as one with a transported bicoloured net. -/
def DefectIsoOver.toIso {α : NetIso A A'} {β : NetIso B B'} {D : BicolouredNet A B}
    {D' : BicolouredNet A' B'} (δ : DefectIsoOver α β D D') :
    DefectIso D (transportNet α β D') :=
  ⟨δ.hom, δ.bijective, δ.natural, δ.natural_white, δ.natural_black⟩

/-- **Two isomorphisms of defects over isomorphisms of nets that agree on the middle have exactly
one fusion.** -/
theorem existsUnique_fusedIso (hB : B.IsConformal) {D' : BicolouredNet A' B'}
    {E' : BicolouredNet B' C'} {F' : BicolouredNet A' C'} (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F') {α : NetIso A A'} {β : NetIso B B'} {γ : NetIso C C'}
    (δ : DefectIsoOver α β D D') (ε : DefectIsoOver β γ E E') :
    ∃! κ : DefectIsoOver α γ F F', IsFusedIso φ φ' δ ε κ := by
  obtain ⟨κ, hκ, hu⟩ :=
    exists_fusedHom hB φ (transportFusion α β γ φ') δ.toIso ε.toIso
  refine ⟨⟨κ.hom, κ.bijective, κ.natural, κ.natural_white, κ.natural_black⟩, hκ, fun κ' h => ?_⟩
  exact DefectIsoOver.ext fun I x => congrArg (fun θ : DefectIso F _ => θ.hom I x)
    (hu κ'.toIso h)

/-- A defect seen from an equal net on the white side. -/
def castSrc {Y : DefectObj} {P : FiniteNet} (e : P = Y.src) : Defect P Y.tgt :=
  (congrArg (Defect · Y.tgt) e).mpr Y.defect

/-- An isomorphism of defects seen from equal nets on the white side. -/
def castSrcIso {Y Y' : DefectObj} {P P' : FiniteNet} (e : P = Y.src) (e' : P' = Y'.src)
    (φ : P ⟶ P') (g : Y ⟶ Y') (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src) :
    DefectIsoOver φ g.tgt (castSrc e).net
      (castSrc e').net := by
  subst e e'
  exact ⟨g.iso.hom, g.iso.bijective, g.iso.natural,
    fun k x => (g.iso.natural_white k x).trans <| congrArg (fun t => Y'.defect.net.white k t)
      (congrArg (fun f : NetIso Y.src.net Y'.src.net => f.hom _ x)
        (show φ = g.src by simpa using w)).symm,
    g.iso.natural_black⟩

/-- Seeing an isomorphism from equal nets respects composition. -/
theorem castSrcIso_comp {Y Y' Y'' : DefectObj} {P P' P'' : FiniteNet} (e : P = Y.src)
    (e' : P' = Y'.src) (e'' : P'' = Y''.src) (φ : P ⟶ P') (φ' : P' ⟶ P'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : φ' ≫ eqToHom e'' = eqToHom e' ≫ g'.src)
    (w'' : (φ ≫ φ') ≫ eqToHom e'' = eqToHom e ≫ (g ≫ g').src) :
    castSrcIso e e'' (φ ≫ φ') (g ≫ g') w'' =
      (castSrcIso e e' φ g w).comp (castSrcIso e' e'' φ' g' w') := by
  subst e e' e''
  rfl

/-- Seeing an identity from equal nets gives an identity. -/
theorem castSrcIso_id {Y : DefectObj} {P : FiniteNet} (e : P = Y.src)
    (w : 𝟙 P ≫ eqToHom e = eqToHom e ≫ DefectObj.srcFunctor.map (𝟙 Y)) :
    castSrcIso e e (𝟙 P) (𝟙 Y) w =
      DefectIsoOver.id (castSrc e).net := by
  subst e
  rfl

/-- The identity is the fusion of two identities. -/
theorem isFusedIso_id (φ : BicolouredNet.Fusion D E F) :
    IsFusedIso φ φ (DefectIsoOver.id D) (DefectIsoOver.id E) (DefectIsoOver.id F) :=
  fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Fusions of isomorphisms compose. -/
theorem IsFusedIso.comp {A'' B'' C'' : Net} {D' : BicolouredNet A' B'} {E' : BicolouredNet B' C'}
    {F' : BicolouredNet A' C'} {D'' : BicolouredNet A'' B''} {E'' : BicolouredNet B'' C''}
    {F'' : BicolouredNet A'' C''} {φ : BicolouredNet.Fusion D E F}
    {φ' : BicolouredNet.Fusion D' E' F'} {φ'' : BicolouredNet.Fusion D'' E'' F''}
    {α : NetIso A A'} {β : NetIso B B'} {γ : NetIso C C'} {α' : NetIso A' A''}
    {β' : NetIso B' B''} {γ' : NetIso C' C''} {δ : DefectIsoOver α β D D'}
    {ε : DefectIsoOver β γ E E'} {κ : DefectIsoOver α γ F F'}
    {δ' : DefectIsoOver α' β' D' D''} {ε' : DefectIsoOver β' γ' E' E''}
    {κ' : DefectIsoOver α' γ' F' F''} (h : IsFusedIso φ φ' δ ε κ)
    (h' : IsFusedIso φ' φ'' δ' ε' κ') :
    IsFusedIso φ φ'' (δ.comp δ') (ε.comp ε') (κ.comp κ') :=
  fun I => ⟨fun x => (congrArg (κ'.hom I) ((h I).1 x)).trans ((h' I).1 _),
    fun y => (congrArg (κ'.hom I) ((h I).2 y)).trans ((h' I).2 _)⟩

namespace Operations

variable (op : Operations) {X X' X'' Y Y' Y'' : DefectObj}

/-- The composite of two composable defects, an object of the category of defects. -/
def compObj (X Y : DefectObj) (e : X.tgt = Y.src) : DefectObj :=
  ⟨X.src, Y.tgt, op.comp X.defect (castSrc e)⟩

/-- The fusion that defines the composite. -/
def compFusion (X Y : DefectObj) (e : X.tgt = Y.src) :
    BicolouredNet.Fusion X.defect.net (castSrc e).net
      (op.compObj X Y e).defect.net :=
  op.fusion _ _

/-- Two morphisms of composable defects that agree on the middle net have exactly one composite. -/
theorem existsUnique_compIso (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X')
    (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    ∃! κ : DefectIsoOver f.src g.tgt (op.compObj X Y e).defect.net
        (op.compObj X' Y' e').defect.net,
      IsFusedIso (op.compFusion X Y e) (op.compFusion X' Y' e') f.iso
        (castSrcIso e e' f.tgt g w) κ :=
  existsUnique_fusedIso X.tgt.isConformal _ _ f.iso _

/-- The composite of two morphisms of composable defects. -/
def compMap (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) : op.compObj X Y e ⟶ op.compObj X' Y' e' :=
  ⟨f.src, g.tgt, (op.existsUnique_compIso e e' f g w).exists.choose⟩

/-- It is the fusion of the two. -/
theorem isFusedIso_compMap (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    IsFusedIso (op.compFusion X Y e) (op.compFusion X' Y' e') f.iso
      (castSrcIso e e' f.tgt g w) (op.compMap e e' f g w).iso :=
  (op.existsUnique_compIso e e' f g w).exists.choose_spec

/-- **Composition preserves identities.** -/
theorem compMap_id (e : X.tgt = Y.src)
    (w : DefectObj.tgtFunctor.map (𝟙 X) ≫ eqToHom e =
      eqToHom e ≫ DefectObj.srcFunctor.map (𝟙 Y)) :
    op.compMap e e (𝟙 X) (𝟙 Y) w = 𝟙 (op.compObj X Y e) := by
  refine DefectHom.ext rfl rfl fun I x => ?_
  have h := (op.existsUnique_compIso e e (𝟙 X) (𝟙 Y) w).unique
    (op.isFusedIso_compMap e e (𝟙 X) (𝟙 Y) w)
    (y₂ := DefectIsoOver.id _) (by
      erw [castSrcIso_id e w]
      exact isFusedIso_id _)
  exact congrArg (fun κ : DefectIsoOver _ _ _ _ => κ.hom I x) h

/-- **Composition preserves composites.** -/
theorem compMap_comp (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (e'' : X''.tgt = Y''.src)
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e'' = eqToHom e' ≫ g'.src)
    (w'' : (f ≫ f').tgt ≫ eqToHom e'' = eqToHom e ≫ (g ≫ g').src) :
    op.compMap e e'' (f ≫ f') (g ≫ g') w'' =
      op.compMap e e' f g w ≫ op.compMap e' e'' f' g' w' := by
  refine DefectHom.ext rfl rfl fun I x => ?_
  have h := (op.existsUnique_compIso e e'' (f ≫ f') (g ≫ g') w'').unique
    (op.isFusedIso_compMap e e'' (f ≫ f') (g ≫ g') w'')
    (y₂ := (op.compMap e e' f g w).iso.comp (op.compMap e' e'' f' g' w').iso) (by
      erw [castSrcIso_comp e e' e'' f.tgt f'.tgt g g' w w' w'']
      exact (op.isFusedIso_compMap e e' f g w).comp (op.isFusedIso_compMap e' e'' f' g' w'))
  exact congrArg (fun κ : DefectIsoOver _ _ _ _ => κ.hom I x) h

end Operations

end FieldTheoryResults.ConformalNets
