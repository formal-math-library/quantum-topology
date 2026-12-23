import Canon.HigherFusion.Ribbon.Proofs.LoopAction
import Canon.Lemmas.HigherFusion.Ribbon.SectionDescent

/-!
# The section on all pictures of an action of loops on a section on framed pictures

A pseudosection on framed pictures with an action of the loops of frames extends to all pictures:
at the picture of a family of paths and a framed picture it takes the value at the framed picture,
two such pairs being identified by the action of their quotient.

## Main definitions

* `HigherFusion.LoopAction.transition`: the identifications of pairs with the same picture.
* `HigherFusion.LoopAction.extension`: the extended pseudosection.
* `HigherFusion.LoopAction.extensionIso`: its restriction to pairs.
* `HigherFusion.LoopAction.restrictExtensionIso`: its restriction to framed pictures.

## Main results

* `HigherFusion.LoopAction.transportHom_extension`: its transports along loops are the action.
-/

universe v u

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : FramedPictureCell}

/-- The isomorphism of a restriction is conjugate to that at the image. -/
theorem PseudoSection.precomp_iso_conjugate {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P)
    (φ : PseudoSection P (indexed M)) {d d' : BoxCellᵒᵖ} (f : d ⟶ d') (x : Q.obj d) :
    Conjugate (((precomp α).obj φ).iso f x).hom (φ.iso f (α.app d x)).hom :=
  Conjugate.comp_eqToHom _ (congrArg φ.obj (NatTrans.naturality_apply α f x).symm)

open PseudoSection ParamElement

/-- An equality of pseudosections is absorbed at every element. -/
theorem Conjugate.hom_comp_eqToHom {P : BoxCellᵒᵖ ⥤ Type}
    {φ ψ ψ' : PseudoSection P (indexed M)} (f : φ ≅ ψ) (h : ψ = ψ') {d : BoxCellᵒᵖ}
    (x : P.obj d) : Conjugate (Hom.app (f ≪≫ eqToIso h).hom x) (Hom.app f.hom x) := by
  subst h
  exact Conjugate.of_eq (congrArg (fun g : φ ⟶ ψ => Hom.app g x) (Category.comp_id f.hom))

/-- The stages of the contraction of a path, as a pair with a picture over a point. -/
abbrev pairStages (η : FramePath 0) {e : BoxCell} {k : Fin (e.cell.dim + 1)}
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    ParamElement e (picturePairs X) :=
  ⟨1, (OrderHom.const (Fin 1) k).comp (pairHom (le_refl (0 : Fin 1))),
    ((η.constFamily 0).contract (FramePath.simplexMap (pairHom (le_refl (0 : Fin 1))))
      (FramePath.stage (pairHom (show (0 : Fin 2) ≤ 1 by decide))),
    ((⟨0, OrderHom.const (Fin 1) k, x⟩ : FramedElement e X).restrict
      (pairHom (le_refl (0 : Fin 1)))).element)⟩

/-- Their pictures are the prism of the transport. -/
theorem pairStages_prism (η : FramePath 0) {e : BoxCell} {k : Fin (e.cell.dim + 1)}
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    (pairStages η x).mapAlong (pairPicture X) =
      (⟨0, OrderHom.const (Fin 1) k, (framedInclusion X).app _ x⟩ :
          ParamPicture e (FramedPictureCell.incl.obj X)).prism (η.constFamily 0)
        (pairHom (le_refl (0 : Fin 1))) (pairHom (show (0 : Fin 2) ≤ 1 by decide)) :=
  congrArg (fun q => (⟨1, (OrderHom.const (Fin 1) k).comp (pairHom (le_refl (0 : Fin 1))), q⟩ :
    ParamPicture e (FramedPictureCell.incl.obj X))) (ULift.ext _ _ rfl)

/-- Their ends are the picture with the trivial and with the given path. -/
theorem pairStages_vertex (η : FramePath 0) {e : BoxCell} {k : Fin (e.cell.dim + 1)}
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) (v : Fin 2) :
    (pairStages η x).vertex v =
      ⟨0, OrderHom.const (Fin 1) k, (if v = 0 then 1 else η.constFamily 0, x)⟩ := by
  let a : FramedElement e X := ⟨0, OrderHom.const (Fin 1) k, x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := pairHom (le_refl (0 : Fin 1))
  have hr : ρ.comp (OrderHom.const (Fin 1) v) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)
  have hx : (a.restrict ρ).vertex v = a :=
    ((restrict_restrict' a ρ (OrderHom.const (Fin 1) v)).trans (congrArg a.restrict
      (OrderHom.ext (ρ.comp (OrderHom.const (Fin 1) v)) (OrderHom.const (Fin 1) (0 : Fin 1))
        (funext fun _ => Subsingleton.elim _ _)))).trans (vertex_self x)
  have hp : ((η.constFamily 0).contract (FramePath.simplexMap ρ) (FramePath.stage
      (pairHom (show (0 : Fin 2) ≤ 1 by decide)))).comap (OrderHom.const (Fin 1) v) =
        if v = 0 then 1 else η.constFamily 0 := by
    refine (FramePath.contract_comap _ _ _ _).trans ((congrArg₂ (η.constFamily 0).contract
      (FramePath.simplexMap_comp ρ (OrderHom.const (Fin 1) v))
      (FramePath.stage_comp _ (OrderHom.const (Fin 1) v))).trans ?_)
    fin_cases v
    · refine (congrArg ((η.constFamily 0).contract _) (FramePath.stage_const (0 : Fin 2))).trans ?_
      rw [if_neg (by decide)]
      exact FramePath.contract_zero _ _
    · refine (congrArg ((η.constFamily 0).contract _) (FramePath.stage_const (1 : Fin 2))).trans ?_
      rw [if_pos rfl, hr]
      exact (FramePath.contract_one _ _).trans (FramePath.comap_id _)
  exact congrArg (fun q => (⟨0, OrderHom.const (Fin 1) k, q⟩ : ParamElement e (picturePairs X)))
    (Prod.ext hp (eq_of_heq (congr_arg_heq ParamElement.element hx)))

/-- Two pairs with the same picture, as a family of loops and a framed picture. -/
def loopPair {d : BoxCellᵒᵖ} (x y : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y) : (loopPairs X).obj d :=
  ⟨(x.1 * y.1⁻¹, x.2), (pairPicture_eq h).choose⟩

/-- Its target is the framed picture of the second pair. -/
theorem loopPairsTarget_loopPair {d : BoxCellᵒᵖ} (x y : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y) :
    (loopPairsTarget X).app d (loopPair x y h) = y.2 :=
  (pairPicture_eq h).choose_spec.symm

/-- It restricts to the pair of the restrictions. -/
theorem loopPairs_map_loopPair {d d' : BoxCellᵒᵖ} (f : d ⟶ d') (x y : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y)
    (h' : (pairPicture X).app d' ((picturePairs X).map f x) =
      (pairPicture X).app d' ((picturePairs X).map f y)) :
    (loopPairs X).map f (loopPair x y h) =
      loopPair ((picturePairs X).map f x) ((picturePairs X).map f y) h' :=
  Subtype.ext rfl

namespace LoopAction

variable {σ : PseudoSection (framedSet X) (indexed M)} (S : LoopAction σ)

/-- The morphism between two pairs with the same picture. -/
def transitionHom {d : BoxCellᵒᵖ} (x y : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y) :
    ((precomp (pairElement X)).obj σ).obj x ⟶ ((precomp (pairElement X)).obj σ).obj y :=
  Hom.app S.actHom (loopPair x y h) ≫ eqToHom (congrArg σ.obj (loopPairsTarget_loopPair x y h))

/-- It is the morphism along the quotient. -/
theorem transitionHom_conjugate {d : BoxCellᵒᵖ} (x y : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y) :
    Conjugate (S.transitionHom x y h) (Hom.app S.actHom (loopPair x y h)) :=
  Conjugate.comp_eqToHom _ _

/-- The morphisms between pairs compose. -/
theorem transitionHom_comp {d : BoxCellᵒᵖ} (x y z : (picturePairs X).obj d)
    (h : (pairPicture X).app d x = (pairPicture X).app d y)
    (h' : (pairPicture X).app d y = (pairPicture X).app d z) :
    S.transitionHom x y h ≫ S.transitionHom y z h' = S.transitionHom x z (h.trans h') := by
  have hp : x.1 * y.1⁻¹ * (y.1 * z.1⁻¹) = x.1 * z.1⁻¹ :=
    (FramePath.mul_assoc' _ _ _).trans (congrArg (x.1 * ·) ((FramePath.mul_assoc' _ _ _).symm.trans
      ((congrArg (· * z.1⁻¹) (FramePath.inv_mul_self y.1)).trans (FramePath.one_mul' _))))
  have hy : (loopPairsTarget X).app d (loopPair x y h) =
      (loopPairsSource X).app d (loopPair y z h') := loopPairsTarget_loopPair x y h
  have hc := S.actHom_comp (e := d.unop) (loopPair x y h) (loopPair y z h')
    (loopPair x z (h.trans h')) hy rfl hp
    ((loopPairsTarget_loopPair y z h').trans (loopPairsTarget_loopPair x z (h.trans h')).symm)
  refine Conjugate.eq (((Conjugate.refl _).comp (S.transitionHom_conjugate y z h')).trans ?_)
  exact ((Conjugate.of_eq (Category.assoc _ _ _)).trans hc).trans
    (S.transitionHom_conjugate x z (h.trans h')).symm

variable [∀ d : BoxCellᵒᵖ, IsGroupoid ((indexed M).obj d)]

/-- **The identifications of pairs with the same picture.** -/
def transition : Transition (pairPicture X) ((precomp (pairElement X)).obj σ) where
  app x y h :=
    have : IsIso (S.transitionHom x y h) := IsGroupoid.all_isIso _
    asIso (S.transitionHom x y h)
  natural {d d'} f x y h := by
    have hn := S.actHom.naturality f (loopPair x y h)
    have h' : (pairPicture X).app d' ((picturePairs X).map f x) =
        (pairPicture X).app d' ((picturePairs X).map f y) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
    have hT : Conjugate (((precomp (pairElement X)).obj σ).iso f y).hom
        (((precomp (loopPairsTarget X)).obj σ).iso f (loopPair x y h)).hom :=
      (precomp_iso_conjugate (pairElement X) σ f y).trans
        ((Conjugate.of_eq_congr (fun q => (σ.iso f q).hom)
          (loopPairsTarget_loopPair x y h).symm).trans
          (precomp_iso_conjugate (loopPairsTarget X) σ f (loopPair x y h)).symm)
    have hS : Conjugate (((precomp (loopPairsSource X)).obj σ).iso f (loopPair x y h)).hom
        (((precomp (pairElement X)).obj σ).iso f x).hom :=
      (precomp_iso_conjugate (loopPairsSource X) σ f _).trans
        (precomp_iso_conjugate (pairElement X) σ f x).symm
    exact Conjugate.eq ((((S.transitionHom_conjugate x y h).map _).comp hT).trans
      ((Conjugate.of_eq hn.symm).trans (hS.comp
        ((Conjugate.of_eq_congr (fun w => Hom.app S.actHom w)
          (loopPairs_map_loopPair f x y h h')).trans
          (S.transitionHom_conjugate _ _ h').symm))))
  comp x y z h h' := S.transitionHom_comp x y z h h'

/-- **The extended pseudosection.** -/
def extension : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M) :=
  S.transition.descend (fun y => chosenPair y) pairPicture_chosenPair

/-- Restricted to pairs it is the given one at their framed pictures. -/
def extensionIso :
    (precomp (pairPicture X)).obj S.extension ≅ (precomp (pairElement X)).obj σ :=
  S.transition.descendIso (fun y => chosenPair y) pairPicture_chosenPair (pairPicture X) (𝟙 _)
    (Category.id_comp _) ≪≫
    eqToIso (congrArg (fun F => F.obj ((precomp (pairElement X)).obj σ))
      (precomp_id (K := indexed M) (P := picturePairs X)))

/-- **Restricted to framed pictures it is the given one.** -/
def restrictExtensionIso : (framedShift X).obj S.extension ≅ σ :=
  S.transition.descendIso (fun y => chosenPair y) pairPicture_chosenPair (framedInclusion X)
      (pairUnit X) pairUnit_comp_pairPicture ≪≫
    eqToIso ((congrArg (fun F => F.obj σ) (precomp_comp (pairUnit X) (pairElement X))).symm.trans
      (congrArg (fun F => F.obj σ)
        ((congrArg precomp (rfl : pairUnit X ≫ pairElement X = 𝟙 _)).trans precomp_id)))

/-- The isomorphism at a pair, through the chosen pair of its picture. -/
theorem extensionIso_app {d : BoxCellᵒᵖ} (p : (picturePairs X).obj d) :
    Conjugate (Hom.app S.extensionIso.hom p) (S.transitionHom
      (chosenPair ((pairPicture X).app d p)) p (pairPicture_chosenPair _)) :=
  Conjugate.hom_comp_eqToHom _ _ p

/-- The isomorphisms at two pairs with the same picture differ by the morphism between them. -/
theorem extensionIso_transition {d : BoxCellᵒᵖ} (p p' : (picturePairs X).obj d)
    (h : (pairPicture X).app d p = (pairPicture X).app d p') :
    Conjugate (Hom.app S.extensionIso.hom p ≫ S.transitionHom p p' h)
      (Hom.app S.extensionIso.hom p') := by
  refine ((S.extensionIso_app p).comp (Conjugate.refl _)).trans
    ((Conjugate.of_eq (S.transitionHom_comp _ p p' _ h)).trans ?_)
  refine Conjugate.trans ?_ (S.extensionIso_app p').symm
  have key : ∀ (q q' : (picturePairs X).obj d) (_ : q = q')
      (hq : (pairPicture X).app d q = (pairPicture X).app d p')
      (hq' : (pairPicture X).app d q' = (pairPicture X).app d p'),
      Conjugate (S.transitionHom q p' hq) (S.transitionHom q' p' hq') := by
    rintro q _ rfl hq hq'
    exact Conjugate.refl _
  exact key _ _ (congrArg chosenPair h) _ _

omit [∀ d : BoxCellᵒᵖ, IsGroupoid ((indexed M).obj d)] in
/-- The morphisms between equal pairs are conjugate. -/
theorem transitionHom_congr {d : BoxCellᵒᵖ} {q q' y : (picturePairs X).obj d} (hq : q = q')
    (h : (pairPicture X).app d q = (pairPicture X).app d y)
    (h' : (pairPicture X).app d q' = (pairPicture X).app d y) :
    Conjugate (S.transitionHom q y h) (S.transitionHom q' y h') := by
  subst hq
  exact Conjugate.refl _

/-- The isomorphism at a framed picture is that at the pair with the constant family. -/
theorem restrictExtensionIso_app {d : BoxCellᵒᵖ} (x : (framedSet X).obj d) :
    Conjugate (Hom.app S.restrictExtensionIso.hom x)
      (Hom.app S.extensionIso.hom ((pairUnit X).app d x)) := by
  have hu : (pairPicture X).app d ((pairUnit X).app d x) = (framedInclusion X).app d x :=
    ConcreteCategory.congr_hom (congrArg (fun α => NatTrans.app α d) pairUnit_comp_pairPicture) x
  exact (Conjugate.hom_comp_eqToHom _ _ x).trans
    ((S.transitionHom_congr (congrArg chosenPair hu.symm) _ _).trans
      (S.extensionIso_app ((pairUnit X).app d x)).symm)

omit [∀ d : BoxCellᵒᵖ, IsGroupoid ((indexed M).obj d)] in
/-- Over a point the morphism between pairs is the morphism along their quotient. -/
theorem transitionHom_vertex {e : BoxCell} {k : Fin (e.cell.dim + 1)}
    (p p' : (picturePairs X).obj (op (e.param (OrderHom.const (Fin 1) k))))
    (h : (pairPicture X).app _ p = (pairPicture X).app _ p') {η : FramePath 0} (hη : η.rot = 1)
    (hp : p.1 * p'.1⁻¹ = η) :
    Conjugate (S.transitionHom p p' h) (Hom.app (S.app η hη) p.2) :=
  ((S.transitionHom_conjugate p p' h).trans
    ((readHom_conjugate S.actHom
        (b := ⟨0, OrderHom.const (Fin 1) k, loopPair p p' h⟩) rfl).symm.trans
      ((Conjugate.of_eq (S.vertexHom.readHom_toHom (loopPair p p' h))).trans
        (S.vertexApp_conjugate k (loopPair p p' h))))).trans
    (S.app_congr hp (loopPair p p' h).2 hη rfl)

/-- **The transports of the extension along loops are the morphisms of the action.** -/
theorem transportHom_extension (η : FramePath 0) (hη : η.rot = 1) {e : BoxCell}
    (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate
      (Hom.app (S.extension.transportHom η) ((framedInclusion X).app _ x) ≫
        Hom.app S.restrictExtensionIso.hom ((framedLoopMap η hη X).app _ x))
      (Hom.app S.restrictExtensionIso.hom x ≫ Hom.app (S.app η hη) x) := by
  let a : ParamPicture e (FramedPictureCell.incl.obj X) :=
    ⟨0, OrderHom.const (Fin 1) k, (framedInclusion X).app _ x⟩
  let b := pairStages η x
  let D := S.extensionIso.hom
  let τ := (precomp (pairElement X)).obj σ
  let p₁ : (picturePairs X).obj (op (e.param (OrderHom.const (Fin 1) k))) := (η.constFamily 0, x)
  let p₀ : (picturePairs X).obj (op (e.param (OrderHom.const (Fin 1) k))) := (1, x)
  let q₀ := (pairUnit X).app _ ((framedLoopMap η hη X).app _ x)
  have h : (pairPicture X).app _ p₁ = (pairPicture X).app _ q₀ :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (((congrArg (· ≫ _) FramePath.picture_one).trans
      (Category.id_comp _)).symm))
  have hT : Conjugate (Hom.app (S.extension.transportHom η) ((framedInclusion X).app _ x))
      (((precomp (pairPicture X)).obj S.extension).edge b (0 : Fin 2) 1).hom :=
    ((S.extension.transportHom_app η k _).trans
      (S.extension.transport_conjugate_edge a (η.constFamily 0) 0)).trans
      ((S.extension.edge_conjugate_congr (pairStages_prism η x).symm rfl rfl).trans
        (S.extension.edge_precomp (pairPicture X) b 0 1).symm)
  have hτ : Conjugate (τ.edge b (0 : Fin 2) 1).hom
      (𝟙 (σ.read.obj ((⟨0, OrderHom.const (Fin 1) k, x⟩ : FramedElement e X).vertex
        (0 : Fin 1)))) :=
    (σ.edge_precomp (pairElement X) b 0 1).trans
      ((σ.edge_conjugate_of_hom ((⟨0, OrderHom.const (Fin 1) k, x⟩ :
        FramedElement e X).restrictHom (pairHom (le_refl (0 : Fin 1)))) 0 1).trans
          (Conjugate.of_eq (σ.edge_self _ _)))
  have h₀ : Conjugate ((readHom D).app (b.vertex 0)) (Hom.app D p₀) :=
    readHom_conjugate D ((pairStages_vertex η x 0).trans
      (congrArg (fun r => (⟨0, OrderHom.const (Fin 1) k, (r, x)⟩ :
        ParamElement e (picturePairs X))) (if_pos rfl)))
  have h₁ : Conjugate ((readHom D).app (b.vertex 1)) (Hom.app D p₁) :=
    readHom_conjugate D ((pairStages_vertex η x 1).trans
      (congrArg (fun r => (⟨0, OrderHom.const (Fin 1) k, (r, x)⟩ :
        ParamElement e (picturePairs X))) (if_neg (by decide))))
  have hD : Conjugate (Hom.app (S.extension.transportHom η) ((framedInclusion X).app _ x) ≫
      Hom.app D p₁) (Hom.app D p₀) :=
    (hT.comp h₁.symm).trans ((Conjugate.of_eq (edge_naturality D b 0 1)).trans
      ((Conjugate.comp_id _ hτ).trans h₀))
  have hp : p₁.1 * q₀.1⁻¹ = η := by
    change η.constFamily 0 * (1 : FramePath 0)⁻¹ = η
    have h1 : (1 : FramePath 0)⁻¹ = 1 :=
      (FramePath.mul_one' _).symm.trans (FramePath.inv_mul_self 1)
    rw [h1, FramePath.mul_one']
    exact FramePath.constFamily_zero η
  refine ((Conjugate.refl _).comp ((S.restrictExtensionIso_app
      ((framedLoopMap η hη X).app _ x)).trans
    (S.extensionIso_transition p₁ q₀ h).symm)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  exact (hD.comp (S.transitionHom_vertex p₁ q₀ h hη hp)).trans
    ((S.restrictExtensionIso_app x).symm.comp (Conjugate.refl _))

end LoopAction

end HigherFusion

end
