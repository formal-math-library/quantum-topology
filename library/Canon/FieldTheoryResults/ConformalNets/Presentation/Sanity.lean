/-
Tests for presentations of the 3-category of conformal nets.
-/
import Canon.FieldTheoryResults.ConformalNets.Presentation
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ConstantMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineExtension
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineLabels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidSpace
import Canon.Lemmas.FieldTheoryResults.ConformalNets.PointModel
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.Lemmas.TensorCat.ConstantTensorFamily
import Canon.Lemmas.AdditionalLemmas.ConformalNets.GammaFamilies

/-!
# Tests for presentations of the 3-category of conformal nets

No presentation is constructed: that one exists is the assumption of Bartels, Douglas and
Henriques that a `Γ`-object in complete 3-fold Segal spaces models their 3-category. Each condition
is tested on small models, with a model that satisfies it and one that fails it.

* Labels: they exist on every model with an object, by that object and its identities.
* Vertical coherence, on graded lines: all labels of degree `1` and scalar `1` satisfy it; another
  degree fails the unit, the scalar `0` the unitors.
* Horizontal coherence, on a commutative monoid as arrows: the label `1` satisfies it, and in any
  coherent labelling the identity defect has the label `1`.
* Fusion as composition: identities satisfy it, the label `2` of natural numbers fails it.
* The tensor product: in the constant object of a commutative monoid the unit label is `0`;
  idempotent labels multiply as sectors do, `1` among the natural numbers fails; with one object
  the arrow `1` of the integers fails on sectors.
* Presentations: the point has none, and in any presentation fusion composes, invertible and
  bijective intertwiners give equivalent cells and the trivial net is the unit.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.PresentationTests

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open ConformalNet VonNeumannAlgebra TensorCat CobordismLurie
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap)
open AdditionalLemmas.ConformalNets (isSymmetricTensorFamily_deloopGamma_const_iff
  isSymmetricTensorFamily_gammaConst_const objMap_homSpaceArrow_idHom_eq)

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Labels by one object and its identities. -/
def identityLabels (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj) :
    CellLabels A where
  obj _ := x
  one _ := (A.obj (1 : ℕ)).idHom x
  two _ := (oneHom (A.obj (1 : ℕ)) x x).idHom ((A.obj (1 : ℕ)).idHom x)
  three _ := (twoHom (A.obj (1 : ℕ)) ((A.obj (1 : ℕ)).idHom x)
    ((A.obj (1 : ℕ)).idHom x)).idHom _

/-- **Labels exist on a model with an object.** -/
theorem nonempty_cellLabels (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (x : (A.obj (1 : ℕ)).Obj) : Nonempty (CellLabels A) :=
  ⟨identityLabels A x⟩

/-- **They exist on the point.** -/
theorem nonempty_cellLabels_point :
    Nonempty (CellLabels ((gammaConst 3).obj (AddCommMonCat.of Unit))) :=
  ⟨identityLabels _ (fun _ => () : Fin 1 → Unit)⟩

/-- A model without objects has no labels. -/
theorem isEmpty_cellLabels {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (h : IsEmpty (A.obj (1 : ℕ)).Obj) : IsEmpty (CellLabels A) :=
  ⟨fun ℓ => h.false (ℓ.obj FiniteNet.trivial)⟩

section Vertical

variable {M : Type} [Monoid M] {hW : IsNFoldSegal (lineSpace M)} {a : (lineSpace M).Obj}
  (f : ((lineSpace M).homSpace a a).Obj) (p : (((lineSpace M).homSpace a a).homSpace f f).Obj)

open Bicategory in
/-- **Graded lines of degree `1` with scalar `1` form a vertically coherent model.** -/
theorem isVerticalModel_line (hf : lineDegree f = 1)
    (hp : twoScalar (twoFoldFace hW p) = true) :
    IsVerticalModel (X := FiniteNet.trivial) (Y := FiniteNet.trivial) (W := lineSpace M) hW
      (fun _ => a) (fun _ => f) (fun _ => p) := by
  have h₂ : twoFoldEdge hW f ≫ twoFoldEdge hW f = twoFoldEdge hW f :=
    comp_self_eq (twoFoldEdge hW f) (show lineDegree f * lineDegree f = lineDegree f by
      rw [hf, mul_one])
  have h₁ : 𝟙 (twoFoldPt hW a) = twoFoldEdge hW f :=
    eq_of_lineDegree_eq ((lineDegree_id _).trans hf.symm)
  refine ⟨fun _ => eqToIso h₂, fun _ _ => eqToIso h₁, ?_, ?_, ?_, ?_⟩
  · intros
    refine twoScalar_injective ?_
    simp only [twoScalar_comp, twoScalar_whiskerLeft, twoScalar_whiskerRight, twoScalar_hom, hp,
      Bool.and_true]
  all_goals
    intros
    refine twoScalar_injective ?_
    simp only [twoScalar_comp, twoScalar_whiskerLeft, twoScalar_whiskerRight, twoScalar_hom, hp,
      Bool.and_true]

/-- **Graded lines of another degree have no unit.** -/
theorem not_isVerticalModel_degree (hf : lineDegree f ≠ 1) :
    ¬ IsVerticalModel (X := FiniteNet.trivial) (Y := FiniteNet.trivial) (W := lineSpace M) hW
      (fun _ => a) (fun _ => f) (fun _ => p) := fun ⟨_, u, _⟩ => by
  have e := u (D := Line.defect) (H := Line.sector) _ Line.isBimoduleUnitary
  exact hf ((lineDegree_eq_of_comp_eq_id e.inv_hom_id).trans (lineDegree_id _))

open Bicategory in
/-- **Graded lines with scalar `0` fail the unitors.** -/
theorem not_isVerticalModel_scalar (hp : twoScalar (twoFoldFace hW p) = false) :
    ¬ IsVerticalModel (X := FiniteNet.trivial) (Y := FiniteNet.trivial) (W := lineSpace M) hW
      (fun _ => a) (fun _ => f) (fun _ => p) := fun ⟨c, u, _, hl, _, _⟩ => by
  have e := congrArg twoScalar
    (hl (D := Line.defect) (E := Line.defect) _ Line.isBimoduleUnitary Line.vertical
      (idHom Line.sector.sector) ⟨Line.isBimoduleUnitary, fun ξ n η h => by
        show (show ℂ from η) * (show ℂ from ξ.1 (1 : ℂ)) =
          ((show ScalarBimodule.scalar.toStarSubalgebra from n) : ℂ →L[ℂ] ℂ) 1 • (show ℂ from η)
        have h' : (show ℂ from ξ.1 (1 : ℂ)) = ((show ScalarBimodule.scalar.toStarSubalgebra from n) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ) := h (1 : ℂ)
        rw [h', smul_eq_mul, mul_one, smul_eq_mul, mul_comm]⟩)
  simp only [twoScalar_comp, twoScalar_whiskerRight, twoScalar_hom, hp, Bool.and_false] at e
  exact Bool.false_ne_true e

end Vertical

section VerticalLabels

/-- **Vertical coherence makes a vacuum sector an identity.** -/
theorem objMap_two_eq_of_isVerticallyCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ℓ : CellLabels A} {hX : IsNFoldSegal (A.obj (1 : ℕ))} (h : IsVerticallyCoherent ℓ hX) {S : Type}
    (ψ : twoHom (A.obj (1 : ℕ)) (ℓ.one Line.defect) (ℓ.one Line.defect) ⟶
      NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)) :
    objMap ψ ((oneHom (A.obj (1 : ℕ)) (ℓ.obj FiniteNet.trivial) (ℓ.obj FiniteNet.trivial)).idHom
      (ℓ.one Line.defect)) = objMap ψ (ℓ.two Line.sector) := by
  obtain ⟨c, u, -⟩ := h FiniteNet.trivial FiniteNet.trivial
  exact LineExtension.objMap_idHom_eq_of_hom (x := ℓ.one Line.defect) ψ
    (u (D := Line.defect) (H := Line.sector) _ Line.isBimoduleUnitary).hom

/-- Labels by one object, one arrow and one cell over it, with identities above. -/
def cellLabels (V : NUpleSimplicialSpace.{0} 3) {x : V.Obj} {f : (oneHom V x x).Obj}
    (p : (twoHom V f f).Obj) : CellLabels ((Functor.const SegalGamma).obj V) where
  obj _ := x
  one _ := f
  two _ := p
  three _ := (twoHom V f f).idHom p

/-- A cell with another image than the identity is no vertically coherent label. -/
theorem not_isVerticallyCoherent_cellLabels {V : NUpleSimplicialSpace.{0} 3} {x : V.Obj}
    {f : (oneHom V x x).Obj} (p : (twoHom V f f).Obj) {S : Type}
    (ψ : twoHom V f f ⟶ NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))
    (hp : objMap ψ ((oneHom V x x).idHom f) ≠ objMap ψ p) (hX : IsNFoldSegal V) :
    ¬ IsVerticallyCoherent (cellLabels V p) hX := fun h =>
  hp (objMap_two_eq_of_isVerticallyCoherent h ψ)

/-- **The zero map of a graded line is no vertically coherent label.** -/
theorem exists_not_isVerticallyCoherent :
    ∃ ℓ : CellLabels ((Functor.const SegalGamma).obj (LineExtension.space ℕ)),
      ∀ hX, ¬ IsVerticallyCoherent ℓ hX := by
  let a : (LineExtension.space ℕ).Obj := lineObj ℕ
  let f : ((LineExtension.space ℕ).homSpace a a).Obj := (LineExtension.space ℕ).idHom a
  obtain ⟨p, hp⟩ := LineExtension.exists_scalar_eq_false f
  refine ⟨cellLabels _ p, fun hX =>
    not_isVerticallyCoherent_cellLabels p (LineExtension.cells f f) (fun h => ?_) hX⟩
  have e := congrArg (fun c : LineCell ℕ 1 1 => c.coeff 0 (Fin.last 1) 0 1) h
  exact Bool.false_ne_true (hp.symm.trans (e.symm.trans (LineExtension.scalar_idHom f)))

open Bicategory in
/-- **On the point all labels are vertically coherent.** -/
theorem isVerticallyCoherent_point
    (hX : IsNFoldSegal (((gammaConst 3).obj (AddCommMonCat.of Unit)).obj (1 : ℕ)))
    (ℓ : CellLabels ((gammaConst 3).obj (AddCommMonCat.of Unit))) :
    IsVerticallyCoherent ℓ hX := fun X Y => by
  let W := oneHom (((gammaConst 3).obj (AddCommMonCat.of Unit)).obj (1 : ℕ)) (ℓ.obj X) (ℓ.obj Y)
  have hT : ∀ K, Nonempty (Limits.IsTerminal (W.obj K)) :=
    nonempty_isTerminal_homSpace_obj _ (PointModel.isTerminal_gammaConst_unit 3 (1 : ℕ)) _ _
  have h1 := PointModel.subsingleton_one (V := W) (hV := hX.homSpace (ℓ.obj X) (ℓ.obj Y)) hT
  have h2 := fun {a b : HomotopyBicategory (n := 0) W (hX.homSpace (ℓ.obj X) (ℓ.obj Y))}
    (f g : a ⟶ b) => PointModel.subsingleton_two hT f g
  refine ⟨fun _ => eqToIso ((h1 _ _).elim _ _), fun _ _ => eqToIso ((h1 _ _).elim _ _),
    ?_, ?_, ?_, ?_⟩ <;> intros <;> exact (h2 _ _).elim _ _

/-- **In a vertically coherent labelling fused sectors label composites and vacuum sectors
identities.** -/
theorem nonempty_iso_of_isVerticallyCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ℓ : CellLabels A} {hX : IsNFoldSegal (A.obj (1 : ℕ))} (h : IsVerticallyCoherent ℓ hX)
    {X Y : FiniteNet} {D E F : Defect X Y}
    {S : StandardForm (D.net.alg BiInterval.standard).alg} {H : DefectSector D D}
    (U : S.space ≃ₗᵢ[ℂ] H.sector.space)
    (hU : IsBimoduleUnitary S.toBimodule H.sector.toBimodule U)
    {S' : StandardForm (E.net.alg BiInterval.standard).alg} {J : DefectSector D E}
    {K : DefectSector E F} {L : DefectSector D F}
    (v : VerticalFusion S' J.sector K.sector L.sector) :
    Nonempty (𝟙 (twoFoldPt (W := oneHom (A.obj (1 : ℕ)) (ℓ.obj X) (ℓ.obj Y)) (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) (ℓ.one D)) ≅
        twoFoldEdge (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) (ℓ.two H)) ∧
      Nonempty (twoFoldEdge (W := oneHom (A.obj (1 : ℕ)) (ℓ.obj X) (ℓ.obj Y)) (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) (ℓ.two J) ≫
          twoFoldEdge (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) (ℓ.two K) ≅ twoFoldEdge (hX.homSpace (ℓ.obj X) (ℓ.obj Y)) (ℓ.two L)) := by
  obtain ⟨c, u, -⟩ := h X Y
  exact ⟨⟨u U hU⟩, ⟨c v⟩⟩

end VerticalLabels

section Horizontal

variable {M : Type} [CommMonoid M] (x : (MonoidSpace.space M).Obj)

/-- **The label `1` of a commutative monoid is horizontally coherent.** -/
theorem isHorizontallyCoherent_one (hV : IsNFoldSegal (MonoidSpace.space M)) :
    IsHorizontallyCoherent
      (identityLabels ((Functor.const SegalGamma).obj (MonoidSpace.space M)) x) hV := by
  have hone : MonoidSpace.value ((MonoidSpace.space M).idHom x) = 1 := MonoidSpace.value_idHom x
  let e := threeFoldEdge hV ((MonoidSpace.space M).idHom x)
  have h₂ : e ≫ e = e := MonoidSpace.eq_of_value_eq ((MonoidSpace.value_comp e e).trans
    (show MonoidSpace.value ((MonoidSpace.space M).idHom x) *
      MonoidSpace.value ((MonoidSpace.space M).idHom x) =
        MonoidSpace.value ((MonoidSpace.space M).idHom x) by rw [hone, mul_one]))
  have h₁ : 𝟙 (threeFoldPt hV x) = e :=
    MonoidSpace.eq_of_value_eq ((MonoidSpace.value_id _).trans hone.symm)
  refine ⟨fun _ => eqToIso h₂, fun _ => eqToIso h₁, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    exact (MonoidSpace.subsingleton_hom _ _).elim _ _

/-- **In a coherent labelling by arrows of a monoid identity defects have the label `1`.** -/
theorem value_identity_eq_one {hV : IsNFoldSegal (MonoidSpace.space M)}
    (ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space M)))
    (h : IsHorizontallyCoherent ℓ hV) (X : FiniteNet) :
    MonoidSpace.value (ℓ.one (Defect.identity X)) = 1 := by
  obtain ⟨_, u, _⟩ := h
  let o : (MonoidSpace.space M).Obj := ℓ.obj X
  exact (MonoidSpace.value_eq_of_hom (M := M) (hX := hV) (a := ⟨o⟩) (b := ⟨o⟩) (u X).inv).trans
    (MonoidSpace.value_id (M := M) (hX := hV) ⟨o⟩)

set_option maxHeartbeats 600000 in
/-- In a coherent labelling fusion multiplies the labels. -/
theorem value_fusion_eq_mul {hV : IsNFoldSegal (MonoidSpace.space M)}
    (ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space M)))
    (h : IsHorizontallyCoherent ℓ hV) {X Y Z : FiniteNet} {D : Defect X Y} {E : Defect Y Z}
    {F : Defect X Z} (φ : BicolouredNet.Fusion D.net E.net F.net) :
    MonoidSpace.value (ℓ.one F) = MonoidSpace.value (ℓ.one D) * MonoidSpace.value (ℓ.one E) := by
  obtain ⟨c, _⟩ := h
  exact (MonoidSpace.value_eq_of_hom (c φ).inv).trans
    (MonoidSpace.value_comp (threeFoldEdge hV (ℓ.one D)) (threeFoldEdge hV (ℓ.one E)))

/-- **The label `0` of the natural numbers is not horizontally coherent.** -/
theorem exists_not_isHorizontallyCoherent :
    ∃ ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space ℕ)),
      ∀ hV, ¬ IsHorizontallyCoherent ℓ hV := by
  let x : (MonoidSpace.space ℕ).Obj := nerveEquiv.symm (SingleObj.star ℕ)
  let f := MonoidSpace.arrow x x 0
  exact ⟨cellLabels (MonoidSpace.space ℕ) ((oneHom (MonoidSpace.space ℕ) x x).idHom f),
    fun hV h => zero_ne_one (α := ℕ) ((MonoidSpace.value_arrow x x 0).symm.trans
      (value_identity_eq_one (hV := hV) _ h FiniteNet.trivial))⟩

end Horizontal

section Composed

open TensorCat.TCPresentation (IsNaturalCompositeAt)

/-- A witness over identity arrows composes labels that are all identities. -/
theorem isNaturalCompositeAt_idHom {n : ℕ} {W V₁ V₂ V₃ : NUpleSimplicialSpace.{0} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {T : Type*} {S : T → T → Type*} {w : W.Obj}
    {x₁ : V₁.Obj} {x₂ : V₂.Obj} {x₃ : V₃.Obj} (h₁ : objMap φ₁ w = x₁) (h₂ : objMap φ₂ w = x₂)
    (h₃ : objMap φ₃ w = x₃)
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace x₁ x₁).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace x₂ x₂).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace x₃ x₃).Obj}
    (hF : ∀ {τ τ' : T} (s : S τ τ'), Fm s = V₁.idHom x₁)
    (hG : ∀ {τ τ' : T} (s : S τ τ'), Gm s = V₂.idHom x₂)
    (hK : ∀ {τ τ' : T} (s : S τ τ'), Km s = V₃.idHom x₃) :
    IsNaturalCompositeAt φ₁ φ₂ φ₃ (S := S) (fun _ => x₁) (fun _ => x₂) (fun _ => x₃) Fm Gm Km
      fun _ => w := by
  subst h₁ h₂ h₃
  refine ⟨fun _ => V₁.idHom _, fun _ => V₂.idHom _, fun _ => V₃.idHom _, fun _ =>
    ⟨isInvertibleArrow_idHom _ _, isInvertibleArrow_idHom _ _, isInvertibleArrow_idHom _ _⟩,
    fun s => ⟨W.idHom w, ?_⟩⟩
  beta_reduce
  rw [objMap_homSpaceMap_idHom, objMap_homSpaceMap_idHom, objMap_homSpaceMap_idHom, hF, hG, hK]
  exact ⟨⟨_, isCompositeArrow_idHom _ _, isCompositeArrow_idHom _ _⟩,
    ⟨_, isCompositeArrow_idHom _ _, isCompositeArrow_idHom _ _⟩,
    ⟨_, isCompositeArrow_idHom _ _, isCompositeArrow_idHom _ _⟩⟩

/-- The identity arrow of an object, in the space of all arrows, is the degenerate arrow. -/
private theorem objMap_homSpaceArrow_idHom_eq {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))
    (x : X.Obj) : objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

/-- The edge under the image of an identity arrow. -/
theorem objMap_homSpaceArrow_comp_idHom {n : ℕ} {C V : NUpleSimplicialSpace.{0} (n + 1)}
    (φ : C ⟶ V) {w : C.Obj} {x : V.Obj} (h : objMap φ w = x) :
    objMap (homSpaceArrow C w w ≫ (curryMap φ).app (op ⦋1⦌)) (C.idHom w) =
      objMap (homSpaceArrow V x x) (V.idHom x) := by
  subst h
  exact ((congrArg (objMap ((curryMap φ).app (op ⦋1⦌)))
    (objMap_homSpaceArrow_idHom_eq C w)).trans (objMap_idArrow φ w)).trans
      (objMap_homSpaceArrow_idHom_eq V _).symm

/-- The double arrow under an identity 2-cell. -/
theorem objMap_doubleArrowMap_idHom (V : NUpleSimplicialSpace.{0} 3) (x : V.Obj) :
    objMap (doubleArrowMap V (V.idHom x) (V.idHom x)) ((V.homSpace x x).idHom (V.idHom x)) =
      (V.curry _⦋1⦌).idArrow (V.idArrow x) :=
  (objMap_homSpaceArrow_comp_idHom (homSpaceArrow V x x)
    (objMap_homSpaceArrow_idHom_eq V x)).trans (objMap_homSpaceArrow_idHom_eq _ _)

/-- **Identities are composed by fusion.** -/
theorem isComposedByFusion_identityLabels (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (x : (A.obj (1 : ℕ)).Obj) : IsComposedByFusion (identityLabels A x) := fun X Y Z => by
  let V := A.obj (1 : ℕ)
  refine ⟨fun _ => V.idComp x, ?_, ?_⟩
  · exact isNaturalCompositeAt_idHom (compFirst_idComp _ x) (compSecond_idComp _ x)
      (compComposite_idComp _ x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intros
    dsimp only [identityLabels]
    refine ⟨fun _ => (V.compSpace x x x).idHom (V.idComp x), ?_⟩
    refine isNaturalCompositeAt_idHom ?_ ?_ ?_ ?_ ?_ ?_
    · exact objMap_homSpaceArrow_comp_idHom (V.compFirst x x x) (compFirst_idComp _ x)
    · exact objMap_homSpaceArrow_comp_idHom (V.compSecond x x x) (compSecond_idComp _ x)
    · exact objMap_homSpaceArrow_comp_idHom (V.compComposite x x x) (compComposite_idComp _ x)
    all_goals exact fun _ => objMap_homSpaceMap_idHom _ _

/-- **Some labels by arrows of the natural numbers are composed by fusion.** -/
theorem exists_isComposedByFusion :
    ∃ ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space ℕ)),
      IsComposedByFusion ℓ :=
  ⟨_, isComposedByFusion_identityLabels _ (nerveEquiv.symm (SingleObj.star ℕ))⟩

/-- **Fused defects are composites.** -/
theorem isCompositeArrow_of_isComposedByFusion {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ℓ : CellLabels A} (h : IsComposedByFusion ℓ) {X Y Z : FiniteNet} {D : Defect X Y}
    {E : Defect Y Z} {F : Defect X Z} (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsCompositeArrow (A.obj (1 : ℕ)) (ℓ.one D) (ℓ.one E) (ℓ.one F) :=
  TCPresentation.IsNaturalComposite.exists_isEquivalentObj
    ⟨_, (h X Y Z).choose_spec.1⟩ ⟨D, E, F, φ⟩

set_option maxHeartbeats 800000 in
/-- **A coherent label fused with itself is idempotent.** -/
theorem value_eq_mul_self {M : Type} [CommMonoid M]
    (ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space M)))
    (h : IsComposedByFusion ℓ) :
    MonoidSpace.value (ℓ.one Line.defect) =
      MonoidSpace.value (ℓ.one Line.defect) * MonoidSpace.value (ℓ.one Line.defect) :=
  MonoidSpace.value_eq_mul_of_isCompositeArrow (M := M) (x := ℓ.obj FiniteNet.trivial)
    (y := ℓ.obj FiniteNet.trivial) (z := ℓ.obj FiniteNet.trivial)
    (isCompositeArrow_of_isComposedByFusion h Line.fusion)

/-- **Labels `2` among the natural numbers are not composed by fusion.** -/
theorem not_isComposedByFusion_two
    (ℓ : CellLabels ((Functor.const SegalGamma).obj (MonoidSpace.space ℕ)))
    (h : MonoidSpace.value (ℓ.one Line.defect) = 2) : ¬ IsComposedByFusion ℓ := fun hc => by
  have e := value_eq_mul_self ℓ hc
  rw [h] at e
  exact absurd e (by decide)

end Composed

section Monoidal

variable {M : Type} [AddCommMonoid M]

/-- **In a coherent labelling of a monoid the trivial net has the element `0`.** -/
theorem obj_trivial_eq_zero (ℓ : CellLabels (ConstantMonoidal.functor M))
    (h : IsTensorMonoidal ℓ) : (show Fin 1 → M from ℓ.obj FiniteNet.trivial) = 0 := by
  obtain ⟨M', S, C, e, -⟩ := h
  let T : hoCat ((ConstantMonoidal.functor M).obj (0 : ℕ)) :=
    hoCat.mk (X := (ConstantMonoidal.functor M).obj (0 : ℕ)) (Fin.elim0 : Fin 0 → M)
  refine (ConstantMonoidal.eq_of_hom (e.inv ≫ C.unitIso.hom.app T)).trans
    ((ConstantMonoidal.el_map M _ T).trans ?_)
  funext j
  simp [gammaPush]

/-- **The labels `0` are coherent.** -/
theorem isTensorMonoidal_identityLabels_zero :
    IsTensorMonoidal (identityLabels (ConstantMonoidal.functor M) (0 : Fin 1 → M)) := by
  let := ConstantMonoidal.monoidal M
  let := ConstantMonoidal.symmetric M
  obtain ⟨C⟩ := ConstantMonoidal.exists_inducedComparisons M
  have hh : ∀ p q : hoCat ((ConstantMonoidal.functor M).obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    ConstantMonoidal.subsingleton_hom (S := Fin 1 → M)
  refine ⟨_, _, C, eqToIso (ConstantMonoidal.obj_ext rfl),
    fun _ => eqToIso (ConstantMonoidal.obj_ext
      ((ConstantMonoidal.el_tensor M _ _).trans (add_zero _))), ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> exact (hh _ _).elim _ _

/-- **The labels `1` of the natural numbers are not coherent.** -/
theorem not_isTensorMonoidal_identityLabels_one :
    ¬ IsTensorMonoidal (identityLabels (ConstantMonoidal.functor ℕ) (fun _ => 1 : Fin 1 → ℕ)) :=
  fun h => one_ne_zero (congrFun (obj_trivial_eq_zero _ h) 0)

end Monoidal

section Sectors

open ConformalNet.TensorUnit (unitRight)

/-- Morphisms of the homotopy category are composites of classes of arrows. -/
private theorem hom_induction {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (C : ∀ p q : hoCat X, (p ⟶ q) → Prop) (hid : ∀ p, C p p (𝟙 p))
    (hcomp : ∀ (p : hoCat X) (x y : X.Obj) (f : p ⟶ hoCat.mk x) (g : (X.homSpace x y).Obj),
      C _ _ f → C _ _ (f ≫ hoCat.homMk g)) {p q : hoCat X} (f : p ⟶ q) : C p q f := by
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  have key : ∀ {y : HoQuiver X} (P : Quiver.Path (V := HoQuiver X) x y),
      C (hoCat.mk x) (hoCat.mk y) ((CategoryTheory.Quotient.functor (hoRel X)).map P) := by
    intro y P
    induction P with
    | nil => exact hid _
    | cons P e ih =>
      obtain ⟨g, rfl⟩ := Quot.exists_rep e
      exact hcomp _ _ _ _ g ih
  obtain ⟨P, rfl⟩ := (CategoryTheory.Quotient.functor (hoRel X)).map_surjective f
  exact key P

/-- A homotopy fibre of an injective map of discrete simplicial sets has at most one vertex. -/
private theorem eq_and_exists_of_fibre {A : Type} {Z : SSet.{0}} (hZ : HasConstantPaths Z)
    {F : discrete.obj A ⟶ Z} {g : Δ[0] ⟶ Z} (s t : (hoPullback F g) _⦋0⦌)
    (hF : ∀ a b : A, F.app (op ⦋0⦌) a = F.app (op ⦋0⦌) b → a = b) :
    s = t ∧ ∃ a : A, F.app (op ⦋0⦌) a = g.app (op ⦋0⦌) pointVertex := by
  let i := discreteFibreIso hZ F g
  have h : ∀ s, i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) s) = s := fun s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id (op ⦋0⦌)) s
  let d : (hoPullback F g) _⦋0⦌ → discreteFibre F g := fun s => i.hom.app (op ⦋0⦌) s
  have e : d s = d t := Subtype.ext (hF _ _ ((d s).2.trans (d t).2.symm))
  exact ⟨(h s).symm.trans ((congrArg (fun c : discreteFibre F g => i.inv.app (op ⦋0⦌) c) e).trans
    (h t)), _, (d s).2⟩

/-- Vertices of a homotopy fibre of a map from a discrete simplicial set are equal when they lie in
one path component. -/
private theorem eq_of_fibre_of_mk_eq {A : Type} {Z : SSet.{0}} (hZ : HasConstantPaths Z)
    {F : discrete.obj A ⟶ Z} {g : Δ[0] ⟶ Z} (s t : (hoPullback F g) _⦋0⦌)
    (h : Quot.mk SSet.π₀Rel s = Quot.mk SSet.π₀Rel t) : s = t := by
  let i := discreteFibreIso hZ F g
  have h' : ∀ s, i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) s) = s := fun s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id (op ⦋0⦌)) s
  let d : (hoPullback F g) _⦋0⦌ → discreteFibre F g := fun s => i.hom.app (op ⦋0⦌) s
  have hn : ∀ (j : Fin 2) (e : (hoPullback F g) _⦋1⦌),
      d (SimplicialObject.δ (hoPullback F g) j e) =
        (show discreteFibre F g from i.hom.app (op ⦋1⦌) e) := fun j e =>
    ConcreteCategory.congr_hom (i.hom.naturality (SimplexCategory.δ j).op) e
  have hr : ∀ a b : (hoPullback F g) _⦋0⦌, SSet.π₀Rel a b → d a = d b := by
    first
      | (rintro a b ⟨e, rfl, rfl⟩
         exact (hn 1 e).trans (hn 0 e).symm)
      | (rintro a b ⟨e⟩
         exact (hn 1 e).trans (hn 0 e).symm)
      | (rintro a b ⟨e⟩
         exact (congrArg d e.src_eq).symm.trans ((hn 1 e.edge).trans
           ((hn 0 e.edge).symm.trans (congrArg d e.tgt_eq))))
  have e : d s = d t := (congrArg (Quot.lift d hr) h :)
  exact (h' s).symm.trans ((congrArg (fun c : discreteFibre F g => i.inv.app (op ⦋0⦌) c) e).trans
    (h' t))

variable {M : Type} [AddCommMonoid M]

/-- The homotopy category of a constant discrete space has at most one morphism between two
objects. -/
private theorem subsingleton_hom_gammaConst (n : ℕ)
    (p q : hoCat (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ))) :
    Subsingleton (p ⟶ q) := by
  have hs : ∀ (x y : (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj)
      (f g : ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace x y).Obj),
      x = y ∧ f = g := by
    intro x y f g
    obtain ⟨e, a, ha⟩ := eq_and_exists_of_fibre (A := Fin 1 → M)
      (discreteSpace.hasConstantPaths₂ (Fin 1 → M) (Fin 1 → M)) f g
      (fun a b h => congrArg (Prod.fst : (Fin 1 → M) × (Fin 1 → M) → (Fin 1 → M)) h)
    exact ⟨(congrArg (Prod.fst : (Fin 1 → M) × (Fin 1 → M) → (Fin 1 → M)) ha).symm.trans
      (congrArg (Prod.snd : (Fin 1 → M) × (Fin 1 → M) → (Fin 1 → M)) ha), e⟩
  have hi : ∀ x : (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj,
      hoCat.homMk ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).idHom x) =
        𝟙 (hoCat.mk x) := by
    intro x
    exact (CategoryTheory.Quotient.sound (hoRel _) (by
      constructor
      exact ⟨x, rfl⟩)).symm
  have key : ∀ {p q : hoCat (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ))}
      (f : p ⟶ q), ∃ h : p = q, f = eqToHom h := by
    intro p q f
    refine hom_induction (fun p q f => ∃ h : p = q, f = eqToHom h) (fun _ => ⟨rfl, rfl⟩) ?_ f
    rintro p x y f g ⟨h, hf⟩
    subst h
    obtain rfl := (hs x y g g).1
    refine ⟨rfl, ?_⟩
    rw [hf, (hs x x g
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).idHom x)).2, hi]
    exact Category.comp_id _
  refine ⟨fun f g => ?_⟩
  obtain ⟨h, hf⟩ := key f
  obtain ⟨_, hg⟩ := key g
  exact hf.trans hg.symm

/-- In the constant functor of a commutative monoid, labels equal to an idempotent element form a
family of monoidal products. -/
private theorem isSymmetricTensorFamily_gammaConst_const {n : ℕ} {x : M} (hx : x + x = x)
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj)
    (hF : ∀ τ, F τ = fun _ => x) (hG : ∀ τ, G τ = fun _ => x) (hK : ∀ τ, K τ = fun _ => x)
    (Fm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (K (l β)) (K (r β))).Obj) :
    IsSymmetricTensorFamily (n := n) ((gammaConst (n + 1)).obj (AddCommMonCat.of M)) (S := S)
      l r F G K Fm Gm Km Fb Gb Kb := by
  have hh : ∀ p q : hoCat (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)),
      Subsingleton (p ⟶ q) := subsingleton_hom_gammaConst n
  obtain rfl : F = fun _ _ => x := funext hF
  obtain rfl : G = fun _ _ => x := funext hG
  obtain rfl : K = fun _ _ => x := funext hK
  refine ⟨(isSymmetricMonoidalComplete_gammaConst (n + 1) M).1, ?_⟩
  unfold TCPresentation.IsSymmetricProduct
  refine ⟨fun _ => hoCat.mk (X := ((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (2 : ℕ))
      (fun _ => x : Fin 2 → M), fun _ => eqToIso ?_, fun _ => eqToIso ?_, fun _ => eqToIso ?_,
    fun _ => ⟨𝟙 _, (hh _ _).elim _ _, (hh _ _).elim _ _, (hh _ _).elim _ _⟩,
    fun _ => ⟨eqToHom ?_, (hh _ _).elim _ _, (hh _ _).elim _ _, (hh _ _).elim _ _⟩⟩
  all_goals
    refine congrArg hoCat.mk (funext (β := fun _ => M) fun j => ?_)
    change gammaPush _ (fun _ => x : Fin 2 → M) j = x
    fin_cases j <;>
      simp [gammaPush, Finset.sum_filter, Fin.sum_univ_two, SegalGamma.segalMorphism,
        foldMorphism, swapMorphism, two_nsmul, hx]

/-- **Labels of one element multiply as sectors exactly when it is idempotent.** -/
theorem isTensorOfSectors_identityLabels_iff (a : M) :
    IsTensorOfSectors (identityLabels (ConstantMonoidal.functor M) (fun _ => a : Fin 1 → M)) ↔
      a + a = a := by
  constructor
  · rintro ⟨h, -⟩
    have hA : IsCompleteNFoldSegal (((gammaConst 2).obj (AddCommMonCat.of M)).obj (1 : ℕ)) :=
      (isSymmetricMonoidalComplete_gammaConst 2 M).2 _
    have e : objMap (homSpaceArrow ((ConstantMonoidal.functor M).obj (1 : ℕ))
        (fun _ => a : Fin 1 → M) (fun _ => a : Fin 1 → M))
        (((ConstantMonoidal.functor M).obj (1 : ℕ)).idHom (fun _ => a : Fin 1 → M)) =
          (fun _ => a : Fin 1 → M) := objMap_homSpaceArrow_idHom_eq _ _
    have ht := IsSymmetricTensorFamily.isTensorObj (h (X := FiniteNet.trivial) (X' := FiniteNet.trivial) (P := FiniteNet.trivial)
      (Y := FiniteNet.trivial) (Y' := FiniteNet.trivial) (Q := FiniteNet.trivial)
      (unitRight Net.trivial) (unitRight Net.trivial)) hA
      ⟨Line.defect, Line.defect, Line.defect, Line.tensor⟩
    dsimp only [identityLabels] at ht
    exact ((isTensorObj_gammaConst_iff (n := 2) a a a).1 (Eq.mp (congrArg
      (fun v : ((ConstantMonoidal.functor M ⋙ arrowsFunctor 2).obj (1 : ℕ)).Obj =>
        IsTensorObj (ConstantMonoidal.functor M ⋙ arrowsFunctor 2) v v v) e) ht)).symm
  · intro ha
    refine ⟨?_, ?_⟩
    · intro X X' Y Y' P Q τ σ
      dsimp only [identityLabels]
      refine isSymmetricTensorFamily_gammaConst_const (n := 1) ha _ _ _ _ _ ?_ ?_ ?_ _ _ _ _ _ _
      all_goals exact fun _ => objMap_homSpaceArrow_idHom_eq _ _
    · intro X X' Y Y' P Q τ σ D E D' E' F G φ ψ
      dsimp only [identityLabels]
      refine isSymmetricTensorFamily_gammaConst_const (n := 0) ha _ _ _ _ _ ?_ ?_ ?_ _ _ _ _ _ _
      all_goals exact fun _ => objMap_doubleArrowMap_idHom
                  ((ConstantMonoidal.functor M).obj (1 : ℕ)) (fun _ => a : Fin 1 → M)

/-- The levels of the `Γ`-object of the integers with one object. -/
private abbrev deloopZ (k : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  (deloopGamma.obj (AddCommMonCat.of ℤ)).obj k

/-- A map of homotopy pullbacks lies over the map of the first factors. -/
private theorem hoPullback_map_fst {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} :
    ∀ h h', (hoPullback.map α β γ h h' : hoPullback f g ⟶ hoPullback f' g') ≫
      hoPullback.fst f' g' = hoPullback.fst f g ≫ α := by
  intro h h'
  first
    | exact hoPullback.map_fst ..
    | exact rfl
    | (simp [hoPullback, hoPullback.map, hoPullback.fst]
       done)
    | (delta hoPullback.map hoPullback.fst hoPullback
       simp
       done)
    | (delta hoPullback.map hoPullback.fst
       first
         | exact Limits.pullback.lift_fst ..
         | exact Limits.pullback.lift_snd ..
         | (erw [Limits.pullback.lift_fst_assoc]
            simp
            done)
         | (erw [Limits.pullback.lift_snd_assoc]
            simp
            done))
    | with_unfolding_all exact rfl
    | delta hoPullback.map hoPullback.fst hoPullback

/-- Morphisms of its homotopy category have integers as values, which add under composition. -/
private theorem exists_value : ∃ v : ∀ p q : hoCat (deloopZ 1), (p ⟶ q) → ℤ,
    (∀ (p q r : hoCat (deloopZ 1)) (f : p ⟶ q) (g : q ⟶ r),
      v p r (f ≫ g) = v p q f + v q r g) ∧
    ∀ (x y : (deloopZ 1).Obj) (f : ((deloopZ 1).homSpace x y).Obj),
      v _ _ (hoCat.homMk f) = deloopGamma.homEquiv ℤ 1 x y f 0 := by
  have hq : ∀ (x y : (deloopZ 1).Obj) (f g : ((deloopZ 1).homSpace x y).Obj),
      IsEquivalentObj ((deloopZ 1).homSpace x y) f g → f = g := by
    intro x y f g h
    refine eq_of_fibre_of_mk_eq (A := ((deloopZ 1).curry _⦋1⦌).Obj)
      (discreteSpace.hasConstantPaths₂ (deloopZ 1).Obj (deloopZ 1).Obj) f g ?_
    unfold IsEquivalentObj at h
    first
      | exact h
      | (delta SSet.π₀.mk SSet.π₀ at h
         exact h)
      | (unfold SSet.π₀.mk SSet.π₀ at h
         with_unfolding_all exact h)
  have hadd : ∀ (x y z : (deloopZ 1).Obj) (t : ((deloopZ 1).compSpace x y z).Obj),
      deloopGamma.homEquiv ℤ 1 x z (objMap ((deloopZ 1).compComposite x y z) t) 0 =
        deloopGamma.homEquiv ℤ 1 x y (objMap ((deloopZ 1).compFirst x y z) t) 0 +
          deloopGamma.homEquiv ℤ 1 y z (objMap ((deloopZ 1).compSecond x y z) t) 0 := by
    intro x y z t
    obtain ⟨c⟩ : Nonempty (SSet.Edge.CompStruct
        (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin 1 → ℤ)))) x y
          (objMap ((deloopZ 1).compFirst x y z) t))
        (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin 1 → ℤ)))) y z
          (objMap ((deloopZ 1).compSecond x y z) t))
        (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin 1 → ℤ)))) x z
          (objMap ((deloopZ 1).compComposite x y z) t))) := by
      first
        | exact (isCompositeArrow_discreteSpace_iff ..).1
            (show IsCompositeArrow (deloopZ 1) (objMap ((deloopZ 1).compFirst x y z) t)
              (objMap ((deloopZ 1).compSecond x y z) t)
              (objMap ((deloopZ 1).compComposite x y z) t) from
              ⟨t, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _⟩)
        | (have hc : ∀ (f : ((deloopZ 1).homSpace x y).Obj) (g : ((deloopZ 1).homSpace y z).Obj)
               (h : ((deloopZ 1).homSpace x z).Obj),
               f = objMap ((deloopZ 1).compFirst x y z) t →
               g = objMap ((deloopZ 1).compSecond x y z) t →
               h = objMap ((deloopZ 1).compComposite x y z) t →
               IsCompositeArrow (deloopZ 1) f g h := by
             rintro _ _ _ rfl rfl rfl
             exact ⟨t, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _,
               IsEquivalentObj.refl _ _⟩
           exact (isCompositeArrow_discreteSpace_iff ..).1 (hc _ _ _
             (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
             (Equiv.symm_apply_apply _ _)))
        | (have k :
               (((deloopZ 1).compFirst x y z).app (op (zeroIndex 0)) ≫
                   (hoPullback.fst _ _ : ((deloopZ 1).homSpace x y).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋1⦌).obj (op (zeroIndex 0))) =
                 (hoPullback.fst _ _ : ((deloopZ 1).compSpace x y z).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋2⦌).obj (op (zeroIndex 0))) ≫
                   (SimplicialObject.δ (deloopZ 1).curry 2).app (op (zeroIndex 0))) ∧
               (((deloopZ 1).compSecond x y z).app (op (zeroIndex 0)) ≫
                   (hoPullback.fst _ _ : ((deloopZ 1).homSpace y z).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋1⦌).obj (op (zeroIndex 0))) =
                 (hoPullback.fst _ _ : ((deloopZ 1).compSpace x y z).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋2⦌).obj (op (zeroIndex 0))) ≫
                   (SimplicialObject.δ (deloopZ 1).curry 0).app (op (zeroIndex 0))) ∧
               (((deloopZ 1).compComposite x y z).app (op (zeroIndex 0)) ≫
                   (hoPullback.fst _ _ : ((deloopZ 1).homSpace x z).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋1⦌).obj (op (zeroIndex 0))) =
                 (hoPullback.fst _ _ : ((deloopZ 1).compSpace x y z).obj (op (zeroIndex 0)) ⟶
                     ((deloopZ 1).curry _⦋2⦌).obj (op (zeroIndex 0))) ≫
                   (SimplicialObject.δ (deloopZ 1).curry 1).app (op (zeroIndex 0))) := by
             refine ⟨?_, ?_, ?_⟩
             all_goals first
               | exact hoPullback_map_fst ..
               | (simp [compFirst, compSecond, compComposite, hoPullbackFunctor.map]
                  exact hoPullback_map_fst ..)
               | simp [compFirst, compSecond, compComposite, hoPullbackFunctor.map,
                   hoPullback_map_fst]
           exact ⟨SSet.Edge.CompStruct.mk ((hoPullback.fst _ _).app (op ⦋0⦌) t)
             (ConcreteCategory.congr_hom (NatTrans.congr_app k.1 (op ⦋0⦌)) t).symm
             (ConcreteCategory.congr_hom (NatTrans.congr_app k.2.1 (op ⦋0⦌)) t).symm
             (ConcreteCategory.congr_hom (NatTrans.congr_app k.2.2 (op ⦋0⦌)) t).symm⟩)
    have e := congrArg (fun a : Multiplicative (Fin 1 → ℤ) => Multiplicative.toAdd a 0)
      (nerve.homEquiv_comp c)
    exact e.symm.trans (add_comm
      (deloopGamma.homEquiv ℤ 1 y z (objMap ((deloopZ 1).compSecond x y z) t) 0)
      (deloopGamma.homEquiv ℤ 1 x y (objMap ((deloopZ 1).compFirst x y z) t) 0))
  have hid : ∀ x : (deloopZ 1).Obj,
      deloopGamma.homEquiv ℤ 1 x x ((deloopZ 1).idHom x) 0 = 0 := by
    intro x
    have h := hadd x x x ((deloopZ 1).idComp x)
    have h₁ : objMap ((deloopZ 1).compFirst x x x) ((deloopZ 1).idComp x) =
        (deloopZ 1).idHom x := compFirst_idComp _ x
    have h₂ : objMap ((deloopZ 1).compSecond x x x) ((deloopZ 1).idComp x) =
        (deloopZ 1).idHom x := compSecond_idComp _ x
    have h₃ : objMap ((deloopZ 1).compComposite x x x) ((deloopZ 1).idComp x) =
        (deloopZ 1).idHom x := compComposite_idComp _ x
    rw [h₁, h₂, h₃] at h
    linarith
  let F : HoQuiver (deloopZ 1) ⥤q SingleObj (Multiplicative ℤ) :=
    { obj := fun _ => SingleObj.star _
      map := fun {x y} e => Quot.lift
        (fun f => (Multiplicative.ofAdd (deloopGamma.homEquiv ℤ 1 x y f 0) : Multiplicative ℤ))
        (fun f g h => by rw [hq x y f g h]) e }
  have hF : ∀ (x y : Paths (HoQuiver (deloopZ 1))) (a b : x ⟶ y), hoRel (deloopZ 1) a b →
      (Paths.lift F).map a = (Paths.lift F).map b := by
    intro x y a b r
    rcases r with ⟨x', h⟩ | ⟨x', y', z', t, h⟩
    · cases h
      exact (congrArg Multiplicative.ofAdd ((add_zero _).trans (hid x'))).symm
    · cases h
      have e : deloopGamma.homEquiv ℤ 1 y' z' (objMap ((deloopZ 1).compSecond x' y' z') t) 0 +
          (deloopGamma.homEquiv ℤ 1 x' y' (objMap ((deloopZ 1).compFirst x' y' z') t) 0 + 0) =
            deloopGamma.homEquiv ℤ 1 x' z' (objMap ((deloopZ 1).compComposite x' y' z') t) 0 +
              0 := by
        rw [hadd x' y' z' t, add_zero, add_zero, add_comm]
      exact congrArg Multiplicative.ofAdd e
  let V := CategoryTheory.Quotient.lift (hoRel (deloopZ 1)) (Paths.lift F) hF
  refine ⟨fun p q f => Multiplicative.toAdd (show Multiplicative ℤ from V.map f),
    fun p q r f g => ?_, fun x y f => ?_⟩
  · exact (congrArg (fun t : Multiplicative ℤ => Multiplicative.toAdd t) (V.map_comp f g)).trans
      (add_comm _ _)
  · exact add_zero (deloopGamma.homEquiv ℤ 1 x y f 0)

/-- An edge of the nerve of a monoid has the value of its underlying chain of one arrow. -/
private theorem nerve_homEquiv_eq (m : ℕ)
    (a b : (nerve (SingleObj (Multiplicative (Fin m → ℤ)))) _⦋0⦌) (e : SSet.Edge a b) :
    @Eq (Multiplicative (Fin m → ℤ)) (nerve.homEquiv e)
      (ComposableArrows.hom (C := SingleObj (Multiplicative (Fin m → ℤ))) (n := 1) e.edge) := by
  first
    | exact rfl
    | exact (mul_one _).trans (one_mul _)
    | exact (one_mul _).trans (mul_one _)
    | simp [nerve.homEquiv]

/-- The maps of the `Γ`-object push the values of arrows forward. -/
private theorem homEquiv_push (ψ : Quiver.Hom (V := SegalGamma) (2 : ℕ) (1 : ℕ))
    (φ : deloopZ 2 ⟶ deloopZ 1) (hφ : φ = (deloopGamma.obj (AddCommMonCat.of ℤ)).map ψ)
    {x y : (deloopZ 2).Obj} (g : ((deloopZ 2).homSpace x y).Obj) :
    deloopGamma.homEquiv ℤ 1 _ _ (objMap (homSpaceMap φ x y) g) 0 =
      gammaPush ψ.1 (deloopGamma.homEquiv ℤ 2 x y g) (0 : Fin 1) := by
  have h : (homSpaceMap φ x y).app (op (zeroIndex 0)) ≫
        (hoPullback.fst _ _ :
          ((deloopZ 1).homSpace (objMap φ x) (objMap φ y)).obj (op (zeroIndex 0)) ⟶
            ((deloopZ 1).curry _⦋1⦌).obj (op (zeroIndex 0))) =
      (hoPullback.fst _ _ : ((deloopZ 2).homSpace x y).obj (op (zeroIndex 0)) ⟶
          ((deloopZ 2).curry _⦋1⦌).obj (op (zeroIndex 0))) ≫
        ((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 0)) := by
    first
      | exact hoPullback_map_fst ..
      | (simp [homSpaceMap, hoPullbackFunctor.map]
         exact hoPullback_map_fst ..)
      | simp [homSpaceMap, hoPullbackFunctor.map, hoPullback_map_fst]
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) g
  have h₁ := congrArg (fun v : Multiplicative (Fin 1 → ℤ) => Multiplicative.toAdd v 0)
    (nerve_homEquiv_eq 1 _ _ (discreteSpace.homObjEquiv
      (nerve (SingleObj (Multiplicative (Fin 1 → ℤ)))) (objMap φ x) (objMap φ y)
      (objMap (homSpaceMap φ x y) g)))
  have h₂ := congrArg (fun v : Multiplicative (Fin 2 → ℤ) =>
      gammaPush ψ.1 (Multiplicative.toAdd v) (0 : Fin 1))
    (nerve_homEquiv_eq 2 _ _ (discreteSpace.homObjEquiv
      (nerve (SingleObj (Multiplicative (Fin 2 → ℤ)))) x y g))
  have h₃ := congrArg (fun t : ComposableArrows (SingleObj (Multiplicative (Fin 1 → ℤ))) 1 =>
    Multiplicative.toAdd (α := Fin 1 → ℤ) (ComposableArrows.hom t) 0) he
  subst hφ
  exact h₁.trans (h₃.trans h₂.symm)

/-- The value of a sum is the sum of the values. -/
private theorem value_fold (v : ∀ p q : hoCat (deloopZ 1), (p ⟶ q) → ℤ)
    (hc : ∀ (p q r : hoCat (deloopZ 1)) (f : p ⟶ q) (g : q ⟶ r),
      v p r (f ≫ g) = v p q f + v q r g)
    (hv : ∀ (x y : (deloopZ 1).Obj) (f : ((deloopZ 1).homSpace x y).Obj),
      v _ _ (hoCat.homMk f) = deloopGamma.homEquiv ℤ 1 x y f 0)
    {p q : hoCat (deloopZ 2)} (m : p ⟶ q) :
    v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map foldMorphism)).map m) =
      v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map
        (SegalGamma.segalMorphism 2 0))).map m) +
      v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map
        (SegalGamma.segalMorphism 2 1))).map m) := by
  have h0 : ∀ p, v p p (𝟙 p) = 0 := fun p => by
    have h := hc p p p (𝟙 p) (𝟙 p)
    rw [Category.comp_id] at h
    linarith
  refine hom_induction (fun p q m =>
    v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map foldMorphism)).map m) =
      v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map
        (SegalGamma.segalMorphism 2 0))).map m) +
      v _ _ ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of ℤ)).map
        (SegalGamma.segalMorphism 2 1))).map m)) ?_ ?_ m
  · intro p
    have hm : ∀ φ : deloopZ 2 ⟶ deloopZ 1, v _ _ ((hoCat.map φ).map (𝟙 p)) = 0 := fun φ =>
      (congrArg (v _ _) ((hoCat.map φ).map_id p)).trans (h0 _)
    exact ((hm _).trans (add_zero 0).symm).trans (congrArg₂ (· + ·) (hm _) (hm _)).symm
  · intro p x y f g ih
    have e : ∀ φ : deloopZ 2 ⟶ deloopZ 1, (hoCat.map φ).map (hoCat.homMk g) =
        hoCat.homMk (objMap (homSpaceMap φ x y) g) := by
      intro φ
      first
        | exact hoCat.map_homMk ..
        | exact hoCat.map_map_homMk ..
        | exact hoCat.map_map ..
        | (obtain ⟨h₁, h₂⟩ := (hoCat.exists_actsAs φ).choose_spec
           simp [hoCat.map, Functor.copyObj, h₂])
    have k : ∀ φ : deloopZ 2 ⟶ deloopZ 1,
        v _ _ ((hoCat.map φ).map (f ≫ hoCat.homMk g)) = v _ _ ((hoCat.map φ).map f) +
          deloopGamma.homEquiv ℤ 1 _ _ (objMap (homSpaceMap φ x y) g) 0 := fun φ =>
      (congrArg (v _ _) ((hoCat.map φ).map_comp f (hoCat.homMk g))).trans
        ((hc _ _ _ _ _).trans (congrArg (_ + ·) ((congrArg (v _ _) (e φ)).trans (hv _ _ _))))
    have s : gammaPush foldMorphism.1 (deloopGamma.homEquiv ℤ 2 x y g) (0 : Fin 1) =
        gammaPush (SegalGamma.segalMorphism 2 0).1 (deloopGamma.homEquiv ℤ 2 x y g)
            (0 : Fin 1) +
          gammaPush (SegalGamma.segalMorphism 2 1).1 (deloopGamma.homEquiv ℤ 2 x y g)
            (0 : Fin 1) := by
      first
        | (simp +decide [gammaPush, Finset.sum_filter, Fin.sum_univ_two,
             SegalGamma.segalMorphism, foldMorphism]
           done)
        | (simp [gammaPush, Finset.sum_filter, Fin.sum_univ_two, SegalGamma.segalMorphism,
             foldMorphism]
           split_ifs
           all_goals first
             | exact absurd (show (0 : Fin 2) = 1 by assumption) (by decide)
             | exact absurd rfl (show ¬ (1 : Fin 2) = 1 by assumption)
             | omega)
    have s' := (homEquiv_push foldMorphism _ rfl g).trans (s.trans (congrArg₂ (· + ·)
      (homEquiv_push (SegalGamma.segalMorphism 2 0) _ rfl g)
      (homEquiv_push (SegalGamma.segalMorphism 2 1) _ rfl g)).symm)
    have add : ∀ a b c a' b' c' : ℤ, a = b + c → a' = b' + c' →
        a + a' = (b + b') + (c + c') := by
      intro a b c a' b' c' h h'
      linarith
    exact (k _).trans ((add _ _ _ _ _ _ ih s').trans (congrArg₂ (· + ·) (k _) (k _)).symm)

/-- **With one object the arrow `1` of the integers is no tensor product of sectors.** -/
theorem not_isTensorProductTwo_deloopGamma :
    ¬ IsTensorProductTwo (n := 0) (deloopGamma.obj (AddCommMonCat.of ℤ))
      (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.arrow ℤ 1) := fun h => by
  obtain ⟨-, w, e₁, e₂, e₃, hs, -⟩ :=
    h (X := FiniteNet.trivial) (X' := FiniteNet.trivial) (P := FiniteNet.trivial)
      (Y := FiniteNet.trivial) (Y' := FiniteNet.trivial) (Q := FiniteNet.trivial)
      (unitRight Net.trivial) (unitRight Net.trivial)
  obtain ⟨m, h₁, h₂, h₃⟩ := @hs ⟨Line.defect, Line.defect, Line.defect, Line.tensor⟩
    ⟨Line.defect, Line.defect, Line.defect, Line.tensor⟩
    ⟨Line.sector, Line.sector, Line.sector, _, Line.isTensor⟩
  obtain ⟨v, hc, hv⟩ := exists_value
  have ka : v _ _ (hoCat.homMk (deloopGamma.arrow ℤ 1)) = 1 :=
    (hv _ _ _).trans (congrFun (Equiv.apply_symm_apply _ _) 0)
  have k₁ := (hc _ _ _ _ _).symm.trans ((congrArg (v _ _) h₁).trans
    ((hc _ _ _ _ _).trans (congrArg (_ + ·) ka)))
  have k₂ := (hc _ _ _ _ _).symm.trans ((congrArg (v _ _) h₂).trans
    ((hc _ _ _ _ _).trans (congrArg (_ + ·) ka)))
  have k₃ := (hc _ _ _ _ _).symm.trans ((congrArg (v _ _) h₃).trans
    ((hc _ _ _ _ _).trans (congrArg (_ + ·) ka)))
  have k := value_fold v hc hv m
  dsimp only at k₁ k₂ k₃ k
  linarith

end Sectors

section Presentations

/-- **The point presents no 3-category of conformal nets.** -/
theorem isEmpty_cnPresentation_point :
    IsEmpty (CNPresentation ((gammaConst 3).obj (AddCommMonCat.of Unit))) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨f, hf⟩ := (P.two_equiv_iff (H := Line.sector) (K := Line.zero)).1
    (isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj _
      (nonempty_isTerminal_homSpace_obj _ (PointModel.isTerminal_gammaConst_unit 3 (1 : ℕ)) _ _)
      _ _) _ _)
  have h : Subsingleton Line.zero.sector.space :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))
  exact one_ne_zero (α := ℂ) (hf.injective (h.elim (f.toCLM (1 : ℂ)) (f.toCLM (0 : ℂ))))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : CNPresentation A)

/-- An invertible sector joins equivalent defects. -/
theorem isEquivalentObj_one {X Y : FiniteNet} {D E : Defect X Y} (H : DefectSector D E)
    (h : H.sector.IsInvertible) :
    IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y)) (P.one D) (P.one E) :=
  P.one_equiv_iff.2 ⟨H, h⟩

/-- Isomorphic sectors label equivalent 2-morphisms. -/
theorem isEquivalentObj_two {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E}
    (f : Sector.Hom H.sector K.sector) (hf : Function.Bijective f.toCLM) :
    IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (P.one D) (P.one E)) (P.two H) (P.two K) :=
  P.two_equiv_iff.2 ⟨f, hf⟩

/-- Every cell of the first two dimensions is that of a defect between two nets. -/
theorem exists_defect (x y : (A.obj (1 : ℕ)).Obj) :
    ∃ X Y : FiniteNet, IsEquivalentObj (A.obj (1 : ℕ)) (P.obj X) x ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Y) y ∧
      ∀ f : (oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y)).Obj, ∃ D : Defect X Y,
        IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y)) (P.one D) f := by
  obtain ⟨X, hX⟩ := P.obj_essSurj x
  obtain ⟨Y, hY⟩ := P.obj_essSurj y
  exact ⟨X, Y, hX, hY, fun f => P.one_essSurj f⟩

/-- Nets joined by defects with invertible sectors to identities are equivalent. -/
theorem isEquivalentObj_obj {X Y : FiniteNet} (D : Defect X Y) (E : Defect Y X) {F : Defect X X}
    {G : Defect Y Y} (φ : BicolouredNet.Fusion D.net E.net F.net)
    (ψ : BicolouredNet.Fusion E.net D.net G.net) (H : DefectSector F (Defect.identity X))
    (K : DefectSector G (Defect.identity Y)) (hH : H.sector.IsInvertible)
    (hK : K.sector.IsInvertible) : IsEquivalentObj (A.obj (1 : ℕ)) (P.obj X) (P.obj Y) :=
  P.obj_equiv_iff.2 ⟨D, E, F, G, H, K, ⟨φ⟩, ⟨ψ⟩, hH, hK⟩

/-- **Inverse intertwiners label inverse 3-morphisms.** -/
theorem face_comp_eq_id {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E}
    (f : Sector.Hom H.sector K.sector) (g : Sector.Hom K.sector H.sector)
    (h : g.toCLM ∘L f.toCLM = ContinuousLinearMap.id ℂ _) :
    twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y)) ((P.monoidal.2 _).1.homSpace _ _)
        (P.three f) ≫
      twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
        ((P.monoidal.2 _).1.homSpace _ _) (P.three g) = 𝟙 _ := by
  rw [← P.three_comp, ← P.three_id]
  congr 2
  have e : ∀ a b : Sector.Hom H.sector H.sector, a.toCLM = b.toCLM → a = b := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  exact e _ _ h

/-- Intertwiners with one class are equal. -/
theorem eq_of_face_eq {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E}
    {f g : Sector.Hom H.sector K.sector}
    (h : twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
        ((P.monoidal.2 _).1.homSpace _ _) (P.three f) =
      twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
        ((P.monoidal.2 _).1.homSpace _ _) (P.three g)) : f = g :=
  (P.three_bijective H K).1 h

/-- Fusion of defects composes 1-morphisms. -/
theorem isCompositeArrow_one {X Y Z : FiniteNet} {D : Defect X Y} {E : Defect Y Z}
    {F : Defect X Z} (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one D) (P.one E) (P.one F) :=
  isCompositeArrow_of_isComposedByFusion P.composition φ

/-- A vacuum sector labels an identity 2-morphism and vertical fusion composes 2-morphisms. -/
theorem exists_iso_two {X Y : FiniteNet} {D E F : Defect X Y}
    {S : StandardForm (D.net.alg BiInterval.standard).alg} {H : DefectSector D D}
    (U : S.space ≃ₗᵢ[ℂ] H.sector.space)
    (hU : IsBimoduleUnitary S.toBimodule H.sector.toBimodule U)
    {S' : StandardForm (E.net.alg BiInterval.standard).alg} {J : DefectSector D E}
    {K : DefectSector E F} {L : DefectSector D F}
    (v : VerticalFusion S' J.sector K.sector L.sector) :
    Nonempty (𝟙 (twoFoldPt (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
          ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.one D)) ≅
        twoFoldEdge ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two H)) ∧
      Nonempty (twoFoldEdge (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
          ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two J) ≫
          twoFoldEdge ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two K) ≅
            twoFoldEdge ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two L)) := by
  obtain ⟨c, u, -⟩ := P.vertical X Y
  exact ⟨⟨u U hU⟩, ⟨c v⟩⟩

open Bicategory in
/-- **The chosen comparisons of vertical composition carry the top identity to the left
unitor.** -/
theorem vertical_leftUnitor {X Y : FiniteNet} {D E : Defect X Y}
    {S : StandardForm (D.net.alg BiInterval.standard).alg} {H : DefectSector D D}
    {K L : DefectSector D E} (U : S.space ≃ₗᵢ[ℂ] H.sector.space)
    (hU : IsBimoduleUnitary S.toBimodule H.sector.toBimodule U)
    (v : VerticalFusion S H.sector K.sector L.sector) (i : Sector.Hom L.sector K.sector)
    (hi : IsTopIdentity U v.product (i.toCLM ∘L
      (v.iso.toContinuousLinearEquiv : v.product.toBimodule.space →L[ℂ] L.sector.space))) :
    ((P.vertical X Y).choose_spec.choose U hU).hom ▷
          twoFoldEdge (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
            ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two K) ≫
        ((P.vertical X Y).choose v).hom ≫
          twoFoldFace (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
            ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.three i) =
      (λ_ (twoFoldEdge (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
        ((P.monoidal.2 (1 : ℕ)).1.homSpace (P.obj X) (P.obj Y)) (P.two K))).hom :=
  (P.vertical X Y).choose_spec.choose_spec.2.1 U hU v i hi

/-- **The comparisons of vertical composition in a presentation are natural in intertwiners**:
fused intertwiners label horizontally composed 3-morphisms. -/
theorem isNaturalTwoFold_vertical {X Y : FiniteNet} {D E F : Defect X Y}
    {S : StandardForm (E.net.alg BiInterval.standard).alg} {H H' : DefectSector D E}
    {K K' : DefectSector E F} {L L' : DefectSector D F}
    (v : VerticalFusion S H.sector K.sector L.sector)
    (v' : VerticalFusion S H'.sector K'.sector L'.sector) (f : Sector.Hom H.sector H'.sector)
    (g : Sector.Hom K.sector K'.sector) (h : Sector.Hom L.sector L'.sector)
    (hf : v.IsFused v' f g h) :
    IsNaturalTwoFold (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
      ((P.monoidal.2 _).1.homSpace _ _) (P.three f) (P.three g) (P.three h)
      ((P.vertical X Y).choose v) ((P.vertical X Y).choose v') :=
  (P.vertical X Y).choose_spec.choose_spec.1 v v' f g h hf

/-- Identity defects label identities. -/
theorem exists_iso_one (X : FiniteNet) :
    Nonempty (𝟙 (threeFoldPt (P.monoidal.2 (1 : ℕ)).1 (P.obj X)) ≅
      threeFoldEdge (P.monoidal.2 (1 : ℕ)).1 (P.one (Defect.identity X))) := by
  obtain ⟨-, u, -⟩ := P.horizontal
  exact ⟨u X⟩

open MonoidalCategory in
/-- **The trivial net is the unit of the monoidal homotopy category.** -/
theorem exists_iso_unit :
    ∃ (M : MonoidalCategory (hoCat (A.obj (1 : ℕ))))
      (S : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ M),
      Nonempty (@InducedComparisons 2 A M S) ∧
        Nonempty (𝟙_ _ ≅ hoCat.mk (P.obj FiniteNet.trivial)) := by
  obtain ⟨M, S, C, e, -⟩ := P.product
  exact ⟨M, S, ⟨C⟩, ⟨e⟩⟩

/-- Sectors multiply by their tensor product. -/
theorem isTensorObj_one {X X' Y Y' Z Z' : FiniteNet}
    {τ : Net.TensorProduct X.net Y.net Z.net} {τ' : Net.TensorProduct X'.net Y'.net Z'.net}
    {D : Defect X X'} {E : Defect Y Y'} {F : Defect Z Z'}
    (φ : BicolouredNet.TensorProduct τ τ' D.net E.net F.net)
    (h : IsCompleteNFoldSegal ((A ⋙ arrowsFunctor 2).obj (1 : ℕ))) :
    IsTensorObj (A ⋙ arrowsFunctor 2)
      (objMap (homSpaceArrow _ (P.obj X) (P.obj X')) (P.one D))
      (objMap (homSpaceArrow _ (P.obj Y) (P.obj Y')) (P.one E))
      (objMap (homSpaceArrow _ (P.obj Z) (P.obj Z')) (P.one F)) :=
  IsSymmetricTensorFamily.isTensorObj (P.product_sectors.1 τ τ') h ⟨D, E, F, φ⟩

end Presentations

end FieldTheoryResults.ConformalNets.PresentationTests

end
