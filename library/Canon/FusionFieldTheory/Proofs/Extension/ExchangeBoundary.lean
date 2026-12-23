import Canon.FusionFieldTheory.Proofs.Extension.BoundaryBend
import Canon.FusionFieldTheory.Proofs.LaxCoslice.EvaluationUniversal
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorBridge

/-!
# Closing beside a boundary with an evaluation

The value of an elbow on boundaries, read as a triangle out of the boundary of the last object,
is the tight arrow into the bent boundary beside the last object, followed by the triangle of
the elbow.  When the elbow ends in an evaluation of an exact pairing under the units, this
triangle is universal.

## Main results

* `FusionFieldTheory.Extension.homMk_bendBefore_eq`: the triangle of a value of an elbow.
* `FusionFieldTheory.Extension.exists_adjunction_bendBefore`: the bent dual boundary is left
  adjoint to the boundary.
* `FusionFieldTheory.Extension.isUniversal_bendBefore`: elbows ending in an evaluation are
  universal.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory FusionFieldTheory.UnderUnits
open FusionFieldTheory.UnderUnits (unitTensor tensorIso segalDiagram)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  {hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'}
  {P z T o : LabelBicat hC oneLabel} {fz : U oneLabel ⟶ z} {fo : U oneLabel ⟶ o}
  (uz : TensorObj hC (U oneLabel) z z) (wP : TensorObj hC P z T) (R : T ⟶ o)

/-- The unit beside an object is the object. -/
def besideUnitIso (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), fz) ≅ fz) :
    (segalDiagram hU).tensorFunctor.obj ((UnderUnits.base (U := U) oneLabel),
        (⟨z, fz⟩ : BicatCoslice (U oneLabel))) ≅ (⟨z, fz⟩ : BicatCoslice (U oneLabel)) :=
  tensorIso hU uz (𝟙 (U oneLabel)) fz ≪≫ BicatCoslice.cellIso split

/-- Cancelling the first of two isomorphisms. -/
private theorem inv_comp_regroup {M : Type*} [Category M] {A A' A'' B B' D : M} (i : A ≅ A')
    (j : A' ≅ A'') {t : A ⟶ B} {i' : B ⟶ B'} {S : A' ⟶ B'} (g : B' ⟶ D)
    (h : t ≫ i' = i.hom ≫ S) : (i ≪≫ j).inv ≫ t ≫ i' ≫ g = j.inv ≫ S ≫ g := by
  rw [reassoc_of% h]
  simp

/-- The regrouping of a bent value. -/
private theorem bend_cell {B : Type*} [Bicategory B] {e x y r : B} {fz F : e ⟶ x} {t : x ⟶ y}
    {R : y ⟶ r} {W₁ W₂ W₃ : e ⟶ y} {D : e ⟶ r} {s : fz ⟶ F} {I : F ≫ t ⟶ W₁}
    {M : W₁ ⟶ W₂} {N : W₂ ⟶ W₃} {c : F ≫ t ⟶ W₃} {a : W₃ ≫ R ⟶ D}
    {ν : fz ≫ t ≫ R ⟶ W₂ ≫ R} {S : W₂ ≫ R ⟶ W₃ ≫ R} (hc : c = (I ≫ M) ≫ N)
    (hν : ν = (α_ fz t R).inv ≫ ((_ ◁ 𝟙 R) ≫ (((fz ◁ 𝟙 t ≫ (s ≫ 𝟙 _) ▷ t) ≫ I) ≫ M) ▷ R))
    (hs : S = N ▷ R ≫ W₃ ◁ 𝟙 R) :
    fz ◁ 𝟙 (t ≫ R) ≫ s ▷ (t ≫ R) ≫ (α_ F t R).inv ≫ c ▷ R ≫ a = ν ≫ S ≫ a := by
  subst hc hν hs
  simp

/-- **The triangle of a value of an elbow**, beside the boundary of the last object. -/
theorem homMk_bendBefore_eq
    (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), fz) ≅ fz)
    {v v' : U oneLabel ⟶ P} (η : v ⟶ v')
    (a : (sideBend (unitTensor hU) wP R fz).obj v' ⟶ fo) :
    BicatCoslice.homMk (X := (⟨z, fz⟩ : BicatCoslice (U oneLabel))) (Y := ⟨o, fo⟩)
        ((TensorObj.bendBefore uz wP R).obj v)
        (((sideBendIso (unitTensor hU) wP R split).app v).inv ≫
          (sideBend (unitTensor hU) wP R fz).map η ≫ a) =
      (besideUnitIso uz split).inv ≫
        (segalDiagram hU).tensorFunctor.map (Prod.mkHom
          (BicatCoslice.homMk (X := UnderUnits.base (U := U) oneLabel) (Y := ⟨P, v'⟩) v
            ((λ_ v).hom ≫ η))
          (BicatCoslice.homMk (X := (⟨z, fz⟩ : BicatCoslice (U oneLabel))) (Y := ⟨z, fz⟩) (𝟙 z)
            (ρ_ fz).hom)) ≫
        (tensorIso hU wP v' fz).hom ≫
          BicatCoslice.homMk (X := (⟨T, _⟩ : BicatCoslice (U oneLabel))) (Y := ⟨o, fo⟩) R a := by
  let ue := unitTensor hU
  let c : (TensorObj.tensor ue uz).obj (𝟙 _, fz) ≫ (TensorObj.tensor uz wP).obj (v, 𝟙 z) ⟶
      (TensorObj.tensor ue wP).obj (v', fz) :=
    (TensorObj.interchangeApp ue uz wP (𝟙 _) fz v (𝟙 z)).hom ≫
      (TensorObj.tensor ue wP).map
        (Prod.mkHom ((λ_ v).hom ≫ η) (ρ_ fz).hom : (𝟙 _ ≫ v, fz ≫ 𝟙 z) ⟶ (v', fz))
  have e := UnderUnits.tensor_map_comp_tensorIso hU uz wP (𝟙 _) fz v' fz v (𝟙 z)
    ((λ_ v).hom ≫ η) (ρ_ fz).hom
  refine Eq.trans ?_ (inv_comp_regroup (M := BicatCoslice (U oneLabel))
    (tensorIso hU uz (𝟙 (U oneLabel)) fz)
    (BicatCoslice.cellIso split) _ e).symm
  change _ = (BicatCoslice.cellIso split.symm).hom ≫
    BicatCoslice.homMk (X := (⟨z, _⟩ : BicatCoslice (U oneLabel))) (Y := ⟨T, _⟩)
        ((TensorObj.tensor uz wP).obj (v, 𝟙 z)) c ≫
      BicatCoslice.homMk (X := (⟨T, _⟩ : BicatCoslice (U oneLabel))) (Y := ⟨o, fo⟩) R a
  refine Eq.trans ?_ ((BicatCoslice.cellIso_hom_comp split.symm _ _).symm.trans
    (congrArg ((BicatCoslice.cellIso split.symm).hom ≫ ·)
      (BicatCoslice.homMk_comp (X := (⟨z, _⟩ : BicatCoslice (U oneLabel))) (Y := ⟨T, _⟩)
        (Z := ⟨o, fo⟩) ((TensorObj.tensor uz wP).obj (v, 𝟙 z)) c R a).symm))
  refine BicatCoslice.homMk_eq (Iso.refl _) ?_
  let W := TensorObj.tensor ue wP
  let tR := (TensorObj.tensor uz wP).obj (v, 𝟙 z)
  have hν : ((sideBendIso ue wP R split).app v).inv =
      (α_ fz tR R).inv ≫ ((_ ◁ 𝟙 R) ≫
        (((fz ◁ 𝟙 tR ≫ (split.inv ≫ 𝟙 _) ▷ tR) ≫
            (TensorObj.interchangeApp ue uz wP (𝟙 _) fz v (𝟙 z)).hom) ≫
          W.map ((Prod.mkHom (λ_ v).hom (ρ_ fz).hom : (𝟙 _ ≫ v, fz ≫ 𝟙 z) ⟶ (v, fz)))) ▷ R) := by
    rfl
  have hs : (sideBend ue wP R fz).map η =
      W.map (Prod.mkHom η (𝟙 fz) : (v, fz) ⟶ (v', fz)) ▷ R ≫ W.obj (v', fz) ◁ 𝟙 R := rfl
  have hc : c = ((TensorObj.interchangeApp ue uz wP (𝟙 _) fz v (𝟙 z)).hom ≫
      W.map (Prod.mkHom (λ_ v).hom (ρ_ fz).hom : (𝟙 _ ≫ v, fz ≫ 𝟙 z) ⟶ (v, fz))) ≫
        W.map (Prod.mkHom η (𝟙 fz) : (v, fz) ⟶ (v', fz)) := by
    rw [Category.assoc, ← W.map_comp]
    refine congrArg (_ ≫ W.map ·) (Prod.ext ?_ ?_)
    · rfl
    · exact (Category.comp_id _).symm
  exact bend_cell hc hν hs

section Evaluation

open MonoidalCategory

/-- An object under the units, in the monoidal category of the fold calculus. -/
abbrev underObj (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
    {a : LabelBicat hC oneLabel} (f : U oneLabel ⟶ a) : gammaLevel (UnderUnits.diagram hU) 1 :=
  (⟨a, f⟩ : BicatCoslice (U oneLabel))

/-- An arrow of the monoidal category from a triangle. -/
abbrev underHom (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
    {a b : LabelBicat hC oneLabel} {f : U oneLabel ⟶ a} {g : U oneLabel ⟶ b} (θ : a ⟶ b)
    (c : f ≫ θ ⟶ g) : underObj hU f ⟶ underObj hU g :=
  BicatCoslice.homMk (X := (⟨a, f⟩ : BicatCoslice (U oneLabel))) (Y := ⟨b, g⟩) θ c

/-- A tensor product of arrows out of the unit, bracketed and closed. -/
private theorem line_assoc {M : Type*} [Category M] [MonoidalCategory M] {X Y Z O : M}
    (tx : 𝟙_ M ⟶ X) (ty : 𝟙_ M ⟶ Y) (E : Y ⊗ Z ⟶ 𝟙_ M) (q : X ⊗ 𝟙_ M ⟶ O) :
    (λ_ Z).inv ≫ ((λ_ (𝟙_ M)).inv ≫ (tx ⊗ₘ ty)) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ E ≫ q =
      ((λ_ Z).inv ≫ ty ▷ Z ≫ E) ≫ (λ_ (𝟙_ M)).inv ≫ tx ▷ 𝟙_ M ≫ q := by
  calc _ = (λ_ Z).inv ⊗≫ 𝟙_ M ◁ (ty ▷ Z) ⊗≫ (tx ▷ (Y ⊗ Z) ≫ X ◁ E) ≫ q := by
        rw [tensorHom_def']; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Conjugation of a line by a change of the unit. -/
private theorem line_conj' {M : Type*} [Category M] [MonoidalCategory M] {E₀ Y Z O O' : M}
    (i : 𝟙_ M ≅ E₀) (u : E₀ ⊗ Z ≅ Z) (s : E₀ ⟶ Y) {f : Y ⊗ Z ⟶ O} (g : O ⟶ O') :
    u.inv ≫ s ▷ Z ≫ f ≫ g =
      (u.symm ≪≫ whiskerRightIso i.symm Z ≪≫ λ_ Z).hom ≫
        ((λ_ Z).inv ≫ (i.hom ≫ s) ▷ Z ≫ f) ≫ g := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Cancelling isomorphisms on both sides. -/
private theorem cancel_conj {M : Type*} [Category M] [MonoidalCategory M] {E₀ A Y Z D : M}
    (u : E₀ ⊗ Z ≅ A) {E : Y ⊗ Z ⟶ 𝟙_ M} (i : 𝟙_ M ≅ D) {s t : E₀ ⟶ Y}
    (h : u.inv ≫ s ▷ Z ≫ E ≫ i.hom = u.inv ≫ t ▷ Z ≫ E ≫ i.hom) :
    s ▷ Z ≫ E = t ▷ Z ≫ E := by
  rwa [Iso.cancel_iso_inv_left, ← Category.assoc, ← Category.assoc, Iso.cancel_iso_hom_right] at h

/-- Precomposing inside a transpose. -/
private theorem whisker_comp_congr {M : Type*} [Category M] [MonoidalCategory M] {E₀ Y Z : M}
    {E : Y ⊗ Z ⟶ 𝟙_ M} (f : 𝟙_ M ⟶ E₀) {s t : E₀ ⟶ Y} (h : s ▷ Z ≫ E = t ▷ Z ≫ E) :
    (f ≫ s) ▷ Z ≫ E = (f ≫ t) ▷ Z ≫ E := by
  simp [h]

/-- The triangle of an elbow ending in an evaluation, through that of the evaluation. -/
private theorem line_factor {M : Type*} [Category M] [MonoidalCategory M]
    {E₀ X Y Z Pn Tn O : M} (i : 𝟙_ M ≅ E₀) (u : E₀ ⊗ Z ≅ Z) {tx : 𝟙_ M ⟶ X} {ty : 𝟙_ M ⟶ Y}
    {iP : X ⊗ Y ≅ Pn} {sP : E₀ ⟶ Pn}
    (e : i.inv ≫ ((λ_ (𝟙_ M)).inv ≫ (tx ⊗ₘ ty)) ≫ iP.hom = sP)
    {E : Y ⊗ Z ⟶ 𝟙_ M} {l : Z ⟶ E₀}
    (hl : l = (u.symm ≪≫ whiskerRightIso i.symm Z ≪≫ λ_ Z).hom ≫
      ((λ_ Z).inv ≫ ty ▷ Z ≫ E) ≫ i.hom)
    {iT : Pn ⊗ Z ⟶ Tn} {r : Tn ⟶ O} {q : X ⊗ 𝟙_ M ⟶ O}
    (hR : iP.hom ▷ Z ≫ iT ≫ r = (α_ X Y Z).hom ≫ X ◁ E ≫ q) {L : Z ⟶ O}
    (h : L = u.inv ≫ sP ▷ Z ≫ iT ≫ r) :
    L = l ≫ i.inv ≫ (λ_ (𝟙_ M)).inv ≫ tx ▷ 𝟙_ M ≫ q := by
  subst e hl h
  have h' := line_assoc tx ty E q
  simp only [Category.assoc] at h' ⊢
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, hR, Iso.hom_inv_id_assoc,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc] at h'
  rw [← cancel_epi (λ_ Z).hom, Iso.hom_inv_id_assoc] at h'
  simp only [h', Iso.hom_inv_id_assoc]

variable (hU)
variable {y m : LabelBicat hC oneLabel} {fy : U oneLabel ⟶ y}
  [ExactPairing (underObj hU fz) (underObj hU fy)]
  (wy : TensorObj hC y z m) (ev : m ⟶ U oneLabel)
  (ε : (sideBend (unitTensor hU) wy ev fz).obj fy ⟶ 𝟙 (U oneLabel))
  (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), fz) ≅ fz)
  (i : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
  (hε : (tensorIso hU wy fy fz).hom ≫
      BicatCoslice.homMk (X := (⟨m, _⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε =
    ε_ (underObj hU fz) (underObj hU fy) ≫ i.hom)

include hε in
/-- The triangle of a bent boundary with a cell of the evaluation, as an arrow of the monoidal
category. -/
theorem underHom_bendBefore_evaluation {v : U oneLabel ⟶ y} (η : v ⟶ fy) :
    underHom hU ((TensorObj.bendBefore uz wy ev).obj v)
        (((sideBendIso (unitTensor hU) wy ev split).app v).inv ≫
          (sideBend (unitTensor hU) wy ev fz).map η ≫ ε) =
      (besideUnitIso uz split).inv ≫
        underHom hU v ((Bicategory.leftUnitor v).hom ≫ η) ▷ underObj hU fz ≫
        ε_ (underObj hU fz) (underObj hU fy) ≫ i.hom := by
  refine (homMk_bendBefore_eq uz wy ev split η ε).trans ?_
  refine congrArg ((besideUnitIso uz split).inv ≫ ·) ?_
  refine Eq.trans (congrArg (_ ≫ ·) hε) ?_
  rfl

/-- The value on identities: the triangle of the value of the evaluation. -/
abbrev evaluationLine :
    underObj hU fz ⟶ underObj hU (𝟙 (U oneLabel)) :=
  underHom hU ((TensorObj.bendBefore uz wy ev).obj fy)
    (((sideBendIso (unitTensor hU) wy ev split).app fy).inv ≫ ε)

include hε in
/-- The triangle of the evaluation through the tight arrow into the boundary. -/
theorem evaluationLine_eq' :
    evaluationLine hU uz wy ev ε split =
      (besideUnitIso uz split).inv ≫
        underHom hU fy (Bicategory.leftUnitor fy).hom ▷ underObj hU fz ≫
        ε_ (underObj hU fz) (underObj hU fy) ≫ i.hom := by
  have h := underHom_bendBefore_evaluation hU uz wy ev ε split i hε (𝟙 fy)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

include hε in
/-- The triangle of the evaluation is the tight arrow into the boundary beside the object,
followed by the evaluation, up to isomorphisms. -/
theorem evaluationLine_eq :
    evaluationLine hU uz wy ev ε split =
      ((besideUnitIso uz split).symm ≪≫ whiskerRightIso i.symm (underObj hU fz) ≪≫
          λ_ (underObj hU fz)).hom ≫
        ((λ_ (underObj hU fz)).inv ≫
          (i.hom ≫ underHom hU fy (Bicategory.leftUnitor fy).hom) ▷ underObj hU fz ≫
            ε_ (underObj hU fz) (underObj hU fy)) ≫ i.hom := by
  refine (evaluationLine_eq' hU uz wy ev ε split i hε).trans ?_
  exact line_conj' i (besideUnitIso uz split) _ _

include hε in
/-- **The bent dual boundary is left adjoint to the boundary**, with the value of the evaluation
as counit. -/
theorem exists_adjunction_bendBefore [(TensorObj.bendBefore uz wy ev).Full] :
    ∃ adj : Bicategory.Adjunction ((TensorObj.bendBefore uz wy ev).obj fy) fz,
      adj.counit = ((sideBendIso (unitTensor hU) wy ev split).app fy).inv ≫ ε := by
  obtain ⟨tz, hz⟩ := BicatCoslice.exists_tight_of_isInvertible
    (UnderUnits.isInvertible_hom_unitObj hU) (underObj hU fz)
  have hy : BicatCoslice.IsTight (i.hom ≫ underHom hU fy (Bicategory.leftUnitor fy).hom) :=
    ((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_hom).isTight).comp
      ⟨_, _, rfl, inferInstance⟩
  refine UnderUnits.exists_adjunction_evaluation (Z := underObj hU fz) hz hy _ i
    (evaluationLine_eq hU uz wy ev ε split i hε).symm fun η hη ↦ ?_
  let B := TensorObj.bendBefore uz wy ev
  let ν := sideBendIso (unitTensor hU) wy ev split
  let η₀ := B.preimage η
  have hη₀ : B.map η₀ = η := B.map_preimage _
  have hν : (ν.app fy).inv ≫ (sideBend (unitTensor hU) wy ev fz).map η₀ =
      Bicategory.whiskerLeft fz (B.map η₀) ≫ (ν.app fy).inv := by
    refine (ν.inv.naturality η₀).symm.trans (congrArg (· ≫ _) ?_)
    simp [Bicategory.compose, B]
  have hcell : (ν.app fy).inv ≫ (sideBend (unitTensor hU) wy ev fz).map η₀ ≫ ε =
      (ν.app fy).inv ≫ ε :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) hν).trans
      ((Category.assoc _ _ _).trans (hη₀.symm ▸ hη)))
  have h₁ := (underHom_bendBefore_evaluation hU uz wy ev ε split i hε η₀).symm.trans
    ((congrArg (underHom hU _) hcell).trans (evaluationLine_eq' hU uz wy ev ε split i hε))
  have h₂ := cancel_conj (besideUnitIso uz split) i h₁
  have h₃ := (cancel_epi i.hom).1 (UnderUnits.whiskerRight_evaluation_injective
    (M := gammaLevel (UnderUnits.diagram hU) 1) (Z := underObj hU fz) (Y := underObj hU fy)
    (s := i.hom ≫ _) (t := i.hom ≫ _) (whisker_comp_congr i.hom h₂))
  obtain ⟨θ', hθ'⟩ := BicatCoslice.homMk_eq_iff.1 h₃
  have e : θ'.hom = η₀ := by
    simpa using congrArg ((Bicategory.leftUnitor fy).inv ≫ ·) hθ'
  have : IsIso η₀ := e ▸ θ'.isIso_hom
  exact hη₀ ▸ inferInstanceAs (IsIso (B.map η₀))

include hε in
/-- The triangle of an evaluation is universal after every tight arrow. -/
theorem isUniversal_evaluationLine [(TensorObj.bendBefore uz wy ev).Full]
    {W : gammaLevel (UnderUnits.diagram hU) 1} {t : underObj hU (𝟙 (U oneLabel)) ⟶ W}
    (ht : BicatCoslice.IsTight t) :
    BicatCoslice.IsUniversal (evaluationLine hU uz wy ev ε split ≫ t) := by
  obtain ⟨adj, hadj⟩ := exists_adjunction_bendBefore hU uz wy ev ε split i hε
  exact BicatCoslice.isUniversal_comp_tight (X := (⟨z, fz⟩ : BicatCoslice (U oneLabel))) adj
    (by rw [hadj]; rfl) ht

variable {x P T : LabelBicat hC oneLabel} {fx : U oneLabel ⟶ x} {fP : U oneLabel ⟶ P}
  (wP : TensorObj hC P z T) (R : T ⟶ o) (α : (sideBend (unitTensor hU) wP R fz).obj fP ⟶ fo)
  {tx : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ⟶ underObj hU fx}
  (iP : underObj hU fx ⊗ underObj hU fy ≅ underObj hU fP)
  {q : underObj hU fx ⊗ 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ⟶ underObj hU fo}
  (hR : iP.hom ▷ underObj hU fz ≫ (tensorIso hU wP fP fz).hom ≫ underHom hU R α =
    (α_ (underObj hU fx) (underObj hU fy) (underObj hU fz)).hom ≫
      underObj hU fx ◁ ε_ (underObj hU fz) (underObj hU fy) ≫ q)

include hε hR in
/-- **The triangle of an elbow ending in an evaluation is universal.** -/
theorem isUniversal_bendBefore [(TensorObj.bendBefore uz wy ev).Full]
    (htx : BicatCoslice.IsTight tx) (hq : BicatCoslice.IsTight q) :
    BicatCoslice.IsUniversal (underHom hU ((TensorObj.bendBefore uz wP R).obj fP)
      (((sideBendIso (unitTensor hU) wP R split).app fP).inv ≫ α)) := by
  have h := homMk_bendBefore_eq uz wP R split (𝟙 fP) α
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  have hy : BicatCoslice.IsTight (i.hom ≫ underHom hU fy (Bicategory.leftUnitor fy).hom) :=
    ((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_hom).isTight).comp
      ⟨_, _, rfl, inferInstance⟩
  have hl : BicatCoslice.IsTight (λ_ (𝟙_ (gammaLevel (UnderUnits.diagram hU) 1))).inv :=
    (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ (Iso.isIso_inv _)).isTight
  have hP : BicatCoslice.IsTight (i.inv ≫
      ((λ_ (𝟙_ (gammaLevel (UnderUnits.diagram hU) 1))).inv ≫
        MonoidalCategoryStruct.tensorHom (C := gammaLevel (UnderUnits.diagram hU) 1) tx
          (i.hom ≫ underHom hU fy (Bicategory.leftUnitor fy).hom)) ≫ iP.hom) :=
    ((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_inv).isTight).comp
      ((hl.comp (UnderUnits.isTight_tensor hU htx hy)).comp
        (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ iP.isIso_hom).isTight)
  have hP' : BicatCoslice.IsTight (underHom hU fP (Bicategory.leftUnitor fP).hom) :=
    ⟨_, _, rfl, inferInstance⟩
  have e := BicatCoslice.tight_eq_of_isInvertible
    (X := (⟨U oneLabel, 𝟙 _⟩ : BicatCoslice (U oneLabel))) (isInvertible_id _) hP hP'
  have ht : BicatCoslice.IsTight (i.inv ≫ (λ_ (𝟙_ (gammaLevel (UnderUnits.diagram hU) 1))).inv ≫
      tx ▷ 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≫ q) :=
    ((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_inv).isTight).comp
      (hl.comp ((UnderUnits.isTight_tensor hU htx (BicatCoslice.isTight_id _)).comp hq))
  exact (congrArg BicatCoslice.IsUniversal
    (line_factor i (besideUnitIso uz split) e (evaluationLine_eq hU uz wy ev ε split i hε) hR
      h)).mpr
      (isUniversal_evaluationLine hU uz wy ev ε split i hε ht)

end Evaluation

end FusionFieldTheory.Extension
