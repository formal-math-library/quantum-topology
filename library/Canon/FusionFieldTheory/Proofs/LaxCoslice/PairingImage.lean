/-
Exact pairings under the units from one zigzag, and images of circles.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeBoundary
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TargetCoslice
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorBridge
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorReading
import Canon.Lemmas.FusionFieldTheory.Boundary.ZigzagPairing
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap

/-!
# Exact pairings under the units from one zigzag

Let an elbow bend a boundary `v` of `y` to a left adjoint of a boundary `u` of `x`, by fully
faithful bendings. Closing cells of `v` beside `u` with the counit is then bijective, so a zigzag
at `(x, u)` whose evaluation ends in the elbow is one of an exact pairing as soon as left inverses
among endomorphisms of `(y, v)` are right inverses. An exact pairing of an object which a map of
targets carries to one isomorphic to `(x, u)` then has halves of its circle carried by strong
arrows to the two squares of the coevaluation and of the evaluation.

## Main results

* `FusionFieldTheory.UnderUnits.bijective_closeBeside`: closing with the counit is bijective.
* `FusionFieldTheory.UnderUnits.exists_exactPairing_of_zigzag`: **the exact pairing.**
* `FusionFieldTheory.UnderUnits.exists_strong_squares`: **the image of a circle.**
-/

universe u

open CategoryTheory MonoidalCategory HigherCat CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension (underObj underHom sideBend sideBendIso)
open FusionFieldTheory.BicatCoslice (adjustHom homMk)
open scoped Bicategory FusionFieldTheory.UnderUnits

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  {hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'}
  {x y m : LabelBicat hC oneLabel} {uz : TensorObj hC (U oneLabel) x x} (wq : TensorObj hC y x m)
  (ev : m ⟶ U oneLabel) {u : U oneLabel ⟶ x} {v : U oneLabel ⟶ y}

/-- An equation of composites, composed further. -/
private theorem comp_congr {D : Type*} [Category D] {A B B' E E' F : D} {f : A ⟶ B} {g : B ⟶ B'}
    {k : B' ⟶ E} {g' : A ⟶ E'} {k' : E' ⟶ E} (h : f ≫ g ≫ k = g' ≫ k') (z : E ⟶ F) :
    f ≫ g ≫ k ≫ z = g' ≫ k' ≫ z := by
  rw [reassoc_of% h]

/-- An endomorphism of the first object and a cell, beside the second and closed with a cell of
the elbow. -/
abbrev closeBeside (ε : (TensorObj.tensor (unitTensor hU) wq).obj (v, u) ≫ ev ⟶ 𝟙 (U oneLabel))
    {g : y ⟶ y} (a : v ≫ g ⟶ v) :
    (TensorObj.tensor (unitTensor hU) wq).obj (v, u) ≫
        (TensorObj.tensor wq wq).obj (g, 𝟙 x) ≫ ev ⟶ 𝟙 (U oneLabel) :=
  (Bicategory.associator _ _ _).inv ≫
    ((TensorObj.interchangeApp (unitTensor hU) wq wq v u g (𝟙 x)).hom ≫
      (TensorObj.tensor (unitTensor hU) wq).map
        (Prod.mkHom a (Bicategory.rightUnitor u).hom : (v ≫ g, u ≫ 𝟙 x) ⟶ (v, u))) ▷ ev ≫ ε

variable (ε : (TensorObj.tensor (unitTensor hU) wq).obj (v, u) ≫ ev ⟶ 𝟙 (U oneLabel))

/-- Closing is natural in the endomorphism. -/
theorem closeBeside_whiskerLeft {g g' : y ⟶ y} (η : g ⟶ g') (a : v ≫ g' ⟶ v) :
    closeBeside wq ev ε (Bicategory.whiskerLeft v η ≫ a) =
      Bicategory.whiskerLeft ((TensorObj.tensor (unitTensor hU) wq).obj (v, u))
          ((TensorObj.bendBefore wq wq ev).map η) ≫ closeBeside wq ev ε a := by
  have h := BicatCoslice.whiskerLeft_tensor_interchangeApp (unitTensor hU) wq wq (f₁ := v)
    (f₂ := u) η (𝟙 (𝟙 x))
  have e : (TensorObj.bendBefore wq wq ev).map η =
      (TensorObj.tensor wq wq).map (Prod.mkHom η (𝟙 (𝟙 x))) ▷ ev := by
    change Bicategory.whiskerRight ((TensorObj.tensor wq wq).map (Prod.mkHom η (𝟙 (𝟙 x)))) ev ≫
      Bicategory.whiskerLeft _ (𝟙 ev) = _
    simp
  have hm : (TensorObj.tensor (unitTensor hU) wq).map
        (Prod.mkHom (Bicategory.whiskerLeft v η ≫ a) (Bicategory.rightUnitor u).hom) =
      (TensorObj.tensor (unitTensor hU) wq).map
          (Prod.mkHom (Bicategory.whiskerLeft v η) (Bicategory.whiskerLeft u (𝟙 (𝟙 x)))) ≫
        (TensorObj.tensor (unitTensor hU) wq).map
          (Prod.mkHom a (Bicategory.rightUnitor u).hom) := by
    rw [← Functor.map_comp]
    congr 1
    simp
  rw [closeBeside, closeBeside, e, hm,
    ← Category.assoc (TensorObj.interchangeApp _ _ _ _ _ _ _).hom,
    ← h]
  simp only [Category.assoc, Bicategory.comp_whiskerRight]
  rw [Bicategory.whisker_assoc]
  simp
  rfl

/-- An identification of the closed cells, read back along the endomorphism. -/
theorem closeBeside_inv {g g' : y ⟶ y} (η : g ≅ g') (a : v ≫ g ⟶ v) (a' : v ≫ g' ⟶ v)
    (h : Bicategory.whiskerLeft ((TensorObj.tensor (unitTensor hU) wq).obj (v, u))
          ((TensorObj.bendBefore wq wq ev).map η.hom) ≫ closeBeside wq ev ε a' =
        closeBeside wq ev ε a) :
    closeBeside wq ev ε (Bicategory.whiskerLeft v η.inv ≫ a) = closeBeside wq ev ε a' := by
  refine (closeBeside_whiskerLeft wq ev ε η.inv a).trans ((congrArg (_ ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))))
  exact (Bicategory.whiskerLeft_comp _ _ _).symm.trans ((congrArg (Bicategory.whiskerLeft _)
    (((TensorObj.bendBefore wq wq ev).map_comp η.inv η.hom).symm.trans
      ((congrArg _ η.inv_hom_id).trans ((TensorObj.bendBefore wq wq ev).map_id g')))).trans
        (Bicategory.whiskerLeft_id _ _))

/-- Closing an identity with a cell of the first boundary. -/
theorem closeBeside_adjust (φ : v ⟶ v) :
    closeBeside wq ev ε ((Bicategory.rightUnitor v).hom ≫ φ) =
      ((Bicategory.associator _ _ _).inv ≫
        Bicategory.whiskerRight
          ((TensorObj.interchangeApp (unitTensor hU) wq wq v u (𝟙 y) (𝟙 x)).hom ≫
          (TensorObj.tensor (unitTensor hU) wq).map
            (Prod.mkHom (Bicategory.rightUnitor v).hom (Bicategory.rightUnitor u).hom :
              (v ≫ 𝟙 y, u ≫ 𝟙 x) ⟶ (v, u))) ev) ≫
        Bicategory.whiskerRight
          ((TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u))) ev ≫ ε := by
  have hm : (TensorObj.tensor (unitTensor hU) wq).map
        (Prod.mkHom ((Bicategory.rightUnitor v).hom ≫ φ) (Bicategory.rightUnitor u).hom) =
      (TensorObj.tensor (unitTensor hU) wq).map
          (Prod.mkHom (Bicategory.rightUnitor v).hom (Bicategory.rightUnitor u).hom) ≫
        (TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u)) := by
    rw [← Functor.map_comp]
    congr 1
    simp
  rw [closeBeside, hm]
  simp only [Category.assoc, Bicategory.comp_whiskerRight]

/-- An endomorphism beside the second object, in the monoidal category. -/
theorem whiskerRight_comp_tensorIso (g : y ⟶ y) (a : v ≫ g ⟶ v) :
    underHom hU g a ▷ underObj hU u ≫ (tensorIso hU wq v u).hom ≫
        underHom hU ev ε =
      (tensorIso hU wq v u).hom ≫ underHom hU ((TensorObj.tensor wq wq).obj (g, 𝟙 x) ≫ ev)
        (closeBeside wq ev ε a) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ underHom hU ev ε)
    (tensor_map_comp_tensorIso hU wq wq v u v u g (𝟙 x) a (Bicategory.rightUnitor u).hom)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact BicatCoslice.homMk_comp _ _ _ _

/-- The identities beside one another are the cell between their boundaries. -/
theorem homMk_interchange_adjust (φ : v ⟶ v) :
    (homMk (X := (⟨m, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩ :
          BicatCoslice (U oneLabel))) (Y := ⟨m, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩)
        ((TensorObj.tensor wq wq).obj (𝟙 y, 𝟙 x))
        ((TensorObj.interchangeApp (unitTensor hU) wq wq v u (𝟙 y) (𝟙 x)).hom ≫
          (TensorObj.tensor (unitTensor hU) wq).map
            (Prod.mkHom ((Bicategory.rightUnitor v).hom ≫ φ)
              (Bicategory.rightUnitor u).hom : (v ≫ 𝟙 y, u ≫ 𝟙 x) ⟶ (v, u)))) =
      adjustHom ((TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u))) := by
  have h := tensor_map_comp_tensorIso hU wq wq v u v u (𝟙 y) (𝟙 x)
    (Bicategory.rightUnitor v).hom (Bicategory.rightUnitor u).hom
  rw [← BicatCoslice.id_eq_homMk, ← BicatCoslice.id_eq_homMk] at h
  have h₀ := (Iso.cancel_iso_hom_left (tensorIso hU wq v u) _ _).1
    (((Category.comp_id _).trans (Category.id_comp _).symm).trans
      ((congrArg (· ≫ _) ((segalDiagram hU).tensorFunctor.map_id _).symm).trans h))
  refine Eq.trans ?_ ((congrArg (· ≫ adjustHom _) h₀.symm).trans (Category.id_comp _))
  rw [BicatCoslice.homMk_comp_adjustHom, Category.assoc, ← Functor.map_comp]
  congr 2
  simp

/-- A cell of the first boundary beside the second object, in the monoidal category. -/
theorem adjustHom_whiskerRight_comp (φ : v ⟶ v) :
    underHom hU (𝟙 y) ((Bicategory.rightUnitor v).hom ≫ φ) ▷ underObj hU u ≫
        (tensorIso hU wq v u).hom ≫
        underHom hU ev ε =
      (tensorIso hU wq v u).hom ≫ underHom hU ev
        ((TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u)) ▷ ev ≫ ε) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ underHom hU ev ε)
    (tensor_map_comp_tensorIso hU wq wq v u v u (𝟙 y) (𝟙 x)
      ((Bicategory.rightUnitor v).hom ≫ φ) (Bicategory.rightUnitor u).hom)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  rw [homMk_interchange_adjust]
  exact BicatCoslice.adjustHom_comp_homMk _ _ _

section Zigzag

variable (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), u) ≅ u)
  (adj : Bicategory.Adjunction ((TensorObj.bendBefore uz wq ev).obj v) u)

/-- The counit, as a cell of the elbow at the two boundaries. -/
abbrev counitSquare :
    (TensorObj.tensor (unitTensor hU) wq).obj (v, u) ≫ ev ⟶ 𝟙 (U oneLabel) :=
  (sideBendIso (unitTensor hU) wq ev split).hom.app v ≫ adj.counit

variable [(TensorObj.bendBefore uz wq ev).Full] [(TensorObj.bendBefore uz wq ev).Faithful]

/-- **Closing cells beside the boundary with the counit is bijective.** -/
theorem bijective_closeBeside :
    Function.Bijective fun φ : v ⟶ v =>
      (TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u)) ▷ ev ≫
        counitSquare wq ev split adj := by
  have huniv : Function.Bijective fun η : (TensorObj.bendBefore uz wq ev).obj v ⟶
      (TensorObj.bendBefore uz wq ev).obj v =>
      Bicategory.whiskerLeft u η ≫ ((sideBendIso (unitTensor hU) wq ev split).app v).inv ≫
        counitSquare wq ev split adj := by
    convert (Bicategory.Adjunction.homEquiv₁ adj (g := (TensorObj.bendBefore uz wq ev).obj v)
      (h := 𝟙 _)).bijective.comp ((Iso.homToEquiv
        (Bicategory.rightUnitor ((TensorObj.bendBefore uz wq ev).obj v)).symm).bijective) using 1
    funext η
    refine Eq.trans ?_ (Bicategory.Adjunction.homEquiv₁_apply adj _).symm
    refine Eq.trans (congrArg (Bicategory.whiskerLeft u η ≫ ·)
      (((sideBendIso (unitTensor hU) wq ev split).app v).inv_hom_id_assoc adj.counit)) ?_
    simp
  have h := Extension.bijective_sideBend_comp (unitTensor hU) wq ev split _ huniv
  have e : ∀ φ : v ⟶ v, (sideBend (unitTensor hU) wq ev u).map φ ≫
      counitSquare wq ev split adj =
        (TensorObj.tensor (unitTensor hU) wq).map (Prod.mkHom φ (𝟙 u)) ▷ ev ≫
          counitSquare wq ev split adj := fun φ => by
    refine congrArg (· ≫ counitSquare wq ev split adj) ?_
    change Bicategory.whiskerRight _ ev ≫ Bicategory.whiskerLeft _ (𝟙 ev) = _
    simp
    rfl
  exact ⟨fun φ ψ hφ => h.1 (((e φ).trans hφ).trans (e ψ).symm),
    fun t => (h.2 t).imp fun φ hφ => (e φ).symm.trans hφ⟩

variable [(TensorObj.bendBefore wq wq ev).Full] [(TensorObj.bendBefore wq wq ev).Faithful]

/-- **The counit square determines endomorphisms of the partner.** -/
theorem eq_id_of_whiskerRight_eq (f : underObj hU v ⟶ underObj hU v)
    (h : f ▷ underObj hU u ≫ (tensorIso hU wq v u).hom ≫
        underHom hU ev (counitSquare wq ev split adj) =
      (tensorIso hU wq v u).hom ≫ underHom hU ev (counitSquare wq ev split adj)) :
    f = 𝟙 _ := by
  let ε₀ := counitSquare wq ev split adj
  obtain ⟨g, a, rfl⟩ := BicatCoslice.exists_homMk f
  change y ⟶ y at g
  change v ≫ g ⟶ v at a
  have h₁ := whiskerRight_comp_tensorIso wq ev ε₀ (𝟙 y) (Bicategory.rightUnitor v).hom
  rw [show underHom hU (𝟙 y) (Bicategory.rightUnitor v).hom = 𝟙 (underObj hU v) from
      (BicatCoslice.id_eq_homMk _).symm, MonoidalCategory.id_whiskerRight, Category.id_comp] at h₁
  have h₂ := (Iso.cancel_iso_hom_left (tensorIso hU wq v u) _ _).1
    (((whiskerRight_comp_tensorIso wq ev ε₀ g a).symm.trans h).trans h₁)
  obtain ⟨θ, hθ⟩ := BicatCoslice.homMk_eq_iff.1 h₂
  obtain ⟨η, hη'⟩ : ∃ η : g ≅ 𝟙 y, (TensorObj.bendBefore wq wq ev).map η.hom = θ.hom :=
    ⟨(TensorObj.bendBefore wq wq ev).preimageIso θ,
      (TensorObj.bendBefore wq wq ev).map_preimage θ.hom⟩
  let φ : v ⟶ v := (Bicategory.rightUnitor v).inv ≫ Bicategory.whiskerLeft v η.inv ≫ a
  have hf : homMk (X := (⟨y, v⟩ : BicatCoslice (U oneLabel))) (Y := ⟨y, v⟩) g a =
      homMk (𝟙 y) ((Bicategory.rightUnitor v).hom ≫ φ) := BicatCoslice.homMk_eq η (by simp [φ])
  suffices φ = 𝟙 v by
    refine hf.trans ((congrArg (homMk _) ?_).trans (BicatCoslice.id_eq_homMk _).symm)
    rw [this, Category.comp_id]
  refine (bijective_closeBeside wq ev split adj).1 ?_
  have key := closeBeside_inv wq ev ε₀ η a (Bicategory.rightUnitor v).hom
    ((congrArg (fun t => Bicategory.whiskerLeft _ t ≫ _) hη').trans hθ)
  have split' := closeBeside_adjust wq ev ε₀
  have h₀ := split' (𝟙 v)
  rw [Category.comp_id] at h₀
  rw [show Bicategory.whiskerLeft v η.inv ≫ a = (Bicategory.rightUnitor v).hom ≫ φ by
    simp [φ], split' φ, h₀] at key
  exact (Iso.cancel_iso_hom_left
    ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso
      (TensorObj.interchangeApp (unitTensor hU) wq wq v u (𝟙 y) (𝟙 x) ≪≫
        (TensorObj.tensor (unitTensor hU) wq).mapIso
          (Iso.prod (Bicategory.rightUnitor v) (Bicategory.rightUnitor u))) ev) _ _).1 key

include split adj in
/-- **An exact pairing from one zigzag.** -/
theorem exists_exactPairing_of_zigzag
    (hsymm : ∀ s r : underObj hU v ⟶ underObj hU v,
      (∃ (g : y ⟶ y) (a : v ≫ g ⟶ v), Nonempty (g ≅ 𝟙 y) ∧ s = underHom hU g a) →
        s ≫ r = 𝟙 _ → r ≫ s = 𝟙 _)
    (υ : 𝟙_ (gammaLevel (diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
    (c : 𝟙_ (gammaLevel (diagram hU) 1) ⟶ underObj hU v ⊗ underObj hU u)
    (h : underObj hU u ◁ c ≫ (MonoidalCategory.associator _ _ _).inv ≫
        (((segalDiagram hU).braidIso (underObj hU u) (underObj hU v)).hom ≫
          (tensorIso hU wq v u).hom ≫ underHom hU ev ε ≫ υ.inv) ▷ underObj hU u =
      (ρ_ (underObj hU u)).hom ≫ (λ_ (underObj hU u)).inv) :
    ∃ p : ExactPairing (underObj hU v) (underObj hU u), p.coevaluation' = c ∧
      p.evaluation' = ((segalDiagram hU).braidIso (underObj hU u) (underObj hU v)).hom ≫
        (tensorIso hU wq v u).hom ≫ underHom hU ev ε ≫ υ.inv := by
  let := (segalDiagram hU).symmetricCategory
  change underObj hU u ◁ c ≫ _ ≫ ((β_ (underObj hU u) (underObj hU v)).hom ≫ _) ▷ _ = _ at h
  change ∃ p : ExactPairing _ _, _ ∧ _ = (β_ (underObj hU u) (underObj hU v)).hom ≫ _
  let ε₀ := counitSquare wq ev split adj
  obtain ⟨χ, hχ⟩ := (bijective_closeBeside wq ev split adj).2 ε
  let e₀ : underObj hU u ⊗ underObj hU v ⟶ 𝟙_ (gammaLevel (diagram hU) 1) :=
    (β_ (underObj hU u) (underObj hU v)).hom ≫
      (tensorIso hU wq v u).hom ≫ underHom hU ev ε₀ ≫ υ.inv
  let F : underObj hU v ⟶ underObj hU v := underHom hU (𝟙 y) ((Bicategory.rightUnitor v).hom ≫ χ)
  have he : underObj hU u ◁ F ≫ e₀ = (β_ (underObj hU u) (underObj hU v)).hom ≫
      (tensorIso hU wq v u).hom ≫ underHom hU ev ε ≫ υ.inv := by
    simp only [e₀]
    rw [BraidedCategory.braiding_naturality_right_assoc]
    refine congrArg (_ ≫ ·) ?_
    exact comp_congr ((adjustHom_whiskerRight_comp wq ev ε₀ χ).trans
      (congrArg (fun t => _ ≫ underHom hU ev t) hχ)) υ.inv
  rw [← he] at h
  have hinj : ∀ f : underObj hU v ⟶ underObj hU v,
      underObj hU u ◁ f ≫ e₀ = e₀ → f = 𝟙 _ := fun f hf => by
    simp only [e₀] at hf
    rw [BraidedCategory.braiding_naturality_right_assoc, cancel_epi] at hf
    refine eq_id_of_whiskerRight_eq wq ev split adj f ?_
    exact (cancel_mono υ.inv).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Category.assoc _ _ _)).trans (hf.trans (Category.assoc _ _ _).symm)))
  have hinv : ∀ r : underObj hU v ⟶ underObj hU v, r ≫ F = 𝟙 _ → F ≫ r = 𝟙 _ := fun r hr => by
    obtain ⟨g, a, rfl⟩ := BicatCoslice.exists_homMk r
    refine hsymm _ F ⟨g, a, ?_, rfl⟩ hr
    have hr' := ((BicatCoslice.homMk_comp _ _ _ _).symm.trans hr).trans
      (BicatCoslice.id_eq_homMk _)
    obtain ⟨θ, -⟩ := BicatCoslice.homMk_eq_iff.1 hr'
    exact ⟨(Bicategory.rightUnitor g).symm ≪≫ θ⟩
  obtain ⟨p, hp, hp'⟩ := Boundary.exists_exactPairing_of_factor c e₀ F h hinj hinv
  exact ⟨p, hp, hp'.trans he⟩

end Zigzag

variable {C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC₀ : IsSymmetricMonoidalComplete C₀}
  {U₀ : ∀ m : SegalGamma, LabelBicat hC₀ m}
  {hU₀ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC₀ g).obj (U₀ m) = U₀ m'}
  (F : C₀ ⟶ C) (hF : ∀ k, (Extension.targetMap hC₀ hC F k).obj (U₀ k) = U k)

/-- **The image of a circle.** Let an exact pairing at `(x, u)` have as halves squares of a
coevaluation and of an evaluation. Triangles isomorphic to the halves of the circle of an exact
pairing whose object goes to one isomorphic to `(x, u)` are carried by a map of targets and
strong arrows to these squares. -/
theorem exists_strong_squares
    (q : ExactPairing (underObj hU v) (underObj hU u))
    (υ : 𝟙_ (gammaLevel (diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
    {c : U oneLabel ⟶ m} (β : c ⟶ (TensorObj.tensor (unitTensor hU) wq).obj (v, u))
    (hc : q.coevaluation' = υ.hom ≫
      underHom hU c ((Bicategory.leftUnitor c).hom ≫ β) ≫ (tensorIso hU wq v u).inv)
    (he : q.evaluation' = ((segalDiagram hU).braidIso (underObj hU u) (underObj hU v)).hom ≫
      (tensorIso hU wq v u).hom ≫ underHom hU ev ε ≫ υ.inv)
    {A B : gammaLevel (diagram hU₀) 1} (p : ExactPairing A B)
    (i : (SegalDiagram.levelFunctor (targetDiagram F hU₀ hU hF) 1).obj A ≅ underObj hU u)
    {G₀ G₁ G₂ : gammaLevel (diagram hU₀) 1} (r : G₀ ⟶ G₁) (s : G₁ ⟶ G₂) (a₀ : G₀ ≅ 𝟙_ _)
    (n : G₁ ≅ A ⊗ B) (a₁ : G₂ ≅ 𝟙_ _) (hr : r ≫ n.hom = a₀.hom ≫ p.coevaluation')
    (hs : s ≫ a₁.hom = n.hom ≫ ((segalDiagram hU₀).braidIso A B).hom ≫ p.evaluation') :
    ∃ (k₀ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) (hF oneLabel)).obj G₀ ⟶
        (⟨U oneLabel, 𝟙 (U oneLabel)⟩ : BicatCoslice (U oneLabel)))
      (k₁ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) (hF oneLabel)).obj G₁ ⟶
        (⟨m, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩ : BicatCoslice (U oneLabel)))
      (k₂ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) (hF oneLabel)).obj G₂ ⟶
        (⟨U oneLabel, 𝟙 (U oneLabel)⟩ : BicatCoslice (U oneLabel))),
      BicatCoslice.IsStrong k₀ ∧ BicatCoslice.IsStrong k₁ ∧ BicatCoslice.IsStrong k₂ ∧
        (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) (hF oneLabel)).map r ≫ k₁ =
          k₀ ≫ homMk (X := ⟨U oneLabel, 𝟙 (U oneLabel)⟩)
            (Y := ⟨m, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩) c
            ((Bicategory.leftUnitor c).hom ≫ β) ∧
        (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) (hF oneLabel)).map s ≫ k₂ =
          k₁ ≫ homMk (X := ⟨m, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩)
            (Y := ⟨U oneLabel, 𝟙 (U oneLabel)⟩) ev ε := by
  let := (segalDiagram hU₀).symmetricCategory
  let := (segalDiagram hU).symmetricCategory
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (targetDiagram F hU₀ hU hF) (segalDiagram hU₀)
    (segalDiagram hU)
  have := b
  obtain ⟨k₀, k₁, k₂, h₁, h₂⟩ := Boundary.exists_squares_of_map
    (SegalDiagram.levelFunctor (targetDiagram F hU₀ hU hF) 1) p q i (M := underObj hU _)
    (tensorIso hU wq v u) υ (underHom hU c ((Bicategory.leftUnitor c).hom ≫ β))
    (underHom hU ev ε) hc he r s a₀ n a₁ hr hs
  exact ⟨k₀.hom, k₁.hom, k₂.hom, @BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ k₀.isIso_hom,
    @BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ k₁.isIso_hom,
    @BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ k₂.isIso_hom, h₁, h₂⟩

end FusionFieldTheory.UnderUnits
