import Canon.AlgebraicGeometry.IndCoh.Functoriality
import Canon.AlgebraicGeometry.IndCoh.Hochschild
import Mathlib.AlgebraicGeometry.Morphisms.Proper

universe w w' v v₁ u u' u₁

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

structure BaseChangeIsomorphism {𝒞 : Type u} [Category.{v} 𝒞] (vert horiz : MorphismProperty 𝒞)
    (Φ : 𝒞 → Type u₁) [∀ c, Category.{v₁} (Φ c)]
    (push : ∀ {c d : 𝒞} (β : c ⟶ d), vert β → (Φ c ⥤ Φ d))
    (shriek : ∀ {c d : 𝒞} (α : c ⟶ d), horiz α → (Φ d ⥤ Φ c))
    (pushComp : ∀ {c d e : 𝒞} (β : c ⟶ d) (β' : d ⟶ e) (hβ : vert β) (hβ' : vert β')
      (h : vert (β ≫ β')), push (β ≫ β') h ≅ push β hβ ⋙ push β' hβ')
    (shriekComp : ∀ {c d e : 𝒞} (α : c ⟶ d) (α' : d ⟶ e) (hα : horiz α) (hα' : horiz α')
      (h : horiz (α ≫ α')), shriek (α ≫ α') h ≅ shriek α' hα' ⋙ shriek α hα) where
  iso {c₀₁ c₀₀ c₁₁ c₁₀ : 𝒞} {α₀ : c₀₁ ⟶ c₀₀} {β₁ : c₀₁ ⟶ c₁₁} {β₀ : c₀₀ ⟶ c₁₀}
    {α₁ : c₁₁ ⟶ c₁₀} (_sq : IsPullback α₀ β₁ β₀ α₁) (hα₀ : horiz α₀) (hα₁ : horiz α₁)
    (hβ₀ : vert β₀) (hβ₁ : vert β₁) : shriek α₀ hα₀ ⋙ push β₁ hβ₁ ≅ push β₀ hβ₀ ⋙ shriek α₁ hα₁
  iso_paste_horiz {X₁₁ X₁₂ X₁₃ X₂₁ X₂₂ X₂₃ : 𝒞} {h₁₁ : X₁₁ ⟶ X₁₂} {h₁₂ : X₁₂ ⟶ X₁₃}
    {h₂₁ : X₂₁ ⟶ X₂₂} {h₂₂ : X₂₂ ⟶ X₂₃} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₁₃ : X₁₃ ⟶ X₂₃}
    (s : IsPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsPullback h₁₂ v₁₂ v₁₃ h₂₂) (hh₁₁ : horiz h₁₁)
    (hh₁₂ : horiz h₁₂) (hh₂₁ : horiz h₂₁) (hh₂₂ : horiz h₂₂) (hh₁ : horiz (h₁₁ ≫ h₁₂))
    (hh₂ : horiz (h₂₁ ≫ h₂₂)) (hv₁₁ : vert v₁₁) (hv₁₂ : vert v₁₂) (hv₁₃ : vert v₁₃) :
    iso (s.paste_horiz t) hh₁ hh₂ hv₁₃ hv₁₁ =
      Functor.isoWhiskerRight (shriekComp h₁₁ h₁₂ hh₁₁ hh₁₂ hh₁) (push v₁₁ hv₁₁) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (shriek h₁₂ hh₁₂) (iso s hh₁₁ hh₂₁ hv₁₂ hv₁₁) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (iso t hh₁₂ hh₂₂ hv₁₃ hv₁₂) (shriek h₂₁ hh₂₁) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (push v₁₃ hv₁₃) (shriekComp h₂₁ h₂₂ hh₂₁ hh₂₂ hh₂).symm
  iso_paste_vert {X₁₁ X₁₂ X₂₁ X₂₂ X₃₁ X₃₂ : 𝒞} {h₁₁ : X₁₁ ⟶ X₁₂} {h₂₁ : X₂₁ ⟶ X₂₂}
    {h₃₁ : X₃₁ ⟶ X₃₂} {v₁₁ : X₁₁ ⟶ X₂₁} {v₁₂ : X₁₂ ⟶ X₂₂} {v₂₁ : X₂₁ ⟶ X₃₁} {v₂₂ : X₂₂ ⟶ X₃₂}
    (s : IsPullback h₁₁ v₁₁ v₁₂ h₂₁) (t : IsPullback h₂₁ v₂₁ v₂₂ h₃₁) (hh₁₁ : horiz h₁₁)
    (hh₂₁ : horiz h₂₁) (hh₃₁ : horiz h₃₁) (hv₁₁ : vert v₁₁) (hv₁₂ : vert v₁₂) (hv₂₁ : vert v₂₁)
    (hv₂₂ : vert v₂₂) (hv₁ : vert (v₁₁ ≫ v₂₁)) (hv₂ : vert (v₁₂ ≫ v₂₂)) :
    iso (s.paste_vert t) hh₁₁ hh₃₁ hv₂ hv₁ =
      Functor.isoWhiskerLeft (shriek h₁₁ hh₁₁) (pushComp v₁₁ v₂₁ hv₁₁ hv₂₁ hv₁) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (iso s hh₁₁ hh₂₁ hv₁₂ hv₁₁) (push v₂₁ hv₂₁) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (push v₁₂ hv₁₂) (iso t hh₂₁ hh₃₁ hv₂₂ hv₂₁) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pushComp v₁₂ v₂₂ hv₁₂ hv₂₂ hv₂).symm (shriek h₃₁ hh₃₁)

end CategoryTheory

namespace AlgebraicGeometry

def Scheme.Modules.baseChangeMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}} {gX : X₁ ⟶ X₂} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂} {gY : Y₁ ⟶ Y₂} (sq : CommSq gX f₁ f₂ gY) :
    Scheme.Modules.pushforward f₂ ⋙ Scheme.Modules.pullback gY ⟶
      Scheme.Modules.pullback gX ⋙ Scheme.Modules.pushforward f₁ :=
  (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f₂)
    (Scheme.Modules.pullbackPushforwardAdjunction f₁)
    (TwoSquare.mk _ _ _ _ ((Scheme.Modules.pullbackComp f₁ gY).hom ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom ≫
        (Scheme.Modules.pullbackComp gX f₂).inv))).natTrans

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

def boxTimes (Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Q.qcoh Y₁ ⊗ Q.qcoh Y₂ ⟶ Q.qcoh (Limits.prod Y₁ Y₂) :=
  (Q.pullbackPrestack Limits.prod.fst ⊗ₘ Q.pullbackPrestack Limits.prod.snd) ≫ Q.tensor _

def qcohShriekFunctor (D : AffineIndCoh.{w} AffineScheme.{u} V μ) :
    (AffineScheme.{u}ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ SSet.{u + 1} where
  obj Y := D.qcohShriek Y.unop
  map f := D.shriekPrestack f.unop
  map_id _ := by
    ext n : 3
    funext α
    exact Subtype.ext (NatTrans.ext (funext fun _ => rfl))
  map_comp _ _ := by
    ext n : 3
    funext α
    exact Subtype.ext (NatTrans.ext (funext fun _ => rfl))

def qcohStarIndCohShriekSchAft (D : AffineIndCoh.{w} AffineScheme.{u} V μ) (k : Type u)
    [Field k] : (SchAft k)ᵒᵖ ⥤ SSet.{u + 1} × SSet.{u + 1} :=
  (Q.qcohStarSchAft k).prod' ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _ ⋙
    Scheme.toPrestack).op ⋙ qcohShriekFunctor D)

variable {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {Q}

structure QCohCo.QCohAction {R : SSet.RightAdjointDiagram (Q.diagramQCat Y)}
    (Cc : Q.QCohCo Y R) {m : (Q.qcoh Y).MonoidalData} (_hm : m.tensor = Q.tensor Y) where
  act : m.LeftAction Cc.cat.carrier
  continuous_act (F : Q.qcoh Y _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (lift (SSet.const F) (𝟙 _) ≫ act.act)
  act_ins (i : Y.Elements) : ∃ H : SSet.Homotopy (Q.qcoh Y ◁ Cc.ins i ≫ act.act)
    (Q.restrict Y i ▷ _ ≫ (Q.monoidal i.1.unop).tensor ≫ Cc.ins i), H.ComponentwiseInvertible

/-- The functoriality of `QCoh_co` along `f : Y₁ ⟶ Y₂`, beside the direct image `f_*` that `P`
records: for schematic `f` the inverse image `f^*`, left adjoint to `f_*`, and for schematic `f`
that is proper and of finite Tor-dimension (`torFinite`) the exceptional inverse image `f^!`, right
adjoint to `f_*`.  For an open immersion `f^!` is `f^*`; for other maps it is not recorded here. -/
structure QCohCo.Functoriality (torFinite : MorphismProperty Scheme.{u})
    {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} {f : Y₁ ⟶ Y₂}
    {R : SSet.RightAdjointDiagram (Q.diagramQCat Y₂)}
    {C₁ : Q.QCohCo Y₁ (directImagesComap f R)} {C₂ : Q.QCohCo Y₂ R}
    (P : QCohCo.Pushforward f C₁ C₂) where
  pullback : Prestack.schematic ⊤ f → (C₂.cat.carrier ⟶ C₁.cat.carrier)
  adj (hf : Prestack.schematic ⊤ f) : Bicategory.Adjunction (ObjectProperty.homMk (pullback hf) :
    SheafCategories.dgQCat C₂.cat ⟶ SheafCategories.dgQCat C₁.cat) (ObjectProperty.homMk P.functor)
  shriek : Prestack.schematic (torFinite ⊓ @IsProper) f → (C₂.cat.carrier ⟶ C₁.cat.carrier)
  adj_shriek (hf : Prestack.schematic (torFinite ⊓ @IsProper) f) :
    Bicategory.Adjunction (ObjectProperty.homMk P.functor :
      SheafCategories.dgQCat C₁.cat ⟶ SheafCategories.dgQCat C₂.cat)
      (ObjectProperty.homMk (shriek hf))

variable [∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Q.qcoh Y).Quasicategory]

variable (Q) in
abbrev pullbackQ {Y' Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) :
    Q.qcohQCat Y ⟶ Q.qcohQCat Y' :=
  ObjectProperty.homMk (Q.pullbackPrestack f)

def Pushforward.baseChange {Y₁ Y₂ Y₁' Y₂' : AffineScheme.{u}ᵒᵖ ⥤ Type u} {f : Y₁ ⟶ Y₂}
    {f' : Y₁' ⟶ Y₂'} {g : Y₂' ⟶ Y₂} {g' : Y₁' ⟶ Y₁} (P : Q.Pushforward f) (P' : Q.Pushforward f')
    (w : g' ≫ f = f' ≫ g) : (ObjectProperty.homMk P.push : Q.qcohQCat Y₁ ⟶ Q.qcohQCat Y₂) ≫
      Q.pullbackQ g ⟶ Q.pullbackQ g' ≫ ObjectProperty.homMk P'.push :=
  Bicategory.mateEquiv P.adj P'.adj <| eqToHom <| show Q.pullbackQ g ≫ Q.pullbackQ f' =
      Q.pullbackQ f ≫ Q.pullbackQ g' from congrArg ObjectProperty.homMk (by
    have h₁ := Q.qcohFunctor.map_comp g.op f'.op
    have h₂ := Q.qcohFunctor.map_comp f.op g'.op
    rw [← op_comp] at h₁ h₂
    rw [w] at h₂
    exact h₁.symm.trans h₂)

end AffineQCoh

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  (S : SheafCategories.{w'} C V μ)

abbrev shriekQ {X Y : C} (f : X ⟶ Y) : S.indCohQCat (op Y) ⟶ S.indCohQCat (op X) :=
  ObjectProperty.homMk (S.shriek f.op)

structure IndCohDirectImage where
  push {X Y : C} (f : X ⟶ Y) : S.indCohQCat (op X) ⟶ S.indCohQCat (op Y)
  continuous_push {X Y : C} (f : X ⟶ Y) : SSet.IsContinuousExact.{w'} (push f).hom
  qcPush {X Y : C} (f : X ⟶ Y) : S.qcQCat (op X) ⟶ S.qcQCat (op Y)
  qcAdj {X Y : C} (f : X ⟶ Y) : Bicategory.Adjunction
    (ObjectProperty.homMk (S.pullback f.op) : S.qcQCat (op Y) ⟶ S.qcQCat (op X)) (qcPush f)
  psiPush {X Y : C} (f : X ⟶ Y) : @Iso (S.indCohQCat (op X) ⟶ S.qcQCat (op Y))
    (Bicategory.homCategory (B := SSet.QCat.{u'}) _ _)
    (push f ≫ ObjectProperty.homMk (S.psi (op Y)))
    (ObjectProperty.homMk (S.psi (op X)) ≫ qcPush f)
  pushId (X : C) : @Iso (S.indCohQCat (op X) ⟶ S.indCohQCat (op X))
    (Bicategory.homCategory (B := SSet.QCat.{u'}) _ _) (push (𝟙 X)) (𝟙 _)
  pushComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : @Iso (S.indCohQCat (op X) ⟶ S.indCohQCat (op Z))
    (Bicategory.homCategory (B := SSet.QCat.{u'}) _ _) (push (f ≫ g)) (push f ≫ push g)

variable {S}

local instance homCategoryQCat (a b : SSet.QCat.{u'}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

def IndCohDirectImage.properBaseChange (D : S.IndCohDirectImage) {X₁ X₂ Y₁ Y₂ : C} {gX : X₁ ⟶ X₂}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {gY : Y₁ ⟶ Y₂} (w : gX ≫ f₂ = f₁ ≫ gY)
    (adj₁ : Bicategory.Adjunction (D.push f₁) (S.shriekQ f₁))
    (adj₂ : Bicategory.Adjunction (D.push f₂) (S.shriekQ f₂)) :
    S.shriekQ f₁ ≫ D.push gX ⟶ D.push gY ≫ S.shriekQ f₂ :=
  Bicategory.mateEquiv adj₁ adj₂
    ((D.pushComp gX f₂).inv ≫ eqToHom (congrArg D.push w) ≫ (D.pushComp f₁ gY).hom)

structure IndCohGroupoidConvolution.QCohAction {Z G : C} (Γ : S.IndCohGroupoidConvolution Z G) where
  act : Γ.conv.LeftAction (S.qc (op Z)).carrier
  act_bilinear : (S.indCoh (op G)).IsBilinear (S.qc (op Z)) act.act
  xi_act : SSet.Homotopy ((S.indCoh (op G)).carrier ◁ S.xi (op Z) ≫ Γ.act.act)
    (act.act ≫ S.xi (op Z))
  xi_act_invertible : xi_act.ComponentwiseInvertible

end SheafCategories

end AlgebraicGeometry
