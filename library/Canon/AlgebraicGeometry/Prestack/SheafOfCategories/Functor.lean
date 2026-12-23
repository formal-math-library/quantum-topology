import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Laft
import Canon.AlgebraicGeometry.Prestack.SheafOfCategories

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} {Q : AffineQCoh.{w} V μ}

namespace PresheafOfCategories

variable {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The action of `QCoh(S)` on `Γ(Z, C)` for `Z` over `Y` by `f` and over `S` by `p`,
pointwise through `t^*`: `(a · α)_{(T,z)} = t^* a · α_{(T,z)}` for `t = p z : T → S`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.3, prose.
Catalogue: rt-def-pullback-pushforward-sheaves-categories. -/
def sectionsAct (C : Q.PresheafOfCategories Y) {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y)
    {S : AffineScheme.{u}} (p : Z ⟶ yoneda.obj S) :
    (Q.modules S).cat.carrier ⊗ C.globalSections f ⟶ C.globalSections f where
  app n := ↾fun aα => ⟨
    { app k := lift (fst _ _ ≫ SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app k.1 k.2))
        (aα.2.1.app k) ≫ (C.obj ((CategoryOfElements.map f).obj k)).action.act
      naturality k l u := by
        have hu : u.1.unop ≫ p.app k.1 k.2 = p.app l.1 l.2 := by
          have h := NatTrans.naturality_apply p u.1 k.2
          rw [u.2] at h
          exact h.symm
        have hp : Q.pullback (p.app k.1 k.2) ≫
            Q.pullback ((CategoryOfElements.map f).map u).1.unop = Q.pullback (p.app l.1 l.2) :=
          (Q.pullback_comp _ _).symm.trans (congrArg Q.pullback hu)
        have hα : SSet.stdSimplex.obj n.unop ◁ (limitWeight Z.Elements).map u ≫ aα.2.1.app l =
            aα.2.1.app k ≫ C.map ((CategoryOfElements.map f).map u) := aα.2.1.naturality u
        have key : SSet.stdSimplex.obj n.unop ◁ (limitWeight Z.Elements).map u ≫
            lift (fst _ _ ≫ SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app l.1 l.2))
              (aα.2.1.app l) ≫ (C.obj ((CategoryOfElements.map f).obj l)).action.act =
            (lift (fst _ _ ≫ SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app k.1 k.2))
              (aα.2.1.app k) ≫ (C.obj ((CategoryOfElements.map f).obj k)).action.act) ≫
                C.map ((CategoryOfElements.map f).map u) := by
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (C.map_act _)).symm
          refine (comp_lift_assoc _ _ _ _).trans (Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm)
          refine congrArg (· ≫ _) (congrArg₂ lift ?_ ?_)
          · erw [whiskerLeft_fst_assoc, lift_fst_assoc, Category.assoc, Category.assoc, hp]
            rfl
          · erw [lift_snd_assoc, hα]
            rfl
        exact key },
    fun k x e => by
      obtain ⟨I₂⟩ := aα.2.2 k x e
      have h₁ : lift (const x) (𝟙 ((limitWeight Z.Elements).obj k)) ≫ fst _ _ ≫
          SSet.yonedaEquiv.symm aα.1 ≫
          Q.pullback (p.app k.1 k.2) =
          const ((SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app k.1 k.2)).app _ x) := by
        rw [lift_fst_assoc, const_comp]
        rfl
      have I₁ : Nonempty (Edge.mk' ((lift (const x) (𝟙 ((limitWeight Z.Elements).obj k)) ≫ fst _ _ ≫
          SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app k.1 k.2)).app _ e)).InvStruct := by
        rw [h₁]
        exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ =>
          (Q.modules k.1.unop).cat.carrier.map g.op
            ((SSet.yonedaEquiv.symm aα.1 ≫ Q.pullback (p.app k.1 k.2)).app _ x))
              (Subsingleton.elim _ _))⟩
      exact ⟨((I₁.some.prod I₂).map _).ofEq rfl⟩⟩
  naturality _ _ θ := ConcreteCategory.ext_apply fun aα => Subtype.ext <| NatTrans.ext <|
    funext fun k => by
      change lift (fst _ _ ≫ SSet.yonedaEquiv.symm (_ : (Q.modules S).cat.carrier.obj _) ≫ _)
          (_ ≫ aα.2.1.app k) ≫ _ = (simplex.map θ.unop ▷ _) ≫ lift _ _ ≫ _
      symm
      refine (comp_lift_assoc _ _ _ _).trans ?_
      congr 2
      rw [whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv_symm_naturality_left_assoc _ _ _)

end PresheafOfCategories

namespace SheafOfCategories

variable {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The fibre `S ×_{Y₂} Y₁` of `f : Y₁ → Y₂` over a point `i = (S, y)` of `Y₂`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.3, prose.
Catalogue: rt-def-pullback-pushforward-sheaves-categories. -/
abbrev fibre (f : Y₁ ⟶ Y₂) (i : Y₂.Elements) : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  Limits.pullback (CategoryTheory.yonedaEquiv.symm i.2 : yoneda.obj i.1.unop ⟶ Y₂) f

/-- The map of fibres `S' ×_{Y₂} Y₁ → S ×_{Y₂} Y₁` over a transition
`g : (S, y) → (S', y')` of `Y₂` (`g : S' → S`, `y' = g^* y`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.3, prose.
Catalogue: rt-def-pullback-pushforward-sheaves-categories. -/
abbrev fibreMap (f : Y₁ ⟶ Y₂) {i i' : Y₂.Elements} (g : i ⟶ i') : fibre f i' ⟶ fibre f i :=
  Limits.pullback.map _ _ _ _ (yoneda.map g.1.unop) (𝟙 Y₁) (𝟙 Y₂)
    (by rw [Category.comp_id, ← yonedaEquiv_symm_map, g.2])
    (by rw [Category.comp_id, Category.id_comp])

variable {Z W M : AffineScheme.{u}ᵒᵖ ⥤ Type u} {πZ : Z ⟶ M} {πW : W ⟶ M}

/-- The map of fibres `S ×_M (Z ×_M W) → S ×_M Z`, `(t, (z, w)) ↦ (t, z)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, (B.5), p. 398.
Catalogue: rt-con-external-product-functor-sheaves-categories. -/
abbrev fibreFst (i : M.Elements) : fibre (Limits.pullback.fst πZ πW ≫ πZ) i ⟶ fibre πZ i :=
  Limits.pullback.map _ _ _ _ (𝟙 _) (Limits.pullback.fst πZ πW) (𝟙 M)
    (by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _)

/-- The map of fibres `S ×_M (Z ×_M W) → S ×_M W`, `(t, (z, w)) ↦ (t, w)`
(`π_W w = π_Z z`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, (B.5), p. 398.
Catalogue: rt-con-external-product-functor-sheaves-categories. -/
abbrev fibreSnd (i : M.Elements) : fibre (Limits.pullback.fst πZ πW ≫ πZ) i ⟶ fibre πW i :=
  Limits.pullback.map _ _ _ _ (𝟙 _) (Limits.pullback.snd πZ πW) (𝟙 M)
    (by rw [Category.comp_id, Category.id_comp])
    ((Category.comp_id _).trans Limits.pullback.condition)

/-- At an affine `k = (T, (t, (z, w)))` over `S ×_M (Z ×_M W)`, the point `(T, z)` of `Z`
reached through `S ×_M Z` is the point reached through `Z ×_M W`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, (B.5), p. 398.
Catalogue: rt-con-external-product-functor-sheaves-categories. -/
abbrev fibreFstHom {i : M.Elements} (k : (fibre (Limits.pullback.fst πZ πW ≫ πZ) i).Elements) :
    (CategoryOfElements.map (Limits.pullback.snd _ πZ)).obj
        ((CategoryOfElements.map (fibreFst i)).obj k) ⟶
      (CategoryOfElements.map (Limits.pullback.fst πZ πW)).obj
        ((CategoryOfElements.map (Limits.pullback.snd _ _)).obj k) :=
  eqToHom (by
    have h := ConcreteCategory.congr_hom (congr_app (Limits.pullback.lift_snd _ _ _ :
      fibreFst (πW := πW) i ≫ Limits.pullback.snd _ πZ = _) k.1) k.2
    exact Sigma.ext rfl (heq_of_eq h))

/-- At an affine `k = (T, (t, (z, w)))` over `S ×_M (Z ×_M W)`, the point `(T, w)` of `W`
reached through `S ×_M W` is the point reached through `Z ×_M W`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, (B.5), p. 398.
Catalogue: rt-con-external-product-functor-sheaves-categories. -/
abbrev fibreSndHom {i : M.Elements} (k : (fibre (Limits.pullback.fst πZ πW ≫ πZ) i).Elements) :
    (CategoryOfElements.map (Limits.pullback.snd _ πW)).obj
        ((CategoryOfElements.map (fibreSnd i)).obj k) ⟶
      (CategoryOfElements.map (Limits.pullback.snd πZ πW)).obj
        ((CategoryOfElements.map (Limits.pullback.snd _ _)).obj k) :=
  eqToHom (by
    have h := ConcreteCategory.congr_hom (congr_app (Limits.pullback.lift_snd _ _ _ :
      fibreSnd (πZ := πZ) i ≫ Limits.pullback.snd _ πW = _) k.1) k.2
    exact Sigma.ext rfl (heq_of_eq h))

/-- The map `lim_J D₁ × lim_J D₂ → lim_J D₃` of marked limits induced by a morphism of
diagrams `β : D₁ × D₂ → D₃`, pointwise on the families: `(α, α')_j = β_j(α_j, α'_j)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, (B.5), p. 398.
Catalogue: rt-con-external-product-functor-sheaves-categories. -/
def markedLimitPairing {J : Type (u + 1)} [Category.{u} J] {D₁ D₂ D₃ : J ⥤ SSet.{u + 1}}
    (β : D₁.prod' D₂ ⋙ MonoidalCategory.tensor _ ⟶ D₃) :
    SSet.markedLimit D₁ ⊗ SSet.markedLimit D₂ ⟶ SSet.markedLimit D₃ where
  app n := ↾fun p => ⟨
    { app j := lift (p.1.1.app j) (p.2.1.app j) ≫ β.app j
      naturality j j' g := by
        refine (comp_lift_assoc _ _ _ _).trans ?_
        rw [p.1.1.naturality g, p.2.1.naturality g, ← lift_map_assoc, Category.assoc]
        exact congrArg (lift (p.1.1.app j) (p.2.1.app j) ≫ ·) (β.naturality g) },
    fun j x e => by
      obtain ⟨I₁⟩ := p.1.2 j x e
      obtain ⟨I₂⟩ := p.2.2 j x e
      exact ⟨((I₁.prod I₂).map (β.app j)).ofEq rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.ext_apply fun p => Subtype.ext <| NatTrans.ext <|
    funext fun j => by
      change lift (_ ≫ p.1.1.app j) (_ ≫ p.2.1.app j) ≫ _ =
        _ ≫ lift (p.1.1.app j) (p.2.1.app j) ≫ _
      exact (comp_lift_assoc _ _ _ _).symm

end SheafOfCategories

/-- The map of fibres `X ×_Y T → X ×_Y S` over `g : T → S` and `y : S → Y`, for
`f : X → Y`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, p. 21, prose (preceding Corollary 3.15).
Catalogue: rt-con-pushforward-functor-f-defined-base-change. -/
abbrev fibreRestrict {X Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : X ⟶ Y) {S T : AffineScheme.{u}}
    (g : T ⟶ S) (y : yoneda.obj S ⟶ Y) :
    Limits.pullback f (yoneda.map g ≫ y) ⟶ Limits.pullback f y :=
  Limits.pullback.map _ _ _ _ (𝟙 X) (yoneda.map g) (𝟙 Y)
    (by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _)

/-- The base-change map `f'_{S,*}(-)|_T → f'_{T,*}(h^* -)` of direct images along the
fibres `f'_S : X ×_Y S → S`, `f'_T : X ×_Y T → T` over `g : T → S` (`h` the map of fibres): the
mate, under `f'^*_S ⊣ f'_{S,*}` and `f'^*_T ⊣ f'_{T,*}`, of `g^* f'^*_T = f'^*_S h^*`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, p. 21, prose (preceding Corollary 3.15).
Catalogue: rt-con-pushforward-functor-f-defined-base-change. -/
def baseChangeMate {X Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {S T : AffineScheme.{u}}
    (g : T ⟶ S) {y : yoneda.obj S ⟶ Y} [(Q.qcoh (yoneda.obj S)).Quasicategory]
    [(Q.qcoh (yoneda.obj T)).Quasicategory] [(Q.qcoh (Limits.pullback f y)).Quasicategory]
    [(Q.qcoh (Limits.pullback f (yoneda.map g ≫ y))).Quasicategory]
    (PS : Q.Pushforward (Limits.pullback.snd f y))
    (PT : Q.Pushforward (Limits.pullback.snd f (yoneda.map g ≫ y))) :
    (ObjectProperty.homMk PS.push : Q.qcohQCat (Limits.pullback f y) ⟶ Q.qcohQCat (yoneda.obj S)) ≫
      ObjectProperty.homMk (Q.pullbackPrestack (yoneda.map g)) ⟶
        (ObjectProperty.homMk (Q.pullbackPrestack (fibreRestrict f g y)) :
          Q.qcohQCat (Limits.pullback f y) ⟶ _) ≫
          (ObjectProperty.homMk PT.push : Q.qcohQCat (Limits.pullback f (yoneda.map g ≫ y)) ⟶
            Q.qcohQCat (yoneda.obj T)) :=
  Bicategory.mateEquiv PS.adj PT.adj <| eqToHom <| ObjectProperty.hom_ext _ <| by
    change Q.pullbackPrestack (yoneda.map g) ≫ Q.pullbackPrestack (Limits.pullback.snd _ _) =
      Q.pullbackPrestack (Limits.pullback.snd _ _) ≫ Q.pullbackPrestack (fibreRestrict f g y)
    exact (Q.qcohFunctor.map_comp (yoneda.map g).op (Limits.pullback.snd _ _).op).symm.trans
      ((congrArg (fun h => Q.qcohFunctor.map (Quiver.Hom.op h))
        (Limits.pullback.lift_snd _ _ _).symm).trans
          (Q.qcohFunctor.map_comp (Limits.pullback.snd _ _).op (fibreRestrict f g y).op))

/-- The hom-categories of `SSet.QCat` (2-cells: the homotopy categories of the internal
homs), as a local instance.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, p. 21, prose (preceding Corollary 3.15).
Catalogue: rt-con-pushforward-functor-f-defined-base-change. -/
local instance homCategoryQCat (a b : QCat.{u + 1}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

end AlgebraicGeometry.AffineQCoh

end
