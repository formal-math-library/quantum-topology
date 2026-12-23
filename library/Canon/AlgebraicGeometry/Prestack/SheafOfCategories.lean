import Canon.AlgebraicGeometry.Prestack.Passable
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pushforward
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.LaxFunctor
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace CategoryTheory.BisimplicialSpace

/-- The `k`-full subcategory of the bisimplicial space `S` on a class `H` of `k`-morphisms
(`k = 1, 2`; components of `Seq₁(S)_{k-1}`): the same objects when `H` contains the identity
`k`-morphisms (for `H = ∅` there are none), and `Seq_n` at inner level `l` is the subspace of
simplices all of whose `k`-morphisms (restrictions along `⦋1⦌ → ⦋n⦌` and `⦋k-1⦌ → ⦋l⦌`) lie
in `H`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.1, unnumbered
(implicit).
Catalogue: rt-def-k-full-subcategory. -/
def kFullSubcategory (S : BisimplicialSpace.{u}) (k : ℕ)
    (H : Set (ZerothHomotopy ((S _⦋1⦌) _⦋k - 1⦌))) : BisimplicialSpace.{u} where
  obj n :=
    { obj l := TopCat.of {a : (S.obj n).obj l // ∀ (e : ⦋1⦌ ⟶ n.unop) (g : ⦋k - 1⦌ ⟶ l.unop),
        ZerothHomotopy.mk ((S _⦋1⦌).map g.op ((S.map e.op).app l a)) ∈ H}
      map {l l'} θ := TopCat.ofHom ⟨fun a => ⟨(S.obj n).map θ a.1, fun e g => by
          have h := ConcreteCategory.congr_hom ((S.map e.op).naturality θ) a.1
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
          rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact a.2 e (g ≫ θ.unop)⟩,
        (((S.obj n).map θ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      map_id l := by
        ext a
        exact ConcreteCategory.congr_hom ((S.obj n).map_id l) a.1
      map_comp θ θ' := by
        ext a
        exact ConcreteCategory.congr_hom ((S.obj n).map_comp θ θ') a.1 }
  map {n n'} θ :=
    { app l := TopCat.ofHom ⟨fun a => ⟨(S.map θ).app l a.1, fun e g => by
          rw [← ConcreteCategory.comp_apply ((S.map θ).app l), ← NatTrans.comp_app, ← S.map_comp]
          exact a.2 (e ≫ θ.unop) g⟩,
        (((S.map θ).app l).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      naturality l l' φ := by
        ext a
        exact ConcreteCategory.congr_hom ((S.map θ).naturality φ) a.1 }
  map_id n := by
    refine NatTrans.ext (funext fun l => ?_)
    ext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id n) l) a.1
  map_comp θ θ' := by
    refine NatTrans.ext (funext fun l => ?_)
    ext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_comp θ θ') l) a.1

end CategoryTheory.BisimplicialSpace

namespace SSet.DGCat

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- A module over the monoidal DG category `(A, m)` in `DGCat` (first order): a DG category `M`
with a left action `A × M → M` of `m` that is `V`-bilinear (continuous in each variable, balanced).
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §4.3.1.
Catalogue: rt-def-shvcat-qcoh-mod-s-affine-scheme. -/
structure LeftModuleCat (A : DGCat.{w} V μ) (m : MonoidalData A.carrier) where
  /-- The underlying DG category `M`. -/
  cat : DGCat.{w} V μ
  /-- The action `(a, x) ↦ a · x`. -/
  action : m.LeftAction cat.carrier
  isBilinear : A.IsBilinear cat action.act

end SSet.DGCat

namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- `ShvCat(S) := QCoh(S)-mod`, the modules over `QCoh(S)` in `DGCat`, for an affine scheme `S`.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §4.3.1.
Catalogue: rt-def-shvcat-qcoh-mod-s-affine-scheme. -/
abbrev ShvCatAffine (S : AffineScheme.{u}) : Type _ :=
  (Q.modules S).cat.LeftModuleCat (Q.monoidal S)

/-- `QCoh(S)` as a module over itself by `⊗` (`MonoidalData.regularAction`), given that `⊗`
is `V`-bilinear: `MonoidalDGCat.regular` of `⟨QCoh(S), ⊗, h⟩`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.1.4.
Catalogue: rt-con-unit-sheaf-categories-qcoh-y-monoidal-structure-shvcat. -/
def regular (S : AffineScheme.{u})
    (h : (Q.modules S).cat.IsBilinear (Q.modules S).cat (Q.monoidal S).tensor) :
    Q.ShvCatAffine S where
  cat := (Q.modules S).cat
  action := (Q.monoidal S).regularAction
  isBilinear := h

/-- A presheaf of module categories over `Y`: `C_{S,y} ∈ QCoh(S)-mod` for `y : S → Y`,
transitions `C_{S,y} → C_{T,g^*y}` for `g : T → S` over `Y`, strictly functorial and `g^*`-linear.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §4.3.2-4.3.3.
Catalogue: rt-def-sheaf-categories. -/
structure PresheafOfCategories where
  /-- The module category `C_{S,y}`. -/
  obj (i : Y.Elements) : Q.ShvCatAffine i.1.unop
  /-- The transition `C_{S,y} → C_{T,g^*y}`. -/
  map {i j : Y.Elements} (g : i ⟶ j) : (obj i).cat.carrier ⟶ (obj j).cat.carrier
  map_id (i : Y.Elements) : map (𝟙 i) = 𝟙 _
  map_comp {i j l : Y.Elements} (g : i ⟶ j) (g' : j ⟶ l) : map (g ≫ g') = map g ≫ map g'
  map_act {i j : Y.Elements} (g : i ⟶ j) : (obj i).action.act ≫ map g =
    lift (fst _ _ ≫ Q.pullback g.1.unop) (snd _ _ ≫ map g) ≫ (obj j).action.act

/-- `QCoh_{/Y}`, `(S, y) ↦ QCoh(S)` acting on itself, transitions `g^*`: the unit of `ShvCat(Y)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.1.4.
Catalogue: rt-con-unit-sheaf-categories-qcoh-y-monoidal-structure-shvcat. -/
def qcohOver (h : ∀ S : AffineScheme.{u},
    (Q.modules S).cat.IsBilinear (Q.modules S).cat (Q.monoidal S).tensor) :
    Q.PresheafOfCategories Y where
  obj i := Q.regular i.1.unop (h _)
  map g := Q.pullback g.1.unop
  map_id _ := Q.pullback_id _
  map_comp _ _ := Q.pullback_comp _ _
  map_act g := Q.pullback_tensor g.1.unop

variable {Q Y}

/-- `QCoh(Y)-mod`, the modules over `QCoh(Y)` (with its symmetric monoidal DG structure `D`) in
`DGCat`: a second candidate notion of sheaf of categories over `Y`.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §4.3.6.
Catalogue: rt-def-qcoh-mod-second-candidate-notion-sheaf-categories. -/
abbrev DGStructure.QCohMod (D : Q.DGStructure Y) : Type _ :=
  D.cat.toDGCat.LeftModuleCat D.cat.monoidal

/-- `Γ^!(Y, -) : QCoh(Y) → Vect`, the dual of `e ↦ e · O_Y` for a self-duality `δ` of `QCoh(Y)`
(its dual identified with `QCoh(Y)` by `h`): `Γ^!(Y, F) = ev_δ(F, O_Y)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.6.1.
Catalogue: rt-def-functor-global-sections. -/
def DGStructure.gammaShriek (D : Q.DGStructure Y) (δ : D.cat.DualityDatum)
    (h : δ.dual.carrier = D.cat.carrier) : D.cat.carrier ⟶ V :=
  lift (eqToHom h.symm) (const D.cat.monoidal.unit) ≫ δ.ev

variable (Q) in
/-- The unit `(e^*)^L : Vect → QCoh(G)` and augmentation `(p^*)^L : QCoh(G) → Vect` of
`QCoh(G)_{convL}` (`e : pt → G` the unit, `p : G → pt`, `Vect = QCoh(pt)`): left adjoints in `QCat`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §11.1.2.
Catalogue: rt-con-unit-augmentation-qcoh-convl. -/
structure ConvolutionUnit (G : AffineScheme.{u}ᵒᵖ ⥤ Type u) [GrpObj G]
    [(Q.qcoh G).Quasicategory] [(Q.qcoh (𝟙_ (AffineScheme.{u}ᵒᵖ ⥤ Type u))).Quasicategory] where
  /-- The unit `(e^*)^L`. -/
  unit : Q.qcoh (𝟙_ _) ⟶ Q.qcoh G
  /-- `(e^*)^L ⊣ e^*`. -/
  unitAdj : Bicategory.Adjunction (ObjectProperty.homMk unit : Q.qcohQCat (𝟙_ _) ⟶ Q.qcohQCat G)
    (ObjectProperty.homMk (Q.pullbackPrestack (MonObj.one : 𝟙_ _ ⟶ G)))
  /-- The augmentation `(p^*)^L`. -/
  augmentation : Q.qcoh G ⟶ Q.qcoh (𝟙_ _)
  /-- `(p^*)^L ⊣ p^*`. -/
  augmentationAdj : Bicategory.Adjunction
    (ObjectProperty.homMk augmentation : Q.qcohQCat G ⟶ Q.qcohQCat (𝟙_ _))
    (ObjectProperty.homMk (Q.pullbackPrestack (toUnit G)))

end AlgebraicGeometry.AffineQCoh

end
