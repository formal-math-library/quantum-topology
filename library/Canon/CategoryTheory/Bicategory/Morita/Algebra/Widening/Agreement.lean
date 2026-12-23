import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe w u₁ u₂ u₃

namespace CategoryTheory.MoritaAlgAgreement

open CategoryTheory MonoidalCategory Limits Opposite

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]

variable (k C D) in
/-- The underlying curried functor `Dᵒᵖ ⥤ C ⥤ ModuleCat k` of a linear profunctor, as a functor
on the category `LinearProfunctor k C D` of the module
`Canon.CategoryTheory.Bicategory.Morita.Algebra`.
Catalogue: qt-def-the-bicategory-bimod. -/
def toCurried : LinearProfunctor k C D ⥤ (Dᵒᵖ ⥤ C ⥤ ModuleCat.{w} k) :=
  inducedFunctor (C := LinearProfunctor k C D) LinearProfunctor.functor

variable (k C D) in
/-- Taking the underlying curried functor is fully faithful: the 2-cells `P ⟶ Q` are exactly the
natural transformations of the underlying functors.
Catalogue: qt-def-the-bicategory-bimod. -/
def toCurriedFullyFaithful : (toCurried k C D).FullyFaithful :=
  fullyFaithfulInducedFunctor _

variable (k C D) in
/-- The functors `F : Dᵒᵖ ⥤ C ⥤ ModuleCat k` that are additive and `k`-linear in each variable:
the curried form of the `k`-bilinear functors on `Dᵒᵖ × C`.
Catalogue: qt-def-the-bicategory-bimod. -/
def IsBilinear : ObjectProperty (Dᵒᵖ ⥤ C ⥤ ModuleCat.{w} k) := fun F =>
  (∀ d : Dᵒᵖ, (F.obj d).Additive) ∧ (∀ d : Dᵒᵖ, (F.obj d).Linear k) ∧
    (∀ {d d' : D} (f g : d ⟶ d'), F.map (f + g).op = F.map f.op + F.map g.op) ∧
    (∀ {d d' : D} (r : k) (f : d ⟶ d'), F.map (r • f).op = r • F.map f.op)

variable (k C D) in
/-- The category of linear profunctors `C ⇸ D` is equivalent to the full subcategory of
functors `Dᵒᵖ ⥤ C ⥤ ModuleCat k` that are additive and `k`-linear in each variable.
Catalogue: qt-def-the-bicategory-bimod. -/
def equivBilinear : LinearProfunctor k C D ≌ (IsBilinear k C D).FullSubcategory where
  functor := (IsBilinear k C D).lift (toCurried k C D)
    fun P => ⟨P.additive, P.linear, P.map_add, P.map_smul⟩
  inverse :=
    { obj F := ⟨F.obj, F.2.1, F.2.2.1, F.2.2.2.1, F.2.2.2.2⟩
      map f := ⟨f.hom⟩ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

variable (k C D) in
/-- A linear profunctor `P : C ⇸ D` as a functor `Dᵒᵖ × C ⥤ ModuleCat k`, `(d, c) ↦ P(d, c)`,
by uncurrying.
Catalogue: qt-def-the-bicategory-bimod. -/
def toUncurried : LinearProfunctor k C D ⥤ (Dᵒᵖ × C ⥤ ModuleCat.{w} k) :=
  toCurried k C D ⋙ Functor.uncurry

variable (k C D) in
/-- Uncurrying is fully faithful on linear profunctors: a 2-cell `P ⟶ Q` is the same as a
natural transformation of the uncurried functors on `Dᵒᵖ × C`.
Catalogue: qt-def-the-bicategory-bimod. -/
def toUncurriedFullyFaithful : (toUncurried k C D).FullyFaithful :=
  (toCurriedFullyFaithful k C D).comp Functor.fullyFaithfulUncurry

variable (k C D) in
/-- A linear profunctor `P : C ⇸ D` in the order of Gunningham–Jordan–Safronov, a functor
`C × Dᵒᵖ ⥤ ModuleCat k`, `(c, d) ↦ P(d, c)`: the curried functor is flipped, then uncurried.
Catalogue: qt-def-the-bicategory-bimod. -/
def toUncurriedFlip : LinearProfunctor k C D ⥤ (C × Dᵒᵖ ⥤ ModuleCat.{w} k) :=
  toCurried k C D ⋙ Functor.flipping.functor ⋙ Functor.uncurry

variable (k C D) in
/-- The flipped, uncurried form is fully faithful as well.
Catalogue: qt-def-the-bicategory-bimod. -/
def toUncurriedFlipFullyFaithful : (toUncurriedFlip k C D).FullyFaithful :=
  (toCurriedFullyFaithful k C D).comp
    (Functor.flipping.fullyFaithfulFunctor.comp Functor.fullyFaithfulUncurry)

/-- The flip dictionary on objects: the value of the flipped form at `(c, d)` is `P(d, c)`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem toUncurriedFlip_obj_obj (P : LinearProfunctor k C D) (c : C) (d : Dᵒᵖ) :
    ((toUncurriedFlip k C D).obj P).obj (c, d) = (P.functor.obj d).obj c :=
  rfl

/-- The flip dictionary as a natural isomorphism: the flipped form of `P` is the uncurried form
precomposed with the swap `C × Dᵒᵖ ⥤ Dᵒᵖ × C`.
Catalogue: qt-def-the-bicategory-bimod. -/
def toUncurriedFlipIso (P : LinearProfunctor k C D) :
    (toUncurriedFlip k C D).obj P ≅ Prod.swap C Dᵒᵖ ⋙ (toUncurried k C D).obj P :=
  Functor.uncurryObjFlip P.functor

/-- A 2-cell `P ⟶ Q` is the same as a family of `k`-linear maps `P(d, c) ⟶ Q(d, c)` natural in
`c` and natural in `d`.
Catalogue: qt-def-the-bicategory-bimod. -/
def homEquivFamily (P Q : LinearProfunctor k C D) :
    (P ⟶ Q) ≃ {η : ∀ (d : Dᵒᵖ) (c : C), (P.functor.obj d).obj c ⟶ (Q.functor.obj d).obj c //
      (∀ (d : Dᵒᵖ) {c c' : C} (f : c ⟶ c'),
        (P.functor.obj d).map f ≫ η d c' = η d c ≫ (Q.functor.obj d).map f) ∧
      (∀ {d d' : Dᵒᵖ} (g : d ⟶ d') (c : C),
        (P.functor.map g).app c ≫ η d' c = η d c ≫ (Q.functor.map g).app c)} where
  toFun α := ⟨fun d c => (α.hom.app d).app c, fun d _ _ f => (α.hom.app d).naturality f,
    fun g c => NatTrans.congr_app (α.hom.naturality g) c⟩
  invFun η := ⟨{ app d := { app c := η.1 d c, naturality _ _ f := η.2.1 d f }
                 naturality _ _ g := NatTrans.ext (funext fun c => η.2.2 g c) }⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uncurrying is a bijection on 2-cells: morphisms `P ⟶ Q` correspond to natural
transformations between the uncurried functors on `Dᵒᵖ × C`.
Catalogue: qt-def-the-bicategory-bimod. -/
def homEquivUncurried (P Q : LinearProfunctor k C D) :
    (P ⟶ Q) ≃ ((toUncurried k C D).obj P ⟶ (toUncurried k C D).obj Q) :=
  (toUncurriedFullyFaithful k C D).homEquiv

/-- The identity bimodule acts on an arrow `f : c'' ⟶ c'` of the contravariant slot by
precomposition, `x ↦ f ≫ x`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem id_map_app (c' c'' : C) (f : c'' ⟶ c') (c : C) (x : c' ⟶ c) :
    (((LinearProfunctor.id k C).functor.map f.op).app c).hom x = f ≫ x :=
  rfl

/-- The identity bimodule acts on an arrow `g : c ⟶ c₁` of the covariant slot by
postcomposition, `x ↦ x ≫ g`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem id_obj_map (c' c c₁ : C) (g : c ⟶ c₁) (x : c' ⟶ c) :
    (((LinearProfunctor.id k C).functor.obj (op c')).map g).hom x = x ≫ g :=
  rfl

/-- The action of the identity bimodule on arrows is bilinear: additive and `k`-linear in the
arrow of each slot.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem id_map_bilinear (c' c'' c c₁ : C) (f f' : c'' ⟶ c') (g g' : c ⟶ c₁) (r : k) :
    (LinearProfunctor.id k C).functor.map (f + f').op =
        (LinearProfunctor.id k C).functor.map f.op + (LinearProfunctor.id k C).functor.map f'.op ∧
      (LinearProfunctor.id k C).functor.map (r • f).op =
        r • (LinearProfunctor.id k C).functor.map f.op ∧
      ((LinearProfunctor.id k C).functor.obj (op c')).map (g + g') =
        ((LinearProfunctor.id k C).functor.obj (op c')).map g +
          ((LinearProfunctor.id k C).functor.obj (op c')).map g' ∧
      ((LinearProfunctor.id k C).functor.obj (op c')).map (r • g) =
        r • ((LinearProfunctor.id k C).functor.obj (op c')).map g := by
  have := (LinearProfunctor.id k C).additive (op c')
  have := (LinearProfunctor.id k C).linear (op c')
  exact ⟨(LinearProfunctor.id k C).map_add f f', (LinearProfunctor.id k C).map_smul r f,
    Functor.map_add _, Functor.map_smul _ _ _⟩

/-- The uncurried identity bimodule, with values forgotten to sets, is the Hom-functor
`Cᵒᵖ × C ⥤ Type w`, `(c', c) ↦ C(c', c)`.
Catalogue: qt-def-the-bicategory-bimod. -/
def idUncurriedIsoHom :
    (toUncurried k C C).obj (LinearProfunctor.id k C) ⋙ forget (ModuleCat.{w} k) ≅
      Functor.hom C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {X Y} f => by
    ext x
    exact Category.assoc f.1.unop x f.2)

/-- The integrand `(d', d) ↦ Q(e, d) ⊗ P(d', c)` at `(e, c)`: the factors in the order of
Bartlett–Douglas–Schommer-Pries–Vicary, the tensor of `LinearProfunctor.compIntegrand` flipped.
Catalogue: qt-def-the-bicategory-bimod. -/
def compIntegrandSwap (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) :
    Eᵒᵖ ⥤ C ⥤ Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k :=
  (((Functor.whiskeringLeft₂ _).obj Q.functor).obj P.functor.flip).obj
      (Functor.whiskeringLeft₂ (ModuleCat.{w} k) ⋙ (Functor.whiskeringRight _ _ _).obj
        ((evaluation _ _).obj (curriedTensor (ModuleCat.{w} k)).flip)).flip

/-- The value of the swapped integrand at `(e, c, d', d)` is `Q(e, d) ⊗ P(d', c)`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem compIntegrandSwap_obj (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E)
    (e : Eᵒᵖ) (c : C) (d' : Dᵒᵖ) (d : D) :
    ((((compIntegrandSwap P Q).obj e).obj c).obj d').obj d =
      (Q.functor.obj e).obj d ⊗ (P.functor.obj d').obj c :=
  rfl

/-- The braiding of `ModuleCat k` as a natural isomorphism, natural in all four variables
`(e, c, d', d)`, from `P(d', c) ⊗ Q(e, d)` (`LinearProfunctor.compIntegrand`) to
`Q(e, d) ⊗ P(d', c)`.
Catalogue: qt-def-the-bicategory-bimod. -/
def compIntegrandBraiding (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) :
    P.compIntegrand Q ≅ compIntegrandSwap P Q :=
  NatIso.ofComponents (fun e => NatIso.ofComponents (fun c => NatIso.ofComponents
    (fun d' => NatIso.ofComponents
      (fun d => β_ ((P.functor.obj d').obj c) ((Q.functor.obj e).obj d))
      (fun f => by simp [LinearProfunctor.compIntegrand, compIntegrandSwap]))
    (fun f => NatTrans.ext (funext fun _ =>
      BraidedCategory.braiding_naturality_left ((P.functor.map f).app c) _)))
    (fun f => NatTrans.ext (funext fun d' => NatTrans.ext (funext fun _ =>
      BraidedCategory.braiding_naturality_left ((P.functor.obj d').map f) _))))
    (fun f => NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
      NatTrans.ext (funext fun d =>
        BraidedCategory.braiding_naturality_right _ ((Q.functor.map f).app d)))))

/-- The braiding isomorphism at `(e, c, d', d)` is the braiding `β` of `ModuleCat k`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem compIntegrandBraiding_app (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E)
    (e : Eᵒᵖ) (c : C) (d' : Dᵒᵖ) (d : D) :
    ((((compIntegrandBraiding P Q).hom.app e).app c).app d').app d =
      (β_ ((P.functor.obj d').obj c) ((Q.functor.obj e).obj d)).hom :=
  rfl

/-- The composite `P.comp Q` is naturally isomorphic, in `(e, c)`, to the coend
`∫^d Q(e, d) ⊗ P(d, c)` (the factor order of Bartlett–Douglas–Schommer-Pries–Vicary), by the
isomorphism of coends induced by the braiding.
Catalogue: qt-def-the-bicategory-bimod. -/
noncomputable def compIsoCoendSwap {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D]
    (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) :
    (P.comp Q).functor ≅
      compIntegrandSwap P Q ⋙ (Functor.whiskeringRight _ _ _).obj (coendFunctor D _) :=
  Functor.isoWhiskerRight (compIntegrandBraiding P Q) _

/-- The isomorphism of coends is induced by the braiding: on the summand at `d` it is the
braiding `P(d, c) ⊗ Q(e, d) ≅ Q(e, d) ⊗ P(d, c)` followed by the coend injection.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem ι_compIsoCoendSwap_hom {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D]
    (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : Eᵒᵖ) (c : C) (d : D) :
    coend.ι (((P.compIntegrand Q).obj e).obj c) d ≫ ((compIsoCoendSwap P Q).hom.app e).app c =
      (β_ ((P.functor.obj (op d)).obj c) ((Q.functor.obj e).obj d)).hom ≫
        coend.ι (((compIntegrandSwap P Q).obj e).obj c) d :=
  coend.ι_map _ _

end CategoryTheory.MoritaAlgAgreement
