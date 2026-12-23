/-
Pair presentations of central functors into a Deligne–Kelly product.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.PrTensor.CentralProduct

/-!
# Pairs of central functors

A functor `H` to the centre of `E` is, through a monoidal functor `T : C × C' ⥤ E`, the pair of
functors `F` and `F'` to the centres of `C` and `C'` when there are isomorphisms
`T (F z, F' z) ≅ H z`, natural and monoidal in `z`, that carry the pair of half-braidings to
that of `H z` on the objects `T (c, c')` (`BraidedDualizability.BrDual.PairIso`). Such data are
built from components, move along monoidal isomorphisms, allow the exchange of the two factors
and are given by products of central algebras.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section

variable {C C' E Z : Type*} [Category C] [MonoidalCategory C] [Category C']
  [MonoidalCategory C'] [Category E] [MonoidalCategory E] [Category Z] [MonoidalCategory Z]

omit [MonoidalCategory E] in
/-- Pasting of a composite with a naturality square. -/
private theorem paste {W A B B' D D' : E} {m : W ⟶ A} {p : A ⟶ B} {p' : B ⟶ B'} {q : A ⟶ B'}
    {i : B ⟶ D} {i' : B' ⟶ D'} {hf : D ⟶ D'} {r : W ⟶ D} (h₁ : q = p ≫ p')
    (h₂ : p' ≫ i' = i ≫ hf) (h₃ : m ≫ p ≫ i = r) : m ≫ q ≫ i' = r ≫ hf := by
  rw [h₁, Category.assoc, h₂, ← h₃]
  simp only [Category.assoc]

/-- Three compatibilities with tensor products paste to one for the composites. -/
private theorem paste₃ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ P P' P'' Q R S : E} {a₁ : X₁ ⟶ Y₁}
    {a₂ : X₂ ⟶ Y₂} {i₁ : Y₁ ⟶ Z₁} {i₂ : Y₂ ⟶ Z₂} {b₁ : Z₁ ⟶ W₁} {b₂ : Z₂ ⟶ W₂}
    {m : X₁ ⊗ X₂ ⟶ P} {p : P ⟶ P'} {q : P' ⟶ Q} {i : Q ⟶ R} {b : R ⟶ S}
    {m' : Y₁ ⊗ Y₂ ⟶ P''} {p' : P'' ⟶ Q} {t : Z₁ ⊗ Z₂ ⟶ R} {t' : W₁ ⊗ W₂ ⟶ S}
    (h₁ : m ≫ p ≫ q = (a₁ ⊗ₘ a₂) ≫ m' ≫ p') (h₂ : m' ≫ p' ≫ i = (i₁ ⊗ₘ i₂) ≫ t)
    (h₃ : t ≫ b = (b₁ ⊗ₘ b₂) ≫ t') :
    m ≫ p ≫ q ≫ i ≫ b = ((a₁ ≫ i₁ ≫ b₁) ⊗ₘ (a₂ ≫ i₂ ≫ b₂)) ≫ t' := by
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [← h₃, reassoc_of% h₁, ← reassoc_of% h₂]

/-- Two compatibilities with tensor products paste to one for the composites. -/
private theorem paste₂ {Y₁ Y₂ Z₁ Z₂ A B B' P Q Q' R S : E} {i₁ : Y₁ ⟶ Z₁} {i₂ : Y₂ ⟶ Z₂}
    {b₁ : Z₁ ⟶ A} {b₂ : Z₂ ⟶ B} {m : Y₁ ⊗ Y₂ ⟶ P} {q : P ⟶ B'} {i : B' ⟶ Q'} {b : Q' ⟶ S}
    {t : Z₁ ⊗ Z₂ ⟶ R} {u : R ⟶ Q} {v : Q ⟶ Q'} {P' : E} {t' : A ⊗ B ⟶ P'} {w : P' ⟶ S}
    {ee : R ⟶ P'} (hp : m ≫ q ≫ i = ((i₁ ⊗ₘ i₂) ≫ t ≫ u) ≫ v)
    (he : u ≫ v ≫ b = ee ≫ w) (hn : (b₁ ⊗ₘ b₂) ≫ t' = t ≫ ee) :
    m ≫ q ≫ i ≫ b = ((i₁ ≫ b₁) ⊗ₘ (i₂ ≫ b₂)) ≫ t' ≫ w := by
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [reassoc_of% hp, he, reassoc_of% hn]

omit [MonoidalCategory E] in
/-- Pasting of a composite through an intermediate composite. -/
private theorem paste₁ {W A A' B D S : E} {m : W ⟶ A} {p : A ⟶ A'} {q : A' ⟶ B} {p' : A ⟶ B}
    {i : B ⟶ D} {b : D ⟶ S} {r : W ⟶ D} {r' : W ⟶ S} (h₁ : p ≫ q = p') (h₂ : m ≫ p' ≫ i = r)
    (h₃ : r ≫ b = r') : m ≫ p ≫ q ≫ i ≫ b = r' := by
  rw [← h₃, ← h₂, ← h₁]
  simp only [Category.assoc]

omit [MonoidalCategory E] in
/-- Pasting of a composite through three factors. -/
private theorem paste₀ {W A B D Q Q' S : E} {m : W ⟶ A} {q : A ⟶ B} {i : B ⟶ D} {b : D ⟶ S}
    {e : W ⟶ Q} {u : Q ⟶ Q'} {v : Q' ⟶ D} {w : Q ⟶ S} (h₁ : m ≫ q ≫ i = (e ≫ u) ≫ v)
    (h₂ : u ≫ v ≫ b = w) : m ≫ q ≫ i ≫ b = e ≫ w := by
  rw [← h₂, reassoc_of% h₁]

variable {T : C × C' ⥤ E} [T.Monoidal] {F : Z ⥤ Center C} [F.Monoidal] {F' : Z ⥤ Center C'}
  [F'.Monoidal] {H : Z ⥤ Center E} [H.Monoidal]

/-- A pair presentation from its components: isomorphisms `T (F z, F' z) ≅ H z`, natural and
monoidal in `z`, that carry the pair of half-braidings to that of `H z`. -/
def PairIso.ofComponents (iso : ∀ z : Z, T.obj ((F.obj z).1, (F'.obj z).1) ≅ (H.obj z).1)
    (naturality : ∀ {z w : Z} (f : z ⟶ w),
      T.map (Prod.mkHom (F.map f).f (F'.map f).f) ≫ (iso w).hom = (iso z).hom ≫ (H.map f).f)
    (tensor : ∀ z w : Z,
      μ T ((F.obj z).1, (F'.obj z).1) ((F.obj w).1, (F'.obj w).1) ≫
          T.map (Prod.mkHom (μ F z w).f (μ F' z w).f) ≫ (iso (z ⊗ w)).hom =
        ((iso z).hom ⊗ₘ (iso w).hom) ≫ (μ H z w).f)
    (unit : ε T ≫ T.map (Prod.mkHom (ε F).f (ε F').f) ≫ (iso (𝟙_ Z)).hom = (ε H).f)
    (halfBraiding : ∀ (z : Z) (c : C) (c' : C'),
      ((iso z).hom ▷ T.obj (c, c')) ≫ ((H.obj z).2.β (T.obj (c, c'))).hom =
        μ T ((F.obj z).1, (F'.obj z).1) (c, c') ≫
          T.map (Prod.mkHom ((F.obj z).2.β c).hom ((F'.obj z).2.β c').hom) ≫
            δ T (c, c') ((F.obj z).1, (F'.obj z).1) ≫ (T.obj (c, c') ◁ (iso z).hom)) :
    PairIso T F F' H where
  iso := NatIso.ofComponents iso (fun f => naturality f)
  isMonoidal := by
    refine ⟨?_, fun z w => ?_⟩
    · refine Eq.trans ?_ (unit.trans (Category.id_comp _).symm)
      simp only [Functor.LaxMonoidal.comp_ε, Category.assoc]
      refine congrArg (fun m => ε T ≫ T.map m ≫ _) (Prod.ext ?_ ?_)
      · exact (Functor.prod'_ε_fst _ _).trans (Category.id_comp _)
      · exact (Functor.prod'_ε_snd _ _).trans (Category.id_comp _)
    · refine Eq.trans ?_ ((tensor z w).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
      simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
      refine congrArg (fun m => μ T _ _ ≫ T.map m ≫ _) (Prod.ext ?_ ?_)
      · exact (Functor.prod'_μ_fst _ _ _ _).trans (Category.id_comp _)
      · exact (Functor.prod'_μ_snd _ _ _ _).trans (Category.id_comp _)
  halfBraiding := halfBraiding

namespace PairIso

/-- The component at `z` of a pair presentation. -/
abbrev app (P : PairIso T F F' H) (z : Z) : T.obj ((F.obj z).1, (F'.obj z).1) ≅ (H.obj z).1 :=
  P.iso.app z

/-- The components of a pair presentation are natural. -/
theorem app_naturality (P : PairIso T F F' H) {z w : Z} (f : z ⟶ w) :
    T.map (Prod.mkHom (F.map f).f (F'.map f).f) ≫ (P.app w).hom =
      (P.app z).hom ≫ (H.map f).f :=
  P.iso.hom.naturality f

/-- The components of a pair presentation respect tensor products. -/
theorem app_tensor (P : PairIso T F F' H) (z w : Z) :
    μ T ((F.obj z).1, (F'.obj z).1) ((F.obj w).1, (F'.obj w).1) ≫
        T.map (Prod.mkHom (μ F z w).f (μ F' z w).f) ≫ (P.app (z ⊗ w)).hom =
      ((P.app z).hom ⊗ₘ (P.app w).hom) ≫ (μ H z w).f := by
  refine Eq.trans ?_ ((P.isMonoidal.tensor z w).trans (congrArg (_ ≫ ·) (Category.id_comp _)))
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc]
  refine (congrArg (fun m => μ T _ _ ≫ T.map m ≫ _) (Prod.ext ?_ ?_)).symm
  · exact (Functor.prod'_μ_fst _ _ _ _).trans (Category.id_comp _)
  · exact (Functor.prod'_μ_snd _ _ _ _).trans (Category.id_comp _)

/-- The components of a pair presentation carry the pair of half-braidings to the
half-braiding. -/
theorem app_halfBraiding (P : PairIso T F F' H) (z : Z) (c : C) (c' : C') :
    ((P.app z).hom ▷ T.obj (c, c')) ≫ ((H.obj z).2.β (T.obj (c, c'))).hom =
      μ T ((F.obj z).1, (F'.obj z).1) (c, c') ≫
        T.map (Prod.mkHom ((F.obj z).2.β c).hom ((F'.obj z).2.β c').hom) ≫
          δ T (c, c') ((F.obj z).1, (F'.obj z).1) ≫ (T.obj (c, c') ◁ (P.app z).hom) :=
  P.halfBraiding z c c'

/-- The components of a pair presentation respect units. -/
theorem app_unit (P : PairIso T F F' H) :
    ε T ≫ T.map (Prod.mkHom (ε F).f (ε F').f) ≫ (P.app (𝟙_ Z)).hom = (ε H).f := by
  refine Eq.trans ?_ (P.isMonoidal.unit.trans (Category.id_comp _))
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc]
  refine (congrArg (fun m => ε T ≫ T.map m ≫ _) (Prod.ext ?_ ?_)).symm
  · exact (Functor.prod'_ε_fst _ _).trans (Category.id_comp _)
  · exact (Functor.prod'_ε_snd _ _).trans (Category.id_comp _)

/-- A pair presentation moves along monoidal isomorphisms of the three functors. -/
def congr (P : PairIso T F F' H) {F₁ : Z ⥤ Center C} {hF₁ : F₁.Monoidal}
    {F₁' : Z ⥤ Center C'} {hF₁' : F₁'.Monoidal} {H₁ : Z ⥤ Center E} {hH₁ : H₁.Monoidal} (a : F₁ ≅ F)
    (a' : F₁' ≅ F') (b : H ≅ H₁) (ha : NatTrans.IsMonoidal a.hom)
    (ha' : NatTrans.IsMonoidal a'.hom) (hb : NatTrans.IsMonoidal b.hom) :
    PairIso T F₁ F₁' H₁ :=
  PairIso.ofComponents
  (fun z => T.mapIso (Iso.prod ((Center.forget C).mapIso (a.app z))
    ((Center.forget C').mapIso (a'.app z))) ≪≫ P.app z ≪≫ (Center.forget E).mapIso (b.app z))
  (fun {z w} f => by
    have h1 : (F₁.map f).f ≫ (a.hom.app w).f = (a.hom.app z).f ≫ (F.map f).f :=
      congrArg Center.Hom.f (a.hom.naturality f)
    have h2 : (F₁'.map f).f ≫ (a'.hom.app w).f = (a'.hom.app z).f ≫ (F'.map f).f :=
      congrArg Center.Hom.f (a'.hom.naturality f)
    have h3 : (H.map f).f ≫ (b.hom.app w).f = (b.hom.app z).f ≫ (H₁.map f).f :=
      congrArg Center.Hom.f (b.hom.naturality f)
    change T.map (Prod.mkHom (F₁.map f).f (F₁'.map f).f) ≫
        T.map (Prod.mkHom (a.hom.app w).f (a'.hom.app w).f) ≫ (P.app w).hom ≫ (b.hom.app w).f =
      (T.map (Prod.mkHom (a.hom.app z).f (a'.hom.app z).f) ≫ (P.app z).hom ≫
        (b.hom.app z).f) ≫ (H₁.map f).f
    simp only [Category.assoc]
    rw [← h3, ← reassoc_of% (P.app_naturality f), ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    congr 2
    exact Prod.ext h1 h2)
  (fun z w => by
    have h1 : (μ F₁ z w).f ≫ (a.hom.app (z ⊗ w)).f =
        ((a.hom.app z).f ⊗ₘ (a.hom.app w).f) ≫ (μ F z w).f :=
      congrArg Center.Hom.f (ha.tensor z w)
    have h2 : (μ F₁' z w).f ≫ (a'.hom.app (z ⊗ w)).f =
        ((a'.hom.app z).f ⊗ₘ (a'.hom.app w).f) ≫ (μ F' z w).f :=
      congrArg Center.Hom.f (ha'.tensor z w)
    have h3 : (μ H z w).f ≫ (b.hom.app (z ⊗ w)).f =
        ((b.hom.app z).f ⊗ₘ (b.hom.app w).f) ≫ (μ H₁ z w).f :=
      congrArg Center.Hom.f (hb.tensor z w)
    change _ ≫ T.map (Prod.mkHom (μ F₁ z w).f (μ F₁' z w).f) ≫
        T.map (Prod.mkHom (a.hom.app (z ⊗ w)).f (a'.hom.app (z ⊗ w)).f) ≫
          (P.app (z ⊗ w)).hom ≫ (b.hom.app (z ⊗ w)).f =
      ((T.map (Prod.mkHom (a.hom.app z).f (a'.hom.app z).f) ≫ (P.app z).hom ≫
          (b.hom.app z).f) ⊗ₘ
        (T.map (Prod.mkHom (a.hom.app w).f (a'.hom.app w).f) ≫ (P.app w).hom ≫
          (b.hom.app w).f)) ≫ (μ H₁ z w).f
    refine paste₃ ?_ (P.app_tensor z w) h3
    exact (congrArg (μ T _ _ ≫ ·) ((T.map_comp _ _).symm.trans
      ((congrArg T.map (Prod.ext h1 h2 :
          Prod.mkHom (μ F₁ z w).f (μ F₁' z w).f ≫
              Prod.mkHom (a.hom.app (z ⊗ w)).f (a'.hom.app (z ⊗ w)).f =
            (Prod.mkHom (a.hom.app z).f (a'.hom.app z).f ⊗ₘ
                Prod.mkHom (a.hom.app w).f (a'.hom.app w).f) ≫
              Prod.mkHom (μ F z w).f (μ F' z w).f)).trans
        (T.map_comp _ _)))).trans (Functor.LaxMonoidal.μ_natural_assoc T _ _ _).symm)
  (by
    have h1 : (ε F₁).f ≫ (a.hom.app (𝟙_ Z)).f = (ε F).f := congrArg Center.Hom.f ha.unit
    have h2 : (ε F₁').f ≫ (a'.hom.app (𝟙_ Z)).f = (ε F').f := congrArg Center.Hom.f ha'.unit
    have h3 : (ε H).f ≫ (b.hom.app (𝟙_ Z)).f = (ε H₁).f := congrArg Center.Hom.f hb.unit
    change ε T ≫ T.map (Prod.mkHom (ε F₁).f (ε F₁').f) ≫
        T.map (Prod.mkHom (a.hom.app (𝟙_ Z)).f (a'.hom.app (𝟙_ Z)).f) ≫
          (P.app (𝟙_ Z)).hom ≫ (b.hom.app (𝟙_ Z)).f = (ε H₁).f
    exact paste₁ ((T.map_comp _ _).symm.trans (congrArg T.map (Prod.ext h1 h2 :
      Prod.mkHom (ε F₁).f (ε F₁').f ≫ Prod.mkHom (a.hom.app (𝟙_ Z)).f (a'.hom.app (𝟙_ Z)).f =
        Prod.mkHom (ε F).f (ε F').f))) P.app_unit h3)
  (fun z c c' => by
    have h1 := (a.hom.app z).comm c
    have h2 := (a'.hom.app z).comm c'
    have h3 := (b.hom.app z).comm (T.obj (c, c'))
    change ((T.map (Prod.mkHom (a.hom.app z).f (a'.hom.app z).f) ≫ (P.app z).hom ≫
          (b.hom.app z).f) ▷ T.obj (c, c')) ≫ ((H₁.obj z).2.β (T.obj (c, c'))).hom =
      _ ≫ _ ≫ _ ≫ (T.obj (c, c') ◁ (T.map (Prod.mkHom (a.hom.app z).f (a'.hom.app z).f) ≫
        (P.app z).hom ≫ (b.hom.app z).f))
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [h3, reassoc_of% (P.app_halfBraiding z c c'), Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.OplaxMonoidal.δ_natural_right_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    congr 3
    exact Prod.ext h1 h2)

end PairIso

end

section Swap

universe v₁ u₁

variable {C C' : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} C']
  [MonoidalCategory C'] {E Z : Type*} [Category E] [MonoidalCategory E] [Category Z]
  [MonoidalCategory Z] {T : C × C' ⥤ E} [T.Monoidal] {F : Z ⥤ Center C} {hF : F.Monoidal}
  {F' : Z ⥤ Center C'} {hF' : F'.Monoidal} {H : Z ⥤ Center E} {hH : H.Monoidal}

attribute [local instance] TensorCat.monoidalProdSwap

/-- A pair presentation with the two factors exchanged. -/
noncomputable def PairIso.swap (P : PairIso T F F' H) :
    PairIso (CategoryTheory.Prod.swap C' C ⋙ T) F' F H :=
  PairIso.ofComponents
  (fun z => P.app z)
  (fun f => P.app_naturality f)
  (fun z w => by
    rw [← P.app_tensor z w]
    exact congrArg (· ≫ _) ((congrArg (μ T _ _ ≫ ·) (T.map_id _)).trans (Category.comp_id _)))
  (by
    rw [← P.app_unit]
    exact congrArg (· ≫ _) ((congrArg (ε T ≫ ·) (T.map_id _)).trans (Category.comp_id _)))
  (fun z c' c => by
    refine (P.app_halfBraiding z c c').trans ?_
    refine congrArg₂ (fun a b => a ≫ _ ≫ b ≫ _) ?_ ?_
    · exact ((congrArg (μ T _ _ ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm
    · exact ((congrArg (· ≫ δ T _ _) (T.map_id _)).trans (Category.id_comp _)).symm)

end Swap

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y}
  {C' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
  {E : CentralAlg XX YY}

/-- A product of central algebras is, along monoidal functors to the pairs and a monoidal
isomorphism of their pairs with a functor to the products, a pair presentation. -/
noncomputable def PairIso.ofProduct (PC : CentralAlg.Product C C' PX PY E) {Z : Type*} [Category Z]
    [MonoidalCategory Z] (K : Z ⥤ X.carrier × Y.bop.carrier) [K.Monoidal]
    (K' : Z ⥤ X'.carrier × Y'.bop.carrier) [K'.Monoidal]
    (H : Z ⥤ XX.carrier × YY.bop.carrier) [H.Monoidal]
    (e : ∀ z, ((PX.functor.obj ((K.obj z).1, (K'.obj z).1),
      PY.functor.obj ((K.obj z).2, (K'.obj z).2)) : XX.carrier × YY.bop.carrier) ≅ H.obj z)
    (he : ∀ {z w : Z} (f : z ⟶ w),
      Prod.mkHom (PX.functor.map (Prod.mkHom (K.map f).1 (K'.map f).1))
          (PY.functor.map (Prod.mkHom (K.map f).2 (K'.map f).2)) ≫ (e w).hom =
        (e z).hom ≫ H.map f)
    (hμ : ∀ z w : Z,
      Prod.mkHom (μ PX.functor ((K.obj z).1, (K'.obj z).1) ((K.obj w).1, (K'.obj w).1) ≫
            PX.functor.map (Prod.mkHom (μ K z w).1 (μ K' z w).1))
          (μ PY.functor ((K.obj z).2, (K'.obj z).2) ((K.obj w).2, (K'.obj w).2) ≫
            PY.functor.map (Prod.mkHom (μ K z w).2 (μ K' z w).2)) ≫ (e (z ⊗ w)).hom =
        ((e z).hom ⊗ₘ (e w).hom) ≫ μ H z w)
    (hε : Prod.mkHom (ε PX.functor ≫ PX.functor.map (Prod.mkHom (ε K).1 (ε K').1))
          (ε PY.functor ≫ PY.functor.map (Prod.mkHom (ε K).2 (ε K').2)) ≫
            (e (𝟙_ Z)).hom = ε H) :
    PairIso PC.toProduct.functor (K ⋙ C.functor) (K' ⋙ C'.functor) (H ⋙ E.functor) :=
  PairIso.ofComponents
  (fun z => PC.centralIso (K.obj z) (K'.obj z) ≪≫ (Center.forget _).mapIso (E.functor.mapIso (e z)))
  (fun {z w} f => by
    have h := PC.centralIso_naturality (K.map f) (K'.map f)
    change _ ≫ (PC.centralIso (K.obj w) (K'.obj w)).hom ≫ (E.functor.map (e w).hom).f =
      ((PC.centralIso (K.obj z) (K'.obj z)).hom ≫ (E.functor.map (e z).hom).f) ≫
        (E.functor.map (H.map f)).f
    erw [reassoc_of% h]
    rw [Category.assoc, ← Center.comp_f, ← Center.comp_f, ← Functor.map_comp,
      ← Functor.map_comp, he f])
  (fun z w => by
    have h := PC.centralIso_tensor (K.obj z) (K.obj w) (K'.obj z) (K'.obj w)
    have hn := PC.centralIso_naturality (μ K z w) (μ K' z w)
    have hq := congrArg (fun m => (E.functor.map m).f) (hμ z w)
    have hnat : ((E.functor.map (e z).hom).f ⊗ₘ (E.functor.map (e w).hom).f) ≫
        (μ E.functor (H.obj z) (H.obj w)).f =
      (μ E.functor _ _).f ≫ (E.functor.map ((e z).hom ⊗ₘ (e w).hom)).f :=
      congrArg Center.Hom.f (Functor.LaxMonoidal.μ_natural E.functor (e z).hom (e w).hom)
    change _ ≫ PC.toProduct.functor.map
          (Prod.mkHom ((μ C.functor _ _).f ≫ (C.functor.map (μ K z w)).f)
            ((μ C'.functor _ _).f ≫ (C'.functor.map (μ K' z w)).f)) ≫
        (PC.centralIso _ _).hom ≫ (E.functor.map (e (z ⊗ w)).hom).f =
      (((PC.centralIso _ _).hom ≫ (E.functor.map (e z).hom).f) ⊗ₘ
        ((PC.centralIso _ _).hom ≫ (E.functor.map (e w).hom).f)) ≫
          (μ E.functor _ _).f ≫ (E.functor.map (μ H z w)).f
    refine paste₂ (paste (PC.toProduct.functor.map_comp
      (Prod.mkHom (μ C.functor _ _).f (μ C'.functor _ _).f)
      (Prod.mkHom (C.functor.map (μ K z w)).f (C'.functor.map (μ K' z w)).f)) hn h) ?_ hnat
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (hq.trans ?_))
    · simp only [← Center.comp_f, ← Functor.map_comp]
      rfl
    · simp only [← Center.comp_f, ← Functor.map_comp])
  (by
    have h := PC.centralIso_unit
    have hn := PC.centralIso_naturality (ε K) (ε K')
    change _ ≫ PC.toProduct.functor.map
          (Prod.mkHom ((ε C.functor).f ≫ (C.functor.map (ε K)).f)
            ((ε C'.functor).f ≫ (C'.functor.map (ε K')).f)) ≫
        (PC.centralIso _ _).hom ≫ (E.functor.map (e (𝟙_ Z)).hom).f =
      (ε E.functor).f ≫ (E.functor.map (ε H)).f
    refine paste₀ (paste (PC.toProduct.functor.map_comp
      (Prod.mkHom (ε C.functor).f (ε C'.functor).f)
      (Prod.mkHom (C.functor.map (ε K)).f (C'.functor.map (ε K')).f)) hn h) ?_
    simp only [← Center.comp_f, ← Functor.map_comp]
    exact congrArg (fun m => (E.functor.map m).f) ((Category.assoc _ _ _).symm.trans hε))
  (fun z c c' => by
    have h := PC.centralIso_halfBraiding (K.obj z) (K'.obj z) c c'
    have h3 := (E.functor.map (e z).hom).comm (PC.toProduct.functor.obj (c, c'))
    change (((PC.centralIso _ _).hom ≫ (E.functor.map (e z).hom).f) ▷ _) ≫
        ((E.functor.obj (H.obj z)).2.β _).hom =
      _ ≫ _ ≫ _ ≫ (_ ◁ ((PC.centralIso _ _).hom ≫ (E.functor.map (e z).hom).f))
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [h3, reassoc_of% h]
    rfl)

end BraidedDualizability.BrDual
