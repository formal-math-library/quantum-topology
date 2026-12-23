import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory

namespace Span

variable {C : Type*} [Category C] {c c' : C}

/-- The empty span `c ← ∅ → c'` is initial among spans with arbitrary legs: the zero of `⊔`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
instance hasInitial [HasInitial C] : HasInitial (Span (⊤ : MorphismProperty C) ⊤ c c') :=
  IsInitial.hasInitial (X := ⟨⊥_ C, initial.to c, initial.to c', trivial, trivial⟩)
    (IsInitial.ofUniqueHom
      (fun S => { hom := initial.to S.apex, hom_l := initial.hom_ext _ _,
                  hom_r := initial.hom_ext _ _ })
      (fun _ _ => Span.hom_ext (initial.hom_ext _ _)))

/-- The sum `S ⊔ T` of two spans `c ← A → c'`, `c ← B → c'` is `c ← A ⨿ B → c'`: a
coproduct.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
instance hasBinaryCoproducts [HasBinaryCoproducts C] :
    HasBinaryCoproducts (Span (⊤ : MorphismProperty C) ⊤ c c') := by
  refine @hasBinaryCoproducts_of_hasColimit_pair _ _ (fun {S T} => HasColimit.mk
    { cocone := BinaryCofan.mk
        (P := ⟨S.apex ⨿ T.apex, coprod.desc S.l T.l, coprod.desc S.r T.r, trivial, trivial⟩)
        (⟨coprod.inl, coprod.inl_desc _ _, coprod.inl_desc _ _⟩ : S ⟶ _)
        ⟨coprod.inr, coprod.inr_desc _ _, coprod.inr_desc _ _⟩
      isColimit := BinaryCofan.IsColimit.mk _
        (fun {U} f g => ⟨coprod.desc f.hom g.hom,
          show coprod.desc f.hom g.hom ≫ U.l = coprod.desc S.l T.l by
            ext <;> simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_desc,
              coprod.inr_desc, Span.Hom.hom_l],
          show coprod.desc f.hom g.hom ≫ U.r = coprod.desc S.r T.r by
            ext <;> simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_desc,
              coprod.inr_desc, Span.Hom.hom_r]⟩)
        (fun _ _ => Span.hom_ext (coprod.inl_desc _ _))
        (fun _ _ => Span.hom_ext (coprod.inr_desc _ _))
        (fun f g m h₁ h₂ => by
          ext
          apply coprod.hom_ext
          · rw [coprod.inl_desc]; exact congrArg Span.Hom.hom h₁
          · rw [coprod.inr_desc]; exact congrArg Span.Hom.hom h₂) })

/-- The cocartesian monoidal structure `(⊔, ∅)` on spans `c ← A → c'`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
instance monoidalCategory [HasInitial C] [HasBinaryCoproducts C] :
    MonoidalCategory (Span (⊤ : MorphismProperty C) ⊤ c c') :=
  monoidalOfHasFiniteCoproducts _

/-- The symmetry of `⊔` on spans `c ← A → c'`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
instance symmetricCategory [HasInitial C] [HasBinaryCoproducts C] :
    SymmetricCategory (Span (⊤ : MorphismProperty C) ⊤ c c') :=
  symmetricOfHasFiniteCoproducts _

end Span

/-- The correspondence classes `(⊤, ⊤)` on finite `G`-sets: both legs of a span are arbitrary.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
abbrev BurnsideCategory.correspondenceClasses (G : Type u) [Group G] :
    CorrespondenceClasses (Action FintypeCat.{u} G) where
  vert := ⊤
  horiz := ⊤

/-- The Burnside (2,1)-category `B_G`: Canon's bicategory of spans `Corr` on the finite `G`-sets
at the classes `(⊤, ⊤)`. Its objects are the finite `G`-sets, its 1-morphisms the spans
`X ← A → Y`, its 2-morphisms the isomorphisms of spans; composition is `Span.comp`, the identity
`Span.id`, and the associator and unitors are those of `Corr.bicategory`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
abbrev BurnsideCategory (G : Type u) [Group G] : Type (u + 1) :=
  Corr (BurnsideCategory.correspondenceClasses G)

/-- The hom-groupoid of `B_G` from `X` to `Y`: spans `X ← A → Y` of finite `G`-sets and their
isomorphisms (the core of the symmetric monoidal category of spans under `⊔`). It is the type of
1-morphisms `X ⟶ Y` of `Corr.bicategory`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(i).
Catalogue: ht-con-burnside-category-2. -/
abbrev BurnsideCategory.Hom {G : Type u} [Group G] (X Y : BurnsideCategory G) :
    Type (u + 1) :=
  Core (Span (⊤ : MorphismProperty (Action FintypeCat.{u} G)) ⊤ X.obj Y.obj)

/-- The objects of the global Burnside (2,1)-category `B`: the finite groups.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
structure GlobalBurnsideCategory : Type (u + 1) where
  /-- The underlying type of the group. -/
  carrier : Type u
  [group : Group carrier]
  [finite : Finite carrier]

attribute [instance] GlobalBurnsideCategory.group GlobalBurnsideCategory.finite

namespace GlobalBurnsideCategory

/-- A finite `(G × H)`-set `X` is *free over `H`*: only `1 ∈ H` fixes a point of `X`. These are
the finite free `H`-sets with a compatible (commuting) `G`-action, the 1-morphisms `G → H` of
`B`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def IsTargetFree {G H : Type u} [Group G] [Group H] :
    ObjectProperty (Action FintypeCat.{u} (G × H)) :=
  fun X => ∀ (h : H) (x : X.V), (X.ρ (1, h)).hom x = x → h = 1

/-- `B`: a 1-morphism `G → H` is a finite `(G × H)`-set free over `H`, and the 2-morphisms are
the isomorphisms of these (the hom-groupoid is a core).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance quiver : Quiver GlobalBurnsideCategory.{u} :=
  ⟨fun G H => Core (GlobalBurnsideCategory.IsTargetFree (G := G.carrier)
    (H := H.carrier)).FullSubcategory⟩

section Balanced

variable {G H K : Type u} [Group G] [Group H] [Group K]

/-- The relation of the balanced product `X ×_H Y` on `X × Y`: `(x, y) ~ ((1, h) x, (h, 1) y)`,
i.e. `(x · h⁻¹, y) ~ (x, h⁻¹ · y)` for the right `H`-action `x · h = (1, h⁻¹) x` of `X`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def balancedSetoid (X : Action FintypeCat.{u} (G × H)) (Y : Action FintypeCat.{u} (H × K)) :
    Setoid (X.V × Y.V) where
  r p q := ∃ h : H, q = (((1, h) : G × H) • p.1, ((h, 1) : H × K) • p.2)
  iseqv :=
    { refl := fun p => ⟨1, by simp only [Prod.mk_one_one, one_smul, Prod.mk.eta]⟩
      symm := fun {p q} ⟨h, e⟩ => ⟨h⁻¹, by
        subst e
        simp only [smul_smul, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk_one_one,
          one_smul, Prod.mk.eta]⟩
      trans := fun {p q r} ⟨h, e⟩ ⟨h', e'⟩ => ⟨h' * h, by
        subst e e'
        simp only [smul_smul, Prod.mk_mul_mk, mul_one]⟩ }

/-- The balanced product `X ×_H Y` of a finite `(G × H)`-set and a finite `(H × K)`-set: the
quotient of `X × Y` by `balancedSetoid`, with `(g, k) [x, y] = [(g, 1) x, (1, k) y]`. On
1-morphisms of `B` it is the composition.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def balancedProduct (X : Action FintypeCat.{u} (G × H)) (Y : Action FintypeCat.{u} (H × K)) :
    Action FintypeCat.{u} (G × K) :=
  letI : MulAction (G × K) (_root_.Quotient (balancedSetoid X Y)) :=
    { smul := fun a => _root_.Quotient.map
        (fun p => (((a.1, 1) : G × H) • p.1, ((1, a.2) : H × K) • p.2))
        (by
          rintro p q ⟨h, rfl⟩
          exact ⟨h, by simp only [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]⟩)
      one_smul := by
        rintro ⟨p⟩
        exact congrArg (_root_.Quotient.mk _)
          (by simp only [Prod.fst_one, Prod.mk_one_one, one_smul, Prod.snd_one, Prod.mk.eta])
      mul_smul := by
        rintro a b ⟨p⟩
        exact congrArg (_root_.Quotient.mk _)
          (by simp only [smul_smul, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, one_mul]) }
  haveI : Fintype (_root_.Quotient (balancedSetoid X Y)) := Fintype.ofFinite _
  Action.FintypeCat.ofMulAction (G × K) (FintypeCat.of (_root_.Quotient (balancedSetoid X Y)))

/-- The identity bimodule of `G` in `B`: `G` with `(g, g') x = g x g'⁻¹` (left and right
translation).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def translationBimodule (G : Type u) [Group G] [Finite G] : Action FintypeCat.{u} (G × G) :=
  letI : MulAction (G × G) G :=
    { smul := fun a x => a.1 * x * a.2⁻¹
      one_smul := fun x => by
        change 1 * x * 1⁻¹ = x
        simp only [one_mul, inv_one, mul_one]
      mul_smul := fun a b x => by
        change a.1 * b.1 * x * (a.2 * b.2)⁻¹ = a.1 * (b.1 * x * b.2⁻¹) * a.2⁻¹
        group }
  haveI : Fintype G := Fintype.ofFinite G
  Action.FintypeCat.ofMulAction (G × G) (FintypeCat.of G)

/-- The action of `G × K` on a class of the balanced product: `a [x, y] = [(a.1, 1) x, (1, a.2) y]`
(unfolds `balancedProduct`). -/
theorem balancedProduct_smul_mk (X : Action FintypeCat.{u} (G × H))
    (Y : Action FintypeCat.{u} (H × K)) (a : G × K) (p : X.V × Y.V) :
    a • (show (balancedProduct X Y).V from _root_.Quotient.mk (balancedSetoid X Y) p) =
      (show (balancedProduct X Y).V from _root_.Quotient.mk (balancedSetoid X Y)
        (((a.1, 1) : G × H) • p.1, ((1, a.2) : H × K) • p.2)) :=
  rfl

/-- The action of `G × G` on the identity bimodule: `a x = a.1 * x * a.2⁻¹` (unfolds
`translationBimodule`). -/
theorem translationBimodule_smul (G : Type u) [Group G] [Finite G] (a : G × G)
    (x : (translationBimodule G).V) :
    a • x = (show (translationBimodule G).V from a.1 * (show G from x) * a.2⁻¹) :=
  rfl

end Balanced

/-- Composition and identities of `B`: `f ≫ g` is the balanced product `X ×_H Y` (free over `K`
when `X` is free over `H` and `Y` over `K`), and `𝟙 G` is `translationBimodule G`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance categoryStruct : CategoryStruct GlobalBurnsideCategory.{u} where
  toQuiver := quiver
  id G := ⟨⟨translationBimodule G.carrier,
    fun h (x : G.carrier) (hx : 1 * x * h⁻¹ = x) => by
      simpa only [one_mul, mul_eq_left, inv_eq_one] using hx⟩⟩
  comp {G H K} f g := ⟨⟨balancedProduct f.of.obj g.of.obj, fun k z hz => by
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨h, e⟩ := _root_.Quotient.exact hz
      have e₁ := congrArg _root_.Prod.fst e
      have e₂ := congrArg _root_.Prod.snd e
      simp only [smul_smul, Prod.mk_mul_mk, one_mul, mul_one] at e₁ e₂
      obtain rfl : h = 1 := f.of.property h p.1 e₁.symm
      have e₃ : ((1, k) : H.carrier × K.carrier) • p.2 = p.2 := by simpa only using e₂.symm
      exact g.of.property k p.2 e₃⟩⟩

/-- The hom-groupoid of `B` from `G` to `H`: the core of the category of finite `(G × H)`-sets free
over `H`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance homGroupoid (G H : GlobalBurnsideCategory.{u}) : Groupoid (G ⟶ H) :=
  inferInstanceAs (Groupoid (Core (IsTargetFree (G := G.carrier) (H := H.carrier)).FullSubcategory))

variable {G H K L : GlobalBurnsideCategory.{u}}

/-- The associator of `B`: `(X ×_H Y) ×_K Z ≅ X ×_H (Y ×_K Z)`, `[[x, y], z] ↦ [x, [y, z]]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def associator (f : G ⟶ H) (g : H ⟶ K) (h : K ⟶ L) : (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) :=
  Core.isoMk (ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso
    { toFun := _root_.Quotient.lift
        (s := balancedSetoid (balancedProduct f.of.obj g.of.obj) h.of.obj)
        (fun p => _root_.Quotient.liftOn (s := balancedSetoid f.of.obj g.of.obj) p.1
          (fun q => _root_.Quotient.mk (balancedSetoid f.of.obj (balancedProduct g.of.obj h.of.obj))
            (q.1, _root_.Quotient.mk (balancedSetoid g.of.obj h.of.obj) (q.2, p.2)))
          (by
            rintro q _ ⟨k, rfl⟩
            exact _root_.Quotient.sound ⟨k, _root_.Prod.ext rfl
              (congrArg (_root_.Quotient.mk _) (_root_.Prod.ext rfl (one_smul _ _).symm))⟩))
        (by
          rintro ⟨w, z⟩ _ ⟨k, rfl⟩
          induction w using _root_.Quotient.inductionOn with
          | h q =>
            exact congrArg (_root_.Quotient.mk _)
              (_root_.Prod.ext (one_smul _ _).symm (_root_.Quotient.sound ⟨k, rfl⟩)))
      invFun := _root_.Quotient.lift
        (s := balancedSetoid f.of.obj (balancedProduct g.of.obj h.of.obj))
        (fun p => _root_.Quotient.liftOn (s := balancedSetoid g.of.obj h.of.obj) p.2
          (fun q => _root_.Quotient.mk (balancedSetoid (balancedProduct f.of.obj g.of.obj) h.of.obj)
            (_root_.Quotient.mk (balancedSetoid f.of.obj g.of.obj) (p.1, q.1), q.2))
          (by
            rintro q _ ⟨k, rfl⟩
            exact _root_.Quotient.sound ⟨k, _root_.Prod.ext
              (congrArg (_root_.Quotient.mk _) (_root_.Prod.ext (one_smul _ _).symm rfl)) rfl⟩))
        (by
          rintro ⟨x, w⟩ _ ⟨k, rfl⟩
          induction w using _root_.Quotient.inductionOn with
          | h q =>
            exact congrArg (_root_.Quotient.mk _)
              (_root_.Prod.ext (_root_.Quotient.sound ⟨k, rfl⟩) (one_smul _ _).symm))
      left_inv := by
        intro a
        change _root_.Quotient _ at a
        induction a using _root_.Quotient.inductionOn with
        | h p =>
          obtain ⟨w, z⟩ := p
          induction w using _root_.Quotient.inductionOn with
          | h q => rfl
      right_inv := by
        intro a
        change _root_.Quotient _ at a
        induction a using _root_.Quotient.inductionOn with
        | h p =>
          obtain ⟨x, w⟩ := p
          induction w using _root_.Quotient.inductionOn with
          | h q => rfl })
    (by
      intro a
      ext z
      change _root_.Quotient _ at z
      induction z using _root_.Quotient.inductionOn with
      | h p =>
        obtain ⟨w, z⟩ := p
        induction w using _root_.Quotient.inductionOn with
        | h q => rfl)))

/-- The left unitor of `B`: `G ×_G X ≅ X`, `[a, x] ↦ (a, 1) x`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def leftUnitor (f : G ⟶ H) : 𝟙 G ≫ f ≅ f :=
  Core.isoMk (ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso
    { toFun := _root_.Quotient.lift (s := balancedSetoid (translationBimodule G.carrier) f.of.obj)
        (fun p => (((show G.carrier from p.1), (1 : H.carrier)) : G.carrier × H.carrier) • p.2)
        (by
          rintro ⟨(a : G.carrier), x⟩ _ ⟨h, rfl⟩
          change (((show G.carrier from a), (1 : H.carrier)) : G.carrier × H.carrier) • x =
            (((1 * (show G.carrier from a) * h⁻¹ : G.carrier)), (1 : H.carrier)) •
              (((h, 1) : G.carrier × H.carrier) • x)
          rw [smul_smul, Prod.mk_mul_mk]
          congr 2 <;> group)
      invFun := fun x => _root_.Quotient.mk _ ((show (translationBimodule G.carrier).V from
        (1 : G.carrier)), x)
      left_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          obtain ⟨(a : G.carrier), x⟩ := p
          refine _root_.Quotient.sound ⟨(show G.carrier from a)⁻¹, _root_.Prod.ext ?_ ?_⟩
          · change (show G.carrier from a) = 1 * 1 * (show G.carrier from a)⁻¹⁻¹
            group
          · change x = (((show G.carrier from a)⁻¹, 1) : G.carrier × H.carrier) •
              (((show G.carrier from a), (1 : H.carrier)) : G.carrier × H.carrier) • x
            rw [smul_smul, Prod.mk_mul_mk, inv_mul_cancel, mul_one, Prod.mk_one_one, one_smul]
      right_inv := fun x => one_smul _ x })
    (by
      intro a
      ext z
      change _root_.Quotient _ at z
      induction z using _root_.Quotient.inductionOn with
      | h p =>
        obtain ⟨(b : G.carrier), x⟩ := p
        change (((a.1 * (show G.carrier from b) * 1⁻¹ : G.carrier)), (1 : H.carrier)) •
            (((1 : G.carrier), a.2) • x) =
          a • (((show G.carrier from b), (1 : H.carrier)) : G.carrier × H.carrier) • x
        rw [smul_smul, smul_smul]
        congr 1
        ext <;> simp only [inv_one, mul_one, Prod.mk_mul_mk, one_mul, Prod.fst_mul,
          Prod.snd_mul])))

/-- The right unitor of `B`: `X ×_H H ≅ X`, `[x, a] ↦ (1, a⁻¹) x`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def rightUnitor (f : G ⟶ H) : f ≫ 𝟙 H ≅ f :=
  Core.isoMk (ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso
    { toFun := _root_.Quotient.lift (s := balancedSetoid f.of.obj (translationBimodule H.carrier))
        (fun p =>
          (((1 : G.carrier), (show H.carrier from p.2)⁻¹) : G.carrier × H.carrier) • p.1)
        (by
          rintro ⟨x, (a : H.carrier)⟩ _ ⟨h, rfl⟩
          change (((1 : G.carrier), (show H.carrier from a)⁻¹) : G.carrier × H.carrier) • x =
            (((1 : G.carrier), (h * (show H.carrier from a) * 1⁻¹)⁻¹) :
              G.carrier × H.carrier) • (((1 : G.carrier), h) : G.carrier × H.carrier) • x
          rw [smul_smul, Prod.mk_mul_mk]
          congr 2 <;> group)
      invFun := fun x => _root_.Quotient.mk _ (x, (show (translationBimodule H.carrier).V from
        (1 : H.carrier)))
      left_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          obtain ⟨x, (a : H.carrier)⟩ := p
          refine _root_.Quotient.sound ⟨(show H.carrier from a), _root_.Prod.ext ?_ ?_⟩
          · change x = (((1 : G.carrier), (show H.carrier from a)) : G.carrier × H.carrier) •
              (((1 : G.carrier), (show H.carrier from a)⁻¹) : G.carrier × H.carrier) • x
            rw [smul_smul, Prod.mk_mul_mk, mul_inv_cancel, mul_one, Prod.mk_one_one, one_smul]
          · change (show H.carrier from a) = (show H.carrier from a) * 1 * 1⁻¹
            group
      right_inv := fun x => by
        change (((1 : G.carrier), (1 : H.carrier)⁻¹) : G.carrier × H.carrier) • x = x
        rw [inv_one, Prod.mk_one_one, one_smul] })
    (by
      intro a
      ext z
      change _root_.Quotient _ at z
      induction z using _root_.Quotient.inductionOn with
      | h p =>
        obtain ⟨x, (b : H.carrier)⟩ := p
        change (((1 : G.carrier), (1 * (show H.carrier from b) * a.2⁻¹)⁻¹) :
            G.carrier × H.carrier) • (((a.1, (1 : H.carrier))) • x) =
          a • (((1 : G.carrier), (show H.carrier from b)⁻¹) : G.carrier × H.carrier) • x
        rw [smul_smul, smul_smul]
        congr 1
        ext <;> simp only [one_mul, mul_inv_rev, inv_inv, Prod.mk_mul_mk, mul_one, Prod.fst_mul,
          Prod.snd_mul])))

/-- Left whiskering in `B`: for `f : G ⟶ H` and a 2-morphism `η : g ⟶ h` of 1-morphisms
`H ⟶ K`, the isomorphism `X ×_H Y ≅ X ×_H Y'`, `[x, y] ↦ [x, η y]` (the balanced product of
the identity of `X` and the isomorphism `η`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def whiskerLeft (f : G ⟶ H) {g h : H ⟶ K} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  ⟨ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso
    { toFun := _root_.Quotient.map (sa := balancedSetoid f.of.obj g.of.obj)
        (sb := balancedSetoid f.of.obj h.of.obj)
        (fun p => (p.1, η.iso.hom.hom.hom p.2))
        (by
          rintro p _ ⟨k, rfl⟩
          exact ⟨k, _root_.Prod.ext rfl
            (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (k, 1)) p.2)⟩)
      invFun := _root_.Quotient.map (sa := balancedSetoid f.of.obj h.of.obj)
        (sb := balancedSetoid f.of.obj g.of.obj)
        (fun p => (p.1, η.iso.inv.hom.hom p.2))
        (by
          rintro p _ ⟨k, rfl⟩
          exact ⟨k, _root_.Prod.ext rfl
            (ConcreteCategory.congr_hom (η.iso.inv.hom.comm (k, 1)) p.2)⟩)
      left_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext rfl
            (ConcreteCategory.congr_hom
              (congrArg (fun φ => φ.hom.hom) η.iso.hom_inv_id) p.2))
      right_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext rfl
            (ConcreteCategory.congr_hom
              (congrArg (fun φ => φ.hom.hom) η.iso.inv_hom_id) p.2)) })
    (by
      intro a
      ext z
      change _root_.Quotient _ at z
      induction z using _root_.Quotient.inductionOn with
      | h p =>
        exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext rfl
          (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (1, a.2)) p.2))))⟩

/-- Right whiskering in `B`: for a 2-morphism `η : f ⟶ g` of 1-morphisms `G ⟶ H` and
`h : H ⟶ K`, the isomorphism `X ×_H Y ≅ X' ×_H Y`, `[x, y] ↦ [η x, y]` (the balanced
product of the isomorphism `η` and the identity of `Y`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
def whiskerRight {f g : G ⟶ H} (η : f ⟶ g) (h : H ⟶ K) : f ≫ h ⟶ g ≫ h :=
  ⟨ObjectProperty.isoMk _ (Action.mkIso (FintypeCat.equivEquivIso
    { toFun := _root_.Quotient.map (sa := balancedSetoid f.of.obj h.of.obj)
        (sb := balancedSetoid g.of.obj h.of.obj) (fun p => (η.iso.hom.hom.hom p.1, p.2))
        (by
          rintro p _ ⟨k, rfl⟩
          exact ⟨k, _root_.Prod.ext
            (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (1, k)) p.1) rfl⟩)
      invFun := _root_.Quotient.map (sa := balancedSetoid g.of.obj h.of.obj)
        (sb := balancedSetoid f.of.obj h.of.obj) (fun p => (η.iso.inv.hom.hom p.1, p.2))
        (by
          rintro p _ ⟨k, rfl⟩
          exact ⟨k, _root_.Prod.ext
            (ConcreteCategory.congr_hom (η.iso.inv.hom.comm (1, k)) p.1) rfl⟩)
      left_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext
            (ConcreteCategory.congr_hom
              (congrArg (fun φ => φ.hom.hom) η.iso.hom_inv_id) p.1) rfl)
      right_inv := by
        intro z
        change _root_.Quotient _ at z
        induction z using _root_.Quotient.inductionOn with
        | h p =>
          exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext
            (ConcreteCategory.congr_hom
              (congrArg (fun φ => φ.hom.hom) η.iso.inv_hom_id) p.1) rfl) })
    (by
      intro a
      ext z
      change _root_.Quotient _ at z
      induction z using _root_.Quotient.inductionOn with
      | h p =>
        exact congrArg (_root_.Quotient.mk _) (_root_.Prod.ext
          (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (a.1, 1)) p.1) rfl)))⟩

/-- `B` is a bicategory: the hom-categories are the hom-groupoids `homGroupoid`, whiskering is the
balanced product on isomorphisms (`whiskerLeft`, `whiskerRight`), and the associator and unitors
are `associator`, `leftUnitor`, `rightUnitor`; naturality, the pentagon and the triangle hold
elementwise on classes `[x, y]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance bicategory : Bicategory GlobalBurnsideCategory.{u} where
  toCategoryStruct := categoryStruct
  homCategory G H := (homGroupoid G H).toCategory
  whiskerLeft f _ _ η := GlobalBurnsideCategory.whiskerLeft f η
  whiskerRight η h := GlobalBurnsideCategory.whiskerRight η h
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p => rfl
  whiskerLeft_comp := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p => rfl
  id_whiskerLeft {G H f g} η := by
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨(a : G.carrier), x⟩ := p
      refine _root_.Quotient.sound ⟨a, _root_.Prod.ext ?_
        (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (a, 1)) x)⟩
      change (1 : G.carrier) = 1 * a * a⁻¹
      group
  comp_whiskerLeft := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨w, z⟩ := p
      induction w using _root_.Quotient.inductionOn with
      | h q => rfl
  id_whiskerRight := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p => rfl
  comp_whiskerRight := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p => rfl
  whiskerRight_id {G H f g} η := by
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨x, (a : H.carrier)⟩ := p
      refine _root_.Quotient.sound ⟨a⁻¹, _root_.Prod.ext
        (ConcreteCategory.congr_hom (η.iso.hom.hom.comm (1, a⁻¹)) x) ?_⟩
      change (1 : H.carrier) = a⁻¹ * a * 1⁻¹
      group
  whiskerRight_comp := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨x, w⟩ := p
      induction w using _root_.Quotient.inductionOn with
      | h q => rfl
  whisker_assoc := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨w, z⟩ := p
      induction w using _root_.Quotient.inductionOn with
      | h q => rfl
  whisker_exchange := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p => rfl
  pentagon := by
    intros
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨w, z⟩ := p
      induction w using _root_.Quotient.inductionOn with
      | h q =>
        obtain ⟨v, y⟩ := q
        induction v using _root_.Quotient.inductionOn with
        | h r => rfl
  triangle {G H K} f g := by
    refine Core.hom_ext (ObjectProperty.hom_ext _ (Action.hom_ext _ _
      (FintypeCat.hom_ext _ _ fun z => ?_)))
    change _root_.Quotient _ at z
    induction z using _root_.Quotient.inductionOn with
    | h p =>
      obtain ⟨w, z⟩ := p
      induction w using _root_.Quotient.inductionOn with
      | h q =>
        obtain ⟨x, (a : H.carrier)⟩ := q
        refine _root_.Quotient.sound (s := balancedSetoid f.of.obj g.of.obj)
          ⟨a⁻¹, _root_.Prod.ext rfl ?_⟩
        change z =
          ((a⁻¹, 1) : H.carrier × K.carrier) • ((a, 1) : H.carrier × K.carrier) • z
        rw [smul_smul, Prod.mk_mul_mk, inv_mul_cancel, mul_one, Prod.mk_one_one, one_smul]

/-- Finite coproducts (in particular the empty set and binary coproducts) of `(G × H)`-sets free
over `H` are free over `H`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance isClosedUnderColimitsOfShape_isTargetFree {G H : Type u} [Group G] [Group H]
    (J : Type) [Finite J] :
    (IsTargetFree (G := G) (H := H)).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨c⟩ h z hz
    have : Fintype J := Fintype.ofFinite J
    have : (Action.forget FintypeCat.{u} (G × H)).ReflectsIsomorphisms :=
      ⟨fun f hf => by
        have : IsIso f.hom := hf
        exact Action.isIso_of_hom_isIso f⟩
    have : FinitaryExtensive (Action FintypeCat.{u} (G × H)) :=
      finitaryExtensive_of_preserves_and_reflects_isomorphism
        (Action.forget FintypeCat.{u} (G × H) ⋙ FintypeCat.incl)
    obtain ⟨j, y, rfl⟩ := FintypeCat.jointly_surjective (c.diag ⋙ Action.forget _ _) _
      (isColimitOfPreserves (Action.forget _ _) c.isColimit) z
    have : Mono (c.ι.app j) := FinitaryExtensive.mono_ι c.isColimit j
    have hm : Mono ((Action.forget _ _ ⋙ FintypeCat.incl).map (c.ι.app j)) := inferInstance
    refine c.prop_diag_obj j h y ((mono_iff_injective _).1 hm ?_)
    exact (ConcreteCategory.congr_hom ((c.ι.app j).comm (1, h)) y).trans hz

/-- The cocartesian monoidal structure `(⊔, ∅)` on the hom-category of `B` from `G` to `H`
(finite `(G × H)`-sets free over `H`), whose core is the hom-groupoid.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance homMonoidalCategory (G H : Type u) [Group G] [Group H] :
    MonoidalCategory (IsTargetFree (G := G) (H := H)).FullSubcategory :=
  monoidalOfHasFiniteCoproducts _

/-- The symmetry of `⊔` on the hom-category of `B` from `G` to `H`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance homSymmetricCategory (G H : Type u) [Group G] [Group H] :
    SymmetricCategory (IsTargetFree (G := G) (H := H)).FullSubcategory :=
  symmetricOfHasFiniteCoproducts _

/-- The hom-groupoid `G ⟶ H` of `B` is a monoidal groupoid under `⊔`: the cocartesian structure
`homMonoidalCategory` lives on the hom-category before `Core`, and here `⊔`, the empty set, the
associator and the unitors are restricted to the isomorphisms, the 2-morphisms of `B`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance (priority := low) homGroupoidMonoidalCategory (G H : GlobalBurnsideCategory.{u}) :
    MonoidalCategory (G ⟶ H) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  whiskerLeft X _ _ f := ⟨whiskerLeftIso X.of f.iso⟩
  whiskerRight f Y := ⟨whiskerRightIso f.iso Y.of⟩
  tensorHom f g := ⟨f.iso ⊗ᵢ g.iso⟩
  tensorUnit := ⟨𝟙_ _⟩
  associator X Y Z := Core.isoMk (α_ X.of Y.of Z.of)
  leftUnitor X := Core.isoMk (λ_ X.of)
  rightUnitor X := Core.isoMk (ρ_ X.of)
  tensorHom_def f g := Core.hom_ext (MonoidalCategory.tensorHom_def f.iso.hom g.iso.hom)
  id_tensorHom_id X Y := Core.hom_ext (id_tensorHom_id X.of Y.of)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Core.hom_ext (tensorHom_comp_tensorHom f₁.iso.hom f₂.iso.hom g₁.iso.hom g₂.iso.hom)
  whiskerLeft_id X Y := Core.hom_ext (MonoidalCategory.whiskerLeft_id X.of Y.of)
  id_whiskerRight X Y := Core.hom_ext (MonoidalCategory.id_whiskerRight X.of Y.of)
  associator_naturality f₁ f₂ f₃ :=
    Core.hom_ext (associator_naturality f₁.iso.hom f₂.iso.hom f₃.iso.hom)
  leftUnitor_naturality f := Core.hom_ext (leftUnitor_naturality f.iso.hom)
  rightUnitor_naturality f := Core.hom_ext (rightUnitor_naturality f.iso.hom)
  pentagon W X Y Z := Core.hom_ext (pentagon W.of X.of Y.of Z.of)
  triangle X Y := Core.hom_ext (triangle X.of Y.of)

/-- The hom-groupoid `G ⟶ H` of `B` is a symmetric monoidal groupoid under `⊔`: the symmetry
`homSymmetricCategory` of the hom-category before `Core`, restricted to the isomorphisms.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 7.4.12(ii).
Catalogue: ht-con-global-burnside-category. -/
instance (priority := low) homGroupoidSymmetricCategory (G H : GlobalBurnsideCategory.{u}) :
    SymmetricCategory (G ⟶ H) where
  braiding X Y :=
    Core.isoMk (C := (IsTargetFree (G := G.carrier) (H := H.carrier)).FullSubcategory)
      (β_ X.of Y.of)
  braiding_naturality_right X _ _ f :=
    Core.hom_ext (BraidedCategory.braiding_naturality_right X.of f.iso.hom)
  braiding_naturality_left f Z :=
    Core.hom_ext (BraidedCategory.braiding_naturality_left f.iso.hom Z.of)
  hexagon_forward X Y Z := Core.hom_ext (BraidedCategory.hexagon_forward X.of Y.of Z.of)
  hexagon_reverse X Y Z := Core.hom_ext (BraidedCategory.hexagon_reverse X.of Y.of Z.of)
  symmetry X Y := Core.hom_ext (SymmetricCategory.symmetry X.of Y.of)

end GlobalBurnsideCategory

end CategoryTheory
