import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Sum.Order

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- A Cartesian symmetric monoidal structure on an ∞-category `C`: a symmetric monoidal ∞-category
`proj : total → N(Fin∗)` with a functor `product : total → C` that sends a family of objects, and
also its tensor product, to the product of the family, and that restricts to an equivalence from
the underlying ∞-category of `proj` to `C`. So `C` has finite products. Every ∞-category with finite
products has such a structure: `InfinityCat.nonempty_cartesianSymmetricMonoidalStructure`.

The source starts from an ∞-category with finite products and builds the fibration by straightening
the functor `I ↦ C^(I - ∗)`. The definition here describes it by the property that determines it,
the Cartesian structure of Lurie, Higher algebra, Definition 2.4.1.1.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3, 1.3.1.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.3.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-cartesian-monoidal-structure. -/
structure CartesianSymmetricMonoidalStructure (C : SSet.{u}) where
  /-- The total space `C^{×,Fin∗}`. -/
  total : SSet.{u}
  /-- The structure map `C^{×,Fin∗} → Fin∗`. -/
  proj : total ⟶ finPointedNerve.{u}
  /-- The Cartesian product functor, `(cᵢ)_{i ∈ I - ∗} ↦ ∏ cᵢ` on the fibre over `I`. -/
  product : total ⟶ C
  isCartesian : IsCartesianStructure proj product

end SSet

namespace SimplexCategory

/-- `tw_n`, the linear order `-n → ⋯ → -0 → 0 → ⋯ → n`: `[n]ᵒᵈ` followed by `[n]`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
abbrev Tw (x : SimplexCategory) : Type := (Fin (x.len + 1))ᵒᵈ ⊕ₗ Fin (x.len + 1)

/-- The object `-i` of `tw_n` (the functor `[n]ᵒᵖ → tw_n` on objects).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def Tw.neg {x : SimplexCategory} (i : Fin (x.len + 1)) : Tw x := toLex (.inl (OrderDual.toDual i))

/-- The object `+i` of `tw_n` (the functor `[n] → tw_n` on objects).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def Tw.pos {x : SimplexCategory} (i : Fin (x.len + 1)) : Tw x := toLex (.inr i)

/-- `tw(f) : tw_m → tw_n` for `f : [m] → [n]`, `∓i ↦ ∓f(i)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def Tw.map {x y : SimplexCategory} (f : x ⟶ y) : Tw x →o Tw y where
  toFun a := toLex (Sum.map (fun i => OrderDual.toDual (f.toOrderHom (OrderDual.ofDual i)))
    f.toOrderHom (ofLex a))
  monotone' := by
    rintro (a | a) (b | b) h
    · have h' : a ≤ b := Sum.Lex.inl_le_inl_iff.1 h
      exact Sum.Lex.inl_le_inl_iff.2 (OrderDual.toDual_le_toDual.2
        (f.toOrderHom.monotone (OrderDual.ofDual_le_ofDual.2 h')))
    · exact Sum.Lex.inl_le_inr _ _
    · exact absurd h Sum.Lex.not_inr_le_inl
    · have h' : a ≤ b := Sum.Lex.inr_le_inr_iff.1 h
      exact Sum.Lex.inr_le_inr_iff.2 (f.toOrderHom.monotone h')

/-- The functor `tw_• : Δ → 1-Cat^{ordn}`, `[n] ↦ tw_n`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def twFunctor : SimplexCategory ⥤ Cat.{0, 0} where
  obj x := Cat.of (Tw x)
  map f := (Tw.map f).monotone.functor.toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun a => by rcases a with a | a <;> rfl)
    (fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun a => by rcases a with a | a <;> rfl)
    (fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _))

/-- The natural transformation `[•] → tw_•`, `i ↦ +i`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def twPos : toCat ⟶ twFunctor where
  app x := (show Monotone (Tw.pos (x := x)) from
    fun _ _ h => Sum.Lex.inr_le_inr_iff.2 h).functor.toCatHom
  naturality _ _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _))

/-- The natural transformation `[•]ᵒᵖ → tw_•`, `i ↦ -i`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.1.
Catalogue: ht-def-twisted-arrow-category-combinatorial-model. -/
def twNeg : toCat ⋙ Cat.opFunctor ⟶ twFunctor where
  app x := Functor.toCatHom
    { obj i := Tw.neg i.unop
      map f := homOfLE (Sum.Lex.inl_le_inl_iff.2 (OrderDual.toDual_le_toDual.2 (leOfHom f.unop))) }
  naturality _ _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _))

end SimplexCategory

namespace SSet

/-- `[n] ↦ Maps_{1-Cat}(F[n], D)` for `F : Δ → 1-Cat`: the core of `Fun(N(F[n]), D)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
noncomputable def mapsFrom (F : SimplexCategory ⥤ Cat.{0, 0}) (D : SSet.{u}) :
    SimplicialObject SSet.{u} :=
  (F ⋙ nerveFunctor ⋙ uliftFunctor.{u, 0}).op ⋙ MonoidalClosed.internalHom.flip.obj D ⋙
    coreFunctor

/-- `Maps(G[•], D) → Maps(F[•], D)`, restriction along `α : F → G`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
noncomputable def mapsFromMap {F G : SimplexCategory ⥤ Cat.{0, 0}} (α : F ⟶ G) (D : SSet.{u}) :
    mapsFrom G D ⟶ mapsFrom F D :=
  Functor.whiskerRight (NatTrans.op (Functor.whiskerRight α (nerveFunctor ⋙ uliftFunctor.{u, 0})))
    (MonoidalClosed.internalHom.flip.obj D ⋙ coreFunctor)

/-- `Tw_•(D) := Maps_{1-Cat}(tw_•, D)`, a simplicial space.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
noncomputable abbrev twistedArrowSpace (D : SSet.{u}) : SimplicialObject SSet.{u} :=
  mapsFrom SimplexCategory.twFunctor D

/-- `Tw_•(D) → Seq_•(D)` of (2.8), restriction along `[•] → tw_•`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
noncomputable def twistedArrowSpaceToSeq (D : SSet.{u}) :
    twistedArrowSpace D ⟶ mapsFrom SimplexCategory.toCat D :=
  mapsFromMap SimplexCategory.twPos D

/-- `Tw_•(D) → Seq_•(D^op) = Maps([•]ᵒᵖ, D)` of (2.8), restriction along `[•]ᵒᵖ → tw_•`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.2.
Catalogue: ht-def-the-simplicial-space-tw-d. -/
noncomputable def twistedArrowSpaceToSeqOp (D : SSet.{u}) :
    twistedArrowSpace D ⟶ mapsFrom (SimplexCategory.toCat ⋙ Cat.opFunctor) D :=
  mapsFromMap SimplexCategory.twNeg D

end SSet

namespace CategoryTheory.Functor

variable {T₁ T₂ : Type u} [Category.{u} T₁] [Category.{u} T₂] (F : T₁ ⥤ T₂) (t₂ : T₂) (t₁ : T₁)

/-- The `Iᵒᵖ`-diagram `(t₁', g : t₂ → F t₁') ↦ Maps_{T₁}(t₁', t₁)` on the index category
`I = StructuredArrow t₂ F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2, unnumbered.
Catalogue: ht-con-index-category-for-a-relative-right-kan-extension-along-f. -/
abbrev rkeIndexDiagram : (StructuredArrow t₂ F)ᵒᵖ ⥤ Type u :=
  (StructuredArrow.proj t₂ F).op ⋙ yoneda.obj t₁

/-- The cocone `((t₁', g), f : t₁' → t₁) ↦ F(f) ∘ g` with apex `Maps_{T₂}(t₂, F t₁)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2, unnumbered.
Catalogue: ht-con-index-category-for-a-relative-right-kan-extension-along-f. -/
def rkeComparisonCocone : Cocone (rkeIndexDiagram F t₂ t₁) where
  pt := t₂ ⟶ F.obj t₁
  ι :=
    { app a := TypeCat.ofHom fun f => a.unop.hom ≫ F.map f
      naturality a b h := by
        ext (f : (unop a).right ⟶ t₁)
        change (unop b).hom ≫ F.map (h.unop.right ≫ f) = (unop a).hom ≫ F.map f
        rw [F.map_comp, ← Category.assoc, StructuredArrow.w h.unop] }

/-- The comparison `colim_{(t₁', g) ∈ Iᵒᵖ} Maps_{T₁}(t₁', t₁) → Maps_{T₂}(t₂, F t₁)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.2, unnumbered.
Catalogue: ht-con-index-category-for-a-relative-right-kan-extension-along-f. -/
noncomputable def rkeComparison : colimit (rkeIndexDiagram F t₂ t₁) ⟶ (t₂ ⟶ F.obj t₁) :=
  colimit.desc _ (rkeComparisonCocone F t₂ t₁)

end CategoryTheory.Functor
