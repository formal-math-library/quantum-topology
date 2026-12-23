import Canon.CategoryTheory.InfinityTwo.Seq

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CategoryTheory.SimplicialObject

/-- The functor `Seqext_• : 2-Cat → 1-Cat^{Δᵒᵖ}` with `Seq_• → Seqext_•`, levelwise a replete
embedding `Seq_n(S) ↪ Seqext_n(S)` (1-replete, Chapter 10, §4.2.4), and
`Seqext₀ ≃ (-)_{1-Cat}`, naturally: a natural comparison `L(Seq_•(S)^Spc) ⟶ Seqext₀(S)` that
every quasi-category sees as an equivalence (a weak categorical equivalence into the
quasi-category `Seqext₀(S)`); the diagonal models `L` up to such equivalence only and is not a
quasi-category in general (witness module `HT.Witnesses.CategoryTheory.InfinityTwo.Seq`:
`not_quasicategory_underlyingOneCatDiagonal_hornChaos`).
`S_{1-Cat} = L(Seq_•(S)^Spc)` (`underlyingOneCatDiagonal`, §2.2.2) rather than the row
`m ↦ Seq_m(S)_0`, which is discrete at a space `S` with two points joined by an edge.
`Seq_n(S)` and `Seqext_n(S)` have the same objects, in invariant form: every vertex of
`Seqext_n(S)` is isomorphic in `Seqext_n(S)` to the image under `ι` of a vertex of `Seq_n(S)`
(`ι` levelwise essentially surjective); bijectivity on vertices is not asked. Vertically
invertible morphisms of `Seqext_n(S)` come from `Seq_n(S)` (`ι_vertInv`, ⸤unlike in `Seq_1(S)`⸥,
§0.2.1; `Seq_n(S) = Seqext_n(S) ×_{(S_{1-Cat})^{n+1}} (S^Spc)^{n+1}`): so levels `n ≥ 1` carry
⸤same objects⸥, 1-replete `ι` and this law; the right-lax 2-cell content of
`Seqext_•(S) ≃ Funct([•], S)^{right-lax}` and `Sq_{•,•} = (Seq_•)^{Δᵒᵖ} ∘ Seqext_•` are not imposed.
The laws therefore do not determine `Seqext_n(S)` for `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.2.1.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.2.1–0.2.2.
Catalogue: ht-con-the-functor-seqext. -/
structure SeqExtFunctor where
  /-- `S ↦ Seqext_•(S)`. -/
  functor : InfinityTwoCat.{u} ⥤ SimplicialObject SSet.{u}
  /-- `Seq_• → Seqext_•`. -/
  ι : ObjectProperty.ι IsInfinityTwoCategory.{u} ⟶ functor
  quasicategory (S : InfinityTwoCat.{u}) (n : SimplexCategoryᵒᵖ) :
    ((functor.obj S).obj n).Quasicategory
  oneReplete (S : InfinityTwoCat.{u}) (n : SimplexCategoryᵒᵖ) : SSet.IsOneReplete ((ι.app S).app n)
  /-- Same objects (Chapter 10, §0.2.1): every object of `Seqext_n(S)` is isomorphic to the image
  of an object of `Seq_n(S)`. -/
  ι_essSurj (S : InfinityTwoCat.{u}) (n : SimplexCategoryᵒᵖ) (y : ((functor.obj S).obj n) _⦋0⦌) :
    ∃ x : (S.obj.obj n) _⦋0⦌, ((functor.obj S).obj n).VertexIso (((ι.app S).app n).app _ x) y
  /-- Vertically invertible morphisms come from `Seq_n(S)` (Chapter 10, §0.2.1): an edge `v` of
  `Seqext_n(S)` whose vertical components (its images in `Seqext₀(S)` under the vertices
  `[0] → [n]`) are invertible is isomorphic, in the arrow category of `ho(Seqext_n(S))`, to the
  image under `ι` of an edge of `Seq_n(S)`. -/
  ι_vertInv (S : InfinityTwoCat.{u}) (n : SimplexCategoryᵒᵖ) (v : ((functor.obj S).obj n) _⦋1⦌) :
    (∀ i : Fin (n.unop.len + 1), ((functor.obj S) _⦋0⦌).IsInvertibleEdge
        (((functor.obj S).map (SimplexCategory.const ⦋0⦌ n.unop i).op).app _ v)) →
    ∃ w : (S.obj.obj n) _⦋1⦌, Nonempty ((Arrow.mk (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (((ι.app S).app n).app _ w)).toTruncated) :
          Arrow (SSet.hoFunctor.obj ((functor.obj S).obj n))) ≅
      Arrow.mk (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' v).toTruncated))
  /-- `Seqext₀ ≃ (-)_{1-Cat}`, naturally: the comparison `L(Seq_•(S)^Spc) ⟶ Seqext₀(S)`, from the
  diagonal model of `L` into the quasi-category `Seqext₀(S)` (the localisation direction). -/
  levelZero : ObjectProperty.ι IsInfinityTwoCategory.{u} ⋙ underlyingOneCatDiagonal ⟶
    functor ⋙ (evaluation _ _).obj (op ⦋0⦌)
  /-- Every quasi-category `Z` sees `levelZero` as an equivalence: precomposition
  `Fun(Seqext₀(S), Z) → Fun(L(Seq_•(S)^Spc), Z)` is a categorical equivalence (Joyal's weak
  categorical equivalence, The theory of quasi-categories, Def. 1.20). -/
  levelZero_equiv (S : InfinityTwoCat.{u}) (Z : SSet.{u}) [Z.Quasicategory] :
    SSet.IsCategoricalEquivalence (eHomWhiskerRight SSet (levelZero.app S) Z)

/-- A left adjoint to `R : 2-Cat → 1-Cat^{Δᵒᵖ}`: `left` with a unit `X → R(left X)` through
which every map `X → R(S)` factors (`factor`), the factorisation unique up to homotopy
(`factor_unique`: two maps `g g' : left X → S` with the same composite through the unit become
equal in the localisation of `2-Cat` at levelwise categorical equivalences). Not claimed: that
precomposition with the unit is an equivalence of mapping spaces `Maps(left X, S) ≃ Maps(X, R S)`;
the factorisation itself is asked strictly; that `left` carries levelwise categorical
equivalences to equivalences is not asked.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.4.1.
Catalogue: ht-con-left-adjoints-lext-and-l-to-seqext-and-seq. -/
structure LeftAdjointData (R : InfinityTwoCat.{u} ⥤ SimplicialObject SSet.{u}) where
  /-- The left adjoint. -/
  left : SimplicialObject SSet.{u} ⥤ InfinityTwoCat.{u}
  /-- The unit. -/
  unit : 𝟭 _ ⟶ left ⋙ R
  factor (X : SimplicialObject SSet.{u}) (S : InfinityTwoCat.{u}) (f : X ⟶ R.obj S) :
    ∃ g : left.obj X ⟶ S, unit.app X ≫ R.map g = f
  /-- Factorisations through the unit are unique up to homotopy: equal after localising `2-Cat`
  at levelwise categorical equivalences. -/
  factor_unique (X : SimplicialObject SSet.{u}) (S : InfinityTwoCat.{u})
    (g g' : left.obj X ⟶ S) (h : unit.app X ≫ R.map g = unit.app X ≫ R.map g') :
    (levelwiseCatEquiv.{u}.inverseImage (ObjectProperty.ι IsInfinityTwoCategory.{u})).Q.map g =
      (levelwiseCatEquiv.{u}.inverseImage (ObjectProperty.ι IsInfinityTwoCategory.{u})).Q.map g'

/-- `L`, a left adjoint of `Seq_• : 2-Cat → 1-Cat^{Δᵒᵖ}` in the sense of `LeftAdjointData`:
factorisations through the unit exist and are unique up to homotopy; an equivalence of mapping
spaces is not claimed.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.4.1.
Catalogue: ht-con-left-adjoints-lext-and-l-to-seqext-and-seq. -/
abbrev SeqLeftAdjoint := LeftAdjointData (ObjectProperty.ι IsInfinityTwoCategory.{u})

/-- `Lext`, a left adjoint of `Seqext_•` in the sense of `LeftAdjointData`: factorisations
through the unit exist and are unique up to homotopy; an equivalence of mapping spaces is not
claimed. `F` is a `SeqExtFunctor`, whose laws do not determine its levels `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.4.1.
Catalogue: ht-con-left-adjoints-lext-and-l-to-seqext-and-seq. -/
abbrev SeqExtLeftAdjoint (F : SeqExtFunctor.{u}) := LeftAdjointData F.functor

/-- `X ∈ Funct(Δᵒᵖ, 1-Cat)` lies in the essential image of `Seqext_•`: `X` is levelwise a
quasi-category and equivalent to some `Seqext_•(S)` in `Funct(Δᵒᵖ, 1-Cat)`, i.e. through a zigzag
`Seqext_•(S) ⟵ Y ⟶ X` of levelwise categorical equivalences. `F` is a `SeqExtFunctor`, whose laws
do not determine its levels `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.1.
Catalogue: ht-def-the-2-category-2-cat-of-2-categories-via-seqext. -/
def IsSeqExtImage (F : SeqExtFunctor.{u}) (X : SimplicialObject SSet.{u}) : Prop :=
  (∀ n, (X.obj n).Quasicategory) ∧ ∃ (S : InfinityTwoCat.{u}) (Y : SimplicialObject SSet.{u})
    (a : Y ⟶ F.functor.obj S) (b : Y ⟶ X),
    ∀ n, SSet.IsCategoricalEquivalence (a.app n) ∧ SSet.IsCategoricalEquivalence (b.app n)

/-- `2 - Cat`: the full subcategory of `Funct(Δᵒᵖ, 1-Cat)` on the essential image of `Seqext_•`.
`F` is a `SeqExtFunctor`, whose laws do not determine its levels `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.1.
Catalogue: ht-def-the-2-category-2-cat-of-2-categories-via-seqext. -/
abbrev TwoCatOfSeqExt (F : SeqExtFunctor.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsSeqExtImage F)

/-- The 2-morphisms of `2 - Cat`: the mapping space `Hom(X, Y) = ∫_n Fun(X_n, Y_n)` between two
objects of `TwoCatOfSeqExt F`, the strict end, taken at a Joyal–Reedy fibrant target `Y` (`hY`):
at other targets the strict end need not model the printed `Maps_{2-Cat}(X, Y)`. Not claimed: that
at such `Y` the strict end is a quasi-category, or is invariant under levelwise categorical
equivalences.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.1.
Catalogue: ht-def-the-2-category-2-cat-of-2-categories-via-seqext. -/
noncomputable abbrev TwoCatOfSeqExt.mappingSpace (F : SeqExtFunctor.{u})
    (X Y : TwoCatOfSeqExt F) (hY : Y.obj.IsJoyalReedyFibrant) : SSet.{u} :=
  innerMappingSpace X.obj Y.obj hY

/-- `Seqext_n(2 - Cat)`: `E_• : Δᵒᵖ → Cart_{/[n]ᵒᵖ}` with strict transition maps whose fibres
`E_{•,i}` lie in the essential image of `Seqext_•`. `F` is a `SeqExtFunctor`, whose laws do not
determine its levels `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.3.
Catalogue: ht-con-explicit-description-of-seqext-n-2-cat. -/
structure SeqExtTwoCat (F : SeqExtFunctor.{u}) (n : ℕ) where
  /-- `E_•`. -/
  obj : SimplexCategoryᵒᵖ ⥤ seqExtOneCat.{u} n
  strict ⦃a b : SimplexCategoryᵒᵖ⦄ (θ : a ⟶ b) : SSet.CartOver.IsStrict (obj.map θ)
  fibre (i : Fin (n + 1)) : IsSeqExtImage F (obj ⋙ SSet.CartOver.fibre _
    (SSet.stdSimplex.obj₀Equiv.symm i : (SSet.opFunctor.obj Δ[n]) _⦋0⦌))

/-- `Seqext_n(2 - Cat)` as a category: the full subcategory of `Funct(Δᵒᵖ, Cart_{/[n]ᵒᵖ})` on
`SeqExtTwoCat`, induced along `obj`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.3.
Catalogue: ht-con-explicit-description-of-seqext-n-2-cat. -/
instance (F : SeqExtFunctor.{u}) (n : ℕ) : Category (SeqExtTwoCat F n) :=
  inferInstanceAs (Category (InducedCategory (SimplexCategoryᵒᵖ ⥤ seqExtOneCat.{u} n)
    SeqExtTwoCat.obj))

/-- The fully faithful inclusion of `Seqext_n(2 - Cat)` into `Funct(Δᵒᵖ, Cart_{/[n]ᵒᵖ})`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.3.
Catalogue: ht-con-explicit-description-of-seqext-n-2-cat. -/
abbrev SeqExtTwoCat.ι (F : SeqExtFunctor.{u}) (n : ℕ) :
    SeqExtTwoCat F n ⥤ (SimplexCategoryᵒᵖ ⥤ seqExtOneCat.{u} n) :=
  inducedFunctor SeqExtTwoCat.obj

/-- `SeqPair_•(S, C)`, the sub-simplicial-object of `Seqext_•(S)` for a pair `(S, C)`;
functoriality in `(S, C)`, through `F.functor.map` and the naturality of `levelZero`, is not
built here.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
abbrev SeqExtFunctor.seqPairObj (F : SeqExtFunctor.{u}) (P : TwoCatPair.{u}) :
    SimplicialObject SSet.{u} :=
  pairSimplicialObject (E := P.S.obj) (X := F.functor.obj P.S) (F.levelZero.app P.S) P.adm

/-- `SeqPair_n(S, C) ⊆ Seqext_n(S)`, the value of `SeqPair_n : 2-Cat^Pair → 1-Cat` at one pair
`(S, C)`, relative to a chosen `F` (a `SeqExtFunctor`, whose laws do not determine its levels
`n ≥ 1`); object part at level `n` only: the map on morphisms of pairs is not built.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
abbrev SeqExtFunctor.seqPair (F : SeqExtFunctor.{u}) (P : TwoCatPair.{u})
    (n : SimplexCategoryᵒᵖ) : SSet.{u} :=
  (pairSubcomplex (E := P.S.obj) (X := F.functor.obj P.S) (F.levelZero.app P.S) P.adm n).toSSet

/-- From `X_• = (m ↦ Funct([m]ᵒᵖ, T)^{right-lax})`: `Seqext_•(T) := X_• ∘ rev` and the
reconstructed `T`, an (∞,2)-category with `Seqext_•(T)` levelwise equivalent to `X_• ∘ rev`.
`F` is a `SeqExtFunctor`, whose laws do not determine its levels `n ≥ 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 11, §2.2.5.
Catalogue: ht-con-the-simplicial-category-seqext-t-and-the-reconstructed-2-cat. -/
structure Reconstruction (F : SeqExtFunctor.{u}) (X : SimplicialObject SSet.{u}) where
  /-- The reconstructed `T`. -/
  T : InfinityTwoCat.{u}
  /-- `Seqext_•(T) → X_• ∘ rev`. -/
  equiv : F.functor.obj T ⟶ _root_.SimplicialObject.opFunctor.obj X
  isEquivalence (n : SimplexCategoryᵒᵖ) : SSet.IsCategoricalEquivalence (equiv.app n)

end CategoryTheory.SimplicialObject
