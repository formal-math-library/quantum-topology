import Canon.AlgebraicTopology.Quasicategory.Stable.TStructure
import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence

universe u u' v'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Pretriangulated

noncomputable section

namespace SSet

/-- `I[1]`: the pairs `(i, j)` of `I` with `i ≤ j`, `(i, j) ≤ (i', j')` iff `i ≤ i'` and `j ≤ j'`.
See more: Lurie, Higher Algebra, Definition 1.2.2.2.
Catalogue: ht-def-i-complex-in-a-pointed-category. -/
abbrev ArrowPoset (I : Type u) [LinearOrder I] : Type u := {p : I × I // p.1 ≤ p.2}

/-- `φ[1] : J[1] → I[1]`, `(i, j) ↦ (φ i, φ j)`, for a monotone `φ : J → I`.
See more: Lurie, Higher Algebra, Remark 1.2.2.5.
Catalogue: ht-con-waldhausen-k-theory. -/
def ArrowPoset.map {I J : Type u} [LinearOrder I] [LinearOrder J] (φ : J →o I) :
    ArrowPoset J →o ArrowPoset I :=
  ⟨fun p => ⟨(φ p.1.1, φ p.1.2), φ.monotone p.2⟩, fun _ _ h => ⟨φ.monotone h.1, φ.monotone h.2⟩⟩

/-- `σ₁ = ((i,j) ≤ (j,j) ≤ (j,k))`, `σ₂ = ((i,j) ≤ (i,k) ≤ (j,k))` in `I[1]` (`i ≤ j ≤ k`).
See more: Lurie, Higher Algebra, Definition 1.2.2.2.
Catalogue: ht-def-i-complex-in-a-pointed-category. -/
def IsGapSquareShape {I : Type u} [LinearOrder I] (σ₁ σ₂ : Fin 3 →o ArrowPoset I) : Prop :=
  ∃ i j k : I, (σ₁ 0).1 = (i, j) ∧ (σ₁ 1).1 = (j, j) ∧ (σ₁ 2).1 = (j, k) ∧ (σ₂ 0).1 = (i, j) ∧
    (σ₂ 1).1 = (i, k) ∧ (σ₂ 2).1 = (j, k)

/-- An *`I`-complex* in `C`: `F : N(I[1]) ⟶ C` with every `F(i, i)` a zero object and, for
`i ≤ j ≤ k`, the square `F(i,j) ⟶ F(i,k)`, `F(i,j) ⟶ F(j,j)`, `⟶ F(j,k)` a pushout: the gap
diagram `SSet.IsGapDiagram` for the diagonal `p.1.1 = p.1.2` and the squares `IsGapSquareShape`.
See more: Lurie, Higher Algebra, Definition 1.2.2.2.
Catalogue: ht-def-i-complex-in-a-pointed-category. -/
def IsIComplex {C : SSet.{u}} {I : Type u} [LinearOrder I] (F : nerve (ArrowPoset I) ⟶ C) : Prop :=
  IsGapDiagram (fun p => p.1.1 = p.1.2) IsGapSquareShape F

/-- `Gap(I, C)`, the category of `I`-complexes: the subcomplex of
`Fun(N(Arrow(I)), C)` spanned by the diagrams satisfying the gap conditions, namely the
conditions on the diagonal arrows `(i, i)` and on the gap-square shapes
(`SSet.gapSubcomplex` of the `I`-complex data).
See more: Lurie, Higher Algebra, p. 47, Definition 1.2.2.2.
Catalogue: ht-con-gap-i-c-the-category-of-i-complexes. -/
def gapCategory (C : SSet.{u}) (I : Type u) [LinearOrder I] :
    ((ihom (nerve (ArrowPoset I))).obj C).Subcomplex :=
  gapSubcomplex C (fun p => p.1.1 = p.1.2) IsGapSquareShape

/-- Restriction along `φ[1]` carries `Gap(I, C)` into `Gap(J, C)` (`SSet.gapRestrict`).
See more: Lurie, Higher Algebra, Remark 1.2.2.5.
Catalogue: ht-con-waldhausen-k-theory. -/
def gapCategoryRestrict (C : SSet.{u}) {I J : Type u} [LinearOrder I] [LinearOrder J]
    (φ : J →o I) : (gapCategory C I : SSet.{u}) ⟶ gapCategory C J :=
  gapRestrict C (ArrowPoset.map φ) (fun _ hp => congrArg φ hp)
    fun _ _ ⟨i, j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨φ i, φ j, φ k, congrArg (Prod.map φ φ) h₁,
      congrArg (Prod.map φ φ) h₂, congrArg (Prod.map φ φ) h₃, congrArg (Prod.map φ φ) h₄,
      congrArg (Prod.map φ φ) h₅, congrArg (Prod.map φ φ) h₆⟩

/-- The *Waldhausen K-theory* of `C`, the geometric realization `|d(Gap([•], C)^≃)|` of the
diagonal of the bisimplicial set `[n] ↦ Gap([n], C)^≃ = SSet.sInftyIso C` (for `C` pointed with
pushouts).
See more: Lurie, Higher Algebra, Remark 1.2.2.5.
Catalogue: ht-con-waldhausen-k-theory. -/
def waldhausenKTheory (C : SSet.{u}) : TopCat.{u} :=
  toTop.obj (SSet.diagonal (sInftyIso C))

/-- The point `(a, b)` of `ℤ[1]`.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
abbrev zPt (a b : ℤ) (h : a ≤ b := by lia) : ArrowPoset (ULift.{u} ℤ) :=
  ⟨(⟨a⟩, ⟨b⟩), ULift.up_le.2 h⟩

variable {C : SSet.{u}} (F : nerve (ArrowPoset (ULift.{u} ℤ)) ⟶ C)

/-- The object `F(a, b)` of `hC`.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
abbrev zComplexObj (a b : ℤ) (h : a ≤ b := by lia) : hoFunctor.obj C :=
  hoObj (F.app _ (nerveEquiv.symm (zPt a b h)))

/-- The map `F(a, b) ⟶ F(a', b')` of `hC`, for `a ≤ a'` and `b ≤ b'`.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
def zComplexHom (a b a' b' : ℤ) (h : a ≤ b := by lia) (h' : a' ≤ b' := by lia)
    (ha : a ≤ a' := by lia) (hb : b ≤ b' := by lia) :
    zComplexObj F a b h ⟶ zComplexObj F a' b' h' :=
  Truncated.HomotopyCategory.homMk ((nerve.edgeMk (homOfLE (show zPt a b h ≤ zPt a' b' h' from
    ⟨ULift.up_le.2 ha, ULift.up_le.2 hb⟩))).map F).toTruncated

variable [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj C) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]

/-- Boundary data of a `ℤ`-complex `F` of a stable `C`: a spectral object `X` of `hC` with
`X(a ⟶ b) ≅ F(a, b)` naturally in `(a, b) ∈ ℤ[1]`, so that its distinguished triangles
`X(i ⟶ j) ⟶ X(i ⟶ k) ⟶ X(j ⟶ k) ⟶ X(i ⟶ j)[1]` are the cofiber sequences
`F(i, j) ⟶ F(i, k) ⟶ F(j, k)` of `F`, closed by a boundary `δ` natural in `i ≤ j ≤ k`.
The boundary `δ` is chosen data, constrained only by distinguishedness and naturality, so it is not
necessarily the `δ` induced by the pushout squares of `F`, and the chain complex and the spectral
sequence depend on that choice.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
structure ZComplexBoundary where
  /-- The triangulated structure of `hC` is that of the stable ∞-category `C`. -/
  isHomotopyTriangulation : IsHomotopyTriangulation C
  /-- `F ∈ Gap(ℤ, C)`. -/
  isIComplex : IsIComplex F
  /-- The spectral object `X` of `hC`, with its boundary `δ` natural in `i ≤ j ≤ k`. -/
  spectralObject : Triangulated.SpectralObject (hoFunctor.obj C) ℤ
  /-- `X(a ⟶ b) ≅ F(a, b)`. -/
  iso (a b : ℤ) (h : a ≤ b) :
    spectralObject.ω₁.obj (ComposableArrows.mk₁ (homOfLE h)) ≅ zComplexObj F a b h
  /-- The isomorphisms `X(a ⟶ b) ≅ F(a, b)` are natural in `(a, b) ∈ ℤ[1]`. -/
  iso_hom_naturality (a b a' b' : ℤ) (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') :
    spectralObject.ω₁.map (ComposableArrows.homMk₁ (homOfLE ha) (homOfLE hb)
      (Subsingleton.elim _ _)) ≫ (iso a' b' h').hom =
      (iso a b h).hom ≫ zComplexHom F a b a' b' h h' ha hb

variable {F}

/-- `C_n = F(n - 1, n)[-n]`, the objects of the chain complex of a `ℤ`-complex `F`: the objects
`Triangulated.SpectralObject.complexX` of its spectral object.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
abbrev zComplexChainObj (b : ZComplexBoundary F) (n : ℤ) : hoFunctor.obj C :=
  b.spectralObject.complexX n

/-- `d_n : C_n ⟶ C_{n-1}`, the shift `δ[-n]` composed with `F(n-2, n-1)[1][-n] ≅ F(n-2, n-1)[1-n]`:
the differential `Triangulated.SpectralObject.complexD` of the spectral object.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
abbrev ZComplexBoundary.chainD (b : ZComplexBoundary F) (n : ℤ) :
    zComplexChainObj b n ⟶ zComplexChainObj b (n - 1) :=
  b.spectralObject.complexD n

/-- The chain complex `(C_*, d_*)` of a `ℤ`-complex in `hC`, `C_n = F(n - 1, n)[-n]`, with
`d_{n-1} ∘ d_n = 0` from the naturality of `δ`.
See more: Lurie, Higher Algebra, Remark 1.2.2.3.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
def ZComplexBoundary.chainComplex (b : ZComplexBoundary F) :
    HomologicalComplex (hoFunctor.obj C) (ComplexShape.down ℤ) where
  X := zComplexChainObj b
  d i j := if h : i - 1 = j then
    b.spectralObject.complexD i ≫ eqToHom (congrArg (zComplexChainObj b) h) else 0
  shape i j hij := dif_neg fun h => hij (by simp only [ComplexShape.down_Rel]; lia)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    obtain rfl : j = i - 1 := by lia
    obtain rfl : k = i - 1 - 1 := by lia
    simp only [dif_pos, eqToHom_refl, Category.comp_id]
    let X := b.spectralObject
    have hδ : X.δ (homOfLE (show i - 1 - 1 ≤ i - 1 by lia)) (homOfLE (show i - 1 ≤ i by lia)) ≫
        (X.δ (homOfLE (show i - 1 - 1 - 1 ≤ i - 1 - 1 by lia))
          (homOfLE (show i - 1 - 1 ≤ i - 1 by lia)))⟦(1 : ℤ)⟧' = 0 := by
      let φ : ComposableArrows.mk₂ (homOfLE (show i - 1 - 1 - 1 ≤ i - 1 by lia))
          (homOfLE (show i - 1 ≤ i by lia)) ⟶
          ComposableArrows.mk₂ (homOfLE (show i - 1 - 1 ≤ i - 1 by lia))
            (homOfLE (show i - 1 ≤ i by lia)) :=
        ComposableArrows.homMk₂ (homOfLE (show i - 1 - 1 - 1 ≤ i - 1 - 1 by lia)) (𝟙 _) (𝟙 _)
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have h₁ : (ComposableArrows.functorArrows ℤ 1 2 2).map φ = 𝟙 _ := Subsingleton.elim _ _
      have e : (ComposableArrows.functorArrows ℤ 0 1 2).map φ =
          ComposableArrows.twoδ₁Toδ₀ (homOfLE (show i - 1 - 1 - 1 ≤ i - 1 - 1 by lia))
            (homOfLE (show i - 1 - 1 ≤ i - 1 by lia)) _ rfl := Subsingleton.elim _ _
      have h₂ : X.ω₁.map ((ComposableArrows.functorArrows ℤ 0 1 2).map φ) ≫
          X.δ (homOfLE (show i - 1 - 1 - 1 ≤ i - 1 - 1 by lia))
            (homOfLE (show i - 1 - 1 ≤ i - 1 by lia)) = 0 := by
        rw [e]
        exact comp_distTriang_mor_zero₂₃ _ (X.triangle_distinguished _ _)
      have hF : (ComposableArrows.functorArrows ℤ 1 2 2 ⋙ X.ω₁).map φ = 𝟙 _ := by
        rw [Functor.comp_map, h₁]
        exact X.ω₁.map_id _
      have hnat := X.δ'.naturality φ
      rw [hF] at hnat
      change X.δ'.app _ ≫ _ = 0
      rw [(Category.id_comp _).symm.trans hnat]
      refine (Category.assoc _ _ _).trans ((congrArg _ (((shiftFunctor _ (1 : ℤ)).map_comp _ _
        ).symm.trans ((congrArg (shiftFunctor _ (1 : ℤ)).map h₂).trans
          (Functor.map_zero _ _ _)))).trans comp_zero)
    change X.complexD i ≫ X.complexD (i - 1) = 0
    simp only [Triangulated.SpectralObject.complexD, Triangulated.SpectralObject.complexX,
      Category.assoc]
    rw [← NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc, hδ,
      Functor.map_zero]
    exact zero_comp

/-- `n ↦ (-∞, n)`, the embedding `ℤ → (ℤ ∪ {-∞})[1]`.
See more: Lurie, Higher Algebra, Definition 1.2.2.9.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
def bottomArrows : ULift.{u} ℤ →o ArrowPoset (WithBot (ULift.{u} ℤ)) :=
  ⟨fun n => ⟨(⊥, WithBot.some n), bot_le⟩, fun _ _ h => ⟨le_rfl, WithBot.coe_le_coe.2 h⟩⟩

/-- The extension of a filtered object `X : N(ℤ) ⟶ C` to a `(ℤ ∪ {-∞})`-complex `X̄` with
`X̄(-∞, n) = X(n)` (HA Lemma 1.2.2.4); the spectral sequence of `X` is that of `X̄|ℤ`.
See more: Lurie, Higher Algebra, Definition 1.2.2.9.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
structure FilteredObject.GapExtension {C : SSet.{u}} (X : FilteredObject C) where
  /-- The complex `X̄ : N((ℤ ∪ {-∞})[1]) ⟶ C`. -/
  complex : nerve (ArrowPoset (WithBot (ULift.{u} ℤ))) ⟶ C
  /-- `X̄ ∈ Gap(ℤ ∪ {-∞}, C)`. -/
  isIComplex : IsIComplex complex
  /-- `X̄(-∞, -) = X`. -/
  restrict : nerveMap bottomArrows.monotone.functor ≫ complex = X

/-- The `ℤ`-complex `X̄|ℤ ∈ Gap(ℤ, C)` of a filtered object, whose spectral sequence
`{E_r^{p,q}, d_r}` (HA Construction 1.2.2.6) is the spectral sequence of the filtered object.
See more: Lurie, Higher Algebra, Definition 1.2.2.9.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
def FilteredObject.GapExtension.zComplex {C : SSet.{u}} {X : FilteredObject C}
    (E : X.GapExtension) : nerve (ArrowPoset (ULift.{u} ℤ)) ⟶ C :=
  nerveMap (ArrowPoset.map (⟨fun n => WithBot.some n, fun _ _ h => WithBot.coe_le_coe.2 h⟩ :
    ULift.{u} ℤ →o WithBot (ULift.{u} ℤ))).monotone.functor ≫ E.complex

/-- The *spectral sequence of a filtered object* `X`: the spectral sequence
`{E_r^{p,q}, d_r}_{r ≥ 1}` (HA Construction 1.2.2.6) of the `ℤ`-complex `X̄|ℤ`, read through its
boundary `b` (a spectral object of `hC`) and a homological `π : hC ⥤ A` with a shift sequence,
standing for the heart homology `π₀` of a t-structure (`π_n = π.shift (-n)`).
See more: Lurie, Higher Algebra, Definition 1.2.2.9.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
def FilteredObject.GapExtension.spectralSequence {X : FilteredObject C} (E : X.GapExtension)
    (b : ZComplexBoundary E.zComplex) {A : Type u'} [Category.{v'} A] [Abelian A]
    (π : hoFunctor.obj C ⥤ A) [π.IsHomological] [π.ShiftSequence ℤ] :
    SpectralSequence A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  b.spectralObject.spectralSequence π

end SSet
