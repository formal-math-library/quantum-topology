import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Sites.Affine
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Sheafification on small sites without fibre products

Let `P` be a property of morphisms of schemes that passes to open subschemes of the source, and `J`
a topology on the `P`-schemes over `X` for which open coverings are coverings. Then the affine
objects are dense, with one-hypercovers, also when the site has no fibre products (as for the
syntomic topology). If `P` implies locally of finite type, sheafification exists.
-/

noncomputable section

universe u

open CategoryTheory Opposite Limits MorphismProperty AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SmallSite

variable (P : MorphismProperty Scheme.{u}) {X : Scheme.{u}} (J : GrothendieckTopology (P.Over ⊤ X))

/-- The affine `P`-schemes over `X` in the `P`-schemes over `X`. -/
abbrev affineInclusion (X : Scheme.{u}) : P.CostructuredArrow ⊤ Scheme.Spec X ⥤ P.Over ⊤ X :=
  CostructuredArrow.toOver P Scheme.Spec X

/-- Open subschemes of `P`-schemes are `P`-schemes, and open coverings are coverings. -/
class HasOpenCovers : Prop where
  comp_mem {U' U : Scheme.{u}} (i : U' ⟶ U) [IsOpenImmersion i] (f : U ⟶ X) : P f → P (i ≫ f)
  ofArrows_mem (U : P.Over ⊤ X) {ι : Type u} (V : ι → P.Over ⊤ X) (g : ∀ i, V i ⟶ U)
    [∀ i, IsOpenImmersion (g i).left] (h : ∀ x : U.left, ∃ i, x ∈ Set.range (g i).left) :
    Sieve.ofArrows V g ∈ J U

variable [HasOpenCovers P J]

variable {P} in
/-- An affine open of a `P`-scheme over `X`, as an affine `P`-scheme over `X`. -/
def piece (U : P.Over ⊤ X) (W : U.left.affineOpens) : P.CostructuredArrow ⊤ Scheme.Spec X :=
  Scheme.affineOverMk (W.2.fromSpec ≫ U.hom) (HasOpenCovers.comp_mem J _ _ U.prop)

variable {P} in
/-- The inclusion of an affine open. -/
def pieceι (U : P.Over ⊤ X) (W : U.left.affineOpens) :
    (affineInclusion P X).obj (piece J U W) ⟶ U :=
  Over.homMk W.2.fromSpec rfl trivial

variable {P} in
instance isOpenImmersion_pieceι (U : P.Over ⊤ X) (W : U.left.affineOpens) :
    IsOpenImmersion (pieceι J U W).left :=
  inferInstanceAs (IsOpenImmersion W.2.fromSpec)

variable {P} in
/-- The image of the inclusion of an affine open is that open. -/
theorem range_pieceι (U : P.Over ⊤ X) (W : U.left.affineOpens) :
    Set.range (pieceι J U W).left = W.1 :=
  W.2.range_fromSpec

variable {P} in
/-- The inclusion of an affine open into a larger one. -/
def pieceMap (U : P.Over ⊤ X) {W W' : U.left.affineOpens} (h : W'.1 ≤ W.1) :
    piece J U W' ⟶ piece J U W :=
  CostructuredArrow.homMk (U.left.presheaf.map (homOfLE h).op).op trivial
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ U.hom) (W.2.map_fromSpec W'.2 (homOfLE h).op)))

variable {P} in
/-- The inclusions of affine opens are compatible. -/
theorem pieceMap_pieceι (U : P.Over ⊤ X) {W W' : U.left.affineOpens} (h : W'.1 ≤ W.1) :
    (affineInclusion P X).map (pieceMap J U h) ≫ pieceι J U W = pieceι J U W' := by
  refine Over.Hom.ext ?_
  rw [MorphismProperty.Comma.comp_left]
  exact W.2.map_fromSpec W'.2 (homOfLE h).op

variable {P} in
/-- The affine opens of an object cover it. -/
theorem ofArrows_pieceι_mem (U : P.Over ⊤ X) :
    Sieve.ofArrows (fun W ↦ (affineInclusion P X).obj (piece J U W)) (pieceι J U) ∈ J U := by
  refine HasOpenCovers.ofArrows_mem U _ (pieceι J U) fun x ↦ ?_
  obtain ⟨W, hW, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    U.left.isBasis_affineOpens (show x ∈ (⊤ : U.left.Opens) from trivial)
  exact ⟨⟨W, hW⟩, by rw [range_pieceι]; exact hx⟩

/-- The affine objects are dense. -/
instance isCoverDense : (affineInclusion P X).IsCoverDense J where
  is_cover U := by
    refine J.superset_covering ?_ (ofArrows_pieceι_mem J U)
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨W⟩
    exact ⟨⟨piece J U W, 𝟙 _, pieceι J U W, Category.id_comp _⟩⟩

/-- The topology on the affine objects. -/
abbrev affineTopology : GrothendieckTopology (P.CostructuredArrow ⊤ Scheme.Spec X) :=
  (affineInclusion P X).inducedTopology J

variable {P} in
instance mono_pieceι (U : P.Over ⊤ X) (W : U.left.affineOpens) : Mono (pieceι J U W) :=
  ⟨fun f g h ↦ Over.Hom.ext ((cancel_mono (pieceι J U W).left).1 (by
    rw [← MorphismProperty.Comma.comp_left, h, MorphismProperty.Comma.comp_left]))⟩

variable {P} in
/-- A map of `P`-schemes over `X` that sends an affine open into an affine open restricts to
them. -/
theorem exists_pieceMap {V U : P.Over ⊤ X} (q : V ⟶ U) {A : V.left.affineOpens}
    {W : U.left.affineOpens} (h : A.1 ≤ q.left ⁻¹ᵁ W.1) :
    ∃ g : piece J V A ⟶ piece J U W,
      (affineInclusion P X).map g ≫ pieceι J U W = pieceι J V A ≫ q := by
  have e := W.2.SpecMap_appLE_fromSpec q.left A.2 h
  refine ⟨CostructuredArrow.homMk (q.left.appLE W.1 A.1 h).op trivial
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) e).trans
      ((Category.assoc _ _ _).trans (congrArg (A.2.fromSpec ≫ ·) (Over.w q))))), ?_⟩
  refine Over.Hom.ext ?_
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  exact e

/-- Every object has a one-hypercover by affine objects. -/
instance isOneHypercoverDense :
    Functor.IsOneHypercoverDense.{u} (affineInclusion P X) (affineTopology P J) J where
  nonempty_oneHypercoverDenseData U := ⟨{
    I₀ := U.left.affineOpens
    X := piece J U
    f := pieceι J U
    I₁ W₁ W₂ := {W : U.left.affineOpens // W.1 ≤ W₁.1 ∧ W.1 ≤ W₂.1}
    Y _ _ W := piece J U W.1
    p₁ _ _ W := pieceMap J U W.2.1
    p₂ _ _ W := pieceMap J U W.2.2
    w _ _ W := by rw [pieceMap_pieceι, pieceMap_pieceι]
    mem₀ := ofArrows_pieceι_mem J U
    mem₁₀ W₁ W₂ W₀ p₁ p₂ h := by
      let V := (affineInclusion P X).obj W₀
      let q : V ⟶ U := (affineInclusion P X).map p₁ ≫ pieceι J U W₁
      let I := {A : V.left.affineOpens // ∃ W : U.left.affineOpens, W.1 ≤ W₁.1 ∧ W.1 ≤ W₂.1 ∧
        A.1 ≤ q.left ⁻¹ᵁ W.1}
      rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
      refine J.superset_covering ?_ (HasOpenCovers.ofArrows_mem V
        (fun A : I ↦ (affineInclusion P X).obj (piece J V A.1)) (fun A ↦ pieceι J V A.1)
        fun x ↦ ?_)
      · rw [Sieve.ofArrows, Sieve.generate_le_iff]
        rintro _ _ ⟨A, W, h₁, h₂, hA⟩
        obtain ⟨g, hg⟩ := exists_pieceMap J q hA
        refine ⟨piece J V A, (affineInclusion P X).preimage (pieceι J V A), 𝟙 _,
          ⟨⟨W, h₁, h₂⟩, g, ?_, ?_⟩, by rw [Functor.map_preimage, Category.id_comp]⟩
        · refine (affineInclusion P X).map_injective ((cancel_mono (pieceι J U W₁)).1 ?_)
          rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Category.assoc,
            Category.assoc, pieceMap_pieceι, hg]
        · refine (affineInclusion P X).map_injective ((cancel_mono (pieceι J U W₂)).1 ?_)
          rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Category.assoc,
            Category.assoc, pieceMap_pieceι, hg, ← h]
      · have hx₁ : q.left x ∈ W₁.1 := by
          rw [← SetLike.mem_coe, ← range_pieceι J U W₁]
          exact ⟨((affineInclusion P X).map p₁).left x, rfl⟩
        have hx₂ : q.left x ∈ W₂.1 := by
          rw [← SetLike.mem_coe, ← range_pieceι J U W₂]
          exact ⟨((affineInclusion P X).map p₂).left x, by rw [show q = _ from h]; rfl⟩
        obtain ⟨W, hW, hxW, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
          U.left.isBasis_affineOpens (show q.left x ∈ W₁.1 ⊓ W₂.1 from ⟨hx₁, hx₂⟩)
        obtain ⟨A, hA, hxA, hAle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
          V.left.isBasis_affineOpens (show x ∈ q.left ⁻¹ᵁ W from hxW)
        exact ⟨⟨⟨A, hA⟩, ⟨W, hW⟩, hle.trans inf_le_left, hle.trans inf_le_right, hAle⟩,
          by rw [range_pieceι]; exact hxA⟩ }⟩

variable {P} in
/-- The affine objects form an essentially small category if `P` implies locally of finite type. -/
theorem essentiallySmall (h : P ≤ @LocallyOfFiniteType) :
    EssentiallySmall.{u} (P.CostructuredArrow ⊤ Scheme.Spec X) :=
  have := essentiallySmall_costructuredArrow_Spec (X := X) @LocallyOfFiniteType le_rfl
  essentiallySmall_of_fully_faithful
    (Comma.changeProp Scheme.Spec (Functor.fromPUnit.{0} X) h le_rfl le_rfl)

section

universe u'

variable (A : Type u') [Category.{u} A] {FA : A → A → Type*} {CD : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Sheafification on an essentially small site. -/
theorem hasSheafify_of_essentiallySmall {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (K : GrothendieckTopology C) : HasSheafify K A ∧ K.WEqualsLocallyBijective A :=
  ⟨hasSheafifyEssentiallySmallSite.{u} _ _, .ofEssentiallySmall _⟩

variable [EssentiallySmall.{u} (P.CostructuredArrow ⊤ Scheme.Spec X)]

/-- Presheaves on the site can be sheafified, and the locally bijective maps of presheaves are
those that sheafification inverts. -/
theorem hasSheafify : HasSheafify J A ∧ J.WEqualsLocallyBijective A := by
  obtain ⟨_, _⟩ := hasSheafify_of_essentiallySmall A (affineTopology P J)
  have : ((affineInclusion P X).sheafPushforwardContinuous A
      (affineTopology P J) J).IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  exact ⟨Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (affineTopology P J) J
    (affineInclusion P X), .transport _ _ _ (Functor.IsDenseSubsite.coverPreserving
      (affineTopology P J) _ (affineInclusion P X))⟩

end

end ComplementaryLemmas.SmallSite
