import Canon.AlgebraicTopology.KTheory.Waldhausen.InfinityCategory
import Canon.AlgebraicTopology.KTheory.Waldhausen.PairInfty
import Canon.AlgebraicTopology.Quasicategory.Cocartesian
import Canon.InfinityCat.ClassifyingFibration

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

variable {E E' S : SSet.{u}}

/-- `F` is a *Cartesian transport* `η^* : E_t ⟶ E_s` along `η : s ⟶ t`: a homotopy `E_t × Δ¹ ⟶ E`
over `η` from `F` to the inclusion, made of `p`-Cartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8.
Catalogue: ht-def-pair-cartesian-fibration-and-pair-cocartesian-fibration. -/
def IsCartesianFibreTransport (p : E ⟶ S) (η : S _⦋1⦌)
    (F : fiber p (S.δ 0 η) ⟶ fiber p (S.δ 1 η)) : Prop :=
  ∃ H : fiber p (S.δ 0 η) ⊗ Δ[1] ⟶ E, H ≫ p = snd _ _ ≫ yonedaEquiv.symm η ∧
    ι₀ ≫ H = F ≫ pullback.fst _ _ ∧ ι₁ ≫ H = pullback.fst _ _ ∧
    ∀ d : (fiber p (S.δ 0 η)) _⦋0⦌, IsCartesianEdge p (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ H))

/-- `F` is a *coCartesian transport* `η_! : E_s ⟶ E_t` along `η : s ⟶ t`: a homotopy
`E_s × Δ¹ ⟶ E` over `η` from the inclusion to `F`, made of `p`-coCartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8.
Catalogue: ht-def-pair-cartesian-fibration-and-pair-cocartesian-fibration. -/
def IsCocartesianFibreTransport (p : E ⟶ S) (η : S _⦋1⦌)
    (F : fiber p (S.δ 1 η) ⟶ fiber p (S.δ 0 η)) : Prop :=
  ∃ H : fiber p (S.δ 1 η) ⊗ Δ[1] ⟶ E, H ≫ p = snd _ _ ≫ yonedaEquiv.symm η ∧
    ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
    ∀ d : (fiber p (S.δ 1 η)) _⦋0⦌, IsCocartesianEdge p (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ H))

/-- `sSet^(2)`: pairs `(V, U)` of a simplicial set `V` and a simplicial subset `U ⊆ V`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.17.
Catalogue: ht-not-the-category-of-pairs-of-simplicial-sets-sset-2. -/
structure SubcomplexPair where
  /-- the simplicial set `V` -/
  carrier : SSet.{u}
  /-- the simplicial subset `U ⊆ V` -/
  sub : carrier.Subcomplex

/-- `sSet^(2)` is a category: a map `(V, U) ⟶ (V', U')` is `f : V ⟶ V'` with `f(U) ⊆ U'`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.17.
Catalogue: ht-not-the-category-of-pairs-of-simplicial-sets-sset-2. -/
instance : Category SubcomplexPair.{u} where
  Hom P Q := {f : P.carrier ⟶ Q.carrier // P.sub ≤ Q.sub.preimage f}
  id _ := ⟨𝟙 _, fun _ _ h => h⟩
  comp f g := ⟨f.1 ≫ g.1, fun _ _ h => g.2 _ (f.2 _ h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The map `K ×_S E ⟶ E'` over `S` named by a vertex `v` of `T'`, `K = Δ⁰` at `r(v)`.
See more: Barwick, On the algebraic K-theory of higher categories, Proposition 3.18 (proof).
Catalogue: ht-con-the-pair-mapping-fibration-t-p-y. -/
def FunctorCategoryFibration.vertexMap {p : E ⟶ S} {q : E' ⟶ S}
    (T : FunctorCategoryFibration p q) (v : T.total _⦋0⦌) :
    pullback (yonedaEquiv.symm v ≫ T.proj) p ⟶ E' :=
  (show (Over.map p).obj ((Over.pullback p).obj (Over.mk (yonedaEquiv.symm v ≫ T.proj))) ⟶
    Over.mk q from T.representableBy.homEquiv (Over.homMk (yonedaEquiv.symm v) rfl :
      Over.mk (yonedaEquiv.symm v ≫ T.proj) ⟶ Over.mk T.proj)).left

namespace Pair

variable {X Y B : Pair.{u}}

/-- The fibre pair structure `X_s† = X† ×_S {s}` on `X_s`: a fibre edge is ingressive iff its image
in `X` is.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8.
Catalogue: ht-def-pair-cartesian-fibration-and-pair-cocartesian-fibration. -/
def fibreIngressive (p : X ⟶ B) (s : B.carrier _⦋0⦌) : PairStructure (fiber p.hom s) where
  mem e := X.ingressive.mem ((pullback.fst _ _ : fiber p.hom s ⟶ X.carrier).app _ e)
  equivalence_mem e he := X.ingressive.equivalence_mem _ (by
    have : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated) := he
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (Truncated.HomotopyCategory.congr_arrowMk_homMk
      (Edge.mk' ((pullback.fst _ _ : fiber p.hom s ⟶ X.carrier).app _ e)).toTruncated
      ((Edge.mk' e).map (pullback.fst _ _ : fiber p.hom s ⟶ X.carrier)).toTruncated rfl)
    rw [IsEquivalenceEdge, h, isIso_comp_left_iff, isIso_comp_right_iff]
    exact (Truncated.mapHomotopyCategory ((truncation 2).map _)).map_isIso
      (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated))
  comp_mem σ h₂ h₀ := by
    have := X.ingressive.comp_mem ((pullback.fst _ _ : fiber p.hom s ⟶ X.carrier).app _ σ)
    simp only [SimplicialObject.δ, ← NatTrans.naturality_apply] at this
    exact this h₂ h₀

/-- A *pair Cartesian fibration* `p : X ⟶ S♭`: a functor of pairs into a minimal pair that is a
Cartesian fibration, every `η^* : X_t ⟶ X_s` carrying ingressives to ingressives.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8.
Catalogue: ht-def-pair-cartesian-fibration-and-pair-cocartesian-fibration. -/
def Hom.IsPairCartesianFibration (p : X ⟶ B) : Prop :=
  (∀ e, B.ingressive.mem e → IsEquivalenceEdge e) ∧ IsCartesianFibration p.hom ∧
    ∀ (η : B.carrier _⦋1⦌) (F : fiber p.hom (B.carrier.δ 0 η) ⟶ fiber p.hom (B.carrier.δ 1 η)),
      IsCartesianFibreTransport p.hom η F → ∀ e, (fibreIngressive p (B.carrier.δ 0 η)).mem e →
        (fibreIngressive p (B.carrier.δ 1 η)).mem (F.app _ e)

/-- A *pair coCartesian fibration* `p : X ⟶ S♭` (`pᵒᵖ` is pair Cartesian): a coCartesian
fibration into a minimal pair, every `η_! : X_s ⟶ X_t` carrying ingressives to ingressives.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8.
Catalogue: ht-def-pair-cartesian-fibration-and-pair-cocartesian-fibration. -/
def Hom.IsPairCocartesianFibration (p : X ⟶ B) : Prop :=
  (∀ e, B.ingressive.mem e → IsEquivalenceEdge e) ∧ IsCocartesianFibration p.hom ∧
    ∀ (η : B.carrier _⦋1⦌) (F : fiber p.hom (B.carrier.δ 1 η) ⟶ fiber p.hom (B.carrier.δ 0 η)),
      IsCocartesianFibreTransport p.hom η F → ∀ e, (fibreIngressive p (B.carrier.δ 1 η)).mem e →
        (fibreIngressive p (B.carrier.δ 0 η)).mem (F.app _ e)

/-- The functor `F : S ⟶ Pair∞` *classifies* the pair coCartesian fibration `p : X ⟶ S`: the functor
`S ⟶ Cat∞` under it classifies `p`, by an equivalence `e` over `S` from the elements of `F` to `X`,
and an edge of a pair `F(s)` is ingressive exactly when `e` takes it to an ingressive edge of `X`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.10.
Catalogue: ht-def-classifying-functor-of-a-pair-co-cartesian-fibration. -/
def Hom.IsCoclassifiedBy (p : X ⟶ B)
    (F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier ⟶ ComplementaryLemmas.PairInfty.{u}) : Prop :=
  Hom.IsPairCocartesianFibration p ∧
    ∃ e : InfinityCat.catElements (F ≫ ComplementaryLemmas.PairInfty.forget) ⟶ X.carrier,
      InfinityCat.IsClassifyingEquivalence (F ≫ ComplementaryLemmas.PairInfty.forget) p.hom e ∧
        ∀ (s : B.carrier _⦋0⦌) (a : (ComplementaryLemmas.PairInfty.obj (F.app _ ⟨s⟩)).carrier _⦋1⦌),
          (ComplementaryLemmas.PairInfty.obj (F.app _ ⟨s⟩)).ingressive.mem a ↔
            X.ingressive.mem (e.app _ ((InfinityCat.catElements.inclusion _ s).app _ a))

/-- The functor `F : Sᵒᵖ ⟶ Pair∞` *classifies* the pair Cartesian fibration `p : X ⟶ S`: its
opposite, with the values `F(s)ᵒᵖ`, classifies the pair coCartesian fibration `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.10.
Catalogue: ht-def-classifying-functor-of-a-pair-co-cartesian-fibration. -/
def Hom.IsClassifiedBy (p : X ⟶ B)
    (F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier.op ⟶ ComplementaryLemmas.PairInfty.{u}) : Prop :=
  Hom.IsPairCartesianFibration p ∧
    ∃ G, ComplementaryLemmas.IsOppositeDiagram F G ∧ Hom.IsCoclassifiedBy (ComplementaryLemmas.pairOpMap p) G

/-- Squares `(ψ, φ)` of `O(Pair)` whose `ψ` carries `E`-edges (Cartesian or coCartesian) to
`E`-edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.12.
Catalogue: ht-not-the-subcategories-pair-cart-and-pair-cocart-of-o-pair. -/
def markedSquares (E : ∀ {X B : SSet.{u}}, (X ⟶ B) → X _⦋1⦌ → Prop) :
    MorphismProperty (Arrow Pair.{u}) := fun f g φ =>
  ∀ e, E f.hom.hom e → E g.hom.hom (φ.left.hom.app _ e)

/-- `E`-preserving squares contain the identities and are closed under composition.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.12.
Catalogue: ht-not-the-subcategories-pair-cart-and-pair-cocart-of-o-pair. -/
instance (E : ∀ {X B : SSet.{u}}, (X ⟶ B) → X _⦋1⦌ → Prop) :
    (markedSquares E).IsMultiplicative where
  id_mem _ _ h := h
  comp_mem _ _ hf hg e he := hg _ (hf e he)

/-- `Pair^cart∞ ⊆ O(Pair)`: pair Cartesian fibrations, squares preserving Cartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.12.
Catalogue: ht-not-the-subcategories-pair-cart-and-pair-cocart-of-o-pair. -/
abbrev PairCart : Type (u + 1) := ObjectProperty.FullSubcategory
  fun f : WideSubcategory (markedSquares.{u} fun p e => IsCartesianEdge p e) =>
    Hom.IsPairCartesianFibration f.obj.hom

/-- `Pair^cocart∞ ⊆ O(Pair)`: pair coCartesian fibrations, squares preserving coCartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.12.
Catalogue: ht-not-the-subcategories-pair-cart-and-pair-cocart-of-o-pair. -/
abbrev PairCocart : Type (u + 1) := ObjectProperty.FullSubcategory
  fun f : WideSubcategory (markedSquares.{u} fun p e => IsCocartesianEdge p e) =>
    Hom.IsPairCocartesianFibration f.obj.hom

/-- Maps over `B` carrying `E`-edges (Cartesian or coCartesian) to `E`-edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
def markedOver (B : Pair.{u}) (E : ∀ {X B : SSet.{u}}, (X ⟶ B) → X _⦋1⦌ → Prop) :
    MorphismProperty (Over B) := fun f g φ => ∀ e, E f.hom.hom e → E g.hom.hom (φ.left.hom.app _ e)

/-- `E`-preserving maps over `B` contain the identities and are closed under composition.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
instance (B : Pair.{u}) (E : ∀ {X B : SSet.{u}}, (X ⟶ B) → X _⦋1⦌ → Prop) :
    (markedOver B E).IsMultiplicative where
  id_mem _ _ h := h
  comp_mem _ _ hf hg e he := hg _ (hf e he)

/-- `(Pair^cart∞/S)₀ ⊆ (Pair∞^Δ)₀ ↓ S♭`: pair Cartesian fibrations over `S`, maps preserving
Cartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
abbrev PairCartOver (S : SSet.{u}) [S.Quasicategory] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    fun f : WideSubcategory (markedOver (minimal S) fun p e => IsCartesianEdge p e) =>
      Hom.IsPairCartesianFibration f.obj.hom

/-- `(Pair^cocart∞/S)₀ ⊆ (Pair∞^Δ)₀ ↓ S♭`: pair coCartesian fibrations over `S`, maps preserving
coCartesian edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
abbrev PairCocartOver (S : SSet.{u}) [S.Quasicategory] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    fun f : WideSubcategory (markedOver (minimal S) fun p e => IsCocartesianEdge p e) =>
      Hom.IsPairCocartesianFibration f.obj.hom

/-- The functor `X_s ⟶ Y_s` of fibres induced by a map `X ⟶ Y` over `B`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
def overFibreMap {Y Z : Over B} (φ : Y ⟶ Z) (s : B.carrier _⦋0⦌) :
    fiber Y.hom.hom s ⟶ fiber Z.hom.hom s :=
  pullback.lift (pullback.fst _ _ ≫ φ.left.hom) (pullback.snd _ _) (by
    rw [Category.assoc, show φ.left.hom ≫ Z.hom.hom = Y.hom.hom from congrArg Hom.hom (Over.w φ)]
    exact pullback.condition)

/-- `w`: the fibrewise equivalences of pairs over `B`, maps with every `X_s ⟶ Y_s` a weak
equivalence of pairs (Pr. 1.20, Cor. 1.20.2): a categorical equivalence that is strict, a fibre
edge being ingressive iff its image is. `w(Pair^cart∞/S)₀` is its restriction to `PairCartOver S`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.14.
Catalogue: ht-not-fibers-pair-cart-s-pair-cocart-s-and-the-1-categories-of-pai. -/
def fibrewiseEquivalence (B : Pair.{u}) : MorphismProperty (Over B) := fun Y Z φ =>
  ∀ s, IsCategoricalEquivalence (overFibreMap φ s) ∧
    ∀ a, (fibreIngressive Y.hom s).mem a ↔
      (fibreIngressive Z.hom s).mem ((overFibreMap φ s).app _ a)

/-- The *pair mapping fibration* `T_p Y ⊆ T'_p Y`: the vertices `(s, φ)` of `T'_p Y` whose
`φ : X_s ⟶ Y` is a functor of pairs, and the simplices between them.
See more: Barwick, On the algebraic K-theory of higher categories, Proposition 3.18 (proof).
Catalogue: ht-con-the-pair-mapping-fibration-t-p-y. -/
def pairMappingFibration (p : X ⟶ B) (q : Y ⟶ B) (T : FunctorCategoryFibration p.hom q.hom) :
    T.total.Subcomplex :=
  T.total.fullSubcomplex fun v => ∀ e : (pullback (yonedaEquiv.symm v ≫ T.proj) p.hom) _⦋1⦌,
    X.ingressive.mem ((pullback.snd (yonedaEquiv.symm v ≫ T.proj) p.hom).app _ e) →
      Y.ingressive.mem ((T.vertexMap v).app _ e)

/-- A *Waldhausen Cartesian fibration*: a pair Cartesian fibration with Waldhausen fibres `X_s`
and exact functors `η^* : X_t ⟶ X_s`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.20.
Catalogue: ht-def-waldhausen-cartesian-fibration. -/
def Hom.IsWaldhausenCartesianFibration (p : X ⟶ B) : Prop :=
  Hom.IsPairCartesianFibration p ∧ (∀ s, (fibreIngressive p s).IsWaldhausen) ∧
    ∀ (η : B.carrier _⦋1⦌) (F : fiber p.hom (B.carrier.δ 0 η) ⟶ fiber p.hom (B.carrier.δ 1 η)),
      IsCartesianFibreTransport p.hom η F → (fibreIngressive p _).IsExact F

/-- A *Waldhausen coCartesian fibration*: a pair coCartesian fibration with Waldhausen fibres
`X_s` and exact functors `η_! : X_s ⟶ X_t`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.20.
Catalogue: ht-def-waldhausen-cocartesian-fibration. -/
def Hom.IsWaldhausenCocartesianFibration (p : X ⟶ B) : Prop :=
  Hom.IsPairCocartesianFibration p ∧ (∀ s, (fibreIngressive p s).IsWaldhausen) ∧
    ∀ (η : B.carrier _⦋1⦌) (F : fiber p.hom (B.carrier.δ 1 η) ⟶ fiber p.hom (B.carrier.δ 0 η)),
      IsCocartesianFibreTransport p.hom η F → (fibreIngressive p _).IsExact F

/-- The functor `X_s ⟶ Y_{φ(s)}` of fibres induced by a square `(ψ, φ) : (X ⟶ S) ⟶ (Y ⟶ T)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.23.
Catalogue: ht-not-wald-cart-and-wald-cocart-the-subcategories-of-waldhausen-co. -/
def fibreMap {f g : Arrow Pair.{u}} (φ : f ⟶ g) (s : f.right.carrier _⦋0⦌) :
    fiber f.hom.hom s ⟶ fiber g.hom.hom (φ.right.hom.app _ s) :=
  pullback.lift (pullback.fst _ _ ≫ φ.left.hom) (pullback.snd _ _) (by
    rw [Category.assoc, show φ.left.hom ≫ g.hom.hom = f.hom.hom ≫ φ.right.hom from
      congrArg Hom.hom (Arrow.w φ), ← Category.assoc, pullback.condition, Category.assoc,
      const_comp])

/-- Squares `(ψ, φ)` of `O(Pair)` inducing exact functors `X_s ⟶ Y_{φ(s)}` for every vertex `s`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.23.
Catalogue: ht-not-wald-cart-and-wald-cocart-the-subcategories-of-waldhausen-co. -/
def exactSquares : MorphismProperty (Arrow Pair.{u}) := fun f _ φ =>
  ∀ s, (fibreIngressive f.hom s).IsExact (fibreMap φ s)

/-- Exact squares contain the identities and are closed under composition.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.23.
Catalogue: ht-not-wald-cart-and-wald-cocart-the-subcategories-of-waldhausen-co. -/
instance : exactSquares.{u}.IsMultiplicative where
  id_mem f s := by
    have h : fibreMap (𝟙 f) s = 𝟙 _ := by
      apply pullback.hom_ext
      · unfold fibreMap
        rw [pullback.lift_fst]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · unfold fibreMap
        rw [pullback.lift_snd]
        exact (Category.id_comp _).symm
    rw [h]
    exact And.intro (fun _ hz => hz) (fun _ _ hσ _ => hσ)
  comp_mem {f g k} φ ψ hφ hψ s := by
    have h : fibreMap (φ ≫ ψ) s = fibreMap φ s ≫ fibreMap ψ (φ.right.hom.app _ s) := by
      apply pullback.hom_ext
      · simp only [fibreMap, pullback.lift_fst]
        erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        rfl
      · simp only [fibreMap, pullback.lift_snd]
        erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    obtain ⟨hF₁, hF₂⟩ := hφ s
    obtain ⟨hG₁, hG₂⟩ := hψ (φ.right.hom.app _ s)
    rw [h]
    refine And.intro (fun z hz => hG₁ _ (hF₁ z hz))
      (fun σ₁ σ₂ hσ hi => hG₂ _ _ (hF₂ σ₁ σ₂ hσ hi) ?_)
    have nat : ∀ {A A' : SSet.{u}} (h : A ⟶ A') (y : A _⦋2⦌),
        h.app _ (A.δ 2 y) = A'.δ 2 (h.app _ y) := fun h y => NatTrans.naturality_apply h _ y
    have key₀ : fibreMap φ s ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.left.hom :=
      pullback.lift_fst _ _ _
    have key : ∀ x : (fiber f.hom.hom s) _⦋2⦌,
        (pullback.fst _ _ : fiber g.hom.hom _ ⟶ _).app _ ((fibreMap φ s).app _ x) =
          φ.left.hom.app _ ((pullback.fst _ _ : fiber f.hom.hom s ⟶ _).app _ x) := fun x =>
      congrArg (fun F => F.app _ x) key₀
    have h2 := φ.left.map_ingressive _ hi
    rw [nat, nat, ← key, ← nat] at h2
    exact h2

/-- `Wald^cart∞ ⊆ Pair^cart∞`: Waldhausen Cartesian fibrations, squares preserving Cartesian edges
and inducing exact functors on fibres.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.23.
Catalogue: ht-not-wald-cart-and-wald-cocart-the-subcategories-of-waldhausen-co. -/
abbrev WaldCart : Type (u + 1) := ObjectProperty.FullSubcategory
  fun f : WideSubcategory (markedSquares.{u} (fun p e => IsCartesianEdge p e) ⊓ exactSquares) =>
    Hom.IsWaldhausenCartesianFibration f.obj.hom

/-- `Wald^cocart∞ ⊆ Pair^cocart∞`: Waldhausen coCartesian fibrations, squares preserving
coCartesian edges and inducing exact functors on fibres.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 3.23.
Catalogue: ht-not-wald-cart-and-wald-cocart-the-subcategories-of-waldhausen-co. -/
abbrev WaldCocart : Type (u + 1) := ObjectProperty.FullSubcategory
  fun f : WideSubcategory (markedSquares.{u} (fun p e => IsCocartesianEdge p e) ⊓ exactSquares) =>
    Hom.IsWaldhausenCocartesianFibration f.obj.hom

end Pair

end SSet
