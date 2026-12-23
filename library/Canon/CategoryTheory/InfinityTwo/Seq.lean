import Canon.CategoryTheory.InfinityTwo.Functor
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.Comma.Over.Pullback

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- `p` is a Cartesian fibration: an inner fibration in which every edge `f` of `B` ending at
`p(y)` has a `p`-Cartesian lift (`SSet.IsCartesianEdge`) ending at `y`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §5.3.1.
Catalogue: ht-con-the-object-seqext-1-cat-of-1-cat-op. -/
def IsCartesianFibration {X B : SSet.{u}} (p : X ⟶ B) : Prop :=
  InnerFibration p ∧ ∀ (y : X _⦋0⦌) (f : B _⦋1⦌), B.δ 0 f = p.app _ y →
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ p.app _ e = f ∧ IsCartesianEdge p e

/-- `Cart_{/C}`: Cartesian fibrations over `C` and maps over `C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §5.3.1.
Catalogue: ht-con-the-object-seqext-1-cat-of-1-cat-op. -/
abbrev CartOver (C : SSet.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : Over C => IsCartesianFibration Y.hom

/-- A map of `Cart_{/C}` is a map of `(Cart_{/C})^strict`: it preserves Cartesian edges.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.3.
Catalogue: ht-con-explicit-description-of-seqext-n-2-cat. -/
def CartOver.IsStrict {C : SSet.{u}} {Y Z : CartOver C} (f : Y ⟶ Z) : Prop :=
  ∀ e, IsCartesianEdge Y.obj.hom e → IsCartesianEdge Z.obj.hom (f.hom.left.app _ e)

/-- The fibre `Y ×_C {c}` over a vertex `c`, as a functor on `Cart_{/C}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.3.
Catalogue: ht-con-explicit-description-of-seqext-n-2-cat. -/
noncomputable def CartOver.fibre (C : SSet.{u}) (c : C _⦋0⦌) : CartOver C ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ Over.pullback (yonedaEquiv.symm c) ⋙ Over.forget _

end SSet

namespace CategoryTheory.SimplicialObject

/-- `Seq_n`, `S ↦ Seq_n(S)`: evaluation at `[n]`; `Seq₀(S) = S^Spc` is the space of objects.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.1.3, prose.
Catalogue: ht-con-seq-0-s-and-seq-1-s-for-an-2-category-s. -/
def seq (n : ℕ) : SimplicialObject SSet.{u} ⥤ SSet.{u} := (evaluation _ _).obj (op ⦋n⦌)

/-- `Seq₁(S) → Seq₀(S) × Seq₀(S)`, a 1-morphism `α : s₀ → s₁` to `(s₀, s₁)`; its homotopy
fibres are the `homCategory`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.1.3, prose.
Catalogue: ht-con-seq-0-s-and-seq-1-s-for-an-2-category-s. -/
def seqOneEndpoints (E : SimplicialObject SSet.{u}) : E _⦋1⦌ ⟶ E _⦋0⦌ ⊗ E _⦋0⦌ :=
  lift (E.δ 1) (E.δ 0)

/-- The row `m ↦ Seq_m(S)_0` of the complete Segal space `S^{1-Cat}`: it is `S_{1-Cat}` as a
quasi-category ONLY at Reedy-fibrant `S` — at `S = const J` it is two discrete points and at
`N(chaotic Λ[2,1]_•)` it is `Λ[2,1]`, not a quasi-category; the module's model of `S_{1-Cat}` in
general is `underlyingOneCatDiagonal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.2.1, prose.
Catalogue: ht-con-the-extended-simplicial-category-seq-bullet-ext-s-of-an-2-ca. -/
def underlyingQCat : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (whiskering SSet.{u} (Type u)).obj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))

/-- `L : Spc^{Δᵒᵖ} → 1-Cat`, the left Kan extension of `[n] ↦ Δ[n]` along Yoneda: the coend
`∫ⁿ X_n × Δ[n]`, i.e. the diagonal `k ↦ X_{k,k}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §1.3.2.
Catalogue: ht-con-left-adjoint-l-of-the-functor-seq-bullet. -/
def diagonalFunctor : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  Functor.uncurry (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := Type u) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- `S_{1-Cat}` as a simplicial set: `L(Seq_•(S)^Spc)` up to weak categorical equivalence, `L`
(`diagonalFunctor`) of the levelwise core `Seq_•(S)^Spc = Seq_•(S_{1-Cat})`, i.e. the diagonal
`k ↦ (Seq_k(S)^Spc)_k`; not a quasi-category in general. At a space `S = const K` it is `K^Spc`,
not the discrete row.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §2.2.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §1.3.2.
Catalogue: ht-con-the-functor-seqext. -/
def underlyingOneCatDiagonal : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (whiskering SSet.{u} SSet.{u}).obj SSet.coreFunctor ⋙ diagonalFunctor

/-- The simplicial set of the maps between two simplicial objects in simplicial sets that commute
with the simplicial operators on the nose: the end `∫_n Fun(X_n, Y_n)` of the levelwise mapping
spaces. Mathlib has another enrichment of simplicial objects in simplicial sets as an instance. -/
noncomputable def strictMaps (X Y : SimplicialObject SSet.{u}) : SSet.{u} :=
  Enriched.FunctorCategory.enrichedHom SSet.{u} X Y

/-- The ∞-category of maps from `X` to `Y` in `Funct(Δᵒᵖ, 1-Cat)`, for a Joyal–Reedy fibrant `Y`.
Every simplicial ∞-category is equivalent to a Joyal–Reedy fibrant one, and then all maps to it are
strict up to equivalence. To other targets there can be maps that no strict map represents, so the
hypothesis on `Y` is needed, although the formula does not use it.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.1.1.
Catalogue: ht-def-the-2-category-2-cat-of-2-categories-via-seqext. -/
noncomputable def innerMappingSpace (X Y : SimplicialObject SSet.{u})
    (_hY : Y.IsJoyalReedyFibrant) : SSet.{u} :=
  strictMaps X Y

/-- `Seqext_n(1 - Cat) := Cart_{/[n]ᵒᵖ}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §5.3.1.
Catalogue: ht-con-the-object-seqext-1-cat-of-1-cat-op. -/
abbrev seqExtOneCat (n : ℕ) : Type (u + 1) := SSet.CartOver (SSet.opFunctor.obj Δ[n])

/-- An object `(S, C)` of `2-Cat^Pair`: `C ⊆ S_{1-Cat}` 1-full with `C^Spc = S^Spc`, given by
its 1-morphisms (all invertible ones, closed under composition and invertible 2-morphisms).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.1.
Catalogue: ht-def-the-category-of-pairs-2-cat-pair. -/
structure TwoCatPair where
  /-- `S`. -/
  S : InfinityTwoCat.{u}
  /-- The 1-morphisms of `C`. -/
  adm : (S.obj _⦋1⦌) _⦋0⦌ → Prop
  adm_of_isInvertiblePoint (α : (S.obj _⦋1⦌) _⦋0⦌) : S.obj.IsInvertiblePoint α → adm α
  adm_comp (σ : (S.obj _⦋2⦌) _⦋0⦌) : adm ((S.obj.δ 2).app _ σ) → adm ((S.obj.δ 0).app _ σ) →
    adm ((S.obj.δ 1).app _ σ)
  adm_of_vertexIso (α β : (S.obj _⦋1⦌) _⦋0⦌) : (S.obj _⦋1⦌).VertexIso α β → adm α → adm β

/-- `2-Cat^Pair`: morphisms `(S₁, C₁) → (S₂, C₂)` are functors `S₁ → S₂` sending `C₁` into `C₂`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.1.
Catalogue: ht-def-the-category-of-pairs-2-cat-pair. -/
instance : Category TwoCatPair.{u} where
  Hom P Q := {f : P.S ⟶ Q.S // ∀ α, P.adm α → Q.adm ((f.hom.app (op ⦋1⦌)).app (op ⦋0⦌) α)}
  id P := ⟨𝟙 P.S, fun _ h => h⟩
  comp f g := ⟨f.1 ≫ g.1, fun α h => g.2 _ (f.2 α h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `OblvSubcat : 2-Cat^Pair → 2-Cat`, `(S, C) ↦ S`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.1.
Catalogue: ht-def-the-category-of-pairs-2-cat-pair. -/
def TwoCatPair.oblvSubcat : TwoCatPair.{u} ⥤ InfinityTwoCat.{u} where
  obj P := P.S
  map f := f.1

/-- An edge `v` of `X₀` is admissible through `e : S_{1-Cat} → X₀`: it is equivalent in `X₀`
(isomorphic in the arrow category of `ho(X₀)`) to the image `e(w)` of an edge `w` of
`L(Seq_•(S)^Spc)`, an invertible 2-morphism `α ⇒ β` of `Seq₁(S)` whose source `α` lies in `C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
def AdmEdge {E : SimplicialObject SSet.{u}} {Y : SSet.{u}} (e : underlyingOneCatDiagonal.obj E ⟶ Y)
    (adm : (E _⦋1⦌) _⦋0⦌ → Prop) (v : Y _⦋1⦌) : Prop :=
  ∃ w : (underlyingOneCatDiagonal.obj E) _⦋1⦌, adm ((E _⦋1⦌).δ 1 w.1) ∧
    Nonempty ((Arrow.mk (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (e.app _ w)).toTruncated) : Arrow (SSet.hoFunctor.obj Y)) ≅
      Arrow.mk (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' v).toTruncated))

/-- `SeqPair_n(S, C) ⊆ Seqext_n(S) = X_n`: simplices whose vertical 1-morphisms (images under the
vertices `[0] → [n]` in `X₀`) lie in `C`, read through `e : S_{1-Cat} → X₀`: a vertical arrow is
admissible when it is equivalent in `X₀` to the image of an admissible one (`AdmEdge`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
def pairSubcomplex {E X : SimplicialObject SSet.{u}} (e : underlyingOneCatDiagonal.obj E ⟶ X _⦋0⦌)
    (adm : (E _⦋1⦌) _⦋0⦌ → Prop) (n : SimplexCategoryᵒᵖ) : (X.obj n).Subcomplex where
  obj U := {σ | ∀ (i : Fin (n.unop.len + 1)) (f : ⦋1⦌ ⟶ U.unop), AdmEdge e adm
    ((X.map (SimplexCategory.const ⦋0⦌ n.unop i).op).app _ ((X.obj n).map f.op σ))}
  map g σ hσ i f := by
    simpa only [Set.mem_ofPred_eq, op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
      hσ i (f ≫ g.unop)

/-- `SeqPair_•(S, C)`, the sub-simplicial-object of `Seqext_•(S) = X` on the `pairSubcomplex`es:
a simplicial operator `θ` keeps the columns admissible, the column of `X.map θ σ` at a vertex `j`
being the column of `σ` at `θ j`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
def pairSimplicialObject {E X : SimplicialObject SSet.{u}}
    (e : underlyingOneCatDiagonal.obj E ⟶ X _⦋0⦌) (adm : (E _⦋1⦌) _⦋0⦌ → Prop) :
    SimplicialObject SSet.{u} where
  obj n := (pairSubcomplex e adm n).toSSet
  map {n m} θ := SSet.Subcomplex.lift ((pairSubcomplex e adm n).ι ≫ X.map θ) (by
    rintro k _ ⟨⟨σ, hσ⟩, rfl⟩ i f
    have h := hσ (θ.unop.toOrderHom i) f
    rw [← SimplexCategory.const_comp] at h
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.naturality_apply] at h ⊢
    exact h)
  map_id n := by
    ext k σ
    exact Subtype.ext (by simp only [CategoryTheory.Functor.map_id]; rfl)
  map_comp θ θ' := by
    ext k σ
    exact Subtype.ext (by simp only [Functor.map_comp]; rfl)

/-- The inclusion `SeqPair_•(S, C) ⟶ Seqext_•(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §4.3.7.
Catalogue: ht-con-the-functor-seqpair. -/
def pairSimplicialObjectι {E X : SimplicialObject SSet.{u}}
    (e : underlyingOneCatDiagonal.obj E ⟶ X _⦋0⦌) (adm : (E _⦋1⦌) _⦋0⦌ → Prop) :
    pairSimplicialObject e adm ⟶ X where
  app n := (pairSubcomplex e adm n).ι
  naturality _ _ _ := rfl

end CategoryTheory.SimplicialObject
