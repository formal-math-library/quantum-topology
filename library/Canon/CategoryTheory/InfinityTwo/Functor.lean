import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.CategoryTheory.InfinityOne.Spaces
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.Lemmas.InfinityTwo.ChainCells
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SimplexCategory

/-- A map `f : [m] → [n]` of `Δ` is *active* if it preserves both endpoints.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 11, §A.1.2.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.1.1.
Catalogue: ht-def-active-morphisms-in-the-simplex-category. -/
def IsActive {m n : SimplexCategory} (f : m ⟶ n) : Prop :=
  f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last m.len) = Fin.last n.len

/-- A map of `Δ` is *idle* if its image is an interval (a surjection followed by an inert map).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.2-0.3.3.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.3.
Catalogue: ht-def-right-lax-functor-between-2-categories. -/
def IsIdle {m n : SimplexCategory} (f : m ⟶ n) : Prop :=
  ∀ i : Fin m.len, (f.toOrderHom i.succ : ℕ) ≤ f.toOrderHom i.castSucc + 1

/-- `Actv ⊂ Funct([1], Δᵒᵖ)`, the full subcategory of arrows of `Δᵒᵖ` that are active in
`Δ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 11, §A.1.2.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.1.1.
Catalogue: ht-def-active-morphisms-in-the-simplex-category. -/
abbrev Actv : Type :=
  ObjectProperty.FullSubcategory fun f : Arrow SimplexCategoryᵒᵖ => IsActive f.hom.unop

/-- The functor `Actv → Δᵒᵖ`, evaluation at `0 ∈ [1]`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 11, §A.1.2.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition A.1.1.
Catalogue: ht-def-active-morphisms-in-the-simplex-category. -/
def Actv.ev₀ : Actv ⥤ SimplexCategoryᵒᵖ := ObjectProperty.ι _ ⋙ Arrow.leftFunc

end SimplexCategory

namespace SSet

/-- `f` is fully faithful: `h(X^A) ⥤ h(Y^A)` is full and faithful for every `A`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §2.3.3.
Catalogue: ht-def-1-replete-functor-between-2-categories-1-full-subcategory. -/
def IsFullyFaithful {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ A : SSet.{u}, (hoEHomMap A f).Full ∧ (hoEHomMap A f).Faithful

end SSet

namespace AdditionalLemmas

/-- The category `Δᵒᵖ`, in the universe of the simplicial sets. -/
abbrev DeltaOp : Type u := AsSmall.{u} SimplexCategoryᵒᵖ

/-- The edges of the nerve of `Δᵒᵖ` whose map of `Δ` lies in `W`. -/
def deltaEdges (W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop) (e : (nerve DeltaOp.{u}) _⦋1⦌) :
    Prop :=
  W (AsSmall.down.map (ComposableArrows.hom e)).unop

/-- The functor `[n] ↦ Seq_n(S)` on `Δᵒᵖ`. -/
abbrev seqDiagram (S : SimplicialObject SSet.{u}) : DeltaOp.{u} ⥤ SSet.{u} :=
  (AsSmall.down : DeltaOp.{u} ⥤ SimplexCategoryᵒᵖ) ⋙ S

/-- The total space `S^♮` of the coCartesian fibration over `Δᵒᵖ` that belongs to the functor
`[n] ↦ Seq_n(S)`. It is the relative nerve of this functor: an object is an `[n]` with an object of
`Seq_n(S)`, and a morphism from `x` to `y` over `θ : [m] → [n]` in `Δᵒᵖ` is a morphism `θ^* x → y`
of `Seq_n(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.1. -/
noncomputable abbrev totalSpace (S : SimplicialObject SSet.{u}) : SSet.{u} :=
  Export.relativeNerve (seqDiagram S)

/-- The coCartesian fibration `S^♮ → Δᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.1. -/
noncomputable abbrev totalSpace.proj (S : SimplicialObject SSet.{u}) :
    totalSpace S ⟶ nerve DeltaOp.{u} :=
  Export.relativeNerve.proj (seqDiagram S)

end AdditionalLemmas

namespace CategoryTheory.SimplicialObject

open AdditionalLemmas

/-- A functor `S^♮ → T^♮` over `Δᵒᵖ` that sends the coCartesian edges over the maps in `W` to
coCartesian edges. For `W` the idle maps it is a right-lax functor (`LaxMap`), for all maps a strict
functor, and for the inert maps a non-unital right-lax functor. It has functors
`F_n : Seq_n(S) → Seq_n(T)` (`DeltaMap.app`) and 2-cells `θ^* ∘ F_m ⇒ F_n ∘ θ^*` (`DeltaMap.cell`),
which are invertible over `W`. The 2-cells of a chain of maps fit together in all dimensions
(`DeltaMap.cells`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.1-3.1.7. -/
abbrev DeltaMap (W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop)
    (S T : SimplicialObject SSet.{u}) : Type u :=
  {F : totalSpace S ⟶ totalSpace T // F ≫ totalSpace.proj T = totalSpace.proj S ∧
    SSet.PreservesCocartesianEdgesOver (deltaEdges W) (totalSpace.proj S) (totalSpace.proj T) F}

namespace DeltaMap

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S T : SimplicialObject SSet.{u}}
  (F : DeltaMap W S T)

/-- The functor `S^♮ → T^♮`. -/
abbrev hom : totalSpace S ⟶ totalSpace T := F.1

theorem hom_proj : F.hom ≫ totalSpace.proj T = totalSpace.proj S := F.2.1

theorem preserves : SSet.PreservesCocartesianEdgesOver (deltaEdges W) (totalSpace.proj S)
    (totalSpace.proj T) F.hom := F.2.2

/-- The cell over a chain `[n₀] → ⋯ → [n_p]` of `Δᵒᵖ`, a `p`-simplex of functors from
`Seq_{n₀}(S)` to `Seq_{n_p}(T)`: the image of the coCartesian simplices over the chain. -/
noncomputable def cells {p : ℕ} (c : ComposableArrows DeltaOp.{u} p) :
    (seqDiagram S).obj c.left ⊗ Δ[p] ⟶ (seqDiagram T).obj c.right :=
  RelativeNerve.cells F.hom F.hom_proj c

/-- The functor `F_n : Seq_n(S) → Seq_n(T)`, the restriction to the fibres over `[n]`. -/
noncomputable def app (n : SimplexCategoryᵒᵖ) : S.obj n ⟶ T.obj n :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    F.cells (ComposableArrows.mk₀ (AsSmall.up.obj n))

/-- The 2-cell over `θ`, from `θ^* ∘ F_m` (at `0`) to `F_n ∘ θ^*` (at `1`). -/
noncomputable def cell ⦃m n : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ n) : S.obj m ⊗ Δ[1] ⟶ T.obj n :=
  F.cells (ComposableArrows.mk₁ (AsSmall.up.map θ))

end DeltaMap

/-- A genuine (strict) functor `S → T`: every coCartesian edge goes to a coCartesian edge.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.3, prose.
Catalogue: ht-def-strict-2-functor. -/
abbrev StrictFunctor (S T : SimplicialObject SSet.{u}) := DeltaMap (fun _ _ _ => True) S T

/-- A right-lax functor `S ⇢ T`: a functor `S^♮ → T^♮` over `Δᵒᵖ` that sends the coCartesian edges
over idle maps to coCartesian edges. Here `S` and `T` are (∞,2)-categories in the source, and any
simplicial objects of simplicial sets in the code. For 1-morphisms `α : s₀ → s₁` and `β : s₁ → s₂`
it has a 2-morphism `F(β) ∘ F(α) ⇒ F(β ∘ α)`, its 2-cell over `d₁ : [2] → [1]` (`DeltaMap.cell`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.3, prose.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.2-0.3.3.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.3.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.7.
Catalogue: ht-def-strict-2-functor, ht-def-right-lax-functor-between-2-categories,
ht-con-nested-enlargements-2-cat-2-cat-right-lax-2-cat-right-lax-no. -/
abbrev LaxMap (S T : SimplicialObject SSet.{u}) :=
  DeltaMap (fun _ _ f => SimplexCategory.IsIdle f) S T

/-- A right-lax functor `S ⇢ T`, under the name that the source has for it.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.2-0.3.3.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.3.
Catalogue: ht-def-right-lax-functor-between-2-categories. -/
abbrev RightLaxFunctor (S T : SimplicialObject SSet.{u}) := LaxMap S T

/-- A non-unital right-lax functor: coCartesian edges over inert maps go to coCartesian edges.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.7.
Catalogue: ht-con-nested-enlargements-2-cat-2-cat-right-lax-2-cat-right-lax-no. -/
abbrev NonUnitalRightLaxFunctor (S T : SimplicialObject SSet.{u}) :=
  DeltaMap (fun _ _ f => SimplexCategory.IsInert f) S T

/-- The inclusion `Maps^W(S, T) ⊂ Maps^{W'}(S, T)` for `W' ⊆ W`: a strict functor is a right-lax
one, and a right-lax functor is a non-unital right-lax one.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.7.
Catalogue: ht-con-nested-enlargements-2-cat-2-cat-right-lax-2-cat-right-lax-no. -/
def DeltaMap.weaken {W W' : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}
    {S T : SimplicialObject SSet.{u}}
    (h : ∀ ⦃m n : SimplexCategory⦄ (f : m ⟶ n), W' f → W f)
    (F : DeltaMap W S T) : DeltaMap W' S T :=
  ⟨F.hom, F.hom_proj, fun e he => F.preserves e (h _ he)⟩

end CategoryTheory.SimplicialObject

namespace AdditionalLemmas

open CategoryTheory.SimplicialObject

/-- The functor `S^♮ → T^♮` over `Δᵒᵖ` of a map of simplicial objects. -/
noncomputable def totalSpace.map {S T : SimplicialObject SSet.{u}} (f : S ⟶ T) :
    totalSpace S ⟶ totalSpace T :=
  InfinityCat.Monadicity.nerveMapNat
    (Functor.whiskerLeft (AsSmall.down : DeltaOp.{u} ⥤ SimplexCategoryᵒᵖ) f)

/-- The constant functor `S → T` at an object of `T`: strings of 1-morphisms go to strings of
identities. -/
def constAt (S : SimplicialObject SSet.{u}) {T : SimplicialObject SSet.{u}}
    (x : (T _⦋0⦌) _⦋0⦌) : S ⟶ T where
  app n := SSet.const ((T.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app _ x)
  naturality n m θ := by
    rw [SSet.comp_const, SSet.const_comp, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← Functor.map_comp]
    congr 1

/-- The category `[1]`, with one 1-morphism `0 → 1` that is not an identity, as an (∞,2)-category.
The strings of `n` 1-morphisms are the `n`-simplices of `Δ[1]`, and they form a discrete space. -/
abbrev arrow : SimplicialObject SSet.{u} := Δ[1] ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The objects `0` and `1` of `[1]`. -/
def arrow.vertex (i : Fin 2) : (arrow.{u} _⦋0⦌) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

/-- A functor `S₁ ⊛ S₂ → T` out of the Gray product, in the form that defines the product: a
right-lax functor `S₁ × S₂ ⇢ T` that is strict in each variable and preserves the composites
`(id, g) ∘ (f, id)` of a 1-morphism `f` of `S₁` and a 1-morphism `g` of `S₂`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.2.1. -/
structure GrayFunctor (S₁ S₂ T : SimplicialObject SSet.{u}) where
  /-- The right-lax functor `S₁ × S₂ ⇢ T`. -/
  lax : RightLaxFunctor (S₁ ⊗ S₂) T
  strict_left (y : (S₂ _⦋0⦌) _⦋0⦌) : SSet.PreservesCocartesianEdgesOver (fun _ => True)
    (totalSpace.proj S₁) (totalSpace.proj T)
    (totalSpace.map (lift (𝟙 S₁) (constAt S₁ y)) ≫ lax.hom)
  strict_right (x : (S₁ _⦋0⦌) _⦋0⦌) : SSet.PreservesCocartesianEdgesOver (fun _ => True)
    (totalSpace.proj S₂) (totalSpace.proj T)
    (totalSpace.map (lift (constAt S₂ x) (𝟙 S₂)) ≫ lax.hom)
  isInvertible (f : (S₁ _⦋1⦌) _⦋0⦌) (g : (S₂ _⦋1⦌) _⦋0⦌) : (T _⦋1⦌).IsInvertibleEdge
    (SSet.yonedaEquiv (lift (SSet.const ((S₁.σ 1).app _ f, (S₂.σ 0).app _ g)) (𝟙 Δ[1]) ≫
      lax.cell (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op))

end AdditionalLemmas

namespace CategoryTheory.SimplicialObject

open AdditionalLemmas

/-- A right-lax natural transformation `α : F ⇢ G`, a 1-morphism of
`Funct(S, T)^{right-lax}`: a functor `[1] ⊛ S → T` that is `F` on `{0} × S` and `G` on `{1} × S`.
It has components `α(s) : F(s) → G(s)` and, for `φ : s → s'`, a 2-cell
`α(s') ∘ F(φ) ⇒ G(φ) ∘ α(s)`, coherently with identities and composition: this is the composition
cell `α(s') ∘ F(φ) ⇒ α(φ)` of the functor followed by the inverse of
`G(φ) ∘ α(s) ⇒ α(φ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.2.7.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.6, prose.
Catalogue: ht-con-right-lax-and-left-lax-enlargements-funct-s-t-right-lax-func-2. -/
structure RightLaxTrans {S T : SimplicialObject SSet.{u}} (F G : StrictFunctor S T) extends
    GrayFunctor arrow.{u} S T where
  source : totalSpace.map (lift (constAt S (arrow.vertex 0)) (𝟙 S)) ≫ lax.hom = F.hom
  target : totalSpace.map (lift (constAt S (arrow.vertex 1)) (𝟙 S)) ≫ lax.hom = G.hom

/-- A left-lax natural transformation `F ⇢ G`, a 1-morphism of `Funct(S, T)^{left-lax}`: a functor
`S ⊛ [1] → T` that is `F` on `S × {0}` and `G` on `S × {1}`. Its 2-cells run
`G(φ) ∘ α(s) ⇒ α(s') ∘ F(φ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.2.7.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.6, prose.
Catalogue: ht-con-right-lax-and-left-lax-enlargements-funct-s-t-right-lax-func-2. -/
structure LeftLaxTrans {S T : SimplicialObject SSet.{u}} (F G : StrictFunctor S T) extends
    GrayFunctor S arrow.{u} T where
  source : totalSpace.map (lift (𝟙 S) (constAt S (arrow.vertex 0))) ≫ lax.hom = F.hom
  target : totalSpace.map (lift (𝟙 S) (constAt S (arrow.vertex 1))) ≫ lax.hom = G.hom

/-- `F` is 1-replete: `Seq₁(S) → Seq₁(T)` is fully faithful.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §2.3.3.
Catalogue: ht-def-1-replete-functor-between-2-categories-1-full-subcategory. -/
def StrictFunctor.IsOneReplete {S T : SimplicialObject SSet.{u}} (F : StrictFunctor S T) :
    Prop :=
  SSet.IsFullyFaithful (F.app (op ⦋1⦌))

/-- `F` is 2-replete: an equivalence onto a 2-full subcategory of `T`. The functor
`Seq₁(S) → Seq₁(T) ×ʰ_{Seq₀(T)²} Seq₀(S)²` is 1-replete, so that `F` is an inclusion on 1-morphisms
and 2-morphisms, and `Seq₀(S) → Seq₀(T)` is fully faithful, so that it is one on objects. The path
leg of the first functor is the pair of face cells of `F` over `δ¹, δ⁰ : [0] → [1]`, which run from
`d_i ∘ F₁` to `F₀ ∘ d_i`. The source's definition (§2.3.5) states only the condition on the first
functor. A functor from two points to one point meets that condition, but it is not an equivalence
onto a 2-full subcategory, as §2.3.6 says of all 2-replete functors; hence the condition on objects.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §2.3.5-2.3.6.
Catalogue: ht-def-2-replete-functor-between-2-categories-2-full-subcategory. -/
def StrictFunctor.IsTwoReplete {S T : SimplicialObject SSet.{u}} (F : StrictFunctor S T) :
    Prop :=
  SSet.IsFullyFaithful (F.app (op ⦋0⦌)) ∧
    ∃ s : S _⦋1⦌ ⟶
        SSet.comma (lift (T.δ 1) (T.δ 0)) (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)),
      s ≫ SSet.comma.toProd _ _ = lift (F.app (op ⦋1⦌)) (lift (S.δ 1) (S.δ 0)) ∧
      s ≫ SSet.comma.toArrow _ _ = MonoidalClosed.curry ((β_ _ _).hom ≫
        lift (F.cell (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).op)
          (F.cell (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op)) ∧
      SSet.IsOneReplete s

/-- `S` lies in `1-Cat' ⊂ 2-Cat`: every `Seq_n(S)` is a space (a Kan complex).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.3.1.
Catalogue: ht-def-the-temporary-subcategory-1-cat-2-cat. -/
def IsOneCategory (E : SimplicialObject SSet.{u}) : Prop := ∀ n, (E.obj n).KanComplex

/-- The full subcategory `1-Cat' ⊂ 2-Cat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §6.3.1.
Catalogue: ht-def-the-temporary-subcategory-1-cat-2-cat. -/
abbrev OneCat' : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun E : SimplicialObject SSet.{u} =>
    E.IsInfinityTwoCategory ∧ IsOneCategory E

end CategoryTheory.SimplicialObject
