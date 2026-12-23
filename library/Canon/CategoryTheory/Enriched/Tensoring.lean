import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homotopy.HomotopyGroup

universe w u v u₁ v₁ u₂ v₂ u₃ v₃ v₄

open CategoryTheory MonoidalCategory Limits Simplicial Topology

/-- A space `X` is *`w`-small* if for every basepoint `x` and every `n : ℕ` the homotopy set
`π_n(X, x)` is `w`-small; `π_0` is included. Large and very large are the same notion at larger
universes.
See more: gepner-heine-street-roberts
See more: Barwick, On the algebraic K-theory of higher categories, Notation 1.3.
See more: Barwick, Spectral Mackey functors I, Notation 1.1.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-not-small-large-huge-sets-and-categories. -/
def HomotopySmall (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (n : ℕ) (x : X), Small.{w} (π_ n X x)

namespace CategoryTheory

namespace MonoidalCategory.MonoidalRightAction

variable {S : Type u₂} [Category.{v₂} S] [MonoidalCategory S] (A : Type u₃) [Category.{v₃} A]
  [MonoidalRightAction S A]

/-- The *cotensor* `C ↦ C^X` of a category `A` with a right action `C ⊙ᵣ X` (the tensor) of a
monoidal category `S`. It is the right adjoint of the tensor by `X`, so
`(D ⟶ C^X) ≃ (D ⊙ᵣ X ⟶ C)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.18.
Catalogue: ht-def-tensoring-and-cotensoring-of-an-enriched-category-over-its-b. -/
noncomputable def cotensor (X : S) [(actionRight A X).IsLeftAdjoint] : A ⥤ A :=
  (actionRight A X).rightAdjoint

end MonoidalCategory.MonoidalRightAction

section PreservesTensor

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- A `V`-functor `F` *preserves* a tensor `T` of `v` and `c` if `F(v ⊗ c)`, with the unit
`v ⟶ C(c, v ⊗ c) ⟶ D(Fc, F(v ⊗ c))`, is a tensor of `v` and `Fc`. Equivalently, the comparison
`τ : v ⊗ Fc ⟶ F(v ⊗ c)` is invertible.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 405.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 14.4 and the paragraph after it.
Catalogue: ht-def-functor-preserving-tensors-enriched-category-theory. -/
def EnrichedFunctor.PreservesTensor (F : EnrichedFunctor V C D) {v : V} {c : C}
    (T : EnrichedTensor V v c) : Prop :=
  ∀ n : D, IsIso (tensorComparison V (T.unit ≫ F.map c T.obj) n)

/-- A `V`-functor *preserves tensors* if it preserves every tensor `v ⊗ c` that exists in `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 405.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 14.4 and the paragraph after it.
Catalogue: ht-def-functor-preserving-tensors-enriched-category-theory. -/
def EnrichedFunctor.PreservesTensors (F : EnrichedFunctor V C D) : Prop :=
  ∀ (v : V) (c : C) (T : EnrichedTensor V v c), F.PreservesTensor T

end PreservesTensor

section TensorComparisonMap

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [Category.{v₂} D]
  [EnrichedOrdinaryCategory V D]

/-- The canonical comparison `τ_{v,c} : v ⊗ Fc ⟶ F(v ⊗ c)` of a `V`-functor `F`, for a tensor `T`
of `v` and `c` in `C` and a tensor `T'` of `v` and `Fc` in `D`: the transpose, under
`D(v ⊗ Fc, F(v ⊗ c)) ≅ [v, D(Fc, F(v ⊗ c))]`, of `v ⟶ C(c, v ⊗ c) ⟶ D(Fc, F(v ⊗ c))`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 405.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Proposition 14.4 and the paragraph after it.
Catalogue: ht-def-functor-preserving-tensors-enriched-category-theory. -/
noncomputable def EnrichedFunctor.tensorComparisonMap (F : EnrichedFunctor V C D) {v : V}
    {c : C} (T : EnrichedTensor V v c) (T' : EnrichedTensor V v (F.obj c)) :
    T'.obj ⟶ F.obj T.obj :=
  (eHomEquiv V).symm (MonoidalClosed.curry ((ρ_ v).hom ≫ T.unit ≫ F.map c T.obj) ≫
    (T'.homIso (F.obj T.obj)).inv)

end TensorComparisonMap

/-- Auxiliary: the 1-categorical special case of `SSet.spaceTensor`
(`Canon.CategoryTheory.Enriched.Tensoring.Copower`). A 1-categorical shadow: a case of it only for
`K` a groupoid, through nerves (not proved here). It equals `∐_{π₀K} t`; it does not serve
(6.3.6.5), (6.3.6.6) or `s ⊗ e = s`. The *copower* (tensor) `K ⊗ t` of an object
`t` by a category `K` is the colimit over `Kᵒᵖ` of the constant diagram at `t`. For `K` a groupoid
this is the 1-categorical form of Cisinski's formula (6.3.6.4).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 6.3.6.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 2.3;
Lurie, Higher Topos Theory, arXiv:math/0608040, §4.4.4, Corollary 4.4.4.9 and the paragraph after it
(auxiliary; the standard notion is `SSet.spaceTensor`).
Catalogue: ht-con-copower-tensor-of-an-object-by-a-space. -/
noncomputable def Limits.constColimit {C : Type u₁} [Category.{v₁} C] (K : Type u₂)
    [Category.{v₂} K] (t : C) [HasColimit ((Functor.const Kᵒᵖ).obj t)] : C :=
  colimit ((Functor.const Kᵒᵖ).obj t)

/-- The *tensor* `X ⊗ A` of a diagram of spaces `X : J ⥤ Top` (Schwede: an orthogonal space,
`J = L`) with a simplicial set `A` is the objectwise product of `X(j)` with the geometric
realization of `A`, formed as in Schwede's category of compactly generated spaces: the set
`X(j) × |A|` with the k-ification (`TopologicalSpace.compactlyGenerated`) of the product topology.
Every value is a k-space. Not claimed: the weak Hausdorff condition, and that `X(j)` is a k-space.
Where `X(j)` is not a k-space the value is the k-ification of `kX(j) × |A|`; so `X ⊗ Δ[0]` is
then `kX`, not `X`.
See more: Schwede, Global homotopy theory, §1.2, unnumbered, p. 54.
Catalogue: ht-def-tensoring-of-a-topologically-enriched-category-over-simplici. -/
noncomputable def Functor.tensorSSet {J : Type u₁} [Category.{v₄} J] (X : J ⥤ TopCat.{u})
    (A : SSet.{u}) : J ⥤ TopCat.{u} where
  obj j := @TopCat.of (X.obj j × SSet.toTop.obj A) (TopologicalSpace.compactlyGenerated.{u} _)
  map {j k} f := @TopCat.ofHom _ _ (TopologicalSpace.compactlyGenerated.{u} _)
    (TopologicalSpace.compactlyGenerated.{u} _) (@ContinuousMap.mk _ _
      (TopologicalSpace.compactlyGenerated.{u} _) (TopologicalSpace.compactlyGenerated.{u} _)
      (Prod.map (X.map f) id) (by
        refine continuous_from_compactlyGenerated.{u}
          (t := TopologicalSpace.compactlyGenerated.{u} _) _ fun S g => ?_
        refine continuous_def.mpr fun s hs => ?_
        have hs' : IsOpen ((fun p : (Σ i : (T : CompHaus.{u}) × C(T, X.obj k × SSet.toTop.obj A),
            i.1) => p.1.2 p.2) ⁻¹' s) := hs
        exact isOpen_sigma_iff.mp hs'
          ⟨S, ⟨_, ((X.map f).hom.continuous.prodMap continuous_id).comp g.continuous⟩⟩))
  map_id j := by
    ext ⟨x, a⟩ <;> simp only [Functor.map_id, TopCat.hom_id, ContinuousMap.coe_id, Prod.map_id,
      ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, id_eq, ContinuousMap.id_apply]
  map_comp f g := by
    ext ⟨x, a⟩ <;> simp only [Functor.map_comp, TopCat.hom_comp, ContinuousMap.coe_comp,
      ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, Prod.map_apply, Function.comp_apply, id_eq,
      ContinuousMap.comp_apply]

namespace SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A *split fiber homotopy equivalence* `(p, s)`: a section `s` of `p : E ⟶ B` (`p ∘ s = 1_B`)
together with a homotopy `α : 𝕀 ⟶ Map(E, E)` over `B` from `1_E` to `s ∘ p`. Here `𝕀` is the
free-living isomorphism, and ⸢over `B`⸣ means that `p ∘ α` is constant at `p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §1.2.
See more: May, A Concise Course in Algebraic Topology; Warner, Topics in Topology and Homotopy Theory,
arXiv:2007.02467; Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-def-fiber-homotopy-equivalence-3. -/
structure SplitFiberHomotopyEquiv {E B : C} (p : E ⟶ B) (s : B ⟶ E) where
  /-- `s` is a section of `p`. -/
  section_comp : s ≫ p = 𝟙 B
  /-- The homotopy `α`, transposed to a map `𝕀 ⟶ Map(E, E)`. -/
  homotopy : SSet.coherentIso.{v} ⟶ sHom E E
  /-- `α` starts at `1_E`. -/
  homotopy_x₀ : homotopy.app _ SSet.coherentIso.x₀ = homEquiv' E E (𝟙 E)
  /-- `α` ends at `s ∘ p`. -/
  homotopy_x₁ : homotopy.app _ SSet.coherentIso.x₁ = homEquiv' E E (p ≫ s)
  /-- `α` lies over `B`: composed with `p` it is constant at `p`. -/
  homotopy_comp : homotopy ≫ eHomWhiskerLeft SSet E p = SSet.const (homEquiv' E B p)

end SimplicialCategory

end CategoryTheory
