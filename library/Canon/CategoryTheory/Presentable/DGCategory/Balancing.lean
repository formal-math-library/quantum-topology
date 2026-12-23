import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Presentable.DGCategory.Objects
import Canon.InfinityCat.MultilinearTransformation
import Canon.InfinityCat.StableRelativeTensor

/-!
# Balanced functors and tensor products of DG categories

A symmetric monoidal ∞-category `V` acts on `C` and on `D`.  A functor `G : C × D → E` is balanced if
it comes with equivalences `G(v · c, d) ≃ G(c, v · d)` that respect the unit and the tensor product of
`V`.  How `v` moves across is part of its data: two balanced functors with the same values `G(c, d)`
may differ in it.  The tensor product `C ⊗ D` over `V` is the universal balanced functor.

## Main definitions

* `ComplementaryLemmas.Balancing`: balanced functors.
* `ComplementaryLemmas.Balancing.IsMap`: transformations of balanced functors.
* `ComplementaryLemmas.Balancing.IsUniversal`: universal balanced functors.
* `SSet.DGCat.IsTensorProduct`: the tensor product of two DG categories.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

namespace ComplementaryLemmas

variable {V : SSet.{u}} {μ : MonoidalData V} (σ : μ.SymmetricData) {C D : SSet.{u}}
  (a : μ.LeftAction C) (b : μ.LeftAction D) {E E' : SSet.{u}}

/-- A *balancing* of a functor `G : C × D → E`, for a symmetric monoidal ∞-category `V` that acts on
`C` and on `D`: an equivalence `G(v · c, d) ≃ G(c, v · d)`, natural in `v`, `c` and `d`, that respects
the unit and the tensor product of `V`.  Both actions are written on the left, so the symmetry of `V`
enters in the last law.  The laws are equations between natural transformations up to homotopy, for
families of objects, that is for functors out of any `K`, as for the actions themselves. -/
structure Balancing (G : C ⊗ D ⟶ E) where
  /-- The transformation `G(v · c, d) → G(c, v · d)`. -/
  hom : Homotopy ((α_ V C D).inv ≫ a.act ▷ D ≫ G)
    (lift (snd V (C ⊗ D) ≫ fst C D)
      (lift (fst V (C ⊗ D)) (snd V (C ⊗ D) ≫ snd C D) ≫ b.act) ≫ G)
  /-- It is an equivalence. -/
  invertible : hom.ComponentwiseInvertible
  /-- `G(1 · c, d) → G(c, 1 · d) → G(c, d)` is the transformation given by `1 · c → c`. -/
  unit {K : SSet.{u}} (c : K ⟶ C) (d : K ⟶ D) :
    IsCompositeTransformation (lift (const μ.unit) (lift c d) ▷ Δ[1] ≫ hom.h)
      (lift (fst K Δ[1] ≫ c) (d ▷ Δ[1] ≫ b.unitor.h) ≫ G)
      (lift (c ▷ Δ[1] ≫ a.unitor.h) (fst K Δ[1] ≫ d) ≫ G)
  /-- `G((v ⊗ w) · c, d) → G(v · (w · c), d) → G(w · c, v · d) → G(c, w · (v · d))` and
  `G((v ⊗ w) · c, d) → G(c, (v ⊗ w) · d) → G(c, (w ⊗ v) · d) → G(c, w · (v · d))` agree. -/
  tensor {K : SSet.{u}} (v w : K ⟶ V) (c : K ⟶ C) (d : K ⟶ D) : ∃ p q r : K ⊗ Δ[1] ⟶ E,
    IsCompositeTransformation
      (lift (lift v (lift w c) ▷ Δ[1] ≫ a.associator.h) (fst K Δ[1] ≫ d) ≫ G)
      (lift v (lift (lift w c ≫ a.act) d) ▷ Δ[1] ≫ hom.h) p ∧
    IsCompositeTransformation p (lift w (lift c (lift v d ≫ b.act)) ▷ Δ[1] ≫ hom.h) r ∧
    IsCompositeTransformation (lift (lift v w ≫ μ.tensor) (lift c d) ▷ Δ[1] ≫ hom.h)
      (lift (fst K Δ[1] ≫ c)
        (lift (lift w v ▷ Δ[1] ≫ σ.braiding.h) (fst K Δ[1] ≫ d) ≫ b.act) ≫ G) q ∧
    IsCompositeTransformation q
      (lift (fst K Δ[1] ≫ c) (lift w (lift v d) ▷ Δ[1] ≫ b.associator.h) ≫ G) r

/-- A functor respects composites of natural transformations. -/
theorem isCompositeTransformation_comp {K : SSet.{u}} {u v w : K ⊗ Δ[1] ⟶ E} (F : E ⟶ E') :
    IsCompositeTransformation u v w → IsCompositeTransformation (u ≫ F) (v ≫ F) (w ≫ F) :=
  fun ⟨s, h₂, h₀, h₁⟩ => ⟨s ≫ F, congrArg (· ≫ F) h₂, congrArg (· ≫ F) h₀, congrArg (· ≫ F) h₁⟩

namespace Balancing

variable {σ a b} {G G' : C ⊗ D ⟶ E}

/-- A functor `F : E → E'` carries a balancing of `G` to one of `F ∘ G`. -/
noncomputable def comp (β : Balancing σ a b G) (F : E ⟶ E') : Balancing σ a b (G ≫ F) where
  hom := RelativeMorphism.Homotopy.postcomp β.hom (RelativeMorphism.botEquiv.symm F)
    (Subcomplex.isInitialBot.hom_ext _ _)
  invertible x := (β.invertible x).map fun I => (I.map F).ofEq rfl
  unit c d := isCompositeTransformation_comp F (β.unit c d)
  tensor v w c d := by
    obtain ⟨p, q, r, h₁, h₂, h₃, h₄⟩ := β.tensor v w c d
    exact ⟨p ≫ F, q ≫ F, r ≫ F, isCompositeTransformation_comp F h₁,
      isCompositeTransformation_comp F h₂, isCompositeTransformation_comp F h₃,
      isCompositeTransformation_comp F h₄⟩

/-- A transformation `θ : G → G'` of balanced functors *respects the balancings* if the two ways
`G(v · c, d) → G(c, v · d) → G'(c, v · d)` and `G(v · c, d) → G'(v · c, d) → G'(c, v · d)` agree. -/
def IsMap (β : Balancing σ a b G) (β' : Balancing σ a b G') (θ : Homotopy G G') : Prop :=
  ∀ {K : SSet.{u}} (v : K ⟶ V) (c : K ⟶ C) (d : K ⟶ D), ∃ r : K ⊗ Δ[1] ⟶ E,
    IsCompositeTransformation (lift v (lift c d) ▷ Δ[1] ≫ β.hom.h)
      (lift c (lift v d ≫ b.act) ▷ Δ[1] ≫ θ.h) r ∧
    IsCompositeTransformation (lift (lift v c ≫ a.act) d ▷ Δ[1] ≫ θ.h)
      (lift v (lift c d) ▷ Δ[1] ≫ β'.hom.h) r

/-- The balanced functor `pair : C × D → T` is *universal* for a class `P` of ∞-categories and a class
`L` of functors: every balanced functor `G : C × D → E` with `E` in `P` that lies in `L` in each
variable is `F ∘ pair` for some `F` in `L`, by an equivalence that respects the balancings; and two
functors `F` and `F'` in `L` from `T` to `E` are equivalent as soon as `F ∘ pair` and `F' ∘ pair` are,
by an equivalence that respects the balancings. -/
structure IsUniversal {T : SSet.{u}} {pair : C ⊗ D ⟶ T} (β : Balancing σ a b pair)
    (P : SSet.{u} → Prop) (L : MorphismProperty SSet.{u}) : Prop where
  /-- Balanced functors factor through `pair`. -/
  factor {E : SSet.{u}} (_ : P E) {G : C ⊗ D ⟶ E} (_ : ∀ d, L (lift (𝟙 C) (const d) ≫ G))
    (_ : ∀ c, L (lift (const c) (𝟙 D) ≫ G)) (γ : Balancing σ a b G) :
    ∃ (F : T ⟶ E) (θ : Homotopy (pair ≫ F) G), L F ∧ θ.ComponentwiseInvertible ∧
      (β.comp F).IsMap γ θ
  /-- The factorization is unique. -/
  unique {E : SSet.{u}} (_ : P E) {F F' : T ⟶ E} (_ : L F) (_ : L F')
    (θ : Homotopy (pair ≫ F) (pair ≫ F')) (_ : θ.ComponentwiseInvertible)
    (_ : (β.comp F).IsMap (β.comp F') θ) : ∃ H : Homotopy F F', H.ComponentwiseInvertible

end Balancing

end ComplementaryLemmas

namespace SSet

open ComplementaryLemmas

/-- The functor `pair : C × D → T`, written `c ⊠ d`, *exhibits `T` as the tensor product* `C ⊗ D` of two
DG categories over `V`, for a symmetry `σ` of the tensor product of `V`.  So `T` is presentable and
stable, `pair` preserves colimits in each variable, and its balancing `(v · c) ⊠ d ≃ c ⊠ (v · d)` is
universal among the balanced functors of this kind.

A functor out of `T` is determined by its values on the `c ⊠ d` together with what it does to the
balancing; the values alone do not determine it for every `V`.  As in `SSet.DGCat`, the laws hold up to
homotopy and no higher coherence is recorded; with all of it the notion is
`InfinityCat.IsModuleTensorProduct`.

See more: agkrrv-restricted-variation p.22 -/
def DGCat.IsTensorProduct {V : SSet.{u}} {μ : MonoidalData V} (σ : μ.SymmetricData)
    (C D : DGCat.{w} V μ) {T : SSet.{u}} (pair : C.carrier ⊗ D.carrier ⟶ T) : Prop :=
  (IsPresentable.{w} T ∧ IsStable T) ∧ PreservesColimitsInEachVariable.{w} pair ∧
    ∃ β : Balancing σ C.action D.action pair,
      β.IsUniversal (fun E => IsPresentable.{w} E ∧ IsStable E) fun _ _ F =>
        PreservesSmallColimits.{w} F

end SSet
