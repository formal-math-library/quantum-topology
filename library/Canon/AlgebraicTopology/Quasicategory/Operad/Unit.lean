import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.Lemmas.AdditionalLemmas.NerveTransformation
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Units, truncations and centres in infinity-categories

Notions around algebras in infinity-categories: the multiplication of a commutative monoid object,
endomorphisms in an infinity-category with an action, truncation functors, extended powers, the
index sets and limits of Goodwillie's construction, and centres of monoids.
-/

universe u w

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite TensorProduct

noncomputable section

/-- A left module `M` over a ring `A` without unit: an additive and multiplicative map from `A` to
the endomorphisms of `M`. -/
abbrev NonUnitalLeftModule (A M : Type*) [NonUnitalRing A] [AddCommGroup M] :=
  A →ₙ+* AddMonoid.End M

/-- The map from `⟨n⟩` to `⟨1⟩` that sends only the base point to the base point. -/
def FinBasedSet.activeToOne (n : ℕ) : (show FinBasedSet.Skel from n) ⟶
    (show FinBasedSet.Skel from (1 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => 0, rfl⟩)

namespace SSet

variable {X : SSet.{w}} (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X)

/-- The multiplication of `M`: the edge from the value at `⟨2⟩` to the value at `⟨1⟩`. -/
def segalMultiplication :
    Edge (M.app _ (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (2 : ℕ)))))
      (segalUnderlying M) :=
  (nerve.edgeMk (AsSmall.up.map (FinBasedSet.activeToOne 2))).map M

variable (X) in
/-- The map that sends a commutative monoid object of `X` to its underlying object. -/
def commMonoidForget : (commMonoidObjects X : SSet.{w}) ⟶ X :=
  (commMonoidObjects X).ι ≫
    lift (const (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))) (𝟙 _) ≫
      (ihom.ev _).app X

/-- The span `[0] ⟵ [1] ⟶ [0]` of the first and the last vertex, in the opposite of the simplex
category and over `0`. -/
def enrichedSpanShape : WalkingSpan ⥤ Fin 2 × SimplexCategoryᵒᵖ :=
  span (show ((0 : Fin 2), op ⦋1⦌) ⟶ ((0 : Fin 2), op ⦋0⦌) from (𝟙 _, (SimplexCategory.δ 1).op))
    (show ((0 : Fin 2), op ⦋1⦌) ⟶ ((0 : Fin 2), op ⦋0⦌) from (𝟙 _, (SimplexCategory.δ 0).op))

variable {M : SSet.{u}} (p : M ⟶ uliftFunctor.obj (nerve (Fin 2 × SimplexCategoryᵒᵖ)))

/-- The diagrams in `M` over the span whose arrow to the right is coCartesian. -/
def enrichedMorphisms :
    (relativeFunctorSpace (uliftFunctor.map (nerveMap enrichedSpanShape)) p).Subcomplex :=
  fullSubcomplex _ fun v => IsCocartesianEdge p
    ((relativeFunctorSpace.toHom v).app _ (ULift.up (nerve.edgeMk WalkingSpan.Hom.snd).edge))

/-- The diagrams over the span whose arrow to the right is coCartesian and whose two ends are the
vertex `m`. -/
def endomorphismCategory (m : M _⦋0⦌) : SSet.{u} :=
  pullback
    (lift ((enrichedMorphisms p).ι ≫ relativeFunctorSpace.eval _ p
        (ULift.up (nerveEquiv.symm WalkingSpan.left)) ≫ pullback.fst _ _)
      ((enrichedMorphisms p).ι ≫ relativeFunctorSpace.eval _ p
        (ULift.up (nerveEquiv.symm WalkingSpan.right)) ≫ pullback.fst _ _))
    (lift (const (X := Δ[0]) m) (const m))

/-- A *truncation functor* of the ∞-category `X` onto its objects with `P`: a functor
`obj : X ⟶ X` whose values satisfy `P`, with a natural transformation from the identity of `X` to
`obj`, such that every map from `x` to an object with `P` factors through the component
`unit x : x ⟶ obj x`, by a map that is unique up to homotopy. The source takes for `P` the
`n`-truncated objects; here it is any class of objects.

The transformation is one of functors of ∞-categories, a map `X ⊗ Δ[1] ⟶ X` (`transformation`).
When `X` is a quasi-category this makes `obj` left adjoint to the inclusion of the full subcategory
on the objects with `P`. It gives the squares of `unit` in the homotopy category (`unit_natural`),
which do not suffice: the constant functor of a simply connected space satisfies all the other
conditions. -/
structure TruncationFunctor (X : SSet.{u}) (P : X _⦋0⦌ → Prop) where
  /-- The functor. -/
  obj : X ⟶ X
  /-- The component at `x` of the transformation from the identity. -/
  unit (x : X _⦋0⦌) : Edge x (obj.app _ x)
  unit_natural {x x' : X _⦋0⦌} (f : Edge x x') :
    Truncated.HomotopyCategory.homMk (unit x).toTruncated ≫
        Truncated.HomotopyCategory.homMk (f.map obj).toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated ≫
        Truncated.HomotopyCategory.homMk (unit x').toTruncated
  mem (x : X _⦋0⦌) : P (obj.app _ x)
  universal (x y : X _⦋0⦌) : P y → Function.Bijective fun g : hoObj (obj.app _ x) ⟶ hoObj y =>
    Truncated.HomotopyCategory.homMk (unit x).toTruncated ≫ g
  /-- The transformation. In the nerve of a category it is the one of functors of that category. -/
  transformation : ∃ η : X ⊗ Δ[1] ⟶ X, ι₀ ≫ η = 𝟙 X ∧ ι₁ ≫ η = obj ∧
      ∀ x, yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η) = (unit x).edge := by
    exact AdditionalLemmas.exists_transformation_nerve _

/-- If `θ` sends the objects with `P` to objects with `Q`, then the image under `θ` of the unit of
`L` factors through the unit of `L'`: this is the other factor, in the homotopy category of `Y`. -/
def TruncationFunctor.comparison {X Y : SSet.{u}} {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (L : TruncationFunctor X P) (L' : TruncationFunctor Y Q) (θ : X ⟶ Y)
    (hθ : ∀ x, P x → Q (θ.app _ x)) (x : X _⦋0⦌) :
    hoObj (L'.obj.app _ (θ.app _ x)) ⟶ hoObj (θ.app _ (L.obj.app _ x)) :=
  ((L'.universal _ _ (hθ _ (L.mem x))).2
    (Truncated.HomotopyCategory.homMk ((L.unit x).map θ).toTruncated)).choose

/-- Two pairs of `n` simplices of `K` and a list of permutations are related if one permutation
carries the first pair to the second. -/
def extendedPowerRel (n : ℕ) (K : SSet.{u}) (m : SimplexCategoryᵒᵖ)
    (a b : (Fin n → K.obj m) × (Fin (m.unop.len + 1) → Equiv.Perm (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), b.1 = a.1 ∘ σ.symm ∧ b.2 = fun j => σ * a.2 j

/-- The extended power of `K`: the quotient of `Kⁿ × EΣₙ` by the symmetric group `Σₙ`, where the
simplices of `EΣₙ` of dimension `m` are the lists of `m + 1` permutations. -/
def extendedPower (n : ℕ) (K : SSet.{u}) : SSet.{u} where
  obj m := Quot (extendedPowerRel n K m)
  map θ := ↾Quot.map (fun a => (fun i => K.map θ (a.1 i), a.2 ∘ θ.unop.toOrderHom))
    (by rintro a b ⟨σ, h₁, h₂⟩; exact ⟨σ, by rw [h₁]; rfl, by rw [h₂]; rfl⟩)
  map_id m := ConcreteCategory.hom_ext _ _ <| by
    rintro ⟨a⟩
    exact congrArg (Quot.mk (extendedPowerRel n K m))
      (Prod.ext (funext fun i => Functor.map_id_apply K m (a.1 i)) rfl)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ <| by
    rintro ⟨a⟩
    exact congrArg (Quot.mk (extendedPowerRel n K _))
      (Prod.ext (funext fun i => Functor.map_comp_apply K θ θ' (a.1 i)) rfl)

/-- The functor `cr` of `n` variables in `C`, restricted to variables in the `Cs s`: the bijection
`e` says which variable belongs to which `s`. -/
def multidegreeCrossEffect {S : Type u} {Cs : S → SSet.{u}} {C D : SSet.{u}} {n : ℕ} {ns : S → ℕ}
    (e : Fin n ≃ Σ s, Fin (ns s)) (ι : ∀ s, Cs s ⟶ C) (cr : (∏ᶜ fun _ : Fin n => C) ⟶ D) :
    (∏ᶜ fun q : (Σ s, Fin (ns s)) => Cs q.1) ⟶ D :=
  Pi.lift (fun j => Pi.π _ (e j) ≫ ι (e j).1) ≫ cr

/-- The subsets of `{0, …, n}` with an element different from `n`. -/
def goodwillieIndexB (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter fun T => ∃ i ∈ T, i ≠ Fin.last n

/-- The sets of pairs that contain a pair whose second component is `n`. -/
def goodwillieIndexA (m n : ℕ) : Finset (Finset (Fin m × Fin (n + 1))) :=
  Finset.univ.filter fun T => ∃ i, (i, Fin.last n) ∈ T

variable {m n : ℕ} {E : SSet.{u}}
  (χ : uliftFunctor.obj (nerve (Finset (Fin m × Fin (n + 1)))) ⊗ E ⟶ E)

/-- The diagram `T ↦ χ (T, F)` on the sets of pairs that belong to `I`. -/
def truncationDiagram (I : Set (Finset (Fin m × Fin (n + 1)))) (F : E _⦋0⦌) :
    uliftFunctor.obj (nerve I) ⟶ E :=
  lift (uliftFunctor.map (nerveMap (Subtype.mono_coe (· ∈ I)).functor)) (const F) ≫ χ

/-- The vertex `G` is a limit of the diagram `T ↦ χ (T, F)` on the sets of pairs that belong to `I`.
-/
def IsTruncationValue (I : Set (Finset (Fin m × Fin (n + 1)))) (F G : E _⦋0⦌) : Prop :=
  ∃ c : (coneSpace (truncationDiagram χ I F)) _⦋0⦌, IsLimitCone c ∧ coneApex c = G

end SSet

namespace CategoryTheory.MonObj

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

/-- The morphism `φ` from `Z` to the monoid `A` is central: the product of its values with `A` does
not depend on the order, up to the braiding. -/
def IsCentral {Z A : D} [MonObj A] (φ : Z ⟶ A) : Prop :=
  φ ▷ A ≫ MonObj.mul = (β_ Z A).hom ≫ A ◁ φ ≫ MonObj.mul

/-- The morphism `ι` makes `Z` the centre of `A`: it is a central morphism of monoids, and every
central morphism of monoids to `A` factors through it in exactly one way. -/
structure IsCenter {Z A : D} [MonObj Z] [MonObj A] (ι : Z ⟶ A) : Prop where
  isMonHom : IsMonHom ι
  central : IsCentral ι
  lift (W : D) [MonObj W] (φ : W ⟶ A) :
    IsMonHom φ → IsCentral φ → ∃! ψ : W ⟶ Z, IsMonHom ψ ∧ ψ ≫ ι = φ

end CategoryTheory.MonObj

/-- The product `x ⊗ y ↦ g y • x` of the module `I`. -/
def LinearMap.squareZeroFiberMul {A I : Type*} [CommRing A] [AddCommGroup I] [Module A I]
    (g : I →ₗ[A] A) : I ⊗[A] I →ₗ[A] I :=
  (TensorProduct.rid A I).toLinearMap ∘ₗ LinearMap.lTensor I g
