import Canon.CategoryTheory.Basic
import Mathlib.AlgebraicGeometry.Pullbacks

universe w v u u'

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

/-- A moduli problem `(M, ≈)` on a category `C` (Milne: algebraic varieties over `k`): a
contravariant functor `M` from `C` to types, together with an equivalence relation `≈` on each
`M(T)`, compatible with morphisms: for `φ : T ⟶ S` and `m ≈ m'` in `M(S)`,
`M(φ)(m) ≈ M(φ)(m')` in `M(T)`.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Catalogue: nt-def-moduli-problem. -/
structure ModuliProblem (C : Type u) [Category.{v} C] where
  /-- The contravariant functor `T ↦ M(T)`. -/
  functor : Cᵒᵖ ⥤ Type w
  /-- The equivalence relation `≈` on `M(T)`. -/
  rel (T : C) : Setoid (functor.obj (op T))
  /-- The relations are compatible with the maps `M(φ)`. -/
  map_rel {T S : C} (φ : T ⟶ S) {m m' : functor.obj (op S)} :
    (rel S).r m m' → (rel T).r (functor.map φ.op m) (functor.map φ.op m')

namespace ModuliProblem

variable {C : Type u} [Category.{v} C]

/-- The functor `T ↦ M(T)/≈` of a moduli problem, with `M(φ)` acting on classes; it is well
defined because `≈` is compatible with morphisms. A fine moduli variety represents it.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Catalogue: nt-def-moduli-problem. -/
def quotientFunctor (M : ModuliProblem.{w} C) : Cᵒᵖ ⥤ Type w where
  obj T := Quotient (M.rel T.unop)
  map {T S} φ := TypeCat.ofHom (Quotient.map (M.functor.map φ) fun _ _ h => M.map_rel φ.unop h)
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind
    simp [Quotient.map_mk]
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind
    simp [Quotient.map_mk]

end ModuliProblem

/-- A map of points `f : T(k) → V(k)`, with `k`-points taken as morphisms out of `pt`
(Milne: `pt = Spec k`), is regular if it is induced by a morphism `g : T ⟶ V`, i.e.
`f(t) = g ∘ t` for every point `t`.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Original citation: Milne, Modular Functions and Modular Forms, p. 97.
See more: Hoskins, Moduli problems and geometric invariant theory, Definition 2.24.
Catalogue: nt-def-coarse-moduli-space. -/
def IsRegularOnPoints {C : Type u} [Category.{v} C] {pt T V : C} (f : (pt ⟶ T) → (pt ⟶ V)) :
    Prop :=
  ∃ g : T ⟶ V, ∀ t : pt ⟶ T, f t = t ≫ g

namespace ModuliProblem

variable {C : Type u} [Category.{v} C]

/-- A solution of a moduli problem `(M, ≈)` with points taken out of `pt` (Milne: `Spec k`): an
object `V` with a bijection `α : M(k)/≈ → V(k)` such that (a) for every `T` and `m ∈ M(T)` the map
`t ↦ α(m_t) : T(k) → V(k)` is regular, where `m_t = M(t)(m)`; and (b) (universality) for every
`Z` and every `β : M(k)/≈ → Z(k)` such that `t ↦ β(m_t)` is regular for all such `(T, m)`, the
composite `β ∘ α⁻¹ : V(k) → Z(k)` is regular.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Original citation: Milne, Modular Functions and Modular Forms, p. 97.
See more: Hoskins, Moduli problems and geometric invariant theory, Definition 2.24.
Catalogue: nt-def-coarse-moduli-space. -/
structure Solution (M : ModuliProblem.{w} C) (pt V : C) where
  /-- The bijection `α : M(k)/≈ → V(k)`. -/
  α : Quotient (M.rel pt) ≃ (pt ⟶ V)
  /-- Condition (a): `t ↦ α(m_t)` is regular. -/
  regular (T : C) (m : M.functor.obj (op T)) :
    IsRegularOnPoints fun t : pt ⟶ T => α (Quotient.mk _ (M.functor.map t.op m))
  /-- Condition (b): universality of `(V, α)`. -/
  universal (Z : C) (β : Quotient (M.rel pt) → (pt ⟶ Z)) :
    (∀ (T : C) (m : M.functor.obj (op T)),
      IsRegularOnPoints fun t : pt ⟶ T => β (Quotient.mk _ (M.functor.map t.op m))) →
    IsRegularOnPoints (β ∘ α.symm)

/-- `V` is a (coarse) moduli variety for `(M, ≈)`: it occurs in a solution `(V, α)`.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Original citation: Milne, Modular Functions and Modular Forms, p. 97.
See more: Hoskins, Moduli problems and geometric invariant theory, Definition 2.24.
Catalogue: nt-def-coarse-moduli-space. -/
def IsCoarseModuliSpace (M : ModuliProblem.{w} C) (pt V : C) : Prop :=
  Nonempty (M.Solution pt V)

/-- `m₀ ∈ M(V)` is a universal object: for every `T` and `m ∈ M(T)` there is a unique
`φ : T ⟶ V` with `M(φ)(m₀) ≈ m`.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Original citation: Milne, Modular Functions and Modular Forms, p. 98.
See more: Hoskins, Moduli problems and geometric invariant theory, Definitions 2.15 and 2.16; Gómez,
Algebraic stacks, arXiv:math/9911199, Definition 2.3.
Catalogue: nt-def-fine-moduli-space. -/
def IsUniversal (M : ModuliProblem.{w} C) {V : C} (m₀ : M.functor.obj (op V)) : Prop :=
  ∀ (T : C) (m : M.functor.obj (op T)), ∃! φ : T ⟶ V, (M.rel T).r (M.functor.map φ.op m₀) m

/-- `V` is a fine moduli variety for `(M, ≈)`: a coarse moduli variety admitting a universal
object `m₀ ∈ M(V)`. Then `V` represents `T ↦ M(T)/≈`.

See more: Milne, Introduction to Shimura varieties, §A.1, unnumbered (p. 151).
Original citation: Milne, Modular Functions and Modular Forms, p. 98.
See more: Hoskins, Moduli problems and geometric invariant theory, Definitions 2.15 and 2.16; Gómez,
Algebraic stacks, arXiv:math/9911199, Definition 2.3.
Catalogue: nt-def-fine-moduli-space. -/
def IsFineModuliSpace (M : ModuliProblem.{w} C) (pt V : C) : Prop :=
  M.IsCoarseModuliSpace pt V ∧ ∃ m₀ : M.functor.obj (op V), M.IsUniversal m₀

end ModuliProblem

namespace Scheme

variable {k : Type u'} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {V : Scheme.{u}}

/-- An action `σ ↦ (P ↦ σP)` of `A = Aut(Ω/k)` on the `Ω`-points `V(Ω)` of an `Ω`-scheme
`f : V ⟶ Spec Ω` is regular if, for every `σ ∈ A`, the map `^σP ↦ σP : (^σV)(Ω) → V(Ω)` is a
regular isomorphism: there is an isomorphism of `Ω`-schemes `φ : ^σV ≅ V` with `φ(^σP) = σP`
for all `P`. Here `^σV = V ×_{Spec Ω, Spec σ} Spec Ω` and `^σP = (Spec σ ≫ P, 𝟙)`.

See more: Milne, Introduction to Shimura varieties, Definition 14.1.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), Definition 14.1.
Catalogue: nt-def-regular-action-of-aut-k-on-v. -/
def IsRegularAutAction (f : V ⟶ Spec (.of Ω))
    (ρ : (Ω ≃ₐ[k] Ω) →* Equiv.Perm {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _}) : Prop :=
  ∀ σ : Ω ≃ₐ[k] Ω, ∃ φ : pullback f (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) ≅ V,
    φ.hom ≫ f = pullback.snd _ _ ∧
    ∀ P : {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _},
      pullback.lift (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1) (𝟙 _)
          (by rw [Category.assoc, P.2, Category.comp_id, Category.id_comp]) ≫ φ.hom =
        (ρ σ P).1

end Scheme

end AlgebraicGeometry
