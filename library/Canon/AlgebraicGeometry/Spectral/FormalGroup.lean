import Canon.AlgebraicGeometry.Spectral.ModuleFunctor
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.RingTheory.AdicCompletion.Basic

universe u

open CategoryTheory TensorProduct
open scoped Topology.Homotopy

namespace Coalgebra

variable (k : Type u) [CommRing k]

/-- A functor `X` on commutative `k`-algebras is a *formal hyperplane* if `X ≅ cSpec(C)` for a
smooth coalgebra `C` over `k`: flat, cocommutative, and locally (in fact globally, with a
finitely generated projective `M`) of the form `Γ*_k(M)`. This is Gepner–Meier's definition
over the affine spectral Deligne–Mumford stack `M = Spec k` of a discrete ring; condition (ii)
`π₀C ⊗ π_* O ≅ π_* C` is vacuous there.
See more: Gepner–Meier, On equivariant topological modular forms, Definition 5.13.
Catalogue: ht-def-formal-hyperplane. -/
def IsFormalHyperplane (X : CommAlgCat.{u} k ⥤ Type u) : Prop :=
  ∃ C : SmoothCoalgCat.{u, u} k, Nonempty (X ≅ cospectrum k C.obj.obj)

namespace IsFormalHyperplane

variable {k} {X : CommAlgCat.{u} k ⥤ Type u}

/-- The ring of functions `O_X = C^∨` of a formal hyperplane `X ≅ cSpec(C)`: the `k`-linear dual
`Hom_k(C, k)` of a chosen smooth coalgebra `C` presenting `X`, with the convolution product
(Mathlib's `WithConv`). This is commutative because `C` is cocommutative. `C`, and so `O_X`, is
determined up to isomorphism by `X`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable def ringOfFunctions (h : IsFormalHyperplane k X) : Type u :=
  WithConv (h.choose.obj.obj →ₗ[k] k)

/-- The convolution ring structure on `O_X = C^∨`, commutative since `C` is cocommutative.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance commRing (h : IsFormalHyperplane k X) : CommRing h.ringOfFunctions :=
  letI := h.choose.obj.property.2
  (inferInstance : CommRing (WithConv _))

/-- `O_X` as a `k`-algebra, the unit being `k → C^∨`, `r ↦ r · ε`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance algebra (h : IsFormalHyperplane k X) : Algebra k h.ringOfFunctions :=
  (inferInstance : Algebra k (WithConv _))

/-- The adic topology on `O_X = C^∨`: the topology of pointwise convergence on `C`, induced from
`C → k` with `k` discrete. For `C ≅ Γ*_k(M)` this is the adic topology of the completed
`Sym*(M^∨)`, e.g. the `t`-adic topology on `k[[t]]`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance topologicalSpace (h : IsFormalHyperplane k X) :
    TopologicalSpace h.ringOfFunctions :=
  letI : TopologicalSpace k := ⊥
  TopologicalSpace.induced (fun f : WithConv (_ →ₗ[k] k) => ⇑f.ofConv) inferInstance

end IsFormalHyperplane

end Coalgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- A functor `X` on discrete `π₀R`-algebras is a *formal hyperplane* over the connective
`E∞`-ring `R` if it is the cospectrum of a smooth coalgebra over `R`: `X ≅ cSpec(C)` for a flat
coalgebra `C` over `R` whose `π₀C` is smooth over `π₀R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 1.5.10, p. 53.
Catalogue: ht-def-formal-hyperplane-2. -/
def IsFormalHyperplane (R₀ : R.Pi0Ring) (X : CommAlgCat.{u} R₀.ring ⥤ Type u) : Prop :=
  ∃ (C : R.FlatCoalgebra) (h : C.pi0Ring = R₀), C.IsSmooth ∧ Nonempty (X ≅ h ▸ C.cospectrum)

/-- `Hyp(R)`, the full subcategory of functors spanned by the formal hyperplanes over `R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 1.5.10, p. 53.
Catalogue: ht-def-formal-hyperplane-2. -/
abbrev FormalHyperplaneCat (R₀ : R.Pi0Ring) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFormalHyperplane R₀)

namespace IsFormalHyperplane

variable {R₀ : R.Pi0Ring} {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- The ring of functions of a formal hyperplane `X ≅ cSpec(C)` over `R`, carried by
`π₀ O_X = Hom_{π₀R}(π₀C, π₀R)`: the convolution algebra (Mathlib's `WithConv`) of the linear dual
of `π₀C` for a chosen smooth coalgebra `C` over `R` presenting `X`. It is commutative because `C`
is cocommutative.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable def ringOfFunctions (h : IsFormalHyperplane R₀ X) : Type u :=
  WithConv (h.choose.coalg.obj →ₗ[h.choose.pi0Ring.ring] h.choose.pi0Ring.ring)

/-- The convolution ring structure on `π₀ O_X = (π₀C)^∨`, commutative since `C` is cocommutative.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance commRing (h : IsFormalHyperplane R₀ X) : CommRing h.ringOfFunctions :=
  letI := h.choose.coalg.property.2
  (inferInstance : CommRing (WithConv _))

/-- `π₀ O_X` as a `π₀R`-algebra, the unit being `r ↦ r · ε`, transported along `π₀C = R₀`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance algebra (h : IsFormalHyperplane R₀ X) :
    Algebra R₀.ring h.ringOfFunctions :=
  letI : Algebra h.choose.pi0Ring.ring h.ringOfFunctions := (inferInstance : Algebra _ (WithConv _))
  Algebra.compHom _ (eqToHom (congrArg Pi0Ring.ring h.choose_spec.fst.symm)).hom

/-- The adic topology on `π₀ O_X`: pointwise convergence on `π₀C`, induced from `π₀C → π₀R` with
`π₀R` discrete.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
Catalogue: ht-not-ring-of-functions-2. -/
noncomputable instance topologicalSpace (h : IsFormalHyperplane R₀ X) :
    TopologicalSpace h.ringOfFunctions :=
  letI : TopologicalSpace h.choose.pi0Ring.ring := ⊥
  TopologicalSpace.induced (fun f : WithConv (_ →ₗ[_] h.choose.pi0Ring.ring) => ⇑f.ofConv)
    inferInstance

end IsFormalHyperplane

/-- A *pointed formal hyperplane* over `R`: a functor `X` to pointed sets (pointed spaces, on
discrete algebras) that is a formal hyperplane over `R` when the base points are forgotten.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.1.2, p. 72.
Catalogue: ht-not-pointed-formal-hyperplane-over-r. -/
def IsPointedFormalHyperplane (R₀ : R.Pi0Ring) (X : CommAlgCat.{u} R₀.ring ⥤ Pointed.{u}) :
    Prop :=
  IsFormalHyperplane R₀ (X ⋙ forget Pointed)

/-- `Hyp_*(R)`, the full subcategory spanned by the pointed formal hyperplanes over `R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.1.2, p. 72.
Catalogue: ht-not-pointed-formal-hyperplane-over-r. -/
abbrev PointedFormalHyperplaneCat (R₀ : R.Pi0Ring) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsPointedFormalHyperplane R₀)

end EInfinityRingSpace

namespace ComplementaryLemmas

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- An *`E∞`-ring of functions* on a formal hyperplane `X` over the connective `E∞`-ring `R`, where
`X` is given by its values on ordinary algebras: an adic `E∞`-algebra `O` over `R` for which `π₀O`
is the topological `π₀R`-algebra of functions of `X` and `πₙO`, for `n ≥ 1`, is the completion of
`π₀O ⊗ πₙR`. Its formal spectrum gives the spaces `X(A)` for all connective `E∞`-algebras `A` over
`R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.5.12, p. 54.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 1.4.11, p. 48. -/
structure FunctionRing (h : IsFormalHyperplane R₀ X) extends AdicEInfinityAlgebra R where
  /-- The identification of `π₀O` with the functions of `X` on ordinary algebras. -/
  pi0Equiv : pi0.ring ≃+* h.ringOfFunctions
  isHomeomorph_pi0Equiv : IsHomeomorph pi0Equiv
  pi0Equiv_pi0Map (r : R₀.ring) :
    pi0Equiv (unit.pi0Map R₀ pi0 r) = algebraMap R₀.ring h.ringOfFunctions r
  /-- An ideal of definition of `π₀O`. -/
  ideal : Ideal h.ringOfFunctions
  isIdealOfDefinition : IsIdealOfDefinition ideal
  /-- `πₙ₊₁O` is `I`-adically complete, and modulo `Iᵏ` it is `π₀O / Iᵏ ⊗ πₙ₊₁R`. -/
  flat (n : ℕ) : ∃ (M : R.HomotopyModule R₀ n) (N : ring.HomotopyModule pi0 n),
    IsAdicComplete (ideal.comap pi0Equiv) N.mod ∧
      ∀ k, ∃ f : (h.ringOfFunctions ⧸ ideal ^ k) ⊗[R₀.ring] M.mod ≃+
          N.mod ⧸ (ideal.comap pi0Equiv ^ k • ⊤ : Submodule pi0.ring N.mod),
        ∀ (a : pi0.ring) (γ : Ω^ (Fin (n + 1)) R.carrier R.zero)
          (γ' : Ω^ (Fin (n + 1)) ring.carrier ring.zero),
          (∀ t, γ' t = unit.toContinuousMap (γ t)) →
            f (Ideal.Quotient.mk _ (pi0Equiv a) ⊗ₜ M.equiv.symm ⟦γ⟧) =
              Submodule.Quotient.mk (a • N.equiv.symm ⟦γ'⟧)

end ComplementaryLemmas

namespace EInfinityRingSpace

open ComplementaryLemmas ComplementaryLemmas.ModuleFunctor

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- The *underlying formal hyperplane* `X = Ω^∞ ∘ Ĝ` of a functor `Ĝ` to `Mod^cn_ℤ`, by its values
on ordinary algebras: `S ↦` the set of path components of `Ĝ(S)`. The ring of functions `O_Ĝ = O_X`
of a formal group is `IsFormalGroup.ringOfFunctions`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.6.3, p. 57.
Catalogue: ht-not-ring-of-functions. -/
noncomputable abbrev underlyingHyperplane (R₀ : R.Pi0Ring)
    (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) :
    CommAlgCat.{u} R₀.ring ⥤ Type u :=
  discrete R₀ G ⋙ forget AddCommGrpCat

/-- A *formal group* over a connective `E∞`-ring `R`: a functor `Ĝ` from the connective
`E∞`-algebras over `R` to `Mod^cn_ℤ`, that is, to simplicial abelian groups, such that `Ω^∞ ∘ Ĝ` is
a formal hyperplane over `R`. On ordinary algebras this means that `Ω^∞ ∘ Ĝ` is `cSpec C` for a
smooth coalgebra `C` over `R`, and on all connective algebras that it is the formal spectrum of an
`E∞`-ring of functions on this hyperplane. The components of `R` are made open, see
`ModuleFunctor.openComponents`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 1.6.1, p. 57.
Catalogue: ht-def-formal-group-4. -/
structure IsFormalGroup (R₀ : R.Pi0Ring)
    (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) : Prop where
  isHomotopical : IsHomotopical G
  isFormalHyperplane : IsFormalHyperplane R₀ (underlyingHyperplane R₀ G)
  exists_functionRing : ∃ O : FunctionRing isFormalHyperplane,
    AreEquivalent (underlyingSpaces G) (formalSpectrumSSet O.toAdicEInfinityAlgebra)

/-- `FGroup(R)`, the full subcategory spanned by the formal groups over `R`. Its `∞`-category is
obtained by inverting the natural transformations that are weak equivalences on every algebra.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 1.6.1, p. 57.
Catalogue: ht-def-formal-group-4. -/
abbrev FormalGroupCat (R₀ : R.Pi0Ring) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsFormalGroup R₀)

variable {R₀ : R.Pi0Ring}

namespace IsFormalGroup

variable {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}

/-- The ring of functions `O_Ĝ := O_X` of a formal group `Ĝ` over `R`, the ring of functions of its
underlying formal hyperplane `X = Ω^∞ ∘ Ĝ` (carried by `π₀ O_X` over a nondiscrete `R`).
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.6.3, p. 57.
Catalogue: ht-not-ring-of-functions. -/
noncomputable def ringOfFunctions (hG : IsFormalGroup R₀ G) : Type u :=
  hG.isFormalHyperplane.ringOfFunctions

/-- The commutative ring structure on `O_Ĝ = O_X`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.6.3, p. 57.
Catalogue: ht-not-ring-of-functions. -/
noncomputable instance commRing (hG : IsFormalGroup R₀ G) : CommRing hG.ringOfFunctions :=
  hG.isFormalHyperplane.commRing

/-- `O_Ĝ = O_X` as a `π₀R`-algebra.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.6.3, p. 57.
Catalogue: ht-not-ring-of-functions. -/
noncomputable instance algebra (hG : IsFormalGroup R₀ G) : Algebra R₀.ring hG.ringOfFunctions :=
  hG.isFormalHyperplane.algebra

/-- The adic topology on `O_Ĝ = O_X`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 1.6.3, p. 57.
Catalogue: ht-not-ring-of-functions. -/
noncomputable instance topologicalSpace (hG : IsFormalGroup R₀ G) :
    TopologicalSpace hG.ringOfFunctions :=
  hG.isFormalHyperplane.topologicalSpace

end IsFormalGroup

end EInfinityRingSpace
