/-
The graded vector spaces of decorated surfaces of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.Cylinder
import Canon.CGP.Pants
import Canon.CGP.Scalars
import Canon.CGP.StateSpace
import Canon.GradedObject.ModuleCat
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.CGP.DegreeShiftKernel
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The graded vector spaces of decorated surfaces

The vector spaces `V(Σ)` of decorated surfaces are not monoidal for the disjoint union.  Adding
a decorated sphere `Ŝ_{-m}` to the surface, for every integer `m`, gives a graded vector space
`𝕍(Σ)`, with the part `V(Σ ⊔ Ŝ_{-m})` in the degree `m`, and the graded theory is monoidal: the
product `𝕍(Σ) ⊗ 𝕍(Σ') → 𝕍(Σ ⊔ Σ')` takes the disjoint union of two vectors and glues the pants
to the two spheres.

## Main definitions

* `CGP.IsUnionMap u`: the bilinear map `u` is the disjoint union map `[M] ⊗ [M'] ↦ [M ⊔ M']`.
* `CGP.multidegreeScalar r k φ`: the scalar `q ^ (-2 r' φ(k))` of the multidegree `k` at `φ`.
* `CGP.StateSpace.degreeMap S φ`: the map `V(Id_S^φ)`.
* `CGP.multidegreePart S k`: the subspace `V_k(S)` of `V(S)` of the multidegree `k`.
* `CGP.GradedStateSpace S`: the graded vector space `𝕍(S)`.
* `CGP.IsGradedStateMap M f`: the morphism `f` of graded vector spaces is `𝕍(M)`.
* `CGP.sphereMultidegree k m`: the multidegree `(k, -m)` of `S ⊔ Ŝ_{-m}`.
* `CGP.gradedMultidegreePart S k m`: the part of the multidegree `k` of `𝕍(S)`, in the degree
  `m`.
* `CGP.IsPantsProduct S T k l j h p`: the bilinear map `p` is the map `P^⊔_{(k,l)}`.
* `CGP.IsTensorMap S T f`: the morphism `f` of graded vector spaces is `P^⊔`.
* `CGP.IsUnitMap e`: the morphism `e` of graded vector spaces is the unit map `u_0`.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The bilinear map `u` is the **disjoint union map** `V(S) ⊗ V(T) → V(S ⊔ T)`: it sends
`[M] ⊗ [M']` to `[M ⊔ M']`, for all decorated cobordisms `M` to `S` and `M'` to `T` from
surfaces without points and every disjoint union `M ⊔ M'` of the two.

See more: bcgp-non-semisimple-tqft p.14
Convention: a relation, given as a bilinear map; the disjoint union of two representatives is the relation `CGP.DecoratedCobordism.IsDisjointUnion`. -/
def IsUnionMap {S T : DecoratedSurface r}
    (u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)) : Prop :=
  ∀ (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
    (X : DecoratedCobordism (E.sum E') (S.sum T)),
    M.IsDisjointUnion M' X → u (StateSpace.of M) (StateSpace.of M') = StateSpace.of X

/-- The scalar `q ^ (-2 r' φ(k))`, for a family `k` of integers and a family `φ` of complex
numbers, where `φ(k) = ∑ k_i φ_i`, `q = e^{iπ/r}`, and `r' = r` for odd `r`, `r' = r / 2` for even
`r`: the eigenvalue of the degree cylinder of the class `φ` on the vectors of the multidegree
`k`.  It depends on the `φ_i` modulo `2` only. -/
def multidegreeScalar (r : ℕ) {n : ℕ} (k : Fin n → ℤ) (φ : Fin n → ℂ) : ℂ :=
  qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * ∑ i, k i * φ i)

/-- The map `V(Id_S^φ)` of the degree cylinder of a class `φ` of `H⁰(S; ℂ / 2ℤ)`, given by its
values on the components: the composite of the degree cylinder with a decorated cobordism
`(M, T, f, ω, n)` to `S` from a surface without points is `(M, T, f, ω + ∂φ, n)`, so the map
sends the vector `[(M, T, f, ω, n)]` to `[(M, T, f, ω + ∂φ, n)]`. -/
def StateSpace.degreeMap (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    StateSpace r S →ₗ[ℂ] StateSpace r S :=
  Submodule.mapQ _ _
    (Finsupp.lmapDomain ℂ ℂ (Filling.degreeShift φ))
    (stateKernel_le_comap_degreeShift S φ)

/-- The subspace `V_k(S)` of the vectors of `V(S)` of the **multidegree** `k`, for a family `k`
of integers indexed by the components of `S`: the vectors `v` with
`V(Id_S^φ) v = q ^ (-2 r' φ(k)) v` for every class `φ` of `H⁰(S; ℂ / 2ℤ)`, where `Id_S^φ` is the
degree cylinder of `φ`, `φ(k) = ∑ k_i φ_i`, `q = e^{iπ/r}`, and `r' = r` for odd `r`, `r' = r / 2`
for even `r`.

See more: bcgp-non-semisimple-tqft p.32
Convention: a class `φ` is given by complex numbers `φ_i` that represent its values on the components, in their order; the linear map `V(Id_S^φ)` is given by the formula `[(M, T, f, ω, n)] ↦ [(M, T, f, ω + ∂φ, n)]` of the same page; every `φ` has a degree cylinder whose map `V` is this one and no other (`CGP.exists_isDegreeCylinder_forall_eq_degreeMap`). -/
def multidegreePart (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) :
    Submodule ℂ (StateSpace r S) :=
  ⨅ φ : Fin S.numComponentsB → ℂ,
    Module.End.eigenspace
      (StateSpace.degreeMap S fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (multidegreeScalar r k φ)

/-- The index `-m` of the decorated sphere which is added to a surface in the degree `m`; it is
also the multidegree on that sphere. -/
abbrev sphereIndex (m : ℤ) : ℤ := -m

/-- The **graded vector space** `𝕍(S)` of the decorated surface `S`: the `ℤ`-graded complex
vector space whose part of degree `m` is `𝕍^m(S) = V(S ⊔ Ŝ_{-m})`, the vector space of the
disjoint union of `S` and the decorated sphere `Ŝ_{-m}`.

See more: bcgp-non-semisimple-tqft p.34
Convention: an object of Mathlib's category of graded modules over `ULift ℂ`, which is the field `ℂ` in the universe of the vector spaces `V(S)`; defined for all `r ≥ 1`: for `r = 1` and `4 ∣ r`, outside the source, it is zero, as the spaces `V` are. -/
def GradedStateSpace (S : DecoratedSurface r) : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) :=
  fun m => ModuleCat.of (ULift.{1} ℂ) (StateSpace r (S.sum (sphere r (sphereIndex m))))

/-- The morphism `f` of graded vector spaces from `𝕍(S)` to `𝕍(S')` is the map `𝕍(M)` **induced
by the decorated cobordism** `M` from `S` to `S'`: on the part of degree `m` it is the map
`V(M ⊔ Id)` of the disjoint union of `M` and the identity cylinder of the sphere `Ŝ_{-m}`.  This
disjoint union is asked to exist, and `f` to be the map `V` of every representative of it.

See more: bcgp-non-semisimple-tqft p.34
Convention: a relation between representatives: in every degree an identity cylinder of the sphere and a disjoint union of `M` and it exist, and the condition is asked for every such cylinder and every such union. -/
def IsGradedStateMap {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (f : GradedStateSpace S ⟶ GradedStateSpace S') : Prop :=
  ∀ m : ℤ,
    (∃ (I : DecoratedCobordism (sphere r (sphereIndex m)) (sphere r (sphereIndex m)))
        (X : DecoratedCobordism (S.sum (sphere r (sphereIndex m)))
          (S'.sum (sphere r (sphereIndex m)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (sphereIndex m)).surface.carrier ∞) ∧
        M.IsDisjointUnion I X) ∧
    ∀ (I : DecoratedCobordism (sphere r (sphereIndex m)) (sphere r (sphereIndex m)))
      (X : DecoratedCobordism (S.sum (sphere r (sphereIndex m)))
        (S'.sum (sphere r (sphereIndex m)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (sphereIndex m)).surface.carrier ∞) →
        M.IsDisjointUnion I X →
          ∃ g : StateSpace r (S.sum (sphere r (sphereIndex m))) →ₗ[ℂ]
              StateSpace r (S'.sum (sphere r (sphereIndex m))),
            IsStateMap X g ∧
              ∀ x : StateSpace r (S.sum (sphere r (sphereIndex m))), (f m).hom x = g x

/-- The multidegree `(k, -m)` of the surface `S ⊔ Ŝ_{-m}`, for a multidegree `k` of `S` and an
integer `m`: the family `k` on the components of `S`, followed by `-m` on the sphere.  For
`m = |k|` its entries add up to `0`. -/
def sphereMultidegree {n : ℕ} (k : Fin n → ℤ) (m : ℤ) : Fin (n + 1) → ℤ :=
  Fin.append k fun _ : Fin 1 => sphereIndex m

/-- The part `𝕍_k(S)` of the **multidegree** `k` of the graded vector space `𝕍(S)`, for a family
`k` of integers indexed by the components of `S`: the subspace `V_{(k, -|k|)}(S ⊔ Ŝ_{-|k|})` of
`𝕍^{|k|}(S) = V(S ⊔ Ŝ_{-|k|})`, where the degree `|k|` is the sum of the `k_i`.  The degree is
passed as an integer `m` with the equality `∑ k_i = m`.

See more: bcgp-non-semisimple-tqft p.34
Convention: the degree `|k|` of the source, the sum of the `k_i`, is passed as an integer `m` together with the equality `∑ k_i = m`, so that no sum of integers occurs in the type of the space `V(S ⊔ Ŝ_{-m})`. -/
def gradedMultidegreePart (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ)
    (_hm : ∑ i, k i = m) : Submodule ℂ (StateSpace r (S.sum (sphere r (-m)))) :=
  multidegreePart (S.sum (sphere r (-m))) (sphereMultidegree k m)

/-- The diffeomorphism `(S ⊔ A) ⊔ (T ⊔ B) ≃ (S ⊔ T) ⊔ (A ⊔ B)` of the surfaces of four decorated
surfaces which exchanges the two middle summands. -/
def sumMiddleSwap (S A T B : DecoratedSurface r) :
    ((S.sum A).sum (T.sum B)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((S.sum T).sum (A.sum B)).surface.carrier :=
  ((ClosedOrientedManifold.sumAssoc S.surface A.surface (T.surface.sum B.surface)).trans
    (ClosedOrientedManifold.sumCongr (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (((ClosedOrientedManifold.sumAssoc A.surface T.surface B.surface).symm.trans
        (ClosedOrientedManifold.sumCongr (ClosedOrientedManifold.sumComm A.surface T.surface)
          (Diffeomorph.refl (𝓡 2) B.surface.carrier ∞))).trans
        (ClosedOrientedManifold.sumAssoc T.surface A.surface B.surface)))).trans
    (ClosedOrientedManifold.sumAssoc S.surface T.surface (A.surface.sum B.surface)).symm

/-- The bilinear map `p` is the map
`P^⊔_{(k,l)} : V(S ⊔ Ŝ_k) ⊗ V(T ⊔ Ŝ_l) → V(S ⊔ T ⊔ Ŝ_j)` of the two decorated surfaces `S` and
`T`, for `j = k + l`: the composite of

* the disjoint union map `V(S ⊔ Ŝ_k) ⊗ V(T ⊔ Ŝ_l) → V((S ⊔ Ŝ_k) ⊔ (T ⊔ Ŝ_l))`;
* the map `V` of the reordering of the components, the mapping cylinder of the diffeomorphism
  `(S ⊔ Ŝ_k) ⊔ (T ⊔ Ŝ_l) ≃ (S ⊔ T) ⊔ (Ŝ_k ⊔ Ŝ_l)`;
* the map `V` of the disjoint union of the identity cylinder of `S ⊔ T` and the pants from
  `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`.

The reordering cylinder, the pants and the disjoint union of the identity cylinder and the
pants are asked to exist, and the last two maps to be the maps `V` of all their representatives.
The source introduces these maps for any number of surfaces; this is the map of two surfaces, the
one of which the product `P^⊔` is the sum.

See more: bcgp-non-semisimple-tqft p.34
See more: bcgp-non-semisimple-tqft p.31
Convention: the map of Definition 4.25 for two surfaces, the case that Section 5.2 uses; a relation, given as a bilinear map; the reordering cylinder, the pants and a disjoint union of an identity cylinder and a pants exist, and the last two maps are the maps `V` of every such cylinder and union. -/
def IsPantsProduct (S T : DecoratedSurface r) (k l j : ℤ) (h : j = k + l)
    (p : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))) : Prop :=
  ∃ (u : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum (sphere r k)).sum (T.sum (sphere r l))))
    (g₁ : StateSpace r ((S.sum (sphere r k)).sum (T.sum (sphere r l))) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum ((sphere r k).sum (sphere r l))))
    (g₂ : StateSpace r ((S.sum T).sum ((sphere r k).sum (sphere r l))) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))),
    IsUnionMap u ∧
    (∃ R : DecoratedCobordism ((S.sum (sphere r k)).sum (T.sum (sphere r l)))
        ((S.sum T).sum ((sphere r k).sum (sphere r l))),
      R.IsMappingCylinder (sumMiddleSwap S (sphere r k) T (sphere r l))) ∧
    (∀ R : DecoratedCobordism ((S.sum (sphere r k)).sum (T.sum (sphere r l)))
        ((S.sum T).sum ((sphere r k).sum (sphere r l))),
      R.IsMappingCylinder (sumMiddleSwap S (sphere r k) T (sphere r l)) → IsStateMap R g₁) ∧
    (∃ (I : DecoratedCobordism (S.sum T) (S.sum T))
        (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
        (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
          ((S.sum T).sum (sphere r j))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
        P.IsPants k l j h ∧ I.IsDisjointUnion P X) ∧
    (∀ (I : DecoratedCobordism (S.sum T) (S.sum T))
      (P : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
      (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
        ((S.sum T).sum (sphere r j))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) →
        P.IsPants k l j h → I.IsDisjointUnion P X → IsStateMap X g₂) ∧
    ∀ x y, p x y = g₂ (g₁ (u x y))

/-- The morphism `f` of graded vector spaces from `𝕍(S) ⊗ 𝕍(T)` to `𝕍(S ⊔ T)` is the map `P^⊔`,
the sum of the maps `P^⊔_{(-m,-n)}`: on the summand
`𝕍^m(S) ⊗ 𝕍^n(T) = V(S ⊔ Ŝ_{-m}) ⊗ V(T ⊔ Ŝ_{-n})` of the graded tensor product it is a map
`P^⊔_{(-m,-n)}`, with values in `V(S ⊔ T ⊔ Ŝ_{-m-n}) = 𝕍^{m+n}(S ⊔ T)`.

See more: bcgp-non-semisimple-tqft p.34
Convention: the graded tensor product is Mathlib's, whose part of degree `j` is the direct sum of the `𝕍^m(S) ⊗ 𝕍^n(T)` with `m + n = j`; the map is given by its restrictions to these summands. -/
def IsTensorMap (S T : DecoratedSurface r)
    (f : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)) : Prop :=
  ∀ (m n j : ℤ) (h : m + n = j),
    ∃ p : StateSpace r (S.sum (sphere r (sphereIndex m))) →ₗ[ℂ]
        StateSpace r (T.sum (sphere r (sphereIndex n))) →ₗ[ℂ]
        StateSpace r ((S.sum T).sum (sphere r (sphereIndex j))),
      IsPantsProduct S T (sphereIndex m) (sphereIndex n) (sphereIndex j)
        (by simp only [sphereIndex]; omega) p ∧
      ∀ (x : StateSpace r (S.sum (sphere r (sphereIndex m))))
        (y : StateSpace r (T.sum (sphere r (sphereIndex n)))),
        (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n j h ≫
          f j).hom (x ⊗ₜ[ULift.{1} ℂ] y) = p x y

/-- The morphism `e` of graded vector spaces from the unit, `ℂ` in the degree `0`, to `𝕍(∅)` is
the **unit map** `u_0`: it sends `1` to the vector of `𝕍^0(∅) = V(∅ ⊔ Ŝ_0)` given by the unit
ball, the ball bounded by `Ŝ_0` with the unknotted arc coloured by `V_0`.  The unit ball is
asked to exist.

See more: bcgp-non-semisimple-tqft p.36
See more: bcgp-non-semisimple-tqft p.26
Convention: the source identifies `∅ ⊔ Ŝ_0` with `Ŝ_0`; here the unit ball exists and the vector is that of the disjoint union of the identity cylinder of the empty surface and the unit ball, for every representative. -/
def IsUnitMap
    (e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
      GradedStateSpace (DecoratedSurface.empty r)) : Prop :=
  (∃ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall) ∧
  ∀ (I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
    (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))),
    I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) →
      B.IsUnitBall → I.IsDisjointUnion B X →
        ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv ≫
          e 0).hom (1 : ULift.{1} ℂ) = StateSpace.of X

end CGP
