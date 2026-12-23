/-
Relabelling, gluing and symmetry of Hamiltonian algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.Hamiltonian.Underlying
import Mathlib.Logic.Equiv.Sum

/-!
# Relabelling and gluing of Hamiltonian algebras

A field theory that sends the circle to `G` sends a surface to a Hamiltonian algebra for copies of
`G`, one for each boundary circle.  These are compared, glued and permuted here.

## Main definitions

* `HamiltonianAlgebra.IsIsomorphicAlong X Y e`: isomorphism up to a bijection of the groups.
* `HamiltonianAlgebra.IsCotangentAlong X e`: two factors exhibit `X` as `T*G`.
* `HamiltonianAlgebra.IsGluingAlong X Y Z i j e`: gluing along one factor of each.
* `HamiltonianAlgebra.IsSymmetric X`: an action of the permutations of the factors.
-/

noncomputable section

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {α β γ : Type}

/-- The Hamiltonian algebras `X` for the family of groups `H` and `Y` for the family `K` are
isomorphic, the factor `a` of `X` corresponding to the factor `e a` of `Y`, which is the same group.
In the symplectic case the isomorphism commutes with the scalings.  For semisimple groups these are
the isomorphisms of symplectic varieties that commute with the groups and with `ℂ^×`
(`HamiltonianAlgebra.isIsomorphicAlong_iff_symplectic`).

See more: moore-tachikawa-2d-tqfts-whose p.5
See more: standard textbooks
Convention: p.5's identification of two varieties on which one product of groups acts, whose factors are indexed by two sets matched by `e`; for `e` the identity it is `Isomorphic`. In the default, wider case of affine Hamiltonian Poisson schemes there is no `ℂ^×` action to commute with. -/
def IsIsomorphicAlong {symplectic : Prop} {H : α → ComplexAlgebraicGroup}
    {K : β → ComplexAlgebraicGroup} (X : HamiltonianAlgebra H symplectic)
    (Y : HamiltonianAlgebra K symplectic) (e : α ≃ β) (h : H = fun a ↦ K (e a) := by rfl) : Prop :=
  X.Isomorphic (h ▸ Y.reindex e)

/-- The Hamiltonian algebra `X` of `G^α`, for a set `α` of two factors, is the cotangent bundle
`T*G`, the factor `e (inl ())` acting by left and `e (inr ())` by right translations: functions,
symplectic form and moment maps are the canonical ones
(`HamiltonianAlgebra.isCotangentAlong_iff_vectorFields`).

See more: moore-tachikawa-2d-tqfts-whose p.5 -/
def IsCotangentAlong (X : HamiltonianAlgebra fun _ : α ↦ G) (e : Unit ⊕ Unit ≃ α) : Prop :=
  ((X.reindex e).split).IsCotangent

open scoped Classical in
/-- The chosen factor last among the factors. -/
def factorLast (i : α) : {a // a ≠ i} ⊕ Unit ≃ α where
  toFun := Sum.elim Subtype.val fun _ ↦ i
  invFun a := if h : a = i then .inr () else .inl ⟨a, h⟩
  left_inv := by
    rintro (⟨a, h⟩ | u)
    · simp [h]
    · simp
  right_inv a := by by_cases h : a = i <;> simp [h]

open scoped TensorProduct in
/-- The Hamiltonian algebra `Z` is the reduced composite of `X` and `Y`, as in `IsReducedComposite`
(`Supplements.Hamiltonian.isSymplecticComposite_underlying`), with the scaling that comes from
both.  For a reductive middle group it is the symplectic quotient: its points are the quotient by
this group of the set of the pairs of points whose moments have sum zero
(`HamiltonianAlgebra.isSymplecticComposite_iff_exists_isQuotientMap`).  For reductive middle groups
it consists of the functions that they fix, restricted to the zero locus of the moment map
(`Supplements.Hamiltonian.isSymplecticComposite_iff_fixed`).  All composites are isomorphic
(`HamiltonianAlgebra.IsSymplecticComposite.isomorphic`).

See more: moore-tachikawa-2d-tqfts-whose p.5 -/
def IsSymplecticComposite {symplectic : Prop} {A : α → ComplexAlgebraicGroup}
    {B : β → ComplexAlgebraicGroup} {C : γ → ComplexAlgebraicGroup}
    (X : HamiltonianAlgebra (Sum.elim A B) symplectic)
    (Y : HamiltonianAlgebra (Sum.elim B C) symplectic)
    (Z : HamiltonianAlgebra (Sum.elim A C) symplectic) : Prop :=
  ∃ π : invariantsModulo X.underlying Y.underlying
      (momentIdeal X.underlying Y.underlying).radical →ₐ[ℂ] Z.underlying.carrier,
    Function.Surjective π ∧
    (∀ z, π z = 0 ↔ (z : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) ∈
      (momentIdeal X.underlying Y.underlying).radical) ∧
    ((∀ z, ∃ w, w.1 ∈ invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying) ∧ π w = π z) ∧
      ∀ z w, z.1 ∈ invariantsModulo X.underlying Y.underlying
          (momentIdeal X.underlying Y.underlying) →
        w.1 ∈ invariantsModulo X.underlying Y.underlying
          (momentIdeal X.underlying Y.underlying) →
          ∃ r : invariantsModulo X.underlying Y.underlying
              (momentIdeal X.underlying Y.underlying).radical,
            (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
              (X.underlying.poisson.tensorProduct Y.underlying.poisson).bracket z.1 w.1 ∧
              π r = Z.underlying.poisson.bracket (π z) (π w)) ∧
    (∀ i g z, ∃ r : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical,
      (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
        Algebra.TensorProduct.map ((X.underlying.action (.inl i)).act g)
          (AlgHom.id ℂ Y.underlying.carrier) z.1 ∧
          π r = (Z.underlying.action (.inl i)).act g (π z)) ∧
    (∀ m g z, ∃ r : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical,
      (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
        Algebra.TensorProduct.map (AlgHom.id ℂ X.underlying.carrier)
          ((Y.underlying.action (.inr m)).act g) z.1 ∧
          π r = (Z.underlying.action (.inr m)).act g (π z)) ∧
    (∀ i ξ, ∃ r : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical,
      (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
        (X.underlying.action (.inl i)).comoment ξ ⊗ₜ 1 ∧
        π r = (Z.underlying.action (.inl i)).comoment ξ) ∧
    (∀ m ξ, ∃ r : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical,
      (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
        1 ⊗ₜ (Y.underlying.action (.inr m)).comoment ξ ∧
        π r = (Z.underlying.action (.inr m)).comoment ξ) ∧
    ∀ (h : symplectic) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) z,
      ∃ r : invariantsModulo X.underlying Y.underlying
        (momentIdeal X.underlying Y.underlying).radical,
      (r : X.underlying.carrier ⊗[ℂ] Y.underlying.carrier) =
        TensorProduct.map
          ((TensorProduct.rid ℂ X.carrier).toLinearMap ∘ₗ
            t.toLinearMap.lTensor X.carrier ∘ₗ (X.scaling h).coaction.1)
          ((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ
            t.toLinearMap.lTensor Y.carrier ∘ₗ (Y.scaling h).coaction.1) z.1 ∧
        π r = ((TensorProduct.rid ℂ Z.carrier).toLinearMap ∘ₗ
          t.toLinearMap.lTensor Z.carrier ∘ₗ (Z.scaling h).coaction.1) (π z)

/-- The Hamiltonian algebra `Z` is the gluing of `X` and `Y` along the factor `i` of `X` and the
factor `j` of `Y`, which are one group `G`: the composite of `X`, seen as a morphism from its other
factors `A` to `G`, and of `Y`, seen as a morphism from `G` to its other factors `B`.  The factors
of `Z` are `A` and `B`, placed along `e`.  For morphisms between single groups, `X` from `G₁` to
`G₂` and `Y` from `G₂` to `G₃`, this is their composite
(`Supplements.Hamiltonian.isGluingAlong_iff_isComposite`).

For holomorphic symplectic varieties this is the symplectic quotient by the diagonal `G`, with the
scaling that comes from both (on points, when every factor is one reductive group:
`HamiltonianAlgebra.isGluingAlong_iff_exists_isQuotientMap`).  For affine Hamiltonian Poisson
schemes it is the algebra of the invariants of the diagonal `G` in the quotient of the tensor
product of the algebras by the ideal generated by the sums of the two comoment images of the
elements of the Lie algebra.  The two agree when this ideal is radical
(`Supplements.Hamiltonian.isGluingAlong_underlying_iff`).

See more: moore-tachikawa-2d-tqfts-whose p.6
See more: Ginzburg–Kazhdan, construction of symplectic varieties arising in Sicilian theories (2018)
Convention: the page's case is `HamiltonianAlgebra _ True`; the default, wider case of affine Hamiltonian Poisson schemes has no `ℂ^×` action and keeps nilpotent functions, as Ginzburg and Kazhdan do. -/
def IsGluingAlong {symplectic : Prop} {H : α → ComplexAlgebraicGroup}
    {K : β → ComplexAlgebraicGroup} {L : γ → ComplexAlgebraicGroup}
    (X : HamiltonianAlgebra H symplectic) (Y : HamiltonianAlgebra K symplectic)
    (Z : HamiltonianAlgebra L symplectic) (i : α) (j : β)
    (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) : Prop :=
  ∃ (A : {a // a ≠ i} → ComplexAlgebraicGroup) (G : ComplexAlgebraicGroup)
    (B : {b // b ≠ j} → ComplexAlgebraicGroup)
    (hX : (fun x ↦ H (factorLast i x)) = Sum.elim A fun _ ↦ G)
    (hY : (fun x ↦ K (((Equiv.sumComm _ _).trans (factorLast j)) x)) = Sum.elim (fun _ ↦ G) B)
    (hZ : (fun x ↦ L (e x)) = Sum.elim A B),
    let X' : HamiltonianAlgebra (Sum.elim A fun _ ↦ G) symplectic := hX ▸ X.reindex (factorLast i)
    let Y' : HamiltonianAlgebra (Sum.elim (fun _ ↦ G) B) symplectic :=
      hY ▸ Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))
    let Z' : HamiltonianAlgebra (Sum.elim A B) symplectic := hZ ▸ Z.reindex e
    (symplectic → IsSymplecticComposite X' Y' Z') ∧
      (¬symplectic → IsComposite X'.underlying Y'.underlying Z'.underlying)

/-- The Hamiltonian algebra `X` of `G^α` has a symmetry: an action of the permutations of `α`
by Poisson automorphisms that permutes the actions of the factors and their comoment maps
compatibly. For finite `α` this is an action of the semidirect product of the permutations of `α`
and `G^α` that extends the action of `G^α` (`HamiltonianAlgebra.isSymmetric_iff_semidirectProduct`).

See more: moore-tachikawa-2d-tqfts-whose p.6 -/
def IsSymmetric (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ σ : Equiv.Perm α →* (X.carrier ≃ₐ[ℂ] X.carrier),
    (∀ p a b, σ p (X.poisson.bracket a b) = X.poisson.bracket (σ p a) (σ p b)) ∧
    (∀ p i g a, σ p ((X.action i).act g a) = (X.action (p i)).act g (σ p a)) ∧
    ∀ p i ξ, σ p ((X.action i).comoment ξ) = (X.action (p i)).comoment ξ

end HamiltonianAlgebra

namespace Supplements

open HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {α β γ : Type}

/-- Splitting the factors changes only the way in which the family of the groups is written. -/
theorem cast_eq_split {symplectic : Prop} {ι κ : Type}
    (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G) symplectic)
    (h : (fun _ ↦ G) = Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G) : h ▸ X = X.split := by
  refine eq_of_heq ((eqRec_heq (φ := fun F ↦ HamiltonianAlgebra F symplectic) h X).trans ?_)
  obtain ⟨A, P, a, h₁, h₂, h₃, s, h₄, h₅⟩ := X
  unfold split
  congr! 1
  refine Function.hfunext rfl ?_
  rintro (i | k) _ ⟨⟩ <;> rfl

/-- Gluing when all factors are copies of one group. -/
theorem isGluingAlong_power_iff {symplectic : Prop}
    {X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic}
    {Y : HamiltonianAlgebra (fun _ : β ↦ G) symplectic}
    {Z : HamiltonianAlgebra (fun _ : γ ↦ G) symplectic} {i : α} {j : β}
    {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} :
    X.IsGluingAlong Y Z i j e ↔
      (symplectic → IsSymplecticComposite (X.reindex (factorLast i)).split
        (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split (Z.reindex e).split) ∧
      (¬symplectic → IsComposite (X.reindex (factorLast i)).split.underlying
        (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split.underlying
        (Z.reindex e).split.underlying) := by
  constructor
  · rintro ⟨A, G', B, hX, hY, hZ, h⟩
    obtain rfl : A = fun _ ↦ G := funext fun a ↦ (congrFun hX (.inl a)).symm
    obtain rfl : B = fun _ ↦ G := funext fun b ↦ (congrFun hY (.inr b)).symm
    obtain rfl : G = G' := congrFun hX (.inr ())
    simpa only [cast_eq_split] using h
  · intro h
    refine ⟨fun _ ↦ G, G, fun _ ↦ G, funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl),
      funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl), funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl), ?_⟩
    simpa only [cast_eq_split] using h

/-- The gluing of affine Hamiltonian Poisson schemes along copies of one group. -/
theorem isGluingAlong_iff {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i : α} {j : β}
    {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} :
    X.IsGluingAlong Y Z i j e ↔ IsComposite (X.reindex (factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split (Z.reindex e).split := by
  rw [isGluingAlong_power_iff, underlying_eq, underlying_eq, underlying_eq]
  exact ⟨fun h ↦ h.2 not_false, fun h ↦ ⟨False.elim, fun _ ↦ h⟩⟩

/-- The gluing of holomorphic symplectic varieties along copies of one group. -/
theorem isGluingAlong_symplectic_iff {X : HamiltonianAlgebra (fun _ : α ↦ G) True}
    {Y : HamiltonianAlgebra (fun _ : β ↦ G) True} {Z : HamiltonianAlgebra (fun _ : γ ↦ G) True}
    {i : α} {j : β} {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} :
    X.IsGluingAlong Y Z i j e ↔ IsSymplecticComposite (X.reindex (factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split (Z.reindex e).split :=
  isGluingAlong_power_iff.trans
    ⟨fun h ↦ h.1 ⟨⟩, fun h ↦ ⟨fun _ ↦ h, fun h' ↦ (h' ⟨⟩).elim⟩⟩

end Supplements
