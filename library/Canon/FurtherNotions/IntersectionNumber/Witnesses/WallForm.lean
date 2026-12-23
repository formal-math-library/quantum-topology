/-
The Wall form of a regular covering.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.BilinearForm
import Canon.FurtherNotions.IntersectionNumber.Witnesses.CoverOrientation
import Canon.FurtherNotions.IntersectionNumber.Witnesses.DeckGroup
import Canon.FurtherNotions.IntersectionNumber.Witnesses.Translates

/-!
# The Wall form of a regular covering

The covering transformations of a regular covering `p : E → X` form the quotient of `π₁(X)` by the
image `N` of `π₁(E)`.  So the intersection numbers of a class with the translates of another one are
the coefficients of an element of the group ring of `π₁(X)/N`.  These elements are the values of a
form that is sesquilinear and, up to a sign, hermitian.

## Main results

* `FurtherNotions.Wall.isIntersectionNumber_iff`: the coefficients, by covering transformations.
* `FurtherNotions.Wall.exists_isIntersectionNumber`: two classes have a Wall intersection number.
* `FurtherNotions.Wall.IsIntersectionNumber.translate`, `FurtherNotions.Wall.IsIntersectionNumber.symm`:
  translates, and the symmetry.
* `FurtherNotions.Wall.exists_form`: the form of a regular covering.
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology

noncomputable section

namespace FurtherNotions.Wall

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ} {o : Orientation (k + k) E}
  {p : C(E, X)} {e₀ : E} {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal] {x y : H k E}
  {f g : MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N)}

section Cover

variable [PathConnectedSpace E] (hp : IsNormalCovering p) (hs : Function.Surjective p)
  (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
  (hN : (FundamentalGroup.Concat.map p rfl).range = N)

include hp hs ho hN

/-- **The coefficients**, for an isomorphism of the group of covering transformations to `π₁(X)/N`
that sends a transformation to the loop below a path from the base point to its translate. -/
theorem isIntersectionNumber_iff
    {φ : deckTransformations p ≃* FundamentalGroup.Concat X (p e₀) ⧸ N}
    (hφ : ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = loop (congrFun τ.2 e₀) γ) :
    IsIntersectionNumber o p N x y f ↔ ∀ τ : deckTransformations p,
      MixedLemmas.IsIntersectionNumber o x (push (τ.1 : C(E, E)) y) (f.coeff (φ τ)) := by
  refine ⟨fun h τ => ?_, fun h => ⟨hp, hs, inferInstance, ho, hN, fun τ γ => ?_⟩⟩
  · rw [hφ τ (PathConnectedSpace.somePath _ _)]
    exact h.2.2.2.2.2 τ _
  · have h1 := h τ
    rwa [hφ τ γ] at h1

/-- **Existence.**  Two classes with an intersection number have a Wall intersection number. -/
theorem exists_isIntersectionNumber [T2Space X] {m : ℤ}
    (h : MixedLemmas.IsIntersectionNumber o x y m) : ∃ f, IsIntersectionNumber o p N x y f := by
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  obtain ⟨f, hf⟩ := exists_finsupp (ρ := fun a => (φ.symm a).1)
    (fun C K hC hK => (finite_setOf_deck_mem hp hC hK).preimage (f := φ.symm)
      φ.symm.injective.injOn) h
  refine ⟨.ofCoeff f, (isIntersectionNumber_iff hp hs ho hN hφ).2 fun τ => ?_⟩
  have h1 := hf (φ τ)
  rwa [φ.symm_apply_apply] at h1

end Cover

variable (hE : IsTopologicalManifold (k + k) E) (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)

include hE hk

/-- **Uniqueness.** -/
theorem IsIntersectionNumber.eq (h : IsIntersectionNumber o p N x y f)
    (h' : IsIntersectionNumber o p N x y g) : f = g := by
  obtain ⟨hp, hs, _, ho, hN, -⟩ := id h
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  ext a
  obtain ⟨τ, rfl⟩ := φ.surjective a
  exact ((isIntersectionNumber_iff hp hs ho hN hφ).1 h τ).eq hE hk
    ((isIntersectionNumber_iff hp hs ho hN hφ).1 h' τ)

include hX

/-- **Translates.**  If the covering transformation `τ` is the group element `a`, then
`λ(τx, y) = a λ(x, y)` and `λ(x, τy) = λ(x, y) a⁻¹`. -/
theorem IsIntersectionNumber.translate (h : IsIntersectionNumber o p N x y f)
    (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)) :
    IsIntersectionNumber o p N (push (τ.1 : C(E, E)) x) y
        (.single (loop (congrFun τ.2 e₀) γ) 1 * f) ∧
      IsIntersectionNumber o p N x (push (τ.1 : C(E, E)) y)
        (f * .single (loop (congrFun τ.2 e₀) γ)⁻¹ 1) := by
  have := hE.t2Space
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨hp, hs, _, ⟨o', ho'⟩, hN, -⟩ := id h
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  have h0 {x y f} := isIntersectionNumber_iff (x := x) (y := y) (f := f) hp hs ⟨o', ho'⟩ hN hφ
  rw [← hφ τ γ]
  refine ⟨h0.2 fun σ => ?_, h0.2 fun σ => ?_⟩
  · have h1 := (h0.1 h (τ⁻¹ * σ)).map τ.1
      (preservesOn_deck hE hX hp.isCoveringMap.isLocalHomeomorph ho' τ)
    have h2 : push (τ.1 : C(E, E)) (push ((τ⁻¹ * σ).1 : C(E, E)) y) = push (σ.1 : C(E, E)) y := by
      rw [push_push]
      congr 1
      exact congrArg push (ContinuousMap.ext fun e =>
        congrArg (fun ρ : deckTransformations p => ρ.1 e) (mul_inv_cancel_left τ σ))
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, ← map_inv, ← map_mul]
    exact h2 ▸ h1
  · rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, inv_inv, ← map_mul, push_push]
    exact h0.1 h (σ * τ)

/-- **Symmetry**: `λ(y, x)` is `(-1)ᵏ` times the conjugate of `λ(x, y)`. -/
theorem IsIntersectionNumber.symm (h : IsIntersectionNumber o p N x y f)
    (h' : IsIntersectionNumber o p N y x g) (a) : g.coeff a = (-1) ^ k * f.coeff a⁻¹ := by
  have := hE.t2Space
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨hp, hs, _, ⟨o', ho'⟩, hN, -⟩ := id h
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  obtain ⟨τ, rfl⟩ := φ.surjective a
  have h1 := ((isIntersectionNumber_iff hp hs ⟨o', ho'⟩ hN hφ).1 h τ⁻¹).map τ.1
    (preservesOn_deck hE hX hp.isCoveringMap.isLocalHomeomorph ho' τ)
  have h2 : push (τ.1 : C(E, E)) (push ((τ⁻¹).1 : C(E, E)) y) = y := by
    rw [push_push]
    refine Eq.trans (congrArg (fun q => push q y) (ContinuousMap.ext fun e => ?_)) (push_id y)
    exact congrArg (fun ρ : deckTransformations p => ρ.1 e) (mul_inv_cancel τ)
  rw [← map_inv]
  exact (h2 ▸ h1).symm hE hk ((isIntersectionNumber_iff hp hs ⟨o', ho'⟩ hN hφ).1 h' τ)

omit hX in
/-- **The Wall form.**  The Wall intersection numbers of a regular covering are the values of a
biadditive form. -/
theorem exists_form [T2Space X] [PathConnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ Λ : H k E →+ H k E →+ MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N),
      ∀ x y f, IsIntersectionNumber o p N x y f ↔ f = Λ x y := by
  obtain ⟨Q, -, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber hE hk o
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  have h0 {x y f} := isIntersectionNumber_iff (x := x) (y := y) (f := f) hp hs ho hN hφ
  choose Λ hΛ using fun x y : H k E =>
    exists_isIntersectionNumber (N := N) hp hs ho hN ((hQ x y _).2 rfl)
  have hΛ' : ∀ x y (τ : deckTransformations p),
      (Λ x y).coeff (φ τ) = Q x (push (τ.1 : C(E, E)) y) := fun x y τ =>
    (hQ _ _ _).1 (h0.1 (hΛ x y) τ)
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (Λ x) fun y y' => ?_)
    fun x x' => AddMonoidHom.ext fun y => ?_, fun x y f => ⟨fun h => h.eq hE hk (hΛ x y),
      fun h => h ▸ hΛ x y⟩⟩
  · ext a
    obtain ⟨τ, rfl⟩ := φ.surjective a
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hΛ', hΛ', hΛ', map_add, map_add]
  · ext a
    obtain ⟨τ, rfl⟩ := φ.surjective a
    refine (hΛ' (x + x') y τ).trans ?_
    rw [map_add, LinearMap.add_apply, ← hΛ' x y τ, ← hΛ' x' y τ]
    rfl

end FurtherNotions.Wall
