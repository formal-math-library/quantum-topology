/-
Tests of the bialgebra axioms over a power series ring.
-/
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Hadic.BialgebraLink
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.QuantumGroup.UhHopf
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Tests for `Canon.Hadic.Bialgebra`

For `Hadic.IsBialgebra`:

* the ring `k⟦X⟧` itself and the Drinfeld–Jimbo algebra `U_h(𝔤)`, with its coproduct and its
  counit, satisfy the axioms;
* a bialgebra over `k⟦X⟧`, in Mathlib's sense, satisfies them for its coproduct followed by the
  map to the completed tensor square;
* on the product `k⟦X⟧ × k⟦X⟧` the map `a ↦ a ⊗̂ 1` is coassociative and has every algebra map
  to `k⟦X⟧` for right counit, but with the first projection it fails the left counit law;
* the counit of a bialgebra is unique, it vanishes on primitive elements and is idempotent on
  group-like elements;
* for an algebra that is separated and complete in the `h`-adic topology, as a topologically
  free algebra is, the axioms are coassociativity and the counit laws read in the algebra
  itself, `∑ ε(x₁) x₂ = x = ∑ x₁ ε(x₂)`;
* coassociativity forces the element `g` of a skew-primitive element `x`, with
  `Δ x = x ⊗̂ g + 1 ⊗̂ x`, to be group-like after tensoring with `x`.
-/

namespace Hadic.BialgebraSanity

open PowerSeries TensorProduct

universe u

/-! ### Examples -/

section Examples

variable {k : Type u} [CommRing k]

/-- The ring `k⟦X⟧` itself, with the structure map to its completed tensor square for coproduct
and the identity for counit, is a bialgebra. -/
theorem isBialgebra_powerSeries :
    IsBialgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) (AlgHom.id k⟦X⟧ k⟦X⟧) :=
  isBialgebra_self k

/-- The Drinfeld–Jimbo algebra `U_h(𝔤)` with its coproduct and its counit is a bialgebra. -/
theorem isBialgebra_uh [Algebra ℚ k] {I : Type*} (C : QuantumGroup.CartanDatum I) (t : k⟦X⟧) :
    IsBialgebra k (QuantumGroup.UhB.comul k C t) (QuantumGroup.UhB.counit k C t) :=
  QuantumGroup.UhB.isBialgebra k C t

/-- On the product `k⟦X⟧ × k⟦X⟧` the map `a ↦ a ⊗̂ 1`, with the first projection in the place of
a counit, does not satisfy the bialgebra axioms: the left counit law fails on `(1, 0)`. -/
theorem not_isBialgebra_inl [Nontrivial k] :
    ¬ IsBialgebra k (inl k (k⟦X⟧ × k⟦X⟧) (k⟦X⟧ × k⟦X⟧)) (AlgHom.fst k⟦X⟧ k⟦X⟧ k⟦X⟧) := by
  intro h
  have e := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.snd k⟦X⟧ k⟦X⟧ k⟦X⟧)
    fun _ _ => Commute.all _ _) (h.counit_comul ((1, 0) : k⟦X⟧ × k⟦X⟧))
  rw [inl_apply, completedTensorMap_tmul, completedTensorLift_tmul, completedTensorLift_tmul]
    at e
  simp at e

end Examples

/-! ### Bialgebras in Mathlib's sense -/

section Link

variable {k : Type u} [CommRing k]

/-- A bialgebra over `k⟦X⟧`, in Mathlib's sense, satisfies the axioms for its coproduct, read in
the completed tensor square, and its counit. -/
theorem isBialgebra_bialgebra {H : Type*} [Ring H] [Bialgebra k⟦X⟧ H] :
    IsBialgebra k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
      (Bialgebra.counitAlgHom k⟦X⟧ H) :=
  isBialgebra_of_bialgebra k H

end Link

/-! ### Consequences of the counit laws -/

section Counit

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε ε' : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The counit of a bialgebra is determined by the coproduct. -/
theorem counit_unique (h : IsBialgebra k Δ ε) (h' : IsBialgebra k Δ ε') : ε = ε' := by
  refine AlgHom.ext fun x => ?_
  have e1 : completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε' (fun _ _ => Commute.all _ _)
      (completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ x)) = ε' x := by
    rw [h.counit_comul, completedTensorLift_tmul, map_one, one_mul]
  have e2 : completedTensorLift k ε (AlgHom.id k⟦X⟧ k⟦X⟧) (fun _ _ => Commute.all _ _)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε' (Δ x)) = ε x := by
    rw [h'.comul_counit, completedTensorLift_tmul, map_one, mul_one]
  have c1 : (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε' fun _ _ => Commute.all _ _).comp
      (completedTensorMap k ε (AlgHom.id k⟦X⟧ A)) =
      completedTensorLift k ε ε' fun _ _ => Commute.all _ _ :=
    completedTensorLift_unique k ε ε' _ _
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, mul_one])
      fun b => by
        rw [AlgHom.comp_apply, inr_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, one_mul]
  have c2 : (completedTensorLift k ε (AlgHom.id k⟦X⟧ k⟦X⟧) fun _ _ => Commute.all _ _).comp
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) ε') =
      completedTensorLift k ε ε' fun _ _ => Commute.all _ _ :=
    completedTensorLift_unique k ε ε' _ _
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, mul_one])
      fun b => by
        rw [AlgHom.comp_apply, inr_apply, completedTensorMap_tmul, completedTensorLift_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, one_mul]
  exact e2.symm.trans ((AlgHom.congr_fun c2 (Δ x)).trans
    ((AlgHom.congr_fun c1 (Δ x)).symm.trans e1))

/-- The counit of a bialgebra vanishes on primitive elements. -/
theorem counit_of_primitive (h : IsBialgebra k Δ ε) {x : A}
    (hx : Δ x = tmul k x 1 + tmul k 1 x) : ε x = 0 := by
  have e := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε fun _ _ => Commute.all _ _)
    (h.counit_comul x)
  rw [hx, map_add, completedTensorMap_tmul, completedTensorMap_tmul, map_add,
    completedTensorLift_tmul, completedTensorLift_tmul, completedTensorLift_tmul] at e
  simpa using e

/-- The counit of a bialgebra is idempotent on group-like elements. -/
theorem counit_mul_self_of_groupLike (h : IsBialgebra k Δ ε) {g : A} (hg : Δ g = tmul k g g) :
    ε g * ε g = ε g := by
  have e := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) ε fun _ _ => Commute.all _ _)
    (h.counit_comul g)
  rw [hg, completedTensorMap_tmul, completedTensorLift_tmul, completedTensorLift_tmul] at e
  simpa using e

end Counit

/-! ### Complete algebras -/

section Complete

variable (k : Type u) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)

/-- For an algebra `A` that is separated and complete in the `h`-adic topology, the algebra map
`a ⊗̂ b ↦ ε(a) b` from `A ⊗̂ A` to `A`. -/
noncomputable def counitLeft : completedTensor k A A →ₐ[k⟦X⟧] A :=
  completedTensorLift k ((Algebra.ofId k⟦X⟧ A).comp ε) (AlgHom.id k⟦X⟧ A)
    fun a b => Algebra.commute_algebraMap_left (ε a) b

/-- For an algebra `A` that is separated and complete in the `h`-adic topology, the algebra map
`a ⊗̂ b ↦ ε(b) a` from `A ⊗̂ A` to `A`. -/
noncomputable def counitRight : completedTensor k A A →ₐ[k⟦X⟧] A :=
  completedTensorLift k (AlgHom.id k⟦X⟧ A) ((Algebra.ofId k⟦X⟧ A).comp ε)
    fun a b => Algebra.commute_algebraMap_right (ε b) a

/-- The map `counitLeft` sends `a ⊗̂ b` to `ε(a) b`. -/
theorem counitLeft_tmul (a b : A) : counitLeft k ε (tmul k a b) = ε a • b :=
  (completedTensorLift_tmul k _ _ _ a b).trans (Algebra.smul_def (ε a) b).symm

/-- The map `counitRight` sends `a ⊗̂ b` to `ε(b) a`. -/
theorem counitRight_tmul (a b : A) : counitRight k ε (tmul k a b) = ε b • a :=
  (completedTensorLift_tmul k _ _ _ a b).trans
    ((Algebra.commutes (ε b) a).symm.trans (Algebra.smul_def (ε b) a).symm)

/-- For an algebra `A` that is separated and complete in the `h`-adic topology, as a
topologically free algebra is, the axioms are the usual ones of a topological bialgebra: `Δ` is
coassociative and the counit laws hold in `A` itself, `∑ ε(x₁) x₂ = x = ∑ x₁ ε(x₂)` for
`Δ x = ∑ x₁ ⊗̂ x₂`. -/
theorem isBialgebra_iff_of_isAdicComplete :
    IsBialgebra k Δ ε ↔ IsCoassociative k A Δ ∧
      (∀ x : A, counitLeft k ε (Δ x) = x) ∧ ∀ x : A, counitRight k ε (Δ x) = x := by
  constructor
  · intro h
    refine ⟨h.coassoc, fun x => ?_, fun x => ?_⟩
    · obtain ⟨L, hL⟩ : ∃ L : completedTensor k k⟦X⟧ A →ₐ[k⟦X⟧] A, ∀ y : A, L (tmul k 1 y) = y :=
        ⟨completedTensorLift k (Algebra.ofId k⟦X⟧ A) (AlgHom.id k⟦X⟧ A)
          (fun r b => Algebra.commute_algebraMap_left r b),
          fun y => (completedTensorLift_tmul k _ _ _ 1 y).trans
            (by rw [map_one, one_mul, AlgHom.id_apply])⟩
      have e := completedTensorMap_counit_id k (counitLeft k ε) (counitLeft_tmul k ε) (Δ x)
      rw [h.counit_comul] at e
      exact ((hL x).symm.trans ((congrArg L e).trans (hL _))).symm
    · obtain ⟨L, hL⟩ : ∃ L : completedTensor k A k⟦X⟧ →ₐ[k⟦X⟧] A, ∀ y : A, L (tmul k y 1) = y :=
        ⟨completedTensorLift k (AlgHom.id k⟦X⟧ A) (Algebra.ofId k⟦X⟧ A)
          (fun a r => Algebra.commute_algebraMap_right r a),
          fun y => (completedTensorLift_tmul k _ _ _ y 1).trans
            (by rw [map_one, mul_one, AlgHom.id_apply])⟩
      have e := completedTensorMap_id_counit k (counitRight k ε) (counitRight_tmul k ε) (Δ x)
      rw [h.comul_counit] at e
      exact ((hL x).symm.trans ((congrArg L e).trans (hL _))).symm
  · rintro ⟨hΔ, hl, hr⟩
    exact IsBialgebra.of_counitMaps k hΔ (counitLeft k ε) (counitRight k ε)
      (counitLeft_tmul k ε) (counitRight_tmul k ε) hl hr

/-- In a bialgebra that is separated and complete, if `Δ x = ∑ aᵢ ⊗̂ bᵢ` then
`∑ ε(aᵢ) bᵢ = x = ∑ ε(bᵢ) aᵢ`: the counit laws in Sweedler's notation. -/
theorem sum_counit_smul_of_isBialgebra {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε) {ι : Type*} (s : Finset ι) (a b : ι → A)
    {x : A} (hx : Δ x = ∑ i ∈ s, tmul k (a i) (b i)) :
    ∑ i ∈ s, ε (a i) • b i = x ∧ ∑ i ∈ s, ε (b i) • a i = x := by
  obtain ⟨-, hl, hr⟩ := (isBialgebra_iff_of_isAdicComplete k Δ ε).1 h
  refine ⟨?_, ?_⟩
  · rw [← hl x, hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => (counitLeft_tmul k ε (a i) (b i)).symm
  · rw [← hr x, hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => (counitRight_tmul k ε (a i) (b i)).symm

/-- The algebra `S[[h]]` of formal series over a `k`-algebra `S` is topologically free, hence
separated and complete: on it the axioms are coassociativity and the counit laws read in `S[[h]]`
itself. -/
theorem isBialgebra_formalSeries_iff (S : Type*) [Ring S] [Algebra k S]
    (Δ : FormalSeries S →ₐ[k⟦X⟧] completedTensor k (FormalSeries S) (FormalSeries S))
    (ε : FormalSeries S →ₐ[k⟦X⟧] k⟦X⟧) :
    IsBialgebra k Δ ε ↔ IsCoassociative k (FormalSeries S) Δ ∧
      (∀ x : FormalSeries S, counitLeft k ε (Δ x) = x) ∧
        ∀ x : FormalSeries S, counitRight k ε (Δ x) = x :=
  isBialgebra_iff_of_isAdicComplete k Δ ε

end Complete

/-! ### A consequence of coassociativity -/

section Coassoc

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- In a bialgebra, if `Δ x = x ⊗̂ g + 1 ⊗̂ x` then `x ⊗̂ Δ g = x ⊗̂ (g ⊗̂ g)`: the element `g` of
a skew-primitive element is group-like after tensoring with `x`. -/
theorem tmul_comul_of_skewPrimitive (h : IsBialgebra k Δ ε) {x g : A}
    (hx : Δ x = tmul k x g + tmul k 1 x) : tmul k x (Δ g) = tmul k x (tmul k g g) := by
  have e := IsCoassociative.apply k h.coassoc x
  simp only [hx, map_add, completedTensorMap_tmul, AlgHom.id_apply, add_tmul, tmul_add,
    completedTensorAssoc_tmul, map_one, ← tmul_one_one k] at e
  exact (add_right_cancel ((add_assoc _ _ _).symm.trans e)).symm

end Coassoc

end Hadic.BialgebraSanity
