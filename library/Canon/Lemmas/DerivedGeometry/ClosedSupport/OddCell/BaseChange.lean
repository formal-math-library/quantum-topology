import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Restriction

/-!
# Shifted restriction and base change

For a map of odd cells, that is a commutative square of `R[e]` over `R` to `R'[e']` over `R'`
sending `e` to `e'`, shifted restriction commutes with base change.

* `DerivedGeometry.IsOddCell.restrictionD_baseChange`: the differentials correspond.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.IsOddCell

open Twist SemifreeModule

variable {k : Type v} [CommRing k] {R A R' A' : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} {φ' : R' ⟶ A'} {f' : R'.carrier} {e' : A'.carrier} (h : IsOddCell φ f e)
  (h' : IsOddCell φ' f' e') {ψ : R ⟶ R'} {χ : A ⟶ A'}
  (hsq : φ ≫ χ = ψ ≫ φ') (he : χ.toAlgHom e = e')

include h h' hsq he in
/-- A map of odd cells sends the equation to the equation. -/
theorem map_base : ψ.toAlgHom f = f' := by
  have e₁ : φ'.toAlgHom (ψ.toAlgHom f) = φ'.toAlgHom f' := by
    refine (congrArg (fun g : R ⟶ A' => g.toAlgHom f) hsq).symm.trans ?_
    show χ.toAlgHom (φ.toAlgHom f) = _
    rw [← h.d_gen, χ.map_d, he, h'.d_gen]
  have := congrArg h'.fst e₁
  rwa [h'.fst_map, h'.fst_map] at this

include h hsq he in
/-- A map of odd cells in coefficients. -/
theorem map_eq (c : A.carrier) :
    χ.toAlgHom c = φ'.toAlgHom (ψ.toAlgHom (h.fst c)) + e' * φ'.toAlgHom (ψ.toAlgHom (h.snd c)) := by
  have hc : ∀ a, χ.toAlgHom (φ.toAlgHom a) = φ'.toAlgHom (ψ.toAlgHom a) := fun a =>
    congrArg (fun g : R ⟶ A' => g.toAlgHom a) hsq
  conv_lhs => rw [← h.map_fst_add_gen_mul_snd c]
  rw [map_add, map_mul, hc, hc, he]

include hsq he in
theorem fst_map_square (c : A.carrier) : h'.fst (χ.toAlgHom c) = ψ.toAlgHom (h.fst c) := by
  rw [h.map_eq hsq he, h'.fst_apply]

include hsq he in
theorem snd_map_square (c : A.carrier) : h'.snd (χ.toAlgHom c) = ψ.toAlgHom (h.snd c) := by
  rw [h.map_eq hsq he, h'.snd_apply]

include hsq he in
/-- **Shifted restriction commutes with base change.** -/
theorem restrictionD_baseChange {ι : Type u} (δ : ι → ι →₀ A.carrier) (s : ι ⊕ ι) :
    h'.restrictionD (fun i => (δ i).mapRange χ.toAlgHom (map_zero _)) s =
      (h.restrictionD δ s).mapRange ψ.toAlgHom (map_zero _) := by
  rcases s with i | i
  · refine Finsupp.ext fun t => ?_
    rcases t with j | j
    · exact h.fst_map_square h' hsq he (δ i j)
    · show Finsupp.single i (-f') j = ψ.toAlgHom (Finsupp.single i (-f) j)
      rw [← h.map_base h' hsq he, ← map_neg]
      exact (Finsupp.apply_single ψ.toAlgHom i (-f) j).symm
  · refine Finsupp.ext fun t => ?_
    rcases t with j | j
    · show -h'.snd (χ.toAlgHom (δ i j)) = ψ.toAlgHom (-h.snd (δ i j))
      rw [h.snd_map_square h' hsq he, map_neg]
    · show -twist R' (h'.fst (χ.toAlgHom (δ i j))) = ψ.toAlgHom (-twist R (h.fst (δ i j)))
      rw [h.fst_map_square h' hsq he, map_neg, map_twist]

end DerivedGeometry.IsOddCell
