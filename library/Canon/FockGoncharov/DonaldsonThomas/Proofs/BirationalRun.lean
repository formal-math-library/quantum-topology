import Canon.GarsideBaxter.BirationalAgreement
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MonomialMap

/-!
# Runs and monomial maps are birational maps of the torus

A positive rational self-map of the torus whose values at the positive points are all the positive
points, and which a positive rational map undoes generically, is a birational map defined over
`ℚ`.  Runs of mutations that return to their seed and invertible monomial maps are such maps.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isBirationalSelfMap_of_positive`: the general statement.
* `GarsideBaxter.DonaldsonThomas.isBirationalSelfMap_run`: a run with a relabelling.
* `GarsideBaxter.DonaldsonThomas.isBirationalSelfMap_monomial`: an invertible monomial map.
-/

namespace GarsideBaxter.DonaldsonThomas

open Cluster MvPolynomial

variable {I : Type*} [Finite I]

/-- A positive rational map onto the positive points that is generically undone by a positive
rational map is a birational map of the torus over `ℚ`. -/
theorem isBirationalSelfMap_of_positive {f g : ∀ (K : Type) [Field K], (I → K) → I → K}
    (hf : ∀ i, IsPositiveRational fun K _ _ x => f K x i)
    (hg : ∀ i, IsPositiveRational fun K _ _ x => g K x i)
    (hsurj : ∀ y : I → ℝ, (∀ i, 0 < y i) → ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, f ℝ x i = y i)
    (hgf : HoldsGenerically fun K _ _ x => ∀ i, g K (f K x) i = x i) :
    IsBirationalSelfMap f := by
  have hcomp : ∀ {P : ∀ (K : Type) [Field K] [CharZero K], (I → K) → Prop},
      HoldsGenerically P → HoldsGenerically fun K _ _ x => P K (f K x) := fun h =>
    (h.comp_positiveRational hf hsurj).mono fun _ _ _ _ _ hx => hx.2
  refine ⟨fun p hp => hcomp (P := fun _ _ _ x => aeval x p ≠ 0)
    ⟨p, hp, fun _ _ _ _ _ h => h⟩, ?_⟩
  have hrat : ∀ {h : ∀ (K : Type) [Field K], (I → K) → I → K},
      (∀ i, IsPositiveRational fun K _ _ x => h K x i) →
      ∃ N D : I → MvPolynomial I ℚ, HoldsGenerically fun K _ _ x =>
        ∀ i, aeval x (D i) ≠ 0 ∧ h K x i = aeval x (N i) / aeval x (D i) := by
    intro h hh
    choose q N D hpos hval using hh
    refine ⟨N, D, HoldsGenerically.forall_finite fun i => ⟨q i, fun h0 => ?_,
      fun K _ _ x _ hqx => (hval i K x hqx).2⟩⟩
    have := (hpos i (fun _ => 1) fun _ => one_pos).1
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨N, D, hND⟩ := hrat hf
  obtain ⟨N', D', hND'⟩ := hrat hg
  obtain ⟨q, hq, h⟩ := (hND.and ((hND'.comp_positiveRational hf hsurj))).and hgf
  refine ⟨q, N, D, N', D', hq, fun K _ _ x hx hqx i => ?_⟩
  obtain ⟨⟨h1, hne, h2⟩, h3⟩ := h K x hx hqx
  exact ⟨⟨(h1 i).1, hne i, (h1 i).2⟩, (h2 i).1, (h2 i).2.symm.trans (h3 i)⟩

/-- A run of mutations followed by a relabelling is a birational map of the torus over `ℚ`. -/
theorem isBirationalSelfMap_run [DecidableEq I] (ε : Matrix I I ℤ) (ks : List I)
    (π : Equiv.Perm I) :
    IsBirationalSelfMap fun _ _ x i => xMutationRun ε ks x (π i) := by
  let ε' : Matrix I I ℤ := Matrix.of fun a b => ks.foldl (matrixMutation id) ε (π a) (π b)
  refine isBirationalSelfMap_of_positive
    (g := fun _ _ y i => xMutationRun ε' (ks.reverse.map π.symm) y (π.symm i))
    (fun i => isPositiveRational_run ks ε (fun a _ _ _ x => x a) IsPositiveRational.coord (π i))
    (fun i => isPositiveRational_run _ ε' (fun a _ _ _ x => x a) IsPositiveRational.coord
      (π.symm i)) (fun y hy => ?_) (holdsGenerically_run_inverse fun _ _ => rfl)
  have hy' : ∀ i, 0 < y (π.symm i) := fun i => hy _
  refine ⟨xMutationRun (ks.foldl (matrixMutation id) ε) ks.reverse fun i => y (π.symm i),
    xMutationRun_pos _ _ hy', fun j => ?_⟩
  have := congrFun (xMutationRun_reverse ks.reverse (ks.foldl (matrixMutation id) ε) hy') (π j)
  rw [List.reverse_reverse] at this
  rwa [foldl_matrixMutation_reverse, π.symm_apply_apply] at this

/-- A monomial map with an invertible matrix of exponents is a birational map of the torus over
`ℚ`. -/
theorem isBirationalSelfMap_monomial {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℤ} (hAB : A * B = 1) :
    IsBirationalSelfMap fun _ _ (x : I → _) i => ∏ j, x j ^ A i j := by
  refine isBirationalSelfMap_of_positive (g := fun _ _ y i => ∏ j, y j ^ B i j)
    (fun i => isPositiveRational_prod_zpow (A i)) (fun i => isPositiveRational_prod_zpow (B i))
    (fun y hy => ⟨fun j => ∏ l, y l ^ B j l, fun j => Finset.prod_pos fun l _ => zpow_pos (hy l) _,
      fun i => ?_⟩) ⟨1, one_ne_zero, fun K _ _ x hx _ i => ?_⟩
  · rw [prod_zpow_prod_zpow (fun l => (hy l).ne'), hAB]
    simp [Matrix.one_apply, Finset.prod_ite_eq]
  · rw [prod_zpow_prod_zpow hx, mul_eq_one_comm.1 hAB]
    simp [Matrix.one_apply, Finset.prod_ite_eq]

end GarsideBaxter.DonaldsonThomas
