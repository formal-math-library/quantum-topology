/-
The cyclotomic expansion of an algebraically split framed link in even colours.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram

/-!
# Algebraically split links with arbitrary framings in even colours

The link with all framings `1` has a cyclotomic expansion with divisible coefficients, and a
change of framings multiplies the bracket in even colours `n` by a power of `A`.

## Main results

* `Canon.SpatialFramedLink.exists_evenColour_expansion_of_threadValue`
* `Canon.SpatialFramedLink.exists_evenColour_expansion`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.SpatialFramedLink

open Skein.SpaceBracket

/-- Where the components of a diagram are matched with those of a framed link with diagonal
linking matrix so that its coloured brackets are the threaded brackets, the coloured bracket in
even colours is `A ^ (∑ f_i n_i (n_i + 2))` times a sum over the cyclotomic basis with
coefficients that are divisible as Habiro's; the sum is an even Laurent polynomial. -/
theorem exists_evenColour_expansion_of_threadValue (L : SpatialFramedLink)
    (g : Fin L.numComponents → ℤ) (hg : L.linkingMatrix = Matrix.diagonal g)
    {D : LinkDiagram} (κD : D.Component ≃ Fin L.numComponents)
    (hD' : ∀ m : Fin L.numComponents → ℤ,
      evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (m ∘ κD)) =
        threadValue (isUnit_T (R := ℤ) 1).unit L.toFramedLink
          fun i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i)) :
    ∃ c : (D.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
        ∃ H : ℤ[T;T⁻¹],
          quantumSquare H = ∑ p ∈ Fintype.piFinset fun _ => range N,
            c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) ∧
          D.coloredBracket (fun x => (n x : ℤ)) =
            T (∑ x, g (κD x) * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H) := by
  classical
  obtain ⟨K, f, hf⟩ := L
  obtain ⟨⟨K', f₁, hf₁⟩, rfl, h₁⟩ := exists_toLink_eq_framingNumber K 1
  obtain ⟨E, hE⟩ := (⟨K', f₁, hf₁⟩ : SpatialFramedLink).exists_representsFramed
  obtain ⟨κE, hlkE, hE'⟩ := hE.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have hg₁ : (⟨K', f₁, hf₁⟩ : SpatialFramedLink).linkingMatrix =
      Matrix.diagonal fun _ => ((1 : ℤˣ) : ℤ) := Matrix.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, Units.val_one]
      exact (dif_pos rfl).trans (h₁ i)
    · rw [Matrix.diagonal_apply_ne _ hij]
      have := congrFun₂ hg i j
      rw [Matrix.diagonal_apply_ne _ hij] at this
      exact (dif_neg hij).trans ((dif_neg hij).symm.trans this)
  have hu₁ : E.doubledLinkingMatrix = Matrix.diagonal fun _ => 2 * ((1 : ℤˣ) : ℤ) :=
    Matrix.ext fun x y => by
      rw [hlkE, hg₁]
      simp [Matrix.diagonal_apply]
  obtain ⟨c, hc, hdiv, hpar⟩ :=
    (⟨K', f₁, hf₁⟩ : SpatialFramedLink).exists_cyclotomicExpansion_of_diagonal _ hg₁ hE hu₁
  set σ : D.Component ≃ E.Component := κD.trans κE.symm with hσ
  refine ⟨fun p => c (p ∘ σ.symm), fun p x => ?_, fun N n heven hn => ?_⟩
  · simpa using hdiv (p ∘ σ.symm) (σ x)
  set G := ∑ p ∈ Fintype.piFinset fun _ : E.Component => range N,
      c p * ∏ y, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p y) (n (σ.symm y)) with hG
  have hsum : ∑ p ∈ Fintype.piFinset fun _ : D.Component => range N,
      c (p ∘ σ.symm) * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) = G := by
    refine sum_nbij' (· ∘ σ.symm) (· ∘ σ) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => by funext x; simp) (fun p _ => by funext x; simp) fun p _ => ?_
    · simp only [Fintype.mem_piFinset] at hp ⊢
      exact fun y => hp _
    · simp only [Fintype.mem_piFinset] at hp ⊢
      exact fun x => hp _
    · congr 1
      exact Fintype.prod_equiv σ _ _ fun x => by simp
  have hev : Even (∑ y, n (σ.symm y)) := even_sum _ fun y _ => heven _
  obtain ⟨H, hH⟩ := exists_quantumSquare_of_negateVariable G
    ((hpar N (fun y => n (σ.symm y)) fun y => hn _).trans (by rw [hev.neg_one_pow, one_mul]))
  refine ⟨H, hH.trans hsum.symm, ?_⟩
  set m : Fin K'.numComponents → ℤ := fun i => (n (κD.symm i) : ℤ)
  have eD : D.coloredBracket (fun x => (n x : ℤ)) = threadValue (isUnit_T (R := ℤ) 1).unit
      (⟨K', f, hf⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K'.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i)) := by
    refine (evalAt_variable _).symm.trans (((congrArg (evalAt _)
      (congrArg D.coloredBracket (funext fun x => ?_))).trans (hD' m)))
    simp [m]
  have eE : E.coloredBracket (fun y => (n (σ.symm y) : ℤ)) = threadValue (isUnit_T (R := ℤ) 1).unit
      (⟨K', f₁, hf₁⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K'.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i)) := by
    refine (evalAt_variable _).symm.trans (((congrArg (evalAt _)
      (congrArg E.coloredBracket (funext fun y => ?_))).trans (hE' m)))
    simp [m, σ]
  have hE1 := hc N (fun y => n (σ.symm y)) fun y => hn _
  have hcol : E.framedColoredJones (fun y => n (σ.symm y) + 1) =
      E.coloredBracket (fun y => (n (σ.symm y) : ℤ)) := by
    rw [LinkDiagram.framedColoredJones, show (∏ y, ((((((n (σ.symm y) + 1 : ℕ) : ℤ) - 1) *
        (E.selfWrithe y + 1)).negOnePow : ℤˣ) : ℤ)) = 1 from prod_eq_one fun y _ => by
      rw [Int.negOnePow_even _ (((Int.even_coe_nat _).2 (heven (σ.symm y))).mul_right
        (E.selfWrithe y + 1) |> fun h => by simpa using h)]
      simp, map_one, one_mul]
    simp
  have hfr : ∀ i, (⟨K', f, hf⟩ : SpatialFramedLink).framingNumber i -
      (⟨K', f₁, hf₁⟩ : SpatialFramedLink).framingNumber i = g i - 1 := fun i => by
    have := congrFun₂ hg i i
    rw [Matrix.diagonal_apply_eq, show (⟨K', f, hf⟩ : SpatialFramedLink).linkingMatrix i i =
      (⟨K', f, hf⟩ : SpatialFramedLink).framingNumber i from dif_pos rfl] at this
    rw [this, h₁ i]
  rw [eD, threadValue_colour_of_framing K' hf₁ hf m, ← eE, ← hcol, hE1, ← hG, ← hH, ← mul_assoc]
  refine congrArg (· * _) ?_
  simp only [hfr]
  have hT : ∀ (e : D.Component → ℤ) (t : Finset D.Component),
      (T (∑ x ∈ t, e x) : ℤ[T;T⁻¹]) = ∏ x ∈ t, T (e x) := fun e t => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [sum_cons, prod_cons, T_add, ih]
  rw [hT, ← σ.sum_comp, hT, ← κD.prod_comp, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  have hm : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (n x : ℤ)) = 1 := by
    obtain ⟨k, hk⟩ := heven x
    rw [hk, zpow_natCast, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [m, Equiv.symm_apply_apply, hm, one_mul, ← zpow_mul, Units.val_one, T_unit_zpow,
    ← T_add]
  congr 1
  ring

/-- A diagram of a framed link with diagonal linking matrix has in even colours the coloured
bracket `A ^ (∑ f_i n_i (n_i + 2))` times a sum over the cyclotomic basis with coefficients that
are divisible as Habiro's; the sum is an even Laurent polynomial. -/
theorem exists_evenColour_expansion (L : SpatialFramedLink)
    (g : Fin L.numComponents → ℤ) (hg : L.linkingMatrix = Matrix.diagonal g)
    {D : LinkDiagram} (hD : D.RepresentsFramed L) :
    ∃ (κ : D.Component ≃ Fin L.numComponents) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]),
      D.doubledLinkingMatrix = Matrix.diagonal (fun x => 2 * g (κ x)) ∧
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
        ∃ H : ℤ[T;T⁻¹],
          quantumSquare H = ∑ p ∈ Fintype.piFinset fun _ => range N,
            c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) ∧
          D.coloredBracket (fun x => (n x : ℤ)) =
            T (∑ x, g (κ x) * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H) := by
  obtain ⟨κ, hlk, hD'⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  obtain ⟨c, hdiv, hexp⟩ := L.exists_evenColour_expansion_of_threadValue g hg κ hD'
  refine ⟨κ, c, Matrix.ext fun x y => ?_, hdiv, hexp⟩
  rw [hlk, hg]
  simp [Matrix.diagonal_apply]

end Canon.SpatialFramedLink

end
