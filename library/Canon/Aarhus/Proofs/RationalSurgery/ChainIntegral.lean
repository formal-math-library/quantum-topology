/-
The Gaussian integral of a chain of Hopf links.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainNumbers
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.GaussianParts.Integral
import Canon.Lemmas.Jacobi.WheelsPairing.Lens

/-!
# The integral of a chain

The wheeled symmetrised integral of a chain of Hopf links is the image under the wheeling maps of
`exp (Λ/2)` times a wheels element at each end. Integration by parts turns its Gaussian integral
into a quotient of two pairings of wheels, each of which is a product over the edges of a forest.

## Main results

* `Aarhus.gaussianIntegral_chain`: the integral is `chainValue`.
* `Aarhus.normalised_chain`: normalised by the unknots it is the value of the lens space.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Matrix GradedCompletion

/-- The series of coloured open diagrams commute. -/
theorem coloured_mul_comm {m : ℕ}
    (x y : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) : x * y = y * x :=
  GradedCompletion.ext fun d => by
    rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun i _ => colouredOpenAlgebra.mul_comm ℂ m _ _

/-- The product of wheels along the path of a chain, regrouped. -/
theorem prod_wheelsColour_chainColours (l : ℕ) :
    ((List.finRange (l + 3)).map fun u => wheelsColour ℂ (chainColours l u)).prod =
      ((List.finRange (l + 1)).map fun a => wheelsColour ℂ (Fin.castAdd (l + 1) a)).prod *
        (([0, Fin.last l] : List (Colour (l + 1))).map fun c =>
          wheelsColour ℂ (Fin.natAdd (l + 1) c)).prod := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_succ, List.ofFn_succ']
  simp only [chainColours, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    List.prod_cons, List.concat_eq_append, List.prod_append, List.prod_nil, mul_one, List.map_cons,
    List.map_nil]
  rw [← mul_assoc, ← mul_assoc, coloured_mul_comm (wheelsColour ℂ _) (List.ofFn _).prod]

/-- Along the path every wheel has at most one neighbour after it. -/
theorem chainColours_forest {l : ℕ} (a : Fin (l + 1) → ℤ) (u v w : Fin (l + 3)) (hv : u < v)
    (hw : u < w) (h : firstMatrix (complexChain a) (chainColours l u) (chainColours l v) ≠ 0)
    (h' : firstMatrix (complexChain a) (chainColours l u) (chainColours l w) ≠ 0) : v = w := by
  rw [firstMatrix_chainColours a hv] at h
  rw [firstMatrix_chainColours a hw] at h'
  split_ifs at h h' with e e'
  · exact Fin.ext (e.symm.trans e')
  · exact absurd rfl h'
  · exact absurd rfl h
  · exact absurd rfl h

/-- The pairing of the two ends of a chain. -/
theorem pairingSeries_ends {l : ℕ} (A : Matrix (Colour (l + 1)) (Colour (l + 1)) ℂ)
    (hA : A.IsSymm) :
    pairingSeries A ([0, Fin.last l].map (wheelsColour ℂ)).prod =
      thetaExp (-(A 0 0 + A (Fin.last l) (Fin.last l)) / 48) *
        wheelsPairing ℂ (A 0 (Fin.last l)) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [pairingSeries_wheelsColour_sq A hA (0 : Colour 1), two_mul]
  · have h0 : (0 : Colour (l + 1)) ≠ Fin.last l := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    rw [← pairProduct_ends (wheelsPairing ℂ) A]
    refine Eq.trans ?_ (pairingSeries_prod_wheelsColour A hA ![0, Fin.last l] ?_)
    · simp [List.finRange_succ]
    · intro u v w hv hw _ _
      have := Fin.lt_def.1 hv
      have := Fin.lt_def.1 hw
      exact Fin.ext (by omega)

/-- The pairing of the barred and plain wheels of a chain. -/
theorem pairingSeries_firstMatrix {l : ℕ} (a : Fin (l + 1) → ℤ) :
    pairingSeries (firstMatrix (complexChain a))
        (((List.finRange (l + 1)).map fun i => wheelsColour ℂ (Fin.castAdd (l + 1) i)).prod *
          (([0, Fin.last l] : List (Colour (l + 1))).map fun c =>
            wheelsColour ℂ (Fin.natAdd (l + 1) c)).prod) =
      thetaExp ((∑ i, (a i : ℂ)) / 48) * wheelsPairing ℂ 1 ^ (l + 2) := by
  have hsymm := isSymm_firstMatrix (Λ := complexChain a) ((Matrix.chain_isSymm a).map _)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have e : ((List.finRange (0 + 1)).map fun i => wheelsColour ℂ (Fin.castAdd (0 + 1) i)).prod *
        (([0, Fin.last 0] : List (Colour (0 + 1))).map fun c =>
          wheelsColour ℂ (Fin.natAdd (0 + 1) c)).prod =
        wheelsColour ℂ (Fin.natAdd 1 (0 : Fin 1)) * wheelsColour ℂ (Fin.natAdd 1 (0 : Fin 1)) *
          wheelsColour ℂ (Fin.castAdd 1 (0 : Fin 1)) := by
      simp [List.finRange_succ]
      exact coloured_mul_comm _ _
    rw [e, pairingSeries_wheelsColour_sq_mul _ hsymm _ _ (firstMatrix_natAdd_natAdd _ 0 0),
      firstMatrix_castAdd_castAdd, hsymm.apply,
      firstMatrix_castAdd_natAdd, Matrix.one_apply_eq, wheelsPairing_neg]
    simp [Matrix.chain]
  · rw [← pairProduct_firstMatrix wheelsPairing_zero_eq_one wheelsPairing_neg a,
      ← prod_wheelsColour_chainColours]
    exact pairingSeries_prod_wheelsColour _ hsymm _ (chainColours_forest a)

/-- **The Gaussian integral of a chain.** For a chain with invertible matrix `Λ` the wheeled
series `W` of `exp (Λ/2)` times a wheels element at each end is Gaussian, and its integral is the
value of the chain. -/
theorem gaussianIntegral_chain {l : ℕ} (a : Fin (l + 1) → ℤ) (hdet : IsUnit (complexChain a).det)
    {W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (l + 1)))}
    (hW : ∀ d, component _ d W =
      wheelingOver ℂ (colourKinds (l + 1)) (List.finRange (l + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (quadraticExp (complexChain a) *
          ([0, Fin.last l].map (wheelsColour ℂ)).prod))) :
    IsGaussian (complexChain a) W ∧
      gaussianIntegral (complexChain a) W = chainValue (wheelsPairing ℂ) a := by
  have hsymm : (complexChain a).IsSymm := (Matrix.chain_isSymm a).map _
  have hi := gaussianIntegral_wheelingOver hsymm hdet [0, Fin.last l] hW
  refine ⟨isGaussian_wheelingOver hsymm _ hW, ?_⟩
  have hinv : ((complexChain a)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]
  rw [pairingSeries_firstMatrix, gaussianIntegral_eq_pairingSeries _ (quadraticExp _ * _),
    gaussianPerturbation_quadraticExp_mul, pairingSeries_ends _ hinv] at hi
  set s : ℂ := (∑ i, (a i : ℂ)) / 48 with hs
  set X := gaussianIntegral (complexChain a) W
  calc X = X * (thetaExp s * wheelsPairing ℂ 1 ^ (l + 2)) *
        (thetaExp (-s) * Ring.inverse (wheelsPairing ℂ (1 : ℂ)) ^ (l + 2)) := by
        rw [mul_assoc, mul_mul_mul_comm, ← thetaExp_add, add_neg_cancel, thetaExp_zero, one_mul,
          ← mul_pow, Ring.mul_inverse_cancel _ (isUnit_wheelsPairing 1), one_pow, mul_one]
    _ = Ring.inverse (wheelsPairing ℂ (1 : ℂ)) ^ (l + 2) *
        (thetaExp (-s) * thetaExp (-((complexChain a)⁻¹ 0 0 +
          (complexChain a)⁻¹ (Fin.last l) (Fin.last l)) / 48)) *
        wheelsPairing ℂ ((complexChain a)⁻¹ 0 (Fin.last l)) := by rw [hi]; ring
    _ = chainValue (wheelsPairing ℂ) a := by
        rw [chainValue, ← thetaExp_add, hs]
        congr 3
        ring

/-- **The normalised integral of a chain** is the value of the lens space. -/
theorem normalised_chain {l : ℕ} (a : Fin (l + 1) → ℤ) (h : Matrix.IsChainRegular a) {p : ℕ}
    (hp : 1 ≤ p) {q : ℤ}
    (hs : Matrix.chainState a 0 0 = p ∧ Matrix.chainState a 1 0 = q ∨
      Matrix.chainState a 0 0 = -(p : ℤ) ∧ Matrix.chainState a 1 0 = -q) :
    Ring.inverse (chainValue (wheelsPairing ℂ) fun _ : Fin 1 => 1) ^
          ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (chainValue (wheelsPairing ℂ) fun _ : Fin 1 => -1) ^
          ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).negInertia *
        chainValue (wheelsPairing ℂ) a =
      lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4) := by
  rw [inverse_pow_mul_chainValue (isUnit_wheelsPairing 1) wheelsPairing_neg a h hp hs,
    ← lensPairing_mul_wheelsPairing_one p, mul_comm (lensPairing p),
    Ring.inverse_mul_cancel_left _ _ (isUnit_wheelsPairing 1)]

end Aarhus

end
