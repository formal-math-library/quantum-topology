/-
The elements `Ω_n` of a chain of Hopf links.
-/
import Canon.Aarhus.Proofs.Assembly.Class
import Canon.Aarhus.Proofs.RationalSurgery.ChainIntegral

/-!
# The classes of a chain

A framed link whose modified integral has, under `j_n`, the values of the wheeled symmetrisation of
the series of a chain has as class the formal Gaussian integral of the wheeled series. Normalised
by the two framed unknots it gives the element `Ω_n`.

## Main definitions

* `Aarhus.openChainSeries a`: `exp (Λ/2)` times a wheels element at each end of the chain `a`.
* `Aarhus.wheeledChain a`: its image under the wheeling maps at all colours.
* `Aarhus.ClosesLikeChain L a`: the hypothesis on the modified integral of `L`.

## Main results

* `Aarhus.iotaClass_modifiedIntegral_of_closesLikeChain`: the class of a chain.
* `Aarhus.omega_eq_smul_chain`: the element `Ω_n` of a chain.
* `Aarhus.omega_eq_smul_lens`: its value for a chain with `(P₀, Q₀) = ± (p, q)`.
* `Aarhus.omega_chain_zero_zero`: the chain of two zeros, the pair `(1, 0)`.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Matrix GradedCompletion

/-- The series `exp (Λ/2) Ω Ω` of a chain, a wheels element at each end. -/
def openChainSeries {l : ℕ} (a : Fin (l + 1) → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (l + 1))) :=
  quadraticExp (complexChain a) * ([0, Fin.last l].map (wheelsColour ℂ)).prod

/-- The image of the series of a chain under the wheeling maps at all colours. -/
def wheeledChain {l : ℕ} (a : Fin (l + 1) → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (l + 1))) :=
  GradedCompletion.mk _ fun d =>
    ⟨wheelingOver ℂ (colourKinds (l + 1)) (List.finRange (l + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (openChainSeries a)),
      wheelingOver_mem_degreePart ℂ _ _ _ (component_mem d _)⟩

/-- The terms of the wheeled series of a chain. -/
theorem component_wheeledChain {l : ℕ} (a : Fin (l + 1) → ℤ) (d : ℕ) :
    component _ d (wheeledChain a) =
      wheelingOver ℂ (colourKinds (l + 1)) (List.finRange (l + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (openChainSeries a)) :=
  component_mk _ d

/-- The modified integral of `L` has the values of the chain `a` under the maps `j_n`. -/
def ClosesLikeChain {l : ℕ} (a : Fin (l + 1) → ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)) : Prop :=
  ∀ (δ : ℂ) (n d : ℕ),
    LMO.jMap ℂ (fun _ : Fin (l + 1) => SiteKind.interval) δ n (fun _ => Or.inl rfl)
        (wheeledSymmetrization ℂ (l + 1) (component _ d (openChainSeries a))) =
      LMO.iota.withLoop ℂ δ n (l + 1) (LMO.modifiedIntegral L d)

variable {l : ℕ} {a : Fin (l + 1) → ℤ}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)}

/-- **The class of a chain.** It is `det(-Λ)^n` times the class of the Gaussian integral of the
wheeled series. -/
theorem iotaClass_modifiedIntegral_of_closesLikeChain (h : ClosesLikeChain a L)
    (hG : IsGaussian (complexChain a) (wheeledChain a)) (hdet : IsUnit (complexChain a).det)
    (n : ℕ) :
    LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral L) =
      (-complexChain a).det ^ n •
        Space.Completed.toTruncated ℂ n (gaussianIntegral (complexChain a) (wheeledChain a)) := by
  rw [Space.Completed.toTruncated_apply, ← sum_closedValue_eq_integral hG hdet n,
    LMO.omega.iotaClass, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [component_wheeledChain, LMO.iota, ← h (-2 * (n : ℂ)) n d, neg_mul]
  rfl

/-- **The element `Ω_n` of a chain.** It is `|det Λ|^n` times the class of the integral normalised
by those of the two framed unknots. -/
theorem omega_eq_smul_chain (h : ClosesLikeChain a L)
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.chain a)
    (hdet : (Matrix.chain a).det ≠ 0)
    {X : Space.Completed ℂ}
    (hX : IsGaussian (complexChain a) (wheeledChain a) ∧
      gaussianIntegral (complexChain a) (wheeledChain a) = X)
    {U : ℤ → Space.Completed ℂ}
    (hU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ClosesLikeChain (fun _ : Fin 1 => ε) (LMO.omega.unknot ε) ∧
        IsGaussian (complexChain fun _ : Fin 1 => ε) (wheeledChain fun _ : Fin 1 => ε) ∧
          gaussianIntegral (complexChain fun _ : Fin 1 => ε)
              (wheeledChain fun _ : Fin 1 => ε) = U ε ∧
            IsUnit (U ε)) (n : ℕ) :
    LMO.omega n L =
      ((Matrix.chain a).det.natAbs : ℂ) ^ n •
        Space.Completed.toTruncated ℂ n
          (Ring.inverse (U 1) ^ ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).posInertia *
            Ring.inverse (U (-1)) ^ ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).negInertia * X) := by
  set A := Matrix.chain a with hA
  have hsymm : A.IsSymm := Matrix.chain_isSymm a
  have hk : (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia =
      l + 1 :=
    (Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero hsymm hdet).trans
      (Fintype.card_fin _)
  have hunknot : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot ε))) =
        (-(ε : ℂ)) ^ n • Space.Completed.toTruncated ℂ n (Ring.inverse (U ε)) := fun ε hε => by
    obtain ⟨hc, hg, hi, hu⟩ := hU ε hε
    have hd : (-complexChain fun _ : Fin 1 => ε).det = -(ε : ℂ) := by
      simp [Matrix.det_unique, Matrix.chain]
    have hsq : (-(ε : ℂ)) ^ n * (-(ε : ℂ)) ^ n = 1 := by
      rw [← mul_pow]
      rcases hε with rfl | rfl <;> norm_num
    have hu' : IsUnit (complexChain fun _ : Fin 1 => ε).det := by
      rcases hε with rfl | rfl <;> simp [Matrix.det_unique, Matrix.chain]
    rw [iotaClass_modifiedIntegral_of_closesLikeChain hc hg hu' n, hd, hi,
      inverse_smul_of_mul_self hsq (hu.map _), ← Space.Completed.toTruncated_inverse ℂ n hu]
  have hD : (-complexChain a).det = (-1) ^ (l + 1) * (A.det : ℂ) := by
    rw [Matrix.det_neg, Fintype.card_fin]
    exact congrArg _ (RingHom.map_det (Int.castRingHom ℂ) A).symm
  have habs : (A.det.natAbs : ℂ) =
      (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * (A.det : ℂ) := by
    rw [← Int.cast_natCast, ← neg_one_pow_negInertia_mul_det hsymm hdet]
    push_cast
    rfl
  have hu : IsUnit (complexChain a).det := by
    rw [show (complexChain a).det = (A.det : ℂ) from (RingHom.map_det (Int.castRingHom ℂ) A).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hdet)
  rw [LMO.omega, hmat, hunknot 1 (Or.inl rfl), hunknot (-1) (Or.inr rfl),
    iotaClass_modifiedIntegral_of_closesLikeChain h hX.1 hu n, hX.2, hD, map_mul, map_mul, map_pow,
    map_pow, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [habs]
  simp only [Int.cast_one, Int.cast_neg, neg_neg, one_pow, mul_one, ← pow_mul, mul_pow]
  rw [← mul_assoc, ← pow_add]
  congr 1
  obtain ⟨b, c, e, hb, hc⟩ : ∃ b c, l + 1 = b + c ∧
      (A.map (Int.cast : ℤ → ℝ)).posInertia = b ∧ (A.map (Int.cast : ℤ → ℝ)).negInertia = c :=
    ⟨_, _, hk.symm, rfl, rfl⟩
  rw [hb, hc, e, show n * b + (b + c) * n = (b * n + b * n) + c * n by ring, pow_add, pow_add,
    ← mul_pow (-1 : ℂ) (-1 : ℂ)]
  simp

/-- The value for a framed unknot is a unit. -/
theorem isUnit_chainValue_unknot {P : ℂ → Space.Completed ℂ} (h1 : IsUnit (P 1))
    (hP : ∀ c, P (-c) = P c) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsUnit (chainValue P fun _ : Fin 1 => ε) := by
  rw [chainValue_unknot h1 hP hε]
  exact h1.ringInverse.mul (isUnit_thetaExp _)

/-- The determinant of a chain with `(P₀, Q₀) = ± (p, q)` has absolute value `p`. -/
theorem natAbs_det_chain (hreg : Matrix.IsChainRegular a) {p : ℕ}
    (hs : Matrix.chainState a 0 0 = p ∨ Matrix.chainState a 0 0 = -(p : ℤ)) :
    (Matrix.chain a).det.natAbs = p := by
  rcases hs with e | e <;> simp [Matrix.det_chain a hreg, e]

/-- The wheeled series of a chain with invertible matrix is Gaussian, and its integral is the
value of the chain. -/
theorem gaussianIntegral_wheeledChain {k : ℕ} (b : Fin (k + 1) → ℤ)
    (hb : IsUnit (complexChain b).det) :
    IsGaussian (complexChain b) (wheeledChain b) ∧
      gaussianIntegral (complexChain b) (wheeledChain b) = chainValue (wheelsPairing ℂ) b :=
  gaussianIntegral_chain b hb fun d => component_wheeledChain b d

/-- **The element `Ω_n` of a chain with `(P₀, Q₀) = ± (p, q)`.** It is `p^n` times the class of
the value of the lens space. -/
theorem omega_eq_smul_lens (h : ClosesLikeChain a L)
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.chain a)
    (hU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ClosesLikeChain (fun _ : Fin 1 => ε) (LMO.omega.unknot ε))
    (hreg : Matrix.IsChainRegular a) {p : ℕ} (hp : 1 ≤ p) {q : ℤ}
    (hs : Matrix.chainState a 0 0 = p ∧ Matrix.chainState a 1 0 = q ∨
      Matrix.chainState a 0 0 = -(p : ℤ) ∧ Matrix.chainState a 1 0 = -q) (n : ℕ) :
    LMO.omega n L = (p : ℂ) ^ n • Space.Completed.toTruncated ℂ n
      (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) := by
  have habs := natAbs_det_chain (a := a) hreg (hs.imp And.left And.left)
  have hne : (Matrix.chain a).det ≠ 0 := by rw [Matrix.det_chain a hreg]; exact hreg.1
  rw [← normalised_chain a hreg hp hs, ← habs]
  refine omega_eq_smul_chain h hmat hne (gaussianIntegral_wheeledChain a (isUnit_det_complexChain a hreg))
    (U := fun ε => chainValue (wheelsPairing ℂ) fun _ : Fin 1 => ε) (fun ε hε => ?_) n
  have hu : IsUnit (complexChain fun _ : Fin 1 => ε).det := by
    rcases hε with rfl | rfl <;> simp [Matrix.det_unique, Matrix.chain]
  exact ⟨hU ε hε, (gaussianIntegral_wheeledChain _ hu).1, (gaussianIntegral_wheeledChain _ hu).2, isUnit_chainValue_unknot (isUnit_wheelsPairing 1) wheelsPairing_neg hε⟩

/-- **The element `Ω_n` of the chain of two zeros**, the pair `(p, q) = (1, 0)`, is the unit. -/
theorem omega_chain_zero_zero
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : ClosesLikeChain (![0, 0] : Fin 2 → ℤ) L)
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = Matrix.chain (![0, 0] : Fin 2 → ℤ))
    (hU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ClosesLikeChain (fun _ : Fin 1 => ε) (LMO.omega.unknot ε)) (n : ℕ) :
    LMO.omega n L = 1 := by
  have hne : (Matrix.chain (![0, 0] : Fin 2 → ℤ)).det = -1 := by
    simp [Matrix.det_fin_two, Matrix.chain]
  have hu : IsUnit (complexChain (![0, 0] : Fin 2 → ℤ)).det := by
    simp [Matrix.det_fin_two, Matrix.chain]
  rw [omega_eq_smul_chain (a := (![0, 0] : Fin 2 → ℤ)) h hmat (by simp [hne]) (gaussianIntegral_wheeledChain _ hu)
    (U := fun ε => chainValue (wheelsPairing ℂ) fun _ : Fin 1 => ε) (fun ε hε => ?_) n,
    inverse_pow_mul_chainValue_zero_zero (isUnit_wheelsPairing 1) wheelsPairing_neg, hne, map_one]
  · simp
  · have hu' : IsUnit (complexChain fun _ : Fin 1 => ε).det := by
      rcases hε with rfl | rfl <;> simp [Matrix.det_unique, Matrix.chain]
    exact ⟨hU ε hε, (gaussianIntegral_wheeledChain _ hu').1, (gaussianIntegral_wheeledChain _ hu').2, isUnit_chainValue_unknot (isUnit_wheelsPairing 1) wheelsPairing_neg hε⟩

/-- The part of degree `n` of the element `Ω_n` of a chain. -/
theorem topPart_omega_chain {X : Space.Completed ℂ} {n : ℕ} {c : ℂ}
    (h : LMO.omega n L = c • Space.Completed.toTruncated ℂ n X) :
    LMO.omegaSeries.topPart ℂ n (LMO.omega n L) = c • component _ n X := by
  rw [h, map_smul, LMO.omegaSeries.topPart_toTruncated]

end Aarhus

end
