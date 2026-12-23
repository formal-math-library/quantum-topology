import Canon.Lemmas.JonesRep.PathModel

/-!
# The Markov trace of the path model

Aharonov, Jones and Landau divide the weighted trace of the path model by the renormalisation `N`
(Definition 3.3).  By their Claim 3.6 this is a Markov trace: it is `1` on the identity, the trace
of a product does not depend on the order, and multiplying with the last Temperley–Lieb generator
divides by `d = 2 cos (π / r)`.

* `Checks.PathModelTrace.markovTrace`: the trace of a block diagonal matrix.
* `Checks.PathModelTrace.addStrand`: the inclusion of the matrices on `n` strands into those on
  `n + 1` strands.  It respects products (`addStrand_mul`), and it takes the Temperley–Lieb
  generators to the first generators (`addStrand_tl`).
* `Checks.PathModelTrace.markovTrace_one`, `markovTrace_mul_comm` and
  `markovTrace_addStrand_mul_tl`: the three properties.
-/

noncomputable section

namespace Checks.PathModelTrace

open JonesRep Matrix

variable {r n : ℕ}

/-- The trace of a block diagonal matrix on all walks of `n` steps: the sum of the traces of the
blocks, weighted by the `λ_ℓ` and divided by the renormalisation `N`. -/
def markovTrace (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) : ℂ :=
  (∑ ℓ ∈ Finset.range r, (weight r ℓ : ℂ) * (W ℓ).trace) / normFactor r n

/-- A block diagonal matrix on the walks of `n` steps acts on the walks of `n + 1` steps by changing
the first `n` steps and keeping the last one. -/
def addStrand (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) (s : ℕ) :
    Matrix (Path r (n + 1) s) (Path r (n + 1) s) ℂ := fun P Q =>
  if h : P.1 (Fin.last n).castSucc = Q.1 (Fin.last n).castSucc then
    W (P.1 (Fin.last n).castSucc) ⟨Fin.init P.1, isPath_init P.2⟩
      ⟨Fin.init Q.1, h ▸ isPath_init Q.2⟩
  else 0

/-- The renormalisation is not zero. -/
theorem normFactor_ne_zero (hr : 3 ≤ r) : normFactor r n ≠ 0 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Real.pi / r < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have h0 : 0 < Real.pi / r := div_pos Real.pi_pos (by linarith)
  rw [normFactor_eq]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'))
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'

/-- **The first property: the identity has trace `1`.** -/
theorem markovTrace_one (hr : 3 ≤ r) :
    markovTrace (fun ℓ => (1 : Matrix (Path r n ℓ) (Path r n ℓ) ℂ)) = 1 := by
  have h : ((normFactor r n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normFactor_ne_zero hr)
  unfold markovTrace
  rw [div_eq_one_iff_eq h]
  simp [normFactor, trace_one]

/-- **The second property: the trace of a product does not depend on the order.** -/
theorem markovTrace_mul_comm (W W' : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :
    markovTrace (fun ℓ => W ℓ * W' ℓ) = markovTrace fun ℓ => W' ℓ * W ℓ := by
  unfold markovTrace
  exact congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ =>
    congrArg _ (trace_mul_comm (W ℓ) (W' ℓ)))

/-- A walk of `n + 1` steps is a walk of `n` steps with a neighbour of its last vertex: the sum of
a function of these two over all walks of `n + 1` steps. -/
theorem sum_walks (F : ℕ → ∀ ℓ, Path r n ℓ → ℂ) :
    ∑ s ∈ Finset.range r, ∑ P : Path r (n + 1) s,
        F s (P.1 (Fin.last n).castSucc) ⟨Fin.init P.1, isPath_init P.2⟩ =
      ∑ ℓ ∈ Finset.range r, ∑ p : Path r n ℓ,
        ∑ s ∈ Finset.range r, if Adj s ℓ then F s ℓ p else 0 := by
  have key : ∀ s ∈ Finset.range r, ∑ P : Path r (n + 1) s,
      F s (P.1 (Fin.last n).castSucc) ⟨Fin.init P.1, isPath_init P.2⟩ =
      ∑ ℓ ∈ Finset.range r, ∑ p : Path r n ℓ, if Adj s ℓ then F s ℓ p else 0 := by
    intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [Finset.sum_range fun ℓ => ∑ p : Path r n ℓ, if Adj s ℓ then F s ℓ p else 0,
      ← Fintype.sum_sigma fun x : Σ ℓ : Fin r, Path r n ℓ => if Adj s x.1 then F s x.1 x.2 else 0]
    refine Finset.sum_of_injOn (fun P => ⟨P.1 (Fin.last n).castSucc, Fin.init P.1, isPath_init P.2⟩)
      (fun P _ Q _ h => ?_) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun x _ hx => if_neg fun h => hx ?_) fun P _ => ?_
    · have h₁ : Fin.init P.1 = Fin.init Q.1 :=
        congrArg (fun x : Σ ℓ : Fin r, Path r n ℓ => x.2.1) h
      have h₂ : P.1 (Fin.last (n + 1)) = Q.1 (Fin.last (n + 1)) :=
        Fin.ext (P.2.2.1.trans Q.2.2.1.symm)
      exact Subtype.ext (by rw [← Fin.snoc_init_self P.1, ← Fin.snoc_init_self Q.1, h₁, h₂])
    · refine ⟨⟨Fin.snoc (α := fun _ => Fin r) x.2.1 ⟨s, hs'⟩,
        isPath_snoc x.2.2 ⟨s, hs'⟩ h.1 h.2.symm⟩, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      refine Sigma.subtype_ext ?_ (Fin.init_snoc (α := fun _ => Fin r) _ _)
      exact (Fin.snoc_castSucc (α := fun _ => Fin r) _ _ _).trans (Fin.ext x.2.2.2.1)
    · have h : Adj (P.1 (Fin.last (n + 1))) (P.1 (Fin.last n).castSucc) :=
        P.adj_succ (Nat.lt_succ_self n)
      rw [P.2.2.1] at h
      exact (if_pos h).symm
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm

/-- The entries of a block with one more strand, for two walks with the same last vertex but one. -/
theorem addStrand_apply (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) {s ℓ : ℕ}
    {P Q : Path r (n + 1) s} (hP : IsPath r n ℓ (Fin.init P.1)) (hQ : IsPath r n ℓ (Fin.init Q.1)) :
    addStrand W s P Q = W ℓ ⟨_, hP⟩ ⟨_, hQ⟩ := by
  obtain rfl : P.1 (Fin.last n).castSucc = ℓ := hP.2.1
  exact dif_pos (Fin.ext hQ.2.1.symm)

/-- The generators on `n` strands become the first generators on `n + 1` strands. -/
theorem addStrand_tl (i : Fin (n - 1)) (s : ℕ) :
    addStrand (fun ℓ => (tl r n ℓ i).map Complex.ofReal) s =
      (tl r (n + 1) s ⟨i, by omega⟩).map Complex.ofReal := by
  ext P Q
  have hv : ∀ (R : Path r (n + 1) s) {ℓ : ℕ} (h : IsPath r n ℓ (Fin.init R.1)) (j : ℕ),
      j < n + 1 → Path.vertex (n := n) ⟨Fin.init R.1, h⟩ j = R.vertex j := fun R _ h j hj =>
    (Path.vertex_eq (n := n) ⟨Fin.init R.1, h⟩ hj).trans (R.vertex_eq (by omega)).symm
  by_cases h : P.1 (Fin.last n).castSucc = Q.1 (Fin.last n).castSucc
  · refine (dif_pos h).trans (congrArg Complex.ofReal ?_)
    unfold tl
    rw [hv P _ (i + 1) (by omega), hv Q _ i (by omega), hv Q _ (i + 1) (by omega),
      hv Q _ (i + 2) (by omega)]
    refine if_congr (and_congr_left fun _ => ⟨fun H j hj => ?_, fun H j hj => H j.castSucc hj⟩)
      rfl rfl
    refine Fin.lastCases (fun _ => ?_) (fun j hj => H j hj) j hj
    exact Fin.ext (P.2.2.1.trans Q.2.2.1.symm)
  · refine (dif_neg h).trans ((congrArg Complex.ofReal (if_neg fun hh => h ?_)).trans
      Complex.ofReal_zero).symm
    exact hh.1 _ (by simp; omega)

/-- A product of matrices stays a product with one more strand. -/
theorem addStrand_mul (W W' : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) (s : ℕ) :
    addStrand (fun ℓ => W ℓ * W' ℓ) s = addStrand W s * addStrand W' s := by
  ext P Q
  rw [Matrix.mul_apply]
  by_cases h : P.1 (Fin.last n).castSucc = Q.1 (Fin.last n).castSucc
  · have hP := isPath_init P.2
    have hQ : IsPath r n (P.1 (Fin.last n).castSucc) (Fin.init Q.1) := h ▸ isPath_init Q.2
    have hA : Adj (P.1 (Fin.last (n + 1))) (P.1 (Fin.last n).castSucc) :=
      P.adj_succ (Nat.lt_succ_self n)
    have hs : s < r := P.2.2.1 ▸ (P.1 (Fin.last (n + 1))).2
    rw [P.2.2.1] at hA
    refine ((addStrand_apply _ hP hQ).trans Matrix.mul_apply).trans ?_
    refine Finset.sum_of_injOn (fun q => ⟨Fin.snoc (α := fun _ => Fin r) q.1 ⟨s, hs⟩,
      isPath_snoc q.2 ⟨s, hs⟩ hA.1 hA.2.symm⟩) (fun q _ q' _ e => Subtype.ext ?_)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun R _ hR => ?_) fun q _ => ?_
    · simpa using congrArg (fun R : Path r (n + 1) s => Fin.init R.1) e
    · rw [show addStrand W s P R = 0 from dif_neg fun hPR => hR ?_, zero_mul]
      refine ⟨⟨Fin.init R.1, hPR ▸ isPath_init R.2⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Subtype.ext ?_⟩
      have e : (⟨s, hs⟩ : Fin r) = R.1 (Fin.last (n + 1)) := Fin.ext R.2.2.1.symm
      exact (congrArg (Fin.snoc (α := fun _ => Fin r) (Fin.init R.1)) e).trans
        (Fin.snoc_init_self R.1)
    · have key : ∀ (R : Path r (n + 1) s) (q : Path r n (P.1 (Fin.last n).castSucc)),
          Fin.init R.1 = q.1 → W _ ⟨_, hP⟩ q * W' _ q ⟨_, hQ⟩ =
            addStrand W s P R * addStrand W' s R Q := by
        rintro R ⟨_, hq⟩ rfl
        exact (congrArg₂ (· * ·) (addStrand_apply W hP hq) (addStrand_apply W' hq hQ)).symm
      exact key _ q (Fin.init_snoc (α := fun _ => Fin r) _ _)
  · rw [show addStrand (fun ℓ => W ℓ * W' ℓ) s P Q = 0 from dif_neg h]
    refine (Finset.sum_eq_zero fun R _ => ?_).symm
    by_cases hR : P.1 (Fin.last n).castSucc = R.1 (Fin.last n).castSucc
    · rw [show addStrand W' s R Q = 0 from dif_neg (hR ▸ h), mul_zero]
    · rw [show addStrand W s P R = 0 from dif_neg hR, zero_mul]

/-- The diagonal entries of a block with one more strand. -/
theorem addStrand_apply_self (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) {s : ℕ}
    (P : Path r (n + 1) s) : addStrand W s P P =
      W (P.1 (Fin.last n).castSucc) ⟨Fin.init P.1, isPath_init P.2⟩
        ⟨Fin.init P.1, isPath_init P.2⟩ :=
  dif_pos rfl

/-- The weighted trace of a block diagonal matrix with one more strand. -/
theorem sum_weight_trace_addStrand (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) {d : ℝ}
    (hd : d = 2 * Real.cos (Real.pi / r)) :
    ∑ s ∈ Finset.range r, (weight r s : ℂ) * (addStrand W s).trace =
      d * ∑ ℓ ∈ Finset.range r, (weight r ℓ : ℂ) * (W ℓ).trace := by
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, addStrand_apply_self]
  rw [sum_walks fun s ℓ p => (weight r s : ℂ) * W ℓ p p]
  refine Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun p _ => ?_
  have hp : ℓ ≠ 0 := fun h => p.2.2.2.1 (Fin.last n) (p.2.2.1.trans h)
  have hw := congrArg (fun x : ℝ => (x : ℂ) * W ℓ p p) (sum_adj_weight hp (Finset.mem_range.1 hℓ))
  rw [Fin.sum_univ_eq_sum_range fun v => if Adj v ℓ then weight r v else 0, ← hd] at hw
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc] at hw
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hw
  split_ifs <;> simp

/-- **One more strand does not change the trace.** -/
theorem markovTrace_addStrand (hr : 3 ≤ r) (W : ∀ ℓ, Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :
    markovTrace (addStrand W) = markovTrace W := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * Real.cos (Real.pi / r) := ⟨_, rfl⟩
  have hN : normFactor r (n + 1) = d * normFactor r n := by
    rw [normFactor_eq, normFactor_eq, hd, pow_succ', mul_assoc]
  have h : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (left_ne_zero_of_mul (hN ▸ normFactor_ne_zero (n := n + 1) hr))
  unfold markovTrace
  rw [sum_weight_trace_addStrand W hd, hN, Complex.ofReal_mul, mul_div_mul_left _ _ h]

/-- The diagonal entries of the product of a matrix on the first strands and the last generator. -/
theorem addStrand_mul_tl_apply_self (W : ∀ ℓ, Matrix (Path r (n + 1) ℓ) (Path r (n + 1) ℓ) ℂ)
    {s : ℕ} (P : Path r (n + 2) s) :
    (addStrand W s * (tl r (n + 2) s ⟨n, by omega⟩).map Complex.ofReal) P P =
      addStrand W s P P * (tl r (n + 2) s ⟨n, by omega⟩ P P : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single P]
  · rfl
  · intro Q _ hQ
    by_cases h : P.1 (Fin.last (n + 1)).castSucc = Q.1 (Fin.last (n + 1)).castSucc
    · have hz : tl r (n + 2) s ⟨n, by omega⟩ Q P = 0 := if_neg fun hh => hQ <| Subtype.ext <|
        funext fun j => if hj : (j : ℕ) = n + 1 then
          (Fin.ext hj : j = (Fin.last (n + 1)).castSucc) ▸ h.symm else hh.1 j hj
      rw [Matrix.map_apply, hz, Complex.ofReal_zero, mul_zero]
    · rw [show addStrand W s P Q = 0 from dif_neg h, zero_mul]
  · simp

/-- **The third property, the Markov property.**  On `n + 2` strands, multiplying a matrix of the
first `n + 1` strands with the last Temperley–Lieb generator divides the trace by
`d = 2 cos (π / r)`. -/
theorem markovTrace_addStrand_mul_tl (hr : 3 ≤ r)
    (W : ∀ ℓ, Matrix (Path r (n + 1) ℓ) (Path r (n + 1) ℓ) ℂ) :
    markovTrace (fun s => addStrand W s * (tl r (n + 2) s ⟨n, by omega⟩).map Complex.ofReal) =
      (2 * Real.cos (Real.pi / r) : ℝ)⁻¹ * markovTrace (addStrand W) := by
  have key : ∑ s ∈ Finset.range r, (weight r s : ℂ) *
      (addStrand W s * (tl r (n + 2) s ⟨n, by omega⟩).map Complex.ofReal).trace =
      ∑ ℓ ∈ Finset.range r, (weight r ℓ : ℂ) * (W ℓ).trace := by
    have hF := sum_walks (r := r) (n := n + 1) fun s ℓ p =>
      if p.vertex n = s then (weight r ℓ : ℂ) * W ℓ p p else 0
    refine Eq.trans (Finset.sum_congr rfl fun s hs => ?_) (hF.trans ?_)
    · rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hs0 : s ≠ 0 := fun h => P.2.2.2.1 (Fin.last (n + 2)) (P.2.2.1.trans h)
      have hw : (weight r s : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (weight_pos hs0 (Finset.mem_range.1 hs)).ne'
      have hn : n < n + 2 := by omega
      have h₀ : P.vertex n = Path.vertex (n := n + 1) ⟨Fin.init P.1, isPath_init P.2⟩ n :=
        (P.vertex_eq (by omega)).trans
          (Path.vertex_eq (n := n + 1) ⟨Fin.init P.1, isPath_init P.2⟩ hn).symm
      have h₁ : P.vertex (n + 1) = P.1 (Fin.last (n + 1)).castSucc := P.vertex_eq (by omega)
      have h₂ : P.vertex (n + 2) = s := (P.vertex_eq (by omega)).trans P.2.2.1
      rw [Matrix.diag, addStrand_mul_tl_apply_self, addStrand_apply_self, ← h₀]
      split_ifs with h
      · rw [tl_diag ⟨n, by omega⟩ P (h.trans h₂.symm), h, h₁, Complex.ofReal_div, mul_comm,
          mul_assoc, div_mul_cancel₀ _ hw, mul_comm]
      · rw [tl_eq_zero_of_vertex_ne ⟨n, by omega⟩ P P fun hh => h (hh.trans h₂),
          Complex.ofReal_zero, mul_zero, mul_zero]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hv : p.vertex n = p.1 (Fin.last n).castSucc := p.vertex_eq (by omega)
      have hA : Adj (p.vertex n) ℓ := by
        have h := p.adj_pred (Nat.lt_succ_self n)
        rwa [← p.vertex_eq (by omega), show (p.1 ⟨n + 1, by omega⟩ : ℕ) = ℓ from p.2.2.1] at h
      rw [Finset.sum_eq_single (p.vertex n), if_pos hA, if_pos rfl]
      · rfl
      · intro s _ hs
        rw [if_neg (Ne.symm hs), ite_self]
      · exact fun h => absurd (Finset.mem_range.2 (hv ▸ (p.1 _).2)) h
  rw [markovTrace_addStrand hr]
  unfold markovTrace
  rw [key, normFactor_eq r (n + 2), pow_succ', mul_assoc, ← normFactor_eq, Complex.ofReal_mul,
    Complex.ofReal_inv, ← div_eq_inv_mul, div_div, mul_comm]

end Checks.PathModelTrace
