import Canon.CyclicExpansion.Proofs.Existence.ColourExponential

/-!
# Coloured sums of graphs have cyclic expansions

The colours of the vertices of a connected graph run through `1, …, r - 1`, adjacent ones differing
by one; an edge weighs a winding phase and a vertex a power of its quantum dimension. A vertex with
a positive power is a leaf, and summing over its colour multiplies the weight of its neighbour by
the neighbour's quantum dimension and an even exponential of its colour. When no positive power is
left, a colouring is a base colour and one of finitely many offsets, and twice the sum is a
combination of one-variable state sums.

## Main definitions

* `Canon.graphSum`: the coloured sum of a graph.

## Main results

* `Canon.hasCyclicExpansion_of_graphSum`: normalised combinations of coloured sums have cyclic
  expansions.
-/

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentPolynomial

namespace Canon

open Classical in
/-- The coloured sum of a graph. -/
def graphSum {V E : Type} [Fintype V] [Fintype E] (l rt : E → V) (b : E → ℤ) (n : V → ℤ)
    (A : ℂˣ) (r : ℕ) : ℂ :=
  ∑ σ ∈ (Fintype.piFinset fun _ : V => Finset.Icc (1 : ℤ) (r - 1)).filter
      (fun σ => ∀ e, |σ (l e) - σ (rt e)| = 1),
    (∏ e, windingPhase A (b e) (σ (l e)) (σ (rt e))) * ∏ v, quantumDim A (σ v) ^ n v

namespace GraphSum

open ColourExponential CyclicExpansion

section Graph

variable {V E : Type} [Fintype V] [Fintype E] {l rt : E → V} {b : E → ℤ} {n : V → ℤ}
  {W : V → ℂˣ → ℤ → ℂ} {h : ℕ}

open Classical in
/-- The colourings of a graph at the level `r`. -/
def colourSet (l rt : E → V) (r : ℕ) : Finset (V → ℤ) :=
  (Fintype.piFinset fun _ : V => Finset.Icc (1 : ℤ) (r - 1)).filter
    fun σ => ∀ e, |σ (l e) - σ (rt e)| = 1

theorem mem_colourSet {r : ℕ} {σ : V → ℤ} :
    σ ∈ colourSet l rt r ↔
      (∀ v, 1 ≤ σ v ∧ σ v ≤ (r : ℤ) - 1) ∧ ∀ e, |σ (l e) - σ (rt e)| = 1 := by
  simp [colourSet]

/-- The weight of a colouring, with a further factor at every vertex. -/
def weight (l rt : E → V) (b : E → ℤ) (n : V → ℤ) (W : V → ℂˣ → ℤ → ℂ) (A : ℂˣ) (σ : V → ℤ) : ℂ :=
  (∏ e, windingPhase A (b e) (σ (l e)) (σ (rt e))) *
    ∏ v, W v A (σ v) * quantumDim A (σ v) ^ n v

open Classical in
/-- The number of ends of edges at a vertex. -/
def endCount (l rt : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => l e = v).card + (Finset.univ.filter fun e => rt e = v).card

/-- The conditions kept when a leaf is summed away. -/
structure IsContractible (l rt : E → V) (n : V → ℤ) (W : V → ℂˣ → ℤ → ℂ) (h : ℕ) : Prop where
  connected : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w
  endCount_le : ∀ v, n v + (endCount l rt v : ℤ) ≤ 2
  sum_eq : ∑ v, n v = -(h : ℤ)
  mem : ∀ v, W v ∈ exponentials
  even : ∀ v A s, W v A (-s) = W v A s

open Classical in
/-- The offsets from the colour of the vertex `v₀`, within the bound `M`. -/
def offsets (l rt : E → V) (v₀ : V) (M : ℕ) : Finset (V → ℤ) :=
  (Fintype.piFinset fun _ : V => Finset.Icc (-(M : ℤ)) M).filter
    fun δ => δ v₀ = 0 ∧ ∀ e, |δ (l e) - δ (rt e)| = 1

omit [Fintype E] in
theorem exists_offset_bound (hc : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    (v₀ : V) : ∃ M : ℕ, ∀ δ : V → ℤ, δ v₀ = 0 → (∀ e, |δ (l e) - δ (rt e)| = 1) →
      ∀ v, |δ v| ≤ M := by
  have key : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w →
      ∃ K : ℕ, ∀ δ : V → ℤ, (∀ e, |δ (l e) - δ (rt e)| = 1) → |δ v - δ w| ≤ K := fun v w h => by
    induction h with
    | rel v w h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact ⟨1, fun δ hδ => by simp [hδ e]⟩
    | refl v => exact ⟨0, fun δ _ => by simp⟩
    | symm v w _ ih =>
      obtain ⟨K, hK⟩ := ih
      exact ⟨K, fun δ hδ => by rw [abs_sub_comm]; exact hK δ hδ⟩
    | trans u v w _ _ ih ih' =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨K', hK'⟩ := ih'
      exact ⟨K + K', fun δ hδ => (abs_sub_le _ (δ v) _).trans (by
        push_cast
        exact add_le_add (hK δ hδ) (hK' δ hδ))⟩
  choose K hK using fun v => key v v₀ (hc v v₀)
  refine ⟨∑ v, K v, fun δ h0 hδ v => ?_⟩
  have h1 := hK v δ hδ
  rw [h0, sub_zero] at h1
  have h2 := Finset.single_le_sum (f := K) (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  exact h1.trans (by exact_mod_cast h2)

omit [Fintype V] [Fintype E] in
/-- Steps of one do not leave an open period. -/
theorem mem_window (hc : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w)
    {τ : V → ℤ} (hτ : ∀ e, |τ (l e) - τ (rt e)| = 1) {r : ℕ} (hd : ∀ v, ¬(r : ℤ) ∣ τ v) (k : ℤ)
    {v₀ : V} (h₀ : k * r < τ v₀ ∧ τ v₀ < (k + 1) * r) (v : V) :
    k * r < τ v ∧ τ v < (k + 1) * r := by
  have key : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w →
      (k * r < τ v ∧ τ v < (k + 1) * r ↔ k * r < τ w ∧ τ w < (k + 1) * r) := fun v w h => by
    induction h with
    | rel v w h =>
      obtain ⟨e, rfl, rfl⟩ := h
      have h1 : τ (l e) ≠ k * r := fun he => hd _ (he ▸ dvd_mul_left _ _)
      have h2 : τ (l e) ≠ (k + 1) * r := fun he => hd _ (he ▸ dvd_mul_left _ _)
      have h3 : τ (rt e) ≠ k * r := fun he => hd _ (he ▸ dvd_mul_left _ _)
      have h4 : τ (rt e) ≠ (k + 1) * r := fun he => hd _ (he ▸ dvd_mul_left _ _)
      rcases abs_eq (zero_le_one' ℤ) |>.1 (hτ e) with h | h <;> constructor <;> intro hh <;>
        constructor <;> omega
    | refl v => exact Iff.rfl
    | symm v w _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key v₀ v (hc v₀ v)).1 h₀

open Classical in
/-- Twice a sum over the colourings is a sum over base colours and offsets, if the summand is
invariant under the reflection of all colours at the level. -/
theorem two_mul_sum_colourSet
    (hc : ∀ v w, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) v w) {v₀ : V} {M : ℕ}
    (hM : ∀ δ : V → ℤ, δ v₀ = 0 → (∀ e, |δ (l e) - δ (rt e)| = 1) → ∀ v, |δ v| ≤ M) {r : ℕ}
    (f : (V → ℤ) → ℂ) (hf : ∀ σ, (∀ e, |σ (l e) - σ (rt e)| = 1) →
      f (fun v => 2 * r - σ v) = f σ) :
    2 * ∑ σ ∈ colourSet l rt r, f σ = ∑ δ ∈ offsets l rt v₀ M,
      ∑ s ∈ (Finset.range (2 * r)).filter
        (fun s : ℕ => ∀ e ∈ Finset.univ.image δ, ¬(r : ℤ) ∣ (s : ℤ) + e),
          f fun v => (s : ℤ) + δ v := by
  rw [Finset.sum_sigma', two_mul]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => x.2 < r)]
  have hd : ∀ {k x : ℤ}, k * r < x → x < (k + 1) * r → ¬(r : ℤ) ∣ x := fun {k x} h1 h2 hx => by
    obtain ⟨c, rfl⟩ := hx
    rcases lt_or_ge k c with h | h <;> nlinarith
  have hwin : ∀ x : (V → ℤ) × ℕ,
      (x.1 ∈ offsets l rt v₀ M ∧ x.2 ∈ Finset.range (2 * r) ∧
        ∀ e ∈ Finset.univ.image x.1, ¬(r : ℤ) ∣ (x.2 : ℤ) + e) →
      ∀ v, (x.2 < r → 0 < (x.2 : ℤ) + x.1 v ∧ (x.2 : ℤ) + x.1 v < r) ∧
        (¬x.2 < r → (r : ℤ) < (x.2 : ℤ) + x.1 v ∧ (x.2 : ℤ) + x.1 v < 2 * r) := by
    rintro ⟨δ, s⟩ ⟨hδ, hs⟩ v
    simp only [offsets, Finset.mem_filter, Fintype.mem_piFinset] at hδ
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff] at hs
    have hstep : ∀ e, |((s : ℤ) + δ (l e)) - ((s : ℤ) + δ (rt e))| = 1 := fun e => by
      simpa using hδ.2.2 e
    have h0 : ¬(r : ℤ) ∣ (s : ℤ) := by simpa [hδ.2.1] using hs.2 v₀
    have hs0 : s ≠ 0 := fun e => h0 (by simp [e])
    have hsr : s ≠ r := fun e => h0 (by rw [e])
    have := hs.1
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · simpa using mem_window hc hstep hs.2 0 (v₀ := v₀) (by simp [hδ.2.1]; omega) v
    · simpa [one_add_one_eq_two] using
        mem_window hc hstep hs.2 1 (v₀ := v₀) (by simp [hδ.2.1]; omega) v
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_nbij' (fun σ => ⟨fun v => σ v - σ v₀, (σ v₀).toNat⟩)
      (fun x v => (x.2 : ℤ) + x.1 v) (fun σ hσ => ?_) (fun x hx => ?_) (fun σ hσ => ?_)
      (fun x hx => ?_) (fun σ hσ => ?_)
    · rw [mem_colourSet] at hσ
      have h0 := hσ.1 v₀
      simp only [Finset.mem_filter, Finset.mem_sigma, offsets, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Finset.mem_Icc, sub_self]
      refine ⟨⟨⟨fun v => ?_, fun e => by simpa using hσ.2 e⟩, by omega, fun v => ?_⟩,
        by omega⟩
      · have := hM (fun v => σ v - σ v₀) (sub_self _) (fun e => by simpa using hσ.2 e) v
        rwa [abs_le] at this
      · rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
        have := hσ.1 v
        exact hd (k := 0) (by omega) (by omega)
    · simp only [Finset.mem_filter, Finset.mem_sigma] at hx
      rw [mem_colourSet]
      have hδ := hx.1.1
      simp only [offsets, Finset.mem_filter] at hδ
      exact ⟨fun v => by have := (hwin (x.1, x.2) hx.1 v).1 hx.2; dsimp only at this; omega,
        fun e => by simpa using hδ.2.2 e⟩
    · have h0 := (mem_colourSet.1 hσ).1 v₀
      funext v
      simp only
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    · simp only [Finset.mem_filter, Finset.mem_sigma, offsets] at hx
      ext
      · simp [hx.1.1.2.1]
      · simp [hx.1.1.2.1]
    · have h0 := (mem_colourSet.1 hσ).1 v₀
      refine congrArg f (funext fun v => ?_)
      simp only
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
  · refine Finset.sum_nbij' (fun σ => ⟨fun v => σ v₀ - σ v, (2 * (r : ℤ) - σ v₀).toNat⟩)
      (fun x v => 2 * (r : ℤ) - ((x.2 : ℤ) + x.1 v)) (fun σ hσ => ?_) (fun x hx => ?_)
      (fun σ hσ => ?_) (fun x hx => ?_) (fun σ hσ => ?_)
    · rw [mem_colourSet] at hσ
      have h0 := hσ.1 v₀
      simp only [Finset.mem_filter, Finset.mem_sigma, offsets, Fintype.mem_piFinset,
        Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Finset.mem_Icc, sub_self]
      refine ⟨⟨⟨fun v => ?_, fun e => ?_⟩, by omega, fun v => ?_⟩, by omega⟩
      · have := hM (fun v => σ v₀ - σ v) (sub_self _)
          (fun e => by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hσ.2 e) v
        rwa [abs_le] at this
      · rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact hσ.2 e
      · have := hσ.1 v
        exact hd (k := 1) (by omega) (by omega)
    · simp only [Finset.mem_filter, Finset.mem_sigma] at hx
      rw [mem_colourSet]
      have hδ := hx.1.1
      simp only [offsets, Finset.mem_filter] at hδ
      refine ⟨fun v => by
        have := (hwin (x.1, x.2) hx.1 v).2 hx.2; dsimp only at this; omega, fun e => ?_⟩
      rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, abs_sub_comm]
      exact hδ.2.2 e
    · have h0 := (mem_colourSet.1 hσ).1 v₀
      funext v
      simp only
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    · simp only [Finset.mem_filter, Finset.mem_sigma, offsets, Finset.mem_range] at hx
      have hv := hx.1.1.2.1
      have := hx.1.2.1
      ext
      · simp only [hv]
        ring
      · simp only [hv, add_zero]
        rw [heq_eq_eq]
        omega
    · have h0 := (mem_colourSet.1 hσ).1 v₀
      refine ((congrArg f (funext fun v => ?_)).trans (hf σ (mem_colourSet.1 hσ).2)).symm
      simp only
      rw [Int.toNat_of_nonneg (by omega)]
      ring

/-- A product of powers of one unit. -/
theorem prod_zpow_eq {M ι : Type*} [CommGroup M] (x : M) (s : Finset ι) (g : ι → ℤ) :
    ∏ i ∈ s, x ^ g i = x ^ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]

theorem sign_mul_mem {f : ℂˣ → ℤ → ℂ} (hf : f ∈ exponentials) (k : ℤ) :
    (fun A s => (((-1 : ℂˣ) ^ k : ℂˣ) : ℂ) * f A s) ∈ exponentials := by
  rcases Int.even_or_odd k with h | h <;> simp only [h.neg_one_zpow, Units.val_one, one_mul,
    Units.val_neg, neg_one_mul]
  · exact hf
  · exact neg_mem hf

theorem windingPhase_shift_mem (b x y : ℤ) :
    (fun A s => windingPhase A b (s + x) (s + y)) ∈ exponentials := by
  convert sign_mul_mem (exponential_mem (b * (x - y) * (x + y)) (b * (x - y))) b using 1
  funext A s
  simp only [windingPhase, exponential, Units.val_mul]
  congr 3
  ring

theorem windingPhase_swap (A : ℂˣ) (b x y : ℤ) :
    windingPhase A b x y = windingPhase A (-b) y x := by
  rw [windingPhase, windingPhase, show (-1 : ℂˣ) ^ (-b) = (-1) ^ b by
      rw [show -b = b + 2 * (-b) by ring, zpow_add, (even_two_mul (-b)).neg_one_zpow, mul_one],
    show -b * (y * y - x * x) = b * (x * x - y * y) by ring]

open Classical in
/-- The weight of the colours of a leaf is an even combination times the dimension of its
neighbour. -/
theorem exists_leaf_eq {g : ℂˣ → ℤ → ℂ} (hg : g ∈ exponentials) (he : ∀ A s, g A (-s) = g A s)
    (b : ℤ) : ∃ q ∈ exponentials, (∀ A s, q A (-s) = q A s) ∧
      ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) → ∀ s : ℤ,
        ∑ t ∈ ({s - 1, s + 1} : Finset ℤ), windingPhase A b t s * (g A t * quantumDim A t) =
          q A s * quantumDim A s := by
  have hbr : (fun A s => bracket A (s + 1)) ∈ exponentials := by
    convert sub_mem (exponential_mem 2 1) (exponential_mem (-2) (-1)) using 1
    funext A s
    simp only [bracket, exponential, Pi.sub_apply]
    congr 3 <;> ring
  let f : ℂˣ → ℤ → ℂ := (fun A s => windingPhase A b (s + 1) (s + 0)) *
    ((fun A s => g A (s + 1)) * fun A s => bracket A (s + 1))
  have hf : f ∈ exponentials :=
    ColourExponential.mul_mem (windingPhase_shift_mem b 1 0)
      (ColourExponential.mul_mem (shift_mem hg 1) hbr)
  obtain ⟨q, hq, hqe, hqs⟩ := exists_sub_neg_eq hf
  refine ⟨-q, neg_mem hq, fun A s => by simp [hqe], fun r hr A hA s => ?_⟩
  have hneg : f A (-s) = -(windingPhase A b (s - 1) s * (g A (s - 1) * bracket A (s - 1))) := by
    simp only [f, Pi.mul_apply, add_zero]
    rw [show -s + 1 = -(s - 1) by ring, he, bracket_neg,
      show windingPhase A b (-(s - 1)) (-s) = windingPhase A b (s - 1) s by
        simp only [windingPhase, neg_mul_neg]]
    ring
  have h := hqs A s
  rw [hneg] at h
  simp only [f, Pi.mul_apply, add_zero, sub_neg_eq_add] at h
  have e1 : ((-1 : ℂˣ) ^ (s + 1 - 1) : ℂˣ) = -((-1 : ℂˣ) ^ (s - 1)) := by
    rw [show s + 1 - 1 = s - 1 + 1 by ring, zpow_add_one, mul_neg_one]
  have e2 : ((-1 : ℂˣ) ^ (s - 1 - 1) : ℂˣ) = -((-1 : ℂˣ) ^ (s - 1)) := by
    conv_rhs => rw [show s - 1 = s - 1 - 1 + 1 by ring, zpow_add_one, mul_neg_one, neg_neg]
  rw [Finset.sum_pair (by omega), quantumDim_eq hr hA, quantumDim_eq hr hA, quantumDim_eq hr hA,
    e1, e2, Pi.neg_apply, Pi.neg_apply, Units.val_neg]
  linear_combination (-(((-1 : ℂˣ) ^ (s - 1) : ℂˣ) : ℂ) / bracket A 1) * h

/-- The combinations of state sums with `h` shifts. -/
def stateCombinations (h : ℕ) : Submodule ℤ (ℕ → ℂˣ → ℂ) :=
  Submodule.span ℤ {F | ∃ (α : ℤ) (E : Finset ℤ) (cs : Multiset ℤ) (B : ℤ),
    cs.card = h ∧ (∀ c ∈ cs, c ∈ E) ∧ F = fun r A => ((A ^ α : ℂˣ) : ℂ) * stateSum A r E cs B}

open Classical in
theorem sum_exponential_mem {P : ℂˣ → ℤ → ℂ} (hP : P ∈ exponentials) {E : Finset ℤ}
    {cs : Multiset ℤ} (hcard : cs.card = h) (hcs : ∀ c ∈ cs, c ∈ E) :
    (fun r A => ∑ s ∈ (Finset.range (2 * r)).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
      P A (s : ℤ) * (cs.map fun c => stateFactor A ((s : ℤ) + c)).prod) ∈ stateCombinations h := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨α, m⟩, rfl⟩ := hP
    refine Submodule.subset_span ⟨α, E, cs, m, hcard, hcs, ?_⟩
    funext r A
    rw [stateSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [exponential]
    rw [zpow_add, Units.val_mul]
    ring
  | zero =>
    convert (stateCombinations h).zero_mem using 1
    funext r A
    simp
  | add P P' _ _ hp hp' =>
    convert add_mem hp hp' using 1
    funext r A
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  | smul c P _ hp =>
    convert Submodule.smul_mem _ c hp using 1
    funext r A
    simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

theorem prod_map_sum_replicate {R ι : Type*} [CommMonoid R] (S : Finset ι) (k : ι → ℕ) (x : ι → ℤ)
    (g : ℤ → R) :
    ((∑ v ∈ S, Multiset.replicate (k v) (x v)).map g).prod = ∏ v ∈ S, g (x v) ^ k v := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Multiset.map_add, Multiset.prod_add, ih,
      Multiset.map_replicate, Multiset.prod_replicate]

theorem quantumDim_two_mul_sub {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (s : ℤ) :
    quantumDim A (2 * r - s) = -quantumDim A s := by
  have e : (-1 : ℂˣ) ^ (2 * (r : ℤ) - s - 1) = (-1) ^ (s - 1) := by
    rw [show 2 * (r : ℤ) - s - 1 = 2 * ((r : ℤ) - s) + (s - 1) by ring, zpow_add,
      (even_two_mul ((r : ℤ) - s)).neg_one_zpow, one_mul]
  rw [quantumDim_eq hr hA, quantumDim_eq hr hA, bracket_two_mul_sub hA, e, mul_neg, neg_div]

theorem quantumDim_zpow {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (x : ℤ) {m : ℤ} (hm : m ≤ 0) :
    quantumDim A x ^ m = (((-1 : ℂˣ) ^ ((x - 1) * m) : ℂˣ) : ℂ) *
      (stateFactor A x ^ (-m).toNat * bracket A 1 ^ (-m).toNat) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
  rw [neg_neg, Int.toNat_natCast, stateFactor_eq_inv, zpow_mul, Units.val_zpow_eq_zpow_val,
    quantumDim_eq hr hA, div_zpow, mul_zpow, ← zpow_natCast (bracket A x)⁻¹, inv_zpow',
    div_eq_mul_inv, ← zpow_neg (bracket A 1), neg_neg, zpow_natCast (bracket A 1)]
  ring

theorem weight_reflect (hh : IsContractible l rt n W h) (hev : Even h) {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (σ : V → ℤ) :
    weight l rt b n W A (fun v => 2 * r - σ v) = weight l rt b n W A σ := by
  rw [weight, weight]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    simp only [windingPhase]
    rw [show b e * ((2 * (r : ℤ) - σ (l e)) * (2 * r - σ (l e)) -
        (2 * r - σ (rt e)) * (2 * r - σ (rt e))) =
      ((4 * r : ℕ) : ℤ) * (b e * (σ (rt e) - σ (l e))) +
        b e * (σ (l e) * σ (l e) - σ (rt e) * σ (rt e)) by push_cast; ring,
      zpow_add A, zpow_mul, zpow_natCast, pow_four_mul_eq hA, one_zpow, one_mul]
  · simp only [Finset.prod_mul_distrib, quantumDim_two_mul_sub hr hA]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_) ?_
    · rw [show 2 * (r : ℤ) - σ v = -σ v + 2 * r by ring,
        apply_add_period (hh.mem v) (pow_four_mul_eq hA), hh.even v]
    · have hs : ∏ v, ((-1 : ℂ) ^ n v) = 1 := by
        have := congrArg Units.val (prod_zpow_eq (-1 : ℂˣ) Finset.univ n)
        rw [hh.sum_eq, Even.neg_one_zpow (Int.even_coe_nat h |>.2 hev).neg, Units.coe_prod,
          Units.val_one] at this
        simpa using this
      simp only [← neg_one_mul (quantumDim A (σ _)), mul_zpow, Finset.prod_mul_distrib, hs, one_mul]

open Classical in
/-- Without positive exponents twice the sum is a combination of state sums. -/
theorem exists_stateCombination_of_nonpos (hh : IsContractible l rt n W h) (hev : Even h)
    (hn : ∀ v, n v ≤ 0) (v₀ : V) :
    ∃ F ∈ stateCombinations h, ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
      2 * ∑ σ ∈ colourSet l rt r, weight l rt b n W A σ = bracket A 1 ^ h * F r A := by
  obtain ⟨M, hM⟩ := exists_offset_bound (rt := rt) hh.connected v₀
  let P : (V → ℤ) → ℂˣ → ℤ → ℂ := fun δ A s => (((-1 : ℂˣ) ^ (∑ v, δ v * n v) : ℂˣ) : ℂ) *
    ((∏ e, windingPhase A (b e) (s + δ (l e)) (s + δ (rt e))) * ∏ v, W v A (s + δ v))
  have hP : ∀ δ, P δ ∈ exponentials := fun δ => by
    refine sign_mul_mem (f := fun A s => (∏ e, windingPhase A (b e) (s + δ (l e)) (s + δ (rt e))) *
      ∏ v, W v A (s + δ v)) ?_ _
    have h1 := ColourExponential.prod_mem Finset.univ
      (f := fun e => fun A s => windingPhase A (b e) (s + δ (l e)) (s + δ (rt e)))
      fun e _ => windingPhase_shift_mem _ _ _
    have h2 := ColourExponential.prod_mem Finset.univ (f := fun v => fun A s => W v A (s + δ v))
      fun v _ => shift_mem (hh.mem v) _
    convert ColourExponential.mul_mem h1 h2 using 1
    funext A s
    simp [Finset.prod_apply]
  let cs : (V → ℤ) → Multiset ℤ := fun δ => ∑ v, Multiset.replicate (-n v).toNat (δ v)
  have hk : ∑ v, (-n v).toNat = h := by
    have := hh.sum_eq
    zify
    rw [Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (neg_nonneg.2 (hn v)),
      Finset.sum_neg_distrib, this, neg_neg]
  refine ⟨∑ δ ∈ offsets l rt v₀ M, fun r A => ∑ s ∈ (Finset.range (2 * r)).filter
      (fun s : ℕ => ∀ e ∈ Finset.univ.image δ, ¬(r : ℤ) ∣ (s : ℤ) + e),
      P δ A (s : ℤ) * ((cs δ).map fun c => stateFactor A ((s : ℤ) + c)).prod,
    Submodule.sum_mem _ fun δ _ => sum_exponential_mem (hP δ)
      (by simp only [cs, Multiset.card_sum, Multiset.card_replicate]; exact hk)
      (fun c hc => by
        simp only [cs, Multiset.mem_sum] at hc
        obtain ⟨v, -, hv⟩ := hc
        exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, (Multiset.eq_of_mem_replicate hv).symm⟩),
    fun r hr A hA => ?_⟩
  rw [two_mul_sum_colourSet hh.connected hM _ fun σ _ => weight_reflect hh hev hr hA σ]
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun s _ => ?_
  have hsign : ∏ v, (((-1 : ℂˣ) ^ (((s : ℤ) + δ v - 1) * n v) : ℂˣ) : ℂ) =
      (((-1 : ℂˣ) ^ (∑ v, δ v * n v) : ℂˣ) : ℂ) := by
    rw [← Units.coe_prod, prod_zpow_eq]
    congr 1
    rw [Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) =>
        show ((s : ℤ) + δ v - 1) * n v = δ v * n v + ((s : ℤ) - 1) * n v by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hh.sum_eq, zpow_add,
      (((Int.even_coe_nat h).2 hev).neg.mul_left _).neg_one_zpow, mul_one]
  rw [weight, prod_map_sum_replicate, Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun v _ => quantumDim_zpow hr hA ((s : ℤ) + δ v) (hn v),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hsign, Finset.prod_pow_eq_pow_sum, hk]
  simp only [P]
  ring

open Classical in
/-- A vertex with exponent one is a leaf. -/
theorem exists_leafEdge (hh : IsContractible l rt n W h) {v : V} (hv : n v = 1) :
    ∃ (e₀ : E) (u : V), u ≠ v ∧ ((l e₀ = v ∧ rt e₀ = u) ∨ (rt e₀ = v ∧ l e₀ = u)) ∧
      ∀ e, e ≠ e₀ → l e ≠ v ∧ rt e ≠ v := by
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := hh.sum_eq
    rw [Fintype.sum_eq_single v fun x hx => absurd (hcon x) hx, hv] at this
    omega
  obtain ⟨e₀, he₀⟩ : ∃ e, l e = v ∨ rt e = v := by
    by_contra hcon
    simp only [not_exists, not_or] at hcon
    have key : ∀ x y, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) x y →
        (x = v ↔ y = v) := fun x y h => by
      induction h with
      | rel x y h =>
        obtain ⟨e, rfl, rfl⟩ := h
        simp [hcon e]
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact hw ((key v w (hh.connected v w)).1 rfl)
  have hle := hh.endCount_le v
  rw [hv, endCount] at hle
  have hS : ∀ f : E → V, ∀ e, f e = v → 0 < (Finset.univ.filter fun e => f e = v).card :=
    fun f e he => Finset.card_pos.2 ⟨e, by simp [he]⟩
  have hS' : ∀ f : E → V, (Finset.univ.filter fun e => f e = v).card ≤ 1 → ∀ e e', f e = v →
      f e' = v → e = e' := fun f hf e e' he he' =>
    Finset.card_le_one.1 hf e (by simp [he]) e' (by simp [he'])
  rcases he₀ with he₀ | he₀
  · have := hS l e₀ he₀
    refine ⟨e₀, rt e₀, fun h' => ?_, Or.inl ⟨he₀, rfl⟩, fun e he => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have := hS rt e₀ h'
      omega
    · exact he (hS' l (by omega) e e₀ h' he₀)
    · have := hS rt e h'
      omega
  · have := hS rt e₀ he₀
    refine ⟨e₀, l e₀, fun h' => ?_, Or.inr ⟨he₀, rfl⟩, fun e he => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have := hS l e₀ h'
      omega
    · have := hS l e h'
      omega
    · exact he (hS' rt (by omega) e e₀ h' he₀)

open Classical in
/-- A leaf with exponent one is summed away. -/
theorem exists_contraction (hh : IsContractible l rt n W h) {v : V} (hv : n v = 1) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (l' rt' : E' → V') (b' : E' → ℤ)
      (n' : V' → ℤ) (W' : V' → ℂˣ → ℤ → ℂ),
      Fintype.card V' < Fintype.card V ∧ IsContractible l' rt' n' W' h ∧
        ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
          ∑ σ ∈ colourSet l rt r, weight l rt b n W A σ =
            ∑ σ ∈ colourSet l' rt' r, weight l' rt' b' n' W' A σ := by
  obtain ⟨e₀, u, hu, hor, hoth⟩ := exists_leafEdge hh hv
  obtain ⟨b₀, hphase, habs⟩ : ∃ b₀ : ℤ, (∀ (A : ℂˣ) (σ : V → ℤ),
      windingPhase A (b e₀) (σ (l e₀)) (σ (rt e₀)) = windingPhase A b₀ (σ v) (σ u)) ∧
      ∀ σ : V → ℤ, |σ (l e₀) - σ (rt e₀)| = |σ v - σ u| := by
    rcases hor with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact ⟨b e₀, fun A σ => by rw [hl, hr], fun σ => by rw [hl, hr]⟩
    · exact ⟨-b e₀, fun A σ => by rw [hl, hr, windingPhase_swap],
        fun σ => by rw [hl, hr, abs_sub_comm]⟩
  obtain ⟨q, hqm, hqe, hqs⟩ := exists_leaf_eq (hh.mem v) (hh.even v) b₀
  let l' : {e // e ≠ e₀} → {w // w ≠ v} := fun e => ⟨l e.1, (hoth _ e.2).1⟩
  let rt' : {e // e ≠ e₀} → {w // w ≠ v} := fun e => ⟨rt e.1, (hoth _ e.2).2⟩
  let n' : {w // w ≠ v} → ℤ := fun w => n w.1 + if w.1 = u then 1 else 0
  let W' : {w // w ≠ v} → ℂˣ → ℤ → ℂ := fun w => if w.1 = u then W w.1 * q else W w.1
  refine ⟨{w // w ≠ v}, {e // e ≠ e₀}, inferInstance, inferInstance, l', rt', fun e => b e.1,
    n', W', Fintype.card_subtype_lt (x := v) (by simp), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · let π : V → {w // w ≠ v} := fun w => if hw : w = v then ⟨u, hu⟩ else ⟨w, hw⟩
    have key : ∀ x y, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) x y →
        Relation.EqvGen (fun p q => ∃ e, l' e = p ∧ rt' e = q) (π x) (π y) := fun x y hxy => by
      induction hxy with
      | rel x y h =>
        obtain ⟨e, rfl, rfl⟩ := h
        by_cases he : e = e₀
        · subst he
          rcases hor with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
          · rw [hl, hr]
            simp only [π, dif_pos, dif_neg hu]
            exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ ⟨⟨e, he⟩, by simp [π, l', (hoth e he).1],
            by simp [π, rt', (hoth e he).2]⟩
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    intro x y
    have := key x.1 y.1 (hh.connected x.1 y.1)
    simpa [π, x.2, y.2] using this
  · intro w
    have hcard : ∀ (f : E → V) (f' : {e // e ≠ e₀} → {w // w ≠ v}), (∀ e, (f' e).1 = f e.1) →
        (Finset.univ.filter fun e => f' e = w).card =
          ((Finset.univ.filter fun e => f e = w.1).erase e₀).card := fun f f' hf => by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e _ e' _ h => Subtype.ext h)
        fun e he => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp [e.2, ← hf, he]
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨⟨e, he.1⟩, by simp [Subtype.ext_iff, hf, he.2], rfl⟩
    have h1 := Finset.card_erase_le (a := e₀) (s := Finset.univ.filter fun e => l e = w.1)
    have h2 := Finset.card_erase_le (a := e₀) (s := Finset.univ.filter fun e => rt e = w.1)
    have h3 := hh.endCount_le w.1
    have h4 : endCount l' rt' w = ((Finset.univ.filter fun e => l e = w.1).erase e₀).card +
        ((Finset.univ.filter fun e => rt e = w.1).erase e₀).card := by
      rw [endCount]
      convert congrArg₂ (· + ·) (hcard l l' fun _ => rfl) (hcard rt rt' fun _ => rfl) using 3 <;>
        · ext; simp
    rw [endCount] at h3
    rw [h4]
    by_cases hw : w.1 = u
    · simp only [n', if_pos hw]
      rcases hor with ⟨-, hr⟩ | ⟨-, hl⟩
      · have := Finset.card_erase_add_one
          (show e₀ ∈ Finset.univ.filter fun e => rt e = w.1 by simp [hr, hw])
        omega
      · have := Finset.card_erase_add_one
          (show e₀ ∈ Finset.univ.filter fun e => l e = w.1 by simp [hl, hw])
        omega
    · simp only [n', if_neg hw]
      omega
  · have h1 := Fintype.sum_eq_add_sum_subtype_ne n v
    have h2 := hh.sum_eq
    have h3 : ∑ w : {w // w ≠ v}, (if w.1 = u then (1 : ℤ) else 0) = 1 := by
      rw [Fintype.sum_eq_single ⟨u, hu⟩ fun x hx => if_neg fun he => hx (Subtype.ext he),
        if_pos rfl]
    simp only [n', Finset.sum_add_distrib, h3]
    omega
  · intro w
    simp only [W']
    split
    exacts [ColourExponential.mul_mem (hh.mem _) hqm, hh.mem _]
  · intro w A s
    simp only [W']
    split
    · simp [hh.even w.1 A s, hqe]
    · exact hh.even w.1 A s
  intro r hr A hA
  let ext' : ({w // w ≠ v} → ℤ) → ℤ → V → ℤ := fun σ t w => if hw : w = v then t else σ ⟨w, hw⟩
  let rest : ({w // w ≠ v} → ℤ) → ℂ := fun σ =>
    (∏ e : {e // e ≠ e₀}, windingPhase A (b e.1) (σ (l' e)) (σ (rt' e))) *
      ∏ w : {w // w ≠ v}, W w.1 A (σ w) * quantumDim A (σ w) ^ n w.1
  have hold : ∀ σ t, weight l rt b n W A (ext' σ t) =
      rest σ * (windingPhase A b₀ t (σ ⟨u, hu⟩) * (W v A t * quantumDim A t)) := fun σ t => by
    have hx : ∀ w : {w // w ≠ v}, ext' σ t w.1 = σ w := fun w => by simp [ext', w.2]
    rw [weight, Fintype.prod_eq_mul_prod_subtype_ne _ e₀, Fintype.prod_eq_mul_prod_subtype_ne _ v,
      hphase, hv, zpow_one,
      Finset.prod_congr rfl fun (e : {e // e ≠ e₀}) _ =>
        show windingPhase A (b e.1) (ext' σ t (l e.1)) (ext' σ t (rt e.1)) =
          windingPhase A (b e.1) (σ (l' e)) (σ (rt' e)) by rw [← hx (l' e), ← hx (rt' e)],
      Finset.prod_congr rfl fun (w : {w // w ≠ v}) _ =>
        show W w.1 A (ext' σ t w.1) * quantumDim A (ext' σ t w.1) ^ n w.1 =
          W w.1 A (σ w) * quantumDim A (σ w) ^ n w.1 by rw [hx w],
      show ext' σ t v = t by simp [ext'], show ext' σ t u = σ ⟨u, hu⟩ from hx ⟨u, hu⟩]
    simp only [rest]
    ring
  have hnew : ∀ σ ∈ colourSet l' rt' r, weight l' rt' (fun e => b e.1) n' W' A σ =
      ∑ t ∈ ({σ ⟨u, hu⟩ - 1, σ ⟨u, hu⟩ + 1} : Finset ℤ).filter fun t => 1 ≤ t ∧ t ≤ (r : ℤ) - 1,
        weight l rt b n W A (ext' σ t) := fun σ hσ => by
    have hσu := (mem_colourSet.1 hσ).1 ⟨u, hu⟩
    simp only [hold, ← Finset.mul_sum]
    rw [Finset.sum_filter_of_ne, hqs r hr A hA]
    · have hne : quantumDim A (σ ⟨u, hu⟩) ≠ 0 := quantumDim_ne_zero hr hA fun h => by
        have := Int.le_of_dvd (by omega) h
        omega
      have hw : ∀ w : {w // w ≠ v}, W' w A (σ w) * quantumDim A (σ w) ^ n' w =
          (if w = ⟨u, hu⟩ then q A (σ ⟨u, hu⟩) * quantumDim A (σ ⟨u, hu⟩) else 1) *
            (W w.1 A (σ w) * quantumDim A (σ w) ^ n w.1) := fun w => by
        by_cases hw : w = ⟨u, hu⟩
        · subst hw
          simp only [W', n', if_pos, Pi.mul_apply, zpow_add₀ hne, zpow_one]
          ring
        · have : w.1 ≠ u := fun h => hw (Subtype.ext h)
          simp only [W', n', if_neg this, if_neg hw, add_zero, one_mul]
      rw [weight, Finset.prod_congr rfl fun w _ => hw w, Finset.prod_mul_distrib,
        Fintype.prod_ite_eq']
      simp only [rest]
      ring
    · intro t ht hne
      by_contra hcon
      refine hne ?_
      have : t = 0 ∨ t = (r : ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      rcases this with rfl | rfl <;> simp [quantumDim_eq hr hA, bracket,
        zpow_two_mul_eq (by omega) hA]
  rw [Finset.sum_congr rfl hnew, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun σ => ⟨fun w => σ w.1, σ v⟩) (fun x => ext' x.1 x.2)
    (fun σ hσ => ?_) (fun x hx => ?_) (fun σ _ => ?_) (fun x _ => ?_) (fun σ _ => ?_)
  · rw [mem_colourSet] at hσ
    have h1 := habs σ
    rw [hσ.2 e₀, eq_comm, abs_eq (zero_le_one' ℤ)] at h1
    have := hσ.1 v
    refine Finset.mem_sigma.2 ⟨mem_colourSet.2 ⟨fun w => hσ.1 w.1, fun e => hσ.2 e.1⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨hσ, ht, ht'⟩ := hx
    rw [mem_colourSet] at hσ ⊢
    have hx : ∀ w : {w // w ≠ v}, ext' x.1 x.2 w.1 = x.1 w := fun w => by simp [ext', w.2]
    refine ⟨fun w => ?_, fun e => ?_⟩
    · by_cases hw : w = v
      · simpa [ext', hw] using ht'
      · simpa [ext', hw] using hσ.1 ⟨w, hw⟩
    · by_cases he : e = e₀
      · rw [he, habs, show ext' x.1 x.2 v = x.2 by simp [ext'], hx ⟨u, hu⟩]
        rcases ht with ht | ht <;> rw [ht] <;> simp
      · have := hσ.2 ⟨e, he⟩
        rwa [← hx (l' ⟨e, he⟩), ← hx (rt' ⟨e, he⟩)] at this
  · funext w
    by_cases hw : w = v <;> simp [ext', hw]
  · ext w
    · simp [ext', w.2]
    · simp [ext']
  · refine congrArg (weight l rt b n W A) (funext fun w => ?_)
    by_cases hw : w = v <;> simp [ext', hw]

end Graph

/-- Twice a contractible sum is a combination of state sums. -/
theorem exists_stateCombination {h : ℕ} (hev : Even h) (N : ℕ) :
    ∀ {V E : Type} [Fintype V] [Fintype E] (l rt : E → V) (b : E → ℤ) (n : V → ℤ)
      (W : V → ℂˣ → ℤ → ℂ), Fintype.card V = N → IsContractible l rt n W h → 0 < h →
      ∃ F ∈ stateCombinations h, ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) →
        2 * ∑ σ ∈ colourSet l rt r, weight l rt b n W A σ = bracket A 1 ^ h * F r A := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V E _ _ l rt b n W hcard hh hpos
    classical
    by_cases hn : ∀ v, n v ≤ 0
    · obtain ⟨v₀⟩ : Nonempty V := by
        by_contra hV
        rw [not_nonempty_iff] at hV
        have := hh.sum_eq
        simp at this
        omega
      exact exists_stateCombination_of_nonpos hh hev hn v₀
    simp only [not_forall, not_le] at hn
    obtain ⟨v, hv⟩ := hn
    have hv1 : n v = 1 := by
      by_contra hne
      have hle := hh.endCount_le v
      rw [endCount] at hle
      obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        have := hh.sum_eq
        rw [Fintype.sum_eq_single v fun x hx => absurd (hcon x) hx] at this
        omega
      have hnone : ∀ e, l e ≠ v ∧ rt e ≠ v := fun e => by
        constructor <;> intro he
        · have : 0 < (Finset.univ.filter fun e => l e = v).card :=
            Finset.card_pos.2 ⟨e, by simp [he]⟩
          omega
        · have : 0 < (Finset.univ.filter fun e => rt e = v).card :=
            Finset.card_pos.2 ⟨e, by simp [he]⟩
          omega
      have key : ∀ x y, Relation.EqvGen (fun p q => ∃ e, l e = p ∧ rt e = q) x y →
          (x = v ↔ y = v) := fun x y h => by
        induction h with
        | rel x y h =>
          obtain ⟨e, rfl, rfl⟩ := h
          simp [hnone e]
        | refl x => exact Iff.rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih ih' => exact ih.trans ih'
      exact hw ((key v w (hh.connected v w)).1 rfl)
    obtain ⟨V', E', iV, iE, l', rt', b', n', W', hlt, hh', heq⟩ :=
      exists_contraction (b := b) hh hv1
    obtain ⟨F, hF, hFs⟩ := ih _ (hcard ▸ hlt) l' rt' b' n' W' rfl hh' hpos
    exact ⟨F, hF, fun r hr A hA => by rw [heq r hr A hA, hFs r hr A hA]⟩

theorem zpow_mul_mem {h : ℕ} {F : ℕ → ℂˣ → ℂ} (hF : F ∈ stateCombinations h) (α : ℤ) :
    (fun r A => ((A ^ α : ℂˣ) : ℂ) * F r A) ∈ stateCombinations h := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨β, E, cs, B, hcard, hcs, rfl⟩ := hF
    refine Submodule.subset_span ⟨α + β, E, cs, B, hcard, hcs, ?_⟩
    funext r A
    rw [zpow_add, Units.val_mul, mul_assoc]
  | zero =>
    convert (stateCombinations h).zero_mem using 1
    funext r A
    simp
  | add F F' _ _ hf hf' =>
    convert add_mem hf hf' using 1
    funext r A
    simp only [Pi.add_apply, mul_add]
  | smul c F _ hf =>
    convert Submodule.smul_mem _ c hf using 1
    funext r A
    simp only [Pi.smul_apply, mul_smul_comm]

theorem eval_mul_mem {h : ℕ} {F : ℕ → ℂˣ → ℂ} (hF : F ∈ stateCombinations h) (a : ℤ[T;T⁻¹]) :
    (fun r A => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A a * F r A) ∈
      stateCombinations h := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    convert add_mem hp hq using 1
    funext r A
    simp only [Pi.add_apply, map_add, add_mul]
  | C_mul_T m c =>
    convert Submodule.smul_mem _ c (zpow_mul_mem hF m) using 1
    funext r A
    rw [Pi.smul_apply, Pi.smul_apply, LaurentPolynomial.eval₂_C_mul_T]
    simp [zsmul_eq_mul, mul_assoc]

/-- The normalising sum is half the state sum without shifts. -/
theorem two_mul_sum_quantumDim_zpow {h : ℕ} (hev : Even h) {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    2 * ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A s ^ (-(h : ℤ)) =
      bracket A 1 ^ h * stateSum A r {0} (Multiset.replicate h 0) 0 := by
  classical
  have hc : ∀ v w : Unit,
      Relation.EqvGen (fun p q => ∃ e, (Empty.elim : Empty → Unit) e = p ∧ Empty.elim e = q) v w :=
    fun v w => Subsingleton.elim v w ▸ Relation.EqvGen.refl v
  have hwin := two_mul_sum_colourSet (l := (Empty.elim : Empty → Unit)) (rt := Empty.elim) hc
    (v₀ := ()) (M := 0) (fun δ h0 _ v => by simp [Subsingleton.elim v (), h0]) (r := r)
    (fun σ => quantumDim A (σ ()) ^ (-(h : ℤ))) fun σ _ => by
      simp only [quantumDim_two_mul_sub hr hA]
      exact Even.neg_zpow ((Int.even_coe_nat h).2 hev).neg _
  have hoff : offsets (Empty.elim : Empty → Unit) Empty.elim () 0 = {fun _ => 0} := by
    ext δ
    simp [offsets, funext_iff, Unique.forall_iff]
  rw [hoff, Finset.sum_singleton] at hwin
  have hbij : ∑ σ ∈ colourSet (Empty.elim : Empty → Unit) Empty.elim r,
      quantumDim A (σ ()) ^ (-(h : ℤ)) =
      ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A s ^ (-(h : ℤ)) :=
    Finset.sum_nbij' (fun σ => σ ()) (fun s _ => s)
      (fun σ hσ => Finset.mem_Icc.2 ((mem_colourSet.1 hσ).1 ()))
      (fun s hs => mem_colourSet.2 ⟨fun _ => Finset.mem_Icc.1 hs, fun e => e.elim⟩)
      (fun σ _ => funext fun v => by rw [Subsingleton.elim v ()]) (fun s _ => rfl) fun σ _ => rfl
  rw [← hbij, hwin, stateSum, Finset.mul_sum,
    show (Finset.univ : Finset Unit).image (fun _ => (0 : ℤ)) = {0} by simp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [quantumDim_zpow hr hA _ (by omega), neg_neg, Int.toNat_natCast, Multiset.map_replicate,
    Multiset.prod_replicate, (((Int.even_coe_nat h).2 hev).neg.mul_left _).neg_one_zpow, mul_zero,
    zero_mul, zpow_zero, Units.val_one, one_mul, one_mul, mul_comm]

/-- A bracket is imaginary. -/
theorem exists_bracket_eq {r : ℕ} (hr : r ≠ 0) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (s : ℤ) : ∃ y : ℝ, bracket A s = (y : ℂ) * Complex.I := by
  have hn : ‖((A ^ (2 * s) : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hA.norm'_eq_one (by omega), one_zpow]
  rw [bracket, zpow_neg, Units.val_inv_eq_inv_val, Complex.inv_eq_conj hn, Complex.sub_conj]
  exact ⟨_, rfl⟩

/-- The normalising state sum does not vanish. -/
theorem stateSum_replicate_ne_zero {m : ℕ} {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    stateSum A r {0} (Multiset.replicate (2 * m) 0) 0 ≠ 0 := by
  classical
  choose y hy using fun s => exists_bracket_eq (by omega : r ≠ 0) hA s
  have hterm : ∀ s : ℕ, stateFactor A ((s : ℤ) + 0) ^ (2 * m) =
      (-1 : ℂ) ^ m * ((((y s)⁻¹ ^ 2) ^ m : ℝ) : ℂ) := fun s => by
    have e : (((y s : ℝ) : ℂ) * Complex.I)⁻¹ ^ 2 = -1 * ((((y s)⁻¹ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_inv, mul_pow, inv_pow Complex.I, Complex.I_sq, inv_neg, inv_one]
      push_cast
      ring
    rw [add_zero, stateFactor_eq_inv, hy, pow_mul, e, mul_pow]
    push_cast
    rfl
  simp only [stateSum, mul_zero, zero_mul, zpow_zero, Units.val_one, one_mul,
    Multiset.map_replicate, Multiset.prod_replicate, hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
  refine Finset.sum_pos' (fun s _ => pow_nonneg (sq_nonneg _) m) ⟨1, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, forall_eq, add_zero]
    refine ⟨by omega, fun h => ?_⟩
    have := Int.le_of_dvd one_pos h
    omega
  · refine pow_pos (sq_pos_iff.2 (inv_ne_zero fun h => ?_)) m
    refine bracket_ne_zero hA (fun hd => ?_) (by rw [Nat.cast_one] at h; rw [hy, h]; simp :
      bracket A (1 : ℤ) = 0)
    have := Int.le_of_dvd one_pos hd
    omega

/-- A ring homomorphism from a field keeps state sums. -/
theorem map_stateSum {F R : Type*} [Field F] [CommRing R] (f : F →+* R) (A : Fˣ)
    (r : ℕ) (E : Finset ℤ) (cs : Multiset ℤ) (B : ℤ) :
    f (stateSum A r E cs B) = stateSum (Units.map (f : F →* R) A) r E cs B := by
  have hu : ∀ k : ℤ, f ((A ^ k : Fˣ) : F) = (((Units.map (f : F →* R) A) ^ k : Rˣ) : R) :=
    fun k => by
    rw [← map_zpow]
    rfl
  have hinv : ∀ x : F, f (Ring.inverse x) = Ring.inverse (f x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.2 hx
      rw [Ring.inverse_unit,
        show f (u : F) = ((Units.map (f : F →* R) u : Rˣ) : R) from rfl, Ring.inverse_unit,
        ← map_inv]
      rfl
  simp only [stateSum, map_sum, map_mul, hu, map_multiset_prod, Multiset.map_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, stateFactor, hinv, map_sub, hu]

open Classical in
/-- The generator of `ℚ[A]/(φ_{4r}(A))` as a unit, and `1` if it is none. -/
def rootUnitRat (r : ℕ) : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ :=
  if h : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) then h.unit else 1

/-- A normalised combination of state sums comes from a family with a cyclic expansion. -/
theorem exists_isCyclic_of_mem {h : ℕ} (hpos : 0 < h) (hev : Even h) (A : ℕ → ℂˣ)
    (hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r))
    (φ : ∀ r : ℕ, 3 ≤ r → AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ)
    (hφ : ∀ r hr, φ r hr (AdjoinRoot.root _) = A r) {F : ℕ → ℂˣ → ℂ}
    (hF : F ∈ stateCombinations h) :
    ∃ (P : ℤ[T;T⁻¹]) (Z : (r : ℕ) → AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)),
      (∀ᶠ r in atTop, ∀ hr : 3 ≤ r,
        φ r hr (Z r) * stateSum (A r) r {0} (Multiset.replicate h 0) 0 = F r (A r)) ∧
      IsCyclic fun r => toReal (2 * r) (Z r) -
        LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit (2 * r)) P := by
  have hzero : IsCyclic fun r => (0 : LevelRing r) :=
    isCyclic_of_le ⟨0, Eventually.of_forall fun r => by rw [Closure.coeffNorm_zero, zero_div]⟩
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨α, E, cs, B, hcard, hcs, rfl⟩ := hF
    obtain ⟨m, rfl⟩ := hev.two_dvd
    let N₀ := fun r : ℕ => stateSum (rootUnitRat r) r {0} (Multiset.replicate (2 * m) 0) 0
    let Y := fun r : ℕ => stateSum (rootUnitRat r) r E cs B * Ring.inverse (N₀ r)
    have hfacts : ∀ r (hr : 3 ≤ r), Units.map (φ r hr : _ →* ℂ) (rootUnitRat r) = A r ∧
        φ r hr (Y r) * stateSum (A r) r {0} (Multiset.replicate (2 * m) 0) 0 =
          stateSum (A r) r E cs B ∧
        toReal (2 * r) (Y r) * stateSum (rootUnit (2 * r)) r {0} (Multiset.replicate (2 * m) 0) 0 =
          stateSum (rootUnit (2 * r)) r E cs B ∧
        Units.map (toReal (2 * r) : _ →* LevelRing r) (rootUnitRat r) = rootUnit (2 * r) := by
      intro r hr
      have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
        ⟨cyclotomic.irreducible_rat (by omega)⟩
      have hroot : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) :=
        isUnit_iff_ne_zero.2 fun h0 => (A r).ne_zero (by rw [← hφ r hr, h0, map_zero])
      have hval :
          (rootUnitRat r : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ := by
        rw [rootUnitRat, dif_pos hroot, IsUnit.unit_spec]
      have h1 : Units.map (φ r hr : _ →* ℂ) (rootUnitRat r) = A r :=
        Units.ext (by simp [hval, hφ r hr])
      have h2 :
          Units.map (toReal (2 * r) : _ →* LevelRing r) (rootUnitRat r) = rootUnit (2 * r) := by
        ext
        simp only [Units.coe_map, MonoidHom.coe_coe, hval, toReal, AdjoinRoot.map_root]
        rfl
      have hN : N₀ r ≠ 0 := fun h0 => by
        refine stateSum_replicate_ne_zero (m := m) (by omega) (hA r hr) ?_
        have := congrArg (φ r hr) h0
        rwa [map_stateSum, h1, map_zero] at this
      have hY : Y r * N₀ r = stateSum (rootUnitRat r) r E cs B := by
        simp only [Y, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.2 hN), mul_one]
      refine ⟨h1, ?_, ?_, h2⟩
      · have := congrArg (φ r hr) hY
        rwa [map_mul, map_stateSum, map_stateSum, h1] at this
      · have := congrArg (toReal (2 * r)) hY
        rwa [map_mul, map_stateSum, map_stateSum, h2] at this
    obtain ⟨P, hP⟩ := exists_isCyclic_sub_of_stateSum hcs (hcard ▸ hev) (hcard ▸ hpos) B
      (X := fun r => toReal (2 * r) (Y r))
      ((eventually_ge_atTop 3).mono fun r hr => by rw [hcard]; exact (hfacts r hr).2.2.1)
    refine ⟨LaurentPolynomial.T α * P,
      fun r => ((rootUnitRat r ^ α : _ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) * Y r,
      Eventually.of_forall fun r hr => ?_, (hP.zpow_mul α).congr
        ((eventually_ge_atTop 3).mono fun r hr => ?_)⟩
    · obtain ⟨h1, h2, -, -⟩ := hfacts r hr
      rw [map_mul, mul_assoc, h2, show φ r hr ((rootUnitRat r ^ α : _ˣ) : AdjoinRoot _) =
        (((Units.map (φ r hr : _ →* ℂ) (rootUnitRat r)) ^ α : ℂˣ) : ℂ) by rw [← map_zpow]; rfl, h1]
    · obtain ⟨-, -, -, h4⟩ := hfacts r hr
      simp only [Y, map_mul, LaurentPolynomial.eval₂_T, mul_sub]
      rw [show toReal (2 * r) ((rootUnitRat r ^ α : _ˣ) : AdjoinRoot _) =
          (((Units.map (toReal (2 * r) : _ →* LevelRing r) (rootUnitRat r)) ^ α : _ˣ) : LevelRing r)
          by rw [← map_zpow]; rfl, h4]
  | zero =>
    exact ⟨0, 0, Eventually.of_forall fun r _ => by simp,
      hzero.congr (Eventually.of_forall fun r => by simp)⟩
  | add F F' _ _ hf hf' =>
    obtain ⟨P, Z, hZ, hc⟩ := hf
    obtain ⟨P', Z', hZ', hc'⟩ := hf'
    refine ⟨P + P', Z + Z', (hZ.and hZ').mono fun r h hr => ?_,
      (hc.add hc').congr (Eventually.of_forall fun r => ?_)⟩
    · simp only [Pi.add_apply, map_add, add_mul, h.1 hr, h.2 hr]
    · simp only [Pi.add_apply, map_add]
      ring
  | smul c F _ hf =>
    obtain ⟨P, Z, hZ, hc⟩ := hf
    refine ⟨c • P, c • Z, hZ.mono fun r h hr => ?_,
      (hc.const_mul (c : ℝ)).congr (Eventually.of_forall fun r => ?_)⟩
    · simp only [Pi.smul_apply, map_zsmul, smul_mul_assoc, h hr]
    · simp [zsmul_eq_mul, mul_sub]

end GraphSum

open GraphSum CyclicExpansion in
/-- Combinations of coloured sums of connected graphs, normalised by the sum of one vertex, have
cyclic expansions. -/
theorem hasCyclicExpansion_of_graphSum {ι : Type} [Fintype ι] (a : ι → ℤ[T;T⁻¹])
    (V E : ι → Type) [∀ k, Fintype (V k)] [∀ k, Fintype (E k)] (l rt : ∀ k, E k → V k)
    (b : ∀ k, E k → ℤ) (n : ∀ k, V k → ℤ) {h : ℕ} (hh : 0 < h) (he : Even h)
    (hconn : ∀ k v w, Relation.EqvGen (fun p q => ∃ e, l k e = p ∧ rt k e = q) v w)
    (hdeg : ∀ k v, n k v + ({e | l k e = v}.ncard + {e | rt k e = v}.ncard : ℕ) ≤ 2)
    (hsum : ∀ k, ∑ v, n k v = -(h : ℤ))
    (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (A : ℕ → ℂˣ) (hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r))
    (φ : ∀ r : ℕ, 3 ≤ r → AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ)
    (hφ : ∀ r hr, φ r hr (AdjoinRoot.root _) = A r)
    (hx : ∀ᶠ r : ℕ in atTop, ∀ hr : 3 ≤ r,
      φ r hr (x (2 * r)) * ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (-(h : ℤ)) =
        ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (A r) (a k) *
          graphSum (l k) (rt k) (b k) (n k) (A r) r) :
    CyclicExpansion.HasCyclicExpansion x := by
  classical
  have hcomb : ∀ k, ∃ F ∈ stateCombinations h, ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ,
      IsPrimitiveRoot (A : ℂ) (4 * r) →
        2 * graphSum (l k) (rt k) (b k) (n k) A r = ColourExponential.bracket A 1 ^ h * F r A := by
    intro k
    obtain ⟨F, hF, hFs⟩ := exists_stateCombination he _ (l k) (rt k) (b k) (n k) (fun _ => 1) rfl
      ⟨hconn k, fun v => by
        simpa [endCount, Set.ncard_eq_toFinset_card'] using hdeg k v,
        hsum k, fun _ => ColourExponential.one_mem, fun _ _ _ => rfl⟩ hh
    refine ⟨F, hF, fun r hr A hA => (hFs r hr A hA).symm.trans ?_ |>.symm⟩
    simp [graphSum, weight, colourSet]
  choose F hF hFs using hcomb
  obtain ⟨P, Z, hZ, hc⟩ := exists_isCyclic_of_mem hh he A hA φ hφ
    (Submodule.sum_mem (stateCombinations h) fun k (_ : k ∈ Finset.univ) =>
      eval_mul_mem (hF k) (a k))
  refine hasCyclicExpansion_of_isCyclic P (hc.congr ?_)
  filter_upwards [hx, hZ, eventually_ge_atTop 3] with r hxr hZr hr
  replace hxr := hxr hr
  replace hZr := hZr hr
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  obtain ⟨m, rfl⟩ := he.two_dvd
  simp only [Finset.sum_apply] at hZr
  suffices hkey : Z r = x (2 * r) by rw [hkey]
  refine (φ r hr).injective (mul_right_cancel₀ (stateSum_replicate_ne_zero (m := m) (by omega)
    (hA r hr)) (mul_left_cancel₀ (pow_ne_zero (2 * m)
      (ColourExponential.bracket_one_ne_zero (by omega) (hA r hr))) ?_))
  calc ColourExponential.bracket (A r) 1 ^ (2 * m) * (φ r hr (Z r) * _)
      = ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (A r) (a k) *
          (2 * graphSum (l k) (rt k) (b k) (n k) (A r) r) := by
        rw [hZr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hFs k r (by omega) (A r) (hA r hr)]
        ring
    _ = φ r hr (x (2 * r)) *
          (2 * ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (-((2 * m : ℕ) : ℤ))) := by
        rw [mul_left_comm, hxr, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [two_mul_sum_quantumDim_zpow he (by omega) (hA r hr)]
        ring

end Canon

end
