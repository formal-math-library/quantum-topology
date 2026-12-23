/-
Twist flows of pairs of handles on tuples of any number of handles.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.TwistFamilies

/-!
# Twist flows of pairs of handles

A tuple of values of the generators of `g` handles has, for every pair of neighbouring handles
`(i, j)`, `j = i + 1`, a quadruple `(aᵢ, bᵢ, aⱼ, bⱼ)`.  The twist flows of the five curves of the
pair act on it and fix
the other values.  They are analytic flows on the space of tuples, so the identity theorem along
orbits applies to the family of all pairs at once, and what lies in the closure of an orbit of the
quadruple gives, with the other values unchanged, a point in the closure of the orbit of the tuple.
On tuples of unitaries they keep the product of the commutators, as twists do.

## Main definitions

* `Goldman.CompactErgodicity.Orbit.pairValues`, `Goldman.CompactErgodicity.Orbit.withPair`,
  `Goldman.CompactErgodicity.Orbit.pairFlow`

## Main results

* `Goldman.CompactErgodicity.Orbit.analyticOnNhd_pairFlow`
* `Goldman.CompactErgodicity.Orbit.withPair_mem_closure`
* `Goldman.CompactErgodicity.Orbit.prod_commutator_pairMove`
-/

open Filter Set Function
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {M : Type*} {g : ℕ}

/-- The quadruple of values of a pair of handles. -/
def pairValues (p : Fin g × Fin g) (x : Fin g ⊕ Fin g → M) : Fin 4 → M :=
  ![x (.inl p.1), x (.inr p.1), x (.inl p.2), x (.inr p.2)]

/-- A tuple with the values of a pair of handles replaced. -/
def withPair (p : Fin g × Fin g) (x : Fin g ⊕ Fin g → M) (v : Fin 4 → M) : Fin g ⊕ Fin g → M :=
  update (update (update (update x (.inl p.1) (v 0)) (.inr p.1) (v 1)) (.inl p.2) (v 2))
    (.inr p.2) (v 3)

theorem fst_ne_snd (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}) : p.1.1 ≠ p.1.2 := fun h => by
  have := p.2
  rw [h] at this
  omega

theorem pairValues_withPair {p : Fin g × Fin g} (hp : p.1 ≠ p.2) (x : Fin g ⊕ Fin g → M)
    (v : Fin 4 → M) : pairValues p (withPair p x v) = v := by
  ext k
  fin_cases k <;> simp [pairValues, withPair, update, hp]

theorem withPair_pairValues (p : Fin g × Fin g) (x : Fin g ⊕ Fin g → M) :
    withPair p x (pairValues p x) = x := by
  simp [withPair, pairValues]

theorem withPair_withPair {p : Fin g × Fin g} (hp : p.1 ≠ p.2) (x : Fin g ⊕ Fin g → M)
    (v v' : Fin 4 → M) : withPair p (withPair p x v) v' = withPair p x v' := by
  ext k
  rcases k with k | k <;> by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2 <;>
    simp [withPair, update, h1, h2, hp]

/-- The other handles keep their values. -/
theorem withPair_apply_of_ne {p : Fin g × Fin g} {k : Fin g} (h₁ : k ≠ p.1) (h₂ : k ≠ p.2)
    (x : Fin g ⊕ Fin g → M) (v : Fin 4 → M) :
    withPair p x v (.inl k) = x (.inl k) ∧ withPair p x v (.inr k) = x (.inr k) := by
  simp [withPair, update, h₁, h₂]

variable [NormedRing M] [StarRing M]

omit [NormedRing M] [StarRing M] in
theorem withPair_mem {S : Set M} {p : Fin g × Fin g} {x : Fin g ⊕ Fin g → M} (hx : ∀ k, x k ∈ S)
    {v : Fin 4 → M} (hv : ∀ k, v k ∈ S) : ∀ k, withPair p x v k ∈ S := by
  intro k
  simp only [withPair, update_apply]
  split_ifs <;> first | exact hv _ | exact hx _

variable [NormedAlgebra ℝ M]

omit [StarRing M] in
theorem analyticOnNhd_withPair (p : Fin g × Fin g) :
    AnalyticOnNhd ℝ (fun q : (Fin g ⊕ Fin g → M) × (Fin 4 → M) => withPair p q.1 q.2) univ :=
  fun q _ => AnalyticAt.pi fun k => by
    have h₁ : ∀ k, AnalyticAt ℝ (fun q : (Fin g ⊕ Fin g → M) × (Fin 4 → M) => q.1 k) q :=
      fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => M) k).analyticAt
        _).comp analyticAt_fst
    have h₂ : ∀ k, AnalyticAt ℝ (fun q : (Fin g ⊕ Fin g → M) × (Fin 4 → M) => q.2 k) q :=
      fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => M) k).analyticAt
        _).comp analyticAt_snd
    simp only [withPair, update_apply]
    split_ifs <;> first | exact h₁ _ | exact h₂ _

omit [StarRing M] in
theorem analyticOnNhd_pairValues (p : Fin g × Fin g) :
    AnalyticOnNhd ℝ (pairValues (M := M) p) univ := fun x _ => AnalyticAt.pi fun k => by
  have h : ∀ k, AnalyticAt ℝ (fun x : Fin g ⊕ Fin g → M => x k) x := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g ⊕ Fin g => M) k).analyticAt x
  fin_cases k <;> exact h _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}

/-- The twist flows of all pairs of neighbouring handles. -/
def pairFlow (L : E →L[ℝ] M) (F : κ → M → E)
    (q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) (t : ℝ) (x : Fin g ⊕ Fin g → M) :
    Fin g ⊕ Fin g → M :=
  withPair q.1.1 x (twistFlow L F q.2 t (pairValues q.1.1 x))

variable {L : E →L[ℝ] M} {F : κ → M → E}

theorem pairFlow_zero (q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ))
    (x : Fin g ⊕ Fin g → M) : pairFlow L F q 0 x = x := by
  simp [pairFlow, twistFlow_zero, withPair_pairValues]

variable [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M]

/-- The twist flows of pairs are analytic in time and point. -/
theorem analyticOnNhd_pairFlow (hF : ∀ w, AnalyticOnNhd ℝ (F w) univ)
    (q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) :
    AnalyticOnNhd ℝ (fun r : ℝ × (Fin g ⊕ Fin g → M) => pairFlow L F q r.1 r.2) univ := fun _ _ =>
  (analyticOnNhd_withPair q.1.1 _ (mem_univ _)).comp₂ analyticAt_snd
    ((analyticOnNhd_twistFlow hF q.2 _ (mem_univ _)).comp₂ analyticAt_fst
      ((analyticOnNhd_pairValues q.1.1 _ (mem_univ _)).comp analyticAt_snd))

theorem pairFlow_neg_pairFlow (hskew : ∀ X, star (L X) = -L X)
    (q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) (t : ℝ) (x : Fin g ⊕ Fin g → M) :
    pairFlow L F q (-t) (pairFlow L F q t x) = x := by
  simp [pairFlow, pairValues_withPair (fst_ne_snd q.1), withPair_withPair (fst_ne_snd q.1),
    twistFlow_neg_twistFlow hskew, withPair_pairValues]

omit [ContinuousStar M] [StarModule ℝ M] in
/-- The moves keep the tuples in a submonoid of unitaries that contains the exponentials. -/
theorem pairMove_mem {S : Submonoid M} (hSu : S ≤ unitary M) (hS : ∀ u ∈ S, star u ∈ S)
    (hexp : ∀ X, ∀ t : ℝ, NormedSpace.exp (t • L X) ∈ S) {x : Fin g ⊕ Fin g → M}
    (hx : ∀ k, x k ∈ S) :
    ∀ (w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) × ℝ)) k,
      w.foldr (fun q y => pairFlow L F q.1 q.2 y) x k ∈ S
  | [] => hx
  | a :: w => by
    refine withPair_mem (pairMove_mem hSu hS hexp hx w)
      (move_mem hSu hS hexp (F := F) ?_ [(a.1.2, a.2)])
    intro k
    fin_cases k <;> exact pairMove_mem hSu hS hexp hx w _

omit [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M] in
/-- A word of one pair moves its quadruple and fixes the rest. -/
theorem pairMove_map (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}) (x : Fin g ⊕ Fin g → M) :
    ∀ w : List ((Fin 5 × κ) × ℝ),
      (w.map fun a => ((p, a.1), a.2)).foldr (fun q y => pairFlow L F q.1 q.2 y) x =
      withPair p.1 x (w.foldr (fun a y => twistFlow L F a.1 a.2 y) (pairValues p.1 x))
  | [] => (withPair_pairValues p.1 x).symm
  | a :: w => by
    simp only [List.map_cons, List.foldr_cons]
    have ih := pairMove_map p x w
    rw [ih, pairFlow, pairValues_withPair (fst_ne_snd p), withPair_withPair (fst_ne_snd p)]

omit [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M] in
/-- A point of the closure of the orbit of the quadruple of a pair gives, with the other values
unchanged, a point of the closure of the orbit of the tuple. -/
theorem withPair_mem_closure (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1})
    {x : Fin g ⊕ Fin g → M}
    {v : Fin 4 → M} (hv : v ∈ closure
      (range fun w : List ((Fin 5 × κ) × ℝ) =>
        w.foldr (fun a y => twistFlow L F a.1 a.2 y) (pairValues p.1 x))) :
    withPair p.1 x v ∈ closure (range fun
      w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) × ℝ) =>
        w.foldr (fun q y => pairFlow L F q.1 q.2 y) x) := by
  have hc : Continuous fun v => withPair p.1 x v :=
    (analyticOnNhd_withPair p.1).continuous.comp (continuous_const.prodMk continuous_id)
  refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨v, hv, rfl⟩)
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨_, pairMove_map p x w⟩

/-- The product of commutators is unchanged when two neighbouring factors keep their product. -/
theorem prod_ofFn_eq_of_adjacent {N : Type*} [Monoid N] : ∀ {g : ℕ} {f f' : Fin g → N}
    {i j : Fin g}, (j : ℕ) = i + 1 → f' i * f' j = f i * f j →
      (∀ k, k ≠ i → k ≠ j → f' k = f k) → (List.ofFn f').prod = (List.ofFn f).prod
  | 0, _, _, i, _, _, _, _ => i.elim0
  | g + 1, f, f', i, j, hij, h, hne => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases g with _ | g
      · exact absurd hij (by simp)
      obtain rfl : j = Fin.succ 0 := Fin.ext (by simpa using hij)
      rw [List.ofFn_succ, List.ofFn_succ (n := g), List.ofFn_succ, List.ofFn_succ (n := g)]
      simp only [List.prod_cons, ← mul_assoc, h]
      congr 2
      exact List.ofFn_inj.2 <| funext fun k =>
        hne _ (Fin.succ_ne_zero _) fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)
    · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' :=
        ⟨⟨j - 1, by have := j.2; simp at hij; omega⟩, Fin.ext (by simp at hij ⊢; omega)⟩
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        hne 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      congr 1
      exact prod_ofFn_eq_of_adjacent (by simpa using hij) h fun k h₁ h₂ =>
        hne k.succ (fun e => h₁ (Fin.succ_injective _ e)) fun e => h₂ (Fin.succ_injective _ e)

omit [NormedAlgebra ℝ M] [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M] in
/-- A twist by a unitary commuting with the value of the curve keeps the product of the two
commutators. -/
theorem comm_mul_comm_twistBy (i : Fin 5) {u : M} (hu : u ∈ unitary M) {x : Fin 4 → M}
    (hx : ∀ k, x k ∈ unitary M) (h : Commute (frame i x * curve i x * star (frame i x)) u) :
    twistBy i u x 0 * twistBy i u x 1 * star (twistBy i u x 0) * star (twistBy i u x 1) *
        (twistBy i u x 2 * twistBy i u x 3 * star (twistBy i u x 2) * star (twistBy i u x 3)) =
      x 0 * x 1 * star (x 0) * star (x 1) * (x 2 * x 3 * star (x 2) * star (x 3)) := by
  have hl : ∀ {k : M}, k ∈ unitary M → ∀ z, k * (star k * z) = z ∧ star k * (k * z) = z :=
    fun hk z => ⟨by rw [← mul_assoc, Unitary.mul_star_self_of_mem hk, one_mul],
      by rw [← mul_assoc, Unitary.star_mul_self_of_mem hk, one_mul]⟩
  -- a unitary commuting with a unitary commutes with its adjoint
  have hc : ∀ {v : M}, v ∈ unitary M → Commute v u → ∀ z, u * (star v * z) = star v * (u * z) :=
    fun {v} hv hvu z => by
      conv_lhs => rw [← (hl hv (u * (star v * z))).2, ← mul_assoc v u, hvu.eq, mul_assoc u v,
        (hl hv z).1]
  fin_cases i <;> simp [frame, curve] at h <;>
    simp only [twistBy, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_mul, star_star, mul_assoc, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · rw [hc (hx 0) h, (hl hu _).1]
  · have h' : ∀ z, u * (x 1 * z) = x 1 * (u * z) := fun z => by
      rw [← mul_assoc, ← h.eq, mul_assoc]
    rw [h', (hl hu _).1]
  · rw [hc (hx 2) h, (hl hu _).1]
  · have h' : ∀ z, u * (x 3 * z) = x 3 * (u * z) := fun z => by
      rw [← mul_assoc, ← h.eq, mul_assoc]
    rw [h', (hl hu _).1]
  · have hy : star (x 1) * x 2 * x 3 * star (x 2) =
        x 2 * (star (x 2) * star (x 1) * x 2 * x 3) * star (x 2) := by
      simp only [mul_assoc, (hl (hx 2) _).1]
    have hyu : Commute (star (x 1) * x 2 * x 3 * star (x 2)) u := by
      rw [hy]; simpa [mul_assoc] using h
    simp only [(hl hu _).1]
    have h'' : star u * (star (x 1) * x 2 * x 3 * star (x 2) * u) =
        star (x 1) * x 2 * x 3 * star (x 2) := by rw [hyu.eq, (hl hu _).2]
    have h' := congrArg (fun z => x 0 * x 1 * star (x 0) * (z * star (x 3))) h''
    simpa [mul_assoc] using h'

omit [StarModule ℝ M] [ContinuousStar M] in
/-- **The moves keep the product of the commutators** of tuples of unitaries. -/
theorem prod_commutator_pairMove {S : Submonoid M} (hSu : S ≤ unitary M)
    (hS : ∀ u ∈ S, star u ∈ S) (hexp : ∀ X, ∀ t : ℝ, NormedSpace.exp (t • L X) ∈ S)
    (hfix : ∀ k ∈ S, ∀ w, Commute k (L (F w k))) {x : Fin g ⊕ Fin g → M} (hx : ∀ k, x k ∈ S) :
    ∀ w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × κ)) × ℝ),
      (List.ofFn fun k => w.foldr (fun q y => pairFlow L F q.1 q.2 y) x (.inl k) *
          w.foldr (fun q y => pairFlow L F q.1 q.2 y) x (.inr k) *
          star (w.foldr (fun q y => pairFlow L F q.1 q.2 y) x (.inl k)) *
          star (w.foldr (fun q y => pairFlow L F q.1 q.2 y) x (.inr k))).prod =
        (List.ofFn fun k => x (.inl k) * x (.inr k) * star (x (.inl k)) * star (x (.inr k))).prod
  | [] => rfl
  | ((p, i, w₀), t) :: w => by
    rw [← prod_commutator_pairMove hSu hS hexp hfix hx w]
    have hy : ∀ k, w.foldr (fun q y => pairFlow L F q.1 q.2 y) x k ∈ S :=
      pairMove_mem hSu hS hexp hx w
    set y := w.foldr (fun q y => pairFlow L F q.1 q.2 y) x
    have hv : ∀ k, pairValues p.1 y k ∈ S := by intro k; fin_cases k <;> exact hy _
    obtain ⟨hcm, hfm⟩ := curve_mem hS i hv
    have hz : NormedSpace.exp (t • (frame i (pairValues p.1 y) *
        L (F w₀ (curve i (pairValues p.1 y))) * star (frame i (pairValues p.1 y)))) ∈ S := by
      rw [← smul_mul_assoc, ← mul_smul_comm, exp_unitary_conj (hSu hfm)]
      exact mul_mem (mul_mem hfm (hexp _ _)) (hS _ hfm)
    have hcomm : Commute
        (frame i (pairValues p.1 y) * curve i (pairValues p.1 y) *
          star (frame i (pairValues p.1 y)))
        (NormedSpace.exp (t • (frame i (pairValues p.1 y) *
          L (F w₀ (curve i (pairValues p.1 y))) * star (frame i (pairValues p.1 y))))) := by
      refine (Commute.smul_right ?_ t).exp_right
      simp only [Commute, SemiconjBy, mul_assoc,
        ← mul_assoc (star (frame i (pairValues p.1 y))) (frame i (pairValues p.1 y)),
        Unitary.star_mul_self_of_mem (hSu hfm), one_mul]
      rw [← mul_assoc (curve i _), (hfix _ hcm w₀).eq, mul_assoc]
    have h := comm_mul_comm_twistBy i (hSu hz) (fun k => hSu (hv k)) hcomm
    refine prod_ofFn_eq_of_adjacent (i := p.1.1) (j := p.1.2) p.2 ?_ fun k h₁ h₂ => ?_
    · have key : ∀ v : Fin 4 → M,
          withPair p.1 y v (.inl p.1.1) * withPair p.1 y v (.inr p.1.1) *
                star (withPair p.1 y v (.inl p.1.1)) * star (withPair p.1 y v (.inr p.1.1)) *
              (withPair p.1 y v (.inl p.1.2) * withPair p.1 y v (.inr p.1.2) *
                star (withPair p.1 y v (.inl p.1.2)) * star (withPair p.1 y v (.inr p.1.2))) =
            v 0 * v 1 * star (v 0) * star (v 1) * (v 2 * v 3 * star (v 2) * star (v 3)) :=
          fun v => by
        simp [withPair, update, fst_ne_snd p]
      exact (key _).trans h
    · have h' := withPair_apply_of_ne (p := p.1) h₁ h₂ y
        (twistFlow L F (i, w₀) t (pairValues p.1 y))
      show pairFlow L F (p, i, w₀) t y (.inl k) * pairFlow L F (p, i, w₀) t y (.inr k) *
          star (pairFlow L F (p, i, w₀) t y (.inl k)) *
          star (pairFlow L F (p, i, w₀) t y (.inr k)) = _
      rw [pairFlow, h'.1, h'.2]

end Goldman.CompactErgodicity.Orbit
