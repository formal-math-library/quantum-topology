/-
The grading of a cell code without periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The grading of a cell code without periodic domains

The index sum of a domain of a code is additive under composition: the defect is a sum over the
ends of the arcs of an expression which changes its sign along every arc.  Orient the circles.  When the signed crossing matrix of the circles has non-zero determinant, a periodic domain has no jump along the upper circles, so it
vanishes.  The index sum then depends on the two generators only, and the generators carry an
integral grading which every empty bigon or square lowers by one.

## Main results

* `FloerAnalysis.CodeDarts.indexSum_add`: additivity of the index sum.
* `FloerAnalysis.CodeDarts.eq_zero_of_det_crossingMatrix_ne_zero`: no periodic domains.
* `FloerAnalysis.CodeDarts.exists_grading_index`: the grading of the generators by the index.
* `FloerAnalysis.CodeDarts.exists_grading`: every term of the differential lowers it by one.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {φ ψ : Fin m × ZMod 4 → ℤ} {x y z : Finset (Fin m)}

/-! ### Domains -/

/-- The composition of two domains. -/
theorem isDomain_add (hφ : HeegaardFloer.IsDomain edge P φ x y)
    (hψ : HeegaardFloer.IsDomain edge P ψ y z) : HeegaardFloer.IsDomain edge P (φ + ψ) x z :=
  ⟨fun d => by simp [hφ.1, hψ.1], fun d hd => by simp [hφ.2.1 d hd, hψ.2.1 d hd], fun p => by
    have := hφ.2.2 p
    have := hψ.2.2 p
    simp only [Pi.add_apply]
    omega⟩

/-- The reverse of a domain. -/
theorem isDomain_neg (hφ : HeegaardFloer.IsDomain edge P φ x y) :
    HeegaardFloer.IsDomain edge P (-φ) y x :=
  ⟨fun d => by simp [hφ.1], fun d hd => by simp [hφ.2.1 d hd], fun p => by
    have := hφ.2.2 p
    simp only [Pi.neg_apply]
    omega⟩

/-- The domain zero. -/
theorem isDomain_zero (x : Finset (Fin m)) : HeegaardFloer.IsDomain edge P 0 x x :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by simp⟩

/-- The difference of two domains between the same generators is periodic. -/
theorem isDomain_sub_empty (hφ : HeegaardFloer.IsDomain edge P φ x y)
    (hψ : HeegaardFloer.IsDomain edge P ψ x y) :
    HeegaardFloer.IsDomain edge P (φ - ψ) ∅ ∅ :=
  ⟨fun d => by simp [hφ.1, hψ.1], fun d hd => by simp [hφ.2.1 d hd, hψ.2.1 d hd], fun p => by
    have := hφ.2.2 p
    have := hψ.2.2 p
    simp only [Pi.sub_apply, notMem_empty, if_false, sub_self]
    omega⟩

/-! ### Sums over ends -/

/-- A function of the ends that changes its sign along every arc has sum zero over a set of ends
closed under passing to the other end. -/
theorem sum_eq_zero_of_edge (hc : ∀ d, edge (edge d) = d) {Q : Finset (Fin m × ZMod 4)}
    (hQ : ∀ d ∈ Q, edge d ∈ Q) {h : Fin m × ZMod 4 → ℤ} (hh : ∀ d ∈ Q, h (edge d) = -h d) :
    ∑ d ∈ Q, h d = 0 := by
  have e : ∑ d ∈ Q, h (edge d) = ∑ d ∈ Q, h d :=
    sum_nbij' edge edge hQ hQ (fun d _ => hc d) (fun d _ => hc d) fun _ _ => rfl
  rw [sum_congr rfl hh, sum_neg_distrib] at e
  omega

/-- The corners at the two sides of an arc, seen from its two ends. -/
theorem apply_edge_sub_one {f : Fin m × ZMod 4 → ℤ} (hf : ∀ d, f (faceNext edge d) = f d)
    (d : Fin m × ZMod 4) : f ((edge d).1, (edge d).2 - 1) = f d := hf d

/-- The corners at the two sides of an arc, seen from its two ends, the other way round. -/
theorem apply_edge (hc : ∀ d, edge (edge d) = d) {f : Fin m × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext edge d) = f d) (d : Fin m × ZMod 4) :
    f (edge d) = f (d.1, d.2 - 1) := by
  have h := hf (edge d)
  rw [faceNext, hc] at h
  exact h.symm

/-- The jump of a function on corners across an end. -/
def jump (f : Fin m × ZMod 4 → ℤ) (d : Fin m × ZMod 4) : ℤ :=
  f d - f (d.1, d.2 - 1)

theorem jump_edge (hc : ∀ d, edge (edge d) = d) {f : Fin m × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext edge d) = f d) (d : Fin m × ZMod 4) :
    jump f (edge d) = -jump f d := by
  rw [jump, jump, apply_edge hc hf, apply_edge_sub_one hf, neg_sub]

theorem sum_zmod_four {A : Type*} [AddCommMonoid A] (u : ZMod 4 → A) :
    ∑ j, u j = u 0 + u 1 + u 2 + u 3 :=
  Fin.sum_univ_four u

/-! ### Additivity of the index sum -/

/-- The sum of the corners at a crossing. -/
def cornerSum (f : Fin m × ZMod 4 → ℤ) (p : Fin m) : ℤ :=
  f (p, 0) + f (p, 1) + f (p, 2) + f (p, 3)

/-- The alternating sum of the corners at a crossing. -/
def alternation (f : Fin m × ZMod 4 → ℤ) (p : Fin m) : ℤ :=
  f (p, 1) + f (p, 3) - f (p, 0) - f (p, 2)

variable (hc : IsDartCode edge circ)

include hc in
/-- **The pairing of corner sums with alternations is symmetric** for functions constant on
circuits. -/
theorem sum_cornerSum_mul_alternation_comm (hφ : ∀ d, φ (faceNext edge d) = φ d)
    (hψ : ∀ d, ψ (faceNext edge d) = ψ d) :
    ∑ p, cornerSum ψ p * alternation φ p = ∑ p, cornerSum φ p * alternation ψ p := by
  let w : Fin m × ZMod 4 → ℤ := fun d =>
    φ (d.1, d.2 - 1) * ψ d - φ d * ψ (d.1, d.2 - 1)
  have hw : ∑ d : Fin m × ZMod 4, (if endColour d then -w d else w d) = 0 :=
    sum_eq_zero_of_edge hc.edge_edge (fun d _ => mem_univ _) fun d _ => by
      have : w (edge d) = -w d := by
        simp only [w, apply_edge hc.edge_edge hφ, apply_edge hc.edge_edge hψ,
          apply_edge_sub_one hφ, apply_edge_sub_one hψ]
        ring
      simp only [hc.colour_edge, this]
      split_ifs <;> ring
  rw [← sub_eq_zero, ← sum_sub_distrib, ← mul_zero (2 : ℤ), ← hw, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h0 : (0 : ZMod 4) - 1 = 3 := by decide
  have h1 : (1 : ZMod 4) - 1 = 0 := by decide
  have h2 : (2 : ZMod 4) - 1 = 1 := by decide
  have h3 : (3 : ZMod 4) - 1 = 2 := by decide
  have c0 : endColour (p, (0 : ZMod 4)) = false := by rw [endColour]; rfl
  have c1 : endColour (p, (1 : ZMod 4)) = true := by rw [endColour]; rfl
  have c2 : endColour (p, (2 : ZMod 4)) = false := by rw [endColour]; rfl
  have c3 : endColour (p, (3 : ZMod 4)) = true := by rw [endColour]; rfl
  rw [sum_zmod_four, c0, c1, c2, c3]
  simp only [w, cornerSum, alternation, h0, h1, h2, h3, if_true, Bool.false_eq_true, if_false]
  ring

/-- The sum of the corners at the crossings of a set. -/
theorem sum_filter_fst_mem (f : Fin m × ZMod 4 → ℤ) (t : Finset (Fin m))
    {_ : DecidablePred fun d : Fin m × ZMod 4 => d.1 ∈ t} :
    ∑ d with d.1 ∈ t, f d = ∑ p, cornerSum f p * if p ∈ t then 1 else 0 := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_zmod_four, cornerSum]
  by_cases h : p ∈ t <;> simp [h]

/-- **The index sum is additive.** -/
theorem indexSum_add (hφ : HeegaardFloer.IsDomain edge P φ x y)
    (hψ : HeegaardFloer.IsDomain edge P ψ y z) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ z) (φ + ψ) =
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) φ +
        DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ y) (fun d => d.1 ∈ z) ψ := by
  classical
  have key := sum_cornerSum_mul_alternation_comm hc hφ.1 hψ.1
  simp only [alternation, hφ.2.2, hψ.2.2, mul_sub, sum_sub_distrib] at key
  simp only [DartMap.indexSum, sum_filter_fst_mem, sum_add_distrib, Pi.add_apply]
  linarith

/-- The index sum of the reverse domain. -/
theorem indexSum_neg :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ y) (fun d => d.1 ∈ x) (-φ) =
      -DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) φ := by
  simp only [DartMap.indexSum, Pi.neg_apply, sum_neg_distrib]
  ring

/-- The index sum of the domain zero. -/
theorem indexSum_zero (x : Finset (Fin m)) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ x) 0 = 0 := by
  simp [DartMap.indexSum]

/-! ### Periodic domains -/

variable {o : Fin m × ZMod 4 → ℤˣ} {f : Fin m × ZMod 4 → ℤ}

include hc in
/-- The oriented jump of a periodic domain is constant on every circle. -/
theorem exists_jump_eq (ho : BDC.IsEndOrientation edge o) (hf : HeegaardFloer.IsDomain edge P f ∅ ∅) :
    ∃ c : Bool → Fin g → ℤ, ∀ d, jump f d = o d * c (endColour d) (circ (d.1, endColour d)) := by
  classical
  set A : Fin m × ZMod 4 → ℤ := fun d => o d * jump f d with hA
  have htwo : ∀ d : Fin m × ZMod 4, A (d.1, d.2 + 2) = A d := by
    rintro ⟨p, j⟩
    have h := hf.2.2 p
    have e : jump f (p, j + 2) = -jump f (p, j) := by
      have : ∀ j : ZMod 4, (j = 0 ∧ j + 2 = 2 ∧ j - 1 = 3 ∧ j + 2 - 1 = 1) ∨
          (j = 1 ∧ j + 2 = 3 ∧ j - 1 = 0 ∧ j + 2 - 1 = 2) ∨
          (j = 2 ∧ j + 2 = 0 ∧ j - 1 = 1 ∧ j + 2 - 1 = 3) ∨
          (j = 3 ∧ j + 2 = 1 ∧ j - 1 = 2 ∧ j + 2 - 1 = 0) := by decide
      simp only [notMem_empty, if_false, sub_self] at h
      simp only [jump]
      rcases this j with ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ | ⟨rfl, a, b, c⟩ <;>
        rw [b, c, a] <;> omega
    simp only [hA, ho.neg_opposite p j, e, Units.val_neg]
    ring
  have hedge : ∀ d, A (edge d) = A d := fun d => by
    simp only [hA, ho.neg_edge, jump_edge hc.edge_edge hf.1, Units.val_neg]
    ring
  have hiter : ∀ (d : Fin m × ZMod 4) (k : ℕ),
      A ((codeMap hc).east^[k] d) = A d := fun d k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', codeMap_east, htwo, hedge, ih]
  let Q : Bool → Fin g → Prop := fun s i =>
    ∃ d, endColour d = s ∧ circ (d.1, s) = i
  refine ⟨fun s i => if h : Q s i then A h.choose else 0, fun d => ?_⟩
  have h : Q (endColour d) (circ (d.1, endColour d)) := ⟨d, rfl, rfl⟩
  obtain ⟨hs, hi⟩ := h.choose_spec
  obtain ⟨k, hk⟩ := hc.exists_iterate d h.choose.1 hi
  rw [show (fun e => ((edge e).1, (edge e).2 + 2)) = ⇑(codeMap hc).east from
    funext fun e => (codeMap_east hc e).symm] at hk
  have hcol := (circ_east_iterate hc d k).2
  have hval : A h.choose = A d := by
    obtain ⟨q, hq⟩ : ∃ q, q = (codeMap hc).east^[k] d := ⟨_, rfl⟩
    rw [← hiter d k, ← hq]
    rw [← hq] at hk hcol
    obtain ⟨j, hj⟩ : ∃ j, h.choose = (q.1, j) := ⟨h.choose.2, Prod.ext hk.symm rfl⟩
    rw [hj] at hs ⊢
    have : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
        j = i ∨ j = i + 2 := by decide
    rcases this q.2 j (hcol.trans hs.symm) with rfl | rfl
    exacts [rfl, htwo q]
  simp only [dif_pos h, hA] at hval ⊢
  rw [hval]
  rw [← mul_assoc, Int.units_coe_mul_self, one_mul]

include hc in
/-- The jumps along the upper circles are in the kernel of the crossing matrix. -/
theorem crossingMatrix_mulVec (ho : BDC.IsEndOrientation edge o)
    (hf : HeegaardFloer.IsDomain edge P f ∅ ∅) {c : Bool → Fin g → ℤ}
    (hj : ∀ d, jump f d = o d * c (endColour d) (circ (d.1, endColour d))) :
    (BDC.crossingMatrix circ (BDC.crossingSign o)).mulVec (c true) = 0 := by
  classical
  funext i
  set h : Fin m × ZMod 4 → ℤ := fun d =>
    (1 + (o d : ℤ)) * f d - (1 - (o d : ℤ)) * f (d.1, d.2 - 1) with hh
  have hzero : ∑ d with endColour d = false ∧ circ (d.1, false) = i, h d = 0 := by
    refine sum_eq_zero_of_edge hc.edge_edge (fun d hd => ?_) fun d _ => ?_
    · simp only [mem_filter, mem_univ, true_and] at hd ⊢
      refine ⟨(hc.colour_edge d).trans hd.1, ?_⟩
      have := hc.circ_edge d
      rw [hd.1] at this
      rw [this, hd.2]
    · simp only [hh, ho.neg_edge, apply_edge hc.edge_edge hf.1, apply_edge_sub_one hf.1, Units.val_neg]
      ring
  have hloc : ∀ p, h (p, 0) + h (p, 2) =
      -2 * (((o (p, 0) * o (p, 1) : ℤˣ) : ℤ) * c true (circ (p, true))) := fun p => by
    have e1 := hj (p, 1)
    have hb := hf.2.2 p
    have ho2 : o (p, 2) = -o (p, 0) := by
      rw [← show (0 : ZMod 4) + 2 = 2 from rfl]
      exact ho.neg_opposite p 0
    have hcol : endColour (p, (1 : ZMod 4)) = true := by rw [endColour]; rfl
    simp only [jump, hcol, show (1 : ZMod 4) - 1 = 0 from rfl] at e1
    simp only [notMem_empty, if_false, sub_self] at hb
    simp only [hh, ho2, Units.val_neg, Units.val_mul, show (0 : ZMod 4) - 1 = 3 from rfl,
      show (2 : ZMod 4) - 1 = 1 from rfl]
    linear_combination (-2 * (o (p, 0) : ℤ)) * e1 + ((o (p, 0) : ℤ) - 1) * hb
  have hrow : ∑ p with circ (p, false) = i, (h (p, 0) + h (p, 2)) = 0 := by
    rw [← hzero]
    simp only [sum_filter]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_zmod_four]
    by_cases hp : circ (p, false) = i <;>
      simp [hp, show endColour (p, (0 : ZMod 4)) = false by rw [endColour]; rfl,
        show endColour (p, (1 : ZMod 4)) = true by rw [endColour]; rfl,
        show endColour (p, (2 : ZMod 4)) = false by rw [endColour]; rfl,
        show endColour (p, (3 : ZMod 4)) = true by rw [endColour]; rfl]
  rw [sum_congr rfl fun p _ => hloc p, ← mul_sum, mul_eq_zero] at hrow
  have hi := hrow.resolve_left (by norm_num)
  rw [Pi.zero_apply, ← hi, ← sum_fiberwise _ fun p => circ (p, true), Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [BDC.crossingMatrix_apply, filter_filter, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.1 hp).2.2, BDC.crossingSign]

include hc in
/-- **No periodic domains.**  When the crossing matrix of the circles has non-zero determinant
and a function without jumps along one family vanishes, every periodic domain vanishes. -/
theorem eq_zero_of_det_crossingMatrix_ne_zero (ho : BDC.IsEndOrientation edge o)
    (hdet : (BDC.crossingMatrix circ (BDC.crossingSign o)).det ≠ 0)
    (hjump : ∀ (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
      (∀ d ∈ P, f d = 0) → (∀ d, endColour d = true → f (edge d) = f d) → f = 0)
    (hf : HeegaardFloer.IsDomain edge P f ∅ ∅) : f = 0 := by
  obtain ⟨c, hj⟩ := exists_jump_eq hc ho hf
  have hzero : c true = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet (crossingMatrix_mulVec hc ho hf hj)
  refine hjump f hf.1 hf.2.1 fun d hd => ?_
  have := hj d
  rw [hd, hzero, Pi.zero_apply, mul_zero, jump, sub_eq_zero] at this
  rw [apply_edge hc.edge_edge hf.1, this]

/-! ### The grading -/

include hc in
/-- **The grading of a code without periodic domains.**  A domain whose index sum is four times
`k` lowers it by `k`. -/
theorem exists_grading_index
    (hper : ∀ f, HeegaardFloer.IsDomain edge P f ∅ ∅ → f = 0) :
    ∃ gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ, ∀ x y φ,
      HeegaardFloer.IsDomain edge P φ x.1 y.1 → ∀ k : ℤ,
        DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x.1) (fun d => d.1 ∈ y.1) φ = 4 * k →
          gr y = gr x - k := by
  classical
  let r : Setoid {x : Finset (Fin m) // IsGenerator circ x} :=
    { r := fun x y => ∃ φ, HeegaardFloer.IsDomain edge P φ x.1 y.1
      iseqv := ⟨fun x => ⟨0, isDomain_zero _⟩, fun ⟨φ, h⟩ => ⟨-φ, isDomain_neg h⟩,
        fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ + ψ, isDomain_add h h'⟩⟩ }
  have hrep : ∀ x, ∃ φ, HeegaardFloer.IsDomain edge P φ (Quotient.mk r x).out.1 x.1 := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk r x))
  choose D hD using hrep
  refine ⟨fun x => -(DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ (Quotient.mk r x).out.1)
    (fun d => d.1 ∈ x.1) (D x) / 4), fun x y φ hφ k hk => ?_⟩
  have hxy : Quotient.mk r x = Quotient.mk r y := Quotient.sound ⟨φ, hφ⟩
  have hy := hD y
  dsimp only
  rw [← hxy] at hy ⊢
  rw [sub_eq_zero.1 (hper _ (isDomain_sub_empty hy (isDomain_add (hD x) hφ))),
    indexSum_add hc (hD x) hφ, hk, Int.add_mul_ediv_left _ _ (by norm_num : (4 : ℤ) ≠ 0)]
  ring

include hc in
/-- **Every empty bigon or square lowers the grading by one.** -/
theorem exists_grading (hnice : HasBigonSquareFaces edge P)
    (hper : ∀ f, HeegaardFloer.IsDomain edge P f ∅ ∅ → f = 0) :
    ∃ gr : {x : Finset (Fin m) // IsGenerator circ x} → ℤ,
      ∀ x y, (hatDifferential edge circ P) (Pi.single x 1) y ≠ 0 → gr y = gr x - 1 := by
  classical
  obtain ⟨gr, hgr⟩ := exists_grading_index hc hper
  refine ⟨gr, fun x y h => ?_⟩
  have hne : polygonCount edge P x.1 y.1 ≠ 0 := by
    intro h0
    apply h
    rw [hatDifferential, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    simp [h0]
  obtain ⟨F, hF⟩ := card_ne_zero.1 hne
  obtain ⟨-, hF⟩ := mem_filter.1 hF
  refine hgr x y (ind (F.biUnion id)) (by rcases hF with h | h <;> exact h.1) 1 ?_
  rw [indexSum_eq_four hc hnice (fun f hf _ d => congrFun (hper f hf) d) x.2 y.2 hF, mul_one]

end FloerAnalysis.CodeDarts
