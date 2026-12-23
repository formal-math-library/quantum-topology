/-
The cyclic order of the edges and gaps of a disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs

/-!
# The cyclic order of the edges of a disc

The gaps between the edges of a disc follow the angle.  Marks on the gaps that agree with the
edges next to them list a cycle in one of its two directions.

## Main results

* `SkeinStructure.Guts.exists_cyclic_order`
* `SkeinStructure.Guts.DiscSystem.exists_gap`
-/

open Set Topology Metric Real

noncomputable section

namespace SkeinStructure.Guts

open Fin.NatCast in
/-- Marks that agree with the gaps of a cycle list it in one of its two directions. -/
theorem exists_cyclic_order {k : ℕ} {T : Type*} (g : Fin k ≃ T) (N F : T → Fin k)
    (h : ∀ j, N (g j) = j ∧ F (g j) = finRotate k j ∨ N (g j) = finRotate k j ∧ F (g j) = j)
    (next : T → T) (hn : ∀ y, N (next y) = F y) :
    ∃ e : Fin k ≃ T, (∀ j, N (e j) = j) ∧
      ((∀ j, next (e j) = e (finRotate k j)) ∨ ∀ j, next (e (finRotate k j)) = e j) := by
  set fwd : Fin k → Prop := fun j => N (g j) = j ∧ F (g j) = finRotate k j with hfwd
  have hstep : ∀ j, fwd j → fwd (finRotate k j) := fun j hj => by
    obtain ⟨i, hi⟩ := g.surjective (next (g j))
    have hN : N (g i) = finRotate k j := by rw [hi, hn, hj.2]
    rcases h i with hc | hc
    · obtain rfl : i = finRotate k j := hc.1.symm.trans hN
      exact hc
    · obtain rfl : i = j := (finRotate k).injective (hc.1.symm.trans hN)
      rwa [← hN, hj.1]
  by_cases hex : ∃ j, fwd j
  · obtain ⟨j₀, hj₀⟩ := hex
    have hall : ∀ j, fwd j := by
      intro j
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, (Nat.sub_add_cancel j₀.pos).symm⟩
      have hit : ∀ a : ℕ, fwd (j₀ + (a : Fin (l + 1))) := fun a => by
        induction a with
        | zero => simpa using hj₀
        | succ a ih =>
          have := hstep _ ih
          rwa [finRotate_apply, add_assoc, ← Nat.cast_succ] at this
      simpa using hit (j - j₀).val
    refine ⟨g, fun j => (hall j).1, Or.inl fun j => ?_⟩
    obtain ⟨i, hi⟩ := g.surjective (next (g j))
    have hN : N (g i) = finRotate k j := by rw [hi, hn, (hall j).2]
    rw [← hi, ← hN, (hall i).1]
  · push Not at hex
    have hb : ∀ j, N (g j) = finRotate k j ∧ F (g j) = j := fun j =>
      (h j).resolve_left (hex j)
    refine ⟨(finRotate k).symm.trans g, fun j => ?_, Or.inr fun j => ?_⟩
    · rw [Equiv.trans_apply, (hb _).1, Equiv.apply_symm_apply]
    · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      obtain ⟨i, hi⟩ := g.surjective (next (g j))
      have hN : N (g i) = j := by rw [hi, hn, (hb j).2]
      rw [← hi, ← hN, (hb i).1, Equiv.symm_apply_apply]

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {i : Fin m}

/-- The two ends of a gap between neighbouring edges. -/
theorem rimPoint_mem_edgeArc (j : Fin (D.sides i)) :
    rimPoint (π * (2 * (j : ℕ) + 1) / D.sides i) ∈ D.edgeArc i j ∧
      rimPoint (π * (2 * (j : ℕ) + 2) / D.sides i) ∈ D.edgeArc i (finRotate _ j) := by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  refine ⟨⟨_, ⟨by gcongr; linarith, le_rfl⟩, rfl⟩, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, D.sides i = l + 1 := ⟨_, (Nat.sub_add_cancel j.pos).symm⟩
  have hrot : ((finRotate _ j : Fin (D.sides i)) : ℕ) = ((j : ℕ) + 1) % D.sides i := by
    revert j
    rw [hl]
    intro j
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    simp
  obtain ⟨q, hq⟩ : ∃ q : ℕ, ((((j : ℕ) + 1) % D.sides i : ℕ) : ℝ) + (D.sides i : ℝ) * q =
      (j : ℕ) + 1 :=
    ⟨((j : ℕ) + 1) / D.sides i, by exact_mod_cast Nat.mod_add_div ((j : ℕ) + 1) (D.sides i)⟩
  refine ⟨π * (2 * ((finRotate _ j : Fin (D.sides i)) : ℕ)) / D.sides i,
    ⟨le_rfl, by gcongr; linarith⟩, Subtype.ext (congrArg (fun c : Circle => (c : ℂ))
      (Circle.exp_eq_exp.2 ⟨-(q : ℤ), ?_⟩) :)⟩
  rw [hrot]
  push_cast
  field_simp
  linear_combination hq

/-- The two ends of two gaps are different points. -/
theorem rimPoint_gap_ne (j j' : Fin (D.sides i)) :
    rimPoint (π * (2 * (j : ℕ) + 1) / D.sides i) ≠ rimPoint (π * (2 * (j' : ℕ) + 2) / D.sides i) :=
  fun e => by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Subtype.ext (Subtype.ext_iff.1 e :))
  have h : ((2 * ((j : ℕ) : ℤ) + 1 : ℤ) : ℝ) =
      ((2 * ((j' : ℕ) : ℤ) + 2 + 2 * l * (D.sides i : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp at hl
    linarith
  have h' := Int.cast_inj.1 h
  have h'' : 2 * ((j : ℕ) : ℤ) + 1 = 2 * (((j' : ℕ) : ℤ) + 1 + l * (D.sides i : ℤ)) := by linarith
  omega

/-- The inside of a gap is off the edges. -/
theorem rimPoint_notMem_edges {j : Fin (D.sides i)} {θ : ℝ}
    (hθ : θ ∈ Ioo (π * (2 * (j : ℕ) + 1) / D.sides i) (π * (2 * (j : ℕ) + 2) / D.sides i)) :
    rimPoint θ ∉ D.edges i := by
  rintro ⟨-, him⟩
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  obtain ⟨h0, h1⟩ := hθ
  rw [div_lt_iff₀ hk] at h0
  rw [lt_div_iff₀ hk] at h1
  have e : ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ D.sides i =
      Circle.exp (θ * D.sides i - (j : ℕ) * (2 * π) - 2 * π) := by
    simp only [rimPoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul,
      Circle.exp_eq_exp.2 ⟨((j : ℕ) : ℤ) + 1, ?_⟩]
    push_cast
    ring
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).not_ge him

/-- A point of the rim off the edges is in a gap. -/
theorem exists_gap {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (he : z ∉ D.edges i) :
    ∃ j : Fin (D.sides i), ∃ θ ∈ Ioo (π * (2 * (j : ℕ) + 1) / D.sides i)
      (π * (2 * (j : ℕ) + 2) / D.sides i), rimPoint θ = z := by
  have hk0 : D.sides i ≠ 0 := fun h0 => he ⟨hz, by simp [h0]⟩
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hz⟩
  set θ := toIcoMod two_pi_pos 0 t with hθ
  have hzθ : rimPoint θ = z := by
    refine Subtype.ext ?_
    show ((Circle.exp θ : Circle) : ℂ) = z
    rw [show Circle.exp θ = Circle.exp t from Circle.exp_eq_exp.2
      ⟨-toIcoDiv two_pi_pos 0 t, by
        rw [hθ, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩, ht]
  obtain ⟨h0, h2⟩ := toIcoMod_mem_Ico two_pi_pos 0 t
  rw [zero_add, ← hθ] at h2
  rw [← hθ] at h0
  set x : ℝ := θ * D.sides i / (2 * π) with hx
  have hx0 : 0 ≤ x := by positivity
  have hjk : ⌊x⌋₊ < D.sides i := (Nat.floor_lt hx0).2 (by
    rw [hx, div_lt_iff₀ two_pi_pos]
    nlinarith)
  set j : Fin (D.sides i) := ⟨⌊x⌋₊, hjk⟩
  have h3 : ((j : ℕ) : ℝ) * (2 * π) ≤ θ * D.sides i :=
    (le_div_iff₀ two_pi_pos).1 (Nat.floor_le hx0)
  have h4 : θ * D.sides i < (((j : ℕ) : ℝ) + 1) * (2 * π) :=
    (div_lt_iff₀ two_pi_pos).1 (Nat.lt_floor_add_one x)
  refine ⟨j, θ, ⟨lt_of_not_ge fun h => he ?_, ?_⟩, hzθ⟩
  · refine edgeArc_subset_edges i j ⟨θ, ⟨?_, h⟩, hzθ⟩
    rw [div_le_iff₀ hk]
    linarith
  · rw [lt_div_iff₀ hk]
    linarith

/-- The ends of a gap are limits of its inside. -/
theorem mem_closure_gap (j : Fin (D.sides i)) :
    rimPoint (π * (2 * (j : ℕ) + 1) / D.sides i) ∈ closure (rimPoint ''
        Ioo (π * (2 * (j : ℕ) + 1) / D.sides i) (π * (2 * (j : ℕ) + 2) / D.sides i)) ∧
      rimPoint (π * (2 * (j : ℕ) + 2) / D.sides i) ∈ closure (rimPoint ''
        Ioo (π * (2 * (j : ℕ) + 1) / D.sides i) (π * (2 * (j : ℕ) + 2) / D.sides i)) := by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hlt : π * (2 * (j : ℕ) + 1) / D.sides i < π * (2 * (j : ℕ) + 2) / D.sides i := by
    gcongr
    linarith
  constructor <;> refine image_closure_subset_closure_image continuous_rimPoint
    (mem_image_of_mem _ ?_) <;> rw [closure_Ioo hlt.ne]
  exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]

end DiscSystem

end SkeinStructure.Guts

end
