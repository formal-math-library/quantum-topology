/-
The places off a drawn link and graph.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BandSegments
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Off a drawn link and graph

A point over a page that is on no drawn strand and, near the angle `0`, off the band of the
coupons gives a point of the manifold off the graph.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.drawnFree`: these points, and `drawnShift`, a shift by full turns.
* `FieldTheoryResults.SurgeryHQFT.freePlace`: their map to the complement of the graph.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_of_mem_support`: the graph in the drawing.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open Complex (I)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- The points over pages on no drawn strand and off the band of the slots `a, …, b - 1` near
the angle `0`. -/
def drawnFree (w : List (Fin (n - 1) × Bool)) (a b : ℕ) : Set (ℂ × ℝ) :=
  {v | v.1.re ≤ n ∧ (∀ i, v.1 ≠ drawnPoint w i v.2) ∧
    (Real.cos v.2 < √2 / 2 ∨ v.1.im ≠ 0 ∨ v.1.re < (a : ℝ) - 3 / 8 ∨ (b : ℝ) - 5 / 8 < v.1.re)}

variable {w : List (Fin (n - 1) × Bool)} {a b : ℕ}

/-- Points above or below the slots are free where the strands stand. -/
theorem mem_drawnFree_of_im_ne {v : ℂ × ℝ} (hre : v.1.re ≤ n) (him : v.1.im ≠ 0)
    (hθ : 0 ≤ Real.cos v.2) : v ∈ drawnFree w a b :=
  ⟨hre, fun i e => by
    obtain ⟨l, hl⟩ := exists_drawnPoint_eq_natCast w i hθ
    exact him (by rw [e, hl, Complex.natCast_im]), Or.inr (Or.inl him)⟩

/-- Points near a drawn strand are free, but for the band. -/
theorem add_mem_drawnFree {k : Fin n} {o : ℂ} {θ : ℝ} (ho : o ≠ 0) (ho' : ‖o‖ < 1)
    (h : Real.cos θ < √2 / 2 ∨ o.im ≠ 0 ∨ (drawnPoint w k θ).re + ‖o‖ < (a : ℝ) - 3 / 8 ∨
      (b : ℝ) - 5 / 8 < (drawnPoint w k θ).re - ‖o‖) :
    (drawnPoint w k θ + o, θ) ∈ drawnFree w a b := by
  have hre := abs_le.1 (Complex.abs_re_le_norm o)
  refine ⟨?_, fun i => add_ne_drawnPoint w ho ho' k i θ, ?_⟩
  · simp only [Complex.add_re]
    linarith [(Exact.drawnPoint_re_mem w k θ).2, hre.2]
  rcases h with h | h | h | h
  · exact Or.inl h
  · rcases lt_or_ge (Real.cos θ) (√2 / 2) with hc | hc
    · exact Or.inl hc
    · obtain ⟨l, hl⟩ := exists_drawnPoint_eq_natCast w k (θ := θ)
        (le_trans (by positivity) hc)
      exact Or.inr (Or.inl (by simpa [hl] using h))
  · exact Or.inr (Or.inr (Or.inl (by simp only [Complex.add_re]; linarith [hre.2])))
  · exact Or.inr (Or.inr (Or.inr (by simp only [Complex.add_re]; linarith [hre.1])))

variable (w a b)

/-- The shift by full turns. -/
def drawnShift (j : ℤ) : C(drawnFree w a b, drawnFree w a b) :=
  ⟨fun v => ⟨((v : ℂ × ℝ).1, (v : ℂ × ℝ).2 + j * (2 * Real.pi)),
    v.2.1, fun i => by rw [Exact.drawnPoint_add_int_mul]; exact v.2.2.1 _,
    by simpa only [Real.cos_add_int_mul_two_pi] using v.2.2.2⟩, by fun_prop⟩

/-! ### The drawing of a graph -/

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

variable (Q : GraphBraid P)

/-- The slot of an arc is in the band. -/
theorem slot_mem_band (a : P.graph.Arc) :
    Q.first ≤ (Q.slot a : ℕ) ∧ (Q.slot a : ℕ) < Q.first + P.ports := by
  have := portStart_add_size_le P a.1
  rw [Q.slot_eq]
  omega

/-- The slots of the band are those at which arcs start. -/
theorem exists_slot_eq {i : Fin Q.slots} (h : Q.first ≤ (i : ℕ))
    (h' : (i : ℕ) < Q.first + P.ports) : ∃ a, Q.slot a = i := by
  obtain ⟨a, ha⟩ := exists_port P (i := (i : ℕ) - Q.first) (by omega)
  exact ⟨a, Fin.ext (by rw [Q.slot_eq]; omega)⟩

/-- The points of the complement of the link go injectively to the manifold. -/
theorem surgery_injOn : InjOn Q.surgery (Q.link.toSphere.complement : Set _) := by
  obtain ⟨-, -, h, r, s, hemb, -⟩ := Q.isSurgeryMap
  exact fun y hy y' hy' e => congrArg Subtype.val
    (hemb.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨y', hy'⟩) e)

variable (hQ : Q.IsExact)

include hQ in
/-- **The graph in the drawing**: middle lines on drawn strands, coupons in the band. -/
theorem exists_of_mem_support {z : P.bare.W} (hz : z ∈ P.graph.support) :
    ∃ (p : ℂ) (θ : ℝ), Knot.stereoInv (spacePoint Q.slots p θ) ∈ Q.link.toSphere.complement ∧
      z = Q.surgery (Knot.stereoInv (spacePoint Q.slots p θ)) ∧ p.re < Q.slots ∧ -1 ≤ p.re ∧
      |p.im| ≤ 1 / 2 ∧
      ((∃ i, p = drawnPoint Q.word i θ) ∨ (p.im = 0 ∧ (Q.first : ℝ) - 3 / 8 ≤ p.re ∧
        p.re ≤ (Q.first + P.ports : ℕ) - 5 / 8 ∧ √2 / 2 ≤ Real.cos θ)) := by
  have hmem : ∀ y, (∀ i t, Q.link i t ≠ y) →
      Knot.stereoInv y ∈ Q.link.toSphere.complement := fun y hy => by
    rw [Knot.Link.mem_complement]
    exact fun i t e => hy i t (Knot.stereoInv_injective e)
  rcases hz with hz | hz <;> simp only [mem_iUnion, mem_image] at hz
  · obtain ⟨c, ⟨s, t, ζ⟩, ⟨hs, ht, rfl : ζ = 0⟩, rfl⟩ := hz
    have hbox : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    obtain ⟨hL, e⟩ := (Q.coupon_eq c).self_of_nhdsSet _ hbox
    set p : ℝ := ((Q.first + P.portStart c : ℕ) : ℝ) - 3 / 8 + s * ((P.graph.size c : ℝ) - 1 / 4)
      with hp
    have ed : drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) (s, t, 0) =
        spacePoint Q.slots (p : ℂ) (Real.pi / 4 * (1 - 2 * t)) := by
      simp [drawnCoupon, hp]
    rw [ed] at hL e
    have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
    have h2 : ((Q.first + P.portStart c + P.graph.size c : ℕ) : ℝ) ≤ (Q.first + P.ports : ℕ) := by
      exact_mod_cast (show Q.first + P.portStart c + P.graph.size c ≤ Q.first + P.ports by
        linarith [portStart_add_size_le P c])
    have h3 : ((Q.first + P.ports : ℕ) : ℝ) ≤ Q.slots := by exact_mod_cast Q.first_add_ports
    have h4 : (Q.first : ℝ) ≤ ((Q.first + P.portStart c : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h5 := mul_le_mul_of_nonneg_right hs.2 (show (0 : ℝ) ≤ P.graph.size c - 1 / 4 by linarith)
    have h6 := mul_nonneg hs.1 (show (0 : ℝ) ≤ P.graph.size c - 1 / 4 by linarith)
    rw [Nat.cast_add (m := Q.first + P.portStart c)] at h2
    refine ⟨p, _, hmem _ hL, e, ?_, ?_, by simp, Or.inr ⟨by simp, ?_, ?_, ?_⟩⟩
    · simp only [Complex.ofReal_re, hp]
      linarith
    · simp only [Complex.ofReal_re, hp]
      linarith [(Q.first.cast_nonneg : (0 : ℝ) ≤ Q.first)]
    · simp only [Complex.ofReal_re, hp]
      linarith
    · simp only [Complex.ofReal_re, hp]
      linarith
    · rw [← Real.cos_pi_div_four, ← Real.cos_abs (Real.pi / 4 * (1 - 2 * t))]
      have hle : |Real.pi / 4 * (1 - 2 * t)| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle
  · obtain ⟨a, ⟨s, t, ζ⟩, ⟨rfl : s = 1 / 2, ht, rfl : ζ = 0⟩, rfl⟩ := hz
    have hbox : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    obtain ⟨hL, e⟩ := (Q.arc_eq a).self_of_nhdsSet _ hbox
    have ed : drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, t, 0) =
        spacePoint Q.slots (drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - t)))
          (drawnAngle (Q.turns a) (1 - t)) := by
      simp [drawnArc]
    rw [hQ.2 a _ hbox, ed] at hL e
    refine ⟨_, _, hmem _ hL, e, ?_, ?_, abs_im_drawnPoint_le _ _ _, Or.inl ⟨_, rfl⟩⟩
    · linarith [(Exact.drawnPoint_re_mem Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - t))).2]
    · linarith [(Exact.drawnPoint_re_mem Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - t))).1]

/-- The link is on no free point. -/
theorem stereoInv_free_mem {p : ℂ} {θ : ℝ}
    (h : (p, θ) ∈ drawnFree Q.word Q.first (Q.first + P.ports)) :
    Knot.stereoInv (spacePoint Q.slots p θ) ∈ Q.link.toSphere.complement := by
  rw [Knot.Link.mem_complement]
  intro i t e
  have hi : spacePoint Q.slots p θ = drawnLoop Q.word (Q.componentSlot i) t :=
    (Knot.stereoInv_injective e).symm.trans (Q.link_eq i t)
  obtain ⟨h₁, j, hj⟩ := eq_of_spacePoint_eq h.1
    (by linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot i)
      (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot i) * t)).2]) hi
  refine h.2.1 ((strandPerm Q.word ^ (-j)) (Q.componentSlot i)) ?_
  rw [h₁, hj, ← Exact.drawnPoint_add_int_mul]
  congr 1
  push_cast
  ring

include hQ in
/-- **Free points are off the graph.** -/
theorem surgery_free_notMem {p : ℂ} {θ : ℝ}
    (h : (p, θ) ∈ drawnFree Q.word Q.first (Q.first + P.ports)) :
    Q.surgery (Knot.stereoInv (spacePoint Q.slots p θ)) ∈ P.graph.supportᶜ := fun hs => by
  obtain ⟨q, θ', hmem, e, hq, -, -, hor⟩ := Q.exists_of_mem_support hQ hs
  have e' := Knot.stereoInv_injective (Q.surgery_injOn (Q.stereoInv_free_mem h) hmem e)
  obtain ⟨hpq, j, hj⟩ := eq_of_spacePoint_eq h.1 hq e'
  obtain rfl : p = q := hpq
  rcases hor with ⟨i, hi⟩ | ⟨him, h₁, h₂, hcos⟩
  · refine h.2.1 ((strandPerm Q.word ^ (-j)) i) ?_
    show p = drawnPoint Q.word _ θ
    rw [hi, hj, ← Exact.drawnPoint_add_int_mul]
    congr 1
    push_cast
    ring
  · rcases h.2.2 with hc | hc | hc | hc
    · simp only [hj, Real.cos_add_int_mul_two_pi] at hc
      linarith
    · exact hc him
    · simp only at hc
      linarith
    · simp only at hc
      linarith

/-- The map of the free points to the complement of the graph. -/
def freePlace : C(drawnFree Q.word Q.first (Q.first + P.ports), ↥P.graph.supportᶜ) :=
  ⟨fun v => ⟨Q.surgery (Knot.stereoInv (spacePoint Q.slots (v : ℂ × ℝ).1 (v : ℂ × ℝ).2)),
      Q.surgery_free_notMem hQ v.2⟩, by
    obtain ⟨-, -, h, r, s, hemb, -⟩ := Q.isSurgeryMap
    refine Continuous.subtype_mk ?_ _
    have hsp : Continuous fun v : ℂ × ℝ => spacePoint Q.slots v.1 v.2 :=
      ((contDiff_cyl ((contDiff_pagePos Q.slots).comp contDiff_fst) contDiff_snd).continuous)
    exact hemb.continuous.comp (f := fun v : drawnFree Q.word Q.first (Q.first + P.ports) =>
      (⟨_, Q.stereoInv_free_mem v.2⟩ : Q.link.toSphere.complement))
      ((Knot.isOpenEmbedding_stereoInv.continuous.comp
        (hsp.comp continuous_subtype_val)).subtype_mk _)⟩

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
