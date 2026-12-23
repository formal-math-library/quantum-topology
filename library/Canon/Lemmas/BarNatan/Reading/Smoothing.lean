/-
The smoothing that describes a curve in the disc.
-/
import Canon.Lemmas.BarNatan.Reading.Basic
import Canon.Lemmas.Topology.DiscInterlaced

/-!
# The smoothing that describes a curve in the disc

A curve in the disc whose ends are the points `b i` of the circle, numbered counterclockwise, joins
these points in pairs by arcs that do not cross, and its other components are closed loops.

## Main definition and result

* `BarNatan.Reading.IsCurve.smoothing`: the smoothing that a curve in the disc is.
* `BarNatan.Reading.IsCurve.isReading_smoothing`: it describes the curve.
-/

open Set Metric Topology Function FurtherNotions
open scoped ComplexConjugate

noncomputable section

namespace BarNatan.Reading

/-- Three points in counterclockwise order on the circle make a positive angle. -/
theorem im_conj_sub_mul_sub_pos {α β γ : ℝ} (h₁ : α < β) (h₂ : β < γ)
    (h₃ : γ < α + 2 * Real.pi) :
    0 < (conj (Complex.exp (β * Complex.I) - Complex.exp (α * Complex.I)) *
      (Complex.exp (γ * Complex.I) - Complex.exp (α * Complex.I))).im := by
  have h : (conj (Complex.exp (β * Complex.I) - Complex.exp (α * Complex.I)) *
      (Complex.exp (γ * Complex.I) - Complex.exp (α * Complex.I))).im =
      Real.sin (γ - β) + Real.sin (β - α) - Real.sin (γ - α) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
    ring
  obtain ⟨u, hu⟩ : ∃ u, β - α = 2 * u := ⟨(β - α) / 2, by ring⟩
  obtain ⟨v, hv⟩ : ∃ v, γ - β = 2 * v := ⟨(γ - β) / 2, by ring⟩
  have hs : ∀ x, 0 < x → x < Real.pi → 0 < Real.sin x := fun x => Real.sin_pos_of_pos_of_lt_pi
  have key : Real.sin (2 * v) + Real.sin (2 * u) - Real.sin (2 * (u + v)) =
      4 * (Real.sin u * Real.sin v * Real.sin (u + v)) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination (-2 * Real.sin v * Real.cos v) * Real.sin_sq_add_cos_sq u -
      2 * Real.sin u * Real.cos u * Real.sin_sq_add_cos_sq v
  rw [h, hu, hv, show γ - α = 2 * (u + v) by linarith, key]
  have := hs u (by linarith) (by linarith)
  have := hs v (by linarith) (by linarith)
  have := hs (u + v) (by linarith) (by linarith)
  positivity

variable {k : ℕ} {b : Fin k → ℂ} {S : Set ℂ} (hS : IsCurve b S)

namespace IsCurve

include hS in
/-- Every boundary point is joined to exactly one other boundary point. -/
theorem existsUnique_ne_mem_component (i : Fin k) :
    ∃! j, j ≠ i ∧ b j ∈ connectedComponentIn S (b i) := by
  have hi : b i ∈ connectedComponentIn S (b i) ∩ sphere 0 1 :=
    ⟨mem_connectedComponentIn (hS.mem i).1, mem_sphere_zero_iff_norm.2 (hS.mem i).2⟩
  obtain ⟨p, q, hpq, h⟩ := hS.exists_ends _ ⟨b i, (hS.mem i).1, rfl⟩
    (not_disjoint_iff.2 ⟨b i, hi.1, hi.2⟩)
  have key : ∀ p q, p ≠ q → connectedComponentIn S (b i) ∩ sphere 0 1 = {p, q} → b i = p →
      ∃! j, j ≠ i ∧ b j ∈ connectedComponentIn S (b i) := by
    rintro p q hpq h rfl
    have hq : q ∈ connectedComponentIn S (b i) ∩ sphere 0 1 := h ▸ Or.inr rfl
    obtain ⟨j, rfl⟩ : q ∈ range b := hS.inter_sphere ▸ ⟨connectedComponentIn_subset _ _ hq.1, hq.2⟩
    refine ⟨j, ⟨fun hji => hpq (congrArg b hji.symm), hq.1⟩, fun m hm => hS.injective ?_⟩
    have h1 : b m ∈ ({b i, b j} : Set ℂ) :=
      h ▸ ⟨hm.2, mem_sphere_zero_iff_norm.2 (hS.mem m).2⟩
    exact h1.resolve_left fun h' => hm.1 (hS.injective h')
  rcases h ▸ hi with h' | h'
  · exact key p q hpq h h'
  · exact key q p hpq.symm (h.trans (pair_comm p q)) h'

/-- The other end of the arc at a boundary point. -/
def otherEnd (i : Fin k) : Fin k :=
  (hS.existsUnique_ne_mem_component i).choose

/-- The other end of an arc is another point. -/
theorem otherEnd_ne (i : Fin k) : hS.otherEnd i ≠ i :=
  (hS.existsUnique_ne_mem_component i).choose_spec.1.1

theorem otherEnd_mem (i : Fin k) : b (hS.otherEnd i) ∈ connectedComponentIn S (b i) :=
  (hS.existsUnique_ne_mem_component i).choose_spec.1.2

theorem eq_or_eq_otherEnd {i j : Fin k} (h : b j ∈ connectedComponentIn S (b i)) :
    j = i ∨ j = hS.otherEnd i :=
  or_iff_not_imp_left.2 fun hji =>
    (hS.existsUnique_ne_mem_component i).choose_spec.2 j ⟨hji, h⟩

/-- The other end of the other end is the point itself. -/
theorem otherEnd_otherEnd (i : Fin k) : hS.otherEnd (hS.otherEnd i) = i := by
  have h : b i ∈ connectedComponentIn S (b (hS.otherEnd i)) := by
    rw [← connectedComponentIn_eq (hS.otherEnd_mem i)]
    exact mem_connectedComponentIn (hS.mem i).1
  exact ((hS.eq_or_eq_otherEnd h).resolve_left (hS.otherEnd_ne i).symm).symm

variable {θ : Fin k → ℝ} (hθ : StrictMono θ) (hθ' : ∀ i j, θ j < θ i + 2 * Real.pi)
  (hb : ∀ i, b i = Complex.exp (θ i * Complex.I))
include hθ hθ' hb

/-- The arcs of a curve do not cross. -/
theorem otherEnd_lt {i j : Fin k} (hij : i < j) (hj : j < hS.otherEnd i) :
    hS.otherEnd j < hS.otherEnd i := by
  by_contra! hle
  have hlt : hS.otherEnd i < hS.otherEnd j := hle.lt_of_ne fun h => hij.ne
    (by rw [← hS.otherEnd_otherEnd i, h, hS.otherEnd_otherEnd])
  have hpos : ∀ {i j m : Fin k}, i < j → j < m → 0 < (conj (b j - b i) * (b m - b i)).im :=
    fun {i j m} h h' => by
      rw [hb i, hb j, hb m]
      exact im_conj_sub_mul_sub_pos (hθ h) (hθ h') (hθ' i m)
  have hjoin : ∀ i, JoinedIn (connectedComponentIn S (b i)) (b i) (b (hS.otherEnd i)) := fun i =>
    (hS.isPathConnected _ ⟨b i, (hS.mem i).1, rfl⟩).joinedIn _
      (mem_connectedComponentIn (hS.mem i).1) _ (hS.otherEnd_mem i)
  obtain ⟨γ, hγ⟩ := hjoin i
  obtain ⟨δ, hδ⟩ := hjoin j
  have hS1 : ∀ x ∈ S, ‖x‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.1 (hS.subset hx)
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_interlaced_closedBall γ.continuous δ.continuous
    (fun t => hS1 _ (connectedComponentIn_subset _ _ (hγ t)))
    (fun t => hS1 _ (connectedComponentIn_subset _ _ (hδ t)))
    (by rw [γ.source]; exact (hS.mem i).2) (by rw [γ.target]; exact (hS.mem _).2)
    (by rw [δ.source]; exact (hS.mem j).2) (by rw [δ.target]; exact (hS.mem _).2)
    (by
      have h := hpos hij hj
      rw [γ.source, γ.target, δ.source]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
      linarith)
    (by
      rw [γ.source, γ.target, δ.target]
      exact hpos (hij.trans hj) hlt)
  have h := connectedComponentIn_eq (hγ s)
  rw [hst, ← connectedComponentIn_eq (hδ t)] at h
  rcases hS.eq_or_eq_otherEnd (h ▸ mem_connectedComponentIn (hS.mem j).1) with h' | h'
  · exact hij.ne' h'
  · exact hj.ne h'

/-- **The smoothing that a curve in the disc is**: the boundary points are joined as by the arcs of
the curve, and the loops are its components off the circle. -/
def smoothing : BarNatan.Smoothing k where
  pair := hS.otherEnd
  pair_pair := hS.otherEnd_otherEnd
  pair_ne := hS.otherEnd_ne
  noncrossing _ _ := hS.otherEnd_lt hθ hθ' hb
  Loop := {K // K ∈ pieces S ∧ Disjoint K (sphere 0 1)}
  fintypeLoop :=
    have := hS.locallyConnectedSpace
    ((finite_pieces hS.isCompact).subset fun _ h => h.1).fintype
  decEqLoop := Classical.decEq _

/-- **The smoothing describes the curve.** -/
theorem isReading_smoothing : IsReading b S (hS.smoothing hθ hθ' hb) Subtype.val where
  toIsCurve := hS
  pair_mem := hS.otherEnd_mem
  injective_loop := Subtype.val_injective
  range_loop := Subtype.range_val

end IsCurve

end BarNatan.Reading

end
