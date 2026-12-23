/-
The combinatorial type of a smooth curve in the disc.
-/
import Canon.BarNatan.Cobordism
import Canon.Lemmas.BarNatan.Underlying.Curve
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.Topology.DiscInterlaced

/-!
# The arcs and the loops of a curve in the disc

A smooth curve in the disc with boundary `b 0, …, b (k - 1)`, points of the circle in
counterclockwise order, joins these points in pairs by arcs that do not cross, and its other
components are closed loops.  This is its smoothing in the sense of `BarNatan.Smoothing k`.

## Main definitions and results

* `BarNatan.Underlying.smoothing hb hS`: the smoothing of the curve `S`.
* `BarNatan.Underlying.mem_component_iff`: two boundary points are on one component of the curve
  exactly if they are equal or the two ends of one arc.
-/

open Set Metric Topology Function FurtherNotions
open scoped ComplexConjugate

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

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

variable {k : ℕ} {b : Fin k → ℂ} {B S K : Set ℂ}

/-! ### The components of a smoothing -/

/-- A smoothing is locally connected. -/
theorem locallyConnectedSpace_of_isSmoothing (hS : IsSmoothing B S) : LocallyConnectedSpace S :=
  locallyConnectedSpace_of_isNeatCurve hS.2.2.2.1 hS.2.1.isClosed hS.2.2.1

/-- The components of a smoothing are compact connected smooth curves. -/
theorem isNeatCurve_of_mem_pieces (hS : IsSmoothing B S) (hK : K ∈ pieces S) :
    IsNeatCurve K ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ closedBall 0 1 ∧
      (K ∩ sphere 0 1).Finite := by
  have := locallyConnectedSpace_of_isSmoothing hS
  have hsub := subset_of_mem_pieces hK
  refine ⟨isNeatCurve_of_isClosed_sdiff hS.2.2.2.1 hsub
      (isClosed_sdiff_of_mem_pieces hS.2.1.isClosed hK),
    hS.2.1.of_isClosed_subset (isClosed_of_mem_pieces hS.2.1.isClosed hK) hsub, ?_,
    hsub.trans hS.2.2.1, hS.1.subset (hS.2.2.2.2 ▸ inter_subset_inter_left _ hsub)⟩
  obtain ⟨x, hx, rfl⟩ := hK
  exact isConnected_connectedComponentIn_iff.2 hx

/-- The boundary points lie on the smoothing and on the circle. -/
theorem mem_of_isSmoothing (hS : IsSmoothing (range b) S) (i : Fin k) : b i ∈ S ∧ ‖b i‖ = 1 := by
  have h : b i ∈ S ∩ sphere 0 1 := hS.2.2.2.2 ▸ mem_range_self i
  exact ⟨h.1, mem_sphere_zero_iff_norm.1 h.2⟩

/-- Every boundary point is joined to exactly one other boundary point. -/
theorem existsUnique_ne_mem_component (hb : Injective b) (hS : IsSmoothing (range b) S)
    (i : Fin k) : ∃! j, j ≠ i ∧ b j ∈ connectedComponentIn S (b i) := by
  obtain ⟨hi, hi1⟩ := mem_of_isSmoothing hS i
  obtain ⟨hn, hc, hK, hsub, hf⟩ := isNeatCurve_of_mem_pieces hS ⟨b i, hi, rfl⟩
  have hiK : b i ∈ connectedComponentIn S (b i) ∩ sphere 0 1 :=
    ⟨mem_connectedComponentIn hi, mem_sphere_zero_iff_norm.2 hi1⟩
  obtain ⟨⟨p, q, hpq, h⟩, -⟩ := exists_ends hn hc hK hsub hf ⟨_, hiK⟩
  have key : ∀ p q, p ≠ q → connectedComponentIn S (b i) ∩ sphere 0 1 = {p, q} → b i = p →
      ∃! j, j ≠ i ∧ b j ∈ connectedComponentIn S (b i) := by
    rintro p q hpq h rfl
    have hq : q ∈ connectedComponentIn S (b i) ∩ sphere 0 1 := h ▸ Or.inr rfl
    obtain ⟨j, rfl⟩ : q ∈ range b := hS.2.2.2.2 ▸ ⟨connectedComponentIn_subset _ _ hq.1, hq.2⟩
    refine ⟨j, ⟨fun hji => hpq (congrArg b hji.symm), hq.1⟩, fun l hl => hb ?_⟩
    have h1 : b l ∈ ({b i, b j} : Set ℂ) :=
      h ▸ ⟨hl.2, mem_sphere_zero_iff_norm.2 (mem_of_isSmoothing hS l).2⟩
    exact h1.resolve_left fun h' => hl.1 (hb h')
  rcases h ▸ hiK with h' | h'
  · exact key p q hpq h h'
  · exact key q p hpq.symm (h.trans (pair_comm p q)) h'

/-- The other end of the arc at a boundary point. -/
def otherEnd (hb : Injective b) (hS : IsSmoothing (range b) S) (i : Fin k) : Fin k :=
  (existsUnique_ne_mem_component hb hS i).choose

/-- The other end of an arc is another point. -/
theorem otherEnd_ne (hb : Injective b) (hS : IsSmoothing (range b) S) (i : Fin k) :
    otherEnd hb hS i ≠ i :=
  (existsUnique_ne_mem_component hb hS i).choose_spec.1.1

/-- **Two boundary points on one component** are equal or the two ends of one arc. -/
theorem mem_component_iff (hb : Injective b) (hS : IsSmoothing (range b) S) {i j : Fin k} :
    b j ∈ connectedComponentIn S (b i) ↔ j = i ∨ j = otherEnd hb hS i := by
  have h := (existsUnique_ne_mem_component hb hS i).choose_spec
  refine ⟨fun hj => or_iff_not_imp_left.2 fun hji => h.2 j ⟨hji, hj⟩, ?_⟩
  rintro (rfl | rfl)
  · exact mem_connectedComponentIn (mem_of_isSmoothing hS j).1
  · exact h.1.2

/-- The ends of an arc are on one component. -/
theorem component_otherEnd (hb : Injective b) (hS : IsSmoothing (range b) S) (i : Fin k) :
    connectedComponentIn S (b (otherEnd hb hS i)) = connectedComponentIn S (b i) :=
  (connectedComponentIn_eq ((mem_component_iff hb hS).2 (Or.inr rfl))).symm

/-- The other end of the other end is the point itself. -/
theorem otherEnd_otherEnd (hb : Injective b) (hS : IsSmoothing (range b) S) (i : Fin k) :
    otherEnd hb hS (otherEnd hb hS i) = i :=
  (((mem_component_iff hb hS).1 (by
    rw [component_otherEnd]
    exact mem_connectedComponentIn (mem_of_isSmoothing hS i).1)).resolve_left
      (otherEnd_ne hb hS i).symm).symm

/-- The ends of an arc are joined by a path on the arc. -/
theorem joinedIn_otherEnd (hb : Injective b) (hS : IsSmoothing (range b) S) (i : Fin k) :
    JoinedIn (connectedComponentIn S (b i)) (b i) (b (otherEnd hb hS i)) := by
  obtain ⟨hi, hi1⟩ := mem_of_isSmoothing hS i
  obtain ⟨hn, hc, hK, hsub, hf⟩ := isNeatCurve_of_mem_pieces hS ⟨b i, hi, rfl⟩
  have := (exists_ends hn hc hK hsub hf
    ⟨_, mem_connectedComponentIn hi, mem_sphere_zero_iff_norm.2 hi1⟩).2
  exact (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn _
    (mem_connectedComponentIn hi) _ ((mem_component_iff hb hS).2 (Or.inr rfl))

/-- Points with different arguments are different. -/
theorem injective_of_strictMono_arg (hb : StrictMono fun i => (b i).arg) : Injective b :=
  fun _ _ h => hb.injective (congrArg Complex.arg h)

/-- The arcs of a smoothing do not cross. -/
theorem otherEnd_lt (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
    {i j : Fin k} (hij : i < j) (hj : j < otherEnd (injective_of_strictMono_arg hb) hS i) :
    otherEnd (injective_of_strictMono_arg hb) hS j <
      otherEnd (injective_of_strictMono_arg hb) hS i := by
  set hi := injective_of_strictMono_arg hb
  by_contra! hle
  have hlt : otherEnd hi hS i < otherEnd hi hS j := hle.lt_of_ne fun h => hij.ne
    (by rw [← otherEnd_otherEnd hi hS i, h, otherEnd_otherEnd])
  have hexp : ∀ i, b i = Complex.exp ((b i).arg * Complex.I) := fun i => by
    have h := Complex.norm_mul_exp_arg_mul_I (b i)
    rw [(mem_of_isSmoothing hS i).2, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hpos : ∀ {i j l : Fin k}, i < j → j < l → 0 < (conj (b j - b i) * (b l - b i)).im :=
    fun {i j l} h h' => by
      rw [hexp i, hexp j, hexp l]
      exact im_conj_sub_mul_sub_pos (hb h) (hb h') (by
        linarith [Complex.neg_pi_lt_arg (b i), Complex.arg_le_pi (b l)])
  obtain ⟨γ, hγ⟩ := joinedIn_otherEnd hi hS i
  obtain ⟨δ, hδ⟩ := joinedIn_otherEnd hi hS j
  have hS1 : ∀ x ∈ S, ‖x‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.1 (hS.2.2.1 hx)
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_interlaced_closedBall γ.continuous δ.continuous
    (fun t => hS1 _ (connectedComponentIn_subset _ _ (hγ t)))
    (fun t => hS1 _ (connectedComponentIn_subset _ _ (hδ t)))
    (by rw [γ.source]; exact (mem_of_isSmoothing hS i).2)
    (by rw [γ.target]; exact (mem_of_isSmoothing hS _).2)
    (by rw [δ.source]; exact (mem_of_isSmoothing hS j).2)
    (by rw [δ.target]; exact (mem_of_isSmoothing hS _).2)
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
  rcases (mem_component_iff hi hS (i := i) (j := j)).1
    (h ▸ mem_connectedComponentIn (mem_of_isSmoothing hS j).1) with h' | h'
  · exact hij.ne' h'
  · exact hj.ne h'

/-- **The smoothing that a smooth curve in the disc is**: the boundary points are joined as by the
arcs of the curve, and the loops are its components off the circle. -/
def smoothing (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S) :
    BarNatan.Smoothing k where
  pair := otherEnd (injective_of_strictMono_arg hb) hS
  pair_pair := otherEnd_otherEnd _ hS
  pair_ne := otherEnd_ne _ hS
  noncrossing _ _ := otherEnd_lt hb hS
  Loop := {K // K ∈ pieces S ∧ Disjoint K (sphere 0 1)}
  fintypeLoop :=
    have := locallyConnectedSpace_of_isSmoothing hS
    ((finite_pieces hS.2.1).subset fun _ h => h.1).fintype
  decEqLoop := Classical.decEq _

end BarNatan.Underlying

end
