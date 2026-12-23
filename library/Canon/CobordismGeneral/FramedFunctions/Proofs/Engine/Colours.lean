import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Cells
import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Step
import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Colours

/-!
# Valid families with several transverse variables, colour by colour

Small boxes of parameters fall into finitely many colours by the parities of their coordinates, and
one step of the engine for each colour makes a family with null zeros on the lines valid over a
compact set.  The boxes are `γ` wide in the transverse variables, so the transverse derivatives
change boundedly, on a set which is small on every line; their integrals along lines are small.

## Main results

* `CobordismGeneral.Engine.exists_valid_family`: the valid family.
-/

open Set Filter Function Canon.Bordism MeasureTheory Metric
open CobordismLow
open CobordismLow.DimensionTwo
  (IsValidAt abs_integral_le_of_support exists_margin_size exists_level)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- A state stays one for larger bounds and smaller windows and margins. -/
theorem EngineState.exists_mono {f g : (ℝ × E) × P → ℝ} {V : Set ((ℝ × E) × P)}
    {O : Set (E × P)} {R β ρ r A B β' ρ' r' A' B' : ℝ} (σ : EngineState f g V O R β ρ r A B)
    (hβ : β ≤ β') (hρ : ρ' ≤ ρ) (hr : r' ≤ r) (hA : A ≤ A') (hB : B ≤ B') :
    ∃ τ : EngineState f g V O R β' ρ' r' A' B', τ.done = σ.done :=
  ⟨{ fam := σ.fam
     lab := σ.lab
     smooth := σ.smooth
     continuous_lab := σ.continuous_lab
     changed := σ.changed
     isCompact_changed := σ.isCompact_changed
     eq_of_notMem := σ.eq_of_notMem
     changed_sub := fun q hq ↦
      ⟨(σ.changed_sub q hq).1, (σ.changed_sub q hq).2.1, (σ.changed_sub q hq).2.2.trans hβ⟩
     changed_far := σ.changed_far.mono_right (cthickening_mono hρ V)
     abs_sub_le := fun q ↦ (σ.abs_sub_le q).trans hA
     abs_deriv_sub_le := fun q v ↦
      (σ.abs_deriv_sub_le q v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
     done := σ.done
     isClosed_done := σ.isClosed_done
     valid_done := fun z hz s hs ↦
      σ.valid_done z hz s (Icc_subset_Icc (neg_le_neg hr) hr hs) }, rfl⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- With one transverse variable validity at a point is that of the engine of dimension two. -/
theorem isValidPoint_iff_dimensionTwo (F g : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) :
    IsValidPoint F g q ↔ CobordismLow.DimensionTwo.IsValidPoint F g q :=
  Iff.rfl

omit [NormedSpace ℝ P] in
/-- With one transverse variable the states of the engine are those of dimension two. -/
theorem nonempty_engineState_iff_dimensionTwo {f g : (ℝ × ℝ) × P → ℝ} {V : Set ((ℝ × ℝ) × P)}
    {O : Set (ℝ × P)} {R β ρ r A B : ℝ} :
    Nonempty (EngineState f g V O R β ρ r A B) ↔
      Nonempty (CobordismLow.DimensionTwo.EngineState f g V O R β ρ r A B) :=
  ⟨fun ⟨σ⟩ ↦ ⟨{ σ with abs_deriv_sub_le := fun q ↦ by simpa using σ.abs_deriv_sub_le q 1 }⟩,
    fun ⟨σ⟩ ↦ ⟨{ σ with
      abs_deriv_sub_le := fun q v ↦ by
        have e : ((0, v) : ℝ × ℝ) = v • (0, 1) := by simp
        rw [e, map_smul, map_smul, ← smul_sub, smul_eq_mul, abs_mul, mul_comm B, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (σ.abs_deriv_sub_le q) (abs_nonneg v) }⟩⟩

variable {p d : ℕ}

/-- The colour of a box: which of its coordinates are even.  `CobordismLow.DimensionTwo.cellColour`
is the case of one transverse variable, with the coordinates numbered in one row. -/
def cellColour (k : Fin p ⊕ Fin d → ℤ) : Fin p ⊕ Fin d → Bool := fun i ↦ decide (Even (k i))

/-- Induction over the colours: constants such that small boxes of the given colours can be made
valid by a change in proportion to `γ`, with bounded transverse derivatives. -/
theorem exists_engineState {f g : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ}
    (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {V : Set ((ℝ × (Fin p → ℝ)) × (Fin d → ℝ))} {ρ₀ : ℝ}
    (hV : ∀ q ∈ cthickening ρ₀ V, IsValidPoint f g q) {O : Set ((Fin p → ℝ) × (Fin d → ℝ))} {R : ℝ}
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfx : ∀ z ∈ O, ∀ s ∈ Icc (-R) R, ∀ v, |fibreDeriv f (linePoint s z) (0, v)| ≤ L₁ * ‖v‖)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (T : Finset (Fin p ⊕ Fin d → Bool)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ (γ Δ : ℝ), 0 < γ → γ ≤ 1 → 0 ≤ Δ → T.card * Δ ≤ ρ₀ →
      (∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ |f (linePoint s z)| ≤ 4 * (T.card + 1) * γ} <
        ENNReal.ofReal Δ) →
      ∀ (cells : Finset (Fin p ⊕ Fin d → ℤ))
        (Q : (Fin p ⊕ Fin d → ℤ) → Set ((Fin p → ℝ) × (Fin d → ℝ)))
        (θ : (Fin p ⊕ Fin d → ℤ) → (Fin p → ℝ) × (Fin d → ℝ) → ℝ),
        (∀ k ∈ cells, IsCompact (Q k)) → (∀ k ∈ cells, Q k ⊆ O) →
        (∀ k k', k ≠ k' → (∀ i, Even (k i - k' i)) → Disjoint (Q k) (Q k')) →
        (∀ k ∈ cells, ∀ z ∈ Q k, ∀ z' ∈ Q k, dist z z' ≤ Δ ∧
          ∀ s ∈ Icc (-R) R, |f (linePoint s z) - f (linePoint s z')| ≤ γ) →
        (∀ k, ContDiff ℝ ∞ (θ k)) → (∀ k z, θ k z ∈ Icc (0 : ℝ) 1) →
        (∀ k z, z ∉ Q k → θ k z = 0) →
        (∀ (k : Fin p ⊕ Fin d → ℤ) (z : (Fin p → ℝ) × (Fin d → ℝ)),
          ‖fderiv ℝ (fun y ↦ θ k (y, z.2)) z.1‖ ≤ C₀ / γ) →
        ∃ σ : EngineState f g V O R (4 * T.card * γ) (ρ₀ - T.card * Δ) (R - T.card * Δ) (a * γ) b,
          ∀ k ∈ cells, cellColour k ∈ T → ∀ z, θ k z = 1 → z ∈ σ.done := by
  induction T using Finset.induction with
  | empty =>
    refine ⟨0, 0, le_rfl, le_rfl, fun γ Δ _ _ _ _ _ cells Q θ _ _ _ _ _ _ _ _ ↦
      ⟨{ fam := f
         lab := g
         smooth := hf
         continuous_lab := hg
         changed := ∅
         isCompact_changed := isCompact_empty
         eq_of_notMem := fun _ _ ↦ ⟨rfl, rfl⟩
         changed_sub := by simp
         changed_far := disjoint_empty _ |>.symm.mono_left le_rfl
         abs_sub_le := by simp
         abs_deriv_sub_le := by simp
         done := ∅
         isClosed_done := isClosed_empty
         valid_done := by simp }, by simp⟩⟩
  | insert c T hc ih =>
    obtain ⟨a, b, ha, hb, ih⟩ := ih
    -- the number multiplying `γ` in the change by this colour
    let e : ℝ := 4 * T.card + 5 + a
    have he : 0 ≤ e := by positivity
    refine ⟨a + e, b + (C₀ * e + (L₁ + b) + 1), by positivity, by positivity,
      fun γ Δ hγ hγ₁ hΔ hρ hmeas cells Q θ hQc hQO hQd hQdiam hθ hθ₀ hθQ hCθ ↦ ?_⟩
    rw [Finset.card_insert_of_notMem hc] at hρ hmeas ⊢
    push_cast at hρ hmeas
    have hcard : (0 : ℝ) ≤ T.card := T.card.cast_nonneg
    have hmono : ∀ z, {s | s ∈ Icc (-R) R ∧ |f (linePoint s z)| ≤ 4 * (T.card + 1) * γ} ⊆
        {s | s ∈ Icc (-R) R ∧ |f (linePoint s z)| ≤ 4 * (T.card + 1 + 1) * γ} :=
      fun z s hs ↦ ⟨hs.1, hs.2.trans (by nlinarith)⟩
    obtain ⟨σ, hσ⟩ := ih γ Δ hγ hγ₁ hΔ (by linarith)
      (fun z hz ↦ (measure_mono (hmono z)).trans_lt (hmeas z hz))
      cells Q θ hQc hQO hQd hQdiam hθ hθ₀ hθQ hCθ
    have hΔT : 0 ≤ T.card * Δ := by positivity
    let mine := cells.filter fun k ↦ cellColour k = c
    have hsub : mine ⊆ cells := Finset.filter_subset _ _
    obtain ⟨τ, hστ, hτ⟩ := σ.exists_step hf (by positivity) hb (by linarith) (ρ₀ := ρ₀)
      (by linarith) hV hγ (by positivity) hΔ (r' := R - (T.card + 1) * Δ)
      (ρ' := ρ₀ - (T.card + 1) * Δ) (by linarith) (by linarith) (by linarith) hL₁ hfx
      (fun z hz ↦ (measure_mono fun s hs ↦
        show s ∈ Icc (-R) R ∧ |f (linePoint s z)| ≤ 4 * (T.card + 1 + 1) * γ from
          ⟨Icc_subset_Icc (by linarith) (by linarith) hs.1, hs.2.trans (by linarith)⟩).trans_lt
            (hmeas z hz))
      mine Q θ (fun k hk ↦ hQc k (hsub hk)) (fun k hk ↦ hQO k (hsub hk))
      (fun k hk k' hk' hne ↦ hQd k k' hne fun i ↦ by
        have h : cellColour k i = cellColour k' i :=
          (congrFun (Finset.mem_filter.1 hk).2 i).trans
            (congrFun (Finset.mem_filter.1 hk').2 i).symm
        rw [Int.even_sub]
        simpa [cellColour] using h)
      (fun k hk ↦ hQdiam k (hsub hk)) hθ hθ₀ hθQ (Cθ := C₀ / γ) (by positivity) hCθ
    have he' : 4 * (T.card : ℝ) * γ + 4 * γ + a * γ + γ = e * γ := by ring
    obtain ⟨τ', hdone⟩ := τ.exists_mono (β' := 4 * ((T.card + 1 : ℕ) : ℝ) * γ)
      (ρ' := ρ₀ - ((T.card + 1 : ℕ) : ℝ) * Δ) (r' := R - ((T.card + 1 : ℕ) : ℝ) * Δ)
      (A' := (a + e) * γ) (B' := b + (C₀ * e + (L₁ + b) + 1)) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith [he']) (by
        rw [he', show C₀ / γ * (e * γ) = C₀ * e by field_simp]
        linarith)
    refine ⟨τ', fun k hk hkT z hz ↦ hdone ▸ ?_⟩
    rcases Finset.mem_insert.1 hkT with h | h
    · exact hτ k (Finset.mem_filter.2 ⟨hk, h⟩) z hz
    · exact hστ (hσ k hk h z hz)

/-- Near a compact set of parameters the transverse derivatives of a family are bounded on a window
of times, and the set is covered by small boxes with cut-offs on which the family varies by at most
a given amount, the derivatives of the cut-offs in `x` being inversely proportional to it. -/
theorem exists_small_boxes {f : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ}
    (hf : IsSmoothAlongFibres f univ)
    {K : Set ((Fin p → ℝ) × (Fin d → ℝ))} (hK : IsCompact K) (δ₀ R : ℝ) :
    ∃ L₁ C : ℝ, 0 ≤ L₁ ∧ 0 ≤ C ∧
      (∀ z ∈ cthickening δ₀ K, ∀ s ∈ Icc (-R) R, ∀ v,
        |fibreDeriv f (linePoint s z) (0, v)| ≤ L₁ * ‖v‖) ∧
      ∀ γ, 0 < γ → γ ≤ δ₀ → ∃ (cells : Finset (Fin p ⊕ Fin d → ℤ))
        (Q : (Fin p ⊕ Fin d → ℤ) → Set ((Fin p → ℝ) × (Fin d → ℝ)))
        (θ : (Fin p ⊕ Fin d → ℤ) → (Fin p → ℝ) × (Fin d → ℝ) → ℝ),
        (∀ k, IsCompact (Q k)) ∧ (∀ k, ContDiff ℝ ∞ (θ k)) ∧
        (∀ k z, θ k z ∈ Icc (0 : ℝ) 1) ∧ (∀ k z, z ∉ Q k → θ k z = 0) ∧
        (∀ z ∈ K, ∃ k ∈ cells, θ k z = 1) ∧
        (∀ k k', k ≠ k' → (∀ i, Even (k i - k' i)) → Disjoint (Q k) (Q k')) ∧
        (∀ k ∈ cells, Q k ⊆ cthickening δ₀ K) ∧
        (∀ k ∈ cells, ∀ z ∈ Q k, ∀ z' ∈ Q k, dist z z' ≤ γ ∧
          ∀ s ∈ Icc (-R) R, |f (linePoint s z) - f (linePoint s z')| ≤ γ) ∧
        ∀ (k : Fin p ⊕ Fin d → ℤ) (z : (Fin p → ℝ) × (Fin d → ℝ)),
          ‖fderiv ℝ (fun y ↦ θ k (y, z.2)) z.1‖ ≤ C / γ := by
  obtain ⟨M, hM⟩ :=
    hK.cthickening.exists_bound_of_continuousOn (f := fun z ↦ z) (continuousOn_id (s := _))
  let Bx : Set ((Fin p → ℝ) × (Fin d → ℝ)) := closedBall 0 M ×ˢ closedBall 0 M
  have hOB : cthickening δ₀ K ⊆ Bx := fun z hz ↦
    ⟨mem_closedBall_zero_iff.2 ((norm_fst_le z).trans (hM z hz)),
      mem_closedBall_zero_iff.2 ((norm_snd_le z).trans (hM z hz))⟩
  have hBc : IsCompact (Icc (-R) R ×ˢ Bx) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  -- the transverse derivatives is bounded
  obtain ⟨L₀, hL₀⟩ := hBc.exists_bound_of_continuousOn
    (f := fun w ↦ fibreDeriv f (linePoint w.1 w.2))
    ((continuousOn_univ.1 (hf.fibreDeriv isOpen_univ).continuousOn).comp
      continuous_linePoint).continuousOn
  let L₁ := max L₀ 0
  have hL₁ : ∀ z ∈ Bx, ∀ s ∈ Icc (-R) R, ∀ v,
      |fibreDeriv f (linePoint s z) (0, v)| ≤ L₁ * ‖v‖ := fun z hz s hs v ↦
    ((fibreDeriv f (linePoint s z)).le_opNorm ((0 : ℝ), v)).trans (mul_le_mul
      ((hL₀ (s, z) ⟨hs, hz⟩).trans (le_max_left _ _)) (by simp) (norm_nonneg _) (le_max_right _ _))
  obtain ⟨C, hC, hcells⟩ := exists_cells p d
  refine ⟨L₁, C * (4 * (L₁ + 1)), le_max_right _ _, by positivity, fun z hz ↦ hL₁ z (hOB hz),
    fun γ hγ hγδ ↦ ?_⟩
  -- the mesh
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hBc.uniformContinuousOn_of_continuous ((continuousOn_univ.1 hf.continuousOn).comp
      continuous_linePoint).continuousOn) (γ / 2) (by positivity)
  obtain ⟨δp, hδp, hδpη, hδpγ⟩ : ∃ δp > 0, 2 * δp < η ∧ 2 * δp ≤ γ :=
    ⟨min η γ / 3, by positivity, by linarith [min_le_left η γ], by linarith [min_le_right η γ]⟩
  let δx : ℝ := γ / (4 * (L₁ + 1))
  have hxγ : 2 * δx * (L₁ + 1) = γ / 2 := by
    simp only [δx]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
    ring
  have hxγ' : 2 * δx ≤ γ := by nlinarith [le_max_right L₀ (0 : ℝ)]
  obtain ⟨cells, Q, θ, hQc, hθ, hθ₀, hθQ, hcov, hQd, hQdiam, hQK, hθd⟩ :=
    hcells hK (δx := δx) (by positivity) hδp
  have hnear : ∀ k z z', z ∈ Q k → z' ∈ Q k → dist z z' ≤ γ := fun k z z' h h' ↦ by
    obtain ⟨h₁, h₂⟩ := hQdiam k z z' h h'
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le (h₁.trans hxγ') (h₂.trans hδpγ)
  have hQO : ∀ k ∈ cells, Q k ⊆ cthickening δ₀ K := fun k hk z hz ↦ by
    obtain ⟨z₀, hz₀, hz₀'⟩ := hQK k hk
    exact mem_cthickening_of_dist_le z z₀ _ _ hz₀ ((hnear k z z₀ hz hz₀').trans hγδ)
  refine ⟨cells, Q, θ, hQc, hθ, hθ₀, hθQ, hcov, hQd, hQO, fun k hk z hz z' hz' ↦
    ⟨hnear k z z' hz hz', fun s hs ↦ ?_⟩, fun k z ↦ (hθd k z).trans_eq ?_⟩
  · obtain ⟨hzx, hzp⟩ := hOB (hQO k hk hz)
    obtain ⟨hzx', hzp'⟩ := hOB (hQO k hk hz')
    obtain ⟨hx, hp⟩ := hQdiam k z z' hz hz'
    have h₁ : |f (linePoint s z) - f (linePoint s (z'.1, z.2))| ≤ L₁ * ‖z.1 - z'.1‖ :=
      abs_sub_le_of_transverse hf (convex_closedBall _ _) (le_max_right L₀ 0)
        (fun y hy v ↦ hL₁ (y, z.2) ⟨hy, hzp⟩ s hs v) hzx hzx'
    have h₂ : |f (linePoint s (z'.1, z.2)) - f (linePoint s z')| ≤ γ / 2 :=
      (le_of_lt <| huc (s, z'.1, z.2) ⟨hs, hzx', hzp⟩ (s, z') ⟨hs, hzx', hzp'⟩ (by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right le_sup_left,
          max_eq_right dist_nonneg, dist_eq_norm]
        linarith))
    have := abs_sub_le (f (linePoint s z)) (f (linePoint s (z'.1, z.2))) (f (linePoint s z'))
    have : L₁ * ‖z.1 - z'.1‖ ≤ L₁ * (2 * δx) :=
      mul_le_mul_of_nonneg_left hx (le_max_right L₀ (0 : ℝ))
    have : 0 ≤ δx := by positivity
    linarith
  · simp only [δx]
    field_simp

/-- **Valid families by colours.** A family with null zero sets in an interval has one valid over
a compact set of parameters in a smaller interval, equal to it near a given set of valid points and
outside a compact set inside, close to it with small integrals of the changes along lines. -/
theorem exists_valid_family {f g : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ}
    (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {V : Set ((ℝ × (Fin p → ℝ)) × (Fin d → ℝ))} (hV : IsCompact V)
    (hVv : ∀ q ∈ V, IsValidPoint f g q) {O K : Set ((Fin p → ℝ) × (Fin d → ℝ))} (hO : IsCompact O)
    (hK : IsCompact K) (hKO : K ⊆ interior O) {r R : ℝ} (hrR : r < R)
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (linePoint s z) = 0} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (f' g' : (ℝ × (Fin p → ℝ)) × (Fin d → ℝ) → ℝ) (Z : Set ((ℝ × (Fin p → ℝ)) × (Fin d → ℝ))),
      IsSmoothAlongFibres f' univ ∧ Continuous g' ∧ IsCompact Z ∧
      (∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ interior O) ∧ Disjoint Z V ∧
      (∀ q ∉ Z, f' q = f q ∧ g' q = g q) ∧
      (∀ z ∈ K, ∀ s ∈ Icc (-r) r, IsValidPoint f' g' (linePoint s z)) ∧
      (∀ q, |f' q - f q| ≤ ε) ∧
      ∀ z : (Fin p → ℝ) × (Fin d → ℝ), ∀ v ∈ Icc (-R) R,
        |∫ s in (-R)..v, (f' (linePoint s z) - f (linePoint s z))| ≤ ε ∧
        ∀ u, |∫ s in (-R)..v,
          (fibreDeriv f' (linePoint s z) (0, u) - fibreDeriv f (linePoint s z) (0, u))| ≤
            ε * ‖u‖ := by
  obtain ⟨δ₀, hδ₀, hKδ⟩ := hK.exists_cthickening_subset_open isOpen_interior hKO
  obtain ⟨ρ₀, hρ₀, hVρ⟩ := hV.exists_cthickening_subset_open (isOpen_setOf_isValidPoint hf hg) hVv
  obtain ⟨R', hrR', hR'R⟩ := exists_between hrR
  obtain ⟨L₁, C, hL₁₀, hC, hL₁, hboxes⟩ := exists_small_boxes hf hK δ₀ R'
  obtain ⟨a, b, ha, hb, hcol⟩ := exists_engineState hf hg (V := V) hVρ (O := cthickening δ₀ K)
    (R := R') hL₁₀ hL₁ hC (Finset.univ : Finset (Fin p ⊕ Fin d → Bool))
  -- the margin, the level and the boxes
  let N : ℝ := (Finset.univ : Finset (Fin p ⊕ Fin d → Bool)).card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨Δ, hΔ, hΔ₁, hΔρ, hΔr, hΔε⟩ :=
    exists_margin_size hN hρ₀ (sub_pos.2 hrR') hb hε
  obtain ⟨β, hβ, hβmeas⟩ := exists_pos_forall_volume_sublevel_lt
    (f := fun w : ℝ × (Fin p → ℝ) × (Fin d → ℝ) ↦ f (linePoint w.1 w.2))
    ((continuousOn_univ.1 hf.continuousOn).comp continuous_linePoint) hO hnull
    (ENNReal.ofReal_pos.2 hΔ)
  obtain ⟨γ, hγ, hγ₁, hγβ, hγε, hγx⟩ := exists_level N a hβ hε hΔ hδ₀
  have hmin : γ ≤ Δ ∧ γ ≤ δ₀ := le_min_iff.1 hγx
  obtain ⟨cells, Q, θ, hQc, hθ, hθ₀, hθQ, hcov, hQd, hQO, hvar, hθd⟩ := hboxes γ hγ hmin.2
  obtain ⟨σ, hσ⟩ := hcol γ Δ hγ hγ₁ hΔ.le hΔρ (fun z hz ↦ (measure_mono fun s hs ↦
      show s ∈ Icc (-R) R ∧ |f (linePoint s z)| ≤ β from
        ⟨Icc_subset_Icc (by linarith) hR'R.le hs.1, hs.2.trans hγβ⟩).trans_lt
          (hβmeas z (interior_subset (hKδ hz))))
    cells Q θ (fun k _ ↦ hQc k) hQO hQd
    (fun k hk z hz z' hz' ↦ ⟨(hvar k hk z hz z' hz').1.trans hmin.1, (hvar k hk z hz z' hz').2⟩)
    hθ hθ₀ hθQ hθd
  refine ⟨σ.fam, σ.lab, σ.changed, σ.smooth, σ.continuous_lab, σ.isCompact_changed,
    fun q hq ↦ ?_, σ.changed_far.mono_right (self_subset_cthickening V), σ.eq_of_notMem,
    fun z hz s hs ↦ ?_, fun q ↦ (σ.abs_sub_le q).trans (by linarith), fun z v hv ↦ ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, hqO, -⟩ := σ.changed_sub q hq
    exact ⟨⟨by linarith, by linarith⟩, hKδ hqO⟩
  · obtain ⟨k, hk, hk1⟩ := hcov z hz
    exact σ.valid_done z (hσ k hk (Finset.mem_univ _) z hk1) s
      (Icc_subset_Icc (by linarith) (by linarith) hs)
  -- the points changed on a line
  let S : Set ℝ := (fun s ↦ linePoint s z) ⁻¹' σ.changed
  have hSv : volume S ≤ ENNReal.ofReal Δ := by
    by_cases hz : z ∈ cthickening δ₀ K
    · refine ((measure_mono fun s hs ↦ ?_).trans_lt (hβmeas z (interior_subset (hKδ hz)))).le
      obtain ⟨h₁, -, h₂⟩ := σ.changed_sub _ hs
      exact ⟨Icc_subset_Icc (by linarith) hR'R.le h₁, h₂.trans (le_trans (by linarith) hγβ)⟩
    · have : S = ∅ := eq_empty_of_forall_notMem fun s hs ↦ hz (σ.changed_sub _ hs).2.1
      simp [this]
  refine ⟨(abs_integral_le_of_support hv.1 (fun s ↦ σ.abs_sub_le (linePoint s z))
    (mul_nonneg ha hγ.le)
    (fun s hs ↦ by rw [(σ.eq_of_notMem _ hs).1, sub_self]) hSv hΔ.le).trans ?_, fun u ↦ ?_⟩
  · nlinarith
  · refine (abs_integral_le_of_support hv.1 (fun s ↦ σ.abs_deriv_sub_le (linePoint s z) u)
      (by positivity) (fun s hs ↦ ?_) hSv hΔ.le).trans (by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg u))
    have hev : (fun e : ℝ × (Fin p → ℝ) ↦ σ.fam (e, z.2)) =ᶠ[𝓝 (s, z.1)] fun e ↦ f (e, z.2) :=
      eventually_of_mem ((σ.isCompact_changed.isClosed.isOpen_compl.preimage
        (by fun_prop : Continuous fun e : ℝ × (Fin p → ℝ) ↦ (e, z.2))).mem_nhds hs)
        fun e he ↦ (σ.eq_of_notMem _ he).1
    simp only [fibreDeriv, linePoint]
    rw [hev.fderiv_eq, sub_self]

end CobordismGeneral.Engine
