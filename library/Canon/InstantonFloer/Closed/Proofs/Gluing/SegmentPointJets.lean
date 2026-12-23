/-
The glued points along a segment come near their pieces in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli

/-!
# The glued points along a segment near their pieces

Along a contraction at fixed frames let points of the moduli space come uniformly near the spliced
paths of a trajectory and an exceptional solution, at parameters tending to that of the solution.
Their velocities decay with all derivatives about one or two centres along subsequences, so in the
end every derivative of the points is bounded along subsequences, and being uniformly near the
spliced paths they are so with every derivative: they are near the two pieces in every order.

* `FarTopology.InstantonClosed.isNearPieces_of_subseq_decay`: paths whose velocities decay along
  subsequences.
* `FarTopology.InstantonClosed.exists_subseq_velocity_decay`: the velocities along the points.
* `FarTopology.InstantonClosed.isNearPieces_segment_before`,
  `FarTopology.InstantonClosed.isNearPieces_segment_after`: the points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **Paths uniformly near spliced paths whose velocities decay along subsequences** about one or
two centres are near the pieces with all derivatives and in every order. -/
theorem isNearPieces_of_subseq_decay {α η γ : Form M} {A B : ℝ → Form M} {Z : ℝ → ℝ → Form M}
    {σ : ℝ} (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    (hZ : ∀ T, IsSmoothPath (Z T) ∧ (∀ t, IsConnection (Z T t)) ∧
      IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), Z T t - α))
    (hdec : ∀ S : ℕ → ℝ, Tendsto S atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0,
      ∃ C : List (Fin 3) → ℝ, ∀ n, ∃ p q, p ≤ q ∧ ∀ w t i x,
        ‖e.iteratedDeriv w (formVelocity (Z (S (φ n))) t i) x‖ ≤
          C w * (Real.exp (-δ * |t - p|) + Real.exp (-δ * |t - q|)))
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x,
      ‖Z T t i x - preglue η A B T (t + σ * T) i x‖ ≤ ε) :
    (∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (Z T t i) x -
      e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤ ε) ∧
    IsNearPieces e atTop (fun T => -T - σ * T) (fun T => T - σ * T) A B Z := by
  suffices hclose : ∀ w, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖e.iteratedDeriv w (Z T t i) x -
      e.iteratedDeriv w (preglue η A B T (t + σ * T) i) x‖ ≤ ε from
    ⟨hclose, isNearPieces_of_close hα hη hγ hA hB hclose⟩
  intro w ε hε
  by_contra hcon
  obtain ⟨S, hS, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec S hS
  choose G hG using exists_norm_iteratedDeriv_connection_le e hα
  choose G' hG' using exists_jet_bound_preglue hα hη hγ hA hB 0
  have hSφ : Tendsto (fun n => S (φ n)) atTop atTop := hS.comp hφ.tendsto_atTop
  have hev : ∀ᶠ n in atTop, ∀ (s : ℝ × Fin 3) x, ‖e.iteratedDeriv w (Z (S (φ n)) s.1 s.2) x -
      e.iteratedDeriv w (preglue η A B (S (φ n)) (s.1 + σ * S (φ n)) s.2) x‖ ≤ ε := by
    refine eventually_norm_iteratedDeriv_sub_le_of_bounds (ι := ℝ × Fin 3)
      (f := fun n s => Z (S (φ n)) s.1 s.2)
      (g := fun n s => preglue η A B (S (φ n)) (s.1 + σ * S (φ n)) s.2)
      (G := fun u => |G u + 16 * C u / δ| + |G' u|) (.of_forall fun n s => ?_)
      (.of_forall fun n s => ?_) (fun ε' hε' => ?_) w hε
    · obtain ⟨hs, hc, hexp⟩ := hZ (S (φ n))
      obtain ⟨p, q, hpq, hv⟩ := hC n
      refine ⟨(hc s.1 s.2).1, fun u y => ?_⟩
      have hlim := tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hc t i).1) hα (S := Iic 0)
        (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hexp u s.2 y
      have hvar : ‖e.iteratedDeriv u (Z (S (φ n)) s.1 s.2) y - e.iteratedDeriv u (α s.2) y‖ ≤
          16 * C u / δ :=
        le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) (Eventually.of_forall fun r =>
          norm_sub_le_of_two_centres' hδ hpq
            (fun t => hasDerivAt_iteratedDeriv_family e (hs s.2) u t y)
            (fun t => hv u t s.2 y) r s.1)
      linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv u (Z (S (φ n)) s.1 s.2) y)
        (e.iteratedDeriv u (α s.2) y), hG u s.2 y, le_abs_self (G u + 16 * C u / δ),
        abs_nonneg (G' u)]
    · exact ⟨(isConnection_preglue hη hA.1 hB.1 _ _ s.2).1, fun u y => (hG' u _ _ s.2 y).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    · exact (hSφ.eventually (hnear ε' hε')).mono fun n h s => h s.1 s.2
  obtain ⟨n, hn⟩ := hev.exists
  exact hbad (φ n) fun t i x => hn (t, i) x

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ}
  {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → OrientedFrame o} {d : OrientationData P π}
  {a b z : IrreducibleCriticalClass P π}
  (hdec : ∀ u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
  {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
  (hE : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 r₀))

include hdec hr₀ hE

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The velocities along points of a contraction** decay along subsequences about one or two
centres. -/
theorem exists_subseq_velocity_decay {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : List (Fin 3) → ℝ, ∀ n, ∃ p q, p ≤ q ∧ ∀ w t i x,
      ‖e.iteratedDeriv w (formVelocity (pathForm (E (S (φ n))).1.2) t i) x‖ ≤
        C w * (Real.exp (-δ * |t - p|) + Real.exp (-δ * |t - q|)) := by
  obtain ⟨φ, hφ, δ, hδ, C, h⟩ := hdec (fun n => E (S n)) r₀ hr₀ (hE.comp hS)
  refine ⟨φ, hφ, δ, hδ, fun w => C 0 w, fun n => ?_⟩
  rcases h with h | ⟨R, hR, -, h | h⟩
  · refine ⟨0, 0, le_rfl, fun w t i x => (h n 0 w t i x).trans ?_⟩
    rw [sub_zero, mul_add]
    exact le_add_of_nonneg_right ((norm_nonneg _).trans (h n 0 w t i x))
  · exact ⟨-R n, 0, neg_nonpos.2 (hR n), fun w t i x => (h n 0 w t i x).trans_eq
      (by rw [sub_neg_eq_add, sub_zero])⟩
  · exact ⟨0, R n, hR n, fun w t i x => (h n 0 w t i x).trans_eq (by rw [sub_zero])⟩

/-- **Points uniformly near spliced paths**, at parameters tending inside, are near the pieces
with all derivatives and in every order. -/
theorem isNearPieces_parametrisedPoints {η γ : Form M} {A B : ℝ → Form M} {σ : ℝ}
    (hη : IsConnection η) (hγ : IsConnection γ) (hA : IsEndPath e (d.rep a) η A)
    (hB : IsEndPath e η γ B) {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue η A B τ (t + σ * τ) i y)
    (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) :
    (∀ w, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i x, ‖e.iteratedDeriv w (pathForm (E τ).1.2 t i) x -
      e.iteratedDeriv w (preglue η A B τ (t + σ * τ) i) x‖ ≤ ε) ∧
    IsNearPieces e atTop (fun τ => -τ - σ * τ) (fun τ => τ - σ * τ) A B
      fun τ => pathForm (E τ).1.2 := by
  refine isNearPieces_of_subseq_decay (isConnection_rep d a) hη hγ hA hB (fun τ => ?_)
    (fun S hS => exists_subseq_velocity_decay hdec hr₀ hE hS)
    (fun ε hε => (hnear ε hε).mono fun τ h t i y => ?_)
  · obtain ⟨-, B₀, g, -, hB₀, -, hEB⟩ := (E τ).2
    rw [show pathForm (E τ).1.2 = B₀ from
      funext fun t => funext fun i => funext fun x => hEB t x i]
    exact ⟨hB₀.2.1, hB₀.1, hB₀.2.2.2.1⟩
  · refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ i).trans (h (t, y)))
    rw [Pi.sub_apply, hQ]
    rfl

variable {R₀ : ℝ}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × M => e.transition (F p.1) p.2 i j)
  (hFT : ∀ t, R₀ ≤ |t| → F t = e) {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h g : M → ℍ[ℝ]}
  (hg : g ∈ gaugeGroup M) {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
  (hnear : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)

include hg hnear

include hF hFT in
/-- **The points before are near their pieces**: a trajectory, then an exceptional solution. -/
theorem isNearPieces_segment_before
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y) :
    (∀ w, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖e.iteratedDeriv w (pathForm (E τ).1.2 t i) y -
      e.iteratedDeriv w (preglue (gaugeTransform e h (d.rep b)) A
        (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i) y‖ ≤ ε) ∧
    IsNearPieces e atTop (fun τ => -τ - 1 * τ) (fun τ => τ - 1 * τ) A
      (fun r => gaugeTransform (F r) h (x.2 r)) fun τ => pathForm (E τ).1.2 := by
  have hb := isConnection_rep d b
  have hgz := isConnection_gaugeTransform e hg (isConnection_rep d z)
  have hx' := isPathSolution_gaugeTransform hF hFT hA.1
    (fun t B hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB) hb hgz hx
  simpa only [one_mul] using isNearPieces_parametrisedPoints hdec hr₀ hE (σ := 1)
    (isConnection_gaugeTransform e hA.1 hb) (isConnection_gaugeTransform e hA.1 hgz)
    (isEndPath_of_isFlowLine hA.2.1) ⟨hx'.1, hx'.2.1, hx'.2.2.2.1, hx'.2.2.2.2⟩
    (fun τ t i y => by rw [one_mul]; exact hQ τ t i y) hnear

/-- **The points after are near their pieces**: an exceptional solution, then a trajectory. -/
theorem isNearPieces_segment_after
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ) i y) :
    (∀ w, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖e.iteratedDeriv w (pathForm (E τ).1.2 t i) y -
      e.iteratedDeriv w (preglue (gaugeTransform e g (d.rep b)) x.2
        (fun r => gaugeTransform e g (A r)) τ (t - τ) i) y‖ ≤ ε) ∧
    IsNearPieces e atTop (fun τ => -τ - -1 * τ) (fun τ => τ - -1 * τ) x.2
      (fun r => gaugeTransform e g (A r)) fun τ => pathForm (E τ).1.2 := by
  have hb := isConnection_rep d b
  have hhz := isConnection_gaugeTransform e hA.1 (isConnection_rep d z)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using isNearPieces_parametrisedPoints hdec hr₀ hE
    (σ := -1) (isConnection_gaugeTransform e hg hb) (isConnection_gaugeTransform e hg hhz)
    ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    (isEndPath_of_isFlowLine (isFlowLine_gaugeTransform hg hb hhz hA.2.1))
    (fun τ t i y => by rw [neg_one_mul, ← sub_eq_add_neg]; exact hQ τ t i y) hnear

end FarTopology.InstantonClosed

end
