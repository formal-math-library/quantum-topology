/-
The index of a polygon from the jumps of an argument at its vertices.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The index of a polygon and the jumps at its vertices

Let a function on the open edges of a polygon be half an argument of the turn of the tori in a
trivialisation, with limits at both ends of each edge.  Then the index is read from the increases
of this function along the edges, so from its jumps at the vertices when it extends to the
polygon without its vertices.  The lines along the edges may be deformed: then the changes of
their arguments at the ends of the edges enter.  At an end on which a function of the coordinates
`(s, t)` converges uniformly in `s`, the jump is the change of the argument of the limit.

## Main results

* `FloerAnalysis.Polygon.exists_argument_of_convex`: continuous arguments on convex sets.
* `FloerAnalysis.Polygon.HasPolygonIndex.eq_edge_increases`,
  `FloerAnalysis.Polygon.HasPolygonIndex.eq_edge_increases_of_deformation`: the index from the
  increases along the open edges.
* `FloerAnalysis.Polygon.exists_tendsto_argument`: the jump at a cylindrical end.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real

/-- A continuous function without zeros on a convex set has a continuous argument on it. -/
theorem exists_argument_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) {f : E → ℂ} (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∃ φ : E → ℝ, ContinuousOn φ K ∧ ∀ x ∈ K, f x = ‖f x‖ * Complex.exp (φ x * I) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => (notMem_empty x hx).elim⟩
  have : ContractibleSpace K := hK.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace K := hK.locallyPathConnectedSpace
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨x₀, hx₀⟩)
    (e₀ := Complex.log (f x₀)) (Complex.exp_log (h0 x₀ hx₀)) fun a => h0 a a.2
  refine ⟨fun x => if h : x ∈ K then (L ⟨x, h⟩).im else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (Complex.continuous_im.comp L.continuous).congr fun a => by simp [a.2]
  · have h : Complex.exp (L ⟨x, hx⟩) = f x := congrFun hL.2 ⟨x, hx⟩
    simp only [dif_pos hx]
    rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]

/-- If a function on an open interval differs from a function on the closed interval by
multiples of `2π`, its limits at the ends differ as the other does. -/
theorem sub_eq_sub_of_tendsto {a b A B : ℝ} (hab : a < b) {ϑ φ : ℝ → ℝ}
    (hϑ : ContinuousOn ϑ (Icc a b)) (hφ : ContinuousOn φ (Ioo a b))
    (h : ∀ t ∈ Ioo a b, Complex.exp (φ t * I) = Complex.exp (ϑ t * I))
    (hA : Tendsto φ (𝓝[>] a) (𝓝 A)) (hB : Tendsto φ (𝓝[<] b) (𝓝 B)) :
    B - A = ϑ b - ϑ a := by
  obtain ⟨m, hm⟩ := exists_between hab
  set c := φ m - ϑ m with hc
  have key : ∀ t ∈ Ioo a b, φ t - ϑ t = c := fun t ht => by
    rcases le_total t m with hle | hle
    · refine (eq_of_exp_eq_one (g := fun t => φ t - ϑ t) hle
        ((hφ.mono (Icc_subset_Ioo ht.1 hm.2)).sub
          (hϑ.mono (Icc_subset_Icc ht.1.le hm.2.le))) fun s hs => ?_).symm
      rw [ofReal_sub, sub_mul, Complex.exp_sub, h s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hm.2⟩,
        div_self (Complex.exp_ne_zero _)]
    · refine eq_of_exp_eq_one (g := fun t => φ t - ϑ t) hle
        ((hφ.mono (Icc_subset_Ioo hm.1 ht.2)).sub
          (hϑ.mono (Icc_subset_Icc hm.1.le ht.2.le))) fun s hs => ?_
      rw [ofReal_sub, sub_mul, Complex.exp_sub, h s ⟨hm.1.trans_le hs.1, hs.2.trans_lt ht.2⟩,
        div_self (Complex.exp_ne_zero _)]
  have ea : A - ϑ a = c := by
    refine tendsto_nhds_unique (hA.sub ((hϑ a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hab))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht using (key t ht).symm
  have eb : B - ϑ b = c := by
    refine tendsto_nhds_unique (hB.sub ((hϑ b (right_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT hab))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht using (key t ht).symm
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

/-- A turn in one frame gives one in any frame whose determinants differ by a continuous
exponential. -/
theorem HasEdgeTurn.exists_changeFrame {c : Fin d → Circle → S} {P : ℝ → X}
    {Φ Φ' : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ δ : ℝ}
    (h : HasEdgeTurn q c P Φ t₀ t₁ δ) {L : ℝ → ℂ} (hL : ContinuousOn L (Icc t₀ t₁))
    (hdet : ∀ t ∈ Icc t₀ t₁, (Φ' t).det = Complex.exp (L t) * (Φ t).det) :
    ∃ δ', HasEdgeTurn q c P Φ' t₀ t₁ δ' := by
  obtain ⟨σ, ϑ, hc, -, hσ⟩ := h
  refine ⟨_, σ, fun t => ϑ t + 2 * (L t).im,
    hc.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL)), rfl,
    fun t ht => ?_⟩
  obtain ⟨e, h0, f⟩ := hσ t ht
  have key : frameDet q c (σ t) (Φ' t) = Complex.exp (L t) * frameDet q c (σ t) (Φ t) := by
    rw [frameDet_eq, frameDet_eq, hdet t ht, mul_assoc]
  rw [key, turn_mul, turn_exp, ← f, ← Complex.exp_add]
  refine ⟨e, mul_ne_zero (Complex.exp_ne_zero _) h0, ?_⟩
  congr 1
  push_cast
  ring

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  {n : ℕ} {t : ℕ → ℝ} {c : ℕ → Fin d → Circle → S} {θ : ℕ → ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
  {φ : ℕ → ℝ → ℝ} {A B : ℕ → ℝ}

include hq hfib in
omit [RiemannSurface S] in
/-- In any trivialisation along a polygon its edges have turns, and they give the index. -/
theorem HasPolygonIndex.exists_turns (h : HasPolygonIndex q n t c θ u μ)
    (ht : ∀ i < n, t i ≤ t (i + 1)) (htn : t n = t 0 + 2 * π)
    (hc : ∀ i < n, IsCurveFamily (c i)) (hΨ : IsTrivialization u Ψ) :
    ∃ δ : ℕ → ℝ, (∀ i < n, HasEdgeTurn q (c i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (t i) (t (i + 1)) (δ i)) ∧
      2 * π * μ = ∑ i ∈ Finset.range n, δ i + ∑ i ∈ Finset.range n, θ i := by
  obtain ⟨Ψ₀, δ₀, hΨ₀, hδ₀, -⟩ := id h
  obtain ⟨L, hLc, hL⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall 0 1)
    (convex_closedBall _ _) (MaslovUnique.continuousOn_det_div_det hΨ₀ hΨ) fun z hz =>
      div_ne_zero (MaslovUnique.det_ne_zero hΨ hz) (MaslovUnique.det_ne_zero hΨ₀ hz)
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hex : ∀ i, i < n → ∃ δ, HasEdgeTurn q (c i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (t i) (t (i + 1)) δ := fun i hi =>
    (hδ₀ i hi).exists_changeFrame (L := fun s => L (Complex.exp (s * I)))
      (hLc.comp (by fun_prop) fun s _ => hmem s) fun s _ => by
        rw [← hL _ (hmem s), div_mul_cancel₀ _ (MaslovUnique.det_ne_zero hΨ₀ (hmem s))]
  choose! δ hδ using hex
  exact ⟨δ, hδ, h.sum_turns_eq hq hfib ht htn hc hΨ hδ⟩

include hq hfib in
omit [RiemannSurface S] in
/-- The index from the increases of half an argument of the turns along the open edges. -/
theorem HasPolygonIndex.eq_edge_increases (h : HasPolygonIndex q n t c θ u μ)
    (ht : ∀ i < n, t i < t (i + 1)) (htn : t n = t 0 + 2 * π)
    (hc : ∀ i < n, IsCurveFamily (c i)) (hΨ : IsTrivialization u Ψ)
    (hφc : ∀ i < n, ContinuousOn (φ i) (Ioo (t i) (t (i + 1))))
    (hφ : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)), ∀ σ : Fin d → Circle,
      q (fun j => c i j (σ j)) = diskExtension u (Complex.exp (s * I)) →
      Complex.exp ((2 * φ i s : ℝ) * I) =
        turn (frameDet q (c i) σ (Ψ (Complex.exp (s * I)))))
    (hA : ∀ i < n, Tendsto (φ i) (𝓝[>] t i) (𝓝 (A i)))
    (hB : ∀ i < n, Tendsto (φ i) (𝓝[<] t (i + 1)) (𝓝 (B i))) :
    2 * π * μ = ∑ i ∈ Finset.range n, 2 * (B i - A i) + ∑ i ∈ Finset.range n, θ i := by
  obtain ⟨δ, hδ, hμ⟩ := h.exists_turns hq hfib (fun i hi => (ht i hi).le) htn hc hΨ
  rw [hμ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  obtain ⟨σ, ϑ, hϑc, hd, hσ⟩ := hδ i hi'
  rw [hd, mul_sub]
  refine (sub_eq_sub_of_tendsto (ht i hi') hϑc ((hφc i hi').const_mul 2) (fun s hs => ?_)
    ((hA i hi').const_mul 2) ((hB i hi').const_mul 2)).symm
  obtain ⟨e, -, f⟩ := hσ s (Ioo_subset_Icc_self hs)
  rw [hφ i hi' s hs (σ s) e, f]

include hq hfib in
omit [RiemannSurface S] in
/-- The index from the increases of half an argument along the open edges of lines joined to
those of the tori by a deformation, with the changes of the deformation at the ends of the
edges. -/
theorem HasPolygonIndex.eq_edge_increases_of_deformation (h : HasPolygonIndex q n t c θ u μ)
    (ht : ∀ i < n, t i < t (i + 1)) (htn : t n = t 0 + 2 * π)
    (hc : ∀ i < n, IsCurveFamily (c i)) (hΨ : IsTrivialization u Ψ)
    {D : ℕ → ℝ × ℝ → ℂ} (hDc : ∀ i < n, ContinuousOn (D i) (Icc 0 1 ×ˢ Icc (t i) (t (i + 1))))
    (hD0 : ∀ i < n, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (t i) (t (i + 1)), D i p ≠ 0)
    (hDΨ : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), ∀ σ : Fin d → Circle,
      q (fun j => c i j (σ j)) = diskExtension u (Complex.exp (s * I)) →
      turn (D i (0, s)) = turn (frameDet q (c i) σ (Ψ (Complex.exp (s * I)))))
    {η₀ η₁ : ℕ → ℝ → ℝ} (hη₀c : ∀ i < n, ContinuousOn (η₀ i) (Icc 0 1))
    (hη₁c : ∀ i < n, ContinuousOn (η₁ i) (Icc 0 1))
    (hη₀ : ∀ i < n, ∀ r ∈ Icc (0 : ℝ) 1,
      Complex.exp ((2 * η₀ i r : ℝ) * I) = turn (D i (r, t i)))
    (hη₁ : ∀ i < n, ∀ r ∈ Icc (0 : ℝ) 1,
      Complex.exp ((2 * η₁ i r : ℝ) * I) = turn (D i (r, t (i + 1))))
    (hφc : ∀ i < n, ContinuousOn (φ i) (Ioo (t i) (t (i + 1))))
    (hφ : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)),
      Complex.exp ((2 * φ i s : ℝ) * I) = turn (D i (1, s)))
    (hA : ∀ i < n, Tendsto (φ i) (𝓝[>] t i) (𝓝 (A i)))
    (hB : ∀ i < n, Tendsto (φ i) (𝓝[<] t (i + 1)) (𝓝 (B i))) :
    2 * π * μ = ∑ i ∈ Finset.range n,
      2 * (B i - A i - (η₁ i 1 - η₁ i 0) + (η₀ i 1 - η₀ i 0)) + ∑ i ∈ Finset.range n, θ i := by
  obtain ⟨δ, hδ, hμ⟩ := h.exists_turns hq hfib (fun i hi => (ht i hi).le) htn hc hΨ
  rw [hμ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have htt := (ht i hi').le
  obtain ⟨L, hLc, hL⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) (hDc i hi')
    (hD0 i hi')
  set G : ℝ × ℝ → ℝ := fun p => 2 * (L p).im with hG
  have hGc : ContinuousOn G (Icc 0 1 ×ˢ Icc (t i) (t (i + 1))) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hLc)
  have hexp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (t i) (t (i + 1)),
      Complex.exp (G p * I) = turn (D i p) := fun p hp => by rw [hL p hp, turn_exp]
  obtain ⟨σ, ϑ, hϑc, hd, hσ⟩ := hδ i hi'
  -- on the original lines the logarithm has the turn of the edge
  have e0 := eq_of_exp_eq_one (g := fun s => G (0, s) - ϑ s) htt
    ((hGc.comp (by fun_prop) fun s hs => ⟨left_mem_Icc.2 h01, hs⟩).sub hϑc) fun s hs => by
      obtain ⟨e, -, f⟩ := hσ s hs
      rw [ofReal_sub, sub_mul, Complex.exp_sub, hexp _ ⟨left_mem_Icc.2 h01, hs⟩,
        hDΨ i hi' s hs _ e, f, ← f, div_self (Complex.exp_ne_zero _)]
  -- along the deformation at the two ends
  have hside : ∀ (η : ℝ → ℝ) (s : ℝ), s ∈ Icc (t i) (t (i + 1)) → ContinuousOn η (Icc 0 1) →
      (∀ r ∈ Icc (0 : ℝ) 1, Complex.exp ((2 * η r : ℝ) * I) = turn (D i (r, s))) →
      G (1, s) - G (0, s) = 2 * (η 1 - η 0) := fun η s hs hc he => by
    have := eq_of_exp_eq_one (g := fun r => G (r, s) - 2 * η r) h01
      ((hGc.comp (by fun_prop) fun r hr => ⟨hr, hs⟩).sub (hc.const_mul 2)) fun r hr => by
        rw [ofReal_sub, sub_mul, Complex.exp_sub, hexp (r, s) ⟨hr, hs⟩, he r hr, ← he r hr,
          div_self (Complex.exp_ne_zero _)]
    linarith
  have ea := hside _ _ (left_mem_Icc.2 htt) (hη₀c i hi') (hη₀ i hi')
  have eb := hside _ _ (right_mem_Icc.2 htt) (hη₁c i hi') (hη₁ i hi')
  have e1 := sub_eq_sub_of_tendsto (ht i hi') (ϑ := fun s => G (1, s))
    (hGc.comp (by fun_prop) fun s hs => ⟨right_mem_Icc.2 h01, hs⟩) ((hφc i hi').const_mul 2)
    (fun s hs => by
      rw [hφ i hi' s hs, hexp _ ⟨right_mem_Icc.2 h01, Ioo_subset_Icc_self hs⟩])
    ((hA i hi').const_mul 2) ((hB i hi').const_mul 2)
  rw [hd]
  linarith

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X]

/-- At a cylindrical end on which a function without zeros converges uniformly in `s` to one
without zeros, half an argument of its turn tends to one of the limit, up to a constant: so its
jump across the end is the change of the argument of the limit. -/
theorem exists_tendsto_argument {l : Filter ℝ} [l.NeBot]
    (hl : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V) {D : ℝ → ℝ → ℂ} {D₁ : ℝ → ℂ}
    (hD₁ : ContinuousOn D₁ (Icc 0 1)) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, D₁ s ≠ 0)
    (hD : TendstoUniformlyOn (fun t s => D s t) D₁ l (Icc 0 1))
    {U : Set ℝ} (hU : U ∈ l) (hDc : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 1 ×ˢ U))
    {φ : ℝ → ℝ → ℝ} (hφc : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 1 ×ˢ U))
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, Complex.exp ((2 * φ s t : ℝ) * I) = turn (D s t))
    {φ₁ : ℝ → ℝ} (hφ₁c : ContinuousOn φ₁ (Icc 0 1))
    (hφ₁ : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp ((2 * φ₁ s : ℝ) * I) = turn (D₁ s)) :
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (φ s) l (𝓝 (φ₁ s + L)) := by
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖D₁ s‖ := by
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hD₁.norm
    exact ⟨‖D₁ s₀‖, norm_pos_iff.2 (h0 s₀ hs₀), fun s hs => hmin hs⟩
  have hclose : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖D s t / D₁ s - 1‖ < ε := fun ε hε => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hD (ε * m) (mul_pos hε hm0)] with t ht s hs
    rw [div_sub_one (h0 s hs), norm_div, div_lt_iff₀ (norm_pos_iff.2 (h0 s hs)),
      norm_sub_rev, ← dist_eq_norm]
    exact (ht s hs).trans_le (mul_le_mul_of_nonneg_left (hm s hs) hε.le)
  obtain ⟨V, hV, hVU, hVc⟩ := hl _ (inter_mem hU (hclose 1 one_pos))
  have hV' : ∀ t ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, D s t / D₁ s ∈ slitPlane ∧ D s t / D₁ s ≠ 0 :=
    fun t ht s hs => by
      have h := (hVU ht).2 s hs
      have hre : 0 < (D s t / D₁ s).re := by
        have := abs_re_le_norm (D s t / D₁ s - 1)
        rw [sub_re, one_re] at this
        linarith [(abs_le.1 (this.trans h.le)).1, (abs_lt.1 (this.trans_lt h)).1]
      exact ⟨Or.inl hre, fun h => by simp [h] at hre⟩
  set k : ℝ × ℝ → ℝ := fun p => arg (D p.1 p.2 / D₁ p.1) with hk
  have hsub : Icc (0 : ℝ) 1 ×ˢ V ⊆ Icc (0 : ℝ) 1 ×ˢ U :=
    prod_mono_right fun t ht => (hVU ht).1
  have hg : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2 - φ₁ p.1 - k p) (Icc 0 1 ×ˢ V) := by
    refine ((hφc.mono hsub).sub (hφ₁c.comp continuousOn_fst fun p hp => hp.1)).sub fun p hp => ?_
    exact (continuousAt_arg (hV' _ hp.2 _ hp.1).1).comp_continuousWithinAt
      (f := fun p : ℝ × ℝ => D p.1 p.2 / D₁ p.1) (((hDc.mono hsub).div
        (hD₁.comp continuousOn_fst fun p hp => hp.1) fun p hp => h0 _ hp.1) p hp)
  have hone : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ V,
      Complex.exp ((2 * (φ p.1 p.2 - φ₁ p.1 - k p) : ℝ) * I) = 1 := fun p hp => by
    obtain ⟨hs, ht⟩ := hp
    obtain ⟨-, hne⟩ := hV' _ ht _ hs
    have e : turn (D p.1 p.2) = turn (D p.1 p.2 / D₁ p.1) * turn (D₁ p.1) := by
      rw [← turn_mul, div_mul_cancel₀ _ (h0 _ hs)]
    rw [mul_sub, mul_sub, ofReal_sub, ofReal_sub, sub_mul, sub_mul, Complex.exp_sub,
      Complex.exp_sub, hφ _ hs _ (hVU ht).1, hφ₁ _ hs, e, turn_eq_exp_arg hne,
      mul_div_assoc, div_self (hφ₁ _ hs ▸ Complex.exp_ne_zero _), mul_one,
      div_self (Complex.exp_ne_zero _)]
  have hconst : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ V, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ V,
      φ p.1 p.2 - φ₁ p.1 - k p = φ p'.1 p'.2 - φ₁ p'.1 - k p' := by
    intro p hp p' hp'
    have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      isDiscrete_iff_discreteTopology.2 (DiscreteTopology.of_continuous_injective
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.continuous
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.injective)
    have hint : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ V,
        (φ p.1 p.2 - φ₁ p.1 - k p) / π ∈ range ((↑) : ℤ → ℝ) := fun p hp => by
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 (hone p hp)
      refine ⟨j, ?_⟩
      have h := congrArg Complex.im hj
      simp at h
      rw [eq_div_iff Real.pi_ne_zero]
      linarith
    have h := (isPreconnected_Icc.prod hVc).constant_of_mapsTo hd (hg.div_const π) hint hp hp'
    rwa [div_left_inj' Real.pi_ne_zero] at h
  obtain ⟨t₀, ht₀⟩ := Filter.nonempty_of_mem hV
  set p₀ : ℝ × ℝ := (0, t₀) with hp₀
  refine ⟨φ p₀.1 p₀.2 - φ₁ p₀.1 - k p₀, fun s hs => ?_⟩
  have hk0 : Tendsto (fun t => k (s, t)) l (𝓝 0) := by
    have h1 : Tendsto (fun t => D s t / D₁ s) l (𝓝 1) := by
      rw [← div_self (h0 s hs)]
      exact (hD.tendsto_at hs).div_const _
    have := (continuousAt_arg one_mem_slitPlane).tendsto.comp h1
    rwa [arg_one] at this
  have := (hk0.const_add (φ₁ s + (φ p₀.1 p₀.2 - φ₁ p₀.1 - k p₀)))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hV] with t ht
  have := hconst (s, t) ⟨hs, ht⟩ p₀ ⟨left_mem_Icc.2 zero_le_one, ht₀⟩
  simp only at this
  linarith

/-- Half lines downwards are preconnected. -/
theorem exists_preconnected_atBot {U : Set ℝ} (hU : U ∈ (atBot : Filter ℝ)) :
    ∃ V ∈ (atBot : Filter ℝ), V ⊆ U ∧ IsPreconnected V := by
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 hU
  exact ⟨Iic T, Iic_mem_atBot T, hT, isPreconnected_Iic⟩

/-- Half lines upwards are preconnected. -/
theorem exists_preconnected_atTop {U : Set ℝ} (hU : U ∈ (atTop : Filter ℝ)) :
    ∃ V ∈ (atTop : Filter ℝ), V ⊆ U ∧ IsPreconnected V := by
  obtain ⟨T, hT⟩ := mem_atTop_sets.1 hU
  exact ⟨Ici T, Ici_mem_atTop T, hT, isPreconnected_Ici⟩

end FloerAnalysis.Polygon
