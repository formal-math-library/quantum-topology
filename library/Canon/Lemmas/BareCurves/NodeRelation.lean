/-
The skein relation at a node.
-/
import Canon.Lemmas.BareCurves.BoundaryFamilies
import Canon.Lemmas.BareCurves.NodeCrossing
import Canon.Lemmas.BareCurves.NodeFamilies
import Canon.Lemmas.BareCurves.SmallBoxes
import Canon.Lemmas.BareCurves.SpaceFrames

/-!
# The skein relation at a node

Two strands of closed curves in three-space meet at a node.  One family of curves smooths it, and in
two others the strands pass each other, in opposite directions.  The values of these links satisfy
the skein relation.

## Main results

* `BareCurves.IsNodeFamily.fderiv_node`: the directions of the strands at the node.
* `BareCurves.IsNodeFamily.eventually_sub_eq`: the skein relation.
-/

open Filter Function Homfly Metric Set SkeinStructure.BandBridge Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {ρ : ℝ} {Θ V : ℝ × R3 → R3} {Y : ℝ → Fin n → ℝ → R3} {A B : Fin n → Set ℝ}
  {x y : Fin n → ℝ → ℝ}

/-- The strands at the node run along the axes, and the vector field is vertical. -/
theorem IsNodeFamily.fderiv_node (h : IsNodeFamily ρ Θ V Y A B x y) (hρ : 0 < ρ) :
    (∀ j, ∀ s ∈ A j, x j s = 0 → deriv (Y 0 j) s =
      deriv (x j) s • fderiv ℝ (fun p => Θ (0, p)) 0 (EuclideanSpace.single 0 1)) ∧
    (∀ j, ∀ s ∈ B j, y j s = 0 → deriv (Y 0 j) s =
      deriv (y j) s • fderiv ℝ (fun p => Θ (0, p)) 0 (EuclideanSpace.single 1 1)) ∧
    V (0, Θ 0) = fderiv ℝ (fun p => Θ (0, p)) 0 (EuclideanSpace.single 2 1) := by
  have h0 : |(0 : ℝ)| < ρ ^ 2 := by
    rw [abs_zero]
    positivity
  have h1 : DifferentiableAt ℝ (fun p : R3 => Θ (0, p)) 0 :=
    (ContDiffAt.comp (f := fun p : R3 => ((0 : ℝ), p)) 0 h.contDiffAt_coord.self_of_nhds
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have key {g : ℝ → ℝ} {s : ℝ} (k : Fin 3) (hg : DifferentiableAt ℝ g s) (h0 : g s = 0) :
      HasDerivAt (fun s => Θ (0, g s • EuclideanSpace.single k (1 : ℝ)))
        (deriv g s • fderiv ℝ (fun p => Θ (0, p)) 0 (EuclideanSpace.single k 1)) s := by
    have h2 : HasFDerivAt (fun p : R3 => Θ (0, p)) (fderiv ℝ (fun p => Θ (0, p)) 0)
        (g s • EuclideanSpace.single k (1 : ℝ)) := by
      rw [h0, zero_smul]
      exact h1.hasFDerivAt
    rw [← map_smul]
    exact h2.comp_hasDerivAt s (hg.hasDerivAt.smul_const _)
  refine ⟨fun j s hs hx => ?_, fun j s hs hy => ?_, ?_⟩
  · refine ((key 0 ((h.left.contDiffAt j s hs).differentiableAt (by simp))
      hx).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(h.left.isOpen j).mem_nhds hs] with s' hs'
    rw [h.eq_left 0 h0 j s' hs' (by rw [abs_zero]; positivity)]
    congr 2
    ext k
    fin_cases k <;> simp
  · refine ((key 1 ((h.right.contDiffAt j s hs).differentiableAt (by simp))
      hy).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(h.right.isOpen j).mem_nhds hs] with s' hs'
    rw [h.eq_right 0 h0 j s' hs' (by rw [abs_zero]; positivity)]
    congr 2
    ext k
    fin_cases k <;> simp
  · exact (fderiv_single_two h.coord_eq h1).symm

/-- The hyperbola at a node is framed. -/
theorem linearIndependent_nodeSmoothing {r : ℝ} (hr : 0 < r) {q : R3 × R3 × R3}
    (hq : q ∈ nodeSmoothing r) : q.1 ∈ nodeCube ∧ LinearIndependent ℝ ![q.2.1, q.2.2] := by
  constructor
  · obtain ⟨a, ha, -, -, -, -, -, rfl⟩ := hq
    have ha0 : 0 < |a| := lt_trans (by positivity) ha.1
    intro k
    fin_cases k
    · exact ha.2
    · show |-r / a| < 8
      rw [abs_div, abs_neg, abs_of_pos hr, div_lt_iff₀ ha0]
      linarith [ha.1]
    · simp
  · refine linearIndependent_of_mem_framedPointsOn (fun a ha => ?_) hq
    have ha0 : a ≠ 0 := abs_pos.1 (lt_trans (by positivity) ha.1)
    have h2 : HasDerivAt (fun a : ℝ => (!₂[a, -r / a, 0] : R3)) !₂[1, r / a ^ 2, 0] a := by
      refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
      fin_cases k
      · exact hasDerivAt_id a
      · exact ((hasDerivAt_const a (-r)).div (hasDerivAt_id a) ha0).congr_deriv (by simp)
      · exact hasDerivAt_const a 0
    rw [h2.deriv, LinearIndependent.pair_iff]
    intro s t hst
    have h3 := congrArg (fun p : R3 => p 0) hst
    have h4 := congrArg (fun p : R3 => p 2) hst
    simp [vertical] at h3 h4
    exact ⟨h3, h4⟩

/-- The coordinates at a node take framed points to framed points. -/
theorem IsNodeBox.linearIndependent {e : ℤˣ} {O : Set R3} {ψ : R3 → R3} (hψ : IsNodeBox e O ψ)
    {N : Set (R3 × R3 × R3)} (hN : ∀ q ∈ N, q.1 ∈ nodeCube ∧ LinearIndependent ℝ ![q.2.1, q.2.2])
    {q : R3 × R3 × R3} (hq : q ∈ pushPoints ψ '' N) : LinearIndependent ℝ ![q.2.1, q.2.2] := by
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨h0, h1⟩ := hN q hq
  have h2 := h1.map' (fderiv ℝ ψ q.1).toLinearMap
    (LinearMap.det_eq_zero_iff_ker_ne_bot.not_left.1 (right_ne_zero_of_mul (hψ.det_pos _ h0).ne'))
  have h3 : (fderiv ℝ ψ q.1).toLinearMap ∘ ![q.2.1, q.2.2] =
      ![fderiv ℝ ψ q.1 q.2.1, fderiv ℝ ψ q.1 q.2.2] := by
    funext k
    fin_cases k <;> rfl
  exact h3 ▸ h2

/-- Small boxes are small. -/
theorem eventually_forall_nodeCube {P : ℝ × R3 → Prop} (h : ∀ᶠ q in 𝓝 0, P q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r, |r| ≤ δ ^ 2 → ∀ p ∈ nodeCube, P (r, δ • p) := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  have h2 : 0 < min 1 (ε / 15) := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT h2] with δ hδ r hr p hp
  have h3 : δ < 1 := hδ.2.trans_le (min_le_left _ _)
  have h4 : δ < ε / 15 := hδ.2.trans_le (min_le_right _ _)
  have h5 : ‖p‖ ≤ 14 := by
    refine (EuclideanSpace.norm_eq p).trans_le (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    have h6 (k : Fin 3) : ‖p k‖ ^ 2 ≤ 64 := by
      have := hp k
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p k)]
    rw [Fin.sum_univ_three]
    linarith [h6 0, h6 1, h6 2]
  refine h1 _ (mem_ball_zero_iff.2 (max_lt ?_ ?_))
  · rw [Real.norm_eq_abs]
    nlinarith [hδ.1]
  · rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
    nlinarith [hδ.1]

variable {F : Set ℂ} {ι R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {part : R3 → ι}
  {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → W}

/-- **The skein relation at a node.**  Two families of closed curves `G 1` and `G (-1)` start with
the curves `Y 0`, and the strands at the node pass each other in opposite directions. -/
theorem IsNodeFamily.eventually_sub_eq (h : IsNodeFamily ρ Θ V Y A B x y) (hρ : 0 < ρ)
    (hΦ : IsSkeinValue part a z Φ) (hF : ∀ j s, Y 0 j s ∈ thickening F)
    (hi : ∀ j s, LinearIndependent ℝ ![deriv (Y 0 j) s, V (0, Y 0 j s)])
    (hd : ∀ j j' s s', Y 0 j s = Y 0 j' s' → (j = j' ∧ ∃ m : ℤ, s - s' = m) ∨
      (s ∈ A j ∧ x j s = 0 ∧ s' ∈ B j' ∧ y j' s' = 0) ∨
        (s ∈ B j ∧ y j s = 0 ∧ s' ∈ A j' ∧ x j' s' = 0))
    {G f : ℤˣ → ℝ → Fin n → ℝ → R3} (hG : ∀ σ, IsLinkFamily (Ici 0) (G σ) (f σ))
    (hG0 : ∀ σ, G σ 0 = Y 0) (hf0 : ∀ σ j s, f σ 0 j s = V (0, Y 0 j s)) {c : ℤˣ} {v : R3}
    (hv : ∀ σ j j', ∀ s ∈ A j, ∀ s' ∈ B j', x j s = 0 → y j' s' = 0 →
      deriv (fun r => G σ r j s) 0 - deriv (fun r => G σ r j' s') 0 = ((σ : ℤ) : ℝ) • v)
    (hc : ∀ j j', ∀ s ∈ A j, ∀ s' ∈ B j', x j s = 0 → y j' s' = 0 →
      LinearIndependent ℝ ![deriv (Y 0 j) s, deriv (Y 0 j') s', V (0, Θ 0)] ∧
      0 < ((c : ℤ) : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![deriv (Y 0 j) s, deriv (Y 0 j') s', v]) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ κ : ℤˣ → Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)),
      (∀ σ, ∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F (G σ r) (f σ r) h = κ σ) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ P, P = ⋃ j, framedPointsOn (Y r j) (fun s => V (r, Y r j s))
          {s | (s ∈ A j → r < 8 * δ * |x j s|) ∧ (s ∈ B j → r < 8 * δ * |y j s|)} →
        (∀ q ∈ P, LinearIndependent ℝ ![q.2.1, q.2.2]) ∧ ∀ D : ClosedLink F, D.1.points = P →
          Quot.lift Φ hΦ.isotopic (κ 1) - Quot.lift Φ hΦ.isotopic (κ (-1)) =
            c • z • Φ D := by
  have h00 : |(0 : ℝ)| < ρ := by rwa [abs_zero]
  obtain ⟨jA, sA, hsA, hxA⟩ := h.left.exists_eq 0 h00
  obtain ⟨jB, sB, hsB, hyB⟩ := h.right.exists_eq 0 h00
  obtain ⟨hp, hq, hV0⟩ := h.fderiv_node hρ
  set L := fderiv ℝ (fun p : R3 => Θ (0, p)) 0
  let bd := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
  have hdet {j j' : Fin n} {s s' : ℝ} (hs : s ∈ A j) (hs' : s' ∈ B j') (hx : x j s = 0)
      (hy : y j' s' = 0) : bd ![deriv (Y 0 j) s, deriv (Y 0 j') s', V (0, Θ 0)] =
        deriv (x j) s * deriv (y j') s' * L.det := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h1 : bd (L.toLinearMap ∘ b) = L.det := by
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    have h2 := bd.toMultilinearMap.map_smul_univ ![deriv (x j) s, deriv (y j') s', 1]
      (L.toLinearMap ∘ b)
    rw [Fin.prod_univ_three] at h2
    have h3 : (fun k => ![deriv (x j) s, deriv (y j') s', (1 : ℝ)] k • (L.toLinearMap ∘ b) k) =
        ![deriv (Y 0 j) s, deriv (Y 0 j') s', V (0, Θ 0)] := by
      rw [hp j s hs hx, hq j' s' hs' hy, hV0]
      funext k
      fin_cases k <;> simp [b]
    rw [h3] at h2
    refine h2.trans ?_
    rw [show bd.toMultilinearMap (L.toLinearMap ∘ b) = L.det from h1]
    simp
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, 0 < ((e : ℤ) : ℝ) * L.det := by
    have h1 : L.det ≠ 0 := fun h1 => by
      have h2 := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det (v :=
        ![deriv (Y 0 jA) sA, deriv (Y 0 jB) sB, V (0, Θ 0)])).1 ⟨(hc _ _ _ hsA _ hsB hxA hyB).1,
          (hc _ _ _ hsA _ hsB hxA hyB).1.span_eq_top_of_card_eq_finrank (by simp)⟩
      rw [hdet hsA hsB hxA hyB, h1, mul_zero] at h2
      exact not_isUnit_zero h2
    rcases h1.lt_or_gt with h1 | h1
    · exact ⟨-1, by simpa using h1⟩
    · exact ⟨1, by simpa using h1⟩
  have hΘ0 : Y 0 jA sA = Θ 0 := by
    rw [h.eq_left 0 (by rw [abs_zero]; positivity) jA sA hsA (by rw [abs_zero]; positivity), hxA]
    congr 2
    ext k
    fin_cases k <;> simp
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_isNodeBox h.contDiffAt_coord he
    ((isOpen_thickening F).mem_nhds (hΘ0 ▸ hF jA sA))
  -- small cubes
  have hδ₁ : 0 < min δ₀ (ρ / 8) := lt_min hδ₀ (by positivity)
  have hnot := h.eventually_notMem hδ₁ (by linarith [min_le_right δ₀ (ρ / 8)]) (by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hδ₀] with r hr
    exact (hbox _ hδ₁ (min_le_left _ _) r (by simpa using hr)).injOn) fun j s hs => by
      rcases hd j jA s sA (hs.trans hΘ0.symm) with ⟨rfl, m, hm⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · have h1 : Periodic (fun s => s ∈ A j) 1 := fun s => propext (h.left.add_one j s).1
        have h2 : Periodic (x j) 1 := fun s => (h.left.add_one j s).2
        have h3 := h1.int_mul m sA
        have h4 := h2.int_mul m sA
        rw [mul_one, show sA + m = s by linarith] at h3 h4
        exact .inl ⟨h3 ▸ hsA, h4.trans hxA⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
  have hsq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ 2 < δ₀ :=
    (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simpa using hδ₀)
  filter_upwards [hnot, hsq, Ioo_mem_nhdsGT hδ₁, eventually_forall_nodeCube h.contDiffAt_coord]
    with δ hfar hδ2 hδ hΘ
  have hδ₀ : δ ≤ δ₀ := hδ.2.le.trans (min_le_left _ _)
  have hδρ : 8 * δ ≤ ρ := by linarith [hδ.2.le.trans (min_le_right δ₀ (ρ / 8))]
  have hδ := hδ.1
  have hV : ∀ᶠ q in 𝓝 (0, Θ 0), ContDiffAt ℝ ∞ V q := hΘ0 ▸ h.contDiffAt_field jA sA
  -- the strands that cross, on the side of `G σ`
  have hside (σ : ℤˣ) : ∃ κ, (∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F
      (nodeCurve δ (((σ * c * e : ℤˣ) : ℤ) : ℝ) Θ Y A B x y r)
        (fun j s => V (r, nodeCurve δ 0 Θ Y A B x y r j s)) h = κ) ∧
      ∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F (G σ r) (f σ r) h = κ := by
    set τ : ℝ := (((σ * c * e : ℤˣ) : ℤ) : ℝ)
    have hz (τ : ℝ) : nodeCurve δ τ Θ Y A B x y 0 = Y 0 := h.nodeCurve_zero hδ hρ τ
    have hτ : τ * ((σ : ℤ) : ℝ) = ((c : ℤ) : ℝ) * ((e : ℤ) : ℝ) ∧ τ * τ = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or c with rfl | rfl <;>
          rcases Int.units_eq_one_or e with rfl | rfl <;> simp [τ]
    have hAB {j j' : Fin n} {s s' : ℝ} (hs : s ∈ A j) (hs' : s' ∈ B j') (hx : x j s = 0)
        (hy : y j' s' = 0) : deriv (fun r => nodeCurve δ τ Θ Y A B x y r j s) 0 -
          deriv (fun r => nodeCurve δ τ Θ Y A B x y r j' s') 0 = (2 * (δ * τ)) • V (0, Θ 0) := by
      rw [((h.hasDerivAt_nodeCurve hδ hV).1 hs hx).deriv,
        ((h.hasDerivAt_nodeCurve hδ hV).2 hs' hy).deriv]
      module
    refine exists_curveClass_eq_of_sameSide
      (h.isLinkFamily hδ hδρ (fun r p hr hp => hΘ r hr p hp) τ) (hG σ) ((hG0 σ).trans (hz τ).symm)
      ?_ (by rwa [hz]) (by simpa only [hz] using hi) ?_
    · funext j s
      rw [hf0, hz]
    rw [hz]
    have hδτ : 2 * (δ * τ) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hδ.ne' fun h1 => by
      rw [h1, mul_zero] at hτ
      exact zero_ne_one hτ.2)
    -- the side of the difference of the velocities
    have hvs {j j' : Fin n} {s s' : ℝ} (hs : s ∈ A j) (hs' : s' ∈ B j') (hx : x j s = 0)
        (hy : y j' s' = 0) : ∃ a > (0 : ℝ), ∃ b b' : ℝ, ((σ : ℤ) : ℝ) • v =
          a • (2 * (δ * τ)) • V (0, Θ 0) + b • deriv (Y 0 j) s + b' • deriv (Y 0 j') s' := by
      obtain ⟨a, b, b', ha, hv'⟩ := exists_eq_of_det (s := ((e : ℤ) : ℝ)) (by
        rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det _ = _ from hdet hs hs' hx hy]
        have h1 := mul_pos (mul_pos (h.left.deriv_pos j s hs) (h.right.deriv_pos j' s' hs')) he
        linarith) (hc j j' s hs s' hs' hx hy).2
      refine ⟨((c : ℤ) : ℝ) * ((e : ℤ) : ℝ) * a / (2 * δ), div_pos (by linarith) (by linarith),
        ((σ : ℤ) : ℝ) * b, ((σ : ℤ) : ℝ) * b', ?_⟩
      have h1 : ((c : ℤ) : ℝ) * ((e : ℤ) : ℝ) * a / (2 * δ) * (2 * (δ * τ)) =
          ((σ : ℤ) : ℝ) * a := by
        rw [← hτ.1, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        linear_combination 2 * δ * ((σ : ℤ) : ℝ) * a * hτ.2
      rw [smul_smul, h1, hv']
      module
    intro j j' s s' hss
    rcases hd j j' s s' hss with h1 | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact .inl h1
    · obtain ⟨a, ha, b, b', h5⟩ := hvs h1 h3 h2 h4
      rw [hAB h1 h3 h2 h4, hv σ j j' s h1 s' h3 h2 h4]
      exact .inr ⟨(linearIndependent_rotate (hc j j' s h1 s' h3 h2 h4).1 hδτ).1, a, ha, b, b', h5⟩
    · obtain ⟨a, ha, b, b', h5⟩ := hvs h3 h1 h4 h2
      have h6 : deriv (fun r => nodeCurve δ τ Θ Y A B x y r j s) 0 -
          deriv (fun r => nodeCurve δ τ Θ Y A B x y r j' s') 0 =
            (-(2 * (δ * τ))) • V (0, Θ 0) := by
        rw [neg_smul, ← hAB h3 h1 h4 h2, neg_sub]
      have h7 : deriv (fun r => G σ r j s) 0 - deriv (fun r => G σ r j' s') 0 =
          -(((σ : ℤ) : ℝ) • v) := by
        rw [← hv σ j' j s' h3 s h1 h4 h2, neg_sub]
      rw [h6, h7]
      refine .inr ⟨(linearIndependent_rotate (hc j' j s' h3 s h1 h4 h2).1 (neg_ne_zero.2 hδτ)).2,
        a, ha, -b', -b, ?_⟩
      rw [h5]
      module
  choose κ hκ hκG using hside
  refine ⟨κ, hκG, ?_⟩
  have h16 : 0 < min (δ ^ 2 / 16) (1 / 4) := lt_min (by positivity) (by norm_num)
  filter_upwards [eventually_all.2 hκ, hfar.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT h16]
    with r hr hrfar hr16 P hP
  have hr0 : 0 < r := hr16.1
  have hr4 : r ≤ 1 / 4 := hr16.2.le.trans (min_le_right _ _)
  have hrδ : r ≤ δ ^ 2 / 16 := hr16.2.le.trans (min_le_left _ _)
  have hrδ2 : r ≤ δ ^ 2 := by linarith [sq_nonneg δ]
  have hrabs : |r| ≤ δ ^ 2 := by rwa [abs_of_pos hr0]
  have hΘ' : ∀ r p, |r| ≤ δ ^ 2 → p ∈ nodeCube → ContDiffAt ℝ ∞ Θ (r, δ • p) :=
    fun r p hr hp => hΘ r hr p hp
  have hψ := hbox δ hδ hδ₀ r (hrabs.trans hδ2.le)
  have hr1 : r / δ ^ 2 ∈ Ioc 0 (1 / 16) :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  rw [h.iUnion_framedPointsOn_curve hδ hδρ hΘ' hr0 hrδ2] at hP
  choose hcurve hκr using hr
  let T (σ : ℤˣ) : ClosedLink F := ⟨closedCurves _ _, (hcurve σ).isSurfaceTangle⟩
  have hT (σ : ℤˣ) : Quot.lift Φ hΦ.isotopic (κ σ) = Φ (T σ) := hκr σ ▸ rfl
  have hpts (σ : ℤˣ) : (T σ).1.points = farPoints δ V Y A B x y r ∪
      pushPoints (fun p => Θ (r, δ • p)) ''
        nodeCrossing (r / δ ^ 2) ((((σ * c * e : ℤˣ) : ℤ) : ℝ) * r) := by
    refine (points_closedCurves _ _).trans (h.iUnion_framedPointsOn hδ hδρ hΘ' hrabs ?_)
    rcases Int.units_eq_one_or (σ * c * e) with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos hr0] <;>
      linarith
  refine ⟨fun q hq => ?_, fun D hD => ?_⟩
  · rw [hP] at hq
    rcases hq with hq | hq
    · have h1 : q ∈ (T 1).1.points := hpts 1 ▸ .inl hq
      rw [show (T 1).1.points = _ from points_closedCurves _ _] at h1
      obtain ⟨j, h1⟩ := mem_iUnion.1 h1
      exact linearIndependent_of_mem_framedPointsOn (fun s _ => (hcurve 1).1.indep j s) h1
    · exact hψ.linearIndependent (fun q => linearIndependent_nodeSmoothing hr1.1) hq
  · have key := hΦ.sub_eq_of_isNodeBox hψ (Tp := T (c * e)) (Tm := T (-(c * e))) hrfar hr1
      ⟨hr0, hr4⟩ (by
        rw [hpts]
        rcases Int.units_eq_one_or c with rfl | rfl <;>
          rcases Int.units_eq_one_or e with rfl | rfl <;> simp) (by
        rw [hpts]
        rcases Int.units_eq_one_or c with rfl | rfl <;>
          rcases Int.units_eq_one_or e with rfl | rfl <;> simp) (hD.trans hP)
    rw [hT, hT]
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp at key ⊢
    · exact key
    · rw [← neg_sub, key, neg_neg]
    · rw [← neg_sub, key]
    · exact key

end BareCurves
