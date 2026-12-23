/-
The change between two chart families along a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTransition

/-!
# The change between two chart families along a rectangle

The change between two chart families along a rectangle depends only on the abscissa of the end
coordinate deep in each of the four ends and fixes zero there.  So along two sections with the
same images it is a bounded change.

## Main results

* `FloerAnalysis.IsRectangleChart.isChartFamily`: a family of inverse charts.
* `FloerAnalysis.exists_bound_fibreField_end`: the bounds in one end.
* `FloerAnalysis.IsRectangleChart.exists_bound_fibreField`: the bounds along a section.
* `FloerAnalysis.IsRectangleChart.isBoundedChange`: the change along two sections is bounded.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}

/-- **The bounds in one end.**  Where both families may be moved along a curve over an abscissa,
and the change fixes zero on the curve, its fibre derivative has bounded derivatives near the zero
section, along the strip after multiplication by the scale. -/
theorem exists_bound_fibreField_end (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {S : Finset ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {θ : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ σ)
    (h0 : ∀ σ ∈ Icc (0 : ℝ) 1,
      (γ σ, (0 : Fin d → ℂ)) ∈ V ∧ (γ σ, (0 : Fin d → ℂ)) ∈ V' ∧ Φ (γ σ, 0) = Φ' (γ σ, 0))
    {K : ℝ} (hθ : ∀ x ∈ D, DifferentiableAt ℝ θ x ∧ θ x ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale S x * ‖fderiv ℝ θ x‖ ≤ K)
    (hmove : ∀ x ∈ D, ∀ w : Fin d → ℂ,
      ((x, w) ∈ V → (γ (θ x), w) ∈ V ∧ Φ (x, w) = Φ (γ (θ x), w)) ∧
      ((x, w) ∈ V' → (γ (θ x), w) ∈ V' ∧ Φ' (x, w) = Φ' (γ (θ x), w))) :
    ∃ r > 0, ∃ B : ℝ, ∀ x ∈ D, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      (x, v) ∈ GLUA.transitionDomain Φ V W' →
      ‖Punctured.fibreField (GLUA.transition Φ Ψ') (x, v)‖ ≤ B ∧
        ‖(fderiv ℝ (Punctured.fibreField (GLUA.transition Φ Ψ')) (x, v)).comp
          (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale S x * ‖(fderiv ℝ (Punctured.fibreField (GLUA.transition Φ Ψ')) (x, v)).comp
          (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  set τ := GLUA.transition Φ Ψ'
  set O := GLUA.transitionDomain Φ V W'
  have hO : IsOpen O := GLUA.isOpen_transitionDomain hf hf'
  have hτ : ContDiffOn ℝ ∞ τ O := GLUA.contDiffOn_transition hf hf'
  have hstatic : ∀ x ∈ D, ∀ w : Fin d → ℂ, (x, w) ∈ O →
      (γ (θ x), w) ∈ O ∧ τ (γ (θ x), w) = τ (x, w) := fun x hx w hw => by
    obtain ⟨hV, hΦ⟩ := (hmove x hx w).1 hw.1
    obtain ⟨hV', hΦ'⟩ := (hmove x hx (τ (x, w))).2 (GLUA.apply_transition hf' hw).1
    exact GLUA.transition_eq_of_eq hf' hV hV'
      (hΦ'.symm.trans ((GLUA.apply_transition hf' hw).2.trans hΦ))
  have hd : ∀ {q : ℝ × ℝ} {w : Fin d → ℂ}, (q, w) ∈ O →
      HasFDerivAt (fun w => τ (q, w)) (Punctured.fibreField τ (q, w)) w := fun {q w} hq =>
    ((hτ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right q w)
  refine exists_bound_end hO ((hτ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const) hD hγ
    (fun σ hσ => (GLUA.transition_eq_of_eq hf' (h0 σ hσ).1 (h0 σ hσ).2.1 (h0 σ hσ).2.2.symm).1)
    hθ fun q hq hqD => ?_
  obtain ⟨x, w⟩ := q
  have hev : (fun w => τ (γ (θ x), w)) =ᶠ[𝓝 w] fun w => τ (x, w) := by
    filter_upwards [(hO.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
      (x := w) hq] with z hz using (hstatic x hqD z hz).2
  exact ((hd hq).congr_of_eventuallyEq hev).unique (hd (hstatic x hqD w hq).1)

/-- The abscissa at a puncture of a point of the strip lies in `[0, 1]`. -/
theorem holoMap_cornerMap_fst_mem (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (holoMap (cornerMap c) p).1 ∈ Icc (0 : ℝ) 1 := by
  simpa [holoMap, Complex.equivRealProdCLM_apply] using
    re_cornerMap_mem (c := c) (z := Complex.equivRealProdCLM.symm p)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hp.1)

namespace IsRectangleChart

variable {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {ρ ρ' R R' : ℝ}

/-- A chart family along a rectangle is a family of inverse charts. -/
theorem isChartFamily (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    GLUA.IsChartFamily Φ Ψ V W :=
  ⟨H.isOpen_source, H.isOpen_target, H.contMDiffOn, H.isInvertible, H.contMDiffOn_inverse,
    H.left_inv, H.right_inv⟩

variable (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (H' : IsRectangleChart Ta Tb Tc Td h x y z v Φ' Ψ' V' W' ρ' R')

include H H'

/-- Deep at a puncture both families have the same zero section. -/
theorem zero_eq_of_deep {c : ℝ} (hc : c ∈ ({0, h} : Finset ℝ)) {T : ℝ} (hT : R < T) (hT' : R' < T)
    {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (hd : (holoMap (cornerMap c) p).2 ≤ -T) :
    Φ (p, 0) = Φ' (p, 0) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · rw [H.zero_origin p hp (by linarith), H'.zero_origin p hp (by linarith)]
  · rw [H.zero_height p hp (by linarith), H'.zero_height p hp (by linarith)]

/-- Along a section that tends to zero in the four ends the fibre derivative of the change, its
derivative along the fibre and, times the scale, that along the strip are bounded. -/
theorem exists_bound_fibreField {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ContinuousOn ξ (rectangleStrip h))
    (hgraph : ∀ p ∈ rectangleStrip h, (p, ξ p) ∈ GLUA.transitionDomain Φ V W')
    (hend : ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ rectangleStrip h,
      (T ≤ |p.2| ∨ ∃ c ∈ ({0, h} : Finset ℝ), (holoMap (cornerMap c) p).2 ≤ -T) → ‖ξ p‖ ≤ ε) :
    ∃ B : ℝ, ∀ p ∈ interior strip,
      ‖Punctured.fibreField (GLUA.transition Φ Ψ') (p, ξ p)‖ ≤ B ∧
        ‖(fderiv ℝ (Punctured.fibreField (GLUA.transition Φ Ψ')) (p, ξ p)).comp
          (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0, h} p *
          ‖(fderiv ℝ (Punctured.fibreField (GLUA.transition Φ Ψ')) (p, ξ p)).comp
            (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  set τ := GLUA.transition Φ Ψ'
  set O := GLUA.transitionDomain Φ V W'
  have hf := H.isChartFamily
  have hf' := H'.isChartFamily
  have hh := H.height_pos
  have hO : IsOpen O := GLUA.isOpen_transitionDomain hf hf'
  have hG : ContDiffOn ℝ ∞ (Punctured.fibreField τ) O :=
    ((GLUA.contDiffOn_transition hf hf').fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const
  have hint : interior strip ⊆ rectangleStrip h :=
    rectangleStrip_eq h ▸ Punctured.interior_strip_subset
  have hI : ∀ p ∈ interior strip, p.1 ∈ Icc (0 : ℝ) 1 := fun p hp => (interior_subset hp).1
  obtain ⟨R₀, hR₀, hinv⟩ := exists_cornerInv_rectangle (h := h) hh
  set T₁ := max (max R R') R₀ + 1 with hT₁
  have hR : R < T₁ := by linarith [le_max_left R R', le_max_left (max R R') R₀]
  have hR' : R' < T₁ := by linarith [le_max_right R R', le_max_left (max R R') R₀]
  have hT₀ : R₀ ≤ T₁ := by linarith [le_max_right (max R R') R₀]
  have hT₁' : h < T₁ := by linarith
  have hvert : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 → t ≠ h →
      ((σ, t) : ℝ × ℝ) ∈ rectangleStrip h := fun σ hσ t h0 h1 =>
    mem_rectangleStrip.2 ⟨hσ, fun _ => ⟨h0, h1⟩⟩
  have hhor : ∀ q : ℝ × ℝ, Punctured.scale {0, h} q * ‖fderiv ℝ Prod.fst q‖ ≤ 1 := fun q =>
    mul_le_one₀ (Punctured.scale_spec _ q).2.1 (norm_nonneg _) (by
      rw [fderiv_fst]
      exact norm_fst_le ℝ ℝ ℝ)
  -- the high end
  obtain ⟨r₁, hr₁, B₁, hB₁⟩ := exists_bound_fibreField_end hf hf' (S := {0, h})
    (D := interior strip ∩ {q | T₁ < q.2})
    (isOpen_interior.inter (isOpen_lt continuous_const continuous_snd)) (θ := Prod.fst)
    (γ := fun σ => (σ, T₁)) (fun σ _ => (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => by
      have hm := hvert σ hσ T₁ (hh.trans hT₁').ne' hT₁'.ne'
      refine ⟨H.zero_mem hm, H'.zero_mem hm, ?_⟩
      rw [H.zero_pos _ (H.zero_mem hm) hR, H'.zero_pos _ (H'.zero_mem hm) hR'])
    (K := 1) (fun q hq => ⟨differentiableAt_fst, hI q hq.1, hhor q⟩)
    fun q hq w => ⟨fun hw => H.static_pos (q, w) T₁ hw (hR.trans hq.2) hR,
      fun hw => H'.static_pos (q, w) T₁ hw (hR'.trans hq.2) hR'⟩
  -- the low end
  obtain ⟨r₂, hr₂, B₂, hB₂⟩ := exists_bound_fibreField_end hf hf' (S := {0, h})
    (D := interior strip ∩ {q | q.2 < -T₁})
    (isOpen_interior.inter (isOpen_lt continuous_snd continuous_const)) (θ := Prod.fst)
    (γ := fun σ => (σ, -T₁)) (fun σ _ => (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => by
      have hm := hvert σ hσ (-T₁) (by linarith) (by linarith)
      refine ⟨H.zero_mem hm, H'.zero_mem hm, ?_⟩
      rw [H.zero_neg _ (H.zero_mem hm) (neg_lt_neg hR),
        H'.zero_neg _ (H'.zero_mem hm) (neg_lt_neg hR')])
    (K := 1) (fun q hq => ⟨differentiableAt_fst, hI q hq.1, hhor q⟩)
    fun q hq w => ⟨fun hw => H.static_neg (q, w) (-T₁) hw (hq.2.out.trans (neg_lt_neg hR))
        (neg_lt_neg hR),
      fun hw => H'.static_neg (q, w) (-T₁) hw (hq.2.out.trans (neg_lt_neg hR')) (neg_lt_neg hR')⟩
  -- the punctures
  have hpoint : ∀ c ∈ ({0, h} : Finset ℝ), ∀ σ ∈ Icc (0 : ℝ) 1,
      holoMap (cornerInv c) (σ, -T₁) ∈ rectangleStrip h ∧
        holoMap (cornerMap c) (holoMap (cornerInv c) (σ, -T₁)) = (σ, -T₁) ∧
        ContDiffAt ℝ ∞ (holoMap (cornerInv c)) (σ, -T₁) := by
    intro c hc σ hσ
    obtain ⟨⟨a₀, b₀, c₀⟩, ⟨a₁, b₁, c₁⟩⟩ := hinv σ hσ (-T₁) (neg_le_neg hT₀)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨a₀, by rw [← cornerCoordAt_eq, cornerCoordAt_zero, b₀], c₀⟩
    · exact ⟨a₁, by rw [← cornerCoordAt_eq, b₁], c₁⟩
  have hpunct : ∀ c ∈ ({0, h} : Finset ℝ), ∃ r > 0, ∃ B : ℝ, ∀ q ∈ interior strip,
      (holoMap (cornerMap c) q).2 < -T₁ → ∀ w : Fin d → ℂ, ‖w‖ ≤ r → (q, w) ∈ O →
      ‖Punctured.fibreField τ (q, w)‖ ≤ B ∧
        ‖(fderiv ℝ (Punctured.fibreField τ) (q, w)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0, h} q *
          ‖(fderiv ℝ (Punctured.fibreField τ) (q, w)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
    intro c hc
    have hD : IsOpen (interior strip ∩ (fun q => (holoMap (cornerMap c) q).2) ⁻¹' Iio (-T₁)) :=
      ContinuousOn.isOpen_inter_preimage (fun q hq => ((hasFDerivAt_holoMap (hasDerivAt_cornerMap
        (c := c) (mem_interior_strip_iff.1 hq))).continuousAt.snd).continuousWithinAt)
        isOpen_interior isOpen_Iio
    obtain ⟨r, hr, B, hB⟩ := exists_bound_fibreField_end hf hf' (S := {0, h}) hD
      (θ := fun q => (holoMap (cornerMap c) q).1) (γ := fun σ => holoMap (cornerInv c) (σ, -T₁))
      (fun σ hσ => ContDiffAt.comp (g := holoMap (cornerInv c)) (f := fun σ : ℝ => (σ, -T₁)) σ
        (hpoint c hc σ hσ).2.2 (contDiff_id.prodMk contDiff_const).contDiffAt)
      (fun σ hσ => by
        obtain ⟨hm, he, -⟩ := hpoint c hc σ hσ
        exact ⟨H.zero_mem hm, H'.zero_mem hm,
          zero_eq_of_deep H H' hc hR hR' hm (by rw [he])⟩)
      (K := 2) (fun q hq => ⟨(scale_mul_norm_fderiv_cornerMap_fst hc hq.1).1,
        holoMap_cornerMap_fst_mem c (interior_subset hq.1),
        (scale_mul_norm_fderiv_cornerMap_fst hc hq.1).2⟩)
      fun q hq w => by
        obtain ⟨hm, he, -⟩ :=
          hpoint c hc _ (holoMap_cornerMap_fst_mem c (interior_subset hq.1))
        have hlow : (holoMap (cornerMap c) q).2 < -T₁ := hq.2
        exact ⟨fun hw => H.static_puncture c hc (q, w) _ hw (hint hq.1) hm
            (hlow.trans (neg_lt_neg hR)) (by rw [he]; exact neg_lt_neg hR) (by rw [he]),
          fun hw => H'.static_puncture c hc (q, w) _ hw (hint hq.1) hm
            (hlow.trans (neg_lt_neg hR')) (by rw [he]; exact neg_lt_neg hR') (by rw [he])⟩
    exact ⟨r, hr, B, fun q hq hlt => hB q ⟨hq, hlt⟩⟩
  obtain ⟨r₃, hr₃, B₃, hB₃⟩ := hpunct 0 (by simp)
  obtain ⟨r₄, hr₄, B₄, hB₄⟩ := hpunct h (by simp)
  set r := min (min r₁ r₂) (min r₃ r₄)
  obtain ⟨T', hT'⟩ := hend r (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄))
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) (max T₁ T')
  set S := (Icc (0 : ℝ) 1 ×ˢ Icc (-max T₁ T') (max T₁ T')) \ (ball 0 δ ∪ ball (0, h) δ)
  have hSt : S ⊆ rectangleStrip h := fun p hp => ⟨⟨hp.1.1, trivial⟩, fun h0 => hp.2 (by
    rcases h0 with h0 | h0
    · exact Or.inl (by rw [h0]; exact mem_ball_self hδ)
    · exact Or.inr (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self hδ))⟩
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_ball.union isOpen_ball)
  have hgc : ContinuousOn (fun p => (p, ξ p)) S := (continuousOn_id.prodMk hξ).mono hSt
  have hgm : MapsTo (fun p => (p, ξ p)) S O := fun p hp => hgraph p (hSt hp)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (hG.continuousOn.comp hgc hgm)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hO (by simp)).comp hgc hgm)
  refine ⟨max (max (max B₁ B₂) (max B₃ B₄)) (max C₁ C₂), fun p hp => ?_⟩
  have hpt := hint hp
  have hmax : ∀ {a b : ℝ}, a ≤ b → b ≤ max (max B₁ B₂) (max B₃ B₄) →
      a ≤ max (max (max B₁ B₂) (max B₃ B₄)) (max C₁ C₂) := fun hab hb =>
    hab.trans (hb.trans (le_max_left _ _))
  have hle : max T₁ T' ≤ |p.2| ∨ (∃ c ∈ ({0, h} : Finset ℝ),
      (holoMap (cornerMap c) p).2 ≤ -max T₁ T') → ‖ξ p‖ ≤ r := fun hh =>
    hT' p hpt (hh.imp (fun e => (le_max_right _ _).trans e) fun ⟨c, hc, e⟩ =>
      ⟨c, hc, e.trans (neg_le_neg (le_max_right _ _))⟩)
  by_cases hpS : p ∈ S
  · have h₅ : ‖fderiv ℝ (Punctured.fibreField τ) (p, ξ p)‖ ≤
        max (max (max B₁ B₂) (max B₃ B₄)) (max C₁ C₂) :=
      (hC₂ p hpS).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨(hC₁ p hpS).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_⟩
    · exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
    · refine (mul_le_of_le_one_left (opNorm_nonneg _) (Punctured.scale_spec _ p).2.1).trans ?_
      exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inl_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
  simp only [S, Set.mem_sdiff, mem_prod, not_and_or, not_not, mem_Icc, not_le, mem_union] at hpS
  rcases hpS with ((hs | hs) | (hlo | hhi)) | hball | hball
  · exact absurd (hI p hp).1 (not_le.2 hs)
  · exact absurd (hI p hp).2 (not_le.2 hs)
  · obtain ⟨a, b, c⟩ := hB₂ p ⟨hp, show p.2 < -T₁ by linarith [le_max_left T₁ T']⟩ (ξ p)
      ((hle (Or.inl (le_abs'.2 (Or.inl hlo.le)))).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      (hgraph p hpt)
    have hb := (le_max_right B₁ B₂).trans (le_max_left _ (max B₃ B₄))
    exact ⟨hmax a hb, hmax b hb, hmax c hb⟩
  · obtain ⟨a, b, c⟩ := hB₁ p ⟨hp, (le_max_left T₁ T').trans_lt hhi⟩ (ξ p)
      ((hle (Or.inl (le_abs'.2 (Or.inr hhi.le)))).trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hgraph p hpt)
    have hb := (le_max_left B₁ B₂).trans (le_max_left _ (max B₃ B₄))
    exact ⟨hmax a hb, hmax b hb, hmax c hb⟩
  · have hlt : (holoMap (cornerMap 0) p).2 < -max T₁ T' :=
      (hdeep p hpt).1 (mem_ball_zero_iff.1 hball)
    obtain ⟨a, b, c⟩ := hB₃ p hp (hlt.trans_le (neg_le_neg (le_max_left _ _))) (ξ p)
      ((hle (Or.inr ⟨0, by simp, hlt.le⟩)).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hgraph p hpt)
    have hb := (le_max_left B₃ B₄).trans (le_max_right (max B₁ B₂) _)
    exact ⟨hmax a hb, hmax b hb, hmax c hb⟩
  · have hlt : (holoMap (cornerMap h) p).2 < -max T₁ T' := by
      rw [← cornerCoordAt_eq]
      refine (hdeep p hpt).2 ?_
      rw [show p + (0, -h) = p - (0, h) by ext <;> simp [sub_eq_add_neg]]
      exact mem_ball_iff_norm.1 hball
    obtain ⟨a, b, c⟩ := hB₄ p hp (hlt.trans_le (neg_le_neg (le_max_left _ _))) (ξ p)
      ((hle (Or.inr ⟨h, by simp, hlt.le⟩)).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hgraph p hpt)
    have hb := (le_max_right B₃ B₄).trans (le_max_right (max B₁ B₂) _)
    exact ⟨hmax a hb, hmax b hb, hmax c hb⟩

/-- **The change along two sections with the same images is bounded.** -/
theorem isBoundedChange {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ ξ' : Punctured.PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hξ' : ∃ r < ρ', ∀ q, ‖Punctured.rep ξ' q‖ ≤ r)
    (heq : ∀ q ∈ rectangleStrip h, Φ (q, Punctured.rep ξ q) = Φ' (q, Punctured.rep ξ' q)) :
    Punctured.IsBoundedChange Φ Ψ' V W' ξ ξ' := by
  obtain ⟨r, hr, hle⟩ := hξ
  obtain ⟨r', hr', hle'⟩ := hξ'
  have hS : rectangleStrip h = Punctured.puncturedStrip ({0, h} : Finset ℝ) := rectangleStrip_eq h
  have hgraph : ∀ q ∈ rectangleStrip h,
      (q, Punctured.rep ξ q) ∈ GLUA.transitionDomain Φ V W' ∧
        GLUA.transition Φ Ψ' (q, Punctured.rep ξ q) = Punctured.rep ξ' q := fun q hq =>
    GLUA.transition_eq_of_eq H'.isChartFamily (q := (q, Punctured.rep ξ q))
      (H.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩)
      (H'.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle' q).trans_lt hr')⟩) (heq q hq).symm
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ rectangleStrip h,
      (T ≤ |q.2| ∨ ∃ c ∈ ({0, h} : Finset ℝ), (holoMap (cornerMap c) q).2 ≤ -T) →
        ‖Punctured.rep ξ q‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ hε
    refine ⟨T, fun q hq hh => hT q (hS ▸ hq) (hh.imp id fun ⟨c, hc, hd⟩ => ⟨c, hc, ?_⟩)⟩
    rw [← Punctured.exp_height_cornerMap ((hS ▸ hq).2 c hc), Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  refine ⟨fun q hq => (hgraph q (hS ▸ hq)).1, fun q hq => (hgraph q (hS ▸ hq)).2,
    exists_bound_fibreField H H' (hS ▸ Punctured.continuousOn_rep ξ) (fun q hq => (hgraph q hq).1)
      hend, ?_⟩
  rintro ⟨s, t⟩ hq he w hw
  have hq' : (s, t) ∈ rectangleStrip h := hS ▸ hq
  have hv : Punctured.rep ξ (s, t) ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hle _).trans_lt hr)
  have hv' : GLUA.transition Φ Ψ' ((s, t), Punctured.rep ξ (s, t)) ∈
      ball (0 : Fin d → ℂ) ρ' := by
    rw [(hgraph _ hq').2]
    exact mem_ball_zero_iff.2 ((hle' _).trans_lt hr')
  have hvr : Punctured.rep ξ (s, t) ∈ realVectors d := Punctured.rep_mem_edge ξ he
  have key : ∀ T : Set X,
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ ((s, t), v) ∈ T ↔ v ∈ realVectors d) →
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ', Φ' ((s, t), v) ∈ T ↔ v ∈ realVectors d) →
      fderiv ℝ (GLUA.transition Φ Ψ') ((s, t), Punctured.rep ξ (s, t)) (0, w) ∈ realVectors d :=
    fun T hT hT' => GLUA.fderiv_transition_mem_realVectors H.isChartFamily H'.isChartFamily hT hT'
      hv hvr (hgraph _ hq').1 hv' hw
  rcases he with hs | hs <;> obtain rfl : s = _ := hs
  · obtain ⟨h0, h1⟩ := (mem_rectangleStrip.1 hq').2 rfl
    rcases h0.lt_or_gt with ht | ht
    · exact key Tb (H.edge_lower t ht) (H'.edge_lower t ht)
    rcases h1.lt_or_gt with ht' | ht'
    · exact key Tc (H.edge_middle t ht ht') (H'.edge_middle t ht ht')
    · exact key Td (H.edge_upper t ht') (H'.edge_upper t ht')
  · exact key Ta (H.edge_one t) (H'.edge_one t)

end IsRectangleChart

end FloerAnalysis
