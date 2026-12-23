/-
The frame of a chart family along a rectangle and the index.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFrameIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndexBridge

/-!
# The index bridge of a rectangle

In a chart family along a rectangle the multiplication by `i` of the symmetric product is a family
of complex structures of `ℂ^d` on the strip without the two punctures.  There is a smooth frame `Q`
for it that keeps real vectors on the edges, depends only on the abscissa in each of the four ends
and carries there the linearised term of order zero, in the coordinate of the end, to a
multiplication by `i φ`.  The numbers of multiples of `π` below the speeds at the outgoing end,
less those at the three incoming ends and less `2d`, give the index of every rectangle that is a
section of the family.

## Main results

* `FloerAnalysis.exists_rectangle_bridge_model`: the frame, for a model of the symmetric product.
* `FloerAnalysis.exists_rectangle_bridge`: the frame, for the symmetric product of a surface.
-/

open Set Filter Metric
open HeegaardFloer hiding stripPoint
open HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily HeegaardFloer.TrivializationFamily
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- **The index bridge of a rectangle.** For four families of curves that cross at the vertices and
a chart family along a rectangle of their tori there is a smooth frame for the multiplication by
`i` on every closed ball inside the radius that depends only on the abscissa far out in each end,
keeps real vectors on the edges and carries in each end the derivative at the zero section of the
term of order zero, in the coordinate of that end, to multiplication by `i φ`; and a rectangle
that is a section has the index `∑ ⌊φ₃/π⌋ - ∑ ⌊φ₀/π⌋ - ∑ ⌊φ₁/π⌋ - ∑ ⌊φ₂/π⌋ - 2 d`. -/
theorem exists_rectangle_bridge_model [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hd : 1 ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hab : Crosses a b) (hbc : Crosses b c) (hce : Crosses c e) (hae : Crosses a e)
    (H : IsRectangleChart (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      (torus.model q fun k => range (c k)) (torus.model q fun k => range (e k)) h x y z v Φ Ψ V W
      ρ R) (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (φ : Fin 4 → Fin d → ℝ),
      R < T ∧ h + 1 ≤ T ∧ ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ z ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ w, Q (p, w) = Q (p', w)) ∧
      (∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u, (∀ k, (Q (p, w) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k j, ∀ n : ℤ, φ k j ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (ψ : Fin d → ℝ),
        T ≤ t ∧ ψ = φ 3 ∨ t ≤ -T ∧ ψ = φ 0 →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => chartB Φ J ((s, t), w)) B 0 ∧
          ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (ψ k * Complex.I) * u k) ∧
      (∀ (τ : ℝ) (ψ : Fin d → ℝ), τ = 0 ∧ ψ = φ 1 ∨ τ = h ∧ ψ = φ 2 →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv τ) (s, t) →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        (∀ w u, flatPath J x₀.1 w (flatPath J x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q (holoMap (cornerInv τ) (a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (x₀, w))
            (cornerDeriv τ (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ J (x₀, w))) B 0 ∧
          ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (ψ k * Complex.I) * u k) ∧
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (ξ : ℝ × ℝ → Fin d → ℂ),
        BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus.model q fun k => range (a k))
          (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
          (torus.model q fun k => range (e k)) x y z v) u →
        IsRectangleSection h Φ ρ ξ u → ∀ μ : ℤ,
          Polygon.HasRectangleIndex q a b c e x y z v 0 (Real.tanh (π * h)) u μ ↔
          μ = ∑ k, ⌊φ 3 k / π⌋ - ∑ k, ⌊φ 0 k / π⌋ - ∑ k, ⌊φ 1 k / π⌋ - ∑ k, ⌊φ 2 k / π⌋
            - 2 * d := by
  have hR := H.time_nonneg
  have hh := H.height_pos
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr0
  -- the edges
  have hp1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ rectangleStrip h := fun t =>
    mem_rectangleStrip.2 ⟨right_mem_Icc.2 zero_le_one, fun h => absurd h one_ne_zero⟩
  have hp0 : ∀ {t : ℝ}, (t < 0 ∨ t ∈ Ioo 0 h ∨ h < t) → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h :=
    fun ht => mem_rectangleStrip.2 ⟨left_mem_Icc.2 zero_le_one, fun _ => by
      rcases ht with ht | ⟨ht, ht'⟩ | ht <;> constructor <;> intro h' <;> linarith⟩
  obtain ⟨InTorus, hInd⟩ : ∃ InTorus : (Fin d → Circle → S) → ℝ × ℝ → Prop, ∀ c' p,
      InTorus c' p ↔ ∀ w ∈ ball (0 : Fin d → ℂ) ρ, w ∈ realVectors d →
        Φ (p, w) ∈ torus.model q fun k => range (c' k) := ⟨_, fun _ _ => Iff.rfl⟩
  have hin1 : ∀ t : ℝ, InTorus a (1, t) := fun t =>
    (hInd _ _).2 fun w hw hwr => (H.edge_one t w hw).2 hwr
  have hinl : ∀ t < (0 : ℝ), InTorus b (0, t) := fun t ht =>
    (hInd _ _).2 fun w hw hwr => (H.edge_lower t ht w hw).2 hwr
  have hinm : ∀ t ∈ Ioo (0 : ℝ) h, InTorus c (0, t) := fun t ht =>
    (hInd _ _).2 fun w hw hwr => (H.edge_middle t ht.1 ht.2 w hw).2 hwr
  have hinu : ∀ t : ℝ, h < t → InTorus e (0, t) := fun t ht =>
    (hInd _ _).2 fun w hw hwr => (H.edge_upper t ht w hw).2 hwr
  have hcases : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 →
      ∃ c', IsCurveFamily c' ∧ InTorus c' p := fun p hp hp' => by
    obtain ⟨p₁, p₂⟩ := p
    rcases hp' with he' | he' <;> simp only at he' <;> subst he'
    · obtain ⟨-, hne⟩ := mem_rectangleStrip.1 hp
      rcases lt_or_gt_of_ne (hne rfl).1 with ht | ht
      · exact ⟨b, hb, hinl _ ht⟩
      rcases lt_or_gt_of_ne (hne rfl).2 with ht' | ht'
      exacts [⟨c, hc, hinm _ ⟨ht, ht'⟩⟩, ⟨e, he, hinu _ ht'⟩]
    · exact ⟨a, ha, hin1 _⟩
  have hfacts : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ {p : ℝ × ℝ},
      p ∈ rectangleStrip h → InTorus c' p → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (w k).im = 0) → IsUnit (edgeMap (chartI Φ (p, w))) ∧ ∃ σ : Fin d → Circle,
        q (fun i => c' i (σ i)) = Φ (p, w) ∧
        ∀ z, (∃ u : Fin d → ℂ, (∀ k, (u k).im = 0) ∧ fibreDeriv Φ (p, w) u = z) ↔
          ∃ δ : Fin d → ℝ, torusVector q c' σ (fun k => (δ k : ℂ)) = z := by
    intro c' hc' p hp hin w hw hwr
    have hzV : (p, w) ∈ V := H.subset_source (mk_mem_prod hp (hball w hw))
    exact edge_facts hq hfib hbij hc'
      (mdifferentiableAt_of_contMDiffOn H.isOpen_source H.contMDiffOn hzV)
      (H.isInvertible _ hzV) (hball w hw) hwr ((hInd _ _).1 hin)
  obtain ⟨Θ, T₀, K, hT₀, hT₀h, hΘs, hΘ, hΘT, hΘe, hFrI, hK, hFrK⟩ :=
    exists_rectangle_chart_frame H hr0 hr fun p hp hp' w hw hwr => by
      obtain ⟨c', hc', hin⟩ := hcases p hp hp'
      exact (hfacts hc' hp hin w hw hwr).1
  obtain ⟨Gp, hGp⟩ : ∃ Gp : ℝ × ℝ → Submodule ℝ (Fin d → ℂ),
      ∀ p, Gp p = (CR.realSubspace d).comap (Θ (p, 0)).toLinearMap := ⟨_, fun _ => rfl⟩
  have hGmem : ∀ p w, w ∈ Gp p ↔ ∀ k, (Θ (p, 0) w k).im = 0 := fun p w => by
    rw [hGp]; rfl
  have hpath : ∀ {γ : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ γ →
      (∀ s, γ s ∈ rectangleStrip h ∧ ((γ s).1 = 0 ∨ (γ s).1 = 1)) →
      IsTotallyRealPath fun s => Gp (γ s) := fun {γ} hγ hm => by
    simp only [hGp]
    refine isTotallyRealPath_edge (I := fun s => chartI Φ (γ s, 0)) ?_
      (fun s => (hΘ _ (mk_mem_prod (hm s).1 h0)).1) (fun s => (hΘ _ (mk_mem_prod (hm s).1 h0)).2)
      fun s => ?_
    · exact contDiffOn_univ.1 (hΘs.comp (hγ.prodMk contDiff_const).contDiffOn
        fun s _ => mk_mem_prod (hm s).1 h0)
    · obtain ⟨c', hc', hin⟩ := hcases _ (hm s).1 (hm s).2
      exact (hfacts hc' (hm s).1 hin 0 h0 fun k => by simp).1
  have hFmem : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ {p : ℝ × ℝ},
      p ∈ rectangleStrip h → InTorus c' p → ∃ σ : Fin d → Circle,
        q (fun i => c' i (σ i)) = Φ (p, 0) ∧ ∀ w, w ∈ Gp p ↔
          ∃ δ : Fin d → ℝ, torusVector q c' σ (fun k => (δ k : ℂ)) =
            (fibreDeriv Φ (p, 0) * Θ (p, 0)) w := by
    intro c' hc' p hp hin
    obtain ⟨-, σ, hσ, hiff⟩ := hfacts hc' hp hin 0 h0 fun k => by simp
    refine ⟨σ, hσ, fun w => ?_⟩
    rw [← hiff, hGmem]
    refine ⟨fun hw => ⟨_, hw, rfl⟩, fun ⟨u, hu, he'⟩ => ?_⟩
    have := (H.isInvertible _ (H.zero_mem hp)).bijective.1
      (show fibreDeriv Φ (p, 0) u = fibreDeriv Φ (p, 0) (Θ (p, 0) w) from he')
    subst this
    exact hu
  -- the angles
  have hang : ∀ {c₁ c₀ : Fin d → Circle → S}, IsCurveFamily c₁ → IsCurveFamily c₀ →
      Crosses c₁ c₀ → ∀ (k : Fin 4) {P₀ P₁ : ℝ → ℝ × ℝ} {l : Filter ℝ} [l.NeBot],
      (∀ᶠ s in l, P₀ s ∈ rectangleStrip h ∧ InTorus c₀ (P₀ s) ∧
        (rectangleEndCoord h k (P₀ s)).2 ≤ -T₀) →
      (∀ᶠ s in l, P₁ s ∈ rectangleStrip h ∧ InTorus c₁ (P₁ s) ∧
        (rectangleEndCoord h k (P₁ s)).2 ≤ -T₀) →
      ∃ (θ : Fin d → ℝ) (Θz : ℝ),
        HasEndAngles (fun s => Gp (P₀ s)) (fun s => Gp (P₁ s)) l θ ∧
        IsCornerAngle q (fun j => range (c₁ j)) (fun j => range (c₀ j)) (![x, y, z, v] k) Θz ∧
        ∑ j, θ j = d * π - Θz := by
    intro c₁ c₀ hc₁ hc₀ hcr k P₀ P₁ l _ hev₀ hev₁
    have hσe : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ {P : ℝ → ℝ × ℝ},
        (∀ᶠ s in l, P s ∈ rectangleStrip h ∧ InTorus c' (P s) ∧
          (rectangleEndCoord h k (P s)).2 ≤ -T₀) →
        ∃ σ : Fin d → Circle, q (fun i => c' i (σ i)) = ![x, y, z, v] k ∧
          ∀ᶠ s in l, ∀ w, w ∈ Gp (P s) ↔
            ∃ δ : Fin d → ℝ, torusVector q c' σ (fun j => (δ j : ℂ)) = K k w := by
      intro c' hc' P hev
      obtain ⟨s₀, hs₀⟩ := hev.exists
      obtain ⟨σ, hσ, -⟩ := hFmem hc' hs₀.1 hs₀.2.1
      have hz : ∀ {p}, p ∈ rectangleStrip h → (rectangleEndCoord h k p).2 ≤ -T₀ →
          Φ (p, 0) = ![x, y, z, v] k := fun hp hk => H.zero_end hp k (by linarith)
      refine ⟨σ, hσ.trans (hz hs₀.1 hs₀.2.2), hev.mono fun s hs w => ?_⟩
      obtain ⟨σ', hσ', hiff⟩ := hFmem hc' hs.1 hs.2.1
      have : σ' = σ := (isClosedEmbedding_torus hq hfib hc').injective
        (hσ'.trans ((hz hs.1 hs.2.2).trans (hσ.trans (hz hs₀.1 hs₀.2.2)).symm))
      rw [hiff w, this, hFrK k _ hs.1 hs.2.2]
    obtain ⟨σ₀, hσ₀, hF₀⟩ := hσe hc₀ hev₀
    obtain ⟨σ₁, hσ₁, hF₁⟩ := hσe hc₁ hev₁
    exact exists_endAngles hq hfib hbij hc₁ hc₀ hcr hσ₁ hσ₀
      (ContinuousLinearMap.isUnit_iff_bijective.1 (hK k).1).1
      (fun w => DFunLike.congr_fun (hK k).2.eq w) hF₀ hF₁
  obtain ⟨θv, Θv, hθv, hcv, hsv⟩ := hang ha he hae 3
    (P₀ := fun t => (0, t)) (P₁ := fun t => (1, t)) (l := atTop)
    ((eventually_ge_atTop T₀).mono fun t ht => ⟨hp0 (Or.inr (Or.inr (by linarith))),
      hinu t (by linarith), neg_le_neg ht⟩)
    ((eventually_ge_atTop T₀).mono fun t ht => ⟨hp1 t, hin1 t, neg_le_neg ht⟩)
  obtain ⟨θx, Θx, hθx, hcx, hsx⟩ := hang ha hb hab 0
    (P₀ := fun t => (0, t)) (P₁ := fun t => (1, t)) (l := atBot)
    ((eventually_le_atBot (-T₀)).mono fun t ht => ⟨hp0 (Or.inl (by linarith)),
      hinl t (by linarith), ht⟩)
    ((eventually_le_atBot (-T₀)).mono fun t ht => ⟨hp1 t, hin1 t, ht⟩)
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) T₀
  have hexp : ∀ᶠ s in (atBot : Filter ℝ), Real.exp s < δ ∧ Real.exp s < h :=
    Real.tendsto_exp_atBot.eventually ((eventually_lt_nhds hδ).and (eventually_lt_nhds hh))
  obtain ⟨θy, Θy, hθy, hcy, hsy⟩ := hang hb hc hbc 1
    (P₀ := fun s => (0, Real.exp s)) (P₁ := fun s => (0, -Real.exp s)) (l := atBot)
    (hexp.mono fun s hs => by
      have hm := hp0 (t := Real.exp s) (Or.inr (Or.inl ⟨Real.exp_pos s, hs.2⟩))
      exact ⟨hm, hinm _ ⟨Real.exp_pos s, hs.2⟩,
        ((hdeep _ hm).1 (by simpa [Prod.norm_def, hδ] using hs.1)).le⟩)
    (hexp.mono fun s hs => by
      have hm := hp0 (t := -Real.exp s) (Or.inl (neg_lt_zero.2 (Real.exp_pos s)))
      exact ⟨hm, hinl _ (neg_lt_zero.2 (Real.exp_pos s)),
        ((hdeep _ hm).1 (by simpa [Prod.norm_def, hδ] using hs.1)).le⟩)
  obtain ⟨θz, Θz, hθz, hcz, hsz⟩ := hang hc he hce 2
    (P₀ := fun s => (0, h + Real.exp s)) (P₁ := fun s => (0, h - Real.exp s)) (l := atBot)
    (hexp.mono fun s hs => by
      have hm := hp0 (t := h + Real.exp s) (Or.inr (Or.inr (by linarith [Real.exp_pos s])))
      exact ⟨hm, hinu _ (by linarith [Real.exp_pos s]),
        ((hdeep _ hm).2 (by simpa [Prod.norm_def, hδ] using hs.1)).le⟩)
    (hexp.mono fun s hs => by
      have ht : h - Real.exp s ∈ Ioo 0 h := ⟨by linarith [hs.2], by linarith [Real.exp_pos s]⟩
      have hm := hp0 (Or.inr (Or.inl ht))
      exact ⟨hm, hinm _ ht, ((hdeep _ hm).2 (by simpa [Prod.norm_def, hδ, ← sub_eq_add_neg] using hs.1)).le⟩)
  -- the gauge
  obtain ⟨hmI, -⟩ := middleTime_spec hh
  have hmc : ContDiff ℝ ∞ (middleTime h) :=
    (contDiff_const.mul Real.contDiff_exp).div (contDiff_const.add Real.contDiff_exp)
      fun s => (add_pos one_pos (Real.exp_pos s)).ne'
  obtain ⟨aa, ab', ac', ae', G, P, φ, T₁, hargA, hargB, hargC, hargE, hGs, hG, hG1, hG0, hGend,
    hP, hφ, hsum⟩ := exists_rectangle_gauge hd hh
      (Fa := fun t => Gp (1, t)) (F := fun t => Gp (0, t))
      (hpath (contDiff_const.prodMk contDiff_id) fun t => ⟨hp1 t, Or.inr rfl⟩)
      (hpath (contDiff_const.prodMk (contDiff_neg.comp contDiff_id).exp.neg) fun s =>
        ⟨hp0 (Or.inl (neg_lt_zero.2 (Real.exp_pos _))), Or.inl rfl⟩)
      (hpath (contDiff_const.prodMk hmc) fun s => ⟨hp0 (Or.inr (Or.inl (hmI s))), Or.inl rfl⟩)
      (hpath (contDiff_const.prodMk (contDiff_const.add Real.contDiff_exp)) fun s =>
        ⟨hp0 (Or.inr (Or.inr (lt_add_of_pos_right h (Real.exp_pos _)))), Or.inl rfl⟩)
      hθv hθx hθy hθz
  obtain ⟨R₀, -, hpt, -, -⟩ := exists_rectangleEndPoint hh (ε := 1) one_pos
  obtain ⟨T, hTT₀, hTT₁, hTR₀⟩ : ∃ T, T₀ ≤ T ∧ T₁ ≤ T ∧ R₀ + 1 ≤ T :=
    ⟨max T₀ (max T₁ (R₀ + 1)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d, ∀ z, Q z = Θ z * G z.1 :=
    ⟨_, fun _ => rfl⟩
  have hGT : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T₁ p p' →
      G p = G p' := fun p hp p' hp' he' => by
    obtain ⟨k, h1, h2, h3⟩ := rectangleEndEquiv_iff.1 he'
    rw [hGend k p hp h1, hGend k p' hp' h2, h3]
  have hQK : ∀ k, ∀ {p : ℝ × ℝ}, p ∈ rectangleStrip h → (rectangleEndCoord h k p).2 ≤ -T →
      Q (p, 0) = Ring.inverse (fibreDeriv Φ (p, 0)) * K k * P k (rectangleEndCoord h k p).1 :=
    fun k {p} hp hk => by
    rw [hQ, ← hFrK k p hp (by linarith), ← mul_assoc, Ring.inverse_mul_cancel _
      (isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem hp))), one_mul,
      hGend k p hp (by linarith)]
  refine ⟨Q, T, φ, by linarith, by linarith, ?_, fun z hz => ?_, fun p hp p' hp' he' w => ?_,
    fun p hp hp' w hw hwr u => ?_, hφ, fun s hs t ψ htψ J => ?_,
    fun τ ψ hτψ s hs t ht x₀ hx₀ J hJ => ?_, fun u ξ hu hξ => ?_⟩
  · exact (hΘs.clm_comp (hGs.comp contDiffOn_fst fun z hz => hz.1)).congr fun z _ => hQ z
  · obtain ⟨hu1, hu2⟩ := hΘ z hz
    obtain ⟨hg1, hg2⟩ := hG z.1 hz.1
    refine ⟨hQ z ▸ hu1.mul hg1, ?_⟩
    rw [hQ, mul_assoc, hg2.eq, ← mul_assoc, hu2, mul_assoc]
  · rw [hQ, hQ, hΘT p hp p' hp' (he'.mono hTT₀) w, hGT p hp p' hp' (he'.mono hTT₁)]
  · rw [hQ]
    refine (hΘe p hp hp' w hw hwr (G p u)).trans ((hGmem p (G p u)).symm.trans ?_)
    obtain ⟨p₁, p₂⟩ := p
    rcases hp' with he' | he' <;> simp only at he' <;> subst he'
    · obtain ⟨-, hne⟩ := mem_rectangleStrip.1 hp
      exact hG0 p₂ (hne rfl).1 (hne rfl).2 u
    · exact hG1 p₂ u
  · have hτ : HasFDerivAt (fun p : ℝ × ℝ => p) (planeMul 1) (s, t) := by
      refine (hasFDerivAt_id (s, t)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      simp [planeMul, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]
    have hm : ∀ a ∈ Icc (0 : ℝ) 1, ((a, t) : ℝ × ℝ) ∈ rectangleStrip h := fun a ha =>
      mem_rectangleStrip.2 ⟨ha, fun _ => by
        rcases htψ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> constructor <;> intro h' <;> linarith⟩
    have hstat : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
        (fun t' => Φ ((s, t'), w)) =ᶠ[𝓝 t] fun _ => Φ ((s, t), w) := by
      filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) H.radius_pos] with w hw
      have hwV : ((s, t), w) ∈ V := H.subset_source (mk_mem_prod (hm s hs) hw)
      rcases htψ with ⟨h1, -⟩ | ⟨h1, -⟩
      · filter_upwards [lt_mem_nhds (show R < t by linarith)] with t' ht'
        exact (H.static_pos ((s, t), w) t' hwV (by simp only; linarith) ht').2.symm
      · filter_upwards [gt_mem_nhds (show t < -R by linarith)] with t' ht'
        exact (H.static_neg ((s, t), w) t' hwV (by simp only; linarith) ht').2.symm
    obtain ⟨k, hk, hkt⟩ : ∃ k, ψ = φ k ∧ ∀ a, (rectangleEndCoord h k (a, t)).2 ≤ -T ∧
        (rectangleEndCoord h k (a, t)).1 = a := by
      rcases htψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨3, h2, fun a => ⟨neg_le_neg h1, rfl⟩⟩, ⟨0, h2, fun a => ⟨h1, rfl⟩⟩]
    subst hk
    obtain ⟨Q', B, h1, h2, h3⟩ := exists_end_equation H.isOpen_source H.contMDiffOn H.isInvertible
      (K := K k) (P := P k) (z := ![x, y, z, v] k) (hP k) hs hτ
      (fun a ha => ⟨H.zero_mem (hm a ha), H.zero_end (hm a ha) k (by linarith [(hkt a).1]),
        (hQK k (hm a ha) (hkt a).1).trans (by rw [(hkt a).2])⟩) hstat J (Or.inl (by simp))
    exact ⟨Q', B, h1, by simpa [Punctured.cornerFactor_apply] using h2, h3⟩
  · subst hx₀
    have hneg : t < 0 := by linarith
    obtain ⟨k, hk, hτC, hkc, hkp⟩ : ∃ k, ψ = φ k ∧ τ ∈ ({0, h} : Finset ℝ) ∧
        (∀ p, rectangleEndCoord h k p = holoMap (cornerMap τ) p) ∧
        rectangleEndPoint h k = holoMap (cornerInv τ) := by
      rcases hτψ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1
      exacts [⟨1, h2, by simp, fun p => (cornerCoordAt_zero p).symm.trans (cornerCoordAt_eq 0 p),
        rfl⟩, ⟨2, h2, by simp, fun p => cornerCoordAt_eq _ p, rfl⟩]
    subst hk
    have hm : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t' ≤ -R₀, holoMap (cornerInv τ) (a, t') ∈ rectangleStrip h ∧
        rectangleEndCoord h k (holoMap (cornerInv τ) (a, t')) = (a, t') := fun a ha t' ht' =>
      hkp ▸ ⟨(hpt k a ha t' ht').1, (hpt k a ha t' ht').2.1⟩
    refine exists_end_equation (K := K k) (P := P k) (z := ![x, y, z, v] k) H.isOpen_source
      H.contMDiffOn H.isInvertible (hP k) hs (Punctured.cornerInv_below τ hs hneg).2.2.2.2.2
      (fun a ha => ?_) ?_ J (Or.inr hJ)
    · obtain ⟨hma, hca⟩ := hm a ha t (by linarith)
      refine ⟨H.zero_mem hma, H.zero_end hma k (by rw [hca]; simp only; linarith), ?_⟩
      rw [hQK k hma (by rw [hca]; exact ht), hca]
    · obtain ⟨hms, hcs⟩ := hm s hs t (by linarith)
      have hstat : ∀ t', t' ≤ -R₀ → t' < -R → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
          Φ (holoMap (cornerInv τ) (s, t'), w) = Φ (holoMap (cornerInv τ) (s, t), w) := by
        intro t' ht₁ ht₂ w hw
        obtain ⟨hm', hc'⟩ := hm s hs t' ht₁
        have e1 := (hkc _).symm.trans hcs
        have e2 := (hkc _).symm.trans hc'
        exact ((H.static_puncture τ hτC (_, w) _ (H.subset_source (mk_mem_prod hms hw)) hms hm'
          (by rw [e1]; simp only; linarith) (by rw [e2]; exact ht₂) (by rw [e1, e2])).2).symm
      filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) H.radius_pos] with w hw
      filter_upwards [gt_mem_nhds (show t < -R by linarith),
        gt_mem_nhds (show t < -R₀ by linarith)] with t' h1 h2
      exact hstat t' h2.le h1 w hw
  · obtain ⟨u₀, hu₀, hu₀w, hhom⟩ := H.exists_zero_rectangle hu hξ
    obtain ⟨μ₁, hμ₁, hμu, huniq⟩ := Polygon.exists_rectangleIndex_family hq hfib hbij ha hb hc he
      hab hbc hce hae (tanh_heights hh) hhom
    have hval : π * μ₁ = aa - ab' - ac' - ae' + Θv - Θx - Θy - Θz := by
      refine Polygon.pi_mul_rectangleIndex_eq_of_frame hq hfib hbij (w := fun p => Φ (p, 0))
        (F := fun p => fibreDeriv Φ (p, 0) * Θ (p, 0)) (T := T₀) (K := K)
        hh ha hb hc he hab hbc hce hae hFrI (fun z₀ p hp hp₀ => ?_)
        (fun k p hp hk => ⟨hFrK k p hp hk, H.zero_end hp k (by linarith)⟩)
        (Fa := fun t => Gp (1, t)) (F' := fun t => Gp (0, t))
        (fun t => hFmem ha (hp1 t) (hin1 t))
        (fun t ht => hFmem hb (hp0 (Or.inl ht)) (hinl t ht))
        (fun t ht => hFmem hc (hp0 (Or.inr (Or.inl ht))) (hinm t ht))
        (fun t ht => hFmem he (hp0 (Or.inr (Or.inr ht))) (hinu t ht))
        hargA hargB hargC hargE hu₀w hcx hcy hcz hcv hμ₁
      set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z₀).source
      have hUo : IsOpen U := H.contMDiffOn.continuousOn.isOpen_inter_preimage H.isOpen_source
        (chartAt (Fin d → ℂ) z₀).open_source
      have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ ∘ Φ) U :=
        contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
          (H.contMDiffOn.mono inter_subset_left) fun w hw => hw.2)
      have hpU : ((p, 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ U := ⟨H.zero_mem hp, hp₀⟩
      have hc0 : Continuous fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)) := by fun_prop
      have h1 : ContinuousAt (fun p' : ℝ × ℝ => (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ ∘ Φ)
          (p', 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) p :=
        ContinuousAt.comp (f := fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)))
          ((((hgs.fderiv_of_isOpen hUo (m := ∞) le_rfl).clm_comp
              contDiffOn_const).continuousOn).continuousAt
            (hUo.mem_nhds hpU)) hc0.continuousAt
      have h2 : ContinuousWithinAt (fun p' => Θ (p', 0)) (rectangleStrip h) p :=
        ContinuousWithinAt.comp (f := fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)))
          (hΘs.continuousOn _ (mk_mem_prod hp h0)) hc0.continuousWithinAt
          fun p' hp' => mk_mem_prod hp' h0
      refine ((h1.continuousWithinAt.clm_comp h2)).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hc0.continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU))] with p' hp' hp'U
      simp only [← mul_assoc]
      congr 1
      refine ContinuousLinearMap.ext fun w => ?_
      symm
      refine (fderiv_extChartAt_comp
        (mdifferentiableAt_of_contMDiffOn H.isOpen_source H.contMDiffOn hp'U.1) hp'U.2 _).trans ?_
      rw [mfderiv_extChartAt_eq_change hp'U.2]
      rfl
    have hμeq : ((μ₁ + 2 * d : ℤ) : ℝ) = ((∑ k, ⌊φ 3 k / π⌋ - ∑ k, ⌊φ 0 k / π⌋
        - ∑ k, ⌊φ 1 k / π⌋ - ∑ k, ⌊φ 2 k / π⌋ : ℤ) : ℝ) := by
      rw [hsum, eq_div_iff Real.pi_ne_zero, hsv, hsx, hsy, hsz]
      push_cast
      linear_combination hval
    have hμeq' : μ₁ + 2 * d = ∑ k, ⌊φ 3 k / π⌋ - ∑ k, ⌊φ 0 k / π⌋
        - ∑ k, ⌊φ 1 k / π⌋ - ∑ k, ⌊φ 2 k / π⌋ := by
      exact_mod_cast hμeq
    intro μ
    refine ⟨fun hμ => ?_, fun hμ => ?_⟩
    · rw [huniq μ hμ]
      omega
    · rwa [show μ = μ₁ by omega]

/-- **The index bridge of a rectangle in the symmetric product.** In every chart family along a
rectangle of the tori of four families of curves that cross at the vertices there is a frame with
the properties of `exists_rectangle_bridge_model`, and its speeds give the index of the class. -/
theorem exists_rectangle_bridge [Nonempty S] (hd : 1 ≤ d) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b)
    (hbc : Crosses b c) (hce : Crosses c e) (hae : Crosses a e)
    {x y z v : SymmetricProductSpace S d}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
    (H : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V W ρ R)
    (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (φ : Fin 4 → Fin d → ℝ),
      R < T ∧ h + 1 ≤ T ∧ ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ z ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ w, Q (p, w) = Q (p', w)) ∧
      (∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u, (∀ k, (Q (p, w) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k j, ∀ n : ℤ, φ k j ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (ψ : Fin d → ℝ),
        T ≤ t ∧ ψ = φ 3 ∨ t ≤ -T ∧ ψ = φ 0 →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => chartB Φ J ((s, t), w)) B 0 ∧
          ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (ψ k * Complex.I) * u k) ∧
      (∀ (τ : ℝ) (ψ : Fin d → ℝ), τ = 0 ∧ ψ = φ 1 ∨ τ = h ∧ ψ = φ 2 →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv τ) (s, t) →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ w u, flatPath J x₀.1 w (flatPath J x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q (holoMap (cornerInv τ) (a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (x₀, w))
            (cornerDeriv τ (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ J (x₀, w))) B 0 ∧
          ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (ψ k * Complex.I) * u k) ∧
      ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (ξ : ℝ × ℝ → Fin d → ℂ)
        (hh : 0 < h)
        (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus fun k => range (a k))
          (torus fun k => range (b k)) (torus fun k => range (c k))
          (torus fun k => range (e k)) x y z v) u),
        IsRectangleSection h Φ ρ ξ u → ∀ μ : ℤ,
          Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) u hu) μ ↔
          μ = ∑ k, ⌊φ 3 k / π⌋ - ∑ k, ⌊φ 0 k / π⌋ - ∑ k, ⌊φ 1 k / π⌋ - ∑ k, ⌊φ 2 k / π⌋
            - 2 * d := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨Q, T, φ, hT, hTh, hQs, hQ, hQT, hQe, hφ, hend, hcor, hidx⟩ :=
    exists_rectangle_bridge_model SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hd ha hb hc he hab hbc hce hae H
      hr0 hr
  refine ⟨Q, T, φ, hT, hTh, hQs, hQ, hQT, hQe, hφ, hend, hcor, fun u ξ hh hu hξ μ => ?_⟩
  rw [← hidx u ξ hu hξ μ]
  obtain ⟨ν, hν, -, -⟩ := Polygon.exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc he hab hbc hce hae (tanh_heights hh) (ContinuousMap.HomotopicWith.refl u hu)
  refine ⟨fun hμ => ?_, fun hμ => Polygon.isRectangleClassIndex_rectangleClassAt _ hu hμ⟩
  obtain ⟨ν', -, huniq⟩ := Polygon.existsUnique_isRectangleClassIndex ha hb hc he hab hbc hce hae
    (rectangleClassAt (tanh_heights hh) u hu)
  rwa [(huniq μ hμ).trans
    (huniq ν (Polygon.isRectangleClassIndex_rectangleClassAt _ hu hν)).symm]

end FloerAnalysis
