/-
The frame of a chart family along a triangle and the index.
-/
import Canon.Lemmas.FloerAnalysis.RingInverse
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedGauge
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameIndex

/-!
# The index bridge of a triangle

In a chart family along a triangle the multiplication by `i` of the symmetric product is a family
of complex structures of `ℂ^d` on the punctured strip.  There is a smooth frame `Q` for it that
keeps real vectors on the edges, depends only on the abscissa in each of the three ends and carries
there the linearised term of order zero, in the coordinate of the end, to a multiplication by
`i φ`.  The numbers of multiples of `π` below the speeds at the outgoing end, less those at the two
incoming ends and less `d`, give the index of every triangle that is a section of the family.

## Main results

* `FloerAnalysis.exists_triangle_bridge_model`: the frame, for a model of the symmetric product.
* `FloerAnalysis.exists_triangle_bridge`: the frame, for the symmetric product of a surface.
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
  {a b c : Fin d → Circle → S} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

omit [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- In an end in which a frame times the fibre derivative is the constant `K` and the gauge is the
path `P`, the frame times the gauge carries the term of order zero to the speeds of `P`. -/
theorem exists_end_equation (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ z ∈ V, (fibreDeriv Φ z).IsInvertible)
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d} {K : RealLinearMaps d}
    {P : ℝ → RealLinearMaps d} {φ : Fin d → ℝ}
    (hP : ∀ x, ∃ P', HasDerivAt P P' x ∧ ∀ u, P' u = P x fun k => (φ k * Complex.I) * u k)
    {τ : ℝ × ℝ → ℝ × ℝ} {s t : ℝ} {m : ℂ} {z : X} (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : HasFDerivAt τ (planeMul m) (s, t))
    (hfacts : ∀ a ∈ Icc (0 : ℝ) 1, (τ (a, t), (0 : Fin d → ℂ)) ∈ V ∧ Φ (τ (a, t), 0) = z ∧
      Q (τ (a, t), 0) = Ring.inverse (fibreDeriv Φ (τ (a, t), 0)) * K * P a)
    (hstat : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      (fun t' => Φ (τ (s, t'), w)) =ᶠ[𝓝 t] fun _ => Φ (τ (s, t), w))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hJ : m.im = 0 ∨ ∀ w u, flatPath J (τ (s, t)).1 w (flatPath J (τ (s, t)).1 w u) = -u) :
    ∃ Q' B : RealLinearMaps d,
      HasDerivWithinAt (fun a => Q (τ (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (τ (s, t), w)) m
        (chartB Φ J (τ (s, t), w))) B 0 ∧
      ∀ u, Q' u + B (Q (τ (s, t), 0) u) =
        Q (τ (s, t), 0) fun k => (φ k * Complex.I) * u k := by
  obtain ⟨D', hD', hB⟩ := exists_end_derivative hV hΦ hinv hs hτ (fun a ha => (hfacts a ha).1)
    (fun a ha => (hfacts a ha).2.1) hstat
  obtain ⟨P', hP', hPφ⟩ := hP s
  refine ⟨_, _, (hasDerivWithinAt_inverse_mul_mul hD'
    (isUnit_of_isInvertible (hinv _ (hfacts s hs).1)) K hP'.hasDerivWithinAt).congr_of_mem
      (fun a ha => (hfacts a ha).2.2) hs, hB J hJ, fun u => ?_⟩
  simp only [(hfacts s hs).2.2, add_apply, neg_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPφ]
  abel

include hq hfib hbij in
/-- **The index bridge of a triangle.** For three families of curves that cross pairwise and a
chart family along a triangle of their tori there is a smooth frame for the multiplication by `i`
on every closed ball inside the radius that depends only on the abscissa far out in each end, keeps
real vectors on the edges and carries in each end the derivative at the zero section of the term of
order zero, in the coordinate of that end, to multiplication by `i φ`; and a triangle that is a
section has the index `∑ ⌊φv/π⌋ - ∑ ⌊φx/π⌋ - ∑ ⌊φy/π⌋ - d`. -/
theorem exists_triangle_bridge_model [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hd : 1 ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hbc : Crosses b c) (hac : Crosses a c)
    (h : IsTriangleChart (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      (torus.model q fun k => range (c k)) x y v Φ Ψ V W ρ R) (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (φv φx φy : Fin d → ℝ),
      R < T ∧ ContDiffOn ℝ ∞ Q (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ z ∈ triangleStrip ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z) ∧
      (∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
        ∀ w, Q (p, w) = Q (p', w)) ∧
      (∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u, (∀ k, (Q (p, w) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k, ∀ n : ℤ, φv k ≠ n * π ∧ φx k ≠ n * π ∧ φy k ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin d → ℝ), T ≤ t ∧ φ = φv ∨ t ≤ -T ∧ φ = φx →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => chartB Φ J ((s, t), w)) B 0 ∧
          ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (φ k * Complex.I) * u k) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv 0) (s, t) →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        (∀ w u, flatPath J x₀.1 w (flatPath J x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q (holoMap (cornerInv 0) (a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (x₀, w))
            (cornerDeriv 0 (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ J (x₀, w))) B 0 ∧
          ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (φy k * Complex.I) * u k) ∧
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (ξ : ℝ × ℝ → Fin d → ℂ),
        IsWhitneyTriangle (torus.model q fun k => range (a k))
          (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u →
        IsTriangleSection Φ ρ ξ u → ∀ μ : ℤ,
          HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k))
            (fun k => range (c k)) x y v u μ ↔
          μ = ∑ k, ⌊φv k / π⌋ - ∑ k, ⌊φx k / π⌋ - ∑ k, ⌊φy k / π⌋ - d := by
  have hR := h.time_nonneg
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr0
  -- the edges
  have hpt : ∀ {s t : ℝ}, s = 0 ∨ s = 1 → (s = 0 → t ≠ 0) →
      ((s, t) : ℝ × ℝ) ∈ triangleStrip := fun {s t} hs ht => by
    refine ⟨⟨by rcases hs with rfl | rfl <;> simp, trivial⟩, fun h => ?_⟩
    simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    exact ht h.1 h.2
  obtain ⟨InTorus, hInd⟩ : ∃ InTorus : (Fin d → Circle → S) → ℝ × ℝ → Prop, ∀ c' p,
      InTorus c' p ↔ ∀ w ∈ ball (0 : Fin d → ℂ) ρ, w ∈ realVectors d →
        Φ (p, w) ∈ torus.model q fun k => range (c' k) := ⟨_, fun _ _ => Iff.rfl⟩
  have hin1 : ∀ t : ℝ, InTorus a (1, t) := fun t =>
    (hInd _ _).2 fun w hw hwr => (h.edge_one t w hw).2 hwr
  have hinl : ∀ t < (0 : ℝ), InTorus b (0, t) := fun t ht =>
    (hInd _ _).2 fun w hw hwr => (h.edge_lower t ht w hw).2 hwr
  have hinu : ∀ t : ℝ, 0 < t → InTorus c (0, t) := fun t ht =>
    (hInd _ _).2 fun w hw hwr => (h.edge_upper t ht w hw).2 hwr
  have hcases : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      ∃ c', IsCurveFamily c' ∧ InTorus c' p := fun p hp hp' => by
    obtain ⟨p₁, p₂⟩ := p
    rcases hp' with he | he <;> simp only at he <;> subst he
    · rcases lt_trichotomy p₂ 0 with ht | rfl | ht
      exacts [⟨b, hb, hinl _ ht⟩, absurd rfl hp.2, ⟨c, hc, hinu _ ht⟩]
    · exact ⟨a, ha, hin1 _⟩
  have hfacts : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ {p : ℝ × ℝ},
      p ∈ triangleStrip → InTorus c' p → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (w k).im = 0) → IsUnit (edgeMap (chartI Φ (p, w))) ∧ ∃ σ : Fin d → Circle,
        q (fun i => c' i (σ i)) = Φ (p, w) ∧
        ∀ z, (∃ u : Fin d → ℂ, (∀ k, (u k).im = 0) ∧ fibreDeriv Φ (p, w) u = z) ↔
          ∃ δ : Fin d → ℝ, torusVector q c' σ (fun k => (δ k : ℂ)) = z := by
    intro c' hc' p hp hin w hw hwr
    have hzV : (p, w) ∈ V := h.subset_source (mk_mem_prod hp (hball w hw))
    exact edge_facts hq hfib hbij hc'
      (mdifferentiableAt_of_contMDiffOn h.isOpen_source h.contMDiffOn hzV)
      (h.isInvertible _ hzV) (hball w hw) hwr ((hInd _ _).1 hin)
  obtain ⟨Θ, T₀, Kv, Kx, Ky, hT₀, hΘs, hΘ, hΘT, hΘe, hFrI, hKv, hKx, hKy, hFrK⟩ :=
    exists_chart_frame h hr0 hr fun p hp hp' w hw hwr => by
      obtain ⟨c', hc', hin⟩ := hcases p hp hp'
      exact (hfacts hc' hp hin w hw hwr).1
  obtain ⟨Gp, hGp⟩ : ∃ Gp : ℝ × ℝ → Submodule ℝ (Fin d → ℂ),
      ∀ p, Gp p = (CR.realSubspace d).comap (Θ (p, 0)).toLinearMap := ⟨_, fun _ => rfl⟩
  have hGmem : ∀ p w, w ∈ Gp p ↔ ∀ k, (Θ (p, 0) w k).im = 0 := fun p w => by
    rw [hGp]; rfl
  have hpath : ∀ {γ : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ γ →
      (∀ s, γ s ∈ triangleStrip ∧ ((γ s).1 = 0 ∨ (γ s).1 = 1)) →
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
      p ∈ triangleStrip → InTorus c' p → ∃ σ : Fin d → Circle,
        q (fun i => c' i (σ i)) = Φ (p, 0) ∧ ∀ w, w ∈ Gp p ↔
          ∃ δ : Fin d → ℝ, torusVector q c' σ (fun k => (δ k : ℂ)) =
            (fibreDeriv Φ (p, 0) * Θ (p, 0)) w := by
    intro c' hc' p hp hin
    obtain ⟨-, σ, hσ, hiff⟩ := hfacts hc' hp hin 0 h0 fun k => by simp
    refine ⟨σ, hσ, fun w => ?_⟩
    rw [← hiff, hGmem]
    refine ⟨fun hw => ⟨_, hw, rfl⟩, fun ⟨u, hu, he⟩ => ?_⟩
    have := (h.isInvertible _ (h.zero_mem hp)).bijective.1
      (show fibreDeriv Φ (p, 0) u = fibreDeriv Φ (p, 0) (Θ (p, 0) w) from he)
    subst this
    exact hu
  -- the angles
  have hang : ∀ {c₁ c₀ : Fin d → Circle → S}, IsCurveFamily c₁ → IsCurveFamily c₀ →
      Crosses c₁ c₀ → ∀ {z : X} {K : RealLinearMaps d}, IsUnit K → Commute K (mulI d) →
      ∀ {P₀ P₁ : ℝ → ℝ × ℝ} {l : Filter ℝ} [l.NeBot],
      (∀ᶠ s in l, P₀ s ∈ triangleStrip ∧ InTorus c₀ (P₀ s) ∧ Φ (P₀ s, 0) = z ∧
        fibreDeriv Φ (P₀ s, 0) * Θ (P₀ s, 0) = K) →
      (∀ᶠ s in l, P₁ s ∈ triangleStrip ∧ InTorus c₁ (P₁ s) ∧ Φ (P₁ s, 0) = z ∧
        fibreDeriv Φ (P₁ s, 0) * Θ (P₁ s, 0) = K) →
      ∃ (θ : Fin d → ℝ) (Θz : ℝ),
        HasEndAngles (fun s => Gp (P₀ s)) (fun s => Gp (P₁ s)) l θ ∧
        IsCornerAngle q (fun k => range (c₁ k)) (fun k => range (c₀ k)) z Θz ∧
        ∑ k, θ k = d * π - Θz := by
    intro c₁ c₀ hc₁ hc₀ hcr z K hK hKI P₀ P₁ l _ hev₀ hev₁
    have hσe : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → ∀ {P : ℝ → ℝ × ℝ},
        (∀ᶠ s in l, P s ∈ triangleStrip ∧ InTorus c' (P s) ∧ Φ (P s, 0) = z ∧
          fibreDeriv Φ (P s, 0) * Θ (P s, 0) = K) →
        ∃ σ : Fin d → Circle, q (fun i => c' i (σ i)) = z ∧ ∀ᶠ s in l, ∀ w, w ∈ Gp (P s) ↔
          ∃ δ : Fin d → ℝ, torusVector q c' σ (fun k => (δ k : ℂ)) = K w := by
      intro c' hc' P hev
      obtain ⟨s₀, hs₀⟩ := hev.exists
      obtain ⟨σ, hσ, -⟩ := hFmem hc' hs₀.1 hs₀.2.1
      refine ⟨σ, hσ.trans hs₀.2.2.1, hev.mono fun s hs w => ?_⟩
      obtain ⟨σ', hσ', hiff⟩ := hFmem hc' hs.1 hs.2.1
      have : σ' = σ := (isClosedEmbedding_torus hq hfib hc').injective
        (hσ'.trans (hs.2.2.1.trans (hσ.trans hs₀.2.2.1).symm))
      rw [hiff w, this, hs.2.2.2]
    obtain ⟨σ₀, hσ₀, hF₀⟩ := hσe hc₀ hev₀
    obtain ⟨σ₁, hσ₁, hF₁⟩ := hσe hc₁ hev₁
    exact exists_endAngles hq hfib hbij hc₁ hc₀ hcr hσ₁ hσ₀
      (ContinuousLinearMap.isUnit_iff_bijective.1 hK).1
      (fun w => DFunLike.congr_fun hKI.eq w) hF₀ hF₁
  have hTp : 0 < T₀ := by linarith
  have hat : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ t, T₀ ≤ t → ((j, t) : ℝ × ℝ) ∈ triangleStrip ∧
      Φ ((j, t), 0) = v ∧ fibreDeriv Φ ((j, t), 0) * Θ ((j, t), 0) = Kv := fun hj t ht => by
    have hm := hpt hj fun _ => (hTp.trans_le ht).ne'
    exact ⟨hm, h.zero_pos _ (h.zero_mem hm) (by simp only; linarith), (hFrK _ hm).1 ht⟩
  obtain ⟨θv, Θv, hθv, hcv, hsv⟩ := hang ha hc hac hKv.1 hKv.2
    (P₀ := fun t => (0, t)) (P₁ := fun t => (1, t)) (l := atTop) (z := v)
    ((eventually_ge_atTop T₀).mono fun t ht => ⟨(hat (Or.inl rfl) t ht).1,
      hinu t (hTp.trans_le ht), (hat (Or.inl rfl) t ht).2⟩)
    ((eventually_ge_atTop T₀).mono fun t ht => ⟨(hat (Or.inr rfl) t ht).1,
      hin1 t, (hat (Or.inr rfl) t ht).2⟩)
  have hbot : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ t, t ≤ -T₀ → ((j, t) : ℝ × ℝ) ∈ triangleStrip ∧
      Φ ((j, t), 0) = x ∧ fibreDeriv Φ ((j, t), 0) * Θ ((j, t), 0) = Kx := fun hj t ht => by
    have hm := hpt hj fun _ => (ht.trans_lt (neg_lt_zero.2 hTp)).ne
    exact ⟨hm, h.zero_neg _ (h.zero_mem hm) (by simp only; linarith), (hFrK _ hm).2.1 ht⟩
  obtain ⟨θx, Θx, hθx, hcx, hsx⟩ := hang ha hb hab hKx.1 hKx.2
    (P₀ := fun t => (0, t)) (P₁ := fun t => (1, t)) (l := atBot) (z := x)
    ((eventually_le_atBot (-T₀)).mono fun t ht => ⟨(hbot (Or.inl rfl) t ht).1,
      hinl t (ht.trans_lt (neg_lt_zero.2 hTp)), (hbot (Or.inl rfl) t ht).2⟩)
    ((eventually_le_atBot (-T₀)).mono fun t ht => ⟨(hbot (Or.inr rfl) t ht).1,
      hin1 t, (hbot (Or.inr rfl) t ht).2⟩)
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep T₀
  have hcor : ∀ τ : ℝ, τ ≠ 0 → |τ| < δ → ((0, τ) : ℝ × ℝ) ∈ triangleStrip ∧
      Φ ((0, τ), 0) = y ∧ fibreDeriv Φ ((0, τ), 0) * Θ ((0, τ), 0) = Ky := fun τ hτ hτd => by
    have hm := hpt (Or.inl rfl) fun _ => hτ
    have hlt := hdeep _ hm (by simpa [Prod.norm_def] using hτd)
    exact ⟨hm, h.zero_corner _ hm (by linarith), (hFrK _ hm).2.2 hlt.le⟩
  have hexp : ∀ᶠ s in (atBot : Filter ℝ), Real.exp s < δ :=
    Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hδ)
  obtain ⟨θy, Θy, hθy, hcy, hsy⟩ := hang hb hc hbc hKy.1 hKy.2
    (P₀ := fun s => (0, Real.exp s)) (P₁ := fun s => (0, -Real.exp s)) (l := atBot) (z := y)
    (hexp.mono fun s hs => by
      obtain ⟨h1, h2⟩ := hcor _ (Real.exp_pos s).ne' (by rwa [Real.abs_exp])
      exact ⟨h1, hinu _ (Real.exp_pos s), h2⟩)
    (hexp.mono fun s hs => by
      obtain ⟨h1, h2⟩ := hcor _ (neg_lt_zero.2 (Real.exp_pos s)).ne
        (by rwa [abs_neg, Real.abs_exp])
      exact ⟨h1, hinl _ (neg_lt_zero.2 (Real.exp_pos s)), h2⟩)
  -- the gauge
  obtain ⟨aa, ab', ac', G, Pv, Px, Py, φv, φx, φy, T₁, hargA, hargB, hargC, hGs, hG, hG1, hG0,
    hGend, hPv, hPx, hPy, hφ, hsum⟩ := Punctured.exists_punctured_gauge hd
      (Fa := fun t => Gp (1, t)) (F := fun t => Gp (0, t))
      (hpath (contDiff_const.prodMk contDiff_id) fun t =>
        ⟨hpt (Or.inr rfl) fun h => absurd h one_ne_zero, Or.inr rfl⟩)
      (hpath (contDiff_const.prodMk Real.contDiff_exp) fun s =>
        ⟨hpt (Or.inl rfl) fun _ => (Real.exp_pos s).ne', Or.inl rfl⟩)
      (hpath (contDiff_const.prodMk (contDiff_neg.comp contDiff_id).exp.neg) fun s =>
        ⟨hpt (Or.inl rfl) fun _ => (neg_lt_zero.2 (Real.exp_pos _)).ne, Or.inl rfl⟩)
      hθv hθx hθy
  set T := max T₀ T₁ with hT
  have hTT₀ : T₀ ≤ T := le_max_left _ _
  have hTT₁ : T₁ ≤ T := le_max_right _ _
  obtain ⟨Q, hQ⟩ : ∃ Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d, ∀ z, Q z = Θ z * G z.1 :=
    ⟨_, fun _ => rfl⟩
  have hGT : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T₁ p p' → G p = G p' := by
    intro p hp p' hp' he
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [(hGend p hp).1 h1, (hGend p' hp').1 h2, h3]
    · rw [(hGend p hp).2.1 h1, (hGend p' hp').2.1 h2, h3]
    · rw [(hGend p hp).2.2 h1, (hGend p' hp').2.2 h2, h3]
  have hQK : ∀ {p : ℝ × ℝ} {K P : RealLinearMaps d}, p ∈ triangleStrip →
      fibreDeriv Φ (p, 0) * Θ (p, 0) = K → G p = P →
      Q (p, 0) = Ring.inverse (fibreDeriv Φ (p, 0)) * K * P := fun {p K P} hp hK hP => by
    rw [hQ, ← hK, ← mul_assoc, Ring.inverse_mul_cancel _
      (isUnit_of_isInvertible (h.isInvertible _ (h.zero_mem hp))), one_mul, ← hP]
  refine ⟨Q, T, φv, φx, φy, lt_of_lt_of_le (by linarith) hTT₀, ?_, fun z hz => ?_,
    fun p hp p' hp' he w => ?_, fun p hp hp' w hw hwr u => ?_, hφ, fun s hs t φ htφ J => ?_,
    fun s hs t ht x₀ hx₀ J hJ => ?_, fun u ξ hu hξ => ?_⟩
  · exact (hΘs.clm_comp (hGs.comp contDiffOn_fst fun z hz => hz.1)).congr fun z _ => hQ z
  · obtain ⟨hu1, hu2⟩ := hΘ z hz
    obtain ⟨hg1, hg2⟩ := hG z.1 hz.1
    refine ⟨hQ z ▸ hu1.mul hg1, ?_⟩
    rw [hQ, mul_assoc, hg2.eq, ← mul_assoc, hu2, mul_assoc]
  · rw [hQ, hQ, hΘT p hp p' hp' (he.mono hTT₀) w, hGT p hp p' hp' (he.mono hTT₁)]
  · rw [hQ]
    refine (hΘe p hp hp' w hw hwr (G p u)).trans ((hGmem p (G p u)).symm.trans ?_)
    obtain ⟨p₁, p₂⟩ := p
    rcases hp' with he | he <;> simp only at he <;> subst he
    · exact hG0 p₂ (fun e => hp.2 (by simp [e])) u
    · exact hG1 p₂ u
  · have hτ : HasFDerivAt (fun p : ℝ × ℝ => p) (planeMul 1) (s, t) := by
      refine (hasFDerivAt_id (s, t)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      simp [planeMul, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]
    have hne : t ≠ 0 := fun e => by
      rcases htφ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    have hm : ∀ a ∈ Icc (0 : ℝ) 1, ((a, t) : ℝ × ℝ) ∈ triangleStrip := fun a ha =>
      ⟨⟨ha, trivial⟩, fun e => hne (congrArg Prod.snd (mem_singleton_iff.1 e))⟩
    have hstat : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
        (fun t' => Φ ((s, t'), w)) =ᶠ[𝓝 t] fun _ => Φ ((s, t), w) := by
      filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) h.radius_pos] with w hw
      have hwV : ((s, t), w) ∈ V := h.subset_source (mk_mem_prod (hm s hs) hw)
      rcases htφ with ⟨h1, -⟩ | ⟨h1, -⟩
      · filter_upwards [lt_mem_nhds (show R < t by linarith)] with t' ht'
        exact (h.static_pos ((s, t), w) t' hwV (by simp only; linarith) ht').2.symm
      · filter_upwards [gt_mem_nhds (show t < -R by linarith)] with t' ht'
        exact (h.static_neg ((s, t), w) t' hwV (by simp only; linarith) ht').2.symm
    obtain ⟨K, P, z, hP, hf⟩ : ∃ (K : RealLinearMaps d) (P : ℝ → RealLinearMaps d) (z : X),
        (∀ x, ∃ P', HasDerivAt P P' x ∧ ∀ u, P' u = P x fun k => (φ k * Complex.I) * u k) ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ((a, t), (0 : Fin d → ℂ)) ∈ V ∧ Φ ((a, t), 0) = z ∧
          Q ((a, t), 0) = Ring.inverse (fibreDeriv Φ ((a, t), 0)) * K * P a := by
      rcases htφ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨Kv, Pv, v, hPv, fun a ha => ⟨h.zero_mem (hm a ha),
          h.zero_pos _ (h.zero_mem (hm a ha)) (by simp only; linarith),
          hQK (hm a ha) ((hFrK _ (hm a ha)).1 (hTT₀.trans h1))
            ((hGend _ (hm a ha)).1 (hTT₁.trans h1))⟩⟩
      · exact ⟨Kx, Px, x, hPx, fun a ha => ⟨h.zero_mem (hm a ha),
          h.zero_neg _ (h.zero_mem (hm a ha)) (by simp only; linarith),
          hQK (hm a ha) ((hFrK _ (hm a ha)).2.1 (by simp only; linarith))
            ((hGend _ (hm a ha)).2.1 (by simp only; linarith))⟩⟩
    obtain ⟨Q', B, h1, h2, h3⟩ := exists_end_equation h.isOpen_source h.contMDiffOn h.isInvertible
      hP hs hτ hf hstat J (Or.inl (by simp))
    exact ⟨Q', B, h1, by simpa [Punctured.cornerFactor_apply] using h2, h3⟩
  · subst hx₀
    have hneg : t < 0 := by linarith
    have hm : ∀ a ∈ Icc (0 : ℝ) 1, holoMap (cornerInv 0) (a, t) ∈ triangleStrip ∧
        cornerCoord (holoMap (cornerInv 0) (a, t)) = (a, t) := fun a ha =>
      ⟨(cornerInv_point (w := (a, t)) ha hneg).1, (cornerInv_point (w := (a, t)) ha hneg).2.1⟩
    refine exists_end_equation (K := Ky) (P := Py) (z := y) h.isOpen_source h.contMDiffOn
      h.isInvertible hPy hs (hasFDerivAt_cornerInv_point (w := (s, t)) hneg)
      (fun a ha => ?_) ?_ J (Or.inr hJ)
    · obtain ⟨hma, hca⟩ := hm a ha
      exact ⟨h.zero_mem hma, h.zero_corner _ hma (by rw [hca]; simp only; linarith),
        hQK hma ((hFrK _ hma).2.2 (by rw [hca]; simp only; linarith))
          (((hGend _ hma).2.2 (by rw [hca]; simp only; linarith)).trans (by rw [hca]))⟩
    · obtain ⟨hms, hcs⟩ := hm s hs
      filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) h.radius_pos] with w hw
      filter_upwards [gt_mem_nhds (show t < -R by linarith)] with t' ht'
      obtain ⟨hm', hc', -⟩ := cornerInv_point (w := (s, t')) hs (show t' < 0 by linarith)
      refine ((h.static_corner (_, w) _ (h.subset_source (mk_mem_prod hms hw)) hms hm'
        (by rw [hcs]; simp only; linarith) (by rw [hc']; exact ht') (by rw [hcs, hc'])).2).symm
  · obtain ⟨u₀, hu₀, hu₀w, hhom⟩ := h.exists_zero_triangle hu hξ
    obtain ⟨μ₁, hμ₁, huniq⟩ :=
      Polygon.exists_triangleIndex_family hq hfib hbij ha hb hc hab hbc hac hhom
    obtain ⟨μ₂, hμ₂, -⟩ := Polygon.exists_triangleIndex_family hq hfib hbij ha hb hc hab hbc hac
      (ContinuousMap.HomotopicWith.refl u hu)
    have hsame := huniq μ₂ hμ₂
    subst hsame
    have hval : π * μ₂ = aa - ab' - ac' + Θv - Θx - Θy := by
      refine Polygon.pi_mul_triangleIndex_eq_of_frame hq hfib hbij (w := fun p => Φ (p, 0))
        (F := fun p => fibreDeriv Φ (p, 0) * Θ (p, 0)) (T := T₀) (Kv := Kv) (Kx := Kx) (Ky := Ky)
        ha hb hc hab hbc hac hFrI (fun z₀ p hp hp₀ => ?_) (fun p hp => ?_)
        (Fa := fun t => Gp (1, t)) (F' := fun t => Gp (0, t))
        (fun t => hFmem ha (hpt (Or.inr rfl) fun h => absurd h one_ne_zero) (hin1 t))
        (fun t ht => hFmem hb (hpt (Or.inl rfl) fun _ => ht.ne) (hinl t ht))
        (fun t ht => hFmem hc (hpt (Or.inl rfl) fun _ => ht.ne') (hinu t ht))
        hargA hargB hargC hu₀ hu₀w hcx hcy hcv hμ₁
      · set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z₀).source
        have hUo : IsOpen U := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
          (chartAt (Fin d → ℂ) z₀).open_source
        have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ ∘ Φ) U :=
          contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
            (h.contMDiffOn.mono inter_subset_left) fun w hw => hw.2)
        have hpU : ((p, 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ U := ⟨h.zero_mem hp, hp₀⟩
        have hc0 : Continuous fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)) := by fun_prop
        have h1 : ContinuousAt (fun p' : ℝ × ℝ => (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ ∘ Φ)
            (p', 0)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) p :=
          ContinuousAt.comp (f := fun p' : ℝ × ℝ => ((p', 0) : (ℝ × ℝ) × (Fin d → ℂ)))
            ((((hgs.fderiv_of_isOpen hUo (m := ∞) le_rfl).clm_comp
                contDiffOn_const).continuousOn).continuousAt
              (hUo.mem_nhds hpU)) hc0.continuousAt
        have h2 : ContinuousWithinAt (fun p' => Θ (p', 0)) triangleStrip p :=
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
          (mdifferentiableAt_of_contMDiffOn h.isOpen_source h.contMDiffOn hp'U.1) hp'U.2 _).trans ?_
        rw [mfderiv_extChartAt_eq_change hp'U.2]
        rfl
      · have hz := h.zero_mem hp
        exact ⟨fun ht => ⟨(hFrK p hp).1 ht, h.zero_pos p hz (by linarith)⟩,
          fun ht => ⟨(hFrK p hp).2.1 ht, h.zero_neg p hz (by linarith)⟩,
          fun ht => ⟨(hFrK p hp).2.2 ht, h.zero_corner p hp (by linarith)⟩⟩
    have hμeq : ((μ₂ + d : ℤ) : ℝ) =
        ((∑ k, ⌊φv k / π⌋ - ∑ k, ⌊φx k / π⌋ - ∑ k, ⌊φy k / π⌋ : ℤ) : ℝ) := by
      rw [hsum, eq_div_iff Real.pi_ne_zero, hsv, hsx, hsy]
      push_cast
      linear_combination hval
    have hμeq' : μ₂ + d = ∑ k, ⌊φv k / π⌋ - ∑ k, ⌊φx k / π⌋ - ∑ k, ⌊φy k / π⌋ := by
      exact_mod_cast hμeq
    intro μ
    refine ⟨fun hμ => ?_, fun hμ => ?_⟩
    · rw [huniq μ hμ]
      omega
    · rwa [show μ = μ₂ by omega]

/-- **The index bridge of a triangle in the symmetric product.** In every chart family along a
triangle of the tori of three families of curves that cross pairwise there is a frame with the
properties of `exists_triangle_bridge_model`. -/
theorem exists_triangle_bridge [Nonempty S] (hd : 1 ≤ d) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) {x y v : SymmetricProductSpace S d}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
    (h : IsTriangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v Φ Ψ V W ρ R) (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (φv φx φy : Fin d → ℝ),
      R < T ∧ ContDiffOn ℝ ∞ Q (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ z ∈ triangleStrip ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z) ∧
      (∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
        ∀ w, Q (p, w) = Q (p', w)) ∧
      (∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (w k).im = 0) → ∀ u, (∀ k, (Q (p, w) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k, ∀ n : ℤ, φv k ≠ n * π ∧ φx k ≠ n * π ∧ φy k ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin d → ℝ), T ≤ t ∧ φ = φv ∨ t ≤ -T ∧ φ = φx →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => chartB Φ J ((s, t), w)) B 0 ∧
          ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (φ k * Complex.I) * u k) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv 0) (s, t) →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ w u, flatPath J x₀.1 w (flatPath J x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps d,
          HasDerivWithinAt (fun a => Q (holoMap (cornerInv 0) (a, t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (x₀, w))
            (cornerDeriv 0 (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ J (x₀, w))) B 0 ∧
          ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (φy k * Complex.I) * u k) ∧
      ∀ (u : {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) //
          IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
            (torus fun k => range (c k)) x y v u}) (ξ : ℝ × ℝ → Fin d → ℂ),
        IsTriangleSection Φ ρ ξ u.1 → ∀ μ : ℤ,
          IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
            (Quot.mk _ u : TriangleClass (torus fun k => range (a k))
              (torus fun k => range (b k)) (torus fun k => range (c k)) x y v) μ ↔
          μ = ∑ k, ⌊φv k / π⌋ - ∑ k, ⌊φx k / π⌋ - ∑ k, ⌊φy k / π⌋ - d := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨Q, T, φv, φx, φy, hT, hQs, hQ, hQT, hQe, hφ, hend, hcor, hidx⟩ :=
    exists_triangle_bridge_model SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hd ha hb hc hab hbc hac h hr0 hr
  refine ⟨Q, T, φv, φx, φy, hT, hQs, hQ, hQT, hQe, hφ, hend, hcor, fun u ξ hξ μ => ?_⟩
  rw [← hidx u.1 ξ u.2 hξ μ]
  refine ⟨fun hμ => ?_, fun hμ => ⟨u.1, u.2, rfl, hμ⟩⟩
  obtain ⟨ν, hν, huniq⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
    (Quot.mk _ u : TriangleClass (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) x y v)
  obtain ⟨μ', hμ', -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u.1 u.2)
  rw [(huniq μ hμ).trans (huniq μ' ⟨u.1, u.2, rfl, hμ'⟩).symm]
  exact hμ'

end FloerAnalysis
