/-
The framed strip along the section of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport

/-!
# The framed strip along the section of a triangle

The section of a smooth triangle of a multi-diagram in a chart family is smooth off the origin and
tends to zero with its derivative in the three ends.  So along it the scaled structures of a family
over the triangle, in a frame with prescribed derivative at the three vertices, are a framed strip,
and the frame and its inverse change frames of sections.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_hasPuncturedDecay_rep`: the decay of the section.
* `FloerAnalysis.MultiAnalyticData.isFramedStrip_triangle`: the framed strip and the gauge.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

/-- Decay only depends on the values on the punctured strip. -/
theorem Punctured.HasPuncturedDecay.congr {d : ℕ} {K k : ℝ} {f g : ℝ × ℝ → Fin d → ℂ}
    (hg : Punctured.HasPuncturedDecay {0} K k g) (he : EqOn f g triangleStrip) :
    Punctured.HasPuncturedDecay {0} K k f := by
  have heq : EqOn f g (Punctured.puncturedStrip ({0} : Finset ℝ)) := puncturedStrip_zero ▸ he
  refine ⟨hg.contDiffOn.congr heq, fun x hx hx' => heq hx ▸ hg.edge_mem x hx hx',
    fun x hx hfar => ?_, fun c hc y hy hexp => ?_⟩
  · have hx' : x ∈ triangleStrip := puncturedStrip_zero ▸ hx
    have hev : f =ᶠ[𝓝[strip] x] g := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds hx'.2)] with z hz hz'
      exact he ⟨hz, hz'⟩
    rw [heq hx, hev.fderivWithin_eq (he hx')]
    exact hg.main_le x hx hfar
  · have hlt : Real.exp (2 * Real.pi * y.2) < 1 / 12 := hexp.trans_lt (by norm_num)
    have hpt : ∀ {z : ℝ × ℝ}, z ∈ strip → Real.exp (2 * Real.pi * z.2) < 1 / 12 →
        f (holoMap (cornerInv c) z) = g (holoMap (cornerInv c) z) := fun hz hz' =>
      heq (Punctured.cornerInv_closed_point isSpaced_zero ⟨c, hc⟩ hz.1 hz').1
    have hev : (fun w => f (holoMap (cornerInv c) w)) =ᶠ[𝓝[strip] y]
        fun w => g (holoMap (cornerInv c) w) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Punctured.isOpen_deep.mem_nhds hlt)] with z hz hz'
      exact hpt hz hz'
    rw [hpt hy hlt, hev.fderivWithin_eq (hpt hy hlt)]
    exact hg.corner_le c hc y hy hexp

namespace IsTriangleEnd

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Je : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {T : ℝ} {l : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ}

/-- An end of a family over the triangle is an end of the strip without the origin. -/
theorem isStripEnd (he : IsTriangleEnd J Je T l U W κ θ) :
    IsStripEnd triangleStrip (fun q => J (trianglePoint q)) Je l U W κ θ :=
  ⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin, he.isOpen, he.mem, he.point, he.hasFDerivAt,
    he.contDiffOn, he.family, he.differentiable, he.tendsto⟩

/-- A chart family along a triangle is static in its ends. -/
theorem isStaticChart (he : IsTriangleEnd J Je T l U W κ θ) {Tα Tβ Tγ : Set X} {x y v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W₀ ρ R) (hT : R < T) :
    IsStaticChart Φ V ρ triangleStrip U W where
  radius_pos := h.radius_pos
  isOpen_source := h.isOpen_source
  subset_source := h.subset_source
  contMDiffOn := h.contMDiffOn
  isInvertible := h.isInvertible
  static s hs t ht t' ht' _ hv :=
    have h1 := h.endEquiv_static hT (he.point (s, t) ⟨hs, ht⟩).1 (he.point (s, t') ⟨hs, ht'⟩).1
      (he.endEquiv s hs t ht t' ht') hv
    ⟨h1.1, h1.2.1⟩

end IsTriangleEnd

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T' : ℝ} {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T' J)
  {x y v : SymmetricProductSpace D.Surface D.d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x y v Φ Ψ V W₀ ρ R)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}

include Δ hij hjl hil hab hbc hac hJ h in
/-- **The section of a smooth triangle** is smooth off the origin and decays in the three ends. -/
theorem exists_hasPuncturedDecay_rep
    (hs : IsSmoothTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) J x y v u)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ContDiffOn ℝ ∞ (Punctured.rep ξ) triangleStrip ∧
      ∃ K k, 0 < k ∧ Punctured.HasPuncturedDecay {0} K k (Punctured.rep ξ) := by
  have heq : EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u q)) triangleStrip := fun q hq =>
    (h.inverse_stripForm hξ hq).2.symm
  refine ⟨((h.contMDiffOn_inverse.comp
    (contMDiffOn_id.prodMk (contMDiffOn_stripForm_triangle hs.2.1))
    fun q hq => (h.inverse_stripForm hξ hq).1).contDiffOn).congr heq, ?_⟩
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection h hξ
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  obtain ⟨mx, my, mv⟩ := hs.1.vertices_mem_inter
  obtain ⟨-, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hJ (x := ⟨x, mx⟩)
    (y := ⟨y, my⟩) (v := ⟨v, mv⟩) (ψ := Quot.mk _ ⟨u, hs.1⟩)
    ⟨hs.1, rfl, hs.2.1.mono hball, hs.2.2⟩
  rw [← stripForm_eq_cornerForm] at hx hv
  obtain ⟨K, hK, hpc⟩ := exists_isPieceTriangle (he i l hil).contMDiff hs.2.1 hx hy hv
  obtain ⟨K', -, hdecay⟩ := h.exists_piece_decay (he i l hil) hK hr
  exact ⟨K', 1 / K, one_div_pos.2 hK, (hdecay u hs.1 hs.2.1 hpc fun q hq =>
    ⟨(h.inverse_stripForm hξ hq).1, (h.inverse_stripForm hξ hq).2.symm ▸ hle q⟩).congr heq⟩

variable {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d} {f : ℝ × ℝ → Fin D.d → ℂ}
  {T r r' : ℝ} (hRT : R < T) (hQ : IsStripFrame triangleStrip Φ Q f ρ r r')
  (hQT : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' → ∀ w, Q (p, w) = Q (p', w))
  {φv φx φy : Fin D.d → ℝ}
  (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin D.d → ℝ), T ≤ t ∧ φ = φv ∨ t ≤ -T ∧ φ = φx →
    ∀ Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
    ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => chartB Φ Jp ((s, t), w)) B 0 ∧
      ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (φ k * Complex.I) * u k)
  (hcor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv 0) (s, t) →
    ∀ Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
    (∀ w u, flatPath Jp x₀.1 w (flatPath Jp x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (holoMap (cornerInv 0) (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ Jp (x₀, w))
        (cornerDeriv 0 (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ Jp (x₀, w))) B 0 ∧
      ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (φy k * Complex.I) * u k)

include h in
/-- On each edge a chart family has one of the three tori as the real vectors. -/
theorem exists_edge_torus {q : ℝ × ℝ} (hq : q ∈ triangleStrip) (he : q.1 = 0 ∨ q.1 = 1) :
    ∃ m : Fin N, ∀ w ∈ ball (0 : Fin D.d → ℂ) ρ, w ∈ realVectors D.d →
      Φ (q, w) ∈ torus (range ∘ D.curve m) := by
  obtain ⟨a, b⟩ := q
  rcases he with h0 | h1
  · obtain rfl : a = 0 := h0
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact ⟨j, fun w hw => (h.edge_lower b hb w hw).2⟩
    · exact absurd rfl hq.2
    · exact ⟨l, fun w hw => (h.edge_upper b hb w hw).2⟩
  · obtain rfl : a = 1 := h1
    exact ⟨i, fun w hw => (h.edge_one b w hw).2⟩

include Δ hab hbc hac hJ h hRT hQ hQT hend hcor in
/-- **The three ends along a section**: turned ends of the scaled structures and limits of the
frame. -/
theorem exists_triangle_ends
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    {K k : ℝ} (hk : 0 < k) (hf : Punctured.HasPuncturedDecay {0} K k f) :
    ((∃ Jl, Punctured.IsTurnedEnd atTop φv
        (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f)
        (stripTerm Φ Q (fun q => J (trianglePoint q)) f) Jl) ∧
      (∃ Jl, Punctured.IsTurnedEnd atBot φx
        (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f)
        (stripTerm Φ Q (fun q => J (trianglePoint q)) f) Jl) ∧
      ∃ Jl, Punctured.IsTurnedEnd atBot φy
        (Punctured.cornerPull 0 (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f))
        (Punctured.cornerPullTerm 0
          (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f)
          (stripTerm Φ Q (fun q => J (trianglePoint q)) f)) Jl) ∧
      Punctured.HasFrameLimits atTop (fun q => Q (q, f q)) ∧
      Punctured.HasFrameLimits atBot (fun q => Q (q, f q)) ∧
      Punctured.HasFrameLimits atBot fun w =>
        Q (holoMap (cornerInv 0) w, f (holoMap (cornerInv 0) w)) := by
  have hJn : ∀ c ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J c :=
    fun c hc => (hJ.2.1 c hc).1.2
  have hJc := fun x₀ => contDiffOn_coefficients_family hJ.1 x₀
  have hpath : ∀ {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P →
      (∀ σ ∈ Icc (0 : ℝ) 1,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => P σ) ∧
      ∀ x₀, ContDiffOn ℝ ∞
        (fun q : ℝ × (Fin D.d → ℂ) => coefficients (fun _ => P q.1) x₀ (0, q.2))
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) := fun hP =>
    ⟨fun σ hσ => isNearlySymmetricPathFor_const hP hσ,
      fun x₀ => contDiffOn_coefficients_family hP.1.2 x₀⟩
  have hedge := fun q hq he => exists_edge_torus h (q := q) hq he
  obtain ⟨mx, my, mv⟩ := hu.vertices_mem_inter
  have hlim := fun s : ℝ => hf.tendsto_zero hk s
  have hJs : ∀ q ∈ triangleStrip, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      Δ.nearDiagonal Δ.metric fun _ => J (trianglePoint q) := fun q hq =>
    hJn _ (trianglePoint_mem hq)
  have hJcs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin D.d → ℂ) =>
      coefficients (fun _ => J (trianglePoint q.1)) x₀ (0, q.2))
      (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) := fun x₀ =>
    (hJc x₀).comp (f := fun b : (ℝ × ℝ) × (Fin D.d → ℂ) => (trianglePoint b.1, b.2))
      (((contDiffOn_trianglePoint.mono sdiff_subset).comp contDiffOn_fst
      fun b hb => hb.1).prodMk contDiffOn_snd) fun b hb => ⟨trianglePoint_mem hb.1, hb.2⟩
  have hQe : ∀ {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ} {l' : Filter ℝ} {U : Set ℝ}
      {Je}, IsTriangleEnd J Je T l' U W κ θ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ w, Q (W (s, t), w) = Q (W (s, t'), w) :=
    fun he s hs t ht t' ht' => hQT _ (he.point (s, t) ⟨hs, ht⟩).1 _ (he.point (s, t') ⟨hs, ht'⟩).1
      (he.endEquiv s hs t ht t' ht')
  -- the three ends
  set M := max (max T T') 0 with hM
  have hTM : T ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hT'M : T' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have htop := IsTriangleEnd.top (J := J) (le_max_right _ _) hTM hT'M hJ.2.2.2.2
  have hbot := IsTriangleEnd.bot (J := J) (le_max_right _ _) hTM hT'M hJ.2.2.1
  obtain ⟨M', hM'0, hTM', hc⟩ := IsTriangleEnd.corner (J := J) T T' hJ.2.2.2.1
  have htv : M + 1 ∈ Ioi M := lt_add_one M
  have htx : -(M + 1) ∈ Iio (-M) := neg_lt_neg (lt_add_one M)
  have hty : -(M' + 1) ∈ Iio (-M') := neg_lt_neg (lt_add_one M')
  have hbv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin D.d → ℝ),
      T ≤ t ∧ φ = φv ∨ t ≤ -T ∧ φ = φx → ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (id (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor
        (chartA Φ (fun _ => J (trianglePoint (id (s, t)))) (id (s, t), w)) 1
        (chartB Φ (fun _ => J (trianglePoint (id (s, t)))) (id (s, t), w))) B 0 ∧
      ∀ u, Q' u + B (Q (id (s, t), 0) u) = Q (id (s, t), 0) fun k => (φ k * Complex.I) * u k :=
    fun s hs t φ ht => by
      simpa [Punctured.cornerFactor_apply] using
        hend s hs t φ ht fun _ => J (trianglePoint (s, t))
  have hbc' : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (holoMap (cornerInv 0) (a, -(M' + 1)), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor
        (chartA Φ (fun _ => J (trianglePoint (holoMap (cornerInv 0) (s, -(M' + 1)))))
          (holoMap (cornerInv 0) (s, -(M' + 1)), w))
        (cornerDeriv 0 (Complex.equivRealProdCLM.symm
          (holoMap (cornerInv 0) (s, -(M' + 1)))))⁻¹
        (chartB Φ (fun _ => J (trianglePoint (holoMap (cornerInv 0) (s, -(M' + 1)))))
          (holoMap (cornerInv 0) (s, -(M' + 1)), w))) B 0 ∧
      ∀ u, Q' u + B (Q (holoMap (cornerInv 0) (s, -(M' + 1)), 0) u) =
        Q (holoMap (cornerInv 0) (s, -(M' + 1)), 0) fun k => (φy k * Complex.I) * u k :=
    fun s hs => hcor s hs _ (by linarith) _ rfl _ fun w u =>
      (hJn _ (trianglePoint_mem (hc.point (s, -(M' + 1)) ⟨hs, hty⟩).1)).1.1 0
        (left_mem_Icc.2 zero_le_one) w u
  have hzero : ∀ {q : ℝ × ℝ} {l' : Filter ℝ} {U : Set ℝ} {θ : ℝ × ℝ → ℝ} {Je},
      IsTriangleEnd J Je T l' U id (fun _ => 1) θ → q ∈ Icc (0 : ℝ) 1 ×ˢ U →
      (q, (0 : Fin D.d → ℂ)) ∈ V := fun he hq => h.zero_mem (he.point _ hq).1
  have hfv := fun s (_ : s ∈ Icc (0 : ℝ) 1) => (hlim s).1 atTop (Or.inl rfl)
  have hfx := fun s (_ : s ∈ Icc (0 : ℝ) 1) => (hlim s).1 atBot (Or.inr rfl)
  have hfy := fun s (_ : s ∈ Icc (0 : ℝ) 1) => (hlim s).2 0 (Finset.mem_singleton_self 0)
  have hendv := Δ.isTurnedEnd_strip (J := fun q => J (trianglePoint q))
    (htop.isStaticChart h hRT) hQ (hQe htop) hedge
    (hpath hac).1 (hpath hac).2 hJs hJcs htop.isStripEnd htv mv.1
    (fun w hw => h.zero_pos w (hzero htop hw) (by linarith [mem_Ioi.1 hw.2]))
    (φ := φv) (fun s hs => hbv s hs _ _ (Or.inl ⟨by linarith, rfl⟩)) hfv
  have hendx := Δ.isTurnedEnd_strip (J := fun q => J (trianglePoint q))
    (hbot.isStaticChart h hRT) hQ (hQe hbot) hedge
    (hpath hab).1 (hpath hab).2 hJs hJcs hbot.isStripEnd htx mx.1
    (fun w hw => h.zero_neg w (hzero hbot hw) (by linarith [mem_Iio.1 hw.2]))
    (φ := φx) (fun s hs => hbv s hs _ _ (Or.inr ⟨by linarith, rfl⟩)) hfx
  have hendy := Δ.isTurnedEnd_strip (J := fun q => J (trianglePoint q))
    (hc.isStaticChart h hRT) hQ (hQe hc) hedge
    (hpath hbc).1 (hpath hbc).2 hJs hJcs hc.isStripEnd hty my.1
    (fun w hw => h.zero_corner _ (hc.point w hw).1 (by
      have hw0 : w.2 < 0 := by linarith [mem_Iio.1 hw.2]
      rw [(cornerInv_point hw.1 hw0).2.1]
      linarith [mem_Iio.1 hw.2]))
    (φ := φy) hbc' hfy
  have hone : ∀ a : RealLinearMaps D.d, Punctured.cornerFactor a 1 = 1 := fun a =>
    ContinuousLinearMap.ext fun w => by simp [Punctured.cornerFactor_apply]
  refine ⟨⟨⟨fun a => scaledFrame Φ Q a.1 (Jac a.2) (id (a.2, M + 1), 0), ?_⟩,
      ⟨fun a => scaledFrame Φ Q a.1 (Jab a.2) (id (a.2, -(M + 1)), 0), ?_⟩,
      ⟨fun a => scaledFrame Φ Q a.1 (Jbc a.2) (holoMap (cornerInv 0) (a.2, -(M' + 1)), 0),
        hendy⟩⟩, htop.isStripEnd.hasFrameLimits_frame hQ (hQe htop) htv hfv fun s hs =>
      let ⟨Q', _, hQ', _⟩ := hbv s hs _ _ (Or.inl ⟨by linarith, rfl⟩); ⟨Q', hQ'⟩,
    hbot.isStripEnd.hasFrameLimits_frame hQ (hQe hbot) htx hfx fun s hs =>
      let ⟨Q', _, hQ', _⟩ := hbv s hs _ _ (Or.inr ⟨by linarith, rfl⟩); ⟨Q', hQ'⟩,
    hc.isStripEnd.hasFrameLimits_frame hQ (hQe hc) hty hfy fun s hs =>
      let ⟨Q', _, hQ', _⟩ := hbc' s hs; ⟨Q', hQ'⟩⟩
  · simpa [hone] using hendv
  · simpa [hone] using hendx

include Δ hJ h hQ in
/-- **The scaled structures and the term along a section** are smooth, resp. continuous, off the
origin. -/
theorem contDiffOn_triangleStructure :
    ContDiffOn ℝ ∞ (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f)
        (Icc (0 : ℝ) 1 ×ˢ triangleStrip) ∧
      ContinuousOn (stripTerm Φ Q (fun q => J (trianglePoint q)) f) triangleStrip := by
  refine Δ.contDiffOn_stripStructure (J := fun q => J (trianglePoint q))
    h.isOpen_source h.contMDiffOn h.isInvertible h.subset_source
    (fun q hq => (hJ.2.1 _ (trianglePoint_mem hq)).1.2) hQ (fun x₀ =>
      (contDiffOn_coefficients_family hJ.1 x₀).comp
        (f := fun b : (ℝ × ℝ) × (Fin D.d → ℂ) => (trianglePoint b.1, b.2))
        (((contDiffOn_trianglePoint.mono sdiff_subset).comp contDiffOn_fst
          fun b hb => hb.1).prodMk contDiffOn_snd) fun b hb => ⟨trianglePoint_mem hb.1, hb.2⟩)
    (puncturedStrip_zero ▸ Punctured.uniqueDiffOn_puncturedStrip _)
    fun _ _ => Filter.EventuallyEq.rfl

include Δ hab hbc hac hJ h hRT hQ hQT hend hcor in
/-- **The framed strip along a section**, with the frame as gauge. -/
theorem isFramedStrip_triangle
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    {K k : ℝ} (hk : 0 < k) (hf : Punctured.HasPuncturedDecay {0} K k f) :
    Punctured.IsFramedStrip {0} (stripStructure triangleStrip Φ Q (fun q => J (trianglePoint q)) f)
        (stripTerm Φ Q (fun q => J (trianglePoint q)) f) φv φx
        (fun _ => φy) ∧
      Punctured.IsScaledGauge {0} (fun q => Q (q, f q)) ∧
      Punctured.IsScaledGauge {0} fun q => Ring.inverse (Q (q, f q)) := by
  obtain ⟨⟨hv, hx, hy⟩, hgv, hgx, hgy⟩ :=
    Δ.exists_triangle_ends hab hbc hac hJ h hRT hQ hQT hend hcor hu hk hf
  obtain ⟨hK, hB⟩ := Δ.contDiffOn_triangleStructure hJ h hQ
  exact Δ.isFramedStrip_strip (J := fun q => J (trianglePoint q))
    h.isOpen_source h.contMDiffOn h.isInvertible h.subset_source
    (fun q hq => (hJ.2.1 _ (trianglePoint_mem hq)).1.2) hQ puncturedStrip_zero.symm
    (fun q hq he => exists_edge_torus h hq he) hK hB hv hx
    (fun c => by rw [Finset.mem_singleton.1 c.2]; exact hy) hgv hgx
    fun c hc => by rwa [Finset.mem_singleton.1 hc]

end MultiAnalyticData

end FloerAnalysis
