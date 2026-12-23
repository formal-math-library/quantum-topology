/-
The direction of a positive coordinate along a neck, from the two ends of a short piece of it.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.DirectedCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings

/-!
# Directions from endpoints

Along the neck of a configuration glued at a vertex the centred maps form a path.  Where the value
of a form at a point completes the linearisation to a bijection this value is locally injective on
the path, so along an interval it falls as soon as its value at the far end is below that at the
near one.  Thus the sign of the evaluation and a comparison of two maps give the direction of the
positive coordinates.

## Main results

* `FarFloer.Signs.strictAntiOn_of_locally_injOn`: monotonicity from the endpoints.
* `FarFloer.Signs.isGluedWithSign_of_evaluations`: the configuration glued with its sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)

noncomputable section

namespace FarFloer.Signs

/-- A continuous, locally injective function on an interval that ends below its first value is
strictly decreasing. -/
theorem strictAntiOn_of_locally_injOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hloc : ∀ t ∈ Icc a b, ∃ e > 0, InjOn g (Icc a b ∩ Icc (t - e) (t + e))) (h : g b < g a) :
    StrictAntiOn g (Icc a b) := by
  have hinj : InjOn g (Icc a b) := by
    intro s hs t ht hst
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this ht hs hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨c, hc, hextr⟩ := exists_isLocalExtr_Ioo hlt
      (hg.mono (Icc_subset_Icc hs.1 ht.2)) hst
    have hca : c ∈ Ioo a b := ⟨hs.1.trans_lt hc.1, hc.2.trans_le ht.2⟩
    obtain ⟨e, he, hU⟩ := hloc c (Ioo_subset_Icc_self hca)
    rcases hextr with hmin | hmax
    all_goals
      obtain ⟨e', he', hball⟩ :=
        Metric.eventually_nhds_iff.1 (‹∀ᶠ x in 𝓝 c, _›.and (Ioo_mem_nhds hca.1 hca.2))
      set η := min e (e' / 2)
      have hη : 0 < η := lt_min he (half_pos he')
      have hle : η ≤ e := min_le_left _ _
      have hle' : η ≤ e' / 2 := min_le_right _ _
      have hnear : ∀ x ∈ Icc (c - η) (c + η), dist x c < e' := fun x hx => by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hx.1, hx.2]
      have hsub : Icc (c - η) (c + η) ⊆ Icc a b ∩ Icc (c - e) (c + e) := fun x hx =>
        ⟨Ioo_subset_Icc_self (hball (hnear x hx)).2, by linarith [hx.1], by linarith [hx.2]⟩
      have hlo : c - η ∈ Icc (c - η) (c + η) := ⟨le_rfl, by linarith⟩
      have hhi : c + η ∈ Icc (c - η) (c + η) := ⟨by linarith, le_rfl⟩
      have hmid : c ∈ Icc (c - η) (c + η) := ⟨by linarith, by linarith⟩
      have h₁ : _ ≤ _ := (hball (hnear _ hlo)).1
      have h₂ : _ ≤ _ := (hball (hnear _ hhi)).1
      rcases (hg.mono (hsub.trans inter_subset_left)).strictMonoOn_of_injOn_Icc' (by linarith)
        (hU.mono hsub) with hm | hm
      · linarith [hm hlo hmid (by linarith), hm hmid hhi (by linarith)]
      · linarith [hm hlo hmid (by linarith), hm hmid hhi (by linarith)]
  rcases hg.strictMonoOn_of_injOn_Icc' hab hinj with hm | hm
  · rcases hab.eq_or_lt with rfl | hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd h (hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hlt).not_gt
  · exact hm

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)}

/-- In a chart family the value of a form at a point is locally injective at a triangle at whose
section it completes the linearisation to a bijection. -/
theorem exists_nhds_injOn_triangleCoordinate
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
    (hp : 2 < p) (hp' : p ≠ ⊤) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R) {u : A}
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) :
    ∃ N ∈ 𝓝 u, InjOn (fun a => triangleCoordinate Ψ q₀ ℓ (ev a)) N := by
  obtain ⟨g, η, -, -, -, -, hg⟩ := exists_triangle_section_inverse hc hS hp hp' hA hξ hq₀ hb
  refine ⟨_, hg univ univ_mem, fun a ha b hb' he => hA.injective ?_⟩
  obtain ⟨hwa, -⟩ := hA.class_eq a
  obtain ⟨hwb, -⟩ := hA.class_eq b
  exact eq_of_isTriangleSection hwa hwb ha.2 ((congrArg g he) ▸ hb'.2)

/-- **The sign of a configuration from evaluations.**  Let a configuration be glueable at a vertex.
For late lengths `L₀` let there be a chart family, a point and a form, so that at every map spliced
at a length in `[L₀, L₀ + δ]` the form completes the linearisation to a bijection with border of
sign `s`, and is lower at the far end than at the near one.  Then the configuration is glued with
the sign `-s` for the positive coordinates. -/
theorem isGluedWithSign_of_evaluations
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source) {k : Fin 3}
    {U D : C(closedBall (0 : ℂ) 1, X)} (hnode : D (vertexPoint 2) = U (vertexPoint k))
    (hne₁ : ∃ s t, U (vertexReading k s t) ≠ U (vertexPoint (k - 1)))
    (hne₂ : ∃ s t, D (GLUB.stripPointIn s t) ≠ D (vertexPoint 0))
    (hglue : IsVertexGluable ev k U D) {s : ℤ}
    (heval : ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
        IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading k s t)) →
          ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
            IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) ∧
            (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
              (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) ∧
            o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 L₀ (fun s t => ev a (vertexReading k s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading k s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a)) :
    IsGluedWithSign ev k U D (positiveTriangleCoordinates o p K ψ ev) (-s) := by
  obtain ⟨Φc, hΦ, hex, huniq⟩ := hglue
  obtain ⟨L, e, he, hLc, heq, hnear⟩ := exists_centred_length hA.continuous
    (π := vertexReading k) (f₁ := fun s t => U (vertexReading k s t))
    (f₂ := fun s t => D (GLUB.stripPointIn s t))
    (hasLimits_vertexReading U k) (hnode ▸ hasLimits_stripPointIn D) hne₁ hne₂
    (U.continuous.comp (continuous_vertexReading k))
    (D.continuous.comp GLUB.continuous_stripPointIn) hΦ
  obtain ⟨εU, hεU, TU, huniq'⟩ := huniq
  obtain ⟨εd, hεd, δ, hδ, Td, hdata⟩ := heval
  set εg : ℝ := min εd εU
  have hεg : 0 < εg := lt_min hεd hεU
  -- the open piece of the curve on which the length is injective
  obtain ⟨ε₀, hε₀, hn₀⟩ := hnear εg hεg (max Td TU)
  set ε₁ : ℝ := min ε₀ e
  have hε₁ : 0 < ε₁ := lt_min hε₀ he
  set N : Set A := {a | IsNearVertex (fun s t => U (vertexReading k s t))
    (fun s t => D (GLUB.stripPointIn s t)) ε₁ fun s t => ev a (vertexReading k s t)}
  have hN : IsOpen N := isOpen_isNearVertex hA.continuous (vertexReading k) _ _ ε₁
  have hn : ∀ a ∈ N, max Td TU < L a ∧ GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) εg 0 (L a) (fun s t => ev a (vertexReading k s t)) ∧
      Φc a (L a) = 0 := fun a ha => hn₀ a (IsNearVertex.mono ha hε₁ (min_le_left _ _))
  have hLi : InjOn L N := fun a ha b hb hab => by
    obtain ⟨hT, hsa, h0a⟩ := hn a ha
    obtain ⟨-, hsb, h0b⟩ := hn b hb
    rw [← hab] at hsb h0b
    exact huniq' _ ((le_max_right _ _).trans_lt hT) a b (hsa.mono hεg (min_le_right _ _)) h0a
      (hsb.mono hεg (min_le_right _ _)) h0b
  have hLc' : ContinuousOn L N :=
    hLc.mono fun a ha => IsNearVertex.mono ha hε₁ (min_le_right _ _)
  obtain ⟨TE, hTE⟩ := hex (ε₁ / 2) (half_pos hε₁)
  have hsurj : ∀ T > TE, ∃ a ∈ N, L a = T := fun T hT => by
    obtain ⟨a, hsa, h0a⟩ := hTE T hT
    exact ⟨a, isNearVertex_of_isSplicedAt hsa (half_pos hε₁) (half_lt_self hε₁),
      heq _ a T (half_pos hε₁) ((half_lt_self hε₁).trans_le (min_le_right _ _)) hsa h0a⟩
  obtain ⟨εf, hεf, hf⟩ := hnear εg hεg (max (max Td TE) TU + δ)
  set ε : ℝ := min εf (ε₁ / 2)
  have hε : 0 < ε := lt_min hεf (half_pos hε₁)
  have hεe : ε < e :=
    ((min_le_right _ _).trans_lt (half_lt_self hε₁)).trans_le (min_le_right _ _)
  refine ⟨Φc, hΦ, hex, ⟨εU, hεU, TU, huniq'⟩, ε, hε, fun u hu => ?_⟩
  have huN : u ∈ N := IsNearVertex.mono hu hε
    ((min_le_right _ _).trans (half_le_self hε₁.le))
  obtain ⟨hLu, -, -⟩ := hf u (IsNearVertex.mono hu hε (min_le_left _ _))
  set L₀ : ℝ := L u - δ / 2 with hL₀
  have hL₀d : Td < L₀ ∧ TE < L₀ := by
    constructor <;>
      linarith [le_max_left Td TE, le_max_right Td TE, le_max_left (max Td TE) TU]
  obtain ⟨Φ, Ψ, V, W, ρ, R, q₀, ℓ, hc, hq₀, hall, hends⟩ := hdata L₀ hL₀d.1
  -- the centred maps as a path
  have : Nonempty A := ⟨u⟩
  set γ : ℝ → A := Function.invFunOn L N
  have hin : ∀ T ∈ Icc L₀ (L₀ + δ), T ∈ L '' N := fun T hT => by
    obtain ⟨a, ha, hLa⟩ := hsurj T (hL₀d.2.trans_le hT.1)
    exact ⟨a, ha, hLa⟩
  have hγN : ∀ T ∈ Icc L₀ (L₀ + δ), γ T ∈ N ∧ L (γ T) = T := fun T hT =>
    ⟨Function.invFunOn_mem (hin T hT), Function.invFunOn_eq (hin T hT)⟩
  have hγc : ContinuousOn γ (Icc L₀ (L₀ + δ)) := (GLUB.continuousOn_invFunOn_line hchart
    (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hN hLc' hLi).mono hin
  have hsplice : ∀ a ∈ N, GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) εd 0 (L a) (fun s t => ev a (vertexReading k s t)) :=
    fun a ha => (hn a ha).2.1.mono hεg (min_le_left _ _)
  have hγs : ∀ T ∈ Icc L₀ (L₀ + δ), GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) εd 0 T
      (fun s t => ev (γ T) (vertexReading k s t)) := fun T hT => by
    have h := hsplice _ (hγN T hT).1
    rwa [(hγN T hT).2] at h
  -- the value of the form along the path
  set g : ℝ → ℝ := fun T => triangleCoordinate Ψ q₀ ℓ (ev (γ T))
  have hLuI : L u ∈ Icc L₀ (L₀ + δ) := ⟨by linarith, by linarith⟩
  have hlocal : ∀ T ∈ Icc L₀ (L₀ + δ), ContinuousWithinAt g (Icc L₀ (L₀ + δ)) T ∧
      ∃ η > 0, InjOn g (Icc L₀ (L₀ + δ) ∩ Icc (T - η) (T + η)) := fun T hT => by
    obtain ⟨ξ, hξ, hb, -⟩ := hall (γ T) T hT (hγs T hT)
    refine ⟨ContinuousAt.comp_continuousWithinAt (f := γ)
      (g := fun a => triangleCoordinate Ψ q₀ ℓ (ev a))
      (continuousAt_triangleCoordinate hc hA.continuous hξ hq₀ ℓ) (hγc T hT), ?_⟩
    obtain ⟨M, hM, hMi⟩ := exists_nhds_injOn_triangleCoordinate hS hA hp hp' hc hξ hq₀ hb
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hγc T hT hM)
    refine ⟨η / 2, half_pos hη, fun a ha b hb' hab => ?_⟩
    have hd : ∀ c ∈ Icc L₀ (L₀ + δ) ∩ Icc (T - η / 2) (T + η / 2), γ c ∈ M := fun c hc' =>
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hc'.2.1, hc'.2.2], hc'.1⟩
    rw [← (hγN a ha.1).2, ← (hγN b hb'.1).2, hMi (hd a ha) (hd b hb') hab]
  have hanti : StrictAntiOn g (Icc L₀ (L₀ + δ)) := strictAntiOn_of_locally_injOn (by linarith)
    (fun T hT => (hlocal T hT).1) (fun T hT => (hlocal T hT).2)
    (hends _ _ (hγs L₀ (left_mem_Icc.2 (by linarith)))
      (hγs (L₀ + δ) (right_mem_Icc.2 (by linarith))))
  have hγu : ∀ a ∈ N, L a ∈ Icc L₀ (L₀ + δ) → γ (L a) = a := fun a ha _ =>
    hLi.leftInvOn_invFunOn ha
  obtain ⟨ξ, hξ, hb, hs⟩ := hall u (L u) hLuI (hsplice u huN)
  obtain ⟨c, hcC, huc, M, hM, hdir⟩ := exists_positiveTriangleCoordinate_directed
    (o := o) hS hA hK hp hp' hc rfl hξ hq₀ hb
    (N := N ∩ L ⁻¹' Ioo L₀ (L₀ + δ))
    (inter_mem (hN.mem_nhds huN) ((hLc'.continuousAt (hN.mem_nhds huN)).preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))))
    (length := fun a T => GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading k s t)) ∧
      Φc a T = 0)
    (fun a ha b hb' Ta Tb hab hla hlb => by
      have hIa := Ioo_subset_Icc_self ha.2
      have hIb := Ioo_subset_Icc_self hb'.2
      have hlt : L a < L b := by
        rwa [heq _ a Ta hε hεe hla.1 hla.2, heq _ b Tb hε hεe hlb.1 hlb.2]
      have := hanti hIa hIb hlt
      simpa only [g, hγu a ha.1 hIa, hγu b hb'.1 hIb, triangleCoordinate] using this)
  refine ⟨c, hcC, huc, M, hM, fun a ha b hb' Ta Tb hab hsa h0a hsb h0b => ?_⟩
  have h := hdir a ha b hb' Ta Tb hab ⟨hsa, h0a⟩ ⟨hsb, h0b⟩
  rwa [hs] at h

end FarFloer.Signs

end
