/-
Gluing a regular disc of an end path and a regular solution of a joining family on a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCentre
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberPiece
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.GluableIsometry

/-!
# Gluing a disc and a solution on a diagram

A regular disc of index one of `J₀` and a regular solution of index zero of a family that joins
`J₀` to `J₁` lie in joined charts, where they are pieces, the first with a centre functional.  So
gluing at the pair holds in the form in which the ends of the solutions of index one ask for it,
seen through any embedding; likewise for a solution and a disc of `J₁`.

## Main results

* `FloerAnalysis.Continuation.exists_gluing_disc_member`: on the side of `J₀`.
* `FloerAnalysis.Continuation.exists_gluing_member_disc`: on the side of `J₁`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open GLUB (IsSplicedAt stripCurve)

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A section with values at most a quarter of the radius lies well inside the chart family. -/
theorem mem_and_norm_le_of_isSectionOf (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} {ξ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) {q : ℝ × ℝ} (hq : q ∈ strip) :
    (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 2 / 2 := by
  obtain ⟨hW, hinv⟩ := hξ.eq_inverse hD hq
  exact ⟨hW, by rw [hinv]; linarith [hb q]⟩

end Chart

variable {D : PointedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E]
  {e : SymmetricProductSpace D.Surface D.d → E} {x y v : D.Generator}
  {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1}
  {r q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **A disc of `J₀` and a solution.**  A regular disc of index one and a regular solution of index
zero can be glued: this is the gluing hypothesis of the ends in index one. -/
theorem exists_gluing_disc_member (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hI : TR.HasDiscIndex A p) (he : Topology.IsEmbedding e)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) (hχ : juxtapose φ ψ = χ)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r x.1 y.1)
    (hregr : TR.IsRegularDisc p J₀ (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 r)
    (hq : q ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1 ψ)
    (hregq : IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) y.1 v.1 q)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0) :
    ∃ C : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ → ℝ → ℝ,
      Continuous (fun z : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ ×
        ℝ => C z.1 z.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0,
        ∀ (u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ) t,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
          ∃ t', |t' - t| ≤ η ∧ C u t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ S > T₀,
        ∃ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-S) 0 (stripCurve e u.1) ∧
          C u (-S) = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ S > T₀,
        ∀ u u' : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-S) 0 (stripCurve e u.1) →
          C u (-S) = 0 →
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-S) 0 (stripCurve e u'.1) →
          C u' (-S) = 0 → u = u' := by
  have hJ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  obtain ⟨hJc, hrW, hrφ, hhol⟩ := id hr
  obtain ⟨hqW, hqψ, -, -⟩ := (mem_discs_iff h).1 hq
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    exists_joinedChart_disc_member h hK hp hp' hrW hhol hsm hends hregr hq hregq
  have hρ := hj.fst.radius_pos
  have hn₁ := fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha
  have hn₂ := fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha
  have hbij : ∀ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₂ ρ ξ q →
      Function.Bijective (fderiv ℝ (equation Φ₂ K) ξ) := fun ξ hξ =>
    bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq hregq
      (fun _ _ _ _ _ _ hc _ hξ hs =>
        (finrank_ker_of_surjective h hK hp hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1)
      hj.snd hξ
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₁, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) hp hp' hj.fst
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 hμ
      one_ne_zero hrW hrφ) hn₁
    (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₀, hJ⟩) hp hp' hI hμ hr hregr
      hj.fst hW (half_lt_self hρ) hn₁)
  obtain ⟨hsmq, hendsq⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  have hT' := le_max_left T (R + 1)
  have hR' := le_max_right T (R + 1)
  obtain ⟨c, hc⟩ := exists_isClampedFamily hj.snd h hT' hR' (isStripCoeff_of_joining h hK hj.snd) p
    (half_pos hρ) (half_lt_self hρ)
  have hc₂ := hc.isFamilyCoefficients hj.snd h hT' hR' (half_lt_self hρ)
  obtain ⟨P₂, rfl, hrank, -, hsol₂, hsmall₂⟩ := exists_piece_of_member (hW := hW) hp hp' hj.snd h
    hc₂ (half_lt_self hρ) hq hsmq hendsq hn₂ hbij
  have hjoin := isJoined_disc_member hj h hT' hR' (half_lt_self hρ) hP.isClamped hc hP.small
    hsmall₂
  have hsmooth : ∀ c, ∀ w ∈ discs (fun t => K (t + c)) (TR.lowerTorus D) (TR.upperTorus D) x.1 v.1
      χ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 v.1 :=
    fun c w hw => isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add c) (fun t => hK _) hw
  obtain ⟨C, hC, ⟨δ, hδ, hu⟩, hex, ε₀, hε₀, T₀, huniq⟩ := exists_centre_disc_member hp hp' h hj
    (half_lt_self hρ) x.2 y.2 v.2 (u₁ := ⟨r, hrW⟩) (u₂ := ⟨q, hqW⟩) hP hn₁ hc₂ hrank hn₂ hsol₂
    hjoin (show χ = juxtapose (Quot.mk _ _) (Quot.mk _ _) by rw [hrφ, hqψ, hχ]) hsmooth
  have hiff : ∀ (ε a b : ℝ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsSplicedAt (stripCurve e r) (stripCurve e q) ε a b (stripCurve e w) ↔
        IsSplicedAt (stripCurve id r) (stripCurve id q) ε a b (stripCurve id w) :=
    fun _ _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  refine ⟨C, hC, ⟨δ, hδ, fun η hη => ?_⟩, fun ε hε => ?_, ε₀, hε₀, T₀, ?_⟩
  · obtain ⟨ε, hε, hw⟩ := hu η hη
    exact ⟨ε, hε, fun u t ht => hw u t ((hiff _ _ _ _).1 ht)⟩
  · obtain ⟨T₁, hT₁⟩ := hex ε hε
    exact ⟨T₁, fun S hS => (hT₁ S hS).imp fun u hu => ⟨(hiff _ _ _ _).2 hu.1, hu.2⟩⟩
  · exact fun S hS u u' h₁ h₁' h₂ h₂' =>
      huniq S hS u u' ((hiff _ _ _ _).1 h₁) h₁' ((hiff _ _ _ _).1 h₂) h₂'

/-- **A solution and a disc of `J₁`.**  The mirror image of
`FloerAnalysis.Continuation.exists_gluing_disc_member`. -/
theorem exists_gluing_member_disc (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hI : TR.HasDiscIndex A p) (he : Topology.IsEmbedding e)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) (hχ : juxtapose φ ψ = χ)
    (hq : q ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hregq : IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 q)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 v.1 ψ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r y.1 v.1)
    (hregr : TR.IsRegularDisc p J₁ (TR.lowerTorus D) (TR.upperTorus D) y.1 v.1 r) :
    ∃ C : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ → ℝ → ℝ,
      Continuous (fun z : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ ×
        ℝ => C z.1 z.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0,
        ∀ (u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ) t,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
          ∃ t', |t' - t| ≤ η ∧ C u t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ S > T₀,
        ∃ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 S (stripCurve e u.1) ∧ C u S = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ S > T₀,
        ∀ u u' : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 S (stripCurve e u.1) → C u S = 0 →
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 S (stripCurve e u'.1) → C u' S = 0 →
          u = u' := by
  have hJ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨hJc, hrW, hrψ, hhol⟩ := id hr
  obtain ⟨hqW, hqφ, -, -⟩ := (mem_discs_iff h).1 hq
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁, -⟩, ξ₂, hξ₂, hb₂, -⟩ :=
    exists_joinedChart_member_disc h hK hp hp' hq hregq hrW hhol hsm hends hregr
  have hρ := hj.fst.radius_pos
  have hn₁ := fun a ha => mem_and_norm_le_of_isSectionOf hj.fst hξ₁ hb₁ (q := a) ha
  have hn₂ := fun a ha => mem_and_norm_le_of_isSectionOf hj.snd hξ₂ hb₂ (q := a) ha
  have hbij : ∀ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₁ ρ ξ q →
      Function.Bijective (fderiv ℝ (equation Φ₁ K) ξ) := fun ξ hξ =>
    bijective_fderiv_equation_of_isRegularMember h hK hp hp' hq hregq
      (fun _ _ _ _ _ _ hc _ hξ hs =>
        (finrank_ker_of_surjective h hK hp hp' hq hc hξ hs hμ₀).imp id Nat.cast_eq_zero.1)
      hj.fst hξ
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (CR.realSubspace D.d) (CR.realSubspace D.d)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₂, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) hp hp' hj.snd
    (half_pos hρ) (half_lt_self hρ) hJc hrW hhol hsm hends
    (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses y.2 hμ
      one_ne_zero hrW hrψ) hn₂
    (GLUA.surjective_and_finrank_ker_deriv_of_isClampedChart (J := ⟨J₁, hJ⟩) hp hp' hI hμ hr hregr
      hj.snd hW (half_lt_self hρ) hn₂)
  obtain ⟨hsmq, hendsq⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hq
  have hT' := le_max_left T (R + 1)
  have hR' := le_max_right T (R + 1)
  obtain ⟨c, hc⟩ := exists_isClampedFamily hj.fst h hT' hR' (isStripCoeff_of_joining h hK hj.fst) p
    (half_pos hρ) (half_lt_self hρ)
  have hc₁ := hc.isFamilyCoefficients hj.fst h hT' hR' (half_lt_self hρ)
  obtain ⟨P₁, rfl, hrank, -, hsol₁, hsmall₁⟩ := exists_piece_of_member (hW := hW) hp hp' hj.fst h
    hc₁ (half_lt_self hρ) hq hsmq hendsq hn₁ hbij
  have hjoin := isJoined_member_disc hj h hT' hR' (half_lt_self hρ) hc hP.isClamped hsmall₁
    hP.small
  have hsmooth : ∀ c, ∀ w ∈ discs (fun t => K (t + c)) (TR.lowerTorus D) (TR.upperTorus D) x.1 v.1
      χ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 v.1 :=
    fun c w hw => isSmoothUpToBoundary_and_hasExponentialEnds A (h.comp_add c) (fun t => hK _) hw
  obtain ⟨C, hC, ⟨δ, hδ, hu⟩, hex, ε₀, hε₀, T₀, huniq⟩ := exists_centre_member_disc hp hp' h hj
    (half_lt_self hρ) x.2 y.2 v.2 (u₁ := ⟨q, hqW⟩) (u₂ := ⟨r, hrW⟩) hc₁ hrank hn₁ hsol₁ hP hn₂
    hjoin (show χ = juxtapose (Quot.mk _ _) (Quot.mk _ _) by rw [hqφ, hrψ, hχ]) hsmooth
  have hiff : ∀ (ε a b : ℝ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsSplicedAt (stripCurve e q) (stripCurve e r) ε a b (stripCurve e w) ↔
        IsSplicedAt (stripCurve id q) (stripCurve id r) ε a b (stripCurve id w) :=
    fun _ _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  refine ⟨C, hC, ⟨δ, hδ, fun η hη => ?_⟩, fun ε hε => ?_, ε₀, hε₀, T₀, ?_⟩
  · obtain ⟨ε, hε, hw⟩ := hu η hη
    exact ⟨ε, hε, fun u t ht => hw u t ((hiff _ _ _ _).1 ht)⟩
  · obtain ⟨T₁, hT₁⟩ := hex ε hε
    exact ⟨T₁, fun S hS => (hT₁ S hS).imp fun u hu => ⟨(hiff _ _ _ _).2 hu.1, hu.2⟩⟩
  · exact fun S hS u u' h₁ h₁' h₂ h₂' =>
      huniq S hS u u' ((hiff _ _ _ _).1 h₁) h₁' ((hiff _ _ _ _).1 h₂) h₂'

end FloerAnalysis.Continuation
