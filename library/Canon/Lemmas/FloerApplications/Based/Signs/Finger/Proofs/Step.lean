/-
Lemmas only: a small finger keeps the hat groups of a based diagram, from signed triangle maps.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.OneBasepoint
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.BigonUnit
import Canon.Lemmas.FloerApplications.Signs.Finger.FarPoints
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices

/-!
# A small finger keeps the hat groups

At a small finger of a based diagram with a witness the bands avoid the basepoints and the witness,
so the lens between the two new crossings counts a unit on both.  With windows and far points, and
signed triangle maps with units on the short shifts along the bands, a birth and a death then give
partners in both directions (Juhász, Holomorphic discs and sutured manifolds, Theorem 7.2).

## Main definitions

* `FarFloer.Based.HasHatFingerMaps`: the triangle maps near a tangency.

## Main results

* `FarFloer.Based.eventually_fingerData`: units, windows and shifts of a small finger.
* `FarFloer.Based.eventually_hasSameHatGroups_finger`: one tangency.
* `FarFloer.Based.isFingerInvariant_hasSameHatGroups`: all of them.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsCircleWitness bandCurve waveGraph wave
  isCircleSystem_comp_exp)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isAdmissible_withCircles)
open FarFloer.Signs (IsTangencyAt IsBandShift IsBirthCrossing IsBirthWindows IsWindowData
  IsTranslateBy exists_slices)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based

/-- **Signed triangle maps near a tangency.**  Across the small fingers of the waves of height `a`
in the bands `G` there are signed triangle maps in both directions, with units on all short
shifts. -/
def HasHatFingerMaps (D : BasedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
    ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (withCircles (isDiagramFamily_lower D) hX hxX).IsAdmissible →
      (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible →
      ∀ T, IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T →
        (∃ θ, HasHatTriangleMaps (isDiagramFamily_lower D) hX hY hxX hxY θ
          (IsTranslateBy D.lower T)) ∧
        ∃ θ, HasHatTriangleMaps (isDiagramFamily_lower D) hY hX hxY hxX θ
          fun x v => IsTranslateBy D.lower T v x

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ}
  {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- The graphs of a finger are waves. -/
private theorem range_bandCurve_finger {K : Set D.Surface} (hG : IsBandFamily K G) (k : ℝ)
    (i : Fin D.d) :
    range (bandCurve G (k * a, 0) i) =
      range (Signs.bandGraph G (fun _ u => a * Real.sin u) k i) := by
  rw [hG.range_bandCurve]
  exact congrArg range (funext fun u => by simp [Signs.bandGraph, wave, mul_assoc])

/-- **A small finger**: both waves have the witness, the lens of the new crossings counts a unit
in one order, and these have windows, far points and as short a shift as wished. -/
theorem eventually_fingerData (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (withCircles (isDiagramFamily_lower D) hX hxX).IsAdmissible ∧
      (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible ∧
      ∃ (p p' : D.Surface) (T : D.Surface → D.Surface) (k₀ : Fin D.d) (lo₀ hi₀ : ℝ)
        (Qf K : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (qq : D.Surface → ZMod 4 → D.Surface) (side : D.Surface → ℤ),
        HasHatPairUnits (withCircles (isDiagramFamily_lower D) hY hxY) p p' ∧
        IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T ∧
        IsBirthCrossing (range ∘ D.lower) (range ∘ bandCurve G (-(c * a), 0))
          (range ∘ bandCurve G (c * a, 0)) k₀ i₀ T p p' ∧
        IsBirthWindows D.lower (bandCurve G (-(c * a), 0)) circ lo hi T p p' k₀ lo₀ hi₀ ∧
        IsWindowData D.lower (bandCurve G (-(c * a), 0)) Qf K circ lo hi ch qq ∧
        range D.w ∪ Q ⊆ Qf ∧ Disjoint (circleSet (bandCurve G (c * a, 0))) K ∧
        (D.lower k₀ (Circle.exp lo₀) ∈ K ∧ D.lower k₀ (Circle.exp hi₀) ∈ K) ∧
        ∀ f : D.Surface → ℤ,
          (∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet (bandCurve G (-(c * a), 0)))) \
              circleSet (bandCurve G (c * a, 0)),
            ∀ u' ∈ connectedComponentIn
              ((univ \ (circleSet D.lower ∪ circleSet (bandCurve G (-(c * a), 0)))) \
                circleSet (bandCurve G (c * a, 0))) u, f u' = f u) →
          ∀ m n : ℤ, HasJump f (D.lower k₀) hi₀ m → HasJump f (D.lower k₀) lo₀ n →
          ∀ u ∈ Qf, ∀ v ∈ Qf, v ∈ connectedComponentIn
              (univ \ (circleSet D.lower ∪ circleSet (bandCurve G (-(c * a), 0)))) u →
            f v - f u = (side v - side u) * (m - n) := by
  have hKc : IsClosed (range D.w ∪ Q) := ((finite_range D.w).union hQ).isClosed
  have hb : CurveFamily.IsCurveFamily (bandCurve G 0) :=
    Diag.isCurveFamily_of_isSmoothEmbedding hc₀.isSmoothEmbedding hc₀.disjoint
  have hGb : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    have hper : Periodic (waveGraph G (0 : ℝ × ℝ) i) (2 * π) := fun t => by
      simp only [waveGraph, FloerAnalysis.Isotopy.periodic_wave _ t, (hG.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper, waveGraph]
    simp [wave]
  have hcore : ∀ x ∈ circleSet (bandCurve G 0), ∃ i u, G i (u, 0) = x := fun x hx => by
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective v
    exact ⟨i, u, (hGb i u).symm⟩
  have hα : IsCircleSystem (∅ : Set D.Surface) fun j => D.lower j ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  have hoff : range D.w ∪ Q ⊆ univ \ (circleSet D.lower ∪ circleSet (bandCurve G 0)) :=
    fun x hx => ⟨mem_univ _, disjoint_left.1 hwit.1 hx⟩
  obtain ⟨V, hV, hshort⟩ := exists_slices hG hcore hδ
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| + |(0 : ℝ)| < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a| + |(0 : ℝ)|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  filter_upwards [W.eventually_farPoints hG D.isCurveFamily_lower hα.contMDiff hb hGb
      ((finite_range D.w).union hQ) hoff fun p hp => hV p hp.2,
    nhdsWithin_le_nhds (W.eventually_isGraphLens hG hα), hsmall, self_mem_nhdsWithin]
    with c hc hlens hca hc0 hX hxX hY hxY
  have hca' : |-(c * a)| + |(0 : ℝ)| < 1 := by rwa [abs_neg]
  have hwit₁ : IsCircleWitness (range D.w) Q D.lower (bandCurve G (-(c * a), 0)) :=
    hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hca')
  have hwit₂ : IsCircleWitness (range D.w) Q D.lower (bandCurve G (c * a, 0)) :=
    hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hca)
  refine ⟨isAdmissible_withCircles _ _ hxX hwit₁, isAdmissible_withCircles _ _ hxY hwit₂, ?_⟩
  obtain ⟨s, hs, t, ht, hqs, hqt, hne, hne₂, hlensoff, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq,
    T, side, hfar, hwQ, hcK, hK₀, hbirth, hshift, hside⟩ :=
    hc _ _ (withCircles (isDiagramFamily_lower D) hX hxX).isCurveFamily_upper
      (withCircles (isDiagramFamily_lower D) hY hxY).isCurveFamily_upper hxX
      (fun i => by rw [← range_bandCurve_finger hG, neg_mul]) (range_bandCurve_finger hG c)
  obtain ⟨lo', hi', L, hbox⟩ := hlens hc0 s hs t ht hqs hqt hne
  set E := withCircles (isDiagramFamily_lower D) hY hxY
  obtain ⟨p, p', hpp, hpair, hu⟩ := exists_hasHatPairUnits (D := E) L hwit₂ (hG.isBand i₀)
    (fun u hu v hv => by
      rw [← (hbox u hu v hv).1, show (⋃ j, range (D.lower j ∘ Circle.exp)) = circleSet E.lower
        from iUnion_congr fun j => Circle.exp_surjective.range_comp (D.lower j)])
    (fun u hu v hv => by
      rw [← (hbox u hu v hv).2, show (⋃ i, range (Signs.bandGraph G (fun _ u => a * Real.sin u) c i)) =
        circleSet E.upper from iUnion_congr fun i => (range_bandCurve_finger hG c i).symm])
    hlensoff
  obtain ⟨hcr, hW⟩ := hbirth p p' hpp hpair
  refine ⟨p, p', T, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, hu, fun x hx => ?_, hcr, hW,
    hfar, hwQ, hcK, hK₀, hside⟩
  obtain ⟨_, -, hxV, hTV⟩ := hshift x hx
  exact ⟨sdiff_subset (hcr.bijOn.mapsTo hx), hshort _ x hxV (T x) hTV⟩

/-- **One tangency keeps the hat groups**, from the groups of admissible diagrams, counts that
square to zero and signed triangle maps. -/
theorem eventually_hasSameHatGroups_finger
    (hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P)
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    (hmaps : HasHatFingerMaps D G a) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      HasSameHatGroups (withCircles (isDiagramFamily_lower D) hX hxX)
        (withCircles (isDiagramFamily_lower D) hY hxY) := by
  obtain ⟨δ, hδ, hev⟩ := hmaps
  filter_upwards [eventually_fingerData hc₀ hQ hwit hG W hδ, hev] with c hdata hc hX hxX hY hxY
  obtain ⟨hadX, hadY, p, p', T, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, hu, hT, hcr, hW,
    hfar, hwQ, hcK, hK₀, hside⟩ := hdata hX hxX hY hxY
  have hwQ := subset_union_left.trans hwQ
  obtain ⟨⟨θ, hbirth⟩, θ', hdeath⟩ := hc hX hxX hY hxY hadX hadY T hT
  exact ⟨hasHatPartners_of_death hcr hfar hwQ hcK hK₀ hside hW hadX (hsame _ hadY) (hsame _ hadX)
      hu (hsq _ hadY) hdeath,
    hasHatPartners_of_birth hcr hfar hwQ hcK hK₀ hside hW hadX (hsame _ hadY) (hsame _ hadX)
      hu (hsq _ hadY) (hsq _ hadX) hbirth⟩

/-- **Small fingers keep the hat groups** of diagrams with one basepoint. -/
theorem isFingerInvariant_hasSameHatGroups
    (hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P)
    (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hmaps : ∀ (D : BasedDiagram) (Q : Set D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ)
      (i₀ : Fin D.d) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ), D.k = 1 → Q.Finite →
      IsCircleWitness (range D.w) Q D.lower (bandCurve G 0) → IsBandFamily (range D.w ∪ Q) G →
      IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ →
      HasHatFingerMaps D G a) :
    Isotopy.IsFingerInvariant (Isotopy.OneBasepoint HasSameHatGroups) := by
  intro D Q G a i₀ u₀ q ρ hc₀ hQ hwit hG W
  by_cases hk : D.k = 1
  · exact (eventually_hasSameHatGroups_finger hsame hsq hc₀ hQ hwit hG W
      (hmaps D Q G a i₀ u₀ q ρ hk hQ hwit hG W)).mono fun _ h h₁ x₁ h₂ x₂ =>
        ⟨rfl, fun _ => h h₁ x₁ h₂ x₂⟩
  · exact Eventually.of_forall fun _ _ _ _ _ => Isotopy.oneBasepoint_of_ne rfl hk

end FarFloer.Based

end
