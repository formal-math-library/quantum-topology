/-
The surgery presentation read from a straightened capped exterior.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.ArcTubes
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Retube
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The presentation of a straightened exterior

When a surgery gluing on a link in the cube reads the capped exterior of a bottom-top tangle as
the identity near the outside of the cube, the tubes of the link and the standard tubes, carried by
the straightening, form a framed tangle in the box which is a straight surgery presentation of the
tangle with other margins of its tubes.

## Main results

* `FiniteTypeFoundations.exists_presentation_of_straightened`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The coordinates of a point of space, as a linear map. -/
private def boxLinear : Space →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

/-- The point of the box `[0, 2] × [-1, 1] × [0, 2]` over a point of the cube. -/
private def boxPoint (x : Space) : ℝ × ℝ × ℝ :=
  (x 0 + 1, x 1, x 2 + 1)

private theorem boxLinear_apply (x : Space) : boxLinear x = (x 0, x 1, x 2) := rfl

private theorem boxLinear_injective : Injective boxLinear := fun x y h => by
  rw [boxLinear_apply, boxLinear_apply] at h
  obtain ⟨h0, h1, h2⟩ : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by simpa using h
  ext i
  fin_cases i <;> assumption

private theorem boxPoint_injective : Injective boxPoint := fun x y h => by
  obtain ⟨h0, h1, h2⟩ : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by simpa [boxPoint] using h
  ext i
  fin_cases i <;> assumption

private theorem hasDerivAt_boxPoint {γ : ℝ → Space} {v : Space} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => boxPoint (γ s)) (boxLinear v) t := by
  have e : (fun s => boxPoint (γ s)) = fun s => boxLinear (γ s) + (1, 0, 1) := funext fun s => by
    simp [boxPoint, boxLinear_apply]
  rw [e]
  exact ((boxLinear.hasFDerivAt).comp_hasDerivAt t h).add_const _

private theorem contDiff_boxPoint {γ : ℝ → Space} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun s => boxPoint (γ s) := by
  have e : (fun s => boxPoint (γ s)) = fun s => boxLinear (γ s) + (1, 0, 1) := funext fun s => by
    simp [boxPoint, boxLinear_apply]
  rw [e]
  exact (boxLinear.contDiff.comp h).add contDiff_const

private theorem boxPoint_mem_openBox {x : Space} (hx : x ∈ openCube) :
    boxPoint x ∈ TangleB.openBox 2 2 := by
  obtain ⟨h0, h1, h2⟩ := hx
  rw [abs_lt] at h0 h1 h2
  exact ⟨by simp [boxPoint]; linarith, by simp [boxPoint]; linarith, h1.1, h1.2,
    by simp [boxPoint]; linarith, by simp [boxPoint]; linarith⟩

private theorem boxPoint_endPoint (a : ArcIndex g f) (b : Bool) :
    boxPoint (endPoint a b 0 : Space) ∈ TangleB.endLines 2 2 := by
  have hX : |ArcIndex.endX a b| < 1 := by
    have h1 := ArcIndex.abs_midX_add_le a
    have h2 := ArcIndex.footWidth_pos a
    rw [ArcIndex.endX_eq_midX_add, abs_lt]
    have h3 := abs_le.1 (le_refl |ArcIndex.midX a|)
    rcases a with i | i <;> cases b <;> simp [ArcIndex.height] <;> constructor <;> linarith
  rw [abs_lt] at hX
  rw [← flatEnd_eq a b (by simp)]
  refine ⟨by simp [boxPoint, flatEnd]; linarith, by simp [boxPoint, flatEnd]; linarith,
    by simp [boxPoint, flatEnd], ?_⟩
  rcases a with i | i
  · exact Or.inr (by
      simp [boxPoint, flatEnd, ArcIndex.isTop, faceHeight, Matrix.cons_val]
      norm_num)
  · exact Or.inl (by simp [boxPoint, flatEnd, ArcIndex.isTop, faceHeight, Matrix.cons_val])

private theorem not_tangent {A : ℝ × ℂ →L[ℝ] Space} (hA : Injective A) {k : ℝ} (hk : k ≠ 0)
    (c : ℝ) : k • boxLinear (A (0, 1)) ≠ c • boxLinear (A (1, 0)) := fun h => by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_smul] at h
  have h2 := congrArg Prod.snd (hA (boxLinear_injective h))
  simp [hk] at h2

/-- Smooth disjoint tubes in the cube, with standard ends for the arcs, are the tubes of a framed
tangle in the box `[0, 2] × [-1, 1] × [0, 2]`, whose framing is constant where that of the tubes
is. -/
private theorem exists_framedTangle {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → Space} (hL : L.IsOpenTubeFamily τ)
    (hτ : ∀ j p, τ j p ∈ openCube) {K : ArcIndex g f → ℝ × ℂ → Space}
    (hK : ∀ a, ContDiff ℝ ∞ (K a))
    (hend : ∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
      K a (1, w) = (endPoint a true w : Space))
    (hint : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ openCube)
    (hKinj : InjOn (fun p : ArcIndex g f × ℝ × ℂ => K p.1 p.2)
      {p | p.2.1 ∈ Icc 0 1 ∧ ‖p.2.2‖ ≤ 2})
    (hKd : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (K a) (t, 0)))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hKe : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, t < δ₀ ∨ 1 - δ₀ < t →
      fderiv ℝ (K a) (t, 0) (0, 1) = !₂[0, -(1 / 12), 0])
    (hdisj : ∀ j p a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2, τ j p ≠ K a q) :
    ∃ S : FramedTangleB (g + f) L.numComponents, AreTubesOf S K τ ∧ S.width = 2 ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ₀ ∨ 1 - δ₀ < t → S.arcFrame i t = (0, -1, 0)) ∧
      (∀ j t, TangleB.toSpace (S.circle j t) = L.curve j t + !₂[1, 0, 1]) ∧
      ∀ j t, TangleB.toSpace (S.circleFrame j t) = fderiv ℝ (τ j) (t, 0) (0, 1) := by
  let ι : Fin (g + f) → ArcIndex g f := finSumFinEquiv.symm
  have h02 : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := mem_closedBall_self zero_le_two
  have hKline : ∀ a t, HasDerivAt (fun s : ℝ => boxPoint (K a (s, 0)))
      (boxLinear (fderiv ℝ (K a) (t, 0) (1, 0))) t := fun a t => hasDerivAt_boxPoint
    (((hK a).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))))
  have hτline : ∀ j t, HasDerivAt (fun s : ℝ => boxPoint (τ j (s, 0)))
      (boxLinear (fderiv ℝ (τ j) (t, 0) (1, 0))) t := fun j t => hasDerivAt_boxPoint
    (((hL.smooth j).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))))
  have hframe : ∀ {F : ℝ × ℂ → Space}, ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ fun t : ℝ => boxLinear (fderiv ℝ F (t, 0) (0, 1)) := fun hF =>
    boxLinear.contDiff.comp (((hF.fderiv_right (m := ∞) le_rfl).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const)
  have hline : ∀ {F : ℝ × ℂ → Space}, ContDiff ℝ ∞ F →
      ContDiff ℝ ∞ fun t : ℝ => boxPoint (F (t, 0)) := fun hF =>
    contDiff_boxPoint (hF.comp (contDiff_id.prodMk contDiff_const))
  have hflat : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ₀ ∨ 1 - δ₀ < t →
      (12 : ℝ) • boxLinear (fderiv ℝ (K (ι i)) (t, 0) (0, 1)) = (0, -1, 0) := fun i t ht h => by
    rw [hKe _ t ht h, boxLinear_apply]
    norm_num [Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead]
  let T : TangleB (g + f) L.numComponents :=
    { width := 2
      height := 2
      width_pos := two_pos
      height_pos := two_pos
      arc := fun i t => boxPoint (K (ι i) (t, 0))
      circle := fun j t => boxPoint (τ j (t, 0))
      arc_contDiff := fun i => hline (hK _)
      circle_contDiff := fun j => hline (hL.smooth j)
      circle_periodic := fun j t => congrArg boxPoint (hL.periodic j t 0)
      arc_deriv_ne_zero := fun i t ht => by
        rw [(hKline _ t).deriv]
        intro h
        have h' := hKd (ι i) t ht (boxLinear_injective (h.trans (map_zero _).symm) |>.trans
          (map_zero _).symm)
        simp at h'
      circle_deriv_ne_zero := fun j t => by
        rw [(hτline _ t).deriv]
        intro h
        have h' := (hL.deriv_bijective j (t, 0)).1
          (boxLinear_injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm)
        simp at h'
      arc_injective := fun i i' t ht t' ht' h => by
        have h' := hKinj (x₁ := (ι i, t, 0)) ⟨ht, by simp⟩ (x₂ := (ι i', t', 0)) ⟨ht', by simp⟩
          (boxPoint_injective h)
        exact ⟨finSumFinEquiv.symm.injective (congrArg Prod.fst h'),
          congrArg (fun p => p.2.1) h'⟩
      circle_injective := fun j j' t ht t' ht' h => by
        obtain ⟨rfl, -, k, hk⟩ := hL.eq_imp j j' _ _ (boxPoint_injective h)
        refine ⟨rfl, ?_⟩
        have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, ht'.1]
        have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, ht'.2]
        obtain rfl : k = 0 := by
          have := Int.cast_lt.1 h1
          have := Int.cast_lt.1 h2
          omega
        simpa using hk.symm
      arc_ne_circle := fun i j t ht t' h =>
        hdisj j (t', 0) (ι i) (t, 0) ⟨ht, h02⟩ (boxPoint_injective h.symm)
      arc_mem_openBox := fun i t ht => boxPoint_mem_openBox (hint _ t ht 0 (by simp))
      circle_mem_openBox := fun j t => boxPoint_mem_openBox (hτ j _)
      arc_zero_mem := fun i => by
        rw [(hend _ 0 (by simp)).1]; exact boxPoint_endPoint _ _
      arc_one_mem := fun i => by
        rw [(hend _ 0 (by simp)).2]; exact boxPoint_endPoint _ _ }
  have hper : ∀ j t, fderiv ℝ (τ j) (t + 1, 0) = fderiv ℝ (τ j) (t, 0) := fun j t => by
    have e : (fun p : ℝ × ℂ => τ j (p + (1, 0))) = τ j := funext fun p => by
      show τ j (p.1 + 1, p.2 + 0) = τ j p
      rw [add_zero, hL.periodic]
    calc fderiv ℝ (τ j) (t + 1, 0) = fderiv ℝ (τ j) (((t, 0) : ℝ × ℂ) + (1, 0)) := by simp
      _ = fderiv ℝ (fun p : ℝ × ℂ => τ j (p + (1, 0))) (t, 0) :=
        (fderiv_comp_add_right (1, 0)).symm
      _ = fderiv ℝ (τ j) (t, 0) := by rw [e]
  let S : FramedTangleB (g + f) L.numComponents :=
    { T with
      arcFrame := fun i t => (12 : ℝ) • boxLinear (fderiv ℝ (K (ι i)) (t, 0) (0, 1))
      circleFrame := fun j t => boxLinear (fderiv ℝ (τ j) (t, 0) (0, 1))
      arcFrame_not_tangent := fun i t ht c => by
        rw [(hKline _ t).deriv]
        exact not_tangent (hKd (ι i) t ht) (by norm_num) c
      arcFrame_zero := fun i => hflat i 0 (left_mem_Icc.2 zero_le_one) (Or.inl hδ₀)
      arcFrame_one := fun i => hflat i 1 (right_mem_Icc.2 zero_le_one) (Or.inr (by linarith))
      arcFrame_contDiff := fun i => (hframe (hK _)).const_smul (12 : ℝ)
      circleFrame_not_tangent := fun j t c => by
        rw [(hτline _ t).deriv]
        simpa using not_tangent (hL.deriv_bijective j (t, 0)).1 one_ne_zero c
      circleFrame_periodic := fun j t => by simp only [hper]
      circleFrame_contDiff := fun j => hframe (hL.smooth j) }
  have hbox : ∀ x, boxToCube S.toTangleB (boxPoint x) = x := fun x => by
    ext i
    fin_cases i <;> simp [boxToCube, boxPoint, S, T]
  have hlin : ∀ x, boxToCubeLinear S.toTangleB (boxLinear x) = x := fun x => by
    ext i
    fin_cases i <;> simp [boxToCubeLinear, boxLinear_apply, S, T]
  refine ⟨S, ⟨fun a => ⟨hK a, fun t ht => ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩,
    fun j => ⟨hL.smooth j, fun t _ => ⟨(hbox _).symm, 1, 0, one_pos, ?_⟩⟩, hend, hint,
    fun j t w _ => ⟨hτ j _, hL.periodic j t w⟩, hKinj, ?_, fun a j t w t' w' ht hw _ h =>
      hdisj j (t', w') a (t, w) ⟨ht, mem_closedBall_zero_iff.2 hw⟩ h.symm⟩,
    rfl, hflat, fun j t => ?_, fun j t => ?_⟩
  · simp only [S, T, ι, Equiv.symm_apply_apply, hbox]
  · beta_reduce
    have e : boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t) =
        (12 : ℝ) • fderiv ℝ (K a) (t, 0) (0, 1) := by
      show boxToCubeLinear S.toTangleB
        ((12 : ℝ) • boxLinear (fderiv ℝ (K (ι (finSumFinEquiv a))) (t, 0) (0, 1))) = _
      rw [← map_smul, hlin]
      simp [ι]
    rw [e, zero_smul, add_zero, smul_smul]
    norm_num
  · rw [zero_smul, add_zero, one_smul]
    exact (hlin _).symm
  · rintro ⟨j, t, w⟩ ⟨ht, -⟩ ⟨j', t', w'⟩ ⟨ht', -⟩ h
    obtain ⟨rfl, rfl, k, hk⟩ := hL.eq_imp j j' (t, w) (t', w') h
    simp only at hk ht ht'
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, ht'.1]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, ht'.2]
    obtain rfl : k = 0 := by
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    obtain rfl : t' = t := by simpa using hk
    rfl
  · show TangleB.toSpace (boxPoint (τ j (t, 0))) = _
    rw [hL.core]
    ext i
    fin_cases i <;> simp [TangleB.toSpace, boxPoint]
  · show TangleB.toSpace (boxLinear (fderiv ℝ (τ j) (t, 0) (0, 1))) = _
    ext i
    fin_cases i <;> simp [TangleB.toSpace, boxLinear_apply]

/-- The tubes of a tangle with the margins given by a compression. -/
private theorem exists_retubed (T : BottomTopTangle g f) (N : Canon.ClosedOrientedManifold 3)
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier} {j : C(T.carrier, N.carrier)}
    (hinj : InjOn a P) (hcont : ContinuousOn a P) (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (hj : IsEmbedding j) (hrange : range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ)
    (hparam : ∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q))
    (htube : ∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
      j (T.tube i p) = a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), (p.2 : ℂ)))))
    {ρ : ℝ × ℂ → ℂ} (hρ : Continuous ρ)
    (hρ2 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2, ‖ρ p‖ ≤ 2)
    (hρinj : InjOn (fun p => (p.1, ρ p)) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 2))
    (hρend : ∀ w, ρ (0, w) = w ∧ ρ (1, w) = w) (hρ1 : ∀ t w, ‖w‖ = 1 → ρ (t, w) = w)
    (hρball : ∀ t, (fun w => ρ (t, w)) '' ball 0 1 = ball 0 1)
    (hP : ∀ i : ArcIndex g f, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2,
      Canon.toSphereThree (standardArc i (p.1, ρ p)) ∈ P) :
    ∃ (c : ArcIndex g f → C(TubeDomain, T.carrier))
      (hc : IsEmbedding fun p : ArcIndex g f × TubeDomain => c p.1 p.2)
      (h0 : ∀ i w, c i (0, w) = T.param (endPoint i false w))
      (h1 : ∀ i w, c i (1, w) = T.param (endPoint i true w))
      (hn : ∀ i t w, t ≠ 0 → t ≠ 1 → c i (t, w) ∉ TopManifold.manifoldBoundary 3 T.carrier),
      (∀ M, T.Presents M →
        ({ toCobordism := T.toCobordism, tube := c, isEmbedding_tube := hc, tube_zero := h0,
           tube_one := h1, tube_notMem := hn } : BottomTopTangle g f).Presents M) ∧
      ∀ i (p : TubeDomain), j (c i p) =
        a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), ρ ((p.1 : ℝ), (p.2 : ℂ))))) := by
  have := hj.t2Space
  have := T.compactSpace
  have hdom : ∀ p : TubeDomain, ((p.1 : ℝ), (p.2 : ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2 :=
    fun p => ⟨p.1.2, p.2.2⟩
  have hsub : (Canon.toSphereThree '' standardCube)ᶜ ⊆ P := fun p hp =>
    hout fun ⟨x, ⟨h0, h1, h2⟩, e⟩ => hp ⟨x, ⟨h0.le, h1.le, h2.le⟩, e⟩
  have hmem : ∀ (i : ArcIndex g f) (p : TubeDomain),
      a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), ρ ((p.1 : ℝ), (p.2 : ℂ))))) ∈ range j := by
    intro i p
    rw [hrange]
    rintro ⟨q, hq, e⟩
    have e' := hinj (hsub hq) (hP i _ (hdom p)) e
    exact hq ⟨_, standardArc_mem_standardCube i
      (p.1, ⟨_, mem_closedBall_zero_iff.2 (hρ2 _ (hdom p))⟩), e'.symm⟩
  choose c₀ hc₀ using hmem
  have hc₀c : ∀ i, Continuous (c₀ i) := fun i => hj.isInducing.continuous_iff.2 (by
    rw [show (⇑j ∘ c₀ i) = fun p : TubeDomain =>
      a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), ρ ((p.1 : ℝ), (p.2 : ℂ))))) from
        funext (hc₀ i)]
    refine hcont.comp_continuous ?_ fun p => hP i _ (hdom p)
    exact Canon.continuous_toSphereThree.comp ((contDiff_standardArc i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hρ.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))))
  let c : ArcIndex g f → C(TubeDomain, T.carrier) := fun i => ⟨c₀ i, hc₀c i⟩
  have hci : Injective fun p : ArcIndex g f × TubeDomain => c p.1 p.2 := by
    rintro ⟨i, t, w⟩ ⟨i', t', w'⟩ e
    have e' := congrArg j e
    simp only [c, ContinuousMap.coe_mk, hc₀] at e'
    have e'' := Canon.toSphereThree_injective
      (hinj (hP i _ (hdom (t, w))) (hP i' _ (hdom (t', w'))) e')
    have hI : ∀ x : unitInterval, (x : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun x =>
      ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (injOn_standardArc (x₁ := (i, _, _))
      ⟨hI t, hρ2 _ (hdom (t, w))⟩ (x₂ := (i', _, _)) ⟨hI t', hρ2 _ (hdom (t', w'))⟩ e'')
    obtain ⟨ht, hw⟩ := Prod.mk.inj (hρinj (hdom (t, w)) (hdom (t', w')) h2)
    obtain rfl : t = t' := Subtype.ext ht
    obtain rfl : w = w' := Subtype.ext hw
    rfl
  have hcc : Continuous fun p : ArcIndex g f × TubeDomain => c p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => (c i).continuous
  have hc := (hcc.isClosedEmbedding hci).isEmbedding
  have hw2 : ∀ w : closedBall (0 : ℂ) 2, ‖(w : ℂ)‖ ≤ 2 := fun w => mem_closedBall_zero_iff.1 w.2
  have h0 : ∀ i w, c i (0, w) = T.param (endPoint i false w) := fun i w => hj.injective (by
    simp [c, hc₀, hparam, (hρend _).1, standardArc_zero (hw2 w)])
  have h1 : ∀ i w, c i (1, w) = T.param (endPoint i true w) := fun i w => hj.injective (by
    simp [c, hc₀, hparam, (hρend _).2, standardArc_one (hw2 w)])
  have hn : ∀ i t w, t ≠ 0 → t ≠ 1 →
      c i (t, w) ∉ TopManifold.manifoldBoundary 3 T.carrier := fun i t w ht0 ht1 hb => by
    rw [← T.range_param] at hb
    obtain ⟨q, hq⟩ := hb
    have e := congrArg j hq
    simp only [c, ContinuousMap.coe_mk, hc₀, hparam] at e
    obtain ⟨hqc, hqo⟩ := mem_modelSurface_zero.1 q.2
    have e' := Canon.toSphereThree_injective (hinj (hout fun ⟨x, hx, hxe⟩ =>
      hqo (Canon.toSphereThree_injective hxe ▸ hx)) (hP i _ (hdom (t, w))) e)
    exact hqo (e' ▸ standardArc_mem_openCube
      ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
      lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩ (hρ2 _ (hdom (t, w))))
  have hcirc : ∀ i (p : TubeDomain), ‖(p.2 : ℂ)‖ = 1 → c i p = T.tube i p := fun i p hp =>
    hj.injective (by simp [c, hc₀, hρ1 _ _ hp, htube i p hp.le])
  have hdisc : ∀ i, c i '' {p | ‖(p.2 : ℂ)‖ < 1} = T.tube i '' {p | ‖(p.2 : ℂ)‖ < 1} := fun i => by
    have hball : ∀ (t : ℝ) {w : ℂ}, ‖w‖ < 1 → ‖ρ (t, w)‖ < 1 := fun t w hw =>
      mem_ball_zero_iff.1 ((hρball t).subset (mem_image_of_mem _ (mem_ball_zero_iff.2 hw)))
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      have hlt := hball t hw
      refine ⟨(t, ⟨ρ ((t : ℝ), (w : ℂ)), mem_closedBall_zero_iff.2 (by linarith)⟩), hlt,
        hj.injective ?_⟩
      rw [htube i _ hlt.le]
      simp [c, hc₀]
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := (hρball t).symm.subset (mem_ball_zero_iff.2 hw)
      have hv1 := mem_ball_zero_iff.1 hv
      refine ⟨(t, ⟨v, mem_closedBall_zero_iff.2 (by linarith)⟩), hv1, hj.injective ?_⟩
      rw [htube i _ (le_of_lt hw)]
      simp [c, hc₀, show ρ ((t : ℝ), v) = w from hvw]
  exact ⟨c, hc, h0, h1, hn, fun M h => h.retube c hc h0 h1 hn hdisc hcirc, hc₀⟩

/-- **The presentation of a straightened exterior.** A gluing on a link in the cube which reads
the capped exterior of a bottom-top tangle as a map equal to the identity near the outside of the
cube gives a straight surgery presentation of that tangle with other margins. -/
theorem exists_presentation_of_straightened (T : BottomTopTangle g f)
    (N : Canon.ClosedOrientedManifold 3)
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier} {j : C(T.carrier, N.carrier)}
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hj : IsEmbedding j) (hrange : range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ)
    (hparam : ∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q))
    (htube : ∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
      j (T.tube i p) = a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), (p.2 : ℂ)))))
    {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → Space}
    {ψ : Canon.SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    {D : N.carrier ≃ₜ N.carrier} {V W : Set Canon.SphereThree}
    {e : Canon.SphereThree → Canon.SphereThree}
    (hL : L.IsSurgeryGluing N.orientation τ ψ σ) (hτ : ∀ j p, τ j p ∈ openCube)
    (hV : IsOpen V) (hVP : V ⊆ P) (hW : IsOpen W)
    (hWout : (Canon.toSphereThree '' openCube)ᶜ ⊆ W) (hWV : W ⊆ V)
    (hVarc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ V)
    (he : ∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) (heinj : InjOn e V)
    (heid : EqOn e id W) (heL : ∀ q ∈ V, e q ∉ L.sphereImage)
    (heD : ∀ q ∈ V, D (ψ (e q)) = a q) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ (τ' : Fin L.numComponents → ℝ × ℂ → Space)
        (σ' : Fin L.numComponents → ℝ × ℂ → N.carrier)
        (S : FramedTangleB (g + f) L.numComponents),
        L.IsSurgeryGluing N.orientation τ' ψ σ' ∧ IsStraightPresentation S T' (fun _ => 1) ∧
        (∀ j t, TangleB.toSpace (S.circle j t) = L.curve j t + !₂[1, 0, 1]) ∧
        ∀ j t, TangleB.toSpace (S.circleFrame j t) = fderiv ℝ (τ' j) (t, 0) (0, 1) := by
  have hVout : (Canon.toSphereThree '' openCube)ᶜ ⊆ V := hWout.trans hWV
  obtain ⟨ρ, K, ⟨hρ, hρ2, hρinj, hρend, hρ1, hρball⟩, hK, hKs, hKend, hKint, hKinj, hKd, δ₀, hδ₀,
      hKflat, hKe⟩ :=
    exists_straightArcTubes hV hW hWout hWV hVarc he heinj heid
  -- thin tubes of the link, away from the arcs
  have hC : IsClosed (⋃ i, K i '' (Icc (0 : ℝ) 1 ×ˢ closedBall 0 2)) :=
    (isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hK i).continuous).isClosed
  have hcore : ∀ i t, L.curve i t ∉ ⋃ i, K i '' (Icc (0 : ℝ) 1 ×ˢ closedBall 0 2) := fun i t h => by
    obtain ⟨k, p, hp, hpe⟩ := mem_iUnion.1 h
    obtain ⟨hpV, hpK⟩ := hKs k p hp
    exact heL _ hpV ⟨L.curve i t, mem_iUnion.2 ⟨i, t, rfl⟩, by rw [← hpe, hpK]⟩
  choose δ hδ hδC using fun i => hL.tubes.exists_thin i hC (hcore i)
  have hdisj : ∀ i (p : ℝ × ℂ) k, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2,
      τ i (p.1, Canon.squeeze (δ i) p.2) ≠ K k q := fun i p k q hq h =>
    hδC i _ _ (Canon.norm_squeeze_lt (hδ i) _) (mem_iUnion.2 ⟨k, q, hq, h.symm⟩)
  have hL' := hL.shrink hδ
  have hτ' : ∀ i (p : ℝ × ℂ), τ i (p.1, Canon.squeeze (δ i) p.2) ∈ openCube := fun i p => hτ i _
  -- the framed tangle
  obtain ⟨S, hS, hSwidth, hSflat, hScirc, hSframe⟩ :=
    exists_framedTangle hL'.tubes hτ' hK hKend hKint hKinj hKd hδ₀ hKe hdisj
  -- the retubed tangle
  obtain ⟨c, hc, h0, h1, hn, hpres, hjc⟩ := exists_retubed T N hinj
    (fun q hq => (hloc q hq).contMDiffAt.continuousAt.continuousWithinAt) (hVout.trans hVP) hj
    hrange hparam htube hρ hρ2 hρinj hρend hρ1 hρball fun i p hp => hVP (hKs i p hp).1
  -- the pieces of the surgery
  have hfix : ∀ p ∈ (Canon.toSphereThree '' openCube)ᶜ,
      p ∉ L.sphereImage ∧ D (ψ p) = a p := fun p hp => by
    have h : e p = p := heid (hWout hp)
    have hL₁ := heL p (hVout hp)
    have hD₁ := heD p (hVout hp)
    rw [h] at hL₁ hD₁
    exact ⟨hL₁, hD₁⟩
  obtain ⟨h, ν, hjh, hh, hν, hcov, hmeet, hglue⟩ := exists_surgeryMaps N
    (fun x ⟨x0, x1, x2⟩ => ⟨x0.le, x1.le, x2.le⟩ : openCube ⊆ standardCube) hj hrange hL' hτ'
    fun p hp => hfix p fun ⟨x, ⟨x0, x1, x2⟩, hx⟩ => hp ⟨x, ⟨x0.le, x1.le, x2.le⟩, hx⟩
  let T' : BottomTopTangle g f :=
    { toCobordism := T.toCobordism, tube := c, isEmbedding_tube := hc, tube_zero := h0,
      tube_one := h1, tube_notMem := hn }
  refine ⟨T', rfl, hpres, _, _, S, hL', ⟨hSwidth, fun _ => one_pos, K, _, δ₀, hδ₀, hS, hKflat,
    hSflat, h, ν, hh, hν, hcov, hmeet, fun q q' hq => hj.injective ?_,
      fun q i p hq => hj.injective ?_, hglue⟩, hScirc, hSframe⟩
  · erw [hjh]; rw [hparam, hq]
    exact (hfix _ fun ⟨x, hx, hxe⟩ =>
      (mem_modelSurface_zero.1 q'.2).2 (Canon.toSphereThree_injective hxe ▸ hx)).2
  · obtain ⟨hpV, hpK⟩ := hKs i ((p.1 : ℝ), (p.2 : ℂ)) ⟨p.1.2, p.2.2⟩
    erw [hjh]; rw [hjc, hq, hpK]
    exact heD _ hpV

end FiniteTypeFoundations

end
