/-
Regular coefficients along a fixed path of frames, given the local models of irreducible solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.PathPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularContraction
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeSpaceCountable

/-!
# Regular coefficients along a fixed path of frames

Given coefficients and the surfaces of coefficients of summable sequences added to them make the
gradients of a contraction a family over the parameter and the sequence.  So the pairs of a
parameter inside the interval and an irreducible solution fall into countably many pieces compact
on classes, and models of regularity at their points give coefficients near the given ones with a
regular contraction.  At one parameter they give coefficients at which every irreducible solution
is transversely cut out.

## Main definitions

* `FarTopology.InstantonClosed.surfaceGradient`: the family.
* `FarTopology.InstantonClosed.contractionPiece`: the pieces of a contraction.
* `FarTopology.InstantonClosed.IsOntoSolution`: a solution is transversely cut out.

## Main results

* `FarTopology.InstantonClosed.isGradientFamily_surfaceGradient`: it is a family.
* `FarTopology.InstantonClosed.exists_isRegularContraction_of_models`: regular contractions.
* `FarTopology.InstantonClosed.exists_isOntoSolution_of_models`: regular coefficients at one
  parameter.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ) (c₀ : ℝ → ℝ → ℕ → ℝ)
  (F : ℝ → OrientedFrame o)

/-- The gradients of the contraction with the surface of a sequence added to given coefficients,
over the parameter and the sequence. -/
def surfaceGradient (x : ℝ × lp (fun _ : ℕ => P.Element) 1) : ℝ → Form M → Form M :=
  contractionGradient H K T (c₀ + surfaceCoeff P T x.2) x.1

/-- The pairs of a parameter at distance at least `1 / (k + 5)` from the ends of `[1/4, 3/4]` and a
solution of the piece `k` at it. -/
def contractionPiece (k : ℕ) (a : lp (fun _ : ℕ => P.Element) 1) : Set (ℝ × (ℝ → Form M)) :=
  {p | p.1 ∈ Icc (1 / 4 + 1 / (k + 5 : ℝ)) (3 / 4 - 1 / (k + 5 : ℝ)) ∧
    p.2 ∈ pathPiece P π F (surfaceGradient H K T c₀ (p.1, a)) k}

/-- The solution of a path of frames and gradients is transversely cut out. -/
def IsOntoSolution (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M)
    (A : ℝ → Form M) : Prop :=
  ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (pathLinearization e F G A u t).2 = (w t).2

variable {H K T c₀ F} {ρ₀ : ℝ → ℝ → P.Element} (hT : 0 ≤ T)
  (hρ₀ : Continuous fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
  (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)

include hT hρ₀ hc₀ hout in
/-- **The gradients are a family** over the parameter and the sequence. -/
theorem isGradientFamily_surfaceGradient :
    IsGradientFamily P π (T + 1) (surfaceGradient H K T c₀) := by
  have := P.completeSpace_element
  obtain ⟨hs, hb⟩ := contDiff_coefficientSurface P T
  obtain ⟨C, hC0, hC⟩ := hb 0
  have hlip : ∀ a b p, ‖coefficientSurface P T a p - coefficientSurface P T b p‖ ≤
      C * ‖a - b‖ := fun a b p => by
    have h := (norm_iteratedFDeriv_zero (f := coefficientSurface P T (a + (-1 : ℝ) • b))
      (x := p)).symm.trans_le (hC _ p)
    rwa [coefficientSurface_add_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at h
  refine isGradientFamily_contraction (X := ℝ × lp (fun _ : ℕ => P.Element) 1) H K hT Prod.fst
    continuous_fst (fun x => c₀ + surfaceCoeff P T x.2)
    (fun x t => ρ₀ x.1 t + coefficientSurface P T x.2 (2 * x.1 - 1 / 2, t)) (fun x t => ?_)
    (fun t => ?_) (fun x t ht => ?_) fun x => ?_
  · simp only [Pi.add_apply, hc₀]
    rfl
  · refine (hρ₀.comp (continuous_fst.prodMk continuous_const)).add (continuous_iff_continuousAt.2
      fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    have hp : Continuous fun y : ℝ × lp (fun _ : ℕ => P.Element) 1 =>
        coefficientSurface P T x.2 (2 * y.1 - 1 / 2, t) :=
      (hs x.2).continuous.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_const)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (hp.tendsto x)
    have h1 : Tendsto (fun y : ℝ × lp (fun _ : ℕ => P.Element) 1 => C * ‖y.2 - x.2‖) (𝓝 x)
        (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.tendsto x))).const_mul C
    refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) (by simpa using h1.add h2)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hlip _ _ _) (le_of_eq (by simp)))
  · have hz : coefficientSurface P T x.2 (2 * x.1 - 1 / 2, t) = 0 :=
      coefficientSurface_eq_zero P T _ fun h => by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 1)] at h
        exact absurd (abs_lt.2 h.2) (not_lt.2 ht)
    funext i
    show c₀ x.1 t i + (coefficientSurface P T x.2 (2 * x.1 - 1 / 2, t)).1 i = 0
    rw [hc₀, hout x.1 t ht, hz]
    exact add_zero 0
  · obtain ⟨N, hN⟩ := (isCompact_Icc (a := -(T + 1)) (b := T + 1)).exists_bound_of_continuousOn
      (hρ₀.comp (continuous_const.prodMk continuous_id) :
        Continuous fun t => ρ₀ x.1 t).continuousOn
    refine ⟨max N 0 + C * ‖x.2‖, fun t => ?_⟩
    show ‖ρ₀ x.1 t + coefficientSurface P T x.2 (2 * x.1 - 1 / 2, t)‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rcases le_total |t| (T + 1) with ht | ht
      · exact (hN t (abs_le.1 ht)).trans (le_max_left _ _)
      · rw [hout x.1 t ht, norm_zero]
        exact le_max_right _ _
    · exact norm_iteratedFDeriv_zero.symm.trans_le (hC x.2 _)

variable [T2Space M] [ConnectedSpace M]

include hT hρ₀ hc₀ hout in
/-- **Regular contractions from models**: with jet bounds along solutions, coefficients near the
given ones have a regular contraction on a fixed path of frames, if the pairs in the pieces have
regularity models. -/
theorem exists_isRegularContraction_of_models (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ} (hδ : 0 < δ)
    (hjet : HasUniformPathJetBounds e F fun x :
      (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) δ :
        Set (ℝ × lp (fun _ : ℕ => P.Element) 1)) => surfaceGradient H K T c₀ x.1)
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ p ∈ contractionPiece H K T c₀ F k a,
      HasRegularityModel (contractionPiece H K T c₀ F k)
        (fun a p => IsRegularPair H K T (c₀ + surfaceCoeff P T a) (fun _ => F) p)
        (fun p => (p.1, pathClass e F p.2)) dirs a p) :
    ∃ a, ‖a‖ < δ ∧ IsRegularContraction H K T (c₀ + surfaceCoeff P T a) (fun _ => F) := by
  have hG := isGradientFamily_surfaceGradient (H := H) (K := K) hT hρ₀ hc₀ hout
  refine exists_isRegularContraction_of_pieces H K T c₀ (fun _ => F) hδ
    (fun p => (p.1, pathClass e F p.2)) (contractionPiece H K T c₀ F) dirs
    (fun a _ r hr α hα β hβ A hA hirr => ?_) (fun k q hq a ha hlim p hp => ?_) hmodel
  · obtain ⟨k, hk⟩ := exists_mem_pathPiece (x := ((r, a) : ℝ × _)) hG hF hFe hα hβ hA hirr
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨j, hj⟩ := exists_nat_ge (1 / min (r - 1 / 4) (3 / 4 - r))
    have hm : 0 < min (r - 1 / 4) (3 / 4 - r) := lt_min (by linarith) (by linarith)
    have hj' : 1 / ((max j k : ℕ) + 5 : ℝ) ≤ min (r - 1 / 4) (3 / 4 - r) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hm).1 hj
      have h2 : (j : ℝ) ≤ (max j k : ℕ) := Nat.cast_le.2 (le_max_left j k)
      nlinarith
    exact ⟨max j k, (r, A), ⟨⟨by linarith [min_le_left (r - 1 / 4) (3 / 4 - r)],
      by linarith [min_le_right (r - 1 / 4) (3 / 4 - r)]⟩,
      pathPiece_mono (x := ((r, a) : ℝ × _)) (G := surfaceGradient H K T c₀) (le_max_right j k) hk⟩,
      id⟩
  · obtain ⟨r, hr, φ, hφ, hrlim⟩ := isCompact_Icc.tendsto_subseq fun n => (hp n).1
    have hx : Tendsto (fun n => ((p (φ n)).1, q (φ n))) atTop (𝓝 (r, a)) :=
      hrlim.prodMk_nhds (hlim.comp hφ.tendsto_atTop)
    have hjet' : HasUniformPathJetBounds e F
        fun n => surfaceGradient H K T c₀ ((p (φ n)).1, q (φ n)) := fun V L d hd =>
      (hjet V L d hd).imp fun B hB n => hB ⟨((p (φ n)).1, q (φ n)),
        ⟨⟨le_trans (le_add_of_nonneg_right (by positivity)) (hp (φ n)).1.1,
          (hp (φ n)).1.2.trans (sub_le_self _ (by positivity))⟩,
          mem_ball_zero_iff.2 (hq (φ n))⟩⟩
    obtain ⟨ψ, A₀, hψ, hA₀, hcls⟩ :=
      exists_subseq_pathClass hG hF hFe hx hjet' fun n => (hp (φ n)).2
    exact ⟨φ ∘ ψ, (r, A₀), hφ.comp hψ, ⟨hr, hA₀⟩,
      (hrlim.comp hψ.tendsto_atTop).prodMk_nhds hcls⟩

include hT hρ₀ hc₀ hout in
/-- **Regular coefficients at one parameter from models**: with jet bounds along solutions, near
the given coefficients are some at which every irreducible solution between critical points on the
fixed path of frames is transversely cut out, if the solutions in the pieces have models. -/
theorem exists_isOntoSolution_of_models (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ} (hδ : 0 < δ) (r : ℝ)
    (hjet : HasUniformPathJetBounds e F
      fun a : Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) δ =>
        surfaceGradient H K T c₀ (r, a.1))
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ A ∈ pathPiece P π F (surfaceGradient H K T c₀ (r, a)) k,
      HasRegularityModel (fun a => pathPiece P π F (surfaceGradient H K T c₀ (r, a)) k)
        (fun a A => IsOntoSolution e F (surfaceGradient H K T c₀ (r, a)) A) (pathClass e F)
        dirs a A) :
    ∃ a, ‖a‖ < δ ∧ ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P π, ∀ A,
      IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A →
        (∃ t, IsIrreducible (F t) (A t)) →
          IsOntoSolution e F (surfaceGradient H K T c₀ (r, a)) A := by
  have := P.completeSpace_element
  have hG := isGradientFamily_surfaceGradient (H := H) (K := K) hT hρ₀ hc₀ hout
  obtain ⟨a, ha, hreg⟩ := exists_mem_regular (cls := pathClass e F) (dirs := dirs)
    (Reg := fun a A => IsOntoSolution e F (surfaceGradient H K T c₀ (r, a)) A)
    (Metric.isOpen_ball (x := 0) (ε := δ)) ⟨0, Metric.mem_ball_self hδ⟩
    (fun k a => pathPiece P π F (surfaceGradient H K T c₀ (r, a)) k)
    (fun k q hq a ha hlim A hA => exists_subseq_pathClass hG hF hFe
      (tendsto_const_nhds.prodMk_nhds hlim)
      (fun V L d hd => (hjet V L d hd).imp fun B hB n => hB ⟨q n, hq n⟩) hA)
    fun k a ha A hA => hmodel k a (mem_ball_zero_iff.1 ha) A hA
  refine ⟨a, mem_ball_zero_iff.1 ha, fun α hα β hβ A hA hirr => ?_⟩
  obtain ⟨k, hk⟩ := exists_mem_pathPiece (x := ((r, a) : ℝ × _)) hG hF hFe hα hβ hA hirr
  exact hreg k A hk

end FarTopology.InstantonClosed

end
