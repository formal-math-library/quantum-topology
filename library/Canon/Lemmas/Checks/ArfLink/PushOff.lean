/-
Push-offs of the simple closed curves of a Seifert surface.
-/
import Canon.Lemmas.Checks.ArfLink.Homology
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.SeifertJump
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# Push-offs of the curves of a Seifert surface

Let `F` be a Seifert surface in `ℝ³` with positive unit normal field `ν`, and `C` a simple closed
curve in its interior.

## Main results

* `Checks.ArfLink.exists_isNormalPushOff`: the curve has a push-off in a normal direction.
* `Checks.ArfLink.eventually_linkingParity_eq`: the parity of every push-off is the parity of the
  linking number of the curve with its push-off along `ν`.
-/

open SeifertArf Set Metric Knot Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.ArfLink

/-- Let `k` be a family of curves that starts at a curve of a surface and leaves it to the side of
the unit normal field `n`.  Soon after the start, the segments from the points of the family to
those of the push-off along `n` do not meet the surface. -/
theorem eventually_forall_segment_notMem {F B : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ B, IsSurfaceAt F p) (hedge : ∀ p ∈ B, IsSurfaceWithEdgeAt F B p)
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hn : Continuous n)
    (h1 : ∀ p ∈ F, ‖n p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (n (γ 0)) w = 0)
    {k : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hk : ∀ θ, ContDiffAt ℝ 1 k (θ, 0))
    (hkF : ∀ θ, k (θ, 0) ∈ F) (hpos : ∀ θ, 0 < inner ℝ (n (k (θ, 0))) (fderiv ℝ k (θ, 0) (0, 1)))
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ θ ∈ K, 0 < x.1 → 0 < x.2 → ∀ s ∈ Icc (0 : ℝ) 1,
      k (θ, 0) + ((1 - s) • (k (θ, x.1) - k (θ, 0)) + (s * x.2) • n (k (θ, 0))) ∉ F := by
  refine hK.eventually_forall_of_forall_eventually fun θ₀ _ => ?_
  set u := fderiv ℝ k (θ₀, 0) (0, 1) with hu
  set a := inner ℝ (n (k (θ₀, 0))) u with ha
  have ha0 : 0 < a := hpos θ₀
  let κ := min 1 (a / (2 * (‖u‖ + a / 4)))
  have hκ : 0 < κ := by positivity
  obtain ⟨δ, hδ, hcone⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge hn.continuousOn ho hκ
  have hkc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => k (z.2, 0)) (0, θ₀) :=
    (hk θ₀).continuousAt.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.2, (0 : ℝ)))
      (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.2, (0 : ℝ))).continuousAt
  have e1 : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (0, θ₀),
      ‖k (z.2, z.1.1) - k (z.2, 0) - fderiv ℝ k (θ₀, 0) ((z.2, z.1.1) - (z.2, 0))‖ ≤
        a / 4 * ‖((z.2, z.1.1) - (z.2, 0) : ℝ × ℝ)‖ := by
    have h := ((hk θ₀).hasStrictFDerivAt (by simp)).isLittleO.def (show 0 < a / 4 by positivity)
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ => (((z.2, z.1.1), (z.2, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
      fun_prop
    exact (hc.tendsto (0, θ₀)).eventually h
  have e2 : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (0, θ₀), 3 * a / 4 < inner ℝ (n (k (z.2, 0))) u := by
    refine ((hn.continuousAt.comp hkc).inner continuousAt_const).eventually_const_lt ?_
    change 3 * a / 4 < a
    linarith
  have e3 : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (0, θ₀), |z.1.1| * (‖u‖ + a / 4) + |z.1.2| < δ := by
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ => |z.1.1| * (‖u‖ + a / 4) + |z.1.2| := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [e1, e2, e3] with ⟨⟨t, ε⟩, θ⟩ h2 h3 h4 ht hε s hs
  dsimp only at h2 h3 h4 ht hε ⊢
  set p := k (θ, 0)
  set w := k (θ, t) - p
  have hN : ‖n p‖ = 1 := h1 p (hkF θ)
  have ht1 : ((θ, t) - (θ, 0) : ℝ × ℝ) = t • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have ht2 : ‖t • ((0, 1) : ℝ × ℝ)‖ = t := by
    rw [norm_smul, Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one,
      Real.norm_of_nonneg ht.le]
  rw [ht1, map_smul, ht2, ← hu] at h2
  rw [abs_of_pos ht, abs_of_pos hε] at h4
  have h5 : t * (a / 2) ≤ inner ℝ (n p) w := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm (n p) (w - t • u))
    rw [inner_sub_right, inner_smul_right, hN, one_mul] at h
    nlinarith
  have h6 : ‖w‖ ≤ t * (‖u‖ + a / 4) := by
    have h := norm_add_le (w - t • u) (t • u)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg ht.le] at h
    linarith
  have h7 : ‖(1 - s) • w + (s * ε) • n p‖ ≤ (1 - s) * (t * (‖u‖ + a / 4)) + s * ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hN, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hs.2),
      Real.norm_of_nonneg (mul_nonneg hs.1 hε.le)]
    gcongr
    exact sub_nonneg.2 hs.2
  have h8 : (1 - s) * (t * (a / 2)) + s * ε ≤ inner ℝ (n p) ((1 - s) • w + (s * ε) • n p) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hN]
    nlinarith [sub_nonneg.2 hs.2]
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (‖u‖ + a / 4) ≤ a / 2 := by
    have hu0 : 0 < ‖u‖ + a / 4 := by positivity
    calc
      _ ≤ a / (2 * (‖u‖ + a / 4)) * (‖u‖ + a / 4) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hpos' : 0 < (1 - s) * (t * (a / 2)) + s * ε := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have := sub_nonneg.2 hs.2; positivity
  refine hcone p (hkF θ) _ (fun h => ?_) (h7.trans_lt ?_) ?_
  · rw [h, inner_zero_right] at h8
    linarith
  · have h9 : 0 < t * (‖u‖ + a / 4) := by positivity
    nlinarith [hs.1, hs.2]
  · refine le_trans ?_ h8
    have h10 := sub_nonneg.2 hs.2
    have h11 : κ * ‖(1 - s) • w + (s * ε) • n p‖ ≤
        κ * ((1 - s) * (t * (‖u‖ + a / 4)) + s * ε) := by gcongr
    have h12 : (1 - s) * t * (κ * (‖u‖ + a / 4)) ≤ (1 - s) * t * (a / 2) := by gcongr
    have h13 : κ * (s * ε) ≤ s * ε := mul_le_of_le_one_left (mul_nonneg hs.1 hε.le) hκ1
    linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {f : S → EuclideanSpace ℝ (Fin 3)}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A field orthogonal to the velocities of the curves of an embedded surface is orthogonal to the
differential of the embedding. -/
theorem inner_eq_zero_of_hasMFDerivAt {x : S}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasMFDerivAt (𝓡∂ 2) (𝓡 3) f x D)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ range f) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hx : (𝓡∂ 2).IsInteriorPoint x) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (ν (f x)) (D v) = 0 := by
  let φ := extChartAt (𝓡∂ 2) x
  have h1 : HasFDerivAt (f ∘ φ.symm) D (φ x) := by
    have h := hD.2
    exact HasFDerivWithinAt.hasFDerivAt h (mem_interior_iff_mem_nhds.1 hx)
  have h2 : HasDerivAt (fun s : ℝ => φ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ x)
  have h0 : φ x + (0 : ℝ) • v = φ x := by rw [zero_smul, add_zero]
  have h3 : HasDerivAt (fun s : ℝ => f (φ.symm (φ x + s • v))) (D v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := f ∘ φ.symm) (0 : ℝ) (by rw [h0]; exact h1) h2
  have h4 := ho _ _ (fun s _ => mem_range_self _) h3.hasDerivWithinAt
  rwa [h0, extChartAt_to_inv] at h4

/-- The image of an injective map of the plane into space that is orthogonal to the vector `n` is
the plane orthogonal to `n`. -/
theorem exists_eq_of_inner_eq_zero {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : Function.Injective D) {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (ho : ∀ v, inner ℝ n (D v) = 0) {u : EuclideanSpace ℝ (Fin 3)} (hu : inner ℝ n u = 0) :
    ∃ v, D v = u := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h2 : LinearMap.range D.toLinearMap = (ℝ ∙ n)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (ho v)
    · rw [LinearMap.finrank_range_of_inj hD,
        Submodule.finrank_orthogonal_span_singleton (n := 2) hn]
      simp
  exact h2.ge (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : EuclideanSpace ℝ (Fin 3) → M}

/-- A curve of space is tangent to a surface exactly when its image under an immersion is tangent to
the image of the surface. -/
theorem mfderiv_mem_range_iff {x : S} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hP : MDifferentiableAt (𝓡 3) (𝓡 3) P (f x))
    (hPi : Function.Injective (mfderiv (𝓡 3) (𝓡 3) P (f x))) (h0 : q 0 = f x)
    (hq : HasDerivAt q w 0) (hD : HasMFDerivAt (𝓡∂ 2) (𝓡 3) f x D) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P (q t)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈
      (range fun v => (mfderiv (𝓡∂ 2) (𝓡 3) (P ∘ f) x v : EuclideanSpace ℝ (Fin 3))) ↔
        ∃ v, D v = w := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) P (f x)
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.toSpanSingleton ℝ w
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := A.comp B
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (P ∘ q) 0 T :=
    (h0 ▸ hP.hasMFDerivAt : HasMFDerivAt (𝓡 3) (𝓡 3) P (q 0) A).comp (0 : ℝ)
      hq.hasFDerivAt.hasMFDerivAt
  have e1 (v) : mfderiv (𝓡∂ 2) (𝓡 3) (P ∘ f) x v = A (D v) :=
    DFunLike.congr_fun (hP.hasMFDerivAt.comp x hD).mfderiv v
  have e2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P (q t)) 0 (1 : ℝ) = A w :=
    (DFunLike.congr_fun h1.mfderiv (1 : ℝ)).trans
      (congrArg A (ContinuousLinearMap.toSpanSingleton_apply_one _ _))
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hPi ((e1 v).symm.trans (hv.trans e2))⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, (e1 v).trans e2.symm⟩

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {C : C(Circle, S)}

/-- A curve in the interior of a surface of space has a push-off in every manifold in which space
is immersed injectively. -/
theorem exists_isNormalPushOff_comp (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P) (hPinj : Function.Injective P)
    (hPi : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) P p)) (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν) (hC : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C)
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (C z)) :
    ∃ D : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ), IsNormalPushOff (P ∘ f) C fun z => (D z).1 := by
  obtain ⟨⟨g, hg⟩, hi, he, hν, h1, ho⟩ := hF
  have hcomp : IsCompact (range f) := isCompact_iff_compactSpace.2 hg.compactSpace
  obtain ⟨ε, hε0, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_forall_add_smul_notMem hcomp hi he hν.continuous.continuousOn h1
      fun γ w hγ hw => (ho γ w hγ hw).1)
  have hε' : (0 : ℝ) < ε := hε0
  let G : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    f (C q.1) + (ε / 2 * q.2) • ν (f (C q.1))
  have hG : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ G := by
    have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : Circle × ℝ => f (C q.1) :=
      hf.comp (hC.comp contMDiff_fst)
    exact h2.add ((contMDiff_const.mul contMDiff_snd).smul (hν.contMDiff.comp h2))
  have hG0 : ∀ z, G (z, 0) = f (C z) := fun z => by simp [G]
  have hoff : ∀ z, ∀ t ∈ Ioc (0 : ℝ) 1, P (G (z, t)) ∉ range (P ∘ f) := by
    rintro z t ht ⟨x, hx⟩
    refine hε (a := ε / 2 * t) ⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩ (f (C z))
      (mem_range_self _) ⟨x, hPinj hx⟩
  let D : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ) :=
    ⟨fun z => ⟨P (G (z, 1)), fun ⟨x, hx⟩ => hoff z 1 ⟨one_pos, le_rfl⟩ ⟨C x, hx⟩⟩,
      (hP.continuous.comp (hG.continuous.comp (by fun_prop))).subtype_mk _⟩
  refine ⟨D, fun q => P (G q), hP.comp hG, fun z => congrArg P (hG0 z), fun z => rfl,
    fun z h => ?_, fun z t ht => hoff z t ht⟩
  have h2 : HasDerivAt (fun t : ℝ => G (z, t)) ((ε / 2) • ν (f (C z))) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => ε / 2 * t) (ε / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ε / 2)
    exact (h3.smul_const (ν (f (C z)))).const_add (f (C z))
  have hD := (hf.mdifferentiableAt (by simp) (x := C z)).hasMFDerivAt
  obtain ⟨v, hv⟩ := (mfderiv_mem_range_iff (hP.mdifferentiableAt (by simp)) (hPi _) (hG0 z) h2
    hD).1 h
  have h4 := inner_eq_zero_of_hasMFDerivAt hD (fun γ w hγ hw => (ho γ w hγ hw).1) (hint z) v
  rw [hv, inner_smul_right, real_inner_self_eq_norm_sq, h1 _ (mem_range_self _)] at h4
  linarith

/-- **Every push-off is homotopic to one along the normal field**, to one side or the other, in the
complement of the curve. -/
theorem exists_eventually_homotopic {R : M → EuclideanSpace ℝ (Fin 3)}
    (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P) (hPi : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) P p))
    (hU : IsOpen (range P)) (hR : ContMDiffOn (𝓡 3) (𝓡 3) ∞ R (range P)) (hRP : ∀ p, R (P p) = p)
    (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (hfi : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν)
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (C z)) {D : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ)}
    (hD : IsNormalPushOff (P ∘ f) C fun z => (D z).1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ D' : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ),
        (∀ z, (D' z).1 = P (f (C z) + (σ * ε) • ν (f (C z)))) ∧ D.Homotopic D' := by
  obtain ⟨⟨g, hg⟩, hi, he, hν, h1, ho⟩ := hF
  have hcomp : IsCompact (range f) := isCompact_iff_compactSpace.2 hg.compactSpace
  obtain ⟨H, hH, h0, h1', hv, hoff⟩ := hD
  have hPR : ∀ y ∈ range P, P (R y) = y := by rintro _ ⟨p, rfl⟩; rw [hRP]
  let k : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => R (H (Circle.exp q.1, q.2))
  have hmem : ∀ z, H (z, 0) ∈ range P := fun z => ⟨f (C z), (h0 z).symm⟩
  have hk0 : ∀ θ, k (θ, 0) = f (C (Circle.exp θ)) := fun θ => by
    change R (H (Circle.exp θ, 0)) = _
    rw [h0]
    exact hRP _
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ => H (Circle.exp q.1, q.2) :=
    hH.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  have hk : ∀ θ, ContDiffAt ℝ ∞ k (θ, 0) := fun θ =>
    ((hR.contMDiffAt (hU.mem_nhds (hmem _))).comp (θ, (0 : ℝ)) hE.contMDiffAt).contDiffAt
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => fderiv ℝ k (θ, 0) (0, 1)
  -- the velocity is not tangent to the surface
  have hne : ∀ θ, inner ℝ (ν (k (θ, 0))) (u θ) ≠ 0 := by
    intro θ h
    have hD := (hf.mdifferentiableAt (by simp) (x := C (Circle.exp θ))).hasMFDerivAt
    have hq : HasDerivAt (fun t : ℝ => k (θ, t)) (u θ) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (θ, t)) ((0, 1) : ℝ × ℝ) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ))
      exact ((hk θ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have hev : (fun t : ℝ => H (Circle.exp θ, t)) =ᶠ[𝓝 0] fun t => P (k (θ, t)) := by
      have hc : Continuous fun t : ℝ => H (Circle.exp θ, t) := hH.continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem _))] with t ht
      exact (hPR _ ht).symm
    refine hv (Circle.exp θ) ?_
    rw [hev.mfderiv_eq]
    rw [hk0] at h
    exact (mfderiv_mem_range_iff (hP.mdifferentiableAt (by simp)) (hPi _) (hk0 θ) hq hD).2
      (exists_eq_of_inner_eq_zero (hfi _)
        (fun h0 => by simpa [h0] using h1 _ (mem_range_self (C (Circle.exp θ))))
        (inner_eq_zero_of_hasMFDerivAt hD (fun γ w hγ hw => (ho γ w hγ hw).1) (hint _)) h)
  have hcont : Continuous fun θ => inner ℝ (ν (k (θ, 0))) (u θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have hc : ContinuousAt (fun θ : ℝ => (θ, (0 : ℝ))) θ := by fun_prop
    refine (hν.continuous.continuousAt.comp ((hk θ).continuousAt.comp
      (f := fun θ : ℝ => (θ, (0 : ℝ))) hc)).inner ?_
    exact (((hk θ).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (f := fun θ : ℝ => (θ, (0 : ℝ))) hc).clm_apply continuousAt_const
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ θ, 0 < σ * inner ℝ (ν (k (θ, 0))) (u θ) := by
    by_cases h : ∀ θ, 0 < inner ℝ (ν (k (θ, 0))) (u θ)
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · refine ⟨-1, .inr rfl, fun θ => ?_⟩
      by_contra hθ
      obtain ⟨θ', hθ'⟩ := not_forall.1 h
      obtain ⟨θ'', h''⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨θ', not_lt.1 hθ'⟩
        ⟨θ, by linarith⟩
      exact hne θ'' h''
  have hσ2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hev := eventually_forall_segment_notMem hcomp hi he (n := fun p => σ • ν p)
    (hν.continuous.const_smul σ)
    (fun p hp => by rw [norm_smul, h1 p hp, mul_one, Real.norm_eq_abs, hσ2])
    (fun γ w hγ hw => by rw [inner_smul_left, (ho γ w hγ hw).1, mul_zero])
    (fun θ => (hk θ).of_le (by simp)) (fun θ => hk0 θ ▸ mem_range_self _)
    (fun θ => by simpa [inner_smul_left] using hpos θ) (isCompact_Icc (a := 0) (b := 2 * Real.pi))
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ θ ∈ Icc 0 (2 * Real.pi), H (Circle.exp θ, t) ∈ range P := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => H (Circle.exp z.2, z.1) :=
      hH.continuous.comp (by fun_prop)
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem _))
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at hev
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((hev.curry).and hev').filter_mono nhdsWithin_le_nhds |>.and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [ht1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
  have hexp : ∀ z : Circle, ∃ θ ∈ Icc 0 (2 * Real.pi), Circle.exp θ = z := fun z => by
    obtain ⟨θ, hθ, h⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
    exact ⟨θ, ⟨hθ.1, hθ.2.le⟩, h.symm.trans (Circle.exp_arg z)⟩
  have hPt : ∀ z, H (z, t) ∈ range P := fun z => by
    obtain ⟨θ, hθ, rfl⟩ := hexp z
    exact ht2 θ hθ
  have hPinj : Function.Injective P := fun p q h => by rw [← hRP p, h, hRP]
  have hseg : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, P (f (C z) + ((1 - s) • (R (H (z, t)) - f (C z)) +
      (s * ε) • σ • ν (f (C z)))) ∉ range ((P ∘ f) ∘ C) := by
    rintro z s hs ⟨x, hx⟩
    obtain ⟨θ, hθ, rfl⟩ := hexp z
    have h := hε θ hθ ht.1 hε0 s hs
    rw [hk0] at h
    exact h ⟨C x, hPinj hx⟩
  have hfC : Continuous fun z => f (C z) := hf.continuous.comp C.continuous
  have hνC : Continuous fun z => ν (f (C z)) := hν.continuous.comp hfC
  have hRH : Continuous fun z => R (H (z, t)) :=
    hR.continuousOn.comp_continuous (hH.continuous.comp (by fun_prop)) hPt
  let D₁ : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ) :=
    ⟨fun z => ⟨H (z, t), fun ⟨x, hx⟩ => hoff z t ⟨ht.1, ht.2.le⟩ ⟨C x, hx⟩⟩,
      (hH.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hoff' : ∀ z, P (f (C z) + (σ * ε) • ν (f (C z))) ∉ range ((P ∘ f) ∘ C) := fun z => by
    have h := hseg z 1 ⟨zero_le_one, le_rfl⟩
    rwa [sub_self, zero_smul, zero_add, one_mul, smul_smul, mul_comm ε] at h
  have hc' : Continuous fun z => P (f (C z) + (σ * ε) • ν (f (C z))) :=
    hP.continuous.comp (hfC.add (hνC.const_smul (σ * ε)))
  let D' : C(Circle, ↥(range ((P ∘ f) ∘ C))ᶜ) := ⟨fun z => ⟨_, hoff' z⟩, hc'.subtype_mk _⟩
  refine ⟨D', fun z => rfl, ContinuousMap.Homotopic.trans (g := D₁) ⟨⟨⟨fun q =>
    ⟨H (q.2, 1 + q.1 * (t - 1)), fun ⟨x, hx⟩ => hoff q.2 _ ?_ ⟨C x, hx⟩⟩, ?_⟩, fun z => ?_,
      fun z => ?_⟩⟩ ⟨⟨⟨fun q => ⟨_, hseg q.2 q.1 q.1.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · have h2 := q.1.2.1
    have h3 := q.1.2.2
    constructor <;> nlinarith [ht.1, ht.2]
  · exact (hH.continuous.comp (by fun_prop)).subtype_mk _
  · exact Subtype.ext (by simp [h1'])
  · exact Subtype.ext (by simp [D₁])
  · refine (hP.continuous.comp ?_).subtype_mk _
    have c1 : Continuous fun q : unitInterval × Circle => (q.1 : ℝ) := by fun_prop
    exact (hfC.comp continuous_snd).add (((continuous_const.sub c1).smul ((hRH.comp
      continuous_snd).sub (hfC.comp continuous_snd))).add ((c1.mul continuous_const).smul
        ((hνC.comp continuous_snd).const_smul σ)))
  · exact Subtype.ext (by simp [D₁, hPR _ (hPt z)])
  · exact Subtype.ext (by simp [D', smul_smul, mul_comm])

section Parity

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic curves have the same linking parity. -/
theorem linkingParity_eq_of_homotopic {A : Set X} {D D' : C(Circle, ↥Aᶜ)} (h : D.Homotopic D') :
    linkingParity A D = linkingParity A D' := by
  simp only [linkingParity, ← LinearMap.range_eq_bot, range_homologyMap_eq (.inl h)]

/-- Homeomorphisms preserve the linking parity. -/
theorem linkingParity_eq_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hB : ∀ x, e x ∈ B ↔ x ∈ A) {D : C(Circle, ↥Aᶜ)} {D' : C(Circle, ↥Bᶜ)}
    (h : ∀ z, (D' z).1 = e (D z).1) : linkingParity B D' = linkingParity A D := by
  let g : C(↥Aᶜ, ↥Bᶜ) := ⟨fun x => ⟨e x, fun hx => x.2 ((hB _).1 hx)⟩, by fun_prop⟩
  let g' : C(↥Bᶜ, ↥Aᶜ) :=
    ⟨fun y => ⟨e.symm y, fun hy => y.2 (by simpa using (hB _).2 hy)⟩, by fun_prop⟩
  have h1 : D' = g.comp D := ContinuousMap.ext fun z => Subtype.ext (h z)
  have h2 : D = g'.comp D' := ContinuousMap.ext fun z => Subtype.ext (by simp [g', h])
  have h3 : homologyMap D' = 0 ↔ homologyMap D = 0 :=
    ⟨fun h => by rw [h2, homologyMap_comp, h, LinearMap.comp_zero],
      fun h => by rw [h1, homologyMap_comp, h, LinearMap.comp_zero]⟩
  classical exact if_congr h3 rfl rfl

end Parity

/-- The parity of the push-off of a curve is that of the linking number, for links of the sphere
that come from space. -/
theorem linkingParity_stereoInv (Q : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    {c : Circle → EuclideanSpace ℝ (Fin 3)} (h0 : ∀ t : ℝ, Q 0 t = c (Circle.exp t))
    {D : C(Circle, ↥(range fun z => stereoInv (c z))ᶜ)}
    (hD : ∀ t : ℝ, (D (Circle.exp t)).1 = stereoInv (Q 1 t)) :
    linkingParity (range fun z => stereoInv (c z)) D =
      (curveLinkingNumber (Q 0) (Q 1) : ZMod 2) := by
  have hr : range (Q.toSphere 0) = range fun z => stereoInv (c z) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, by rw [Link.toSphere_apply, h0]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨Complex.arg z, by rw [Link.toSphere_apply, h0, Circle.exp_arg]⟩
  have key : ∀ (A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hA : range (Q.toSphere 0) = A)
      (D : C(Circle, ↥Aᶜ)), (∀ t : ℝ, (D (Circle.exp t)).1 = stereoInv (Q 1 t)) →
        linkingParity A D = (curveLinkingNumber (Q 0) (Q 1) : ZMod 2) := by
    rintro _ rfl D hD
    rw [linkingParity_eq_sphereLinkingNumber zero_ne_one hD, Link.sphereLinkingNumber_toSphere,
      Link.linkingNumber, if_neg zero_ne_one]
  exact key _ hr D hD

/-- A simple closed curve of a surface in space and its push-offs are links. -/
theorem exists_eventually_link (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f) (hfi : Function.Injective f)
    (hfd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν) (hC : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C)
    (hinj : Function.Injective C) (himm : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z))
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Q : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, Q 0 t = f (C (Circle.exp t))) ∧
        Q 1 = IsSeifertMatrix.pushOff ν (σ * ε) fun t => f (C (Circle.exp t)) := by
  obtain ⟨-, -, -, hν, h1, ho⟩ := hF
  have hs : ContMDiff (𝓡 1) (𝓡 3) ∞ (f ∘ C) := hf.comp hC
  have he : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (f ∘ C) :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hs (hfi.comp hinj) fun z => by
      rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))]
      exact (hfd _).comp (himm z)
  let K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofCircle (fun _ => f ∘ C) (fun _ => he) fun i j hij => (hij (Subsingleton.elim i j)).elim
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => f (C (Circle.exp t))
  have hc : ContDiff ℝ ∞ c := K₀.contDiff 0
  have hp : Function.Periodic c (2 * Real.pi) := K₀.periodic 0
  let K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
    { K₀ with
      framing := fun _ t => σ • ν (c t)
      contDiff_framing' := fun _ => (hν.comp hc).const_smul σ
      periodic_framing' := fun _ t => by simp only [hp t]
      not_tangent' := fun i t a h => by
        have h2 : HasDerivAt (fun s => c (t + s)) (deriv c t) 0 := by
          have h := (hc.differentiable (by simp) t).hasDerivAt
          exact HasDerivAt.comp_const_add t 0 (by rwa [add_zero])
        have h3 := (ho _ _ (fun s _ => mem_range_self _) h2.hasDerivWithinAt).1
        have h4 : ν (c t) = (σ⁻¹ * a) • deriv c t := by
          rw [mul_smul]
          exact ((inv_smul_smul₀ hσ _).symm.trans (congrArg (σ⁻¹ • ·) h))
        have h5 : inner ℝ (ν (c t)) (ν (c t)) = (0 : ℝ) := by
          nth_rewrite 2 [h4]
          rw [add_zero] at h3
          rw [inner_smul_right, h3, mul_zero]
        rw [real_inner_self_eq_norm_sq, h1 _ (mem_range_self _)] at h5
        norm_num at h5 }
  obtain ⟨_, ε₀, hε₀, h⟩ := K.exists_int_forall_linkingIntegral_pushoff
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  obtain ⟨-, Q, hQ0, hQ1⟩ := h ε hε.1 hε.2.le 0
  refine ⟨Q, fun t => congrFun hQ0 t, hQ1.trans (funext fun t => ?_)⟩
  change c t + ε • σ • ν (c t) = c t + (σ * ε) • ν (c t)
  rw [smul_smul, mul_comm]

variable (Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Space is immersed in the sphere, also after a diffeomorphism of the sphere. -/
theorem injective_mfderiv_comp_stereoInv (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Ψ ∘ stereoInv) p) := by
  rw [mfderiv_comp p ((Ψ.contMDiff (stereoInv p)).mdifferentiableAt (by simp))
    ((contMDiff_stereoInv p).mdifferentiableAt (by simp))]
  exact ((Ψ.mfderivToContinuousLinearEquiv (by simp) (stereoInv p)).injective).comp
    (mfderiv_stereoInv_injective p)

/-- A simple closed curve in the interior of a surface has a push-off. -/
theorem exists_isNormalPushOff (hf : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ f)
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν) (hC : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C)
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (C z)) :
    ∃ D : C(Circle, ↥(range ((fun x => Ψ (stereoInv (f x))) ∘ C))ᶜ),
      IsNormalPushOff (fun x => Ψ (stereoInv (f x))) C fun z => (D z).1 :=
  exists_isNormalPushOff_comp (P := Ψ ∘ stereoInv) (Ψ.contMDiff.comp contMDiff_stereoInv)
    (Ψ.injective.comp stereoInv_injective) (injective_mfderiv_comp_stereoInv Ψ) hf.contMDiff hF hC
    hint

/-- The parity of any push-off is that of the push-off along the normal field. -/
theorem eventually_linkingParity_eq [IsManifold (𝓡∂ 2) ∞ S]
    (hf : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ f)
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν) (hC : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C)
    (hinj : Function.Injective C) (himm : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z))
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (C z))
    {D : C(Circle, ↥(range ((fun x => Ψ (stereoInv (f x))) ∘ C))ᶜ)}
    (hD : IsNormalPushOff (fun x => Ψ (stereoInv (f x))) C fun z => (D z).1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingParity (range ((fun x => Ψ (stereoInv (f x))) ∘ C)) D =
      (curveLinkingNumber (fun t => f (C (Circle.exp t)))
        (IsSeifertMatrix.pushOff ν ε fun t => f (C (Circle.exp t))) : ZMod 2) := by
  have hfi : Function.Injective f := hf.isEmbedding.injective
  have hfd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x) := fun x =>
    (hf.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  have hU : range (Ψ ∘ stereoInv) = {Ψ spherePole}ᶜ := by
    rw [range_comp, range_stereoInv_eq_compl_pole, image_compl_eq (f := Ψ) Ψ.bijective,
      image_singleton]
  have hmaps : MapsTo Ψ.symm (range (Ψ ∘ stereoInv)) {spherePole}ᶜ := by
    rintro _ ⟨p, rfl⟩
    change Ψ.symm (Ψ (stereoInv p)) ≠ spherePole
    rw [Ψ.symm_apply_apply]
    exact stereoInv_ne_spherePole p
  obtain ⟨σ, hσ, h⟩ := exists_eventually_homotopic (P := Ψ ∘ stereoInv)
    (R := fun y => stereoProj (Ψ.symm y)) (Ψ.contMDiff.comp contMDiff_stereoInv)
    (injective_mfderiv_comp_stereoInv Ψ) (hU ▸ isOpen_compl_singleton)
    (contMDiffOn_stereoProj_coe.comp Ψ.symm.contMDiff.contMDiffOn hmaps)
    (fun p => by simp [stereoProj_stereoInv]) hf.contMDiff hfd hF hint hD
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : ContDiff ℝ ∞ fun t : ℝ => f (C (Circle.exp t)) :=
    (hf.contMDiff.comp (hC.comp contMDiff_circleExp)).contDiff
  -- the side does not matter
  have hside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber (fun t => f (C (Circle.exp t)))
      (IsSeifertMatrix.pushOff ν (σ * ε) fun t => f (C (Circle.exp t))) =
        curveLinkingNumber (fun t => f (C (Circle.exp t)))
          (IsSeifertMatrix.pushOff ν ε fun t => f (C (Circle.exp t))) := by
    rcases hσ with rfl | rfl
    · simp
    obtain ⟨⟨g, hg⟩, hi, he, hν, h1, ho⟩ := hF
    obtain ⟨ε₀, hε₀, hcol, hoff⟩ := exists_pos_forall_ne_add_smul
      (isCompact_iff_compactSpace.2 hg.compactSpace) hi he hν.continuous.continuousOn h1
      fun γ w hγ hw => (ho γ w hγ hw).1
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hp : Function.Periodic (fun t : ℝ => f (C (Circle.exp t))) (2 * Real.pi) := fun t => by
      simp only [Circle.periodic_exp t]
    rw [neg_one_mul, curveLinkingNumber, curveLinkingNumber,
      linkingIntegral_pushOff_eq_pushOff_neg hν (hcol ε hε.1 hε.2)
        (hoff (-ε) (neg_ne_zero.2 hε.1.ne') (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2))
        hc hc hp hp (fun _ => mem_range_self _) fun _ => mem_range_self _]
  filter_upwards [h, exists_eventually_link hf.contMDiff hfi hfd hF hC hinj himm hσ0, hside] with
    ε ⟨D', hD', hh⟩ ⟨Q, hQ0, hQ1⟩ hs
  have hmem : ∀ z, stereoInv (f (C z) + (σ * ε) • ν (f (C z))) ∉
      range fun z => stereoInv (f (C z)) := by
    rintro z ⟨w, hw⟩
    exact (D' z).2 ⟨w, (congrArg Ψ hw).trans (hD' z).symm⟩
  have hcont : Continuous fun z => stereoInv (f (C z) + (σ * ε) • ν (f (C z))) := by
    have h1 : Continuous fun z => f (C z) := hf.contMDiff.continuous.comp C.continuous
    exact contMDiff_stereoInv.continuous.comp
      (h1.add ((hF.2.2.2.1.continuous.comp h1).const_smul (σ * ε)))
  rw [← hs, linkingParity_eq_of_homotopic hh, ← hQ1, ← funext hQ0,
    ← linkingParity_stereoInv Q (c := fun z => f (C z)) hQ0
      (D := ⟨fun z => ⟨_, hmem z⟩, hcont.subtype_mk _⟩) fun t => by rw [hQ1]; rfl]
  refine linkingParity_eq_of_homeomorph Ψ.toHomeomorph (fun y => ?_) fun z => hD' z
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, Ψ.injective hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

end Checks.ArfLink
