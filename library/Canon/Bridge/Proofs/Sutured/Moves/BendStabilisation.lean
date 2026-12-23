/-
A bend of the lower side of a balanced diagram is a stabilisation of the diagram.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BentField
import Canon.Bridge.Proofs.Sutured.Moves.RoomRegions
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface
import Canon.Lemmas.Sutured.GeneratorSpinc.BallChart

/-!
# Bends are stabilisations

When the lower side of a balanced diagram is changed by a bend, a diffeomorphic diagram with the
same surface has a stabilisation with the changed side and the same height near the boundary: the
disc of the bend is replaced by a punctured torus on which the two ovals are the new circles.

## Main results

* `Sutured.Moves.IsBendReady.exists_isStabilisation`: in a free room;
* `Sutured.Moves.exists_isStabilisation_of_isBend`.
-/

open Set Metric Filter Function Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open EndFlow

/-- The model coordinates that straighten the height, as a diffeomorphism. -/
def flatDiffeo : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toEquiv := (flatCoord 1 (-1)).toEquiv
  contMDiff_toFun := (contDiff_flatCoord 1 (-1)).contMDiff
  contMDiff_invFun := (contDiff_flatCoord_symm 1 (-1)).contMDiff

/-- The two ovals meet at the origin only. -/
theorem eq_zero_of_mem_ovals {p : Space} (h : p ∈ lowerOval)
    (h' : p ∈ birthSwap '' lowerOval) : p = 0 := by
  obtain ⟨h2, h0, h1⟩ := h
  obtain ⟨q, ⟨hq2, hq0, -⟩, rfl⟩ := h'
  simp [birthSwap_apply] at h2 h0 h1
  have hu : q 0 = 0 := le_antisymm h0 hq0
  rw [hu] at h1
  ext i
  fin_cases i <;> simp [birthSwap_apply, hu, h2, hq2]

/-- The origin is on both ovals. -/
theorem zero_mem_ovals : (0 : Space) ∈ lowerOval ∧ (0 : Space) ∈ birthSwap '' lowerOval :=
  ⟨⟨rfl, le_rfl, by norm_num⟩, 0, ⟨rfl, le_rfl, by norm_num⟩, map_zero _⟩

theorem norm_le_of_mem_swapOval {p : Space} (h : p ∈ birthSwap '' lowerOval) : ‖p‖ ≤ 3 := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [birthSwap.norm_map]
  exact norm_le_of_mem_lowerOval hq

theorem apply_one_eq_zero_of_mem_swapOval {p : Space} (h : p ∈ birthSwap '' lowerOval) :
    p 1 = 0 := by
  obtain ⟨q, ⟨hq2, -, -⟩, rfl⟩ := h
  simpa [birthSwap_apply] using hq2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Curves along the images of the two ovals with the same velocity at a common point have
velocity zero. -/
theorem velocity_eq_zero_of_ovals (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    (hball : closedBall (0 : Space) 3 ⊆ Φ.target) {c c' : ℝ → M}
    (hc : range c ⊆ Φ.symm '' lowerOval) (hc' : range c' ⊆ Φ.symm '' (birthSwap '' lowerOval))
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0) (hd' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0)
    (h0 : c 0 = c' 0)
    (heq : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ))) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = 0 := by
  have hread : ∀ {e : ℝ → M} {A : Set Space}, A ⊆ closedBall 0 3 → range e ⊆ Φ.symm '' A →
      ∀ t, Φ (e t) ∈ A ∧ e t ∈ Φ.source := fun {e A} hA he t => by
    obtain ⟨z, hz, hzt⟩ := he (mem_range_self t)
    rw [← hzt]
    exact ⟨(show Φ (Φ.symm z) = z from Φ.right_inv' (hball (hA hz))).symm ▸ hz,
      Φ.map_target' (hball (hA hz))⟩
  have hz := fun t => hread (fun p hp => mem_closedBall_zero_iff.2 (norm_le_of_mem_lowerOval hp))
    hc t
  have hz' := fun t => hread (fun p hp => mem_closedBall_zero_iff.2 (norm_le_of_mem_swapOval hp))
    hc' t
  have hder : ∀ {e : ℝ → M}, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) e 0 → e 0 ∈ Φ.source →
      HasDerivAt (fun t => Φ (e t))
        (show Space from mfderiv (𝓡∂ 3) (𝓡 3) Φ (e 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) e 0 (1 : ℝ))) 0 :=
    fun {e} he hs => by
      have h2 := HasMFDerivAt.comp 0 (Φ.mdifferentiableAt (by simp) hs).hasMFDerivAt he.hasMFDerivAt
      exact HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := Space) (hasMFDerivAt_iff_hasFDerivAt.1 h2)
  set x : Space := mfderiv (𝓡∂ 3) (𝓡 3) Φ (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ))
  set y : Space := mfderiv (𝓡∂ 3) (𝓡 3) Φ (c' 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ))
  have hxy : x = y := by
    simp only [x, y]
    rw [h0]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (show Space from mfderiv (𝓡∂ 3) (𝓡 3) Φ (c' 0) v)) heq
  have hzero : Φ (c 0) = 0 := eq_zero_of_mem_ovals (hz 0).1 (h0.symm ▸ (hz' 0).1)
  have hcoord : ∀ {e : ℝ → M} {v : Space}, HasDerivAt (fun t => Φ (e t)) v 0 → ∀ i,
      HasDerivAt (fun t => Φ (e t) i) (v i) 0 := fun he i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 he
  have hX := hcoord (hder hd (hz 0).2)
  have hY := hcoord (hder hd' (hz' 0).2)
  have hx0 : x 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
    (Eventually.of_forall fun t => by
      simp only [hzero]
      simpa using (hz t).1.2.1) (hX 0)
  have hx2 : x 2 = 0 := (hX 2).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hz t).1.1))
  have hy1 : y 1 = 0 := (hY 1).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => apply_one_eq_zero_of_mem_swapOval (hz' t).1))
  have hy : y = 0 := by
    ext i
    fin_cases i
    · simpa [← hxy] using hx0
    · simpa using hy1
    · simpa [← hxy] using hx2
  have h := mfderiv_symm_comp_flat (hz' 0).2 (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ))
  rw [show mfderiv (𝓡∂ 3) (𝓡 3) Φ (c' 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = (0 : Space)
    from hy] at h
  exact h.symm.trans (mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (Φ (c' 0))).map_zero

/-- The image of the velocity of a circle of a surface is the velocity of the image. -/
theorem mfderiv_velocity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}
    {C : Circle → S} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hC : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ C)
    (z : Circle) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (C z) (HeegaardFloer.velocity C z)) =
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun θ => ι (C (z * Circle.exp θ))) 0 (1 : ℝ)) := by
  have hθ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => C (z * Circle.exp θ)) 0 :=
    (hC.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable (by simp) 0
  have hv : HeegaardFloer.velocity C z =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => C (z * Circle.exp θ)) 0 (1 : ℝ) := by
    rw [hθ.mfderiv]
    simp [HeegaardFloer.velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  rw [show (fun θ => ι (C (z * Circle.exp θ))) = ι ∘ fun θ => C (z * Circle.exp θ) from rfl,
    mfderiv_comp 0 ((hι _).mdifferentiableAt (by simp)) hθ, hv,
    show C (z * Circle.exp 0) = C z by rw [Circle.exp_zero, mul_one]]
  rfl

/-- Circles that cross transversally on one surface do so on another surface that contains
both. -/
theorem im_conj_velocity_mul_ne_zero_of_comp_eq {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [ChartedSpace ℂ S₁] [RiemannSurface S₁] [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
    [RiemannSurface S₂] {ι₁ : S₁ → M} {ι₂ : S₂ → M}
    (hι₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι₁) (hι₂ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι₂)
    (hinj : Injective ι₁) (hd₁ : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι₁ z))
    {A₁ B₁ : Circle → S₁} {A₂ B₂ : Circle → S₂}
    (hA₁ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ A₁) (hB₁ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ B₁)
    (hA₂ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ A₂) (hB₂ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ B₂)
    (hA : ι₂ ∘ A₂ = ι₁ ∘ A₁) (hB : ι₂ ∘ B₂ = ι₁ ∘ B₁) {s t : Circle} (hst : A₂ s = B₂ t)
    (h : A₁ s = B₁ t →
      ((starRingEnd ℂ) (HeegaardFloer.velocity A₁ s) * HeegaardFloer.velocity B₁ t).im ≠ 0) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity A₂ s) * HeegaardFloer.velocity B₂ t).im ≠ 0 := by
  have hst₁ : A₁ s = B₁ t := hinj <| (congrFun hA s).symm.trans
    ((congrArg ι₂ hst).trans (congrFun hB t))
  set u₁ := HeegaardFloer.velocity A₁ s
  set v₁ := HeegaardFloer.velocity B₁ t
  set u₂ := HeegaardFloer.velocity A₂ s
  set v₂ := HeegaardFloer.velocity B₂ t
  set D₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι₁ (A₁ s)
  set D₂ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι₂ (A₂ s)
  have hD : ∀ x, D₁ x = 0 → x = 0 := fun x hx => hd₁ (A₁ s) (hx.trans D₁.map_zero.symm)
  have hu : D₂ u₂ = D₁ u₁ := (mfderiv_velocity hι₂ hA₂ s).trans <| by
    rw [show (fun θ => ι₂ (A₂ (s * Circle.exp θ))) = fun θ => ι₁ (A₁ (s * Circle.exp θ)) from
      funext fun θ => congrFun hA _]
    exact (mfderiv_velocity hι₁ hA₁ s).symm
  have hv : D₂ v₂ = D₁ v₁ := by
    have h2 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι₂ (B₂ t) v₂) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι₁ (B₁ t) v₁) :=
      (mfderiv_velocity hι₂ hB₂ t).trans <| by
        rw [show (fun θ => ι₂ (B₂ (t * Circle.exp θ))) = fun θ => ι₁ (B₁ (t * Circle.exp θ)) from
          funext fun θ => congrFun hB _]
        exact (mfderiv_velocity hι₁ hB₁ t).symm
    rw [← hst, ← hst₁] at h2
    exact h2
  intro him
  refine h hst₁ ?_
  rcases eq_or_ne u₂ 0 with hu0 | hu0
  · rw [hu0, map_zero] at hu
    rw [hD _ hu.symm]
    simp
  set r : ℝ := ((starRingEnd ℂ) u₂ * v₂).re / Complex.normSq u₂
  have hn : Complex.normSq u₂ ≠ 0 := by simpa using hu0
  have hvr : v₂ = r • u₂ := by
    have h2 : (starRingEnd ℂ) u₂ * v₂ = (((starRingEnd ℂ) u₂ * v₂).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    have h3 : (Complex.normSq u₂ : ℂ) * v₂ = u₂ * ((starRingEnd ℂ) u₂ * v₂) := by
      rw [← mul_assoc, Complex.mul_conj]
    rw [h2] at h3
    rw [Complex.real_smul, show (r : ℂ) * u₂ = (Complex.normSq u₂ : ℂ)⁻¹ *
      (u₂ * (((starRingEnd ℂ) u₂ * v₂).re : ℂ)) by
        simp only [r, Complex.ofReal_div]; ring, ← h3, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hn), one_mul]
  rw [hvr, map_smul, hu, ← map_smul] at hv
  have hv1 : v₁ = r • u₁ := sub_eq_zero.1 (hD _ (by rw [map_sub, ← hv, sub_self]))
  rw [hv1, Complex.real_smul, Complex.mul_im]
  simp
  ring

variable [T2Space M]

/-- The flat disc of the room. -/
theorem nonempty_disc_homeomorph (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    (hsub : ∀ x ∈ closedBall (0 : Space) 69, (flatCoord 1 (-1)).symm x ∈ Φ.target) :
    Nonempty (↥((fun x => Φ.symm ((flatCoord 1 (-1)).symm x)) ''
      {x : Space | ‖x‖ ≤ 69 ∧ x 0 = 0}) ≃ₜ closedBall (0 : ℂ) 1) := by
  set g : closedBall (0 : ℂ) 1 → M := fun w =>
    Φ.symm ((flatCoord 1 (-1)).symm !₂[0, 69 * (w : ℂ).re, 69 * (w : ℂ).im])
  have hn : ∀ w : closedBall (0 : ℂ) 1,
      ‖(!₂[0, 69 * (w : ℂ).re, 69 * (w : ℂ).im] : Space)‖ ≤ 69 := fun w => by
    have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h2 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]
      exact pow_le_one₀ (norm_nonneg _) h1
    have h3 := norm_sq_eq_sum (!₂[0, 69 * (w : ℂ).re, 69 * (w : ℂ).im] : Space)
    simp at h3
    nlinarith [norm_nonneg (!₂[0, 69 * (w : ℂ).re, 69 * (w : ℂ).im] : Space)]
  have hrange : range g = (fun x => Φ.symm ((flatCoord 1 (-1)).symm x)) ''
      {x : Space | ‖x‖ ≤ 69 ∧ x 0 = 0} := by
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨hn w, by simp⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hxs := norm_sq_eq_sum x
      rw [hx0] at hxs
      refine ⟨⟨⟨x 1 / 69, x 2 / 69⟩, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_le_one]
        simp only [div_pow, ← add_div]
        rw [div_le_one (by norm_num)]
        nlinarith [norm_nonneg x]
      · have e : (!₂[0, 69 * (x 1 / 69), 69 * (x 2 / 69)] : Space) = x := by
          ext i
          fin_cases i <;> simp [hx0, mul_div_cancel₀]
        simp only [g, e]
  have hcont : Continuous g := by
    refine Φ.symm.contMDiffOn.continuousOn.comp_continuous
      ((flatCoord 1 (-1)).symm.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)))
      fun w => hsub _ (mem_closedBall_zero_iff.2 (hn w))
    fin_cases i <;> simp <;> fun_prop
  have hinj : Injective g := fun v w h => by
    have h1 := congrArg Φ h
    rw [show Φ (g v) = _ from Φ.right_inv' (hsub _ (mem_closedBall_zero_iff.2 (hn v))),
      show Φ (g w) = _ from Φ.right_inv' (hsub _ (mem_closedBall_zero_iff.2 (hn w)))] at h1
    have h2 := (flatCoord 1 (-1)).symm.injective h1
    have e1 := congrArg (fun p : Space => p 1) h2
    have e2 := congrArg (fun p : Space => p 2) h2
    simp at e1 e2
    exact Subtype.ext (Complex.ext e1 e2)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact ⟨(Homeomorph.setCongr hrange).symm.trans
    (hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm⟩

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}

/-- **A bend in a free room is a stabilisation.** -/
theorem IsBendReady.exists_isStabilisation (h : IsBendReady D Φ a) :
    ∃ D₂ : BalancedDiagram γ, D.IsStabilisation D₂ ∧
      (∀ z ∈ bendRoom, D₂.height (Φ.symm z) = a * height 1 (-1) 0 z) ∧
      ∀ q ∉ Φ.symm '' closedBall 0 46, D₂.height q = D.height q := by
  classical
  obtain ⟨w, f, hgl, hfroom, hfout, -, htA, htB, htp, htm⟩ := h.exists_bentField
  obtain ⟨ha, -, hroom, heq, hld, hud⟩ := h
  have hzero := hgl.2.2.2.1
  have hmem3 : ∀ {z : Space}, ‖z‖ ≤ 3 → z ∈ bendRoom := fun {z} hz =>
    interior_subset (mem_interior_bendRoom (hz.trans (by norm_num)))
  -- the level and the circles
  have hpos : ∀ q ∈ (𝓡∂ 3).interior M, f q = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := fun q _ hq =>
    hgl.mfderiv_pos (fun h0 => by
      rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact (hgl.2.2.2.2.1 i).2.ne hq
      · exact (hgl.2.2.2.2.2.1 j).2.ne' hq) (by rw [hq]; norm_num)
  obtain ⟨cs, hR, hι, hdι, hfr, hπ⟩ := exists_levelSurface (o := o) hgl.2.1 hgl.1 (c := 0) hpos
  let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} → M := Subtype.val
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hιr : range ι = {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Subtype.range_coe
  have hold : ∀ {L : Circle → D.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ L →
      D.inclusion '' range L ⊆ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} →
      ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
        ι ∘ c = D.inclusion ∘ L := fun {L} hL hsub => by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    refine exists_circle_of_immersion hιe hι hπ (D.contMDiff.comp hL.contMDiff)
      (D.isEmbedding.injective.comp hL.isEmbedding.injective) (fun z => ?_)
      (by rw [range_comp, hιr]; exact hsub)
    rw [mfderiv_comp z ((D.contMDiff _).mdifferentiableAt (by simp))
      ((hL.contMDiff z).mdifferentiableAt (by simp))]
    exact (D.injective_mfderiv _).comp (hL.isImmersion.injective_mfderiv (by simp) z)
  obtain ⟨L₀, hL₀, hL₀i, hL₀d, hL₀r⟩ := exists_oval_parametrisation
  have hnew : ∀ {L : Circle → Space}, ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ L → Injective L →
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) L z)) → (∀ z, ‖L z‖ ≤ 3) →
      Φ.symm '' range L ⊆ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} →
      ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
        range (ι ∘ c) = Φ.symm '' range L := fun {L} hL hLi hLd hL3 hsub => by
    have ht : ∀ z, L z ∈ Φ.target := fun z => hroom (hmem3 (hL3 z))
    obtain ⟨c, hc, hcL⟩ := exists_circle_of_immersion hιe hι hπ (L := Φ.symm ∘ L)
      (fun z => (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (ht z))).comp z (hL z))
      (fun x y hxy => hLi (by
        have h1 := congrArg Φ hxy
        rwa [comp_apply, comp_apply, show Φ (Φ.symm (L x)) = L x from Φ.right_inv' (ht x),
          show Φ (Φ.symm (L y)) = L y from Φ.right_inv' (ht y)] at h1))
      (fun z => by
        rw [mfderiv_comp z (Φ.symm.mdifferentiableAt (by simp) (ht z))
          ((hL z).mdifferentiableAt (by simp))]
        have hi : Injective (mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (L z)) :=
          LeftInverse.injective (g := mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (L z)))
            (mfderiv_flat_comp_symm (ht z))
        exact hi.comp (hLd z))
      (by rw [range_comp, hιr]; exact hsub)
    exact ⟨c, hc, by rw [hcL, range_comp]⟩
  choose A₀ hA₀ hA₀e using fun i => hold (D.lower_isSmoothEmbedding i)
    (htA i ▸ fun q hq => ⟨hq.1, hq.2.1⟩)
  choose B₀ hB₀ hB₀e using fun j => hold (D.upper_isSmoothEmbedding j)
    (htB j ▸ fun q hq => ⟨hq.1, neg_eq_zero.1 hq.2.1⟩)
  obtain ⟨An, hAn, hAnr⟩ := hnew hL₀ hL₀i hL₀d
    (fun z => norm_le_of_mem_lowerOval (hL₀r ▸ mem_range_self z))
    (by rw [hL₀r, ← htp]; exact fun q hq => ⟨hq.1, hq.2.1⟩)
  rw [hL₀r] at hAnr
  have hswap : range (birthSwap ∘ L₀) = birthSwap '' lowerOval := by rw [range_comp, hL₀r]
  have hSwap : ContMDiff 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ (birthSwap : Space → Space) :=
    birthSwap.toContinuousLinearEquiv.contDiff.contMDiff
  obtain ⟨Bn, hBn, hBnr⟩ := hnew (L := birthSwap ∘ L₀)
    (hSwap.comp hL₀) (birthSwap.injective.comp hL₀i) (fun z => by
      rw [mfderiv_comp (g := birthSwap) z (hSwap.mdifferentiableAt (by simp))
        ((hL₀ z).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      have hi : Injective (fderiv ℝ birthSwap (L₀ z)) := by
        rw [show (birthSwap : Space → Space) = birthSwap.toContinuousLinearEquiv from rfl,
          ContinuousLinearEquiv.fderiv]
        exact birthSwap.injective
      exact hi.comp (hL₀d z))
    (fun z => norm_le_of_mem_swapOval (hswap ▸ mem_range_self z))
    (by rw [hswap, ← htm]; exact fun q hq => ⟨hq.1, neg_eq_zero.1 hq.2.1⟩)
  rw [hswap] at hBnr
  set A : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Fin.snoc A₀ An
  set B : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Fin.snoc B₀ Bn
  have hAr : ∀ i, range (ι ∘ A i) =
      ascendingTrace w f (Fin.snoc (α := fun _ => M) D.lowerZero (Φ.symm (axisPoint 1)) i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · simp only [A, Fin.snoc_last, hAnr, htp]
    · simp only [A, Fin.snoc_castSucc, hA₀e, range_comp, htA]
  have hBr : ∀ j, range (ι ∘ B j) = ascendingTrace (fun q => -w q) (fun q => -f q)
      (Fin.snoc (α := fun _ => M) D.upperZero (Φ.symm (axisPoint (-1))) j) := by
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [B, Fin.snoc_last, hBnr, htm]
    · simp only [B, Fin.snoc_castSucc, hB₀e, range_comp, htB]
  -- the old circles miss the room
  have hCS : ∀ i, Disjoint (D.inclusion '' range (D.lower i)) (Φ.symm '' bendRoom) := fun i =>
    disjoint_left.2 fun q hq => by
      obtain ⟨hqr, c, hc, rfl, hct⟩ := (D.range_lower i).subset hq
      exact hld i c hc hct (D.range_inclusion.subset hqr).2.le
  have hCS' : ∀ j, Disjoint (D.inclusion '' range (D.upper j)) (Φ.symm '' bendRoom) := fun j =>
    disjoint_left.2 fun q hq => by
      obtain ⟨hqr, c, hc, rfl, hct⟩ := (D.range_upper j).subset hq
      exact hud j c hc hct (D.range_inclusion.subset hqr).2.ge
  have hN : Φ.symm '' lowerOval ⊆ Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} :=
    image_mono fun z hz => ⟨norm_le_of_mem_lowerOval hz, .inr hz.1⟩
  have hN' : Φ.symm '' (birthSwap '' lowerOval) ⊆
      Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} :=
    image_mono fun z hz => ⟨norm_le_of_mem_swapOval hz, .inl (apply_one_eq_zero_of_mem_swapOval hz)⟩
  have hreach : ∀ (C₁ : Fin D.size → Circle → D.Surface)
      (C₂ : Fin (D.size + 1) → Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
      (N : Set M), (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C₂ i)) →
      (∀ i, range (ι ∘ C₂ i.castSucc) = D.inclusion '' range (C₁ i)) →
      range (ι ∘ C₂ (Fin.last _)) = N →
      (∀ i, Disjoint (D.inclusion '' range (C₁ i)) (Φ.symm '' bendRoom)) →
      N ⊆ Φ.symm '' {z | ‖z‖ ≤ 3 ∧ (z 1 = 0 ∨ z 2 = 0)} →
      (∀ p ∉ Manifold3.circleSet C₁, (closure (D.inclusion ''
        connectedComponentIn (Manifold3.circleSet C₁)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty) →
      ∀ p ∉ Manifold3.circleSet C₂, (closure (ι ''
        connectedComponentIn (Manifold3.circleSet C₂)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty := by
    intro C₁ C₂ N hC₂ hcs hlast hdis hN hr p hp
    set S := ⋃ i, D.inclusion '' range (C₁ i)
    have e₁ : D.inclusion '' (Manifold3.circleSet C₁)ᶜ =
        {q | q ∈ (𝓡∂ 3).interior M ∧ D.height q = 0} \ S := by
      rw [image_compl_eq_range_sdiff_image D.isEmbedding.injective, D.range_inclusion]
      simp only [Manifold3.circleSet, image_iUnion, S]
    have e₂ : ι '' (Manifold3.circleSet C₂)ᶜ =
        {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} \ (S ∪ N) := by
      rw [image_compl_eq_range_sdiff_image hιe.injective, hιr]
      congr 1
      ext q
      simp only [Manifold3.circleSet, image_iUnion, mem_iUnion, Fin.exists_fin_succ', mem_union, S]
      simp only [← range_comp, hcs, hlast]
    have hcl : IsOpen (Manifold3.circleSet C₂)ᶜ := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hC₂ i).contMDiff.continuous).isClosed).isOpen_compl
    have : LocallyConnectedSpace {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} :=
      ChartedSpace.locallyConnectedSpace ℂ _
    rw [hιe.image_connectedComponentIn_eq, e₂]
    refine room_reaches Φ hroom ha heq hfroom hfout (disjoint_iUnion_left.2 hdis) hN
      (fun x hx => ?_) (fun x hx => ?_) (e₂ ▸ mem_image_of_mem ι hp)
    · obtain hx' : x ∈ ι '' (Manifold3.circleSet C₂)ᶜ := e₂.symm ▸ hx
      have h1 := exists_open_components hιe hcl hx'
      rwa [e₂] at h1
    · obtain ⟨x', hx', rfl⟩ := e₁.symm ▸ hx
      have h1 := hr x' hx'
      rwa [D.isEmbedding.image_connectedComponentIn_eq, e₁] at h1
  have hAe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i) :=
    Fin.lastCases (by simpa [A] using hAn) fun i => by simpa [A] using hA₀ i
  have hBe : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j) :=
    Fin.lastCases (by simpa [B] using hBn) fun j => by simpa [B] using hB₀ j
  -- no old circle meets a new one
  have hmixed : ∀ {C : Circle → D.Surface}
      {E E' : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}}
      {T : Set Space} {s t : Circle},
      Disjoint (D.inclusion '' range C) (Φ.symm '' bendRoom) → ι ∘ E = D.inclusion ∘ C →
      range (ι ∘ E') = Φ.symm '' T → (∀ z ∈ T, ‖z‖ ≤ 3) → E s ≠ E' t :=
    fun {C E E' T s t} hdis hE hE' hT hst => by
      obtain ⟨z, hz, hzq⟩ := hE'.subset (mem_range_self t)
      refine disjoint_left.1 hdis ⟨C s, mem_range_self s, ?_⟩
        (mem_image_of_mem Φ.symm (hmem3 (hT z hz)))
      exact ((congrFun hE s).symm.trans (congrArg ι hst)).trans hzq.symm
  let D₂ : BalancedDiagram γ :=
    { size := D.size + 1
      Surface := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}
      inclusion := ι
      lower := A
      upper := B
      field := w
      height := f
      lowerZero := Fin.snoc D.lowerZero (Φ.symm (axisPoint 1))
      upperZero := Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))
      tori_eq_empty := D.tori_eq_empty
      isGradientLike := hgl
      isEmbedding := hιe
      contMDiff := hι
      injective_mfderiv := hdι
      range_inclusion := hιr
      positive := hfr
      lower_isSmoothEmbedding := hAe
      upper_isSmoothEmbedding := hBe
      range_lower := fun i => by
        rw [← range_comp, hAr i, hιr]
        exact Set.ext fun q =>
          ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
      range_upper := fun j => by
        rw [← range_comp, hBr j, hιr]
        exact Set.ext fun q => mem_ascendingTrace_neg.trans
          ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
      transverse := by
        refine Fin.lastCases ?_ fun i => ?_
        · refine Fin.lastCases (fun s t hst => ?_) fun j s t hst => ?_
          · simp only [A, B, Fin.snoc_last] at hst ⊢
            refine im_conj_velocity_mul_ne_zero hι hdι hAn hBn (fun c c' hc hc' =>
              velocity_eq_zero_of_ovals Φ
                (fun z hz => hroom (hmem3 (mem_closedBall_zero_iff.1 hz)))
                (hAnr ▸ hc) (hBnr ▸ hc')) hst
          · simp only [A, B, Fin.snoc_last, Fin.snoc_castSucc] at hst ⊢
            exact absurd hst.symm (hmixed (hCS' j) (hB₀e j) hAnr
              fun z hz => norm_le_of_mem_lowerOval hz)
        · refine Fin.lastCases (fun s t hst => ?_) fun j s t hst => ?_
          · simp only [A, B, Fin.snoc_last, Fin.snoc_castSucc] at hst ⊢
            exact absurd hst (hmixed (hCS i) (hA₀e i) hBnr fun z hz => norm_le_of_mem_swapOval hz)
          · simp only [A, B, Fin.snoc_castSucc] at hst ⊢
            exact im_conj_velocity_mul_ne_zero_of_comp_eq D.contMDiff hι D.isEmbedding.injective
              D.injective_mfderiv (D.lower_isSmoothEmbedding i).contMDiff
              (D.upper_isSmoothEmbedding j).contMDiff (hA₀ i).contMDiff (hB₀ j).contMDiff
              (hA₀e i) (hB₀e j) hst (D.transverse i j s t)
      lower_reaches := hreach D.lower A _ hAe
        (fun i => by simp only [A, Fin.snoc_castSucc, hA₀e, range_comp])
        (by simp only [A, Fin.snoc_last, hAnr]) hCS hN D.lower_reaches
      upper_reaches := hreach D.upper B _ hBe
        (fun j => by simp only [B, Fin.snoc_castSucc, hB₀e, range_comp])
        (by simp only [B, Fin.snoc_last, hBnr]) hCS' hN' D.upper_reaches }
  -- the ball
  have hballR : ∀ x ∈ closedBall (0 : Space) 69, (flatCoord 1 (-1)).symm x ∈ bendRoom := by
    intro x hx
    have h1 := norm_sq_eq_sum x
    have h2 : ‖x‖ ^ 2 ≤ 69 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx) 2
    refine ⟨?_, ?_⟩
    · rw [← flatCoord_apply_zero, Homeomorph.apply_symm_apply]
      obtain ⟨hl, hu⟩ := abs_le.1 (abs_le_of_sq_le_sq
        (show x 0 ^ 2 ≤ (69 : ℝ) ^ 2 by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]) (by norm_num))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [flatCoord_symm_apply_one, flatCoord_symm_apply_two]
      nlinarith [sq_nonneg (x 0)]
  set Ψ := Φ.trans flatDiffeo.toPartialDiffeomorph
  have hΨsub : closedBall (0 : Space) 69 ⊆ Ψ.target := fun x hx =>
    ⟨mem_univ _, hroom (hballR x hx)⟩
  have hΨsymm : ∀ x, Ψ.symm x = Φ.symm ((flatCoord 1 (-1)).symm x) := fun x => rfl
  set Bl := Ψ.symm '' closedBall (0 : Space) 69
  have hBlR : Bl ⊆ Φ.symm '' bendRoom := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hballR x hx, (hΨsymm x).symm⟩
  have hinside : ∀ z ∈ bendRoom, ‖flatCoord 1 (-1) z‖ < 69 → Φ.symm z ∈ interior Bl := by
    intro z hz hzn
    refine interior_maximal (s := Bl) (t := Ψ.source ∩ Ψ ⁻¹' ball 0 69)
      (fun x hx => ⟨Ψ x, ball_subset_closedBall hx.2, Ψ.left_inv' hx.1⟩)
      (Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source isOpen_ball)
      ⟨⟨Φ.map_target' (hroom hz), mem_univ _⟩, ?_⟩
    show flatCoord 1 (-1) (Φ (Φ.symm z)) ∈ ball 0 69
    rw [show Φ (Φ.symm z) = z from Φ.right_inv' (hroom hz)]
    exact mem_ball_zero_iff.2 hzn
  have hsmallB : ∀ z : Space, |flat 1 (-1) z| ≤ 50 → z 1 ^ 2 + z 2 ^ 2 ≤ 2116 →
      ‖flatCoord 1 (-1) z‖ < 69 := fun z hf hρ => by
    have h1 := norm_sq_eq_sum (flatCoord 1 (-1) z)
    simp only [flatCoord_apply_zero, flatCoord_apply_one, flatCoord_apply_two] at h1
    nlinarith [norm_nonneg (flatCoord 1 (-1) z), sq_abs (flat 1 (-1) z),
      abs_nonneg (flat 1 (-1) z)]
  have hovalB : ∀ z : Space, ‖z‖ ≤ 3 → height 1 (-1) 0 z = 0 → Φ.symm z ∈ interior Bl :=
    fun z hz h0 => by
      have hρ : z 1 ^ 2 + z 2 ^ 2 ≤ 9 := by
        nlinarith [norm_sq_eq_sum z, norm_nonneg z, sq_nonneg (z 0)]
      exact hinside z (hmem3 hz) (hsmallB z
        (abs_flat_le_of_height_eq_zero h0 (hρ.trans (by norm_num))).2 (hρ.trans (by norm_num)))
  refine ⟨D₂, ⟨rfl, Bl, BalancedDiagram.isInteriorBall_of_flat Ψ (by norm_num) hΨsub, ⟨?_, ?_⟩,
    Equiv.refl _, Equiv.refl _, fun i => ?_, ?_, ?_, Φ.symm 0, ?_⟩, hfroom, hfout⟩
  · have hdisc : range D.inclusion ∩ Bl = (fun x => Φ.symm ((flatCoord 1 (-1)).symm x)) ''
        {x : Space | ‖x‖ ≤ 69 ∧ x 0 = 0} := by
      rw [D.range_inclusion]
      have hval : ∀ x ∈ closedBall (0 : Space) 69,
          D.height (Φ.symm ((flatCoord 1 (-1)).symm x)) = a * x 0 := fun x hx => by
        rw [heq _ (hballR x hx), ← flatCoord_apply_zero, Homeomorph.apply_symm_apply]
      ext q
      constructor
      · rintro ⟨⟨-, hq0⟩, x, hx, rfl⟩
        rw [hΨsymm, hval x hx, mul_eq_zero, or_iff_right ha.ne'] at hq0
        exact ⟨x, ⟨mem_closedBall_zero_iff.1 hx, hq0⟩, (hΨsymm x).symm⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        have hx' : x ∈ closedBall (0 : Space) 69 := mem_closedBall_zero_iff.2 hx
        exact ⟨⟨isInteriorPoint_of_mem_flat_source (Φ.map_target' (hroom (hballR x hx'))),
          by rw [hval x hx', hx0, mul_zero]⟩, x, hx', hΨsymm x⟩
    rw [hdisc]
    exact nonempty_disc_homeomorph Φ fun x hx => hroom (hballR x hx)
  · rw [D₂.range_inclusion, D.range_inclusion]
    ext q
    refine and_congr_left fun hq => and_congr_right fun _ => ?_
    show f q = 0 ↔ D.height q = 0
    by_cases h46 : q ∈ Φ.symm '' closedBall (0 : Space) 46
    · obtain ⟨z, hz, rfl⟩ := h46
      have hzn := mem_closedBall_zero_iff.1 hz
      have hzR : z ∈ bendRoom := interior_subset (mem_interior_bendRoom (by linarith))
      have hρ : z 1 ^ 2 + z 2 ^ 2 ≤ 2116 := by
        nlinarith [norm_sq_eq_sum z, norm_nonneg z, sq_nonneg (z 0)]
      rw [hfroom z hzR, heq z hzR, mul_eq_zero, mul_eq_zero, or_iff_right ha.ne',
        or_iff_right ha.ne']
      exact ⟨fun h0 => absurd (hinside z hzR (hsmallB z (abs_flat_le_of_height_eq_zero h0
          (hρ.trans (by norm_num))).2 hρ)) hq,
        fun h0 => absurd (hinside z hzR (hsmallB z (by simp [h0]) hρ)) hq⟩
    · rw [hfout q h46]
  · simp only [Equiv.refl_apply, BalancedDiagram.lowerInM, BalancedDiagram.upperInM]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [range_comp]; exact (hCS i).mono_right hBlR
    · rw [range_comp]; exact (hCS' i).mono_right hBlR
    · show range (ι ∘ A i.castSucc) = _
      simp only [A, Fin.snoc_castSucc, hA₀e]
    · show range (ι ∘ B i.castSucc) = _
      simp only [B, Fin.snoc_castSucc, hB₀e]
  · show range (ι ∘ A (Fin.last _)) ⊆ interior Bl
    simp only [A, Fin.snoc_last, hAnr]
    rintro _ ⟨z, hz, rfl⟩
    exact hovalB z (norm_le_of_mem_lowerOval hz) (height_of_mem_lowerOval hz)
  · show range (ι ∘ B (Fin.last _)) ⊆ interior Bl
    simp only [B, Fin.snoc_last, hBnr]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, rfl⟩ := id hz
    exact hovalB _ (norm_le_of_mem_swapOval hz)
      (by rw [height_birthSwap, height_of_mem_lowerOval hp, neg_zero])
  · show range (ι ∘ A (Fin.last _)) ∩ range (ι ∘ B (Fin.last _)) = _
    simp only [A, B, Fin.snoc_last, hAnr, hBnr]
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, z', hz', e⟩
      have h1 := congrArg Φ e
      rw [show Φ (Φ.symm z') = z' from Φ.right_inv' (hroom (hmem3 (norm_le_of_mem_swapOval hz'))),
        show Φ (Φ.symm z) = z from Φ.right_inv' (hroom (hmem3 (norm_le_of_mem_lowerOval hz)))] at h1
      rw [eq_zero_of_mem_ovals hz (h1 ▸ hz')]
      exact rfl
    · rintro rfl
      exact ⟨⟨0, zero_mem_ovals.1, rfl⟩, 0, zero_mem_ovals.2, rfl⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → M} {V : Set P}

/-- **Bends are stabilisations.**  A bend of the lower side of a diagram is followed by a
stabilisation of a diffeomorphic diagram with the same surface. -/
theorem exists_isStabilisation_of_isBend (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ)
    (h : Bridge.Stable.IsBend (lowerSide ι D.height) V) :
    ∃ D₁ D₂ : BalancedDiagram γ, D.AreDiffeomorphic D₁ ∧
      range D₁.inclusion = range D.inclusion ∧ D₁.IsStabilisation D₂ ∧
      lowerSide ι D₂.height = V ∧ D₂.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D.height := by
  obtain ⟨D₁, Φ, a, hdiff, hrange, hev, hready, hV⟩ := exists_isBendReady hι D h
  obtain ⟨D₂, hstab, hroomv, hout⟩ := hready.exists_isStabilisation
  have hsub : closedBall (0 : Space) 46 ⊆ bendRoom := fun z hz =>
    interior_subset (mem_interior_bendRoom
      ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)))
  refine ⟨D₁, D₂, hdiff, hrange, hstab, Set.ext fun y => ?_, ?_⟩
  · show D₂.height (ι y) < 0 ↔ y ∈ V
    by_cases hy : ι y ∈ Φ.symm '' bendRoom
    · rw [(hV y).1 hy]
      obtain ⟨z, hz, hzy⟩ := hy
      rw [← hzy, hroomv z hz,
        show Φ (Φ.symm z) = z from Φ.right_inv' (hready.subset_target hz)]
      constructor <;> intro h0 <;> nlinarith [hready.pos]
    · rw [(hV y).2 hy, hout _ fun hy' => hy (image_mono hsub hy')]
  · have hK : IsClosed (Φ.symm '' closedBall (0 : Space) 46) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono
        (hsub.trans hready.subset_target))).isClosed
    refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    have hqK : q ∉ Φ.symm '' closedBall (0 : Space) 46 := fun ⟨z, hz, hzq⟩ =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hzq ▸
        isInteriorPoint_of_mem_flat_source
          (show Φ.symm z ∈ Φ.source from Φ.map_target' (hready.subset_target (hsub hz)))) hq
    filter_upwards [hK.isOpen_compl.mem_nhds hqK, (eventually_nhdsSet_iff_forall.1 hev) q hq]
      with x hx hx'
    rw [hout x hx, hx']

end

end Sutured.Moves

end
