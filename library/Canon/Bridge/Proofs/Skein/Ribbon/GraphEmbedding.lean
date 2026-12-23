/-
A neighbourhood of the graph of a graph model embeds in space.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceArch
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Model
import Mathlib.Analysis.Complex.Cardinality

/-!
# The graph of a graph model in space

The vertices of a graph model go to points of the third axis and the edges to arches, the balls
being turned about the axis so that all ends leave in different directions. A map of a neighbourhood
of the graph that follows the balls and the arches is a positive local diffeomorphism and injective
on the graph, so it embeds a neighbourhood of the graph in space.

## Main results

* `RibbonSkein.OtherBridge.exists_spaceMap_spine`: the embedding.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology
open Canon Canon.GraphSplitting

namespace RibbonSkein.OtherBridge

/-- Space turned about the third axis and raised. -/
def turnLift (α z : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos α * q 0 - sin α * q 1, sin α * q 0 + cos α * q 1, q 2 + z]

theorem contDiff_turnLift (α z : ℝ) : ContDiff ℝ ∞ (turnLift α z) :=
  (contDiff_piLp 2).2 fun l => by fin_cases l <;> simp [turnLift] <;> fun_prop

theorem turnLift_zero (α z : ℝ) : turnLift α z 0 = !₂[0, 0, z] := by
  ext l
  fin_cases l <;> simp [turnLift]

theorem turnLift_smul_radialVector (α z r θ : ℝ) :
    turnLift α z (r • Canon.Skein.radialVector θ) =
      r • Canon.Skein.radialVector (θ + α) + !₂[0, 0, z] := by
  ext l
  fin_cases l <;> simp [turnLift, Canon.Skein.radialVector, cos_add, sin_add] <;> ring

theorem preservesOrientationAt_turnLift (α z : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (turnLift α z) q := by
  rw [preservesOrientationAt_iff_det_pos]
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight !₂[cos α, sin α, 0] +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight !₂[-sin α, cos α, 0] +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight !₂[0, 0, 1]
  have he : turnLift α z = fun p => L p + !₂[0, 0, z] := by
    funext p
    ext l
    fin_cases l <;> simp [turnLift, L] <;> ring
  rw [he, (L.hasFDerivAt.add_const _).fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, L]
  nlinarith [cos_sq_add_sin_sq α]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- The points of the axis of a slab. -/
theorem axisPoint_mem_closedSlab {σ : ℝ} (h : |σ| ≤ 2) :
    axisPoint σ ∈ Canon.Skein.closedSlab := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axisPoint, h]

/-- The port map on the axis. -/
theorem portMap_axisPoint (w θ : ℝ) (s : Bool) (σ : ℝ) :
    Canon.Skein.portMap w θ s (axisPoint σ) =
      (4 - Canon.Skein.endSign s * σ) • Canon.Skein.radialVector θ := by
  simp [Canon.Skein.portMap, axisPoint]

/-- The directions of the ends, after turning the vertices by suitable angles, are all different
up to whole turns. -/
theorem exists_turns (Γ : Canon.Skein.GraphModel o) :
    ∃ α : Γ.Vertex → ℝ, ∀ a b : Γ.Edge × Bool,
      (∃ k : ℤ, Γ.angle a + α (Γ.endPoint a) - (Γ.angle b + α (Γ.endPoint b)) = k * (2 * π)) →
        a = b := by
  classical
  -- ends at one vertex have different directions
  have hsame : ∀ a b, Γ.endPoint a = Γ.endPoint b →
      (∃ k : ℤ, Γ.angle a - Γ.angle b = k * (2 * π)) → a = b := by
    rintro ⟨e, s⟩ ⟨e', s'⟩ hv ⟨k, hk⟩
    have hu : Canon.Skein.radialVector (Γ.angle (e, s)) =
        Canon.Skein.radialVector (Γ.angle (e', s')) := by
      rw [show Γ.angle (e, s) = Γ.angle (e', s') + k * (2 * π) by linarith]
      simp [Canon.Skein.radialVector, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    have h1 : ∀ s : Bool, |Canon.Skein.endSign s| ≤ 2 := fun s => by
      cases s <;> norm_num [Canon.Skein.endSign]
    have hp : ∀ e s, Γ.tube e (axisPoint (Canon.Skein.endSign s)) =
        Γ.ball (Γ.endPoint (e, s)) ((3 : ℝ) • Canon.Skein.radialVector (Γ.angle (e, s))) :=
      fun e s => by
        rw [Γ.tube_eq_ball e s _ (axisPoint_mem_closedSlab (h1 s))
          (by cases s <;> simp [axisPoint, Canon.Skein.endSign] <;> norm_num), portMap_axisPoint]
        congr 2
        cases s <;> norm_num [Canon.Skein.endSign]
    have heq : Γ.tube e (axisPoint (Canon.Skein.endSign s)) =
        Γ.tube e' (axisPoint (Canon.Skein.endSign s')) := by rw [hp, hp, hv, hu]
    obtain rfl : e = e' := by
      by_contra hne
      exact disjoint_left.1 (Γ.disjoint_tube e e' hne)
        (mem_image_of_mem _ (axisPoint_mem_closedSlab (h1 s)))
        (heq ▸ mem_image_of_mem _ (axisPoint_mem_closedSlab (h1 s')))
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      ((Γ.isPositiveEmbedding_tube e).1.injective heq)
    cases s <;> cases s' <;> simp [axisPoint, Canon.Skein.endSign] at this ⊢ <;> linarith
  set p := Fintype.equivFin Γ.Vertex
  set bad : (Γ.Edge × Bool) × (Γ.Edge × Bool) × ℤ → ℝ := fun x =>
    ((x.2.2 : ℝ) * (2 * π) + Γ.angle x.2.1 - Γ.angle x.1) /
      (((p (Γ.endPoint x.1) : ℕ) : ℝ) - ((p (Γ.endPoint x.2.1) : ℕ) : ℝ))
  obtain ⟨t, ht⟩ : ∃ t, t ∉ range bad := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real ((countable_range bad).mono fun t _ => h t)
  refine ⟨fun v => t * ((p v : ℕ) : ℝ), fun a b ⟨k, hk⟩ => ?_⟩
  by_cases hv : Γ.endPoint a = Γ.endPoint b
  · refine hsame a b hv ⟨k, ?_⟩
    rw [hv] at hk
    linarith
  · refine absurd ⟨(a, b, k), ?_⟩ ht
    have hne : ((p (Γ.endPoint a) : ℕ) : ℝ) - ((p (Γ.endPoint b) : ℕ) : ℝ) ≠ 0 :=
      sub_ne_zero.2 fun h => hv (p.injective (Fin.ext (by exact_mod_cast h)))
    show _ / _ = t
    rw [div_eq_iff hne]
    linarith

variable [I.Boundaryless]

/-- A neighbourhood of the graph of a graph model has an orientation preserving embedding in
space. -/
theorem exists_spaceMap_spine (Γ : Canon.Skein.GraphModel o) :
    ∃ (U : Set M) (j : M → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ Γ.spine ⊆ U ∧
      ContMDiffOn I (𝓡 3) ∞ j U ∧ InjOn j U ∧
      ∀ x ∈ U, PreservesOrientationAt o (standardOrientation 3) j x := by
  classical
  obtain ⟨α, hα⟩ := exists_turns Γ
  set p := Fintype.equivFin Γ.Vertex
  set q := Fintype.equivFin Γ.Edge
  set φ : Γ.Edge × Bool → ℝ := fun a => Γ.angle a + α (Γ.endPoint a)
  set ψ : Γ.Edge × Bool → ℝ := fun a => toIcoMod two_pi_pos 0 (φ a)
  set z : Γ.Vertex → ℝ := fun v => ((p v : ℕ) : ℝ)
  set A : Γ.Edge → SpaceArch := fun e =>
    ⟨fun s => ψ (e, s), fun s => z (Γ.endPoint (e, s)), -1 - ((q e : ℕ) : ℝ)⟩
  have hψ : ∀ a, Canon.Skein.radialVector (ψ a) = Canon.Skein.radialVector (φ a) := fun a => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ψ a = φ a - n * (2 * π) :=
      ⟨toIcoDiv two_pi_pos 0 (φ a), by rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]⟩
    rw [hn]
    simp [Canon.Skein.radialVector, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  have hA : ∀ e s, (A e).angle s ∈ Ico 0 (2 * π) := fun e s => by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 (φ (e, s))
  have hangle : Injective fun a : Γ.Edge × Bool => (A a.1).angle a.2 := fun a b h => by
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod two_pi_pos).1 h
    refine hα a b ⟨-n, ?_⟩
    simp only [φ, zsmul_eq_mul] at hn
    push_cast
    linarith
  have hlevel : Injective fun e => (A e).level := fun e e' h => by
    simp only [A, sub_right_inj, Nat.cast_inj] at h
    exact q.injective (Fin.ext h)
  have hne : ∀ e, (A e).angle true ≠ (A e).angle false := fun e h => by
    simpa using hangle (a₁ := (e, true)) (a₂ := (e, false)) h
  -- the maps of the balls and of thin slabs
  set J : Γ.Vertex → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    turnLift (α v) (z v)
  set En : Γ.Edge → Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun e s =>
    J (Γ.endPoint (e, s)) ∘ Canon.Skein.portMap Γ.width (Γ.angle (e, s)) s
  have hport : ∀ e s, ContDiff ℝ ∞ (Canon.Skein.portMap Γ.width (Γ.angle (e, s)) s) := fun e s => by
    unfold Canon.Skein.portMap
    fun_prop
  have hEn : ∀ e s σ, 1 / 8 ≤ Canon.Skein.endSign s * σ →
      En e s (axisPoint σ) = (A e).curve σ := fun e s σ h => by
    rw [(A e).curve_end s h]
    simp only [En, J, comp_apply, portMap_axisPoint, turnLift_smul_radialVector]
    simp only [A, hψ, φ, z]
  have htube : ∀ e, ∃ (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (W : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W ∧ axisSegment (12 / 5) ⊆ W ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ T W ∧
      (∀ y ∈ W, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) T y) ∧
      (∀ σ, |σ| ≤ 12 / 5 → T (axisPoint σ) = (A e).curve σ) ∧
      ∃ η > 0, ∀ s (y : EuclideanSpace ℝ (Fin 3)), 1 / 2 ≤ Canon.Skein.endSign s * y 0 →
        Canon.Skein.endSign s * y 0 ≤ 2 → |y 1| ≤ η → |y 2| ≤ η → T y = En e s y := fun e => by
    obtain ⟨T, W, hW, hsub, hT, -, hpos, hax, hη⟩ := exists_tube (o := standardOrientation 3)
      (G := (A e).tubeMap) isOpen_univ (A e).contDiff_tubeMap.contMDiff.contMDiffOn
      (subset_univ _)
      (by
        rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h
        simp only [SpaceArch.tubeMap_axisPoint] at h
        rw [(SpaceArch.eq_of_curve_eq hA hangle hlevel (by rw [abs_lt]; constructor <;>
          linarith [hσ.1, hσ.2]) (by rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2]) h).2])
      (by
        rintro _ ⟨σ, hσ, rfl⟩
        exact (A e).preservesOrientationAt_tubeMap (hne e)
          (by rw [abs_lt]; constructor <;> linarith [hσ.1, hσ.2]))
      (En := En e) (fun s => ((contDiff_turnLift _ _).comp (hport e s)).contMDiff)
      (fun s σ => (preservesOrientationAt_turnLift _ _ _).comp
        (preservesOrientationAt_portMap Γ.width_pos.ne' _ s _)
        ((contDiff_turnLift _ _).differentiable (by simp) _).mdifferentiableAt
        ((hport e s).differentiable (by simp) _).mdifferentiableAt)
      fun s σ h _ => by rw [SpaceArch.tubeMap_axisPoint, hEn e s σ (by linarith)]
    exact ⟨T, W, hW, hsub, hT, hpos,
      fun σ hσ => (hax σ hσ).trans ((A e).tubeMap_axisPoint σ), hη⟩
  choose T W hW hsub hT hTpos hTax η hη hTport using htube
  set S : Γ.Edge → Set (EuclideanSpace ℝ (Fin 3)) := fun e =>
    W e ∩ (Canon.Skein.openSlab ∩ {y | |y 1| < η e ∧ |y 2| < η e})
  have hSo : ∀ e, IsOpen (S e) := fun e => by
    refine (hW e).inter (IsOpen.inter ?_ ?_)
    · simp only [Canon.Skein.openSlab, ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const))
    · simp only [ofPred_and]
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
  have hSslab : ∀ e, ∀ y ∈ S e, y ∈ Canon.Skein.closedSlab := fun e y hy =>
    ⟨hy.2.1.1.le, hy.2.1.2.1.le, hy.2.1.2.2.le⟩
  have haxS : ∀ e σ, |σ| < 2 → axisPoint σ ∈ S e := fun e σ h => by
    refine ⟨hsub e ⟨σ, abs_le.1 (by linarith), rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [axisPoint, h, hη e]
  set j : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    if h : ∃ v, x ∈ Γ.ball v '' ball 0 3 then
      J h.choose (invFun (Γ.ball h.choose) x)
    else if h' : ∃ e, x ∈ Γ.tube e '' S e then T h'.choose (invFun (Γ.tube h'.choose) x)
    else 0
  have hjball : ∀ v, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 3, j (Γ.ball v y) = J v y :=
    fun v y hy => by
    have h : ∃ v', Γ.ball v y ∈ Γ.ball v' '' ball 0 3 := ⟨v, mem_image_of_mem _ hy⟩
    have hv : h.choose = v := by
      by_contra hne
      exact disjoint_left.1 (Γ.disjoint_ball _ _ hne)
        (image_mono ball_subset_closedBall h.choose_spec)
        (mem_image_of_mem _ (ball_subset_closedBall hy))
    simp only [j, dif_pos h, hv]
    rw [leftInverse_invFun (Γ.isPositiveEmbedding_ball v).1.injective y]
  have hjtube : ∀ e, ∀ y ∈ S e, j (Γ.tube e y) = T e y := fun e y hy => by
    by_cases h : ∃ v, Γ.tube e y ∈ Γ.ball v '' ball 0 3
    · obtain ⟨x, hx, hxe⟩ := h.choose_spec
      obtain ⟨s, hs, hv, hq⟩ := Γ.eq_portMap_of_ball_eq_tube _ e x (ball_subset_closedBall hx) y
        (hSslab e y hy) hxe
      have hs2 : Canon.Skein.endSign s * y 0 ≤ 2 := by
        have := abs_le.1 (hSslab e y hy).1
        cases s <;> simp [Canon.Skein.endSign] <;> linarith
      rw [← hxe, hjball _ x hx, hTport e s y hs hs2 hy.2.2.1.le hy.2.2.2.le, ← hv, hq]
      rfl
    · have h' : ∃ e', Γ.tube e y ∈ Γ.tube e' '' S e' := ⟨e, mem_image_of_mem _ hy⟩
      have he : h'.choose = e := by
        by_contra hne'
        obtain ⟨x, hx, hxe⟩ := h'.choose_spec
        exact disjoint_left.1 (Γ.disjoint_tube _ _ hne')
          ⟨x, hSslab _ x hx, hxe⟩ (mem_image_of_mem _ (hSslab e y hy))
      simp only [j, dif_neg h, dif_pos h', he]
      rw [leftInverse_invFun (Γ.isPositiveEmbedding_tube e).1.injective y]
  set U : Set M := (⋃ v, Γ.ball v '' ball 0 3) ∪ ⋃ e, Γ.tube e '' S e
  have hUo : IsOpen U :=
    (isOpen_iUnion fun v => (Γ.isPositiveEmbedding_ball v).1.isOpenMap _ isOpen_ball).union
      (isOpen_iUnion fun e => (Γ.isPositiveEmbedding_tube e).1.isOpenMap _ (hSo e))
  -- reading `j` in a positive embedding
  have read : ∀ (c : EuclideanSpace ℝ (Fin 3) → M), Canon.Skein.IsPositiveEmbedding o c →
      ∀ (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (O : Set (EuclideanSpace ℝ (Fin 3))), IsOpen O → ContMDiffOn (𝓡 3) (𝓡 3) ∞ K O →
      (∀ y ∈ O, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) K y) →
      (∀ y ∈ O, j (c y) = K y) → ∀ y ∈ O, ContMDiffAt I (𝓡 3) ∞ j (c y) ∧
        PreservesOrientationAt o (standardOrientation 3) j (c y) := by
    intro c hc K O hO hK hKpos hjc y hy
    have hinv := map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := I) hO hc.2.1.contMDiffOn
      hc.1.injective.injOn hy (hc.bijective_mfderiv y)
    have hl := hc.1.injective.injOn.leftInvOn_invFunOn (s := O) hy
    have hsm : ContMDiffAt I (𝓡 3) ∞ j (c y) := by
      have h1 : ContMDiffAt I (𝓡 3) ∞ (K ∘ invFunOn c O) (c y) :=
        ContMDiffAt.comp (c y) (by rw [hl]; exact hK.contMDiffAt (hO.mem_nhds hy)) hinv.2
      refine h1.congr_of_eventuallyEq ?_
      rw [EventuallyEq, ← hinv.1, eventually_map]
      filter_upwards [hO.mem_nhds hy] with x hx
      rw [comp_apply, hc.1.injective.injOn.leftInvOn_invFunOn hx, hjc x hx]
    refine ⟨hsm, PreservesOrientationAt.of_comp_right (o := standardOrientation 3) (g := j) (f := c)
      (show PreservesOrientationAt (standardOrientation 3) o c y from
        hc.preservesOrientation_differential y) ?_ (hsm.mdifferentiableAt (by simp))
      (hc.2.1.mdifferentiableAt (by simp))⟩
    exact (hKpos y hy).congr (eventually_of_mem (hO.mem_nhds hy) hjc)
  have hat : ∀ x ∈ U, ContMDiffAt I (𝓡 3) ∞ j x ∧
      PreservesOrientationAt o (standardOrientation 3) j x := by
    rintro x (hx | hx) <;> obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    · exact read _ (Γ.isPositiveEmbedding_ball i) (J i) _ isOpen_ball
        (contDiff_turnLift _ _).contMDiff.contMDiffOn
        (fun y _ => preservesOrientationAt_turnLift _ _ y) (hjball i) y hy
    · exact read _ (Γ.isPositiveEmbedding_tube i) (T i) _ (hSo i)
        ((hT i).mono inter_subset_left) (fun y hy => hTpos i y hy.1) (hjtube i) y hy
  -- the points of the graph are centres and points of arches
  have hclass : ∀ x ∈ Γ.spine, x ∈ U ∧ ((∃ v, x = Γ.ball v 0 ∧ j x = !₂[0, 0, z v]) ∨
      ∃ e σ, |σ| < 4 ∧ j x = (A e).curve σ ∧
        ((|σ| < 2 ∧ x = Γ.tube e (axisPoint σ)) ∨ ∃ s, 1 ≤ Canon.Skein.endSign s * σ ∧
          x = Γ.ball (Γ.endPoint (e, s))
            ((4 - Canon.Skein.endSign s * σ) • Canon.Skein.radialVector (Γ.angle (e, s))))) := by
    have hnorm : ∀ (r θ : ℝ), ‖r • Canon.Skein.radialVector θ‖ = |r| := fun r θ => by
      rw [norm_smul, show ‖Canon.Skein.radialVector θ‖ = 1 by
        simp [Canon.Skein.radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three], mul_one,
        Real.norm_eq_abs]
    have h0 : ∀ v, Γ.ball v 0 ∈ U ∧ j (Γ.ball v 0) = !₂[0, 0, z v] := fun v => by
      refine ⟨.inl (mem_iUnion.2 ⟨v, mem_image_of_mem _ (by simp)⟩), ?_⟩
      rw [hjball v 0 (by simp)]
      exact turnLift_zero _ _
    rintro x ((hx | hx) | hx)
    · obtain ⟨v, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(h0 v).1, .inl ⟨v, rfl, (h0 v).2⟩⟩
    · obtain ⟨⟨e, s⟩, r, ⟨hr0, hr3⟩, rfl⟩ := mem_iUnion.1 hx
      rcases hr0.eq_or_lt with rfl | hr0
      · simp only [zero_smul]
        exact ⟨(h0 _).1, .inl ⟨_, rfl, (h0 _).2⟩⟩
      set σ := Canon.Skein.endSign s * (4 - r) with hσ
      have hσs : Canon.Skein.endSign s * σ = 4 - r := by
        cases s <;> simp [σ, Canon.Skein.endSign]
      have hσ4 : |σ| < 4 := by
        rw [abs_lt]; cases s <;> simp [σ, Canon.Skein.endSign] <;> constructor <;> linarith
      have hx' : Γ.ball (Γ.endPoint (e, s))
          ((4 - Canon.Skein.endSign s * σ) • Canon.Skein.radialVector (Γ.angle (e, s))) =
          Γ.ball (Γ.endPoint (e, s)) (r • Canon.Skein.radialVector (Γ.angle (e, s))) := by
        rw [hσs, sub_sub_cancel]
      rcases hr3.eq_or_lt with rfl | hr3
      · have hσ2 : |σ| ≤ 2 := by
          rw [abs_le]; cases s <;> simp [σ, Canon.Skein.endSign] <;> constructor <;> linarith
        have hσ2' : |σ| < 2 := by
          rw [abs_lt]; cases s <;> simp [σ, Canon.Skein.endSign] <;> constructor <;> linarith
        have e1 : Γ.tube e (axisPoint σ) =
            Γ.ball (Γ.endPoint (e, s)) ((3 : ℝ) • Canon.Skein.radialVector (Γ.angle (e, s))) := by
          rw [Γ.tube_eq_ball e s _ (axisPoint_mem_closedSlab hσ2)
            (by rw [show axisPoint σ 0 = σ by simp [axisPoint], hσs]; norm_num), portMap_axisPoint,
            hσs]
          norm_num
        simp only
        rw [← e1]
        exact ⟨.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (haxS e σ hσ2')⟩), .inr ⟨e, σ, hσ4,
          (hjtube e _ (haxS e σ hσ2')).trans (hTax e σ (by linarith)), .inl ⟨hσ2', rfl⟩⟩⟩
      · have hy : r • Canon.Skein.radialVector (Γ.angle (e, s)) ∈
            ball (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
          rw [mem_ball_zero_iff, hnorm, abs_of_pos hr0]; exact hr3
        refine ⟨.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ hy⟩),
          .inr ⟨e, σ, hσ4, ?_, .inr ⟨s, by rw [hσs]; linarith, hx'.symm⟩⟩⟩
        rw [hjball _ _ hy, ← hEn e s σ (by rw [hσs]; linarith)]
        simp only [En, comp_apply, portMap_axisPoint, hσs, sub_sub_cancel]
    · obtain ⟨e, t, ⟨ht, ht'⟩, rfl⟩ := mem_iUnion.1 hx
      have ht2 : |t| < 2 := by rw [abs_lt]; constructor <;> linarith
      exact ⟨.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (haxS e t ht2)⟩), .inr ⟨e, t,
        by linarith, (hjtube e _ (haxS e t ht2)).trans (hTax e t (by linarith)),
        .inl ⟨ht2, rfl⟩⟩⟩
  have hinj : InjOn j Γ.spine := by
    intro x hx y hy h
    rcases (hclass x hx).2 with ⟨v, hxv, hjx⟩ | ⟨e, σ, hσ, hjx, hxσ⟩ <;>
      rcases (hclass y hy).2 with ⟨v', hyv, hjy⟩ | ⟨e', σ', hσ', hjy, hyσ⟩ <;>
      rw [hjx, hjy] at h
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp [z] at this
      rw [hxv, hyv, p.injective (Fin.ext this)]
    · exact ((A e').curve_ne_axis hσ' _ h.symm).elim
    · exact ((A e).curve_ne_axis hσ _ h).elim
    · obtain ⟨rfl, rfl⟩ := SpaceArch.eq_of_curve_eq hA hangle hlevel hσ hσ' h
      have key : ∀ s, 1 ≤ Canon.Skein.endSign s * σ → |σ| < 2 →
          Γ.ball (Γ.endPoint (e, s))
            ((4 - Canon.Skein.endSign s * σ) • Canon.Skein.radialVector (Γ.angle (e, s))) =
          Γ.tube e (axisPoint σ) := fun s hs h2 => by
        rw [Γ.tube_eq_ball e s _ (axisPoint_mem_closedSlab h2.le)
          (by rw [show axisPoint σ 0 = σ by simp [axisPoint]]; linarith), portMap_axisPoint]
      rcases hxσ with ⟨h2, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases hyσ with ⟨h2', rfl⟩ | ⟨s', hs', rfl⟩
      · rfl
      · exact (key s' hs' h2).symm
      · exact key s hs h2'
      · obtain rfl : s = s' := by
          cases s <;> cases s' <;> simp [Canon.Skein.endSign] at hs hs' ⊢ <;> linarith
        rfl
  have hK : IsCompact Γ.spine :=
    ((isCompact_iUnion fun _ => isCompact_singleton).union (isCompact_iUnion fun a =>
      isCompact_Icc.image ((Γ.isPositiveEmbedding_ball _).2.1.continuous.comp (by fun_prop)))).union
      (isCompact_iUnion fun e =>
        isCompact_Icc.image ((Γ.isPositiveEmbedding_tube _).2.1.continuous.comp (by fun_prop)))
  have hsmooth : ContMDiffOn I (𝓡 3) ∞ j U := fun x hx => (hat x hx).1.contMDiffWithinAt
  obtain ⟨O, hO, hKO, hOU, hOinj, hOpos⟩ := exists_isOpen_injOn_preservesOrientationAt hK hUo
    (fun x hx => (hclass x hx).1) (hsmooth.of_le (by simp)) hinj fun x hx =>
      (hat x (hclass x hx).1).2
  exact ⟨O, j, hO, hKO, hsmooth.mono hOU, hOinj, hOpos⟩

end RibbonSkein.OtherBridge
