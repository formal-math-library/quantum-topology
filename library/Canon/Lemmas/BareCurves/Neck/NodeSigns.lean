/-
Signs of frames near a node.
-/
import Canon.Lemmas.BareCurves.Linear.FrameSigns
import Canon.Lemmas.BareCurves.Neck.NodeFrames
import Canon.Lemmas.BareCurves.Neck.PositiveCharts

/-!
# Signs of frames near a node

Near a node, the frames of the threefold whose last two vectors have given coordinates are a
contractible space.  So they have signs: the sign of a path of such frames is the quotient of the
signs of its ends.

## Main definition and results

* `BareCurves.det_chartVector_pos`: positive frames in positive coordinates.
* `BareCurves.bandFrames`: the frames at a band.
* `BareCurves.IsFlatChart.exists_signs`: their signs.
-/

open Manifold Metric Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}

/-- The vectors of a positive frame have the sign `1`. -/
theorem hasFrameSign_vec (F : OrientedFrameBundle o) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ k, v k = F.vec (finCongr finrank_euclideanSpace_fin.symm k)) :
    HasFrameSign o F.1.1 (v 0) (v 1) (v 2) 1 := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := F
  have h1 : ![v 0, v 1, v 2] ∘ finCongr finrank_euclideanSpace_fin = b := funext fun j => by
    have h2 (k) : (![v 0, v 1, v 2] : Fin 3 → EuclideanSpace ℝ (Fin 3)) k = v k := by
      fin_cases k <;> rfl
    exact (h2 _).trans ((hv _).trans (congrArg (fun u : TangentBundle (𝓡 3) M => u.2) (hw j)))
  refine ⟨b, hb, ?_⟩
  rw [h1]
  exact (by simp : (0 : ℝ) < ((1 : ℤˣ) : ℝ) * 1).trans_eq (congrArg _ b.det_self.symm)

/-- Positive frames have a positive determinant in positive coordinates. -/
theorem det_chartVector_pos {φ : X → Fin 3 → ℂ} {F G : OrientedFrameBundle o} (hFG : F.1.1 = G.1.1)
    (hG : ∀ k, chartVector (E := E) φ (i F.1.1) (frameVector i G k) = Pi.single k 1) :
    0 < (Matrix.of fun j k => (chartVector (E := E) φ (i F.1.1) (frameVector i F j) k).re).det := by
  obtain ⟨⟨m, w⟩, hw⟩ := G
  obtain rfl : F.1.1 = m := hFG
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun k => (Complex.reCLM.comp
    ((ContinuousLinearMap.proj k).comp ((chartVector φ (i F.1.1)).comp
      (threefoldDeriv (E := E) i F.1.1)))).toLinearMap
  let vec (F : OrientedFrameBundle o) (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
    F.vec (finCongr finrank_euclideanSpace_fin.symm k)
  have ha : HasFrameSign o F.1.1 (vec ⟨(F.1.1, w), hw⟩ 0) (vec ⟨(F.1.1, w), hw⟩ 1)
    (vec ⟨(F.1.1, w), hw⟩ 2) 1 := hasFrameSign_vec ⟨(F.1.1, w), hw⟩ fun _ => rfl
  have hv : HasFrameSign o F.1.1 (vec F 0) (vec F 1) (vec F 2) 1 := hasFrameSign_vec F fun _ => rfl
  have h3 := ha.mul_det_pos hv (D := D) fun k => by
    ext j
    refine (congrArg (fun z : Fin 3 → ℂ => (z j).re) (hG k)).trans ?_
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rwa [Units.val_one, Int.cast_one, one_mul] at h3

variable [IsManifold 𝓘(ℝ, E) ∞ X] {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {x : X}

namespace IsFlatChart

variable (h : IsFlatChart J₀ i φ U)
include h

/-- Positive frames are determined by their coordinates. -/
theorem frame_ext (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {t : ℝ} {F G : OrientedFrameBundle o}
    (hF : (t, i F.1.1) ∈ U) (hG : (t, i G.1.1) ∈ U) (hz : φ t (i F.1.1) = φ t (i G.1.1))
    (hv : ∀ k, chartVector (E := E) (φ t) (i F.1.1) (frameVector i F k) =
      chartVector (E := E) (φ t) (i G.1.1) (frameVector i G k)) : F = G := by
  have h1 : i F.1.1 = i G.1.1 := h.injOn t hF hG hz
  let v (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
    G.vec (finCongr finrank_euclideanSpace_fin.symm k)
  refine Subtype.ext ((frame_eq hi F h1 (v := v) fun k => ?_).trans
    (frame_eq hi G rfl (v := v) fun k => rfl).symm)
  refine h.injective_mfderiv _ hF ((hv k).trans ?_)
  rw [h1]
  rfl

/-- The coordinates of positive frames are continuous. -/
theorem continuousAt_chartVector (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {q : ℝ × OrientedFrameBundle o} (hq : (q.1, i q.2.1.1) ∈ U) (k : Fin 3) :
    ContinuousAt (fun q : ℝ × OrientedFrameBundle o =>
      chartVector (E := E) (φ q.1) (i q.2.1.1) (frameVector i q.2 k)) q := by
  have h1 := h.contMDiffAt_chartVector_family (K := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent)
    (N := ℝ × TangentBundle 𝓘(ℝ, E) X) (e := Prod.fst) (f := fun r => r.2.1) (w := fun r => r.2.2)
    (q₀ := (q.1, ⟨i q.2.1.1, frameVector (E := E) i q.2 k⟩)) hq contMDiffAt_fst contMDiffAt_snd
  have h2 : Continuous fun F : OrientedFrameBundle o =>
      (⟨i F.1.1, frameVector (E := E) i F k⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    ((hi.continuous_tangentMap (by simp)).comp ((continuous_apply
      (finCongr finrank_euclideanSpace_fin.symm k)).comp
        (continuous_snd.comp continuous_subtype_val))).congr fun F =>
      congrArg (tangentMap (𝓡 3) 𝓘(ℝ, E) i) (OrientedFrameBundle.totalSpaceMk_vec F _).symm
  exact h1.continuousAt.comp (f := fun q : ℝ × OrientedFrameBundle o =>
    (q.1, (⟨i q.2.1.1, frameVector (E := E) i q.2 k⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (continuous_fst.prodMk (h2.comp continuous_snd)).continuousAt

end IsFlatChart

/-- The positive frames near the point with the coordinates `0` whose last vectors have the
coordinates `(-1, 1, 0)` and `(0, 0, 1)`, and the times of the coordinates. -/
def bandFrames (i : M → X) (o : Manifold.Orientation (𝓡 3) M) (φ : ℝ → X → Fin 3 → ℂ)
    (U : Set (ℝ × X)) (δ : ℝ) : Set (ℝ × OrientedFrameBundle o) :=
  {q | |q.1| < δ ∧ (q.1, i q.2.1.1) ∈ U ∧ ‖φ q.1 (i q.2.1.1)‖ < δ ∧
    chartVector (E := E) (φ q.1) (i q.2.1.1) (frameVector i q.2 1) = ![-1, 1, 0] ∧
    chartVector (E := E) (φ q.1) (i q.2.1.1) (frameVector i q.2 2) = ![0, 0, 1]}

/-- **These frames have signs.** -/
theorem IsFlatChart.exists_signs {s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ}
    (h : IsFlatChart J₀ i φ U) (hE : Module.finrank ℝ E = 6)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hx : ((0 : ℝ), x) ∈ U) (h0 : φ 0 x = 0)
    (hp : IsPositiveAt (E := E) o i (φ 0) x) (hs : VanKampen.IsCocycleOn univ s) :
    ∃ δ > 0, ∃ β : ℝ × OrientedFrameBundle o → ℤˣ, ∀ {a b} (p : Path a b),
      (∀ τ, p τ ∈ bandFrames (E := E) i o φ U δ) → s _ _ (p.map continuous_snd) = β a * β b := by
  obtain ⟨δ, hδ, F, hF⟩ := h.exists_coordinateFrames hE hi hx h0 hp
  let C : Set (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {c | |c.1| < δ ∧ ‖c.2.1‖ < δ ∧ 0 < c.2.2 0 + c.2.2 1}
  have hC : Convex ℝ C := fun c hc c' hc' a b ha hb hab =>
    ⟨mem_ball_zero_iff.1 (convex_ball (0 : ℝ) δ (mem_ball_zero_iff.2 hc.1)
      (mem_ball_zero_iff.2 hc'.1) ha hb hab),
    mem_ball_zero_iff.1 (convex_ball (0 : Fin 3 → ℝ) δ (mem_ball_zero_iff.2 hc.2.1)
      (mem_ball_zero_iff.2 hc'.2.1) ha hb hab),
    lt_of_lt_of_eq (convex_Ioi (0 : ℝ) hc.2.2 hc'.2.2 ha hb hab) (by simp; ring)⟩
  -- the frames are given by the time, the point, and the first vector
  let A (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v, ![-1, 1, 0], ![0, 0, 1]]
  have hA (v) : (A v).det = v 0 + v 1 := by simp [A, Matrix.det_fin_three]
  have hAc : Continuous A := continuous_matrix fun j k => by
    fin_cases j
    exacts [continuous_apply k, continuous_const, continuous_const]
  let f : C(C, OrientedFrameBundle o) := F.comp ⟨fun c => ⟨(c.1.1, c.1.2.1, A c.1.2.2), c.2.1,
    c.2.2.1, (hA _).symm ▸ c.2.2.2⟩, by fun_prop⟩
  let k (q : ℝ × OrientedFrameBundle o) : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (q.1, fun j => (φ q.1 (i q.2.1.1) j).re,
      fun j => (chartVector (E := E) (φ q.1) (i q.2.1.1) (frameVector i q.2 0) j).re)
  have hk {q} (hq : q ∈ bandFrames (E := E) i o φ U δ) : ∃ h : k q ∈ C, f ⟨k q, h⟩ = q.2 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    have hz : (fun j => ((φ q.1 (i q.2.1.1) j).re : ℂ)) = φ q.1 (i q.2.1.1) := funext fun j =>
      Complex.ext rfl ((h.mem_range_iff _ h2).1 ⟨_, rfl⟩ j).symm
    have hv (l) : (fun j => ((chartVector (E := E) (φ q.1) (i q.2.1.1)
        (frameVector i q.2 l) j).re : ℂ)) = chartVector (E := E) (φ q.1) (i q.2.1.1)
          (frameVector i q.2 l) := funext fun j => Complex.ext rfl (h.im_apply_mfderiv h2
      ((h.contMDiffAt h2).mdifferentiableAt (by simp)).hasMFDerivAt
        (hi.contMDiff.mdifferentiable (by simp) _) _ j).symm
    have hn : ‖(k q).2.1‖ < δ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ j)).trans_lt h3
    obtain ⟨h6, h7, h8⟩ := hF ⟨(q.1, (k q).2.1, 1), h1, hn, by simp⟩
    have h9 := h.injOn q.1 h2 h6 (hz.symm.trans h7.symm)
    have h10 := det_chartVector_pos (E := E) (i := i) (φ := φ q.1) (hi.isEmbedding.injective h9)
      fun l => by
        rw [h9, h8]
        ext j
        change (((1 : Matrix (Fin 3) (Fin 3) ℝ) l j : ℝ) : ℂ) = _
        rw [Pi.single_apply, Matrix.one_apply]
        split_ifs <;> simp_all
    have h11 : (Matrix.of fun j l => (chartVector (E := E) (φ q.1) (i q.2.1.1)
        (frameVector i q.2 j) l).re) = A (k q).2.2 := by
      ext j l
      fin_cases j
      · rfl
      · exact (congrArg (fun z : Fin 3 → ℂ => (z l).re) h4).trans (by fin_cases l <;> simp [A])
      · exact (congrArg (fun z : Fin 3 → ℂ => (z l).re) h5).trans (by fin_cases l <;> simp [A])
    rw [h11, hA] at h10
    obtain ⟨h12, h13, h14⟩ := hF ⟨(q.1, (k q).2.1, A (k q).2.2), h1, hn, (hA _).symm ▸ h10⟩
    exact ⟨⟨h1, hn, h10⟩, h.frame_ext hi h12 h2 (h13.trans hz) fun l => (h14 l).trans ((funext
      fun j => congrArg Complex.ofReal (congrFun (congrFun h11.symm l) j)).trans (hv l))⟩
  have hkc : ContinuousOn k (bandFrames (E := E) i o φ U δ) := fun q hq => by
    have h1 : Continuous fun (z : Fin 3 → ℂ) j => (z j).re := by fun_prop
    have h2 : Continuous fun q : ℝ × OrientedFrameBundle o => (q.1, i q.2.1.1) :=
      continuous_fst.prodMk (hi.contMDiff.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    exact (continuousAt_fst.prodMk (.prodMk (h1.continuousAt.comp (ContinuousAt.comp
      (g := fun r : ℝ × X => φ r.1 r.2) (h.contMDiffOn.contMDiffAt
        (h.isOpen.mem_nhds hq.2.1)).continuousAt h2.continuousAt)) (h1.continuousAt.comp
          (h.continuousAt_chartVector hi.contMDiff hq.2.1 0)))).continuousWithinAt
  -- so they have signs
  have : ContractibleSpace C := hC.contractibleSpace ⟨(0, 0, ![1, 0, 0]), by simp [C, hδ]⟩
  obtain ⟨t, ht⟩ := hs.exists_isPotentialAlong (f := f) fun c =>
    (hs.eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic (FundamentalGroup.circleLoop c)
      (Path.refl _)).map f)).trans (hs.refl (mem_univ _))
  classical
  refine ⟨δ, hδ, fun q => if h : k q ∈ C then t ⟨k q, h⟩ else 1, fun {a b} p hp => ?_⟩
  have hpC (τ) : k (p τ) ∈ C := (hk (hp τ)).1
  have ha : k a ∈ C := p.source ▸ hpC 0
  have hb : k b ∈ C := p.target ▸ hpC 1
  let P : Path (⟨k a, ha⟩ : C) ⟨k b, hb⟩ :=
    ⟨⟨fun τ => ⟨k (p τ), hpC τ⟩, (hkc.comp_continuous p.continuous hp).subtype_mk _⟩,
      Subtype.ext (congrArg k p.source), Subtype.ext (congrArg k p.target)⟩
  have h1 : s _ _ (p.map continuous_snd) = s _ _ (P.map f.continuous) :=
    VanKampen.congr_of_forall_eq s _ _ fun τ => (hk (hp τ)).2.symm
  simp only [h1, ht P, Int.units_inv_eq_self, dif_pos ha, dif_pos hb]

end BareCurves

end
