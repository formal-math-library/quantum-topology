/-
Gluing of smooth p₁-structures on bordisms.
-/
import Canon.Lemmas.Bordism.P1.Ends
import Canon.Lemmas.Bordism.P1.Gluing

/-!
# Gluing smooth p₁-structures

Smooth p₁-structures on the two pieces of a gluing of bordisms that do not depend on the coordinates
of the two collars of the middle surface fit together to a smooth one.  So paths of p₁-structures on
the pieces that end at such structures, and that restrict to one path on the middle surface, fit
together to a path on the gluing with a smooth end.

## Main results

* `BordismB.IsGluing.contMDiff_p1Structure`: the glued p₁-structure is smooth.
* `BordismB.IsGluing.exists_smooth_path`: gluing of paths of p₁-structures with smooth ends.
-/

open Set Function Topology Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function on the tangent bundle is smooth over the image of a point at which a map is a local
diffeomorphism when its pull-back along this map is smooth over the point. -/
theorem contMDiffAt_of_comp_tangentMap {f : N → M} {a : N} (hf : IsLocalDiffeomorphAt J I ∞ f a)
    {F : TangentBundle I M → V}
    (hF : ∀ u : TangentBundle J N, u.proj = a →
      ContMDiffAt J.tangent 𝓘(ℝ, V) ∞ (F ∘ tangentMap J I f) u)
    {v : TangentBundle I M} (hv : v.proj = f a) : ContMDiffAt I.tangent 𝓘(ℝ, V) ∞ F v := by
  obtain ⟨Φ, ha, he⟩ := hf
  let g : M → N := Φ.toPartialEquiv.symm
  have hg : ContMDiffOn I J ∞ g Φ.target := Φ.contMDiffOn_invFun
  have hva : g v.proj = a := by
    rw [hv, he ha]
    exact Φ.left_inv ha
  have hvt : v.proj ∈ Φ.target := by
    rw [hv, he ha]
    exact Φ.map_source ha
  refine ((hF (tangentMap I J g v) hva).comp v
    (P1Lift.Smoothing.contMDiffAt_tangentMap Φ.open_target hg hvt)).congr_of_eventuallyEq ?_
  filter_upwards [(Φ.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds
    hvt] with w (hw : w.proj ∈ Φ.target)
  have hfg : f ∘ g =ᶠ[𝓝 w.proj] id := by
    filter_upwards [Φ.open_target.mem_nhds hw] with x hx
    exact (he (Φ.map_target hx)).trans (Φ.right_inv hx)
  have hf : MDifferentiableAt J I f (g w.proj) :=
    (((Φ.contMDiffOn_toFun _ (Φ.map_target hw)).contMDiffAt
      (Φ.open_source.mem_nhds (Φ.map_target hw))).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds (Φ.map_target hw)))).mdifferentiableAt
          (by simp)
  have hw' : tangentMap J I f (tangentMap I J g w) = w := by
    rw [← tangentMap_comp_at w hf
      (((hg _ hw).contMDiffAt (Φ.open_target.mem_nhds hw)).mdifferentiableAt (by simp))]
    refine Bundle.TotalSpace.ext hfg.eq_of_nhds (heq_of_eq ?_)
    exact (DFunLike.congr_fun hfg.mfderiv_eq w.2).trans (by rw [mfderiv_id]; rfl)
  exact congrArg F hw'.symm

end Manifold

namespace BordismB.IsGluing

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The glued p₁-structure is smooth when those on the pieces are and do not depend on the
coordinates of the collars near the middle surface. -/
theorem contMDiff_p1Structure {β : P1Lift X.orientation 0} {α₁ : P1Lift W₁.orientation 0}
    {α₂ : P1Lift W₂.orientation 0} {θ : P1Lift N.orientation 1}
    (hβ₁ : ∀ (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      β.toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = α₁.toFun w u)
    (hβ₂ : ∀ (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      β.toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = α₂.toFun w u)
    (hα₁ : ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 3) W₁.carrier => α₁.toFun v.proj (0, v.2))
    (hα₂ : ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 3) W₂.carrier => α₂.toFun v.proj (0, v.2))
    (hθ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) N.carrier => θ.toFun q.2.proj (q.1, q.2.2))
    (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
        α₁.toFun (W₁.outCollar p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₁.outCollar p w) =
          θ.toFun p.2 (fun _ => -w.1 0, w.2))
    (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
        α₂.toFun (W₂.inCollar p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₂.inCollar p w) =
          θ.toFun p.2 (fun _ => w.1 0, w.2)) :
    ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2) := by
  let B := bicollar W₁ W₂ j₁ j₂
  have hB : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B :=
    h.isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (by simp)
  have hl : ∀ q : EuclideanHalfSpace 1 × N.carrier, HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × N.carrier => halfLineCoord p.1) q
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))) :=
    fun q => (P1Cylinder.hasMFDerivAt_halfLineCoord q.1).comp q (hasMFDerivAt_fst q)
  obtain ⟨ε₁, hε₁, h₁⟩ := h₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h₂
  have k₁ : ∀ (q : EuclideanHalfSpace 1 × N.carrier)
      (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)), halfLineCoord q.1 < ε₁ →
      β.toFun (B (-halfLineCoord q.1, q.2)) (0, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B
        (-halfLineCoord q.1, q.2) (-w.1 0, w.2)) = θ.toFun q.2 (fun _ => -w.1 0, w.2) := by
    intro q w hq
    have hn : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
        (fun p : EuclideanHalfSpace 1 × N.carrier => -halfLineCoord p.1) q
        (-((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))))) :=
      (hl q).neg
    have e : j₁ ∘ W₁.outCollar = B ∘ fun p => (-halfLineCoord p.1, p.2) := comp_outCollar_eq
    have d := ((hB (-halfLineCoord q.1, q.2)).hasMFDerivAt.comp q
      (hn.prodMk (hasMFDerivAt_snd q))).mfderiv
    have d' := mfderiv_comp q (h.contMDiff_left.mdifferentiable (by simp) _)
      (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) q)
    rw [e] at d'
    have hv : tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B
          ⟨(-halfLineCoord q.1, q.2), (-w.1 0, w.2)⟩ = tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁
          ⟨W₁.outCollar q, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₁.outCollar q w⟩ :=
      Bundle.TotalSpace.ext (congrFun e q).symm (heq_of_eq
        (DFunLike.congr_fun (d.symm.trans d') w))
    exact (congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2)) hv).trans
      ((hβ₁ _ (0, _)).trans (h₁ q hq w))
  have k₂ : ∀ (q : EuclideanHalfSpace 1 × N.carrier)
      (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)), halfLineCoord q.1 < ε₂ →
      β.toFun (B (halfLineCoord q.1, q.2)) (0, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B
        (halfLineCoord q.1, q.2) (w.1 0, w.2)) = θ.toFun q.2 (fun _ => w.1 0, w.2) := by
    intro q w hq
    have e : j₂ ∘ W₂.inCollar = B ∘ fun p => (halfLineCoord p.1, p.2) := h.comp_inCollar_eq
    have d := ((hB (halfLineCoord q.1, q.2)).hasMFDerivAt.comp q
      ((hl q).prodMk (hasMFDerivAt_snd q))).mfderiv
    have d' := mfderiv_comp q (h.contMDiff_right.mdifferentiable (by simp) _)
      (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) q)
    rw [e] at d'
    have hv : tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B
          ⟨(halfLineCoord q.1, q.2), (w.1 0, w.2)⟩ = tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂
          ⟨W₂.inCollar q, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₂.inCollar q w⟩ :=
      Bundle.TotalSpace.ext (congrFun e q).symm (heq_of_eq
        (DFunLike.congr_fun (d.symm.trans d') w))
    exact (congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2)) hv).trans
      ((hβ₂ _ (0, _)).trans (h₂ q hq w))
  have key : ∀ u : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × N.carrier), |u.proj.1| < min ε₁ ε₂ →
      β.toFun (B u.proj) (0, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) B u.proj u.2) =
        θ.toFun u.proj.2 (fun _ => u.2.1, u.2.2) := by
    rintro ⟨⟨t, y⟩, a, b⟩ ht
    obtain ⟨h3, h4⟩ := lt_min_iff.1 (show |t| < min ε₁ ε₂ from ht)
    rcases le_total t 0 with h0 | h0
    · obtain ⟨z, rfl⟩ : ∃ z : EuclideanHalfSpace 1, t = -halfLineCoord z :=
        ⟨halfLineMk (-t), by rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0), neg_neg]⟩
      obtain ⟨e, rfl⟩ : ∃ e : EuclideanSpace ℝ (Fin 1), a = -e 0 :=
        ⟨EuclideanSpace.single 0 (-a), by simp⟩
      exact k₁ (z, y) (e, b) (by rwa [abs_of_nonpos h0, neg_neg] at h3)
    · obtain ⟨z, rfl⟩ : ∃ z : EuclideanHalfSpace 1, t = halfLineCoord z :=
        ⟨halfLineMk t, by rw [halfLineCoord_mk_of_nonneg h0]⟩
      obtain ⟨e, rfl⟩ : ∃ e : EuclideanSpace ℝ (Fin 1), a = e 0 :=
        ⟨EuclideanSpace.single 0 a, by simp⟩
      exact k₂ (z, y) (e, b) (by rwa [abs_of_nonneg h0] at h4)
  intro v
  by_cases hs : ∃ y, B (0, y) = v.proj
  · obtain ⟨y, hy⟩ := hs
    refine contMDiffAt_of_comp_tangentMap (h.isLocalDiffeomorph_bicollar (0, y)) (fun u hu => ?_)
      hy.symm
    have h3 := (contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (I' := 𝓡 2) (M' := N.carrier)) u
    have h4 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp u
      (contMDiffAt_fst.comp u h3)
    have h5 := (ContinuousLinearMap.pi fun _ : Fin 1 =>
      ContinuousLinearMap.id ℝ ℝ).contMDiff.contMDiffAt.comp u h4
    refine (hθ.contMDiffAt.comp u (h5.prodMk (contMDiffAt_snd.comp u h3))).congr_of_eventuallyEq ?_
    have h6 : ∀ᶠ w : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × N.carrier) in 𝓝 u,
        |w.proj.1| < min ε₁ ε₂ := by
      refine (isOpen_lt (continuous_abs.comp (continuous_fst.comp
        (FiberBundle.continuous_proj _ _))) continuous_const).mem_nhds ?_
      show |u.proj.1| < min ε₁ ε₂
      rw [hu, abs_zero]
      exact lt_min hε₁ hε₂
    exact h6.mono key
  · obtain ⟨w, hw⟩ | ⟨w, hw⟩ : v.proj ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ v.proj
    · refine contMDiffAt_of_comp_tangentMap (h.isLocalDiffeomorphAt_left w fun hm => ?_)
        (fun u _ => ?_) hw.symm
      · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hm
        exact hs ⟨y, (h.bicollar_zero y).trans hw⟩
      · exact (hα₁ u).congr_of_eventuallyEq (.of_forall fun u => hβ₁ u.proj (0, u.2))
    · refine contMDiffAt_of_comp_tangentMap (h.isLocalDiffeomorphAt_right w fun hm => ?_)
        (fun u _ => ?_) hw.symm
      · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hm
        exact hs ⟨y, (h.bicollar_zero y).trans ((h.seam y).trans hw)⟩
      · exact (hα₂ u).congr_of_eventuallyEq (.of_forall fun u => hβ₂ u.proj (0, u.2))

/-- **Gluing of paths of p₁-structures with smooth ends.**  Paths on the two pieces that restrict to
one path on the middle surface, and whose ends are smooth and do not depend on the coordinates of
the collars near this surface, fit together to a path on the gluing with a smooth end. -/
theorem exists_smooth_path {φ : P1Lift X.orientation 0}
    {H : unitInterval → P1Lift N.orientation 1}
    {K₁ : unitInterval → P1Lift W₁.orientation 0}
    {K₂ : unitInterval → P1Lift W₂.orientation 0}
    (hφ₁ : ∀ (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      φ.toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = (K₁ 0).toFun w u)
    (hφ₂ : ∀ (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      φ.toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = (K₂ 0).toFun w u)
    (hK₁ : Continuous fun q : unitInterval × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₁.carrier =>
      (K₁ q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (hK₂ : Continuous fun q : unitInterval × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₂.carrier =>
      (K₂ q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (hs₁ : ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 3) W₁.carrier => (K₁ 1).toFun v.proj (0, v.2))
    (hs₂ : ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun v : TangentBundle (𝓡∂ 3) W₂.carrier => (K₂ 1).toFun v.proj (0, v.2))
    (hs : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : (Fin 1 → ℝ) × TangentBundle (𝓡 2) N.carrier => (H 1).toFun q.2.proj (q.1, q.2.2))
    (hH₁ : ∀ t y u, (K₁ t).toFun (W₁.outCollar (halfLineMk 0, y))
      (0, stableEndMap W₁.outCollar (-1) y u) = (H t).toFun y u)
    (hH₂ : ∀ t y u, (K₂ t).toFun (W₂.inCollar (halfLineMk 0, y))
      (0, stableEndMap W₂.inCollar 1 y u) = (H t).toFun y u)
    (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
        (K₁ 1).toFun (W₁.outCollar p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₁.outCollar p w) =
          (H 1).toFun p.2 (fun _ => -w.1 0, w.2))
    (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
        (K₂ 1).toFun (W₂.inCollar p) (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₂.inCollar p w) =
          (H 1).toFun p.2 (fun _ => w.1 0, w.2)) :
    ∃ K : unitInterval → P1Lift X.orientation 0,
      (Continuous fun q : unitInterval × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) X.carrier =>
        (K q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) ∧ K 0 = φ ∧
      (ContMDiff (𝓡∂ 3).tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun v : TangentBundle (𝓡∂ 3) X.carrier => (K 1).toFun v.proj (0, v.2)) ∧
      (∀ (t : unitInterval) (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        (K t).toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = (K₁ t).toFun w u) ∧
      ∀ (t : unitInterval) (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        (K t).toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = (K₂ t).toFun w u := by
  have hu := fun t => h.existsUnique_p1Structure (K₁ t) (K₂ t) fun y u =>
    (hH₁ t y u).trans (hH₂ t y u).symm
  choose K hK using fun t => (hu t).exists
  exact ⟨K, h.continuous_p1Structure hK₁ hK₂ (fun t => (hK t).1) fun t => (hK t).2,
    (hu 0).unique (hK 0) ⟨hφ₁, hφ₂⟩,
    h.contMDiff_p1Structure (hK 1).1 (hK 1).2 hs₁ hs₂ hs h₁ h₂, fun t => (hK t).1,
    fun t => (hK t).2⟩

end BordismB.IsGluing
