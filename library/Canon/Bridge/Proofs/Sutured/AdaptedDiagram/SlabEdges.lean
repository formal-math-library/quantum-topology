/-
Traces that cross the sides of a slab.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabZeros
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.HalfOrbits

/-!
# Traces at the sides of a slab

A half orbit that ends at a zero and meets a side of the slab stays in that side, so the zero is
over a saddle.  Along the side the coordinate of the stable axis grows exponentially backwards,
while a velocity along the trace shrinks.  So a velocity of the trace tangent to the side would
be along the field, and then it is zero, as the height is constant on the trace.

## Main results

* `Sutured.DecomposingSurface.IsSlab.transverse_lower_side`,
  `Sutured.DecomposingSurface.IsSlab.transverse_upper_side`: the traces cross the sides
  transversally.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.DecomposingSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {z : S.Surface} {e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)} {r : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The derivative of a function along a curve, as the derivative of a real function. -/
theorem hasDerivAt_comp_curve {F : M → ℝ} {k : ℝ → M} {t : ℝ}
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t))
    (hk : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) k t) :
    HasDerivAt (fun s => F (k s)) (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) k t (1 : ℝ))) t := by
  have h1 : HasFDerivAt (fun s => F (k s))
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (k t)).comp
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) k t)) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hF.hasMFDerivAt.comp t hk.hasMFDerivAt)
  exact HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) h1

/-- A curve of level zero whose points run backwards to a zero crosses the side of the slab that
it meets with a velocity out of the side. -/
theorem IsSlab.snd_ne_zero_of_trace (hs : S.IsSlab c g w V a h X U Z) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M))
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, w' q = w q)
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {Θ : ℝ → M → M} (hF : IsHeightFlow v f Θ)
    {s : ℝ} (hvw : ∀ q, |f q| ≤ s → v q = σ • w' q) {p : M} (hwp : w' p = 0) (hfp : f p < 0)
    (hfs : -s < f p) {k : Fin 3} {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hΦ : IsSaddleChart v p k Φ) {c₁ : ℝ → M} {x : S.Surface}
    (hx : c₁ 0 = S.tube (x, -(σ * c))) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0)
    (htr : ∀ τ, c₁ τ ∈ (𝓡∂ 3).interior M ∧ f (c₁ τ) = 0 ∧
      Tendsto (fun t => Θ t (c₁ τ)) atBot (𝓝 p))
    (hv : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) ≠ 0)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hbv : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, -(σ * c)) b) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ))) :
    b.2 ≠ 0 := by
  intro hb2
  refine hv ?_
  have hc := hs.pos
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσc : |-(σ * c)| = c := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hc]
  set d := -(σ * c)
  set q := c₁ 0
  have : Nonempty S.Surface := ⟨x⟩
  obtain ⟨L, hL⟩ := S.exists_leftInverse_tube
  obtain ⟨hqi, hq0, hqp⟩ := htr 0
  have hfc := hF.contMDiff_height.continuous
  have hlo : ∀ τ t, f p ≤ f (Θ t (c₁ τ)) := fun τ t =>
    (hF.monotone_height _).le_of_tendsto ((hfc.tendsto p).comp (htr τ).2.2) t
  have hs0 : 0 < s := by linarith
  have hband : ∀ τ, ∀ t ≤ 0, |f (Θ t (c₁ τ))| < s := fun τ t ht => by
    have h1 := hF.monotone_height (c₁ τ) ht
    simp only [hF.map_zero, (htr τ).2.1] at h1
    exact _root_.abs_lt.2 ⟨by linarith [hlo τ t], by linarith⟩
  have hvq : v q ≠ 0 := fun h0 => by
    have h1 : q = p := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => (hF.flow_of_eq_zero h0 t).symm) hqp
    rw [show c₁ 0 = p from h1] at hq0
    linarith
  -- the side is invariant within the band
  set K : Set M := S.tube '' {r | r.2 ∈ Icc (-c) c}
  have hsideK : S.tube '' {r | r.2 ∈ ({d} : Set ℝ)} ⊆ K := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, abs_le.1 (le_of_eq ((congrArg abs (mem_singleton_iff.1 hr)).trans hσc)), rfl⟩
  have hside : ∀ (y : S.Surface) (J : Set ℝ), IsPreconnected J → (0 : ℝ) ∈ J →
      (∀ t ∈ J, |f (Θ t (S.tube (y, d)))| < s) →
      ∀ t ∈ J, Θ t (S.tube (y, d)) ∈ S.tube '' {r | r.2 ∈ ({d} : Set ℝ)} := by
    intro y J hJ h0 hb'
    refine hs.invariant hw' heq (fun _ => σ) contMDiff_const (fun t => Θ t (S.tube (y, d))) J hJ
      (fun t ht => by
        have h1 := (hF.isMIntegralCurve (S.tube (y, d)) t).hasMFDerivWithinAt (s := J)
        rwa [hvw _ (le_of_lt (hb' t ht))] at h1) 0 h0 _ ?_
      ⟨(y, d), rfl, (hF.map_zero _).symm⟩
    rcases hσ with rfl | rfl <;> simp [d]
  have hqs : ∀ t ≤ 0, Θ t q ∈ S.tube '' {r | r.2 ∈ ({d} : Set ℝ)} := fun t ht => by
    rw [show q = S.tube (x, d) from hx]
    exact hside x (Iic 0) isPreconnected_Iic self_mem_Iic
      (fun t ht => hx ▸ hband 0 t ht) t ht
  -- the zero is over a saddle
  have hps : p ∈ S.tube '' {r | r.2 ∈ ({d} : Set ℝ)} :=
    (isClosed_tube_image isClosed_singleton (singleton_subset_iff.2
      (abs_le.1 (le_of_eq hσc)))).mem_of_tendsto hqp
      ((eventually_le_atBot 0).mono hqs)
  obtain ⟨z, hz, hpz⟩ : ∃ z ∈ Z, p = S.tube (z, d) := by
    obtain ⟨r, hr, hrp⟩ := hps
    have hpK := hsideK ⟨r, hr, hrp⟩
    have hpU : p ∈ U := hrp ▸ hs.slab_subset r
      (by rw [mem_singleton_iff.1 hr, hσc]; linarith)
    obtain ⟨z, hz, s', -, hzp⟩ := (hs.zero_iff p hpU).1 (heq p hpK ▸ hwp)
    refine ⟨z, hz, ?_⟩
    have h1 : r = (z, s') := by rw [← (hL r).1, hrp, ← hzp, (hL _).1]
    rw [← hzp, show s' = d from (congrArg Prod.snd h1).symm.trans hr]
  obtain ⟨e, rb, hb⟩ := hs.exists_box z hz
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 2, (∀ l, l = i ∨ l = j) ∧
      σ * (if (i : ℕ) < 1 then -1 else 1) = -1 ∧ (if (j : ℕ) < 1 then (-1 : ℝ) else 1) ≠ 0 := by
    rcases hσ with rfl | rfl
    · exact ⟨0, 1, fun l => by omega, by simp, by simp⟩
    · exact ⟨1, 0, fun l => by omega, by simp, by simp⟩
  -- the box of the saddle within the chart of the zero
  set W : Set M := S.tube '' {r | r.1 ∈ e.source}
  have hW : IsOpen W :=
    S.isDecomposingTube.2.1.isOpenMap _ (e.open_source.preimage continuous_fst)
  set G : M → ℝ := fun q => (e (L q).1).1 i - (e z).1 i
  have hWL : ∀ m ∈ W, (L m).1 ∈ e.source ∧ S.tube (L m) = m := by
    rintro _ ⟨r, hr, rfl⟩
    rw [(hL r).1]
    exact ⟨hr, rfl⟩
  have hG : ∀ m ∈ W, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G m := fun m hm => by
    obtain ⟨h1, h2⟩ := hWL m hm
    exact h2 ▸ (hb.hasCoordDeriv hL h1 i).1
  set U₁ : Set M := Φ.source ∩ Φ ⁻¹' Metric.ball 0 1 ∩ {m | |f m| < s} ∩ W
  have hU₁ : IsOpen U₁ :=
    ((Φ.isOpen_inter_preimage Metric.isOpen_ball).inter (isOpen_lt hfc.abs continuous_const)).inter
      hW
  have hpU₁ : p ∈ U₁ :=
    ⟨⟨⟨hΦ.mem, by simp [hΦ.apply_eq_zero]⟩, _root_.abs_lt.2 ⟨hfs, by linarith⟩⟩,
      ⟨(z, d), hb.mem_source, hpz.symm⟩⟩
  have hiso : ∀ᶠ m in 𝓝 p, v m = 0 → m = p := by
    filter_upwards [Φ.open_source.mem_nhds hΦ.mem] with m hm h0
    by_contra hne
    exact hΦ.field_ne_zero hm
      (fun h1 => hne (Φ.injOn hm hΦ.mem (h1.trans hΦ.apply_eq_zero.symm))) h0
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1
    ((hqp.eventually (hU₁.mem_nhds hpU₁)).and (eventually_le_atBot 0))
  have hT0 : T₀ ≤ 0 := (hT₀ T₀ le_rfl).2
  set q₁ := Θ T₀ q
  have hq₁U : ∀ t ≤ 0, Θ (t + T₀) q ∈ U₁ := fun t ht => (hT₀ _ (by linarith)).1
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ t ≤ 0, Θ t (Θ T₀ (c₁ τ)) ∈ U₁ := by
    have h1 := hF.eventually_backward_mem (x := q₁) (p := p)
      ((hqp.comp (tendsto_atBot_add_const_right atBot T₀ tendsto_id)).congr
        fun t => hF.map_add _ _ _)
      hiso hU₁ hpU₁ fun t ht => hF.map_add t T₀ q ▸ hq₁U t ht
    filter_upwards [((hF.continuous_time T₀).continuousAt.comp hd.continuousAt).eventually h1]
      with τ hτ
    exact hτ fun t => hF.map_add t T₀ (c₁ τ) ▸ hlo τ (t + T₀)
  set y : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => Φ (Θ T₀ (c₁ τ))
  have hy : ∀ T ≤ 0, ∀ᶠ τ in 𝓝 (0 : ℝ),
      Real.exp T • y τ ∈ Φ.target ∧ Θ (T + T₀) (c₁ τ) = Φ.symm (Real.exp T • y τ) := by
    intro T hT
    filter_upwards [hev] with τ hτ
    set m := Θ T₀ (c₁ τ)
    have hk0 : Φ (Θ T m) k = 0 := hΦ.apply_eq_zero_of_backward hF (r := 1)
      (fun t ht => (hτ t (ht.trans hT)).1.1.1)
      fun t ht => (mem_ball_zero_iff.1 (hτ t (ht.trans hT)).1.1.2).le
    have h1 := hΦ.apply_flow hF hT fun u hu => (hτ u hu.2).1.1.1
    rw [saddleFlow_eq_smul hk0, hF.map_zero] at h1
    have h2 : Φ (Θ T m) = Real.exp T • y τ := by
      rw [show y τ = Φ m from rfl, h1, smul_smul, ← Real.exp_add]
      simp
    rw [← h2, Φ.left_inv (hτ T hT).1.1.1, hF.map_add]
    exact ⟨Φ.map_source (hτ T hT).1.1.1, rfl⟩
  -- the readings of the coordinate of the stable axis along the time maps
  set vel : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)
  set ι : S.Surface → M := fun y => S.tube (y, d)
  have hιd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 3) ι x
      ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, d)).comp
        ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) x)).prod 0)) :=
    (S.isDecomposingTube.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hasMFDerivAt_id (I := 𝓡∂ 2) x).prodMk (hasMFDerivAt_const d x))
  have hιv : ∀ F : M → ℝ, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F q →
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => F (ι y)) x b.1) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F q vel) := fun F hF' => by
    have hF'' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (ι x) := by
      rwa [show ι x = q from hx.symm]
    refine (mfderiv_comp_apply x hF'' hιd.mdifferentiableAt b.1).trans ?_
    rw [hιd.mfderiv, show vel = _ from hbv.symm, show q = ι x from hx]
    refine congrArg (fun u : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (ι x))
        ((show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, d)) u)) ?_
    exact Prod.ext rfl hb2.symm
  have hGT : ∀ T ≤ 0, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ Θ (T + T₀)) q := fun T hT =>
    ((hG _ (hq₁U T hT).2).mdifferentiableAt (by simp)).comp q
      ((hF.contMDiffAt_time _ hqi).mdifferentiableAt (by simp))
  set H : ℝ → ℝ := fun T => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ Θ (T + T₀)) q vel
  have hgrow : ∀ T ≤ 0, ∀ᶠ y in 𝓝 x,
      G (Θ (T + T₀) (ι y)) = Real.exp (-T) * G (Θ T₀ (ι y)) := by
    intro T hT
    have hι : Tendsto ι (𝓝 x) (𝓝 q) := by
      rw [show q = ι x from hx]
      exact hιd.continuousAt
    filter_upwards [hι.eventually (hF.eventually_Icc_mem (a := T + T₀) (b := 0)
        (isOpen_lt hfc.abs continuous_const) fun t ht => hband 0 t ht.2),
      hι.eventually (hF.eventually_Icc_mem (a := T + T₀) (b := T₀) hW fun t ht => by
        simpa using (hq₁U (t - T₀) (by linarith [ht.2])).2)] with y hyb hyW
    set A : Set ℝ := Icc (T + T₀) T₀
    have hu : ∀ t ∈ A, HasDerivWithinAt (fun t => G (Θ t (ι y))) (-1 * G (Θ t (ι y))) A t := by
      intro t ht
      obtain ⟨h1, h2⟩ := hWL _ (hyW t ht)
      obtain ⟨r, hr, hre⟩ := hside y (Icc (T + T₀) 0) isPreconnected_Icc
        ⟨by linarith, le_rfl⟩ hyb t ⟨ht.1, ht.2.trans hT0⟩
      have hr2 : (L (Θ t (ι y))).2 = d := by
        rw [show Θ t (ι y) = S.tube r from hre.symm, (hL r).1]
        exact mem_singleton_iff.1 hr
      refine (Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((hG _ (hyW t ht)).mdifferentiableAt (by simp))
        (hF.isMIntegralCurve (ι y) t)).hasDerivWithinAt.congr_deriv ?_
      rw [hvw _ (le_of_lt (hyb t ⟨ht.1, ht.2.trans hT0⟩)), heq _ (hsideK ⟨r, hr, hre⟩)]
      have h3 := hs.hasFieldDeriv hb hL (p := L (Θ t (ι y))) h1
        (by rw [hr2, hσc]; linarith) i
      rw [h2] at h3
      refine ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (Θ t (ι y))).map_smul σ _).trans ?_
      refine (congrArg (σ * ·) h3).trans ?_
      rw [← mul_assoc, hi]
    have h1 := Slab.eq_mul_exp (convex_Icc _ _) hu
      (show T₀ ∈ A from ⟨by linarith, le_rfl⟩) (show T + T₀ ∈ A from ⟨le_rfl, by linarith⟩)
    rw [h1, mul_comm]
    ring_nf
  have hHgrow : ∀ T ≤ 0, H T = Real.exp (-T) * H 0 := fun T hT => by
    simp only [H, ← hιv _ (hGT T hT), ← hιv _ (hGT 0 le_rfl)]
    have hev' : (fun y => (G ∘ Θ (T + T₀)) (ι y)) =ᶠ[𝓝 x]
        Real.exp (-T) • fun y => (G ∘ Θ (0 + T₀)) (ι y) :=
      (hgrow T hT).mono fun y hy => by simpa using hy
    have hd0 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (G ∘ Θ (0 + T₀)) (ι y)) x :=
      (show MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ Θ (0 + T₀)) (ι x) by
        rw [show ι x = q from hx.symm]
        exact hGT 0 le_rfl).comp x hιd.mdifferentiableAt
    rw [hev'.mfderiv_eq]
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => D b.1)
      (hd0.hasMFDerivAt.const_smul (Real.exp (-T))).mfderiv
  -- they shrink along the trace
  set J : EuclideanSpace ℝ (Fin 3) → ℝ := G ∘ Φ.symm
  set O : Set (EuclideanSpace ℝ (Fin 3)) := Φ.target ∩ Φ.symm ⁻¹' W
  have hO : IsOpen O := Φ.symm.isOpen_inter_preimage hW
  have hO0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ O :=
    ⟨hΦ.zero_mem_target, show Φ.symm 0 ∈ W from hΦ.symm_zero.symm ▸ hpU₁.2⟩
  have hJ : ContDiffOn ℝ ∞ J O := contMDiffOn_iff_contDiffOn.1 fun u hu =>
    ((hG _ hu.2).comp u (hΦ.smooth_symm.contMDiffAt
      (Φ.open_target.mem_nhds hu.1))).contMDiffWithinAt
  have hy' : HasDerivAt y (deriv y 0) 0 := by
    refine DifferentiableAt.hasDerivAt (mdifferentiableAt_iff_differentiableAt.1 ?_)
    exact ((hΦ.smooth.contMDiffAt (Φ.open_source.mem_nhds
      (by simpa using (hq₁U 0 le_rfl).1.1.1))).mdifferentiableAt (by simp)).comp 0
        (((hF.contMDiffAt_time T₀ hqi).mdifferentiableAt (by simp)).comp 0 hd)
  have hHy : ∀ T ≤ 0,
      H T = fderiv ℝ J (Real.exp T • y 0) (Real.exp T • deriv y 0) ∧
        Real.exp T • y 0 ∈ O := fun T hT => by
    have h1 := (hy T hT).self_of_nhds
    have hmem : Real.exp T • y 0 ∈ O :=
      ⟨h1.1, show Φ.symm _ ∈ W from h1.2 ▸ (hq₁U T hT).2⟩
    refine ⟨?_, hmem⟩
    refine (hasDerivAt_comp_curve (hGT T hT) hd).unique (HasDerivAt.congr_of_eventuallyEq
      (((hJ.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        0 (hy'.const_smul (Real.exp T))) ?_)
    filter_upwards [hy T hT] with τ hτ
    exact congrArg G hτ.2
  have hexp : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
  have hH0 : H 0 = 0 := by
    have hlim : Tendsto (fun T => Real.exp T *
        fderiv ℝ J (Real.exp T • y 0) (Real.exp T • deriv y 0)) atBot
        (𝓝 (0 * fderiv ℝ J ((0 : ℝ) • y 0) ((0 : ℝ) • deriv y 0))) := by
      refine hexp.mul ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (Tendsto.prodMk_nhds ?_ (hexp.smul_const (deriv y 0))))
      have hcf : ContinuousAt (fderiv ℝ J) ((0 : ℝ) • y 0) := by
        rw [zero_smul]
        exact ((hJ.contDiffAt (hO.mem_nhds hO0)).fderiv_right (m := 0) (by simp)).continuousAt
      exact hcf.tendsto.comp (hexp.smul_const _)
    refine (tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds).symm.trans (zero_mul _)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with T hT
    rw [← (hHy T hT).1, hHgrow T hT, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hG0 : G q₁ = 0 := by
    have h1 : Tendsto (fun T => Real.exp T * G (Θ (T + T₀) q)) atBot (𝓝 (0 * G p)) :=
      hexp.mul ((hG p hpU₁.2).continuousAt.tendsto.comp
        (hqp.comp (tendsto_atBot_add_const_right atBot T₀ tendsto_id)))
    refine (tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds).symm.trans (zero_mul _)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with T hT
    have h2 := (hgrow T hT).self_of_nhds
    rw [show ι x = q from hx.symm] at h2
    rw [h2, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  -- the velocity at the later point is along the field
  obtain ⟨p₁, hp₁, hp₁q⟩ := hqs T₀ hT0
  have hp₁d : p₁.2 = d := hp₁
  have hpe : p₁.1 ∈ e.source := by
    have h1 := (hWL q₁ (by simpa using (hq₁U 0 le_rfl).2)).1
    rwa [show L q₁ = p₁ from (congrArg L hp₁q.symm).trans (hL p₁).1] at h1
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ T₀) q
  have hΘd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Θ T₀) q :=
    (hF.contMDiffAt_time T₀ hqi).mdifferentiableAt (by simp)
  obtain ⟨b₁, hb₁⟩ := (S.isDecomposingTube.2.2.1 p₁).2
    (show TangentSpace (𝓡∂ 3) (S.tube p₁) from A vel)
  set B₁ : EuclideanSpace ℝ (Fin 2) × ℝ := b₁
  have hb₁2 : B₁.2 = 0 := by
    have hsnd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) (S.tube p₁) :=
      mdifferentiableAt_snd.comp _ ((hL p₁).2.1.mdifferentiableAt (by simp))
    have h1 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) (S.tube p₁)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p₁ b₁)) = B₁.2 := by
      refine (mfderiv_comp_apply (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (g := Prod.snd) (S.tube p₁)
        mdifferentiableAt_snd ((hL p₁).2.1.mdifferentiableAt (by simp)) _).trans ?_
      rw [mfderiv_snd, (hL p₁).2.2]
      rfl
    rw [← h1, hb₁]
    rw [hp₁q] at hsnd ⊢
    refine (mfderiv_comp_apply q hsnd hΘd vel).symm.trans ?_
    refine (hιv ((fun m => (L m).2) ∘ Θ T₀) (hsnd.comp q hΘd)).symm.trans ?_
    have hconst : (fun y => ((fun m => (L m).2) ∘ Θ T₀) (ι y)) =ᶠ[𝓝 x] fun _ => d := by
      have hι : Tendsto ι (𝓝 x) (𝓝 q) := by
        rw [show q = ι x from hx]
        exact hιd.continuousAt
      filter_upwards [hι.eventually (hF.eventually_Icc_mem (a := T₀) (b := 0)
        (isOpen_lt hfc.abs continuous_const) fun t ht => hband 0 t ht.2)] with y hy'
      obtain ⟨r, hr, hre⟩ := hside y (Icc T₀ 0) isPreconnected_Icc ⟨hT0, le_rfl⟩ hy' T₀
        ⟨le_rfl, hT0⟩
      simp only [comp_apply]
      rw [show Θ T₀ (ι y) = S.tube r from hre.symm, (hL r).1]
      exact hr
    rw [hconst.mfderiv_eq, mfderiv_const]
    rfl
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) p₁.1
  have hDi : D B₁.1 i = 0 := by
    refine ((hb.hasCoordDeriv hL hpe i).2 B₁).symm.trans ?_
    rw [show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p₁ B₁ = _ from hb₁, hp₁q]
    refine Eq.trans ?_ hH0
    show _ = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ Θ (0 + T₀)) q vel
    rw [show G ∘ Θ (0 + T₀) = G ∘ Θ T₀ by rw [zero_add]]
    exact (mfderiv_comp_apply q ((hG q₁ (by simpa using (hq₁U 0 le_rfl).2)).mdifferentiableAt
      (by simp)) hΘd vel).symm
  have hui : (e p₁.1).1 i - (e z).1 i = 0 := by
    rw [show q₁ = S.tube p₁ from hp₁q.symm] at hG0
    simpa [G, (hL p₁).1] using hG0
  have huj : (e p₁.1).1 j - (e z).1 j ≠ 0 := fun h0 => by
    have h1 : p₁.1 = z := e.injOn hpe hb.mem_source (Subtype.ext (PiLp.ext fun l => by
      rcases hij l with rfl | rfl
      · exact sub_eq_zero.1 hui
      · exact sub_eq_zero.1 h0))
    have h2 : q₁ = p := by
      rw [show q₁ = S.tube p₁ from hp₁q.symm, hpz, show p₁ = (z, d) from Prod.ext h1 hp₁d]
    have h3 := hF.strictMono_height hvq (show T₀ - 1 < T₀ by linarith)
    have h4 := hlo 0 (T₀ - 1)
    simp only at h3
    have h5 : f (Θ T₀ q) = f p := congrArg f h2
    linarith
  have hDX : ∀ l, D (show EuclideanSpace ℝ (Fin 2) from X p₁.1) l =
      (if (l : ℕ) < 1 then -1 else 1) * ((e p₁.1).1 l - (e z).1 l) := fun l =>
    congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u l) (hb.linear p₁.1 hpe)
  set μ := D B₁.1 j / D (show EuclideanSpace ℝ (Fin 2) from X p₁.1) j
  have hμ : B₁.1 = μ • (show EuclideanSpace ℝ (Fin 2) from X p₁.1) := by
    refine hb.injective_mfderiv hpe ?_
    show D B₁.1 = D (μ • (show EuclideanSpace ℝ (Fin 2) from X p₁.1))
    rw [map_smul]
    refine PiLp.ext fun l => ?_
    rcases hij l with rfl | rfl
    · rw [hDi, PiLp.smul_apply, hDX, hui, mul_zero, smul_zero]
    · rw [PiLp.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (by rw [hDX]; exact mul_ne_zero hj huj)]
  have hA : A vel = (μ * σ) • (show EuclideanSpace ℝ (Fin 3) from v q₁) := by
    have h1 : B₁ = μ • (show EuclideanSpace ℝ (Fin 2) × ℝ from V p₁) := by
      rw [show (show EuclideanSpace ℝ (Fin 2) × ℝ from V p₁) = (X p₁.1, Slab.speed c p₁.2) from
        hb.field_eq p₁.1 hpe p₁.2 (by rw [hp₁d, hσc]; linarith)]
      refine Prod.ext hμ ?_
      show B₁.2 = μ * Slab.speed c p₁.2
      rw [hb₁2, Slab.speed, hp₁d]
      rcases hσ with rfl | rfl <;> simp [d]
    have h2 : A vel = μ • (show EuclideanSpace ℝ (Fin 3) from w q₁) := by
      refine hb₁.symm.trans ?_
      refine (congrArg (fun r : EuclideanSpace ℝ (Fin 2) × ℝ =>
        (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p₁) r) h1).trans ?_
      rw [map_smul]
      refine congrArg (μ • ·) ((hs.field_eq p₁ (by rw [hp₁d, hσc]; linarith)).trans ?_)
      exact congrArg (fun m => (show EuclideanSpace ℝ (Fin 3) from w m)) hp₁q
    rw [h2, hvw q₁ (le_of_lt (hband 0 T₀ hT0)),
      heq q₁ (hsideK ⟨p₁, hp₁, hp₁q⟩)]
    show _ = (μ * σ) • σ • (show EuclideanSpace ℝ (Fin 3) from w q₁)
    rw [smul_smul, mul_assoc, hσ2, mul_one]
  -- so it is along the field, and the height is constant
  have hAv : A (show EuclideanSpace ℝ (Fin 3) from v q) =
      (show EuclideanSpace ℝ (Fin 3) from v q₁) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => Θ t q) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v q)) := by
      have h := hF.isMIntegralCurve q 0
      exact h.congr_mfderiv (congrArg (fun m => (1 : ℝ →L[ℝ] ℝ).smulRight
        (show EuclideanSpace ℝ (Fin 3) from v m)) (hF.map_zero q))
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => Θ T₀ (Θ t q)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v q₁)) := by
      have h := ((hF.isMIntegralCurve q).comp_add T₀) 0
      simp only [comp_apply] at h
      rw [zero_add] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        show Θ T₀ (Θ t q) = Θ (t + T₀) q
        rw [← hF.map_add, add_comm])
    have h3 : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Θ T₀) (Θ 0 q) := by rwa [hF.map_zero]
    have h4 := congrArg (fun E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => E 1)
      (hasMFDerivAt_unique (h3.hasMFDerivAt.comp 0 h1) h2)
    have key : ∀ m, m = q → (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ T₀) m ((1 : ℝ) • v q)) =
        A (show EuclideanSpace ℝ (Fin 3) from v q) := by
      rintro m rfl
      rw [one_smul]
      rfl
    exact (key _ (hF.map_zero q)).symm.trans (h4.trans (one_smul ℝ _))
  have hinj : Injective A := by
    have h1 : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Θ (-T₀)) (Θ T₀ q) :=
      (hF.contMDiffAt_time _ ((hF.mem_interior_iff T₀ q).2 hqi)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp q h1 hΘd
    rw [show Θ (-T₀) ∘ Θ T₀ = id from funext fun m => hF.flow_neg_flow T₀ m, mfderiv_id] at h2
    have key : ∀ u, (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (-T₀)) (Θ T₀ q)) (A u) = u := fun u =>
      (congrArg (fun E : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => E u) h2).symm
    exact (LeftInverse.injective key)
  have hvel : vel = (μ * σ) • (show EuclideanSpace ℝ (Fin 3) from v q) :=
    hinj (by rw [hA, map_smul, hAv])
  set F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q
  have hf0 : F vel = 0 := by
    refine ((hasDerivAt_comp_curve ((hF.contMDiff_height q).mdifferentiableAt (by simp)) hd).unique
      ?_)
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => (htr τ).2.1)
  have hpos : 0 < F (show EuclideanSpace ℝ (Fin 3) from v q) := hF.mfderiv_pos q hvq
  rw [hvel, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hpos.ne'] at hf0
  show vel = 0
  rw [hvel, hf0, zero_smul]

/-- A lower trace crosses the side below the slab transversally. -/
theorem IsSlab.transverse_lower_side (hs : S.IsSlab c g w V a h X U Z) (hγ : γ.IsBalanced) {d : ℕ}
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {al bu : Fin d → M}
    (hgl : IsGradientLike γ w' f al bu)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, w' q = w q) (i : Fin d) {c₁ : ℝ → M}
    (h₁ : range c₁ ⊆ ascendingTrace w' f (al i))
    (hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0) {x : S.Surface}
    (hx : c₁ 0 = S.tube (x, -c))
    (hv : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) ≠ 0)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hbv : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, -c) b) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ))) :
    b.2 ≠ 0 := by
  have hwp : w' (al i) = 0 := (hgl.2.2.2.1 _).2 (Or.inl (mem_range_self i))
  have h1 := hgl.abs_lt_one_of_zero hwp
  obtain ⟨hz, hneg⟩ := hgl.2.2.2.2.1 i
  set s := (1 + |f (al i)|) / 2
  have hs₁ : |f (al i)| < s ∧ s < 1 := by constructor <;> simp only [s] <;> linarith
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs₁.1.le
  obtain ⟨v, Θ, hF, hvw, -⟩ := hgl.exists_heightFlow hγ.tori_eq_empty hs0 hs₁.2
    (fun q hq => hgl.abs_lt_one_of_zero hq)
  obtain ⟨Φ, hΦ, -⟩ := hz.exists_isSaddleChart (v := v) (U := {q | |f q| < s})
    (isOpen_lt hF.contMDiff_height.continuous.abs continuous_const) hs₁.1
    fun q hq => hvw q (le_of_lt hq)
  rw [← one_mul c] at hx hbv
  refine hs.snd_ne_zero_of_trace (Or.inl rfl) hgl.1 heq hF (s := s)
    (fun q hq => (hvw q hq).trans (one_smul ℝ (w' q)).symm) hwp hneg
    (by linarith [neg_abs_le (f (al i))]) hΦ hx hd₁ (fun τ => ?_) hv hbv
  have h2 := h₁ (mem_range_self τ)
  rwa [hF.ascendingTrace_eq hs0 hvw (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) hs₁.1.le] at h2

/-- An upper trace crosses the side above the slab transversally. -/
theorem IsSlab.transverse_upper_side (hs : S.IsSlab c g w V a h X U Z) (hγ : γ.IsBalanced) {d : ℕ}
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {al bu : Fin d → M}
    (hgl : IsGradientLike γ w' f al bu)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, w' q = w q) (j : Fin d) {c₂ : ℝ → M}
    (h₂ : range c₂ ⊆ ascendingTrace (fun q => -w' q) (fun q => -f q) (bu j))
    (hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0) {x : S.Surface}
    (hx : c₂ 0 = S.tube (x, c))
    (hv : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0 (1 : ℝ)) ≠ 0)
    {b : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hbv : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, c) b) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₂ 0 (1 : ℝ))) :
    b.2 ≠ 0 := by
  have hwp : w' (bu j) = 0 := (hgl.2.2.2.1 _).2 (Or.inr (mem_range_self j))
  have h1 := hgl.abs_lt_one_of_zero hwp
  obtain ⟨hz, hpos⟩ := hgl.2.2.2.2.2.1 j
  set s := (1 + |f (bu j)|) / 2
  have hs₁ : |f (bu j)| < s ∧ s < 1 := by constructor <;> simp only [s] <;> linarith
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs₁.1.le
  obtain ⟨v, Θ, hF, hvw, -⟩ := hgl.exists_heightFlow hγ.tori_eq_empty hs0 hs₁.2
    (fun q hq => hgl.abs_lt_one_of_zero hq)
  obtain ⟨Φ, hΦ, -⟩ := hz.exists_isSaddleChart_neg (v := fun q => -v q) (U := {q | |f q| < s})
    (isOpen_lt hF.contMDiff_height.continuous.abs continuous_const) hs₁.1
    fun q hq => congrArg Neg.neg (hvw q (le_of_lt hq))
  rw [show c = -((-1 : ℝ) * c) by ring] at hx hbv
  refine hs.snd_ne_zero_of_trace (Or.inr rfl) hgl.1 heq hF.neg (s := s)
    (fun q hq => ?_) hwp (neg_lt_zero.2 hpos)
    (by linarith [le_abs_self (f (bu j))]) hΦ hx hd₂ (fun τ => ?_) hv hbv
  · rw [hvw q (by simpa using hq), neg_one_smul]
  have h2 := h₂ (mem_range_self τ)
  rwa [hF.neg.ascendingTrace_eq hs0 (fun r hr => by simp [hvw r (by simpa using hr)])
    (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc) (by simpa using hs₁.1.le)] at h2

end Sutured.DecomposingSurface
