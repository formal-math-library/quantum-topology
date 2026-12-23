/-
Families of disjoint embedded circles are carried along by diffeotopies of the surface.
-/
import Canon.Lemmas.Manifold.SlideAlongArc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Diffeotopies that carry moving circles

Let finitely many circles move smoothly on a manifold without boundary, embedded with non-zero velocity and
pairwise disjoint at every time, and let them avoid a closed set `A` with relatively
compact complement.  The velocities of the
moving circles extend to a vector field on the manifold times the line which is zero on `A` in
the direction of the manifold, and its flow is a smooth family of diffeomorphisms fixing `A`
that carries the circles along.

## Main results

* `FloerAnalysis.BP.exists_diffeotopy_of_movingCircles`: the family.
-/

open Set Function Real
open scoped Manifold ContDiff Topology
open Manifold Manifold.SlideAlongArc

noncomputable section

namespace FloerAnalysis.BP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Near a point of a moving curve with non-zero velocity along it, a vector field on `M × ℝ`
of speed one in time has the velocities of the motion. -/
theorem exists_local_velocityField {L : ℝ × ℝ → M}
    (hL : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ L) (p₀ : ℝ × ℝ)
    (hne : mfderiv 𝓘(ℝ, ℝ) I (fun θ => L (p₀.1, θ)) p₀.2 (1 : ℝ) ≠ 0) :
    ∃ U ∈ 𝓝 (L p₀, p₀.1), ∃ W : Set (ℝ × ℝ), IsOpen W ∧ p₀ ∈ W ∧
      ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
          (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) U ∧
        (∀ q, (X q).2 = (1 : ℝ)) ∧
        ∀ p ∈ W, (L p, p.1) ∈ U →
          X (L p, p.1) = ((mfderiv 𝓘(ℝ, ℝ) I (fun σ => L (σ, p.2)) p.1 (1 : ℝ) : E), (1 : ℝ)) := by
  set x₀ := L p₀ with hx₀def
  set e := extChartAt I x₀ with hedef
  set O : Set (ℝ × ℝ) := L ⁻¹' (chartAt H x₀).source with hOdef
  have hOo : IsOpen O := (chartAt H x₀).open_source.preimage hL.continuous
  have hp₀O : p₀ ∈ O := mem_chart_source H x₀
  set G : ℝ × ℝ → E := fun p => e (L p) with hGdef
  have hG : ContDiffOn ℝ ∞ G O :=
    ((contMDiffOn_extChartAt (n := ∞)).comp hL.contMDiffOn fun p hp => hp).contDiffOn
  have hGd : ∀ p ∈ O, DifferentiableAt ℝ G p := fun p hp =>
    ((hG p hp).contDiffAt (hOo.mem_nhds hp)).differentiableAt (by simp)
  -- the derivatives of `G` along the axes are the velocities in the chart
  have hline : ∀ (p : ℝ × ℝ) (c : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ), p ∈ O → c t = p →
      HasDerivAt c v t → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c →
      mfderiv I 𝓘(ℝ, E) e (L p) (mfderiv 𝓘(ℝ, ℝ) I (fun σ => L (c σ)) t (1 : ℝ)) =
        fderiv ℝ G p v := by
    intro p c v t hp hct hc hcs
    have h1 : HasDerivAt (fun σ => G (c σ)) (fderiv ℝ G p v) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) (f := c) t (hct ▸ (hGd p hp).hasFDerivAt) hc
    have hc' := mfderiv_comp t (g := e) (f := fun σ => L (c σ))
      (mdifferentiableAt_extChartAt (by rw [hct]; exact hp))
      ((hL.comp hcs).mdifferentiableAt (by simp))
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => e (L (c σ))) t (1 : ℝ) = fderiv ℝ G p v := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun σ => G (c σ)) t (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv.trans h1.deriv
    rw [← h2, ← hct]
    exact (DFunLike.congr_fun hc' (1 : ℝ)).symm
  have hg' : fderiv ℝ G p₀ (0, 1) ≠ 0 := by
    intro h0
    have h := hline p₀ (fun θ => (p₀.1, θ)) (0, 1) p₀.2 hp₀O rfl
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
      ((contDiff_const.prodMk contDiff_id).contMDiff)
    have hinj := (isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := L p₀)
      (by rw [extChartAt_source]; exact hp₀O)).injective
    exact hne (hinj ((h.trans h0).trans (map_zero _).symm))
  -- coordinates: the time and the place along the curve
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg'
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ℓ (G p)) with hFdef
  have hF : ContDiffOn ℝ ∞ F O := contDiff_fst.contDiffOn.prodMk (ℓ.contDiff.comp_contDiffOn hG)
  have hFat : ContDiffAt ℝ ∞ F p₀ := (hF p₀ hp₀O).contDiffAt (hOo.mem_nhds hp₀O)
  have hder : fderiv ℝ F p₀ =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ℓ.comp (fderiv ℝ G p₀)) :=
    (hasFDerivAt_fst.prodMk (ℓ.hasFDerivAt.comp _ (hGd p₀ hp₀O).hasFDerivAt)).fderiv
  have hker : LinearMap.ker (fderiv ℝ F p₀).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v₁, v₂⟩ hv
    change fderiv ℝ F p₀ (v₁, v₂) = 0 at hv
    rw [hder] at hv
    obtain rfl : v₁ = 0 := congrArg Prod.fst hv
    have hv2 : ℓ (fderiv ℝ G p₀ (0, v₂)) = 0 := congrArg Prod.snd hv
    rw [show ((0 : ℝ), v₂) = v₂ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, map_smul,
      smul_eq_mul] at hv2
    rcases mul_eq_zero.1 hv2 with h | h
    · rw [h]; rfl
    · exact absurd h hℓ
  set F' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ F p₀).toLinearMap
      ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.surjective_of_injective
        (LinearMap.ker_eq_bot.1 hker)⟩).toContinuousLinearEquiv
  have hF' : HasFDerivAt F (F' : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀ := by
    have h : (F' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F p₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [h]
    exact (hFat.differentiableAt (by simp)).hasFDerivAt
  let Φ := ContDiffAt.toOpenPartialHomeomorph F hFat hF' (by simp)
  have hΦ : (Φ : ℝ × ℝ → ℝ × ℝ) = F := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have hp₀ : p₀ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  -- the inverse is smooth near `F p₀` and its values stay in `O`
  set B : Set (ℝ × ℝ) :=
    O ∩ fderiv ℝ F ⁻¹' range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) with hBdef
  have hBo : IsOpen B :=
    (hF.continuousOn_fderiv_of_isOpen hOo (by simp)).isOpen_inter_preimage hOo
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ))
  have hp₀B : p₀ ∈ B := ⟨hp₀O, F', ContinuousLinearMap.ext fun _ => rfl⟩
  set V : Set (ℝ × ℝ) := Φ.target ∩ Φ.symm ⁻¹' B with hVdef
  have hVo : IsOpen V := Φ.isOpen_inter_preimage_symm hBo
  have hinv : ContDiffOn ℝ ∞ Φ.symm V := by
    rintro z ⟨hz, hzO, K, hK⟩
    refine (Φ.contDiffAt_symm hz (f₀' := K) ?_ ?_).contDiffWithinAt
    · rw [hΦ, hK]
      exact ((hF _ hzO).contDiffAt (hOo.mem_nhds hzO)).differentiableAt (by simp) |>.hasFDerivAt
    · rw [hΦ]
      exact (hF _ hzO).contDiffAt (hOo.mem_nhds hzO)
  -- the field
  set w : M × ℝ → E := fun q => fderiv ℝ G (Φ.symm (q.2, ℓ (e q.1))) (1, 0) with hwdef
  set U : Set (M × ℝ) := ((chartAt H x₀).source ×ˢ univ) ∩
    (fun q => (q.2, ℓ (e q.1))) ⁻¹' V with hUdef
  have hcoord : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : M × ℝ => (q.2, ℓ (e q.1)))
      ((chartAt H x₀).source ×ˢ univ) :=
    contMDiffOn_snd.prodMk_space (ℓ.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞)).comp contMDiffOn_fst fun q hq => hq.1))
  have hUopen : IsOpen U :=
    hcoord.continuousOn.isOpen_inter_preimage ((chartAt H x₀).open_source.prod isOpen_univ) hVo
  have hw : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ w U := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ G p (1, 0)) O :=
      (hG.fderiv_of_isOpen (m := ∞) hOo (by simp)).clm_apply contDiffOn_const
    exact h1.contMDiffOn.comp
      (hinv.contMDiffOn.comp (hcoord.mono inter_subset_left) fun q hq => hq.2)
      fun q hq => hq.2.2.1
  have hFrame : ∀ q : M × ℝ, q.1 ∈ (chartAt H x₀).source → ∀ v : E,
      tangentCoordChange I q.1 x₀ q.1 (tangentCoordChange I x₀ q.1 q.1 v) = v := by
    intro q hq v
    have h : q.1 ∈ (extChartAt I x₀).source ∩ (extChartAt I q.1).source ∩
        (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hq, mem_chart_source H _⟩, hq⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have hFp : ∀ p, (p.1, ℓ (e (L p))) = Φ p := fun p => by rw [hΦ]
  have hmem : (L p₀, p₀.1) ∈ U := by
    refine ⟨⟨mem_chart_source H _, trivial⟩, ?_⟩
    show (p₀.1, ℓ (e (L p₀))) ∈ V
    rw [hFp, hVdef]
    exact ⟨Φ.map_source hp₀, by rw [mem_preimage, Φ.left_inv hp₀]; exact hp₀B⟩
  refine ⟨U, hUopen.mem_nhds hmem, Φ.source ∩ O, Φ.open_source.inter hOo, ⟨hp₀, hp₀O⟩,
    fun q => ((tangentCoordChange I x₀ q.1 q.1 (w q) : E), (1 : ℝ)), ?_, fun q => rfl, ?_⟩
  · have h1 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun q : M × ℝ =>
        (⟨q.1, tangentCoordChange I x₀ q.1 q.1 (w q)⟩ : TangentBundle I M)) U := by
      refine ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_iff ?_).2
        ⟨contMDiffOn_fst, hw.congr fun q hq => hFrame q hq.1.1 (w q)⟩
      intro q hq
      rw [Bundle.Trivialization.mem_source]
      exact hq.1.1
    have h2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        (fun q : M × ℝ => (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_unitField.comp contMDiff_snd
    exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (h1.prodMk h2.contMDiffOn)
  · rintro p ⟨hpΦ, hpO⟩ -
    have hinvU : Φ.symm (p.1, ℓ (e (L p))) = p := by rw [hFp, Φ.left_inv hpΦ]
    have hD := hline p (fun σ => (σ, p.2)) (1, 0) p.1 hpO rfl
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
      ((contDiff_id.prodMk contDiff_const).contMDiff)
    refine Prod.ext ?_ rfl
    show tangentCoordChange I x₀ (L p) (L p)
      (fderiv ℝ G (Φ.symm (p.1, ℓ (e (L p)))) (1, 0)) = _
    rw [hinvU, ← hD, hedef, mfderiv_extChartAt_apply hpO]
    have h : L p ∈ (extChartAt I (L p)).source ∩
        (extChartAt I x₀).source ∩ (extChartAt I (L p)).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H _, hpO⟩, mem_chart_source H _⟩
    exact (tangentCoordChange_comp (I := I) h).trans
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H _))

/-- The motion of a circle read on the plane, periodic in the second variable. -/
def sheet (F : ℝ → Circle → M) (p : ℝ × ℝ) : M :=
  F p.1 (Circle.exp p.2)

/-- The velocity of a moving circle at the time `t` and the parameter `u`, with unit speed in
time. -/
def movingVelocity (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (F : ℝ → Circle → M) (t : ℝ)
    (u : Circle) : E × ℝ :=
  ((mfderiv 𝓘(ℝ, ℝ) I (fun σ => F σ u) t (1 : ℝ) : E), (1 : ℝ))

omit [I.Boundaryless] in
/-- A vector field on `M × ℝ`, of speed one in time, with the velocities of all the moving
circles, without component along `M` on the set `A`. -/
theorem exists_movingField [T2Space M] [SigmaCompactSpace M] {ι : Type*} [Finite ι]
    {F : ι → ℝ → Circle → M} {A : Set M} (hA : IsClosed A)
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (sheet (F i)))
    (hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) I (fun θ' => sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0)
    (hinj : ∀ t i j u v, F i t u = F j t v → i = j ∧ u = v)
    (hFA : ∀ i t u, F i t u ∉ A) :
    ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) ∧
      (∀ q, (X q).2 = (1 : ℝ)) ∧
      (∀ q : M × ℝ, q.1 ∈ A → (X q).1 = (0 : E)) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ u, X (F i t u, t) = movingVelocity I (F i) t u := by
  let Y : Set (ℝ × Circle) := Icc (-1 : ℝ) 2 ×ˢ univ
  have hY : IsCompact Y := isCompact_Icc.prod isCompact_univ
  let c : ι → ℝ × Circle → M × ℝ := fun i p => (F i p.1 p.2, p.1)
  have hexp : IsOpenQuotientMap (Prod.map id Circle.exp : ℝ × ℝ → ℝ × Circle) :=
    IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  have hcont : ∀ i, Continuous (c i) := fun i => by
    refine Continuous.prodMk ?_ continuous_fst
    exact hexp.isQuotientMap.continuous_iff.2 (hF i).continuous
  let T : (q : M × ℝ) → Set (TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) := fun q =>
    {w | w.2 = (1 : ℝ) ∧ (q.1 ∈ A → w.1 = (0 : E)) ∧
      ∀ i, ∀ p ∈ Y, c i p = q → w = movingVelocity I (F i) p.1 p.2}
  have hT : ∀ q, Convex ℝ (T q) := by
    intro q v hv v' hv' α β _ _ hαβ
    refine ⟨?_, fun hq => ?_, fun i p hp hpq => ?_⟩
    · show α * (v.2 : ℝ) + β * (v'.2 : ℝ) = 1
      rw [hv.1, hv'.1]; linarith
    · show α • (v.1 : E) + β • (v'.1 : E) = 0
      rw [hv.2.1 hq, hv'.2.1 hq, smul_zero, smul_zero, add_zero]
    · rw [hv.2.2 i p hp hpq, hv'.2.2 i p hp hpq]
      show α • movingVelocity I (F i) p.1 p.2 + β • movingVelocity I (F i) p.1 p.2 = _
      rw [← add_smul, hαβ, one_smul]
  have huniq : ∀ i j, ∀ p p' : ℝ × Circle, c i p = c j p' → i = j ∧ p = p' := by
    rintro i j ⟨t, u⟩ ⟨t', u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change t = t' at h2
    subst h2
    obtain ⟨hij, hu⟩ := hinj t i j u u' h1
    exact ⟨hij, by rw [hu]⟩
  have hloc : ∀ q₀ : M × ℝ, ∃ U ∈ 𝓝 q₀, ∃ X : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) U ∧
      ∀ q ∈ U, X q ∈ T q := by
    intro q₀
    by_cases hq₀ : ∃ i, ∃ p ∈ Y, c i p = q₀
    · obtain ⟨i₀, ⟨t₀, u₀⟩, hp₀, rfl⟩ := hq₀
      obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
      obtain ⟨U, hU, W, hWo, hW, X, hX, hX2, hXv⟩ :=
        exists_local_velocityField (hF i₀) (t₀, θ₀) (hne i₀ t₀ θ₀)
      classical
      let W' : ι → Set (ℝ × Circle) := fun i =>
        if i = i₀ then Prod.map id Circle.exp '' W else ∅
      have hK : IsClosed (⋃ i, c i '' (Y \ W' i)) :=
        isClosed_iUnion_of_finite fun i => ((hY.diff
          (by simp only [W']; split_ifs; exacts [hexp.isOpenMap W hWo, isOpen_empty])).image
          (hcont i)).isClosed
      have hAc : IsClosed (A ×ˢ (univ : Set ℝ)) := hA.prod isClosed_univ
      refine ⟨U ∩ ((⋃ i, c i '' (Y \ W' i)) ∪ A ×ˢ univ)ᶜ,
        Filter.inter_mem hU ((hK.union hAc).isOpen_compl.mem_nhds ?_), X,
        hX.mono inter_subset_left, fun q hq => ⟨hX2 q, fun hqA => ?_, fun i p hp hpq => ?_⟩⟩
      · rintro (hmem | hmem)
        · obtain ⟨i, p, ⟨hp, hpW⟩, hpq⟩ := mem_iUnion.1 hmem
          obtain ⟨rfl, rfl⟩ := huniq i i₀ p _ hpq
          exact hpW (by simp only [W', if_pos]; exact ⟨(t₀, θ₀), hW, rfl⟩)
        · exact hFA i₀ t₀ _ hmem.1
      · exact absurd (Or.inr ⟨hqA, trivial⟩) hq.2
      · have hpW : p ∈ W' i := by
          by_contra h
          exact hq.2 (Or.inl (mem_iUnion.2 ⟨i, p, ⟨hp, h⟩, hpq⟩))
        simp only [W'] at hpW
        split_ifs at hpW with hi
        · subst hi
          subst hpq
          obtain ⟨p', hp', rfl⟩ := hpW
          exact hXv p' hp' hq.1
        · exact hpW.elim
    · have hK : IsClosed (⋃ i, c i '' Y) := isClosed_iUnion_of_finite fun i =>
        (hY.image (hcont i)).isClosed
      refine ⟨(⋃ i, c i '' Y)ᶜ, hK.isOpen_compl.mem_nhds fun h => hq₀ ?_,
        fun _ => ((0 : E), (1 : ℝ)), ?_, fun q hq => ?_⟩
      · obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 h
        exact ⟨i, p, hp, hpq⟩
      · exact (contMDiff_equivTangentBundleProd_symm.comp
          ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst)).prodMk
            (contMDiff_unitField.comp contMDiff_snd))).contMDiffOn
      · exact ⟨rfl, fun _ => rfl, fun i p hp hpq => (hq (mem_iUnion.2 ⟨i, p, hp, hpq⟩)).elim⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I.prod 𝓘(ℝ, ℝ))
    (TangentSpace (I.prod 𝓘(ℝ, ℝ))) (n := ⊤) T hT hloc
  exact ⟨fun q => X q, X.contMDiff, fun q => (hX q).1, fun q => (hX q).2.1,
    fun i t ht u => (hX _).2.2 i (t, u) ⟨ht, trivial⟩ rfl⟩

/-- **Diffeotopies that carry moving circles.**  Finitely many circles that move smoothly on a
manifold without boundary, embedded and disjoint at every time and avoiding the closed set `A`,
whose complement lies in a compact set `L`, are carried
from the time `0` to the time `smoothTransition s` by diffeomorphisms that fix `A`, smooth in
`s` with their inverses and the identity at `s = 0`. -/
theorem exists_diffeotopy_of_movingCircles [T2Space M] [SigmaCompactSpace M] {ι : Type*}
    [Finite ι] {F : ι → ℝ → Circle → M} {A L : Set M} (hA : IsClosed A) (hL : IsCompact L)
    (hAL : Aᶜ ⊆ L)
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (sheet (F i)))
    (hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) I (fun θ' => sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0)
    (hinj : ∀ t i j u v, F i t u = F j t v → i = j ∧ u = v)
    (hFA : ∀ i t u, F i t u ∉ A) :
    ∃ D : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => D p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (D p.1).symm p.2) ∧
      (∀ x, D 0 x = x) ∧ (∀ s, ∀ x ∈ A, D s x = x) ∧
      ∀ i s u, D s (F i 0 u) = F i (smoothTransition s) u := by
  obtain ⟨X, hX, hX2, hX0, hXv⟩ := exists_movingField hA hF hne hinj hFA
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L', hL', hLL'⟩ := exists_compact_superset hL
  -- a cutoff of compact support in space, one wherever the field moves points
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hL.isClosed hLL'
  have hχL : ∀ x ∈ L, χ x = 1 :=
    fun x hx => (subset_interior_iff_mem_nhdsSet.2 hχ1).trans interior_subset hx
  set v : (q : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q :=
    fun q => (χ q.1 * cutoff q.2) • X q with hvdef
  have hcut : ContDiff ℝ ∞ cutoff :=
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hv : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    ((χ.contMDiff.comp contMDiff_fst).mul (hcut.contMDiff.comp contMDiff_snd)).smul_section hX
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, horbit⟩ := exists_contMDiff_flow hv
    (K := L' ×ˢ Icc (-2 : ℝ) 3) (hL'.prod isCompact_Icc)
    (fun q _ => BoundarylessManifold.isInteriorPoint) fun q hq => by
      by_cases hqL : q.1 ∈ L'
      swap
      · simp [v, hχ0 q.1 hqL]
      have hq2 : q.2 < -2 ∨ 3 < q.2 := by
        by_contra h
        push Not at h
        exact hq ⟨hqL, h.1, h.2⟩
      have : cutoff q.2 = 0 := by
        rcases hq2 with h | h
        · rw [cutoff, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
        · rw [cutoff, smoothTransition.zero_of_nonpos (x := 3 - q.2) (by linarith), mul_zero]
      simp [v, this]
  -- outside `L` only the time moves
  have hstay : ∀ (q : M × ℝ) (t : ℝ), q.1 ∉ L → (Θ t q).1 = q.1 := by
    rintro ⟨x, σ⟩ t hx
    obtain ⟨Φ, -, hΦ0, hΦd, -, -⟩ := SmoothFlow.exists_contDiff_flow
      (contDiff_const.mul hcut) (HasCompactSupport.mul_left (f := fun _ => χ x)
        (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 3)) fun u hu => by
          rcases not_and_or.1 hu with h | h
          · rw [cutoff, smoothTransition.zero_of_nonpos (by linarith [not_le.1 h]), zero_mul]
          · rw [cutoff, smoothTransition.zero_of_nonpos (x := 3 - u) (by linarith [not_le.1 h]),
              mul_zero]))
    have hcurve : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun u => (x, Φ u σ)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (x, Φ u σ))) := by
      intro u
      have hd := (hΦd u σ).hasFDerivAt.hasMFDerivAt
      refine (mdifferentiableAt_const.prodMk hd.mdifferentiableAt).hasMFDerivAt.congr_mfderiv ?_
      rw [mdifferentiableAt_const.mfderiv_prod hd.mdifferentiableAt, hd.mfderiv]
      refine ContinuousLinearMap.ext_ring ?_
      rw [mfderiv_const]
      show ((0 : E), (1 : ℝ) • (χ x * cutoff (Φ u σ))) =
        (1 : ℝ) • (χ x * cutoff (Φ u σ)) • X (x, Φ u σ)
      rw [one_smul, one_smul]
      refine Prod.ext ?_ ?_
      · show (0 : E) = (χ x * cutoff (Φ u σ)) • (X (x, Φ u σ)).1
        rw [hX0 (x, Φ u σ) (by_contra fun h => hx (hAL h)), smul_zero]
      · show _ = (χ x * cutoff (Φ u σ)) * (X (x, Φ u σ)).2
        rw [hX2, mul_one]
    have h := horbit (fun u => (x, Φ u σ)) (-(|t| + 1)) (|t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (fun u _ => (hcurve u).hasMFDerivWithinAt) t (abs_lt.1 (lt_add_one _))
    rw [hΦ0] at h
    rw [← h]
  have hinL : ∀ (q : M × ℝ) (t : ℝ), q.1 ∈ L → (Θ t q).1 ∈ L := fun q t hq => by
    by_contra h
    have := hstay (Θ t q) (-t) h
    rw [← hadd, neg_add_cancel, h0] at this
    exact h (this ▸ hq)
  -- on `L` the time runs at speed one on `[0, 1]`
  have htime : ∀ (q : M × ℝ) (t : ℝ), q.1 ∈ L → q.2 ∈ Icc (0 : ℝ) 1 →
      q.2 + t ∈ Icc (0 : ℝ) 1 → (Θ t q).2 = q.2 + t := by
    intro q t hqL hq hqt
    have hy : ∀ u, HasDerivAt (fun u => (Θ u q).2) (cutoff (Θ u q).2) u := by
      intro u
      have h := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (Θ u q)).comp u (hint q u)
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (Θ u q).2) u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ u q).2)) :=
        h.congr_mfderiv (ContinuousLinearMap.ext_ring (by
          show (1 : ℝ) * (χ (Θ u q).1 * cutoff (Θ u q).2 * (X (Θ u q)).2) =
            (1 : ℝ) * cutoff (Θ u q).2
          rw [hX2, hχL _ (hinL q u hqL), mul_one, one_mul]))
      have h'' : HasFDerivAt (fun u => (Θ u q).2)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ u q).2)) u := hasMFDerivAt_iff_hasFDerivAt.1 h'
      exact h''.hasDerivAt.congr_deriv (by simp)
    have h := eq_add_of_hasDerivAt_cutoff hy (t := t)
    simp only [h0] at h
    exact h hq hqt
  have hT : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hsmooth : ∀ g : ℝ × M → ℝ × (M × ℝ), ContMDiff (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞ g →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p => (Θ (g p).1 (g p).2).1 :=
    fun g hg => contMDiff_fst.comp (hΘ.comp hg)
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun p : ℝ × M => (Θ (smoothTransition p.1) (p.2, (0 : ℝ))).1 :=
    hsmooth (fun p => (smoothTransition p.1, (p.2, (0 : ℝ))))
      ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk contMDiff_const))
  have hbwd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun p : ℝ × M => (Θ (-smoothTransition p.1) (p.2, smoothTransition p.1)).1 :=
    hsmooth (fun p => (-smoothTransition p.1, (p.2, smoothTransition p.1)))
      ((smoothTransition.contDiff.neg.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk (smoothTransition.contDiff.contMDiff.comp contMDiff_fst)))
  let D : ℝ → M ≃ₘ⟮I, I⟯ M := fun s =>
    { toFun := fun x => (Θ (smoothTransition s) (x, 0)).1
      invFun := fun x => (Θ (-smoothTransition s) (x, smoothTransition s)).1
      left_inv := fun x => by
        by_cases hx : x ∈ L
        swap
        · simp only [hstay (x, _) _ hx]
        have h := htime (x, 0) (smoothTransition s) hx ⟨le_rfl, zero_le_one⟩ (by simpa using hT s)
        rw [zero_add] at h
        show (Θ (-smoothTransition s)
          ((Θ (smoothTransition s) (x, 0)).1, smoothTransition s)).1 = x
        rw [show ((Θ (smoothTransition s) (x, 0)).1, smoothTransition s) =
          Θ (smoothTransition s) (x, 0) from Prod.ext rfl h.symm, ← hadd, neg_add_cancel, h0]
      right_inv := fun x => by
        by_cases hx : x ∈ L
        swap
        · simp only [hstay (x, _) _ hx]
        have h := htime (x, smoothTransition s) (-smoothTransition s) hx (hT s) (by simp)
        rw [add_neg_cancel] at h
        show (Θ (smoothTransition s)
          ((Θ (-smoothTransition s) (x, smoothTransition s)).1, 0)).1 = x
        rw [show ((Θ (-smoothTransition s) (x, smoothTransition s)).1, (0 : ℝ)) =
          Θ (-smoothTransition s) (x, smoothTransition s) from Prod.ext rfl h.symm, ← hadd,
          add_neg_cancel, h0]
      contMDiff_toFun := hfwd.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hbwd.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨D, hfwd, hbwd, fun x => ?_, fun s x hx => ?_, fun i s u => ?_⟩
  · show (Θ (smoothTransition 0) (x, 0)).1 = x
    rw [smoothTransition.zero_of_nonpos le_rfl, h0]
  · by_cases hxL : x ∈ L
    swap
    · exact hstay (x, 0) _ hxL
    have hcurve : IsMIntegralCurveOn (fun σ => (x, σ)) v (Ioo (-1 : ℝ) 2) := by
      intro σ hσ
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      refine (mdifferentiableAt_const.prodMk mdifferentiableAt_id).hasMFDerivAt.congr_mfderiv ?_
      rw [mdifferentiableAt_const.mfderiv_prod mdifferentiableAt_id]
      refine ContinuousLinearMap.ext_ring ?_
      rw [mfderiv_id, mfderiv_const]
      show _ = (1 : ℝ) • (χ x * cutoff σ) • X (x, σ)
      rw [cutoff_eq_one ⟨hσ.1.le, hσ.2.le⟩, hχL x hxL, one_mul, one_smul, one_smul]
      exact (Prod.ext (hX0 (x, σ) hx) (hX2 (x, σ))).symm
    have h := horbit _ (-1) 2 ⟨by norm_num, by norm_num⟩ hcurve (smoothTransition s)
      ⟨by linarith [(hT s).1], by linarith [(hT s).2]⟩
    show (Θ (smoothTransition s) (x, 0)).1 = x
    rw [← h]
  · have hcurve : IsMIntegralCurveOn (fun σ => (F i σ u, σ)) v (Ioo (-1 : ℝ) 2) := by
      intro σ hσ
      have hline : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun σ => F i σ u := by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        exact (hF i).comp ((contDiff_id.prodMk contDiff_const).contMDiff)
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      refine ((hline.mdifferentiableAt (by simp)).prodMk
        mdifferentiableAt_id).hasMFDerivAt.congr_mfderiv ?_
      rw [(hline.mdifferentiableAt (by simp)).mfderiv_prod mdifferentiableAt_id]
      refine ContinuousLinearMap.ext_ring ?_
      rw [mfderiv_id]
      show _ = (1 : ℝ) • (χ (F i σ u) * cutoff σ) • X (F i σ u, σ)
      rw [cutoff_eq_one ⟨hσ.1.le, hσ.2.le⟩, hχL _ (hAL (hFA i σ u)), one_mul, one_smul, one_smul,
        hXv i σ ⟨hσ.1.le, hσ.2.le⟩ u]
      rfl
    have h := horbit _ (-1) 2 ⟨by norm_num, by norm_num⟩ hcurve (smoothTransition s)
      ⟨by linarith [(hT s).1], by linarith [(hT s).2]⟩
    show (Θ (smoothTransition s) (F i 0 u, 0)).1 = _
    rw [← h]

end FloerAnalysis.BP
