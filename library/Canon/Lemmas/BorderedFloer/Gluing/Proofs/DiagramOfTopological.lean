/-
Diagrams from topological Heegaard splittings with the circles of a pointed diagram.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.DefectTQFT.Proofs.RTDefect.BicollarSmoothing
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Bicollar
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# Diagrams of a manifold from topological splittings

Let the surface of a pointed diagram be embedded, only continuously, as the surface of a Heegaard
splitting of an oriented three-manifold, so that the circles and basepoints become a pointed
Heegaard diagram.  A bicollar of the splitting is made smooth by an isotopy of the manifold; the
moved splitting shows that the diagram is a diagram of the manifold, if the complex orientation of
the surface agrees with that of the boundary of the lower handlebody at one point, in the sense
of the local degree.

## Main results

* `BorderedFloer.Gluing.hasLocalSign_of_eq_on_plane`: two maps that agree on a plane and have the
  same sides have the same local sign.
* `BorderedFloer.Gluing.isDiagramOf_of_topological`: the diagram is a diagram of the manifold.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Two injective continuous maps of neighbourhoods of the origin of space that agree on the
horizontal plane and send the two half spaces into the same two sides have the same local
sign. -/
theorem hasLocalSign_of_eq_on_plane {f f' : E3 → M} {U U' : Set E3} {A B : Set M} {s : ℤ}
    (hU : IsOpen U) (h0 : (0 : E3) ∈ U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (hU' : IsOpen U') (h0' : (0 : E3) ∈ U') (hc' : ContinuousOn f' U')
    (hA : ∀ v ∈ U, f v ∈ A ↔ v 2 ≤ 0) (hB : ∀ v ∈ U, f v ∈ B ↔ 0 ≤ v 2)
    (hA' : ∀ v ∈ U', f' v ∈ A ↔ v 2 ≤ 0) (hB' : ∀ v ∈ U', f' v ∈ B ↔ 0 ≤ v 2)
    (heq : ∀ᶠ v : E3 in 𝓝 0, v 2 = 0 → f' v = f v) (h : o.HasLocalSign f 0 s) :
    o.HasLocalSign f' 0 s := by
  have he : f' 0 = f 0 := heq.self_of_nhds rfl
  -- the inverse of the first map near the point
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = f 0 := ⟨_, rfl⟩
  set W := U ∩ f ⁻¹' (extChartAt (𝓡 3) x₀).source with hW₀
  have hW : IsOpen W := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source x₀)
  have hφc : ContinuousOn (extChartAt (𝓡 3) x₀ ∘ f) W :=
    (continuousOn_extChartAt x₀).comp (hc.mono inter_subset_left) fun v hv => hv.2
  have hφi : InjOn (extChartAt (𝓡 3) x₀ ∘ f) W := fun a ha b hb e =>
    hi ha.1 hb.1 ((extChartAt (𝓡 3) x₀).injOn ha.2 hb.2 e)
  have h0W : (0 : E3) ∈ W := ⟨h0, hx₀ ▸ mem_extChartAt_source x₀⟩
  obtain ⟨k, hk, hkc, hGk, -⟩ := LocalDegree.exists_local_inverse hW hφc hφi h0W
  set T : E3 → E3 := fun v => k (extChartAt (𝓡 3) x₀ (f' v)) with hT₀
  have hsrc : f' 0 ∈ (extChartAt (𝓡 3) x₀).source := by
    rw [he, ← hx₀]
    exact mem_extChartAt_source x₀
  have hbig : ∀ᶠ v : E3 in 𝓝 0, v ∈ U' ∧ f' v ∈ (extChartAt (𝓡 3) x₀).source := by
    have h1 : ∀ᶠ v : E3 in 𝓝 0, v ∈ U' := hU'.mem_nhds h0'
    have h2 : ∀ᶠ v : E3 in 𝓝 0, f' v ∈ (extChartAt (𝓡 3) x₀).source :=
      (hc'.continuousAt (hU'.mem_nhds h0')).eventually
        ((isOpen_extChartAt_source x₀).mem_nhds hsrc)
    exact h1.and h2
  have ht : Tendsto (fun v => extChartAt (𝓡 3) x₀ (f' v)) (𝓝 0)
      (𝓝 (extChartAt (𝓡 3) x₀ (f 0))) := by
    have := ((continuousOn_extChartAt (I := 𝓡 3) x₀).continuousAt
      ((isOpen_extChartAt_source x₀).mem_nhds hsrc)).comp (f := f')
      (hc'.continuousAt (hU'.mem_nhds h0'))
    simpa [ContinuousAt, he, Function.comp_def] using this
  have hT0 : T 0 = 0 := by
    simp only [hT₀, he]
    exact hk
  have hTc : ∀ᶠ v in 𝓝 (0 : E3), ContinuousAt T v := by
    filter_upwards [ht.eventually (hkc : ∀ᶠ w in 𝓝 (extChartAt (𝓡 3) x₀ (f 0)), ContinuousAt k w),
      hbig.eventually_nhds] with v hv hv'
    refine ContinuousAt.comp (g := k) (f := fun v => extChartAt (𝓡 3) x₀ (f' v)) hv ?_
    exact ((continuousOn_extChartAt (I := 𝓡 3) x₀).continuousAt
      ((isOpen_extChartAt_source x₀).mem_nhds hv'.self_of_nhds.2)).comp (f := f')
      (hc'.continuousAt (hU'.mem_nhds hv'.self_of_nhds.1))
  have hTW : ∀ᶠ v in 𝓝 (0 : E3), T v ∈ W := by
    have := hTc.self_of_nhds.eventually (hW.mem_nhds (by rw [hT0]; exact h0W))
    exact this
  have hfT : ∀ᶠ v in 𝓝 (0 : E3), f (T v) = f' v := by
    filter_upwards [ht.eventually (hGk : ∀ᶠ w in 𝓝 (extChartAt (𝓡 3) x₀ (f 0)), _), hbig, hTW]
      with v hv hv' hvW
    exact (extChartAt (𝓡 3) x₀).injOn hvW.2 hv'.2 hv
  -- the transition fixes the plane and keeps the two half spaces
  have hT : IsOrientationPreservingAt T 0 := by
    refine IsOrientationPreservingAt.of_segment_ne_zero (g := id)
      (isOrientationPreservingAt_of_hasFDerivAt_id (hasFDerivAt_id _)
        (Eventually.of_forall fun _ => continuousAt_id)) hTc ?_
    filter_upwards [hfT, hbig, hTW, heq, hU.mem_nhds h0] with v hv hv' hvW hpl hvU hne t ht' hz
    rw [id, id, sub_zero, hT0, sub_zero] at hz
    have hz2 : (1 - t) * v 2 + t * T v 2 = 0 := by simpa using congrFun (congrArg WithLp.ofLp hz) 2
    rcases lt_trichotomy (v 2) 0 with hlt | hzero | hgt
    · have hlt' : T v 2 < 0 := lt_of_not_ge fun hge => not_le.2 hlt
        ((hB' v hv'.1).1 (hv ▸ (hB _ hvW.1).2 hge))
      rcases ht'.1.lt_or_eq with ht0 | ht0
      · have h1 : t * T v 2 < 0 := mul_neg_of_pos_of_neg ht0 hlt'
        have h2 : (1 - t) * v 2 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht'.2]) hlt.le
        linarith
      · subst ht0
        linarith
    · have h1 : T v = v := hi hvW.1 hvU (hv.trans (hpl hzero))
      rw [h1] at hz
      exact hne (by simpa [← add_smul] using hz)
    · have hgt' : 0 < T v 2 := lt_of_not_ge fun hge => not_le.2 hgt
        ((hA' v hv'.1).1 (hv ▸ (hA _ hvW.1).2 hge))
      rcases ht'.1.lt_or_eq with ht0 | ht0
      · have h1 : 0 < t * T v 2 := mul_pos ht0 hgt'
        have h2 : 0 ≤ (1 - t) * v 2 := mul_nonneg (by linarith [ht'.2]) hgt.le
        linarith
      · subst ht0
        linarith
  obtain ⟨L, hL, hop⟩ := (show o.HasLocalSign f (T 0) s by rwa [hT0])
  exact (show o.HasLocalSign (f ∘ T) 0 s from ⟨L, hL, hop.comp hT⟩).congr hfT

variable [T2Space M]

/-- Space as the product of the plane and the line. -/
private def planeLine : E3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun v w => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      map_smul' := fun c v => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      invFun := fun z => !₂[z.1.re, z.1.im, z.2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => Prod.ext (Complex.ext (by simp) (by simp)) (by simp) }

private theorem planeLine_apply (v : E3) : planeLine v = (⟨v 0, v 1⟩, v 2) := rfl

omit [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The inverse of a chart times the line preserves orientation at the point of the chart. -/
private theorem preservesAt_chartLine {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (x₀ : S) {Q : E3 → S × ℝ}
    (hQ : Q = fun v => ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ⟨v 0, v 1⟩), v 2)) :
    MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) Q 0 ∧
      (Manifold.Orientation.euclidean 3).PreservesAt
        (oS.prod FloerAnalysis.Diag.lineOrientation) Q 0 := by
  subst hQ
  set Q : E3 → S × ℝ :=
    fun v => ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ⟨v 0, v 1⟩), v 2) with hQ₀
  have hz : Continuous fun v : E3 => chartAt ℂ x₀ x₀ + (planeLine v).1 :=
    continuous_const.add (continuous_fst.comp planeLine.continuous)
  have htgt : ∀ᶠ v : E3 in 𝓝 0, chartAt ℂ x₀ x₀ + (planeLine v).1 ∈ (chartAt ℂ x₀).target := by
    refine hz.continuousAt.eventually ((chartAt ℂ x₀).open_target.mem_nhds ?_)
    simp [(chartAt ℂ x₀).map_source (mem_chart_source ℂ x₀)]
  have hQ0 : Q 0 = (x₀, 0) := by
    have h : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := Complex.ext rfl rfl
    simp [hQ₀, h, (chartAt ℂ x₀).left_inv (mem_chart_source ℂ x₀)]
  have hd : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) Q 0 (planeLine : E3 →L[ℝ] ℂ × ℝ) := by
    refine ⟨(ContinuousAt.comp (g := (chartAt ℂ x₀).symm)
      (f := fun v : E3 => chartAt ℂ x₀ x₀ + (planeLine v).1)
      ((chartAt ℂ x₀).continuousAt_symm htgt.self_of_nhds) hz.continuousAt).prodMk
      (continuous_snd.comp planeLine.continuous).continuousAt, ?_⟩
    refine HasFDerivAt.hasFDerivWithinAt ?_
    have h3 : chartAt E3 (0 : E3) = OpenPartialHomeomorph.refl E3 := chartAt_self_eq
    have h4 : chartAt ℝ (0 : ℝ) = OpenPartialHomeomorph.refl ℝ := chartAt_self_eq
    refine HasFDerivAt.congr_of_eventuallyEq (f := fun v : E3 => (chartAt ℂ x₀ x₀, (0 : ℝ)) +
      planeLine v) ((planeLine : E3 →L[ℝ] ℂ × ℝ).hasFDerivAt.const_add _) ?_
    filter_upwards [htgt] with v hv
    rw [writtenInExtChartAt, hQ0]
    simp [hQ₀, planeLine_apply, h3, h4]
    exact (chartAt ℂ x₀).right_inv hv
  refine ⟨hd.mdifferentiableAt, planeLine.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    rfl
  · rw [FloerAnalysis.Diag.prod_orientation_eq hoS (oR := FloerAnalysis.Diag.lineOrientation)
      (fun _ => rfl)
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_self])]
    have heu : (Manifold.Orientation.euclidean 3).toFun (0 : E3) =
        _root_.Orientation.reindex ℝ E3 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := rfl
    rw [heu]
    refine Eq.trans (congrArg (_root_.Orientation.reindex ℝ (ℂ × ℝ) _)
      (congrArg (_root_.Orientation.map _ planeLine.toLinearEquiv)
        (Basis.orientation_reindex _ _).symm)) ?_
    refine Eq.trans (congrArg (_root_.Orientation.reindex ℝ (ℂ × ℝ) _)
      (Basis.orientation_map _ _).symm) ?_
    refine (Basis.orientation_reindex _ _).symm.trans ?_
    congr 1
    apply Basis.eq_of_apply_eq
    intro i
    obtain ⟨j, rfl⟩ := (finCongr (show finrank ℝ (ℂ × ℝ) = 3 by
      rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_self])).symm.surjective i
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    have hj : ∀ i : Fin 3, planeLine (EuclideanSpace.single i 1) =
        Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ) (finSumFinEquiv.symm i) := fun i => by
      fin_cases i <;> simp [planeLine_apply, e0, e1, e2] <;>
        exact Complex.ext (by simp) (by simp)
    erw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply,
      Basis.reindex_apply]
    erw [EuclideanSpace.basisFun_apply]
    exact (hj _).trans (congrArg _ (congrArg _ (Fin.ext rfl)))

omit [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The stages of an isotopy from the identity. -/
private theorem exists_stages {A : Set M} {e : M ≃ₜ M} (he : Canon.IsIsotopicToIdRel A e) :
    ∃ F : unitInterval → M ≃ₜ M,
      Continuous (fun p : unitInterval × M => F p.1 p.2) ∧ F 0 = 1 ∧ F 1 = e := by
  obtain ⟨F, hfst, hF0, hF1, -⟩ := he
  have hFs : ∀ s x, F (s, x) = (s, (F (s, x)).2) := fun s x => Prod.ext (hfst _) rfl
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by
    rw [← hfst (F.symm p), F.apply_symm_apply]
  refine ⟨fun s =>
    { toFun := fun x => (F (s, x)).2
      invFun := fun x => (F.symm (s, x)).2
      left_inv := fun x => by
        show (F.symm (s, (F (s, x)).2)).2 = x
        rw [← hFs, F.symm_apply_apply]
      right_inv := fun x => by
        show (F (s, (F.symm (s, x)).2)).2 = x
        rw [show (s, (F.symm (s, x)).2) = F.symm (s, x) from Prod.ext (hsymm (s, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_right s))
      continuous_invFun :=
        continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right s)) },
    continuous_snd.comp F.continuous, Homeomorph.ext fun x => congrArg Prod.snd (hF0 x),
    Homeomorph.ext fun x => congrArg Prod.snd (hF1 x)⟩

/-- **A diagram from a topological splitting.**  The surface of a pointed diagram is embedded as
the surface of a Heegaard splitting so that its circles and basepoints form a pointed Heegaard
diagram, and in a positive map of space at one point the horizontal plane is a chart of the
surface and the lower handlebody lies below.  Then the diagram is a diagram of the manifold. -/
theorem isDiagramOf_of_topological (o : Manifold.Orientation (𝓡 3) M)
    (D : FloerAnalysis.PointedDiagram) {θ : D.Surface → M} (hθ : IsEmbedding θ) {H₁ H₂ : Set M}
    (hr : range θ = H₁ ∩ H₂)
    (hD : Manifold3.IsPointedHeegaardDiagram D.genus D.k H₁ H₂
      (fun i => θ ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => θ ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (θ ∘ D.w))
    {x₀ : D.Surface} {f : E3 → M} {U : Set E3} (hU : IsOpen U) (h0 : (0 : E3) ∈ U)
    (hfc : ContinuousOn f U) (hfi : InjOn f U) (hsign : o.HasLocalSign f 0 1)
    (hf₁ : ∀ v ∈ U, f v ∈ H₁ ↔ v 2 ≤ 0) (hf₂ : ∀ v ∈ U, f v ∈ H₂ ↔ 0 ≤ v 2)
    (hplane : ∀ᶠ v : E3 in 𝓝 0, v 2 = 0 →
      f v = θ ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ⟨v 0, v 1⟩))) :
    D.IsDiagramOf o := by
  let S := D.Surface
  have hT2 : T2Space S := hθ.t2Space
  have hcomp : CompactSpace S := ⟨by
    rw [hθ.isCompact_iff, image_univ, hr]
    exact hD.isHeegaardSplitting.isCompact_fst.inter_right hD.isHeegaardSplitting.isClosed_snd⟩
  have hconn : ConnectedSpace S := by
    have h := hD.isHeegaardSplitting.isConnected_inter
    rw [← hr, ← image_univ] at h
    exact connectedSpace_iff_univ.2
      ⟨h.nonempty.of_image, hθ.toIsInducing.isPreconnected_image.1 h.isPreconnected⟩
  -- the surface with charts in the real plane
  let L : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv 𝓘(ℝ, ℂ) S L
  have hιb : Bijective ι := ⟨hιe.injective, fun p => by
    have h : p ∈ range ι := by
      rw [hιr, ModelWithCorners.interior_eq_univ]
      exact mem_univ p
    exact h⟩
  let Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X := (hι.diffeomorphOfBijective hιb).symm
  have : CompactSpace X := Φ.toHomeomorph.compactSpace
  -- the bicollar, made smooth
  obtain ⟨u, hu, hu0, hu₁, hu₂⟩ :=
    StableMappingClass.BirmanCraggs.exists_bicollar hD.isHeegaardSplitting
  let θH : S ≃ₜ ↥(H₁ ∩ H₂) := hθ.toHomeomorph.trans (Homeomorph.setCongr hr)
  let c : X × ℝ → M := fun z => u (θH (Φ.symm z.1), z.2)
  have hcoe : IsOpenEmbedding c := hu.comp
    ((Φ.symm.toHomeomorph.trans θH).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  obtain ⟨e, he, hreg⟩ := DefectTQFT.RTDefect.exists_smoothing_bicollar c hcoe isClosed_empty
    fun _ h => h.elim
  obtain ⟨q, hq, hqi, hq0, hqb, hqs⟩ :=
    Bridge.exists_squash (show (0 : ℝ) < 1 / 2 by norm_num)
  let C : X × ℝ → M := fun z => e (c (z.1, q z.2))
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C := by
    rintro ⟨x, t⟩
    have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (Prod.map id q : X × ℝ → X × ℝ) (x, t) :=
      ((Diffeomorph.refl (𝓡 2) X ∞).isLocalDiffeomorph x).prodMap (hq t)
    exact h1.comp (K := 𝓡 3) (P := M) (g := e ∘ c) (hreg x (q t) (abs_le.1 (hqb t).le))
  have hCi : Injective C := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hcoe.injective (e.injective h))
    exact Prod.ext h₁ (hqi h₂)
  have hq₂ : ∀ t, 0 ≤ q t ↔ 0 ≤ t := fun t => by
    constructor
    · intro h
      by_contra hlt
      rcases ((hqs t).2 (not_le.1 hlt).le).lt_or_eq with h' | h'
      · exact absurd h (not_le.2 h')
      · exact absurd (hqi (h'.trans hq0.symm)) (not_le.1 hlt).ne
    · intro h
      rcases h.lt_or_eq with h' | rfl
      · exact (not_le.1 fun hle => absurd ((hqs t).1 hle) (not_le.2 h')).le
      · exact hq0.ge
  have hm₁ : ∀ p t, C (p, t) ∈ e '' H₁ ↔ t ≤ 0 := fun p t =>
    (e.injective.mem_set_image).trans ((hu₁ _ _).trans (hqs t))
  have hm₂ : ∀ p t, C (p, t) ∈ e '' H₂ ↔ 0 ≤ t := fun p t =>
    (e.injective.mem_set_image).trans ((hu₂ _ _).trans (hq₂ t))
  have hlevel : ∀ p, C (Φ p, 0) = e (θ p) := fun p => by
    show e (u (θH (Φ.symm (Φ p)), q 0)) = e (θ p)
    rw [hq0, hu0, Φ.symm_apply_apply]
    rfl
  -- the sign of the smooth collar
  obtain ⟨oS, hoS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  let CS : S × ℝ → M := C ∘ Prod.map Φ id
  have hCS : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ CS :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC
  have hd : ∀ z, Bijective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) CS z) := fun z => by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hCS z) (by simp)]
    exact ((hCS z).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) 1 CS := hCS.contMDiff.of_le (by simp)
  have hpos : (oS.prod FloerAnalysis.Diag.lineOrientation).Preserves o CS := by
    rcases Manifold.Orientation.eq_or_eq_neg (o.comap CS hcs hd)
        (oS.prod FloerAnalysis.Diag.lineOrientation) with hor | hor
    · exact hor ▸ Manifold.Orientation.preserves_comap o CS hcs hd
    exfalso
    have hneg : (oS.prod FloerAnalysis.Diag.lineOrientation).Preserves (-o) CS := by
      refine Manifold.Orientation.preserves_neg_neg_iff.1 ?_
      rw [Manifold.Orientation.neg_neg, ← hor]
      exact Manifold.Orientation.preserves_comap o CS hcs hd
    -- the collar in the chart at the point
    let σ : E3 → S := fun v => (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ⟨v 0, v 1⟩)
    let Q : E3 → S × ℝ := fun v => (σ v, v 2)
    obtain ⟨hQd, hQp⟩ := preservesAt_chartLine hoS x₀ (Q := Q) rfl
    let f₀ : E3 → M := fun v => u (θH (σ v), q (v 2))
    have hgeq : CS ∘ Q = e ∘ f₀ := funext fun v => by
      show e (u (θH (Φ.symm (Φ (σ v))), q (v 2))) = _
      rw [Φ.symm_apply_apply]
      rfl
    set V : Set E3 := {v | chartAt ℂ x₀ x₀ + (planeLine v).1 ∈ (chartAt ℂ x₀).target} with hV₀
    have hz : Continuous fun v : E3 => chartAt ℂ x₀ x₀ + (planeLine v).1 :=
      continuous_const.add (continuous_fst.comp planeLine.continuous)
    have hV : IsOpen V := (chartAt ℂ x₀).open_target.preimage hz
    have h0V : (0 : E3) ∈ V := by
      simp [hV₀, (chartAt ℂ x₀).map_source (mem_chart_source ℂ x₀)]
    have hσc : ContinuousOn σ V :=
      (chartAt ℂ x₀).continuousOn_symm.comp hz.continuousOn fun v hv => hv
    have hv2 : Continuous fun v : E3 => v 2 := continuous_snd.comp planeLine.continuous
    have hf₀c : ContinuousOn f₀ V := hu.continuous.comp_continuousOn
      ((θH.continuous.comp_continuousOn hσc).prodMk (hq.contMDiff.continuous.comp hv2).continuousOn)
    have hf₀i : InjOn f₀ V := fun v hv w hw heq => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu.injective heq)
      have h₃ := (chartAt ℂ x₀).symm.injOn hv hw (θH.injective h₁)
      exact planeLine.injective (Prod.ext (add_left_cancel h₃) (hqi h₂))
    have hs₀ : o.HasLocalSign f₀ 0 1 := by
      refine hasLocalSign_of_eq_on_plane hU h0 hfc hfi hV h0V hf₀c hf₁ hf₂
        (fun v _ => (hu₁ _ _).trans (hqs _)) (fun v _ => (hu₂ _ _).trans (hq₂ _)) ?_ hsign
      filter_upwards [hplane] with v hv h2
      rw [hv h2]
      show u (θH (σ v), q (v 2)) = _
      rw [h2, hq0, hu0]
      rfl
    obtain ⟨F, hF, hF0, hF1⟩ := exists_stages he
    have hpres : o.HomeomorphPreserves o e := hF1 ▸
      Surface.homeomorphPreserves_of_isotopy hF hF0
        (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
    have hs₁ : o.HasLocalSign (CS ∘ Q) 0 1 := by
      rw [hgeq]
      exact hs₀.comp_homeomorphPreserves (hf₀c.continuousAt (hV.mem_nhds h0V))
        BoundarylessManifold.isInteriorPoint hpres
    have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) (CS ∘ Q) 0 :=
      (hCS.mdifferentiable (by simp) _).comp 0 hQd
    have hgc : ∀ᶠ v in 𝓝 (0 : E3), ContinuousAt (CS ∘ Q) v := by
      filter_upwards [hV.mem_nhds h0V] with v hv
      rw [hgeq]
      exact e.continuous.continuousAt.comp (hf₀c.continuousAt (hV.mem_nhds hv))
    have hsn : (-o).HasLocalSign (CS ∘ Q) 0 1 := by
      have hid : (Manifold.Orientation.euclidean 3).HasLocalSign (id : E3 → E3) 0 1 :=
        Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ E3) 0 (by simp)
      refine hid.comp_differentiable (φ := CS ∘ Q) continuousAt_id
        BoundarylessManifold.isInteriorPoint hgd ?_ ((hneg _).comp hQp
          (hCS.mdifferentiable (by simp) _) hQd)
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, Function.comp_id]
      have hsrc : (CS ∘ Q) 0 ∈ (extChartAt (𝓡 3) ((CS ∘ Q) 0)).source := mem_extChartAt_source _
      filter_upwards [hgc, hgc.self_of_nhds.eventually
        ((isOpen_extChartAt_source _).mem_nhds hsrc)] with v hv hv'
      exact ((continuousOn_extChartAt _).continuousAt
        ((isOpen_extChartAt_source _).mem_nhds hv')).comp hv
    have hs₂ : o.HasLocalSign (CS ∘ Q) 0 (-1) := by
      simpa [Manifold.Orientation.neg_neg] using hsn.neg
    have hgc' : ContinuousOn (CS ∘ Q) V := by
      rw [hgeq]; exact e.continuous.comp_continuousOn hf₀c
    have hgi : InjOn (CS ∘ Q) V := by
      rw [hgeq]; exact fun v hv w hw h => hf₀i hv hw (e.injective h)
    exact absurd (hs₁.unique hV hgc' hgi h0V hs₂) (by norm_num)
  -- the smooth diagram
  let oX : Manifold.Orientation (𝓡 2) X := oS.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
    fun x => by
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hΦs : oX.Preserves oS Φ.symm := Manifold.Orientation.preserves_comap _ _ _ _
  have hΦ : oS.Preserves oX Φ :=
    Manifold.Orientation.Preserves.diffeomorph_symm (f := Φ.symm) hΦs
  have hCX : (oX.prod FloerAnalysis.Diag.lineOrientation).Preserves o C := fun z => by
    have h1 : (oX.prod FloerAnalysis.Diag.lineOrientation).PreservesAt
        (oS.prod FloerAnalysis.Diag.lineOrientation) (Prod.map Φ.symm id) z :=
      (hΦs z.1).prodMap (Manifold.Orientation.preservesAt_id _ z.2)
        (Φ.symm.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
    refine (Manifold.Orientation.PreservesAt.comp (hpos _) h1
      (hCS.mdifferentiable (by simp) _)
      ((Φ.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) z)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    obtain ⟨y₁, y₂⟩ := y
    show C (Φ (Φ.symm y₁), y₂) = C (y₁, y₂)
    rw [Φ.apply_symm_apply]
  let a : Fin (D.genus + D.k - 1) → Circle → X :=
    fun i => Φ ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)
  let b : Fin (D.genus + D.k - 1) → Circle → X :=
    fun i => Φ ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)
  have hlev : ∀ γ : Circle → S, FloerAnalysis.Diag.level C ∘ Φ ∘ γ = e ∘ θ ∘ γ := fun γ =>
    funext fun t => hlevel (γ t)
  have hlevw : FloerAnalysis.Diag.level C ∘ Φ ∘ D.w = e ∘ θ ∘ D.w :=
    funext fun t => hlevel (D.w t)
  have hpt := hD.map_homeomorph e
  simp only [← comp_assoc] at hlev hlevw
  have h : FloerAnalysis.Diag.IsSmoothDiagram o D.genus D.k oX C (e '' H₁) (e '' H₂) a b
      (Φ ∘ D.w) :=
    { isOfType := Surface.IsOfType.of_homeomorph D.isOfType Φ.toHomeomorph
      isLocalDiffeomorph := hC
      injective := hCi
      preserves := hCX
      mem_fst_iff := hm₁
      mem_snd_iff := hm₂
      range_eq := by
        rw [← image_inter e.injective, ← hr, ← range_comp, ← Φ.surjective.range_comp]
        exact congrArg range (funext hlevel)
      lower_isSmoothEmbedding := fun i =>
        FloerAnalysis.Surgery.isSmoothEmbedding_symm_comp Φ (D.lower_isSmoothEmbedding _)
      upper_isSmoothEmbedding := fun i =>
        FloerAnalysis.Surgery.isSmoothEmbedding_symm_comp Φ (D.upper_isSmoothEmbedding _)
      exists_chart := fun i j s t hst => by
        refine FloerAnalysis.Surgery.exists_axesChart_of_velocity Φ
          (FloerAnalysis.Surgery.isSmoothEmbedding_symm_comp Φ (D.lower_isSmoothEmbedding _))
          (FloerAnalysis.Surgery.isSmoothEmbedding_symm_comp Φ (D.upper_isSmoothEmbedding _))
          hst ?_
        have := D.transverse (Fin.cast D.genus_add_k_sub_one i) (Fin.cast D.genus_add_k_sub_one j)
          s t (Φ.injective hst)
        have hs : ∀ γ : Circle → S, Φ.symm ∘ Φ ∘ γ = γ := fun γ =>
          funext fun x => Φ.symm_apply_apply (γ x)
        simpa only [a, b, hs] using this
      isPointed := by
        simpa only [a, b, ← comp_assoc, hlev, hlevw] using hpt }
  refine ⟨e '' H₁, e '' H₂, FloerAnalysis.Diag.level
    (FloerAnalysis.Diag.IsSmoothDiagram.pullCollar Φ C), ?_⟩
  have h' := h.isComplexHeegaardDiagram hoS hΦ
  exact h'

end BorderedFloer.Gluing

end
