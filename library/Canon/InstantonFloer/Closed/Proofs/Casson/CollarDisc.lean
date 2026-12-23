/-
A positive disc on a collared Heegaard surface with a basis in the sense of the boundary.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingBoundary
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# A disc on a collared surface

An oriented disc of a collared Heegaard surface, read along the collar, is a side chart. So a
basis with the sense of a boundary moves to the complement of the centre of a positive smooth
disc away from any given point of the surface, and there the word of the surface runs clockwise
about the disc.

## Main results

* `FarTopology.InstantonClosed.Casson.isSideChart_collarDisc`
* `FarTopology.InstantonClosed.Casson.exists_puncturedBasis_disc`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

open Canon (planeLineSplit standardOrientation)
open Canon.CassonHeegaard (IsSideChart)
open Canon.SurfaceWord (orientableWord)
open FundamentalGroup (RepresentsLoop fundamentalGroupMulEquivOfPath)

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 3) M} {U V : Set M}
  {oS : Canon.ManifoldOrientation (𝓡 2) S} {collar : S × ℝ → M}

/-- An oriented disc of the surface, read along the collar, is a side chart. -/
theorem isSideChart_collarDisc
    (hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar) (hinj : Injective collar)
    (hor : ∀ z, Canon.PreservesOrientation
      (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar z).toLinearMap
      (Canon.prodOrientation (oS.orient z.1) Canon.realOrientation) (o.toOther.orient (collar z)))
    (hl : ∀ p t, collar (p, t) ∈ U ↔ t ≤ 0) (hr : ∀ p t, collar (p, t) ∈ V ↔ 0 ≤ t)
    {disc : EuclideanSpace ℝ (Fin 2) → S} (hd : Canon.IsOrientedDisc oS disc) :
    IsSideChart o.toOther U V
      fun v => collar (disc (planeLineSplit v).1, (planeLineSplit v).2) := by
  have hopen : IsOpenEmbedding collar :=
    .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj hloc.isOpenMap
  have hP : IsOpenEmbedding fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (disc p.1, p.2) :=
    hd.isOpenEmbedding.prodMap IsOpenEmbedding.id
  let P₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp
      (planeLineSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)
  let P₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (planeLineSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)
  have hdd : ∀ w, MDifferentiableAt (𝓡 2) (𝓡 2) disc w :=
    fun w => hd.isLocalDiffeomorph.mdifferentiable (by simp) w
  have hD : ∀ v, HasMFDerivAt (𝓡 3) (𝓡 3) (collar ∘ fun w => (disc (P₁ w), P₂ w)) v
      ((Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar (disc (P₁ v), P₂ v)).comp
        (((Canon.differential (𝓡 2) (𝓡 2) disc (P₁ v)).comp P₁).prod P₂)) := fun v =>
    (hloc.mdifferentiable (by simp) _).hasMFDerivAt.comp v
      (((hdd _).hasMFDerivAt.comp v P₁.hasFDerivAt.hasMFDerivAt).prodMk
        P₂.hasFDerivAt.hasMFDerivAt)
  refine ⟨(hopen.comp hP).comp planeLineSplit.toHomeomorph.isOpenEmbedding,
    Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (f := collar ∘ fun w => (disc (P₁ w), P₂ w)) (fun v => (hD v).mdifferentiableAt) ?_, ?_, ?_⟩
  · intro v
    rw [show Canon.differential (𝓡 3) (𝓡 3) (collar ∘ fun w => (disc (P₁ w), P₂ w)) v = _ from
      (hD v).mfderiv]
    exact (Canon.preservesOrientation_planeLineSplit.comp
      (Canon.PreservesOrientation.prodMap (hd.preservesOrientationAt (P₁ v))
        (Canon.preservesOrientation_id _))).comp
      (hor (disc (P₁ v), P₂ v))
  · ext v
    simp [hl]
  · ext v
    simp [hr]

variable (oS) in
/-- A positive disc whose closed unit disc misses a given point. -/
theorem exists_isOrientedDisc_notMem [T2Space S] (p : S) :
    ∃ disc, Canon.IsOrientedDisc oS disc ∧ p ∉ disc '' Metric.closedBall 0 1 := by
  obtain ⟨i, hi, hi0⟩ := Canon.exists_isOrientedDisc oS
    (x := p) BoundarylessManifold.isInteriorPoint
  obtain ⟨j, hj, hj0⟩ := Canon.exists_isOrientedDisc oS
    (x := i (EuclideanSpace.single 0 1)) BoundarylessManifold.isInteriorPoint
  have hne : j 0 ≠ p := fun h => by
    have := hi.isOpenEmbedding.injective ((hj0.symm.trans h).trans hi0.symm)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) this
  obtain ⟨r, hr, hmiss⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hj.isOpenEmbedding.continuous.tendsto 0).eventually (isOpen_compl_singleton.mem_nhds hne))
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  refine ⟨j ∘ A.toDiffeomorph, hj.comp_diffeomorph A.toDiffeomorph fun v => ?_, ?_⟩
  · have hd : Canon.differential (𝓡 2) (𝓡 2) A.toDiffeomorph v =
        (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      Canon.PuncturedSum.differential_linear
        (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v
    rw [hd]
    refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
    have : (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap =
        r • LinearMap.id := by
      ext x; simp [A, ContinuousLinearEquiv.smulLeft]
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    positivity
  · rintro ⟨w, hw, hwp⟩
    refine hmiss (?_ : A w ∈ Metric.closedBall 0 r) hwp
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [show A w = r • w from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg w]

variable [T2Space M] [ConnectedSpace M] [T2Space S]

/-- **A disc with a basis in the sense of the boundary.**  A basis with the sense of a boundary
moves to the complement of the centre of a positive disc away from a given point of the surface,
where the word of the surface runs clockwise about the disc. -/
theorem exists_puncturedBasis_disc {g : ℕ} (hs : Canon.IsHeegaardSplitting g U V)
    (hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar) (hinj : Injective collar)
    (hor : ∀ z, Canon.PreservesOrientation
      (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar z).toLinearMap
      (Canon.prodOrientation (oS.orient z.1) Canon.realOrientation) (o.toOther.orient (collar z)))
    (hl : ∀ p t, collar (p, t) ∈ U ↔ t ≤ 0) (hr : ∀ p t, collar (p, t) ∈ V ↔ 0 ≤ t)
    (e : S ≃ₜ ↥(U ∩ V)) (he : ∀ p, (e p : M) = collar (p, 0)) {z : ↥(U ∩ V)}
    {x : Fin g × Fin 2 → FundamentalGroup ↥(U ∩ V) z} (hb : Bridge.HasBoundaryBasis o U V x)
    (p : S) :
    ∃ (disc : EuclideanSpace ℝ (Fin 2) → S) (_ : Canon.IsOrientedDisc oS disc)
      (hp : p ∉ disc '' Metric.closedBall 0 1)
      (θ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ({disc 0}ᶜ : Set S)
        ⟨p, fun h => hp ⟨0, Metric.mem_closedBall_self zero_le_one,
          (mem_singleton_iff.1 h).symm⟩⟩) (c : Path z (e p)),
      (∀ j, FundamentalGroup.map (e : C(S, ↥(U ∩ V))) p (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(({disc 0}ᶜ : Set S), S)) _
          (θ (FreeGroup.of j))) = fundamentalGroupMulEquivOfPath c (x j)) ∧
      ∀ ℓ : C(Circle, ({disc 0}ᶜ : Set S)),
        (∀ w : Circle, (ℓ w : S) = disc !₂[(w : ℂ).re, -(w : ℂ).im]) →
          RepresentsLoop (θ (orientableWord g)) ℓ := by
  obtain ⟨φ, h, x₁, θ, c, hR, hgen⟩ := hb
  obtain ⟨disc, hd, hp⟩ := exists_isOrientedDisc_notMem oS p
  have h' := isSideChart_collarDisc hloc hinj hor hl hr hd
  have hplane : ∀ w : ℂ, Bridge.boundaryPlane h' w = e (disc !₂[w.re, -w.im]) := fun w => by
    apply Subtype.ext
    rw [Bridge.coe_boundaryPlane, he]
    show collar (disc _, _) = _
    congr 3
  have hy : Bridge.boundaryPlane h' 0 = e (disc 0) := by
    rw [hplane]
    congr 2
    ext i; fin_cases i <;> simp
  obtain ⟨x₂, E, τ, hE, -, hEb⟩ := Bridge.exists_slide hs h h' (y := Bridge.boundaryPlane h 0)
    (y' := Bridge.boundaryPlane h' 0) (by simp [Bridge.boundaryPlane])
    (by simp [Bridge.boundaryPlane]) rfl rfl x₁
  have := (Bridge.pathConnectedSpace_compl hs o (Bridge.boundaryPlane h' 0)).1
  let k : ({Bridge.boundaryPlane h' 0}ᶜ : Set ↥(U ∩ V)) ≃ₜ ({disc 0}ᶜ : Set S) :=
    e.symm.subtype fun w => by
      simp only [mem_compl_iff, mem_singleton_iff, hy]
      exact not_congr ⟨fun hw => by rw [hw, e.symm_apply_apply],
        fun hw => by rw [← hw, e.apply_symm_apply]⟩
  have hp0 : p ∈ ({disc 0}ᶜ : Set S) := fun h =>
    hp ⟨0, Metric.mem_closedBall_self zero_le_one, (mem_singleton_iff.1 h).symm⟩
  let q : Path x₂ (k.symm ⟨p, hp0⟩) := PathConnectedSpace.somePath _ _
  let kc : C(({disc 0}ᶜ : Set S), ({Bridge.boundaryPlane h' 0}ᶜ : Set ↥(U ∩ V))) := k.symm
  have hkc : Bijective (FundamentalGroup.map kc ⟨p, hp0⟩) :=
    Canon.fundamentalGroup_map_bijective_of_homeomorph k.symm ⟨p, hp0⟩
  let K := MulEquiv.ofBijective _ hkc
  set val : C(({Bridge.boundaryPlane h' 0}ᶜ : Set ↥(U ∩ V)), ↥(U ∩ V)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let θ₁ := (θ.trans E).trans (fundamentalGroupMulEquivOfPath q)
  let θ₂ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ({disc 0}ᶜ : Set S) ⟨p, hp0⟩ :=
    θ₁.trans K.symm
  have hK : ∀ u, FundamentalGroup.map kc ⟨p, hp0⟩ (θ₂ u) = θ₁ u := fun u =>
    K.apply_symm_apply _
  refine ⟨disc, hd, hp, θ₂, (c.trans τ).trans (q.map val.continuous), fun j => ?_, fun ℓ hℓ => ?_⟩
  · refine (Canon.fundamentalGroup_map_comp _ _ _).symm.trans
      ((Canon.fundamentalGroup_map_comp val kc (θ₂ (FreeGroup.of j))).trans ?_)
    rw [hK]
    show FundamentalGroup.map val _
      (fundamentalGroupMulEquivOfPath q (E (θ (FreeGroup.of j)))) = _
    rw [Canon.map_equivOfPath, hE, hgen]
    exact ((Canon.equivOfPath_trans _ _ _).trans
      (congrArg _ (Canon.equivOfPath_trans _ _ _))).symm
  · have := Bridge.representsLoop_map_iff_of_bijective kc
      hkc (γ := ℓ)
      (u := θ₂ (orientableWord g))
      ((k.surjective.pathConnectedSpace k.continuous).joined _ _)
    rw [← this, hK]
    have hℓ' : kc.comp ℓ =
        Bridge.planeCircle (Bridge.isOpenEmbedding_boundaryPlane h') rfl :=
      ContinuousMap.ext fun w => Subtype.ext ((congrArg e (hℓ w)).trans (hplane _).symm)
    rw [hℓ']
    exact (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 (hEb _ hR)

end FarTopology.InstantonClosed.Casson

end
