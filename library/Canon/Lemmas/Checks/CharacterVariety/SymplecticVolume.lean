/-
The Liouville measure of the classes of representations is the symplectic volume.
-/
import Canon.Lemmas.Checks.CharacterVariety.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Liouville measure is the symplectic volume, in both directions

The source takes the Liouville measure `σ ^ m / m!` of the symplectic form `σ` on the manifold of
classes of representations.  `Goldman.IsLiouvilleMeasure` describes a measure by the determinants of
the pairing on smooth families.  The measures described are exactly those with density
`|σ ^ m / m!|` in the charts of the manifold of classes.

## Main results

* `Checks.LiouvilleMeasure.isLiouvilleMeasure_iff_symplecticVolume`
-/

open CharacterVariety (HomConj)
open Checks.TwoFormPower Filter Goldman MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks.LiouvilleMeasure

/-- The top power of a 2-form pulled back along a linear map. -/
theorem abs_wedgePow_comp {m : ℕ} (Ω : EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m))) :
    |(Ω.compContinuousLinearMap L).toAlternatingMap.wedgePow m stdVec / m.factorial| =
      |L.det| * |Ω.toAlternatingMap.wedgePow m stdVec / m.factorial| := by
  rw [← abs_mul, ← sq_eq_sq_iff_abs_eq_abs, mul_pow, sq_wedgePow, sq_wedgePow]
  have e0 (v w x : EuclideanSpace ℝ (Fin (2 * m))) : Function.update ![v, w] 0 x = ![x, w] := by
    ext1 i; fin_cases i <;> rfl
  have e1 (v w x : EuclideanSpace ℝ (Fin (2 * m))) : Function.update ![v, w] 1 x = ![v, x] := by
    ext1 i; fin_cases i <;> rfl
  let b := (EuclideanSpace.basisFun (Fin (2 * m)) ℝ).toBasis
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin (2 * m))) := LinearMap.mk₂ ℝ
    (fun v w => Ω ![v, w]) (fun v v' w => by simpa only [e0] using Ω.map_update_add ![v, w] 0 v v')
    (fun r v w => by simpa only [e0] using Ω.map_update_smul ![v, w] 0 r v)
    (fun v w w' => by simpa only [e1] using Ω.map_update_add ![v, w] 1 w w')
    (fun r v w => by simpa only [e1] using Ω.map_update_smul ![v, w] 1 r w)
  have h := congrArg Matrix.det (LinearMap.toMatrix₂_compl₁₂ b b b b B L.toLinearMap L.toLinearMap)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    mul_right_comm, ← sq] at h
  refine Eq.trans (congrArg Matrix.det ?_) (h.trans (congrArg (_ * Matrix.det ·) ?_)) <;> ext i j
  · rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
    refine (congrArg Ω (funext fun k => ?_)).trans (congrArg₂ (fun v w => Ω ![L v, L w])
      (show stdVec i = b i by simp [b]) (show stdVec j = b j by simp [b]))
    fin_cases k <;> rfl
  · rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
    exact congrArg₂ (fun v w => Ω ![v, w]) (by simp [b]) (by simp [b])

/-- The density of the pairing depends on the family near the parameter only. -/
theorem pairingDensity_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {π : Type} [Group π]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {c : π × π →₀ ℤ} {n : ℕ}
    {ρ ρ' : EuclideanSpace ℝ (Fin n) → (π →* G)} {x : EuclideanSpace ℝ (Fin n)}
    (h : ρ =ᶠ[𝓝 x] ρ') : pairingDensity I B c ρ x = pairingDensity I B c ρ' x := by
  have h1 (v : EuclideanSpace ℝ (Fin n)) :
      velocity I (fun t : ℝ => ρ (x + t • v)) = velocity I fun t : ℝ => ρ' (x + t • v) := by
    have h2 : (fun t : ℝ => ρ (x + t • v)) =ᶠ[𝓝 0] fun t => ρ' (x + t • v) := by
      have h3 : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        have h4 : Continuous fun t : ℝ => x + t • v := by fun_prop
        simpa using h4.tendsto 0
      exact h3.eventually h
    funext γ
    have h5 : (fun t : ℝ => ρ (x + t • v) γ * (ρ (x + (0 : ℝ) • v) γ)⁻¹) =ᶠ[𝓝 0]
        fun t => ρ' (x + t • v) γ * (ρ' (x + (0 : ℝ) • v) γ)⁻¹ := by
      have h6 : ρ (x + (0 : ℝ) • v) = ρ' (x + (0 : ℝ) • v) := h2.self_of_nhds
      filter_upwards [h2] with t ht
      rw [ht, h6]
    exact DFunLike.congr_fun h5.mfderiv_eq (1 : ℝ)
  simp only [pairingDensity, h1, h.self_of_nhds]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {U : Set (π →* G)} {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M] [T2Space M]
  {p : U → M}

/-- The map from the manifold of classes to the space of all classes. -/
theorem exists_classMap (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p) :
    ∃ q : M → HomConj π G, ∀ φ, q (p φ) = HomConj.mk φ.1 :=
  ⟨fun x => HomConj.mk (Function.surjInv hp.surjective x).1, fun φ => Eq.symm <|
    Quotient.sound <| by
      obtain ⟨k, hk⟩ := (hp.eq_iff φ _).1 (Function.surjInv_eq hp.surjective (p φ)).symm
      exact ⟨k, hk.symm⟩⟩

/-- **The manifold of classes is open in the space of all classes.** -/
theorem isOpenEmbedding_of_isSmoothQuotient (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p)
    {q : M → HomConj π G} (hq : ∀ φ, q (p φ) = HomConj.mk φ.1) :
    @Topology.IsOpenEmbedding _ _ _ (homConjTopology π G) q := by
  let _ := homTopology π G
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  have h1 (φ ψ : π →* G) : HomConj.mk φ = HomConj.mk ψ ↔
      ∃ k : G, ψ = (MulAut.conj k).toMonoidHom.comp φ := Quotient.eq
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun y => ?_)
    (fun y y' h => ?_) fun O hO => ?_
  · obtain ⟨ρ, hρ⟩ := exists_chartSection hp y
    have h2 : ContinuousAt (fun z => (ρ z).1) (extChartAt (𝓡 (2 * m)) y y) :=
      (Topology.IsInducing.induced _).continuousAt_iff.2 (continuousAt_pi.2 fun γ =>
        (hρ.self_of_nhds.1 γ).continuousAt)
    have h3 : ContinuousAt (fun x => HomConj.mk (ρ (extChartAt (𝓡 (2 * m)) y x)).1) y :=
      ContinuousAt.comp (g := HomConj.mk) continuous_coinduced_rng.continuousAt
        (ContinuousAt.comp (g := fun z => (ρ z).1) h2 (continuousAt_extChartAt y))
    refine h3.congr ?_
    filter_upwards [(continuousAt_extChartAt (I := 𝓡 (2 * m)) y).eventually hρ,
      extChartAt_source_mem_nhds (I := 𝓡 (2 * m)) y] with x hx hxs
    rw [← hq, hx.2, (extChartAt _ y).left_inv hxs]
  · obtain ⟨φ, rfl⟩ := hp.surjective y
    obtain ⟨φ', rfl⟩ := hp.surjective y'
    obtain ⟨k, hk⟩ := (h1 _ _).1 ((hq φ).symm.trans (h.trans (hq φ')))
    exact (hp.eq_iff _ _).2 ⟨k, hk.symm⟩
  · refine isOpen_coinduced.2 ?_
    convert hp.isOpen.isOpenMap_subtype_val _ (hO.preimage hp.continuous_proj) using 1
    ext ψ
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨φ, rfl⟩ := hp.surjective y
      obtain ⟨k, rfl⟩ := (h1 _ _).1 ((hq φ).symm.trans h)
      exact ⟨⟨_, hp.conj_mem k _ φ.2⟩, Set.mem_preimage.2 <| by
        rwa [← (hp.eq_iff φ _).2 ⟨k, rfl⟩], rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨p φ, hφ, hq φ⟩

variable [FiniteDimensional ℝ E] {g : ℕ} (e : π ≃* SurfaceGroup g)
  (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {c : π × π →₀ ℤ}
  {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hσ : ∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → U) (y : EuclideanSpace ℝ (Fin (2 * m))),
    (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
      ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
      σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
        mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
        cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
          (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1))

include hp e hσ in
/-- The density of the pairing in a family, by a chart of the manifold of classes. -/
theorem pairingDensity_eq_det_mul {ρ : EuclideanSpace ℝ (Fin (2 * m)) → U}
    {y : EuclideanSpace ℝ (Fin (2 * m))}
    (hρ : ∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) {x : M}
    (hx : p (ρ y) ∈ (extChartAt (𝓡 (2 * m)) x).source) :
    DifferentiableAt ℝ (fun z => extChartAt (𝓡 (2 * m)) x (p (ρ z))) y ∧
    pairingDensity 𝓘(ℝ, E) B c (fun z => (ρ z).1) y =
      |(fderiv ℝ (fun z => extChartAt (𝓡 (2 * m)) x (p (ρ z))) y).det| *
        |(Manifold.chartTwoForm (𝓡 (2 * m)) σ x
          (extChartAt (𝓡 (2 * m)) x (p (ρ y)))).toAlternatingMap.wedgePow m stdVec /
            m.factorial| := by
  obtain ⟨n, V, ψ, z, hψ, hz⟩ := hp.exists_parametrization_through (ρ y)
  have hf : ContMDiffAt (𝓡 (2 * m)) (𝓡 (2 * m)) ∞ (fun z => p (ρ z)) y :=
    (hp.mfderiv_proj_eq e hψ hρ z hz.symm).1
  set κ := extChartAt (𝓡 (2 * m)) x with hκ
  have hκf : ContMDiffAt (𝓡 (2 * m)) (𝓡 (2 * m)) ∞ (fun z => κ (p (ρ z))) y :=
    (contMDiffAt_extChartAt' (by rwa [hκ, extChartAt_source] at hx)).comp y hf
  refine ⟨hκf.contDiffAt.differentiableAt (by simp), ?_⟩
  rw [← abs_wedgePow_comp]
  refine pairingDensity_eq_abs_wedgePow 𝓘(ℝ, E) B c (fun y => (ρ y).1) y fun i j => ?_
  refine Eq.trans ?_ (hσ ρ y hρ (stdVec i) (stdVec j))
  let F : M → EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ := fun q => σ q
  have hs : MDifferentiableAt (𝓡 (2 * m)) (𝓡 (2 * m)) κ.symm (κ (p (ρ y))) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (κ.map_source hx))).mdifferentiableAt (by simp)
  have h1 (v : EuclideanSpace ℝ (Fin (2 * m))) :
      @id (EuclideanSpace ℝ (Fin (2 * m))) (mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) κ.symm (κ (p (ρ y)))
        (fderiv ℝ (fun z => κ (p (ρ z))) y v)) =
      mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v := by
    have h2 : (fun z => p (ρ z)) =ᶠ[𝓝 y] fun z => κ.symm (κ (p (ρ z))) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source x).mem_nhds hx)] with z hz
      exact (κ.left_inv hz).symm
    have h3 := mfderiv_comp_apply y hs (hκf.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h3
    exact h3.symm.trans (DFunLike.congr_fun h2.mfderiv_eq.symm v)
  show (F (κ.symm (κ (p (ρ y))))).compContinuousLinearMap (mfderivWithin (𝓡 (2 * m)) (𝓡 (2 * m))
    κ.symm (range (𝓡 (2 * m))) (κ (p (ρ y)))) _ = F (p (ρ y)) _
  rw [κ.left_inv hx, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  refine congrArg (F _) (funext fun k => ?_)
  fin_cases k
  · exact h1 _
  · exact h1 _

include hp e hσ in
/-- A measure with the density of the symplectic volume in the charts of the manifold of classes has
the density of the pairing on every family. -/
theorem measure_image_eq_lintegral
    {ν : @Measure (HomConj π G) (@borel (HomConj π G) (homConjTopology π G))}
    (hν : ∀ x : M, ∃ V ∈ 𝓝 (extChartAt (𝓡 (2 * m)) x x), ∀ A ⊆ V, MeasurableSet A →
      ν {a | ∃ φ : U, HomConj.mk φ.1 = a ∧ p φ ∈ (extChartAt (𝓡 (2 * m)) x).symm '' A} =
        ∫⁻ y in A, ENNReal.ofReal
          |(Manifold.chartTwoForm (𝓡 (2 * m)) σ x y).toAlternatingMap.wedgePow m stdVec /
            m.factorial|)
    {V A : Set (EuclideanSpace ℝ (Fin (2 * m)))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin (2 * m)) → U}
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y)
    (hAV : A ⊆ V) (hA : MeasurableSet A) (hinj : InjOn (fun z => p (ρ z)) A) :
    ν ((fun z => HomConj.mk (ρ z).1) '' A) =
      ∫⁻ z in A, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (fun z => (ρ z).1) z) := by
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel (HomConj π G)
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨q, hq⟩ := exists_classMap hp
  have hqe := (isOpenEmbedding_of_isSmoothQuotient hp hq).measurableEmbedding
  have himg (S : Set (EuclideanSpace ℝ (Fin (2 * m)))) :
      (fun z => HomConj.mk (ρ z).1) '' S = q '' ((fun z => p (ρ z)) '' S) := by
    rw [image_image]
    exact image_congr fun z _ => (hq _).symm
  have hcont : ∀ y ∈ V, ContinuousAt (fun z => p (ρ z)) y := fun y hy => by
    obtain ⟨n, V', ψ, z, hψ, hz⟩ := hp.exists_parametrization_through (ρ y)
    exact (hp.mfderiv_proj_eq e hψ (hρ y hy) z hz.symm).1.continuousAt
  choose N hN hνN using hν
  -- a neighbourhood on which the family stays in a chart
  have hW : ∀ y : V, ∃ W : Set (EuclideanSpace ℝ (Fin (2 * m))), IsOpen W ∧ y.1 ∈ W ∧ ∀ z ∈ W,
      p (ρ z) ∈ (extChartAt (𝓡 (2 * m)) (p (ρ y))).source ∧
        extChartAt (𝓡 (2 * m)) (p (ρ y)) (p (ρ z)) ∈ N (p (ρ y)) := fun y => by
    obtain ⟨W, hW, hWo, hy⟩ := mem_nhds_iff.1 (inter_mem
      ((hcont y y.2).preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 (2 * m)) (p (ρ y))))
      ((ContinuousAt.comp (f := fun z => p (ρ z)) (continuousAt_extChartAt (I := 𝓡 (2 * m))
        (p (ρ y))) (hcont y y.2)).preimage_mem_nhds (hN (p (ρ y)))))
    exact ⟨W, hWo, hy, fun z hz => hW hz⟩
  choose W hWo hyW hWN using hW
  -- the formula on a part of such a neighbourhood
  have hloc (y : V) {S : Set (EuclideanSpace ℝ (Fin (2 * m)))} (hSA : S ⊆ A) (hSW : S ⊆ W y)
      (hS : MeasurableSet S) : ν ((fun z => HomConj.mk (ρ z).1) '' S) =
        ∫⁻ z in S, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (fun z => (ρ z).1) z) := by
    set κ := extChartAt (𝓡 (2 * m)) (p (ρ y)) with hκ
    have hd : ∀ z ∈ S, HasFDerivWithinAt (fun z => κ (p (ρ z)))
        (fderiv ℝ (fun z => κ (p (ρ z))) z) S z := fun z hz =>
      (pairingDensity_eq_det_mul e hp hσ (hρ z (hAV (hSA hz)))
        (hWN y z (hSW hz)).1).1.hasFDerivAt.hasFDerivWithinAt
    have hκi : InjOn (fun z => κ (p (ρ z))) S := fun z hz z' hz' h =>
      hinj (hSA hz) (hSA hz') (κ.injOn (hWN y z (hSW hz)).1 (hWN y z' (hSW hz')).1 h)
    have h1 := hνN (p (ρ y)) ((fun z => κ (p (ρ z))) '' S)
      (image_subset_iff.2 fun z hz => (hWN y z (hSW hz)).2) (measurable_image_of_fderivWithin hS hd
        hκi)
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hS hd hκi] at h1
    refine Eq.trans (congrArg ν ?_) (h1.trans (setLIntegral_congr_fun hS fun z hz => ?_))
    · ext a
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ρ z, rfl, _, ⟨z, hz, rfl⟩, κ.left_inv (hWN y z (hSW hz)).1⟩
      · rintro ⟨φ, rfl, _, ⟨z, hz, rfl⟩, h⟩
        refine ⟨z, hz, ?_⟩
        show HomConj.mk (ρ z).1 = HomConj.mk φ.1
        rw [← hq, ← hq, ← h]
        exact congrArg q (κ.left_inv (hWN y z (hSW hz)).1).symm
    · show _ = ENNReal.ofReal _
      rw [(pairingDensity_eq_det_mul e hp hσ (hρ z (hAV (hSA hz))) (hWN y z (hSW hz)).1).2,
        ENNReal.ofReal_mul (abs_nonneg _)]
  -- a countable cover by such neighbourhoods
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp [subset_empty_iff.1 hAV]
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.countable_cover_nhds fun y : V =>
    ((hWo y).preimage continuous_subtype_val).mem_nhds (hyW y)
  obtain ⟨s, rfl⟩ := hT.exists_eq_range (nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨y, hy⟩ := hne
    have := hTu ▸ mem_univ (⟨y, hy⟩ : V)
    simp [h] at this)
  set D : ℕ → Set (EuclideanSpace ℝ (Fin (2 * m))) := disjointed fun n => W (s n) with hD
  have hDm (n : ℕ) : MeasurableSet (A ∩ D n) :=
    hA.inter (MeasurableSet.disjointed (fun n => (hWo (s n)).measurableSet) n)
  have hAD : A = ⋃ n, A ∩ D n := by
    rw [← inter_iUnion, iUnion_disjointed, eq_comm, inter_eq_left]
    intro z hz
    have := hTu ▸ mem_univ (⟨z, hAV hz⟩ : V)
    simpa using this
  have hdisj : Pairwise (Function.onFun Disjoint fun n => A ∩ D n) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  conv_lhs => rw [hAD, image_iUnion]
  conv_rhs => rw [hAD]
  rw [lintegral_iUnion hDm hdisj, measure_iUnion]
  · exact tsum_congr fun n =>
      hloc (s n) inter_subset_left (inter_subset_right.trans (disjointed_subset _ n)) (hDm n)
  · refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have h1 : q (p (ρ z')) = q (p (ρ z)) := by rw [hq, hq]; exact h
    exact disjoint_left.1 (hdisj hij) hz (hinj hz'.1 hz.1 (hqe.injective h1) ▸ hz')
  · intro n
    rw [himg]
    exact hqe.measurableSet_image.2 ((hDm n).image_of_continuousOn_injOn
      (fun z hz => (hcont z (hAV hz.1)).continuousWithinAt) (hinj.mono inter_subset_left))

include e hσ in
/-- **The Liouville measure is the symplectic volume.**  Let the manifold `M` of dimension `2 m` be
the smooth quotient of the set `U` of representations of a surface group by conjugation, and `σ` the
symplectic form on `M`: its value on the velocities of a family of classes is the pairing.  A
measure on the classes is the Liouville measure of the pairing exactly when it is the volume
`σ ^ m / m!` of `M`, extended by zero: the classes outside `M` have measure zero, and near every
point of `M`, in the chart, the measure has the density `|σ ^ m / m!|`. -/
theorem isLiouvilleMeasure_iff_symplecticVolume [SecondCountableTopology G]
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p)
    (hU : ∀ φ ∈ U, IsSymplecticPairingAt 𝓘(ℝ, E) B c φ ∧ Module.finrank ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 2 * m)
    {ν : @Measure (HomConj π G) (@borel (HomConj π G) (homConjTopology π G))} :
    IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν ↔ ν (HomConj.mk '' U)ᶜ = 0 ∧
      ∀ x : M, ∃ V ∈ 𝓝 (extChartAt (𝓡 (2 * m)) x x), ∀ A ⊆ V, MeasurableSet A →
        ν {a | ∃ φ : U, HomConj.mk φ.1 = a ∧ p φ ∈ (extChartAt (𝓡 (2 * m)) x).symm '' A} =
          ∫⁻ y in A, ENNReal.ofReal
            |(Manifold.chartTwoForm (𝓡 (2 * m)) σ x y).toAlternatingMap.wedgePow m stdVec /
              m.factorial| := by
  refine ⟨fun h => ⟨h.2.1, exists_measure_eq_lintegral_wedgePow hp (fun φ hφ => (hU φ hφ).2) hσ h⟩,
    fun ⟨h0, hν⟩ => ⟨fun φ hφ => (hU φ hφ).1, h0, ?_, ?_⟩⟩
  · intro n V ρ hV hρ hρU A hAV hA hinj
    rcases V.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp [subset_empty_iff.1 hAV]
    obtain rfl : n = 2 * m := (hρU y₀ hy₀).2.symm.trans (hU _ (hρU y₀ hy₀).1).2
    classical
    let ρ' : EuclideanSpace ℝ (Fin (2 * m)) → U := fun z =>
      if h : z ∈ V then ⟨ρ z, (hρU z h).1⟩ else ⟨ρ y₀, (hρU y₀ hy₀).1⟩
    have hρ' : ∀ z ∈ V, (ρ' z).1 = ρ z := fun z hz => by simp [ρ', hz]
    have hev : ∀ z ∈ V, (fun z => (ρ' z).1) =ᶠ[𝓝 z] ρ := fun z hz => by
      filter_upwards [hV.mem_nhds hz] with w hw using hρ' w hw
    have h1 := measure_image_eq_lintegral e hp hσ hν hV (ρ := ρ') (fun z hz γ =>
      ((hρ γ).contMDiffAt (hV.mem_nhds hz)).congr_of_eventuallyEq
        ((hev z hz).fun_comp fun φ => φ γ)) hAV hA fun z hz z' hz' h => hinj hz hz' (by
          obtain ⟨q, hq⟩ := exists_classMap hp
          have h2 := congrArg q h
          simpa only [hq, hρ' z (hAV hz), hρ' z' (hAV hz')] using h2)
    refine (congrArg ν (image_congr fun z hz => ?_)).trans (h1.trans
      (setLIntegral_congr_fun hA fun z hz => ?_))
    · rw [hρ' z (hAV hz)]
    · exact congrArg ENNReal.ofReal (pairingDensity_congr (hev z (hAV hz)))
  · let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
    let _ : MeasurableSpace (HomConj π G) := borel (HomConj π G)
    have : BorelSpace (HomConj π G) := ⟨rfl⟩
    obtain ⟨q, hq⟩ := exists_classMap hp
    have hqo := isOpenEmbedding_of_isSmoothQuotient hp hq
    rcases isEmpty_or_nonempty M with hM | hM
    · refine ⟨fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ _ => 1, fun k => by simp, ?_⟩
      rintro _ ⟨φ, hφ, -⟩
      exact hM.elim (p ⟨φ, hφ⟩)
    have : SecondCountableTopology M := hp.secondCountableTopology e
    choose ρ hρ using exists_chartSection hp
    have hN (x : M) : ∃ N : Set (EuclideanSpace ℝ (Fin (2 * m))), IsOpen N ∧
        extChartAt (𝓡 (2 * m)) x x ∈ N ∧ ∀ y ∈ N, y ∈ (extChartAt (𝓡 (2 * m)) x).target ∧
          (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ x z).1 γ) y) ∧
            p (ρ x y) = (extChartAt (𝓡 (2 * m)) x).symm y := by
      obtain ⟨N, hN, hNo, hx⟩ := mem_nhds_iff.1 (inter_mem ((isOpen_extChartAt_target x).mem_nhds
        (mem_extChartAt_target x)) (hρ x))
      exact ⟨N, hNo, hx, fun y hy => hN hy⟩
    choose N hNo hxN hN using hN
    have hqρ (x : M) (y) (hy : y ∈ N x) :
        HomConj.mk (ρ x y).1 = q ((extChartAt (𝓡 (2 * m)) x).symm y) := by
      rw [← hq, (hN x y hy).2.2]
    have himg (x : M) : (fun y => HomConj.mk (ρ x y).1) '' N x =
        q '' ((extChartAt (𝓡 (2 * m)) x).source ∩ extChartAt (𝓡 (2 * m)) x ⁻¹' N x) := by
      ext a
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := (hN x y hy).1
        exact ⟨_, ⟨(extChartAt _ x).map_target hyt, by
          rwa [mem_preimage, (extChartAt _ x).right_inv hyt]⟩, (hqρ x y hy).symm⟩
      · rintro ⟨z, ⟨hz, hzN⟩, rfl⟩
        exact ⟨_, hzN, (hqρ x _ hzN).trans (congrArg q ((extChartAt _ x).left_inv hz))⟩
    have hO (x : M) : IsOpen ((extChartAt (𝓡 (2 * m)) x).source ∩
        extChartAt (𝓡 (2 * m)) x ⁻¹' N x) :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) (hNo x)
    obtain ⟨T, hT, hTu⟩ := TopologicalSpace.countable_cover_nhds fun x : M =>
      (hO x).mem_nhds ⟨mem_extChartAt_source x, hxN x⟩
    obtain ⟨s, rfl⟩ := hT.exists_eq_range (nonempty_iff_ne_empty.2 fun h => by
      have := hTu ▸ mem_univ (Classical.arbitrary M)
      simp [h] at this)
    refine ⟨fun _ => 2 * m, fun k => N (s k), fun k => N (s k), fun k y => (ρ (s k) y).1,
      fun k => ⟨hNo _, fun γ y hy => ((hN _ y hy).2.1 γ).contMDiffWithinAt,
        fun y hy => ⟨(ρ (s k) y).2, (hU _ (ρ (s k) y).2).2⟩, Subset.rfl, (hNo _).measurableSet,
        fun y hy z hz h => ?_, ?_⟩, ?_⟩
    · have h1 : q _ = q _ := (hqρ _ y hy).symm.trans (h.trans (hqρ _ z hz))
      exact (extChartAt _ (s k)).symm.injOn (hN _ y hy).1 (hN _ z hz).1 (hqo.injective h1)
    · rw [himg]
      exact (hqo.isOpenMap _ (hO _)).measurableSet
    · rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (hTu ▸ mem_univ (p ⟨φ, hφ⟩))
      exact mem_iUnion.2 ⟨k, by rw [himg]; exact ⟨_, hk, hq _⟩⟩

end Checks.LiouvilleMeasure
