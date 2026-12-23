/-
Moving a surface to meet a tube in meridian discs.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.GlobalFunction
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.Schoenflies.Smooth.Radial
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.Transverse

/-!
# Meridian position with respect to a tube

A smooth two-sided surface of a closed 3-manifold is carried by a diffeomorphism, supported in a
tube of radius `R > 1`, to one that meets the tube up to some radius larger than one in finitely
many meridian discs: it is made transverse to the core, straightened at each crossing, and the
thin tube so obtained is blown up.

## Main results

* `Manifold3.CyclicSurgery.exists_diffeomorph_isCapped`
-/

noncomputable section

open Set Metric Filter Topology Function Real Geometry
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [T2Space W] {ν : Circle × ℂ → W}

/-- A smooth function with regular zeros becomes transverse to the core of a tube after a
diffeomorphism supported in the unit tube. -/
theorem exists_transverse_to_core (hν : IsOpenEmbedding ν)
    (hνd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν) {h : W → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) :
    ∃ Φ : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W, (∀ y ∉ ν '' (univ ×ˢ ball 0 1), Φ y = y) ∧
      ∀ z : Circle, h (Φ (ν (z, 0))) = 0 →
        deriv (fun t => h (Φ (ν (z * Circle.exp t, 0)))) 0 ≠ 0 := by
  set φ : ℝ → W := fun t => ν (Circle.exp t, 0)
  have hφ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ φ :=
    hνd.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)
  have hπ : -π < π := by linarith [pi_pos]
  set K := SimplicialComplex.realSegment (-π) π hπ
  have hKf : K.faces.Finite :=
    (Finset.finite_toSet ({-π, π} : Finset ℝ).powerset).subset fun s hs =>
      Finset.mem_powerset.2 (SimplicialComplex.mem_faces_realSegment.1 hs).2
  obtain ⟨Φ, hΦ, -, htr⟩ := Canon.exists_diffeomorph_transverse (E := ℝ) hKf (φ := φ) isOpen_univ
    (subset_univ _) hφ.contMDiffOn (O := ν '' (univ ×ˢ ball 0 1))
    (hν.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    (by rintro _ ⟨t, -, rfl⟩; exact ⟨_, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩)
    (ι := Unit) (h := fun _ => h) (fun _ => hh) (fun _ => hreg) (C := (∅ : Set W))
    isCompact_empty isOpen_univ (empty_subset _)
  refine ⟨Φ, hΦ, fun z hz => ?_⟩
  set θ := Complex.arg (z : ℂ)
  have hθ : θ ∈ convexHull ℝ ((({-π, π} : Finset ℝ) : Set ℝ)) := by
    rw [SimplicialComplex.convexHull_coe_pair hπ.le]
    exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  obtain ⟨w, -, hw⟩ := (htr ()).1 _ (SimplicialComplex.pair_mem_faces_realSegment hπ) θ hθ
    (by simpa [φ, θ, Circle.exp_arg] using hz)
  intro h0
  apply hw
  have hshift : (fun t => h (Φ (ν (z * Circle.exp t, 0)))) =
      fun t => (h ∘ Φ ∘ φ) (θ + t) := funext fun t => by
    simp [φ, θ, Circle.exp_add, Circle.exp_arg]
  rw [hshift, deriv_comp_const_add, add_zero] at h0
  rw [fderiv_eq_deriv_mul, h0, zero_mul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [T2Space W] in
/-- Two nearby crossings of a core that are transverse coincide. -/
theorem finite_transverse_crossings (hν : IsOpenEmbedding ν) {A : Set W} (hA : IsClosed A)
    {h : W → ℝ} (h0 : ∀ y ∈ A, h y = 0)
    (hreg : ∀ z : Circle, ν (z, 0) ∈ A →
      deriv (fun t => h (ν (z * Circle.exp t, 0))) 0 ≠ 0) :
    {z : Circle | ν (z, 0) ∈ A}.Finite := by
  set Z₀ : Set Circle := {z | ν (z, 0) ∈ A}
  have hiso : ∀ z ∈ Z₀, ∀ᶠ z' in 𝓝 z, z' ∈ Z₀ → z' = z := fun z hz => by
    have hd := (differentiableAt_of_deriv_ne_zero (hreg z hz)).hasDerivAt.eventually_ne
      (c := 0) (hreg z hz)
    have hex := (Manifold.isLocalDiffeomorph_circleExp (n := ∞)).isLocalHomeomorph.map_nhds_eq
      (Complex.arg (z : ℂ))
    rw [Circle.exp_arg] at hex
    rw [← hex, eventually_map]
    have hsub : Tendsto (fun s => s - Complex.arg (z : ℂ)) (𝓝 (Complex.arg (z : ℂ))) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [hsub.eventually (eventually_nhdsWithin_iff.1 hd)] with s hs hsZ
    by_contra hne
    refine hs (show s - Complex.arg (z : ℂ) ≠ 0 from fun h0 => hne ?_) ?_
    · rw [sub_eq_zero.1 h0, Circle.exp_arg]
    · show h (ν (z * Circle.exp (s - Complex.arg (z : ℂ)), 0)) = 0
      have : z * Circle.exp (s - Complex.arg (z : ℂ)) = Circle.exp s := by
        conv_rhs => rw [show s = Complex.arg (z : ℂ) + (s - Complex.arg (z : ℂ)) by ring,
          Circle.exp_add, Circle.exp_arg]
      rw [this]
      exact h0 _ hsZ
  have hc : IsClosed Z₀ := hA.preimage (hν.continuous.comp (by fun_prop))
  obtain ⟨t, -, hsub⟩ := hc.isCompact.elim_nhds_subcover (fun z => {z' | z' ∈ Z₀ → z' = z}) hiso
  refine t.finite_toSet.subset fun z hz => ?_
  obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (hsub hz)
  exact (hxz hz) ▸ hx

omit [IsManifold (𝓡 3) ∞ W] in
/-- A surface transverse to the core becomes, by a diffeomorphism supported in the unit tube,
meridian discs in a thin tube. -/
theorem exists_thin_discs (hν : IsOpenEmbedding ν)
    (hνd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν) {A O : Set W} (hO : IsOpen O)
    {h : W → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hA : IsClosed A)
    (hAO : A = {x ∈ O | h x = 0})
    (hreg : ∀ z : Circle, ν (z, 0) ∈ A →
      deriv (fun t => h (ν (z * Circle.exp t, 0))) 0 ≠ 0) :
    ∃ (Φ : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) (Z : Finset Circle) (ε : ℝ),
      (∀ y ∉ ν '' (univ ×ˢ ball 0 1), Φ y = y) ∧ 0 < ε ∧
        IsCapped ν (Φ '' A) (Z : Set Circle) ε := by
  classical
  have hZf := finite_transverse_crossings hν hA (fun y hy => (hAO.le hy).2) hreg
  set Z := hZf.toFinset
  have hZ : ∀ z, z ∈ Z ↔ ν (z, 0) ∈ A := fun z => hZf.mem_toFinset
  -- disjoint neighbourhoods of the crossings inside the tube
  obtain ⟨V, hV, hVd⟩ := (hZf.image fun z => ν (z, (0 : ℂ))).t2_separation
  set U : Circle → Set W := fun z => V (ν (z, 0)) ∩ O ∩ ν '' (univ ×ˢ ball 0 1)
  have hU : ∀ z, IsOpen (U z) := fun z =>
    ((hV _).2.inter hO).inter (hν.isOpenMap _ (isOpen_univ.prod isOpen_ball))
  have hzU : ∀ z ∈ Z, ν (z, 0) ∈ U z := fun z hz => ⟨⟨(hV _).1, (hAO.le ((hZ z).1 hz)).1⟩,
    ⟨_, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩⟩
  have hUA : ∀ z, ∀ x ∈ U z, x ∈ A ↔ h x = 0 := fun z x hx =>
    ⟨fun hx' => (hAO.le hx').2, fun h0 => hAO.ge ⟨hx.1.2, h0⟩⟩
  have hUd : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (U z) (U z') := fun z hz z' hz' hne =>
    (hVd (mem_image_of_mem _ (hZf.mem_toFinset.1 hz))
      (mem_image_of_mem _ (hZf.mem_toFinset.1 hz'))
      fun he => hne (congrArg Prod.fst (hν.injective he) :)).mono
      (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  have hall : ∀ s ⊆ Z, ∃ Φ : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W, (∀ x, (∀ z ∈ s, x ∉ U z) → Φ x = x) ∧
      (∀ z ∈ Z, Φ (ν (z, 0)) = ν (z, 0)) ∧ (∀ z, ∃ z', Φ.symm (ν (z, 0)) = ν (z', 0)) ∧
      ∀ z ∈ s, ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (Φ.symm (ν q) ∈ A ↔ q.1 = z) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl (𝓡 3) W ∞, fun _ _ => rfl, fun _ _ => rfl, fun z => ⟨z, rfl⟩,
        by simp⟩
    | @insert a s has ih =>
      obtain ⟨haZ, hsZ⟩ := Finset.insert_subset_iff.1 hs
      obtain ⟨Φ, hout, hfix, hsymm, hgood⟩ := ih hsZ
      obtain ⟨Φa, houta, hfixa, hsymma, hgooda⟩ := exists_diffeomorph_straighten_crossing hνd
        hν.injective (hU a) (hzU a haZ) (h := h) hh.contMDiffOn
        ((hUA a _ (hzU a haZ)).1 ((hZ a).1 haZ)) (hreg a ((hZ a).1 haZ))
      refine ⟨Φ.trans Φa, fun x hx => ?_, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
      · show Φa (Φ x) = x
        rw [hout x fun z hz => hx z (Finset.mem_insert_of_mem hz),
          houta x (hx a (Finset.mem_insert_self a s))]
      · show Φa (Φ (ν (z, 0))) = ν (z, 0)
        rw [hfix z hz]
        rcases eq_or_ne z a with rfl | hne
        · exact hfixa
        · exact houta _ (disjoint_left.1 (hUd z hz a haZ hne) (hzU z hz))
      · obtain ⟨z₁, hz₁⟩ := hsymma z
        obtain ⟨z₂, hz₂⟩ := hsymm z₁
        exact ⟨z₂, by show Φ.symm (Φa.symm _) = _; rw [hz₁, hz₂]⟩
      · show ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (Φ.symm (Φa.symm (ν q)) ∈ A ↔ q.1 = z)
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · have hT : Tendsto (fun q => Φa.symm (ν q)) (𝓝 (z, (0 : ℂ))) (𝓝 (ν (z, 0))) :=
            (Φa.symm.continuous.comp hν.continuous).tendsto' _ _
              (by show Φa.symm (ν (z, 0)) = _; conv_lhs => rw [← hfixa, Φa.symm_apply_apply])
          filter_upwards [hgooda, hT.eventually ((hU z).mem_nhds (hzU z haZ))] with q hq hqU
          have hfix' : Φ (Φa.symm (ν q)) = Φa.symm (ν q) := hout _ fun z' hz' =>
            disjoint_left.1 (hUd z haZ z' (hsZ hz') fun he => has (he ▸ hz')) hqU
          rw [show Φ.symm (Φa.symm (ν q)) = Φa.symm (ν q) by
            conv_lhs => rw [← hfix', Φ.symm_apply_apply]]
          exact (hUA z _ hqU).trans hq
        · filter_upwards [hgood z hzs, hν.continuous.continuousAt.eventually_mem
            ((hU z).mem_nhds (hzU z (hsZ hzs)))] with q hq hqU
          have hfix' : Φa (ν q) = ν q := houta _
            (disjoint_left.1 (hUd z (hsZ hzs) a haZ fun he => has (he ▸ hzs)) hqU)
          rwa [show Φa.symm (ν q) = ν q by conv_lhs => rw [← hfix', Φa.symm_apply_apply]]
  obtain ⟨Φ, hout, hfix, hsymm, hgood⟩ := hall Z Finset.Subset.rfl
  have hmem : ∀ x, x ∈ Φ '' A ↔ Φ.symm x ∈ A := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, Φ.symm_apply_apply],
      fun hx => ⟨_, hx, Φ.apply_symm_apply x⟩⟩
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (ν (z, w) ∈ Φ '' A ↔ z ∈ (Z : Set Circle)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z₀ _ => ?_
    simp only [hmem]
    have hT : Tendsto (fun q : ℂ × Circle => (q.2, q.1)) (𝓝 (0, z₀)) (𝓝 (z₀, 0)) :=
      continuous_swap.tendsto' _ _ rfl
    have h2 : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), q.2 ∉ (Z.erase z₀ : Set Circle) :=
      ((Z.erase z₀).finite_toSet.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (Finset.notMem_erase z₀ Z)
    by_cases hz : z₀ ∈ Z
    · filter_upwards [hT.eventually (hgood z₀ hz), h2] with q hq hq2
      refine ⟨fun h1 => by rwa [hq.1 h1], fun h1 => hq.2 ?_⟩
      exact by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)
    · have hnA : Φ.symm (ν (z₀, 0)) ∉ A := fun hA0 => by
        obtain ⟨z', hz'⟩ := hsymm z₀
        have hz'Z : z' ∈ Z := (hZ z').2 (hz' ▸ hA0)
        have := congrArg Φ hz'
        rw [Φ.apply_symm_apply, hfix z' hz'Z] at this
        exact hz ((show z₀ = z' from congrArg Prod.fst (hν.injective this)) ▸ hz'Z)
      filter_upwards
        [hT.eventually ((Φ.symm.continuous.comp hν.continuous).continuousAt.eventually_mem
          (hA.isOpen_compl.mem_nhds hnA)), h2] with q hq hq2
      refine iff_of_false hq fun h1 => hz ?_
      rwa [show q.2 = z₀ from by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨Φ, Z, ε, fun y hy => hout y fun z _ hyU => hy hyU.2, hε,
    fun z w hw => hball (by rwa [dist_zero_right]) z (mem_univ z)⟩

omit [IsManifold (𝓡 3) ∞ W] in
/-- The thin tube of radius `ε` is blown up beyond radius one by a diffeomorphism supported in
the tube of radius `R`. -/
theorem exists_expand_tube (hν : IsOpenEmbedding ν)
    (hνd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν) {ε R : ℝ} (hε : 0 < ε)
    (hR : 1 < R) {A : Set W} {Z : Set Circle} (hA : IsCapped ν A Z ε) :
    ∃ (E : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) (ρ : ℝ), (∀ y ∉ ν '' (univ ×ˢ closedBall 0 R), E y = y) ∧
      1 < ρ ∧ IsCapped ν (E '' A) Z ρ := by
  set a := min ε 1
  have ha : 0 < a := lt_min hε one_pos
  set ρ := (1 + R) / 2
  obtain ⟨f, φ, hmono, hlin, hfar, hf, hfs, hfr, hnorm, -⟩ := Schoenflies.exists_radial_diffeo
    (0 : ℂ) (a := a) (b := R) (α := ρ / a) (β := 0) ha ((min_le_right _ _).trans_lt hR)
    (div_pos (by simp only [ρ]; linarith) ha)
    (by rw [div_mul_cancel₀ _ ha.ne', add_zero]; simp only [ρ]; linarith)
  let D : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := ⟨f.toEquiv, hf.contMDiff, hfs.contMDiff⟩
  let g : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr D
  have hout : ∀ p ∉ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) R, g p = p := fun p hp => by
    have hp' : R ≤ ‖p.2 - 0‖ := by
      rw [sub_zero]
      exact (not_le.1 fun hle => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 hle⟩).le
    refine Prod.ext rfl ?_
    show f p.2 = p.2
    rw [hfr]
    exact Schoenflies.radialFun_eq_self (by rw [hfar _ hp', add_zero])
  set K := (univ : Set Circle) ×ˢ closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  refine ⟨Manifold.extendDiffeomorph hν.injective hνd g hK hout, ρ,
    fun y hy => Manifold.extend_comp_id_of_notMem hν.injective hout hy, by
      simp only [ρ]; linarith, fun z w hw => ?_⟩
  have hsmall : ‖f.symm w‖ < a := by
    by_contra! hge
    have h1 := hmono.monotone hge
    have h2 := hnorm (f.symm w)
    rw [Homeomorph.apply_symm_apply, sub_zero, sub_zero] at h2
    rw [hlin a le_rfl, div_mul_cancel₀ _ ha.ne', ← h2] at h1
    linarith
  have hE : Manifold.extendDiffeomorph hν.injective hνd g hK hout (ν (z, f.symm w)) = ν (z, w) := by
    rw [Manifold.extendDiffeomorph_apply]
    exact congrArg ν (Prod.ext rfl (f.apply_symm_apply w))
  have hinj : Injective (Manifold.extendDiffeomorph hν.injective hνd g hK hout) :=
    (Manifold.extendDiffeomorph hν.injective hνd g hK hout).injective
  rw [← hE, hinj.mem_set_image]
  exact hA z _ (hsmall.trans_le (min_le_left _ _))

/-- A smooth two-sided surface is carried by a diffeomorphism supported in a tube of radius
`R > 1` to meet the tube up to a radius larger than one in finitely many meridian discs. -/
theorem exists_diffeomorph_isCapped [CompactSpace W] (hν : IsOpenEmbedding ν)
    (hνd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν) {A : Set W}
    (hA : letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
      IsSmoothTwoSidedSurface A)
    {R : ℝ} (hR : 1 < R) :
    ∃ (Ψ : W ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) (Z : Set Circle) (ρ : ℝ),
      (∀ y ∉ ν '' (univ ×ˢ closedBall 0 R), Ψ y = y) ∧ Z.Finite ∧ 1 < ρ ∧
        IsCapped ν (Ψ '' A) Z ρ := by
  obtain ⟨h, O, hh, hreg, hO, hAO⟩ := exists_function_regular_zeros hA
  obtain ⟨Φ, hΦ, htr⟩ := exists_transverse_to_core hν hνd hh hreg
  set A₁ := Φ.symm '' A
  have hmem : ∀ x, x ∈ A₁ ↔ Φ x ∈ A := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, Φ.apply_symm_apply],
      fun hx => ⟨_, hx, Φ.symm_apply_apply x⟩⟩
  obtain ⟨Φ₂, Z, ε, hΦ₂, hε, hcap⟩ := exists_thin_discs hν hνd (A := A₁) (O := Φ ⁻¹' O)
    (hO.preimage Φ.continuous) (h := h ∘ Φ) (hh.comp Φ.contMDiff)
    (by
      have : A₁ = Φ ⁻¹' A := Set.ext hmem
      rw [this]
      exact hA.1.preimage Φ.continuous)
    (Set.ext fun x => by
      rw [hmem, mem_ofPred_eq, comp_apply]
      exact ⟨fun hx => hAO.le hx, fun hx => hAO.ge hx⟩)
    fun z hz => htr z (hAO.le ((hmem _).1 hz)).2
  obtain ⟨E, ρ, hE, hρ, hcapE⟩ := exists_expand_tube hν hνd hε hR hcap
  refine ⟨(Φ.symm.trans Φ₂).trans E, Z, ρ, fun y hy => ?_, Z.finite_toSet, hρ, ?_⟩
  · have hy₁ : y ∉ ν '' (univ ×ˢ ball 0 1) := fun h => hy (image_mono
      (Set.prod_mono Subset.rfl (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le)))
      h)
    show E (Φ₂ (Φ.symm y)) = y
    rw [show Φ.symm y = y by conv_lhs => rw [← hΦ y hy₁, Φ.symm_apply_apply], hΦ₂ y hy₁,
      hE y hy]
  · rw [show ((Φ.symm.trans Φ₂).trans E : W → W) = E ∘ Φ₂ ∘ Φ.symm from rfl, image_comp,
      image_comp]
    exact hcapE

end Manifold3.CyclicSurgery

end
