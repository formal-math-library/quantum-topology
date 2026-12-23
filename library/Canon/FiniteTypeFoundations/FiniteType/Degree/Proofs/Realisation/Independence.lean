/-
The meridian of a leaf is independent of the meridians of the boundary.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafModel
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Independence of the meridian of a leaf

In a Lagrangian cobordism the meridian of a leaf bounds a disc, so a relation between it and the
meridians of the boundary in the complement of the core has no coefficient at the latter.  The
coefficient at the meridian of the leaf is detected by the angle round the core: the cobordism is
a piece of a homology cube, which has no second homology, and there a chart of the leaf gives an
open neighbourhood of the core.

## Main results

* `FiniteTypeFoundations.eq_zero_of_zsmul_circleClass_eq_zero`: detection of a meridian by an
  angle.
* `FiniteTypeFoundations.eq_zero_of_sum_meridianClass_add_leafMeridian`: the independence.
-/

open Set Metric Topology Clasper AlgebraicTopology SingularHomology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- Classes of circles are carried along by maps. -/
theorem firstHomologyMap_circleClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (γ : C(Circle, X)) :
    firstHomologyMap φ (circleClass γ) = circleClass (φ.comp γ) :=
  (integralH1.map_comp_apply φ γ _).symm

/-- A circle which bounds a disc has class zero. -/
theorem circleClass_eq_zero_of_disc {X : Type} [TopologicalSpace X] (γ : C(Circle, X))
    (d : C(closedBall (0 : ℂ) 1, X))
    (hd : ∀ z : Circle, γ z = d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩) : circleClass γ = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let c : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
  rw [show γ = d.comp c from ContinuousMap.ext hd, circleClass, firstHomologyMap_loopClassInt]
  exact loopClassInt_eq_zero_of_simplyConnected d _ rfl ((Circle.loop 0 1).map c.continuous)
    fun _ => rfl

/-- **An angle detects a meridian.**  In a space without second homology let `F` be a chart round
the closed set `K` with a function `q` which vanishes only over `K`.  A circle of the chart on
which `q` runs once round zero and which bounds a disc in the chart has infinite order in the
complement of `K`. -/
theorem eq_zero_of_zsmul_circleClass_eq_zero {B U : Type} [TopologicalSpace B]
    [TopologicalSpace U] (hB : Subsingleton (singularHomology ℤ 2 B)) {K : Set B}
    (hK : IsClosed K) {F : U → B} (hF : IsOpenEmbedding F) (hKF : K ⊆ range F) (q : C(U, ℂ))
    (hq : ∀ u, q u = 0 → F u ∈ K) (d : C(closedBall (0 : ℂ) 1, U))
    (hd : ∀ z : Circle, q (d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩) = z) (δ : C(Circle, ↥Kᶜ))
    (hδ : ∀ z : Circle, (δ z).1 = F (d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩)) (j : ℤ) (h : j • circleClass δ = 0) :
    j = 0 := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let V := range F
  have hsq : IsCoverSquare (V \ K) Kᶜ V univ :=
    ⟨hK.isOpen_compl, hF.isOpen_range, by rw [inter_comm]; rfl,
      eq_univ_of_forall fun y => (em (y ∈ K)).elim (fun hy => Or.inr (hKF hy)) Or.inl⟩
  let c : C(Circle, ↥(V \ K)) :=
    ⟨fun z => ⟨(δ z).1, ⟨_, (hδ z).symm⟩, (δ z).2⟩, by fun_prop⟩
  let e : ↥(V \ K) → U := fun y => hF.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩
  have he : Continuous e :=
    hF.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hFe : ∀ y, F (e y) = y.1 := fun y =>
    congrArg Subtype.val (hF.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hne : ∀ y, q (e y) ≠ 0 := fun y h0 => y.2.2 (by rw [← hFe y]; exact hq _ h0)
  have hqe : Continuous fun y => q (e y) := q.continuous.comp he
  have hmem : ∀ y, q (e y) / (‖q (e y)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun y => by
    simp [Submonoid.unitSphere, hne y]
  let θ : C(↥(V \ K), Circle) :=
    ⟨fun y => ⟨q (e y) / (‖q (e y)‖ : ℂ), hmem y⟩,
      (hqe.div (Complex.continuous_ofReal.comp hqe.norm) fun y => by simp [hne y]).subtype_mk hmem⟩
  have hθ : θ.comp c = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    have hz : e (c z) = d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ := hF.injective ((hFe _).trans (hδ z))
    show q (e (c z)) / (‖q (e (c z))‖ : ℂ) = z
    rw [hz, hd z, Circle.norm_coe]
    simp
  let x : subspaceHomology R (V \ K) 1 := j • circleClass c
  have hA : subspaceHomologyIncl R hsq.subset_left 1 x = 0 := by
    refine Eq.trans ?_ h
    show firstHomologyMap (restrictPair (ContinuousMap.id B) hsq.subset_left) (j • circleClass c)
      = _
    rw [map_zsmul, firstHomologyMap_circleClass]
    rfl
  have hV : subspaceHomologyIncl R hsq.subset_right 1 x = 0 := by
    show firstHomologyMap (restrictPair (ContinuousMap.id B) hsq.subset_right) (j • circleClass c)
      = 0
    rw [map_zsmul, firstHomologyMap_circleClass]
    erw [circleClass_eq_zero_of_disc _
      (⟨fun w => ⟨F (d w), mem_range_self _⟩,
        (hF.continuous.comp d.continuous).subtype_mk _⟩ : C(closedBall (0 : ℂ) 1, ↥V))
      fun z => Subtype.ext (hδ z)]
    exact zsmul_zero _
  obtain ⟨y, hy⟩ := (hsq.exists_bd_eq_iff R 1 x).2 ⟨hA, hV⟩
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj (TopCat.of B)) :=
    hB
  have : Subsingleton (subspaceHomology R (univ : Set B) 2) :=
    (univHomologyEquiv R 2).toEquiv.subsingleton
  rw [Subsingleton.elim y 0, map_zero] at hy
  have h0 : j • circleClass (ContinuousMap.id Circle) = 0 := by
    rw [← hθ, ← firstHomologyMap_circleClass, ← map_zsmul]
    exact (congrArg (firstHomologyMap θ) hy.symm).trans (map_zero _)
  simpa using mul_eq_zero_of_smul_loopClassInt_eq_zero (ContinuousMap.id Circle) (Circle.loop 0 1)
    rfl (fun _ => rfl) ((congrArg (j • ·) (LinearMap.congr_fun integralH1.map_id _).symm).trans h0)

variable {g f k : ℕ}

/-- The region round the core of a leaf in which its meridian bounds a disc. -/
def leafCollar : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 2 / 5 < ‖p.2‖ ∧ ‖p.2 - 1‖ < 53 / 25}

/-- The region round the core is open. -/
theorem isOpen_leafCollar : IsOpen leafCollar := by
  have h1 : IsOpen {p : ℝ × ℂ | |p.1| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℂ | 2 / 5 < ‖p.2‖} := isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {p : ℝ × ℂ | ‖p.2 - 1‖ < 53 / 25} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- The region round the core lies in the chart of the leaf. -/
theorem leafCollar_subset : leafCollar ⊆ leafDomain :=
  fun _ h => mem_leafDomain_of_near h.1 h.2.1 h.2.2

/-- The core lies in the region round it. -/
theorem leafCoreMap_mem_leafCollar (z : Circle) : leafCoreMap z ∈ leafCollar := by
  obtain ⟨hl, hu⟩ := leafRadius_mem z
  refine ⟨by simp [leafCoreMap], ?_, ?_⟩
  · show 2 / 5 < ‖(leafRadius z : ℂ) * z‖
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  · show ‖(leafRadius z : ℂ) * z - 1‖ < 53 / 25
    rw [norm_leafRadius_mul_sub_one]
    norm_num

/-- The signed distances from the level and from the circle of radius `2` vanish in the region only
on the core. -/
theorem exists_leafCoreMap_eq {p : ℝ × ℂ} (hp : p ∈ leafCollar) (h1 : p.1 = 0)
    (h2 : ‖p.2 - 1‖ = 2) : ∃ z, leafCoreMap z = p := by
  have hr : 0 < ‖p.2‖ := lt_trans (by norm_num) hp.2.1
  refine ⟨⟨p.2 / ‖p.2‖, by simp [Submonoid.unitSphere, hr.ne']⟩, Prod.ext h1.symm ?_⟩
  have hn := Complex.sq_norm p.2
  have hm := Complex.sq_norm (p.2 - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero, h2] at hn hm
  set w := p.2 with hw
  set r := ‖w‖ with hrdef
  have hre : (w / (r : ℂ)).re = w.re / r := Complex.div_ofReal_re ..
  set a := (w / (r : ℂ)).re with ha
  have har : a * r = w.re := by rw [hre, div_mul_cancel₀ _ hr.ne']
  have hq : (r - a) ^ 2 = 3 + a ^ 2 := by nlinarith
  have hpos : 0 ≤ r - a := by
    by_contra hneg
    nlinarith
  have hR : leafRadius (w / (r : ℂ)) = r := by
    rw [leafRadius, ← ha, ← hq, Real.sqrt_sq hpos]
    ring
  show ((leafRadius (w / (r : ℂ)) : ℂ) * (w / (r : ℂ))) = w
  rw [hR, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The meridian disc of a leaf, in its chart. -/
theorem leafMeridianDisc_mem {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((w.im / 50, ((-(1 + w.re / 50) : ℝ) : ℂ)) : ℝ × ℂ) ∈ leafCollar := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · show 2 / 5 < ‖((-(1 + w.re / 50) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · show ‖((-(1 + w.re / 50) : ℝ) : ℂ) - 1‖ < 53 / 25
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

variable {M : Cobordism g f} {P : M.InteriorPiece} {J : Fin k → ℝ × ℂ → P.space.carrier}

/-- An injective image of the region round the core in a 3-manifold is an open copy of it. -/
theorem isOpenEmbedding_leafCollar {B : Type} [TopologicalSpace B]
    (hB : IsTopologicalManifold 3 B) {F : ℝ × ℂ → B} (hc : ContinuousOn F leafCollar)
    (hi : InjOn F leafCollar) : IsOpenEmbedding fun u : leafCollar => F u := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp_continuous continuous_subtype_val fun u => u.2)
    (fun u v h => Subtype.ext (hi u.2 v.2 h)) fun S hS => ?_
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  have hS' : IsOpen (Subtype.val '' S : Set (ℝ × ℂ)) := isOpen_leafCollar.isOpenMap_subtype_val S hS
  have hsub : (Subtype.val '' S : Set (ℝ × ℂ)) ⊆ leafCollar := by simp
  have := (TopManifold.isOpen_image_and_exists_chart_of_injOn hB
    (hS'.preimage e.continuous) (f := F ∘ e)
    ((hc.mono hsub).comp e.continuous.continuousOn fun _ hx => hx)
    fun a ha b hb h => e.injective (hi (hsub ha) (hsub hb) h)).1
  rwa [image_comp, image_preimage_eq _ e.surjective, image_image] at this

/-- **The meridian of a leaf and the meridians of the boundary are independent** in the complement
of the core, in a Lagrangian cobordism. -/
theorem eq_zero_of_sum_meridianClass_add_leafMeridian (hM : M.IsLagrangian)
    (P : M.InteriorPiece) {J : Fin k → ℝ × ℂ → P.space.carrier} (hJ : IsLeafModel P J)
    (s : Fin k × Fin 3) (m : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J s}))
    (hm : ∀ x, (m x).1 = M.param x) (γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s}))
    (hγ : ∀ z, (γ z).1 = leafPoint P J s (leafMeridianMap z))
    (n : ArcIndex g f → ℤ) (j : ℤ)
    (h : ∑ a, n a • firstHomologyMap m (modelMeridian a) + j • circleClass γ = 0) :
    n = 0 ∧ j = 0 := by
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  have hcont : ContinuousOn (leafPoint P J s) leafCollar :=
    (hJ.continuousOn_leafPoint s).mono leafCollar_subset
  let d : C(closedBall (0 : ℂ) 1, leafCollar) :=
    ⟨fun w => ⟨(w.1.im / 50, ((-(1 + w.1.re / 50) : ℝ) : ℂ)),
      leafMeridianDisc_mem (mem_closedBall_zero_iff.1 w.2)⟩, by fun_prop⟩
  let incl : C({y : M.carrier // y ∉ leafCore P J s}, M.carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  -- in the cobordism the meridian of the leaf bounds its disc
  have hγ0 : firstHomologyMap incl (circleClass γ) = 0 := by
    rw [firstHomologyMap_circleClass]
    exact circleClass_eq_zero_of_disc _
      ⟨fun w => leafPoint P J s (d w),
        hcont.comp_continuous (continuous_subtype_val.comp d.continuous) fun w => (d w).2⟩ hγ
  have hn : n = 0 := by
    refine funext fun a => hTM.meridianClass_independent hT n ?_ a
    have h' := congrArg (firstHomologyMap incl) h
    rw [map_add, map_sum, map_zsmul, hγ0, zsmul_zero, add_zero, map_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h'
    rw [map_zsmul, ← map_param_modelMeridian]
    exact congrArg (n b • ·) (((integralH1.map_comp_apply incl m _).symm.trans
      (congrArg (fun φ => integralH1.map φ (modelMeridian b)) (ContinuousMap.ext hm))).symm)
  refine ⟨hn, ?_⟩
  simp only [hn, Pi.zero_apply, zero_zsmul, Finset.sum_const_zero, zero_add] at h
  obtain ⟨Φ, -⟩ := hTM.exists_map
  have hΦ : Function.Injective fun y : M.carrier => (Φ y : T.carrier) :=
    Subtype.val_injective.comp Φ.injective
  let F : ℝ × ℂ → T.carrier := fun p => (Φ (leafPoint P J s p) : T.carrier)
  have hFc : ContinuousOn F leafCollar :=
    (continuous_subtype_val.comp Φ.continuous).comp_continuousOn hcont
  have hFi : InjOn F leafCollar := fun p hp p' hp' e =>
    ((hJ.leafPoint_eq_iff (leafCollar_subset hp) (leafCollar_subset hp')).1 (hΦ e)).2
  let K : Set T.carrier := range fun z => F (leafCoreMap z)
  have := T.isTopologicalManifold.1
  have hK : IsClosed K := (isCompact_range
    (hFc.comp_continuous leafCoreMap.continuous leafCoreMap_mem_leafCollar)).isClosed
  let ρ : C({y : M.carrier // y ∉ leafCore P J s}, ↥Kᶜ) :=
    ⟨fun y => ⟨(Φ y.1 : T.carrier), fun ⟨z, hz⟩ => y.2 ⟨z, hΦ hz⟩⟩, by fun_prop⟩
  let q : C(leafCollar, ℂ) :=
    ⟨fun u => 50 * (((‖u.1.2 - 1‖ - 2 : ℝ) : ℂ) + (u.1.1 : ℂ) * Complex.I), by fun_prop⟩
  refine eq_zero_of_zsmul_circleClass_eq_zero
    (BottomTopTangle.subsingleton_of_isHomologyCube hT two_ne_zero) hK
    (isOpenEmbedding_leafCollar T.isTopologicalManifold hFc hFi) ?_ q ?_ d ?_ (ρ.comp γ) ?_ j ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, leafCoreMap_mem_leafCollar z⟩, rfl⟩
  · intro u hu
    have hu' : ((‖u.1.2 - 1‖ - 2 : ℝ) : ℂ) + (u.1.1 : ℂ) * Complex.I = 0 :=
      (mul_eq_zero.1 hu).resolve_left (by norm_num)
    have hre := congrArg Complex.re hu'
    have him := congrArg Complex.im hu'
    simp at hre him
    obtain ⟨z, hz⟩ := exists_leafCoreMap_eq u.2 him (by linarith)
    exact ⟨z, congrArg F hz⟩
  · intro z
    have hz := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    show (50 : ℂ) * (((‖((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ) - 1‖ - 2 : ℝ) : ℂ) +
      (((z : ℂ).im / 50 : ℝ) : ℂ) * Complex.I) = z
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    conv_rhs => rw [← Complex.re_add_im (z : ℂ)]
    push_cast
    ring
  · exact fun z => congrArg (fun y => (Φ y : T.carrier)) (hγ z)
  · rw [← firstHomologyMap_circleClass, ← map_zsmul, h, map_zero]

end FiniteTypeFoundations

end
