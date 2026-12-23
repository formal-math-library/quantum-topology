import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VolumeDrop
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspThickPart

/-!
# Rigidity of hyperbolic structures of finite volume

An isomorphism of groups of finite covolume that is followed by an equivariant homeomorphism of
hyperbolic space, onto a group of at least the same covolume, is a conjugation by an isometry: the
natural map of Besson, Courtois and Gallot of the isomorphism covers a fundamental domain of the
target and has Jacobian at most one, so somewhere its Jacobian is one; there the equality case of
the Jacobian bound puts the boundary coupling on the graph of an isometry, which then conjugates
one action on the sphere at infinity into the other.

## Main results

* `Canon.UpperHalfSpace3.exists_formAction_eq`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_conj_of_ae_eq`
* `Canon.CuspCover.exists_conj_of_equiv`
* `Hyperbolic.CompleteStructure.exists_map_conj_eq`: on an orientable space, a complete structure
  of finite volume has a group conjugate to that of every other complete structure.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped MatrixGroups ENNReal

namespace Canon

namespace UpperHalfSpace3

/-- A form of square one whose product with the form of a point is positive is the form of a
point. -/
theorem lorentzPoint_rayPoint_of_formInner {z : Fin 4 → ℝ} {y : UpperHalfSpace3}
    (h1 : formInner z z = 1) (hy : 0 < formInner (lorentzPoint y) z) :
    lorentzPoint (rayPoint z) = z := by
  have hq : z 2 ^ 2 + z 3 ^ 2 < z 0 * z 1 := by
    simp only [formInner] at h1
    nlinarith
  have hne : z 1 ≠ 0 := fun h => by
    rw [h, mul_zero] at hq
    linarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  have hz : z ∈ timelike := by
    refine ⟨hne.lt_or_gt.resolve_left fun hneg => ?_, hq⟩
    have hm : -z ∈ timelike := ⟨by simpa using hneg, by simpa using hq⟩
    have := formInner_pos (lorentzPoint_timelike y) (isConeForm_of_timelike hm)
    simp only [formInner, Pi.neg_apply] at this hy
    linarith
  conv_rhs => rw [eq_smul_lorentzPoint hz, h1, Real.sqrt_one, one_smul]

/-- A linear map of forms that keeps their product and carries the form of one point to that of
another is the action of an isometry. -/
theorem exists_formAction_eq {x y : UpperHalfSpace3} {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ}
    (hL : ∀ a b, formInner (L a) (L b) = formInner a b) (hX : L (lorentzPoint x) = lorentzPoint y) :
    ∃ g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, formAction g = L := by
  have hpt : ∀ p, lorentzPoint (rayPoint (L (lorentzPoint p))) = L (lorentzPoint p) := fun p =>
    lorentzPoint_rayPoint_of_formInner (y := y) (by rw [hL, formInner_lorentzPoint_self])
      (by rw [← hX, hL, formInner_lorentzPoint]; exact Real.cosh_pos _)
  set f : UpperHalfSpace3 → UpperHalfSpace3 := fun p => rayPoint (L (lorentzPoint p)) with hf
  have hiso : ∀ p q, dist (f p) (f q) = dist p q := fun p q => by
    have h := formInner_lorentzPoint (f p) (f q)
    rw [hf, hpt, hpt, hL, formInner_lorentzPoint] at h
    exact (Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h).symm
  have hinj : Function.Injective (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) :=
    (injective_iff_map_eq_zero _).2 fun a ha => by
      obtain ⟨u, hu⟩ := exists_isFrame x
      have h0 : ∀ b, formInner b a = 0 := fun b => by
        rw [← hL, show L a = 0 from ha]
        simp [formInner]
      rw [hu.expand a]
      simp [h0]
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj (lorentzPoint q)
    have hw' : L w = lorentzPoint q := hw
    refine ⟨rayPoint w, ?_⟩
    have hp : lorentzPoint (rayPoint w) = w :=
      lorentzPoint_rayPoint_of_formInner (y := x) (by rw [← hL, hw', formInner_lorentzPoint_self])
        (by rw [← hL, hX, hw', formInner_lorentzPoint]; exact Real.cosh_pos _)
    show rayPoint (L (lorentzPoint (rayPoint w))) = q
    rw [hp, hw']
    simpa using rayPoint_smul_lorentzPoint one_pos q
  let g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
    { Equiv.ofBijective f ⟨fun p q h => dist_eq_zero.1 (by rw [← hiso, h, dist_self]), hsurj⟩ with
      isometry_toFun := Isometry.of_dist_eq hiso }
  refine ⟨g, ContinuousLinearMap.coe_injective (formMap_ext fun p => ?_)⟩
  show formAction g (lorentzPoint p) = L (lorentzPoint p)
  rw [formAction_lorentzPoint]
  exact hpt p

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- A coupling on the graph of a map of forms that keeps their product makes the homomorphism the
conjugation by the isometry of that map. -/
theorem IsBoundaryCoupling.exists_conj_of_ae_eq (hP : IsBoundaryCoupling φ P)
    {x y : UpperHalfSpace3} {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ}
    (hX : L (lorentzPoint x) = lorentzPoint y) (hL : ∀ a b, formInner (L a) (L b) = formInner a b)
    (h : ∀ᵐ z ∂P, ∀ a, formInner (lorentzPoint x) a = 0 →
      formRatio y (L a) z.2 = formRatio x a z.1) :
    ∃ g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, ∀ γ : Γ, φ γ = g * γ.1 * g⁻¹ := by
  obtain ⟨g, hg⟩ := exists_formAction_eq hL hX
  refine ⟨g, ?_⟩
  obtain ⟨u, hu⟩ := exists_isFrame x
  -- the coupling lives on the graph
  have hgraph : ∀ᵐ z ∂P, g • z.1 = z.2 := by
    filter_upwards [h] with z hz
    set θ := z.1
    set η := z.2
    have hd := θ.formInner_pos x
    have hc := η.formInner_pos y
    set d := formInner (lorentzPoint x) θ.1
    set c := formInner (lorentzPoint y) η.1
    have hkey : ∀ a, formInner (L a) η.1 = formInner a (formAction g⁻¹ η.1) := fun a => by
      conv_rhs => rw [← hL, ← hg, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      rw [hg]
    have hξ : formAction g⁻¹ η.1 = (c / d) • θ.1 := by
      conv_lhs => rw [hu.expand (formAction g⁻¹ η.1)]
      conv_rhs => rw [hu.expand θ.1]
      rw [smul_sub, Finset.smul_sum, smul_smul, ← hkey, hX, div_mul_cancel₀ _ hd.ne']
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← hkey]
      congr 1
      have := hz _ (hu.orthogonal i)
      simp only [formRatio] at this
      rw [div_eq_div_iff hc.ne' hd.ne'] at this
      field_simp
      linarith
    refine IdealSphere.smul_eq_of_formAction_eq (k := d / c) (div_ne_zero hd.ne' hc.ne') ?_
    have h2 := congrArg (formAction g) hξ
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self, _root_.map_smul] at h2
    rw [h2, smul_smul, div_mul_div_cancel₀ hc.ne', div_self hd.ne', one_smul]
  intro γ
  have hS : MeasurableSet {z : IdealSphere × IdealSphere | g • z.1 = z.2} :=
    (isClosed_eq ((continuous_const_smul g).comp continuous_fst) continuous_snd).measurableSet
  have hm : Continuous fun z : IdealSphere × IdealSphere => (γ.1 • z.1, φ γ • z.2) := by fun_prop
  have h2 : ∀ᵐ z ∂P.map (fun z => (γ.1 • z.1, φ γ • z.2)), g • z.1 = z.2 := by
    rw [hP.map_smul]
    exact (withDensity_absolutelyContinuous P _).ae_le hgraph
  rw [ae_map_iff (p := fun z => g • z.1 = z.2) hm.measurable.aemeasurable hS] at h2
  have h3 : ∀ᵐ z ∂P, (g * γ.1) • z.1 = (φ γ * g) • z.1 := by
    filter_upwards [hgraph, h2] with z h1 h2
    rw [mul_smul, mul_smul, h1]
    exact h2
  have h4 : ∀ᵐ θ ∂visualMeasure, (g * γ.1) • θ = (φ γ * g) • θ := by
    rw [← hP.map_fst, ae_map_iff (p := fun θ => (g * γ.1) • θ = (φ γ * g) • θ)
      measurable_fst.aemeasurable
      (isClosed_eq (continuous_const_smul _) (continuous_const_smul _)).measurableSet]
    exact h3
  have h5 := Continuous.ae_eq_iff_eq visualMeasure (continuous_const_smul (g * γ.1))
    (continuous_const_smul (φ γ * g)) |>.1 h4
  have h6 : (φ γ * g)⁻¹ * (g * γ.1) = 1 := IdealSphere.eq_one_of_forall_smul_eq fun θ => by
    rw [mul_smul, congrFun h5 θ, inv_smul_smul]
  rw [inv_mul_eq_one] at h6
  rw [← h6, mul_inv_cancel_right]

end UpperHalfSpace3

open UpperHalfSpace3

variable {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

/-- **Rigidity.** An isomorphism from a group with a cusp cover onto a uniformizing group of at
least the same, finite covolume, followed by an equivariant homeomorphism, is a conjugation by an
isometry. -/
theorem CuspCover.exists_conj_of_equiv [Finite ι] (C : CuspCover Γ ι) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hΓ : IsUniformizingGroup Γ X)
    (hΔ : IsUniformizingGroup Δ Y)
    {s D : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (hsf : hyperbolicMeasure s ≠ ⊤) (hD : IsFundamentalDomain Δ D hyperbolicMeasure)
    (hle : hyperbolicMeasure s ≤ hyperbolicMeasure D) (hDf : hyperbolicMeasure D ≠ ⊤)
    (θ : Γ ≃* Δ) (F₀ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3)
    (hF₀ : ∀ (γ : Γ) p, F₀ (γ • p) = θ γ • F₀ p) :
    ∃ g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, ∀ γ : Γ, (θ γ).1 = g * γ.1 * g⁻¹ := by
  have := hΓ.countable
  have hΔ' := hΔ.of_le (inf_le_left : Δ ⊓ toIsometryEquiv.range ≤ Δ)
  obtain ⟨D', -, hD'⟩ := hΔ'.exists_isFundamentalDomain
  have hD'f := hΔ.measure_inf_range_ne_top hD hDf hD'
  set φ : Γ →* Δ := θ.toMonoidHom with hφdef
  set ψ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := Δ.subtype.comp φ
  have hφ : Function.Surjective φ := θ.surjective
  have he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x) := hF₀
  obtain ⟨P, hP⟩ := exists_isBoundaryCoupling hΓ ψ
  obtain ⟨s₀, hs₀m, hs₀u⟩ := hΓ.exists_measurableSet_existsUnique
  have hs₀ : IsFundamentalDomain Γ s₀ hyperbolicMeasure := .mk' hs₀m.nullMeasurableSet hs₀u
  have hs₀f : hyperbolicMeasure s₀ ≠ ⊤ := by rwa [← hs.measure_eq hs₀]
  have hat : ∀ x, NullSingletonClass (targetMeasure P x) :=
    hP.noAtoms_targetMeasure hΓ hs₀ hs₀f fun S hS hne => by
      obtain ⟨δ, η, hη, hδ⟩ :=
        hΔ'.no_finite_orbit_of_measure_ne_top (fun δ => δ.2.2) hD' hD'f S hS hne
      obtain ⟨γ, hγ⟩ := hφ ⟨δ.1, δ.2.1⟩
      exact ⟨γ, η, hη, by
        rw [MonoidHom.comp_apply, hγ]
        exact hδ⟩
  obtain ⟨F, hF, heF⟩ := hP.exists_barycentreMap hat
  have hsm := hP.contDiffOn_coneLift hat hF
  have hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y := fun x y h => ⟨1, F₀.injective h⟩
  have hcore : ∀ z ∉ Set.range F₀, ∀ T : ℝ, ∃ (i : ι) (δ : Δ), i ∉ (Set.univ : Set ι) ∧
      ∃ V ∈ 𝓝 z, V ∩ Set.range F₀ ⊆
        (fun x => δ.1 (F₀ x)) '' {x | T < ((C.frame i)⁻¹ • x).height} :=
    fun z hz => absurd (F₀.surjective z) hz
  have hK : ∀ T : ℝ, ∃ L : Set UpperHalfSpace3, IsCompact L ∧ ∀ z, ∃ δ : Δ,
      δ.1 z ∈ L ∨ ∃ i ∈ (Set.univ : Set ι),
        δ.1 z ∈ F₀ '' {x | T < ((C.frame i)⁻¹ • x).height} := by
    intro T
    obtain ⟨Q, hQ, hcov⟩ := C.exists_isCompact_or_high T
    refine ⟨F₀ '' Q, hQ.image F₀.continuous, fun z => ?_⟩
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov (F₀.symm z)
    · exact ⟨θ γ, .inl ⟨_, hγ, by rw [hF₀, Homeomorph.apply_symm_apply]; rfl⟩⟩
    · exact ⟨θ γ, .inr ⟨i, trivial, _, hi, by rw [hF₀, Homeomorph.apply_symm_apply]; rfl⟩⟩
  have hcover : hyperbolicMeasure D ≤ hyperbolicMeasure (F '' s₀) :=
    C.measure_le_of_collapse hΔ φ hφ F₀.isLocalHomeomorph he₀ hfib
      F₀.surjective.denseRange
      (fun z hz T => absurd (F₀.surjective z) hz)
      univ hK (continuous_of_continuousOn_coneLift hsm.continuousOn) heF
      (fun i ε hε => C.exists_collar hΔ hD' hD'f φ hφ F₀.isLocalHomeomorph he₀ hfib hcore hP hat
        hF i hε)
      (fun x => (hs₀u x).exists) hD
  -- somewhere the Jacobian is one
  have hjac : ∀ x, |liftJacobian F x| ≤ 1 ∧ (|liftJacobian F x| = 1 →
      ∃ g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, ∀ γ : Γ, ψ γ = g * γ.1 * g⁻¹) := fun x => by
    have := hP.isProbabilityMeasure_targetMeasure x
    have := hat x
    obtain ⟨hX, hL⟩ := hP.fderiv_coneLift_spec hat hF x
    obtain ⟨hle, heq⟩ := hP.det_linearised_le hX hL
    exact ⟨hle, fun h => hP.exists_conj_of_ae_eq hX (heq h).1 (heq h).2⟩
  by_contra hcon
  have hlt : ∀ x, |liftJacobian F x| < 1 := fun x =>
    (hjac x).1.lt_of_ne fun h => hcon ((hjac x).2 h)
  have hpos : hyperbolicMeasure s₀ ≠ 0 := fun h0 =>
    (hyperbolicMeasure_pos_of_isOpen isOpen_univ univ_nonempty).ne' <| by
      rw [hs₀.measure_eq_tsum univ]
      simp [h0]
  have hstrict : ∫⁻ p in s₀, ENNReal.ofReal |liftJacobian F p| ∂hyperbolicMeasure <
      ∫⁻ _ in s₀, 1 ∂hyperbolicMeasure := by
    refine lintegral_strict_mono (by simpa using hpos) aemeasurable_const ?_
      (Eventually.of_forall fun p => ?_)
    · exact ne_top_of_le_ne_top hs₀f ((lintegral_mono fun p =>
        ENNReal.ofReal_le_one.2 (hjac p).1).trans (by simp))
    · exact (ENNReal.ofReal_lt_one).2 (hlt p)
  refine (lt_self_iff_false (hyperbolicMeasure s)).1 ?_
  calc hyperbolicMeasure s ≤ hyperbolicMeasure (F '' s₀) := hle.trans hcover
    _ ≤ _ := hyperbolicMeasure_image_le_lintegral hsm hs₀m
    _ < _ := hstrict
    _ = hyperbolicMeasure s := by rw [hs.measure_eq hs₀]; simp

end Canon

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- **Rigidity of complete structures.** On an orientable space the group of any complete structure
is a conjugate of that of a structure of finite volume, by one isometry. -/
theorem exists_map_conj_eq (S S' : CompleteStructure X) (hX : Canon.IsOrientableManifold 3 X)
    (hS : S.volume < ⊤) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      S'.Γ = S.Γ.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  obtain ⟨D, -, hD, hDf⟩ :=
    S'.exists_isFundamentalDomain_ne_top (S.volume_lt_top_of_isOrientableManifold S' hX hS)
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.exists_cuspCover hX hS
  obtain ⟨θ, F₀, hF₀⟩ :=
    S.isUniformizingGroup.exists_mulEquiv_homeomorph S'.isUniformizingGroup
  have hle := (S'.volume_eq_hyperbolicMeasure hD).symm.trans
    ((S.volume_eq_of_isOrientableManifold S' hX hS).trans (S.volume_eq_hyperbolicMeasure hs))
  obtain ⟨g, hg⟩ := C.exists_conj_of_equiv S.isUniformizingGroup S'.isUniformizingGroup
    hs hsf hD hle.ge hDf θ F₀ hF₀
  refine ⟨isometryGroupEquiv.symm g, ?_⟩
  ext γ
  rw [Subgroup.mem_map]
  constructor
  · intro hγ
    obtain ⟨δ, hδ⟩ := θ.surjective (otherGroupEquiv S'.Γ ⟨γ, hγ⟩)
    refine ⟨((otherGroupEquiv S.Γ).symm δ).1, ((otherGroupEquiv S.Γ).symm δ).2, ?_⟩
    apply isometryGroupEquiv.injective
    show isometryGroupEquiv (_ * _ * _) = _
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    have h1 : isometryGroupEquiv ((otherGroupEquiv S.Γ).symm δ).1 = δ.1 :=
      congrArg Subtype.val ((otherGroupEquiv S.Γ).apply_symm_apply δ)
    rw [h1]
    exact (hg δ).symm.trans (congrArg Subtype.val hδ)
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨⟨γ', hγ'⟩, hγ''⟩ :=
      (otherGroupEquiv S'.Γ).surjective (θ (otherGroupEquiv S.Γ ⟨β, hβ⟩))
    convert hγ' using 1
    apply isometryGroupEquiv.injective
    show isometryGroupEquiv (_ * _ * _) = _
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact (hg (otherGroupEquiv S.Γ ⟨β, hβ⟩)).symm.trans (congrArg Subtype.val hγ'').symm

end Hyperbolic.CompleteStructure

end
