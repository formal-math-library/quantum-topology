/-
A fibred knot of the 3-sphere is the regular zero set of a smooth function with regular angle.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Knot.CrowellMurasugi.Proofs.InducedBundle
import Canon.Lemmas.FloerApplications.KnotFibred.BindingFunction
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Irreducible
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Knot.Fibred
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Manifold3.Stallings.Proofs

/-!
# The smooth open book of a fibred knot

The group of a fibred knot of the 3-sphere has finitely generated commutator subgroup, so by
Stallings the exterior of a tube is a smooth bundle over the circle that turns once around the
meridian.  Capped off in the tube it gives a smooth complex function on the sphere that vanishes
exactly on the knot, with onto differential there and regular angle elsewhere.

## Main results

* `FarFloer.FibredDetection.exists_bindingFunction_of_isFibred`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A smooth bundle of the exterior of a tube of a knot over the circle of degree `1` or `-1` on
the meridian gives a smooth function with zero set the knot and regular angle. -/
theorem exists_bindingFunction_of_isSmoothSurfaceBundle (T : Tube L)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
      (Subtype.val : ↥T.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hret : ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.exterior,
      (∀ x : ↥T.exterior, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.exterior)
    {p : C(↥T.exterior, Circle)} (hp : Manifold3.IsSmoothSurfaceBundle p) {d : ℤ}
    (hd : d = 1 ∨ d = -1)
    (hdeg : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + d * (2 * Real.pi) ∧
      ∀ (s : ℝ) (h : T 0 (0, Complex.exp (s * Complex.I)) ∈ T.exterior),
        Circle.exp (θ s) = p ⟨_, h⟩) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, f x = 0 ↔ x ∈ L.carrier) ∧
      (∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x)) ∧
      ∀ x, f x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
        (conj (f x) * mvfderiv (𝓡 3) f x v).im ≠ 0 := by
  classical
  obtain ⟨c, hcn, hcim, hcexp⟩ := exists_signedConj hd
  have hd0 : (d : ℝ) ≠ 0 := by rcases hd with rfl | rfl <;> simp
  set r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.exterior := fun y =>
    if h : y ∈ T.exterior then ⟨y, h⟩ else ⟨T 0 (0, 1), T.apply_mem_exterior_iff.2 (by simp)⟩
    with hr
  have hrx : ∀ x : ↥T.exterior, r x = x := fun x => by simp [hr, x.2]
  set P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun y => c (p (r y) : ℂ) with hP
  have hpc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (p y : ℂ) :=
    Circle.contMDiff_of_trivializations (n := 3) (J := 𝓡∂ 2) fun b => by
      obtain ⟨F, i₁, i₂, -, e, he, hes, -⟩ := hp b
      exact ⟨F, i₁, i₂, e, he, hes⟩
  have hPon : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ P T.exterior :=
    (c.contMDiff.comp hpc).comp_contMDiffOn (hret r hrx)
  set g : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => T 0 (q.1, Complex.exp q.2) with hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g := (T.contMDiff_self 0).comp
    (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.cexp (𝕜 := ℝ))))
  have hexp : MapsTo g {q | 0 ≤ q.2.re} T.exterior := fun q hq =>
    T.apply_mem_exterior_iff.2 (by rw [Complex.norm_exp]; exact Real.one_le_exp hq)
  have hPg : ContDiffOn ℝ ∞ (fun q => P (g q)) {q : ℝ × ℂ | 0 ≤ q.2.re} :=
    contMDiffOn_iff_contDiffOn.1 (hPon.comp hgs.contMDiffOn hexp)
  have hcurve : ∀ x ∈ T.exterior, ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, γ 0 = x ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ∧ (∀ s, γ s ∈ T.exterior) ∧
      ∃ δ : ℂ, (conj (P x) * δ).im ≠ 0 ∧ HasDerivAt (fun s => P (γ s)) δ 0 := fun x hx => by
    obtain ⟨F, _, _, _, e, hb, -, hes⟩ := hp (p ⟨x, hx⟩)
    have hxs : (⟨x, hx⟩ : ↥T.exterior) ∈ e.source := e.mem_source.2 hb
    set q : ℝ → Circle × F := fun s => (Circle.exp s * p ⟨x, hx⟩, (e ⟨x, hx⟩).2) with hq
    have hq0 : q 0 = e ⟨x, hx⟩ := Prod.ext (by simp [hq, e.coe_fst hxs]) rfl
    have hqs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 2)) ∞ q :=
      ((contMDiff_mul_right (a := p ⟨x, hx⟩)).comp (contMDiff_circleExp.of_le le_top)).prodMk
        contMDiff_const
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ e.target :=
      hqs.continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hq0 ▸ e.toOpenPartialHomeomorph.map_source hxs))
    refine ⟨fun s => (e.toOpenPartialHomeomorph.symm (q s)).1, ?_, ?_,
      fun s => (e.toOpenPartialHomeomorph.symm (q s)).2, c (Complex.I * p ⟨x, hx⟩), ?_, ?_⟩
    · simp only [hq0]
      rw [show e.toOpenPartialHomeomorph.symm (e ⟨x, hx⟩) = ⟨x, hx⟩ from
        e.toOpenPartialHomeomorph.left_inv hxs]
    · exact ((hval _).comp 0 (((hes _ hev.self_of_nhds).contMDiffAt
        (e.open_target.mem_nhds hev.self_of_nhds)).comp 0 (hqs 0))).mdifferentiableAt (by simp)
    · have hPx : P x = c (p ⟨x, hx⟩ : ℂ) := by simp [hP, hr, hx]
      rw [hPx, hcim, mul_left_comm, Complex.conj_mul', Circle.norm_coe]
      simpa using hd0
    · have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * (p ⟨x, hx⟩ : ℂ))
          (Complex.I * p ⟨x, hx⟩) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const
          (p ⟨x, hx⟩ : ℂ)
      refine (c.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      have hps : p (e.toOpenPartialHomeomorph.symm (q s)) = (q s).1 := by
        rw [← e.coe_fst (e.toOpenPartialHomeomorph.map_target hs)]
        exact congrArg Prod.fst (e.toOpenPartialHomeomorph.right_inv hs)
      simp only [hq] at hps
      simp only [hP, hrx, Function.comp_apply, hq]
      rw [hps, Circle.coe_mul, Circle.coe_exp]
  have hsubE : T.closedTubeᶜ ⊆ T.exterior := fun x hx h =>
    hx (by rw [T.closedTube_eq]; exact Or.inl h)
  obtain ⟨θ, hθ, hθd, hθe⟩ := hdeg
  refine exists_bindingFunction T hPon.continuousOn
    (fun x _ => (hcn _).trans (Circle.norm_coe _)) (hPon.mono hsubE) (fun x hx => ?_) hPg
    (fun q hq => ?_) ⟨fun s => (d : ℝ) * θ s, hθ.const_mul _, ?_, fun s => ?_⟩
  · obtain ⟨γ, rfl, hγd, -, δ, hδ, hPd⟩ := hcurve x (hsubE hx)
    have hPx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) P (γ 0) :=
      ((hPon _ (hsubE hx)).contMDiffAt (mem_of_superset
        (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx) hsubE)).mdifferentiableAt
        (by simp)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), ?_⟩
    have h := mfderiv_comp (0 : ℝ) hPx hγd
    rw [mfderiv_eq_fderiv, (show HasDerivAt (P ∘ γ) δ 0 from hPd).hasFDerivAt.fderiv] at h
    have e : mvfderiv (𝓡 3) P (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)) = δ :=
      ((congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h).symm).trans (one_smul ℝ δ)
    rwa [e]
  · have hqC : q ∈ {q : ℝ × ℂ | 0 ≤ q.2.re} := show 0 ≤ q.2.re from hq.ge
    obtain ⟨u, hu0, hus, hur⟩ := Manifold.exists_contMDiffAt_rightInverse (by simp) (hgs q)
      (T.bijective_mfderiv_log 0 q)
    obtain ⟨γ, hγ0, hγd, hγe, δ, hδ, hPd⟩ := hcurve (g q) (hexp hqC)
    have hσd : DifferentiableAt ℝ (fun s => u (γ s)) 0 :=
      mdifferentiableAt_iff_differentiableAt.1
        ((show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) u (γ 0) from
          hγ0.symm ▸ hus.mdifferentiableAt (by simp)).comp 0 hγd)
    have hσ0 : u (γ 0) = q := by rw [hγ0, hu0]
    have hgσ : ∀ᶠ s in 𝓝 (0 : ℝ), g (u (γ s)) = γ s :=
      (hγ0 ▸ hγd.continuousAt.tendsto).eventually hur
    have hσC : ∀ᶠ s in 𝓝 (0 : ℝ), u (γ s) ∈ {q : ℝ × ℂ | 0 ≤ q.2.re} := by
      filter_upwards [hgσ] with s hs
      have h1 : g (u (γ s)) ∈ T.exterior := by rw [hs]; exact hγe s
      replace h1 := T.apply_mem_exterior_iff.1 h1
      rwa [Complex.norm_exp, Real.one_le_exp_iff] at h1
    have hσ' := hσd.hasDerivAt
    refine ⟨deriv (fun s => u (γ s)) 0, ?_, ?_⟩
    · refine IsLocalMin.hasDerivAt_eq_zero (f := fun s => (u (γ s)).2.re) (a := (0 : ℝ)) ?_ ?_
      · filter_upwards [hσC] with s hs
        rw [hσ0, hq]
        exact hs
      · exact (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hσ'
    · have hb' : DifferentiableWithinAt ℝ (fun q => P (g q)) {q : ℝ × ℂ | 0 ≤ q.2.re}
          (u (γ 0)) := by
        rw [hσ0]
        exact (hPg.differentiableOn (by simp)) q hqC
      have h1 := hb'.hasFDerivWithinAt.comp_hasDerivAt (0 : ℝ) hσ' hσC
      have h2 : HasDerivAt (fun s => P (g (u (γ s)))) δ 0 :=
        hPd.congr_of_eventuallyEq (hgσ.mono fun s hs => congrArg P hs)
      have e := h1.unique h2
      rw [hσ0] at e
      rw [e]
      exact hδ
  · rcases hd with rfl | rfl
    · simp [hθd]
    · simp [hθd]
      ring
  · have hs : T 0 (0, Complex.exp (s * Complex.I)) ∈ T.exterior :=
      T.apply_mem_exterior_iff.2 (by rw [Complex.norm_exp_ofReal_mul_I])
    rw [← hcexp, ← Circle.coe_exp (θ s), hθe s hs]
    simp [hP, hr, hs]

/-- **A fibred knot is a regular zero set.**  For a fibred knot of the 3-sphere some smooth
complex function on the sphere vanishes exactly on the knot, has onto differential there and
regular angle elsewhere. -/
theorem exists_bindingFunction_of_isFibred
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsFibred K) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, f x = 0 ↔ x ∈ K.carrier) ∧
      (∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x)) ∧
      ∀ x, f x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
        (conj (f x) * mvfderiv (𝓡 3) f x v).im ≠ 0 := by
  obtain ⟨q, hq⟩ := id hK
  obtain ⟨y', -⟩ := hq.surjective 1
  let y : ↥K.complement := ⟨y'.1, y'.2⟩
  have h := hK.fg_commutator y
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨Ψ, hΨ⟩ := hk.exists_mapDiffeo_sphere
  have hcar : Ψ.toHomeomorph '' K.carrier = k.toSphere.carrier := by
    rw [← hΨ, Link.carrier_mapDiffeo]
    rfl
  let E : ↥K.complement ≃ₜ ↥k.toSphere.complement :=
    Ψ.toHomeomorph.subtype fun z => by
      show z ∉ K.carrier ↔ Ψ.toHomeomorph z ∉ k.toSphere.carrier
      rw [← hcar, Ψ.toHomeomorph.injective.mem_set_image]
  obtain ⟨x⟩ := (pathConnectedSpace_compl_range k).nonempty
  obtain ⟨e₀⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere k x (E y)
  have hx : (commutator (FundamentalGroup ↥(range (k 0))ᶜ x)).FG :=
    ((MulEquiv.ofBijective (FundamentalGroup.map E y)
      (FundamentalGroup.map_homeomorph_bijective E y)).trans e₀).fg_commutator h
  let c : ↥k.complement ≃ₜ ↥(range (k 0))ᶜ :=
    Homeomorph.setCongr (congrArg (·ᶜ) (carrier_eq_range_of_knot k))
  let u : ↥k.complement := c.symm x
  have hu : (commutator (FundamentalGroup ↥k.complement u)).FG :=
    (MulEquiv.ofBijective (FundamentalGroup.map c.symm x)
      (FundamentalGroup.map_homeomorph_bijective c.symm x)).fg_commutator hx
  obtain ⟨μ, hμ, -⟩ := k.exists_forall_componentLinkingHom_eq u
  have hℓ : Function.Surjective (k.componentLinkingHom 0 u) := fun z => by
    rcases hμ 0 with h1 | h1
    · exact ⟨μ 0 ^ z.toAdd, by rw [map_zpow, h1]; exact Multiplicative.toAdd.injective (by simp)⟩
    · exact ⟨μ 0 ^ (-z.toAdd), by
        rw [map_zpow, h1]; exact Multiplicative.toAdd.injective (by simp)⟩
  have hcyc : IsCyclic (Abelianization (FundamentalGroup ↥k.complement u)) := by
    have := isCyclic_abelianization_fundamentalGroup_compl_range k (c u)
    let e : FundamentalGroup ↥k.complement u ≃* FundamentalGroup ↥(range (k 0))ᶜ (c u) :=
      MulEquiv.ofBijective (FundamentalGroup.map (c : C(↥k.complement, ↥(range (k 0))ᶜ)) u)
        (FundamentalGroup.map_homeomorph_bijective c u)
    exact isCyclic_of_surjective e.abelianizationCongr.symm e.abelianizationCongr.symm.surjective
  have hprod : (∏ i, k.componentLinkingHom i u).ker.FG := by
    rw [Fin.prod_univ_one, MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hℓ]
    exact hu
  obtain ⟨T, hT⟩ := Tube.exists_forall_coreFrameDet_pos k
  obtain ⟨hirr, x₁, φ, hsurj, hfg, h2, hmer⟩ := T.exists_exteriorHom one_pos u hprod
  have := CrowellMurasugi.pathConnectedSpace_exterior_toSphere T
  have : CompactSpace ↥T.toSphere.exterior :=
    isCompact_iff_compactSpace.1 T.toSphere.isCompact_exterior
  obtain ⟨cs, hm, hval, hret⟩ := T.toSphere.exists_linkExteriorAtlas
  obtain ⟨p, hp, -, ⟨e, he⟩, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hirr x₁ φ hsurj hfg h2
  have hmem : ∀ s : ℝ, T.toSphere 0 (0, Complex.exp (s * Complex.I)) ∈ T.toSphere.exterior :=
    fun s => T.toSphere.boundaryTorus_subset_exterior 0
      (T.toSphere.apply_mem_boundaryTorus_iff.2 ⟨rfl, Complex.norm_exp_ofReal_mul_I s⟩)
  obtain ⟨d, hd, hθ⟩ := Circle.exists_common_turn p x₁ φ e he
    (fun (_ : Fin 1) s => (⟨_, hmem s⟩ : T.toSphere.exterior))
    (fun _ => ((T.toSphere.continuous 0).comp (by fun_prop)).subtype_mk _)
    (fun _ s => by
      simp only [Subtype.mk.injEq]
      congr 2
      push_cast
      rw [add_mul, Complex.exp_periodic])
    fun i z γ hγ δ => by
      have h1 := hmer 0 z γ (fun s => congrArg Subtype.val (hγ s)) δ
      rw [Real.sign_of_pos (hT 0)] at h1
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      exact_mod_cast h1
  obtain ⟨f, hf, hf0, hfsub, hfreg⟩ := exists_bindingFunction_of_isSmoothSurfaceBundle
    T.toSphere hval hret hp hd ((hθ 0).imp fun θ h => ⟨h.1, h.2.1, fun s _ => h.2.2 s⟩)
  have hd' : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (f ∘ Ψ) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (Ψ x)).comp (mfderiv (𝓡 3) (𝓡 3) Ψ x) := fun x =>
    mfderiv_comp x (hf.mdifferentiableAt (by simp)) (Ψ.contMDiff.mdifferentiableAt (by simp))
  have honto : ∀ x, Function.Surjective (mfderiv (𝓡 3) (𝓡 3) Ψ x) := fun x =>
    (Ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective
  refine ⟨f ∘ Ψ, hf.comp Ψ.contMDiff, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Function.comp_apply, hf0, ← hcar]
    exact Ψ.toHomeomorph.injective.mem_set_image
  · rw [hd' x]
    exact (hfsub _ hx).comp (honto x)
  · obtain ⟨v, hv⟩ := hfreg _ hx
    obtain ⟨w, rfl⟩ := honto x v
    refine ⟨w, ?_⟩
    rwa [show mvfderiv (𝓡 3) (f ∘ Ψ) x w =
      mvfderiv (𝓡 3) f (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x w) from
      congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℂ => A w) (hd' x)]

end FarFloer.FibredDetection
