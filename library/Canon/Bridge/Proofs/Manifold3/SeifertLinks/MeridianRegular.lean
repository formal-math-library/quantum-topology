import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MeridianBase
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.WindingHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresComplement
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Meridian fibres about one circle leave no exceptional fibre

Let the complement of the core of a tube of the sphere be fibred over a plane with the meridians
as fibres near the core.  A function on the plane with one zero, at the image of a fibre of type
`(p, q)`, winds a multiple of `q` times along the meridians of this fibre and of the core.  These
normally generate the group of the complement of the two circles, and some loop winds once: so
`q = 1` and every fibre is regular.

## Main results

* `Manifold3.SeifertFibration.mem_regularPart_of_meridians`: every fibre is regular.
* `Manifold3.SeifertFibration.exists_regular_plane_of_meridians`: meridian fibres about the cores
  of some tubes: there is one tube, no exceptional fibre, and the base is a plane.
-/

noncomputable section

open Set Topology Metric Function
open Canon
open scoped unitInterval Real

namespace Manifold3

namespace SeifertFibration

/-- A function without zeros on the punctured plane winds, along the `q`th power of a loop, a
multiple of `q` times. -/
private theorem exists_logChange_pow_eq {G : ℂ → ℂ} (hG : ContinuousOn G {0}ᶜ)
    (h0 : ∀ z, z ≠ 0 → G z ≠ 0) (q : ℕ) {v : I → ℂ} (hv : Continuous v) (hv0 : ∀ t, v t ≠ 0)
    (hloop : v 0 = v 1) :
    ∃ k : ℤ, Complex.logChange (fun t => G (v t ^ q)) = k * q * (2 * π * Complex.I) := by
  obtain ⟨L, hL, hLexp⟩ := CircleLog.exists_continuous_log (fun z : ℂ => G (Complex.exp z))
    (hG.comp_continuous Complex.continuous_exp fun z => Complex.exp_ne_zero z)
    fun z => h0 _ (Complex.exp_ne_zero z)
  obtain ⟨ℓ, hℓ, hℓexp⟩ := Complex.exists_continuous_log_of_ne_zero hv hv0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ℓ 1 = ℓ 0 + m * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [hℓexp, hℓexp, hloop])
  have hstep : ∀ z, ∃ d : ℤ, L (z + 2 * π * Complex.I) - L z = d * (2 * π * Complex.I) := fun z =>
    Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_sub, hLexp, hLexp, Complex.exp_periodic z,
        div_self (h0 _ (Complex.exp_ne_zero z))])
  obtain ⟨d, hd⟩ := hstep 0
  have hper : Function.Periodic (fun z => L z - d * z) (2 * π * Complex.I) := fun z => by
    have := Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun w => L (w + 2 * π * Complex.I) - L w) (by fun_prop) hstep z 0
    rw [hd] at this
    linear_combination this
  refine ⟨m * d, ?_⟩
  rw [Complex.logChange_eq (ℓ := fun t => L ((q : ℂ) * ℓ t)) (by fun_prop) fun t => by
    rw [hLexp, Complex.exp_nat_mul, hℓexp]]
  have h := hper.int_mul ((q : ℤ) * m) ((q : ℂ) * ℓ 0)
  rw [hm, mul_add]
  rw [show (q : ℂ) * ℓ 0 + (((q : ℤ) * m : ℤ) : ℂ) * (2 * π * Complex.I) =
    (q : ℂ) * ℓ 0 + (q : ℂ) * (m * (2 * π * Complex.I)) by push_cast; ring] at h
  push_cast at h ⊢
  linear_combination h

variable {U : Set SphereThree}

/-- The set over a connected set of fibres is connected. -/
private theorem isPreconnected_preimage_fibreMk (S : SeifertFibration ↥U)
    {T : Set (Quotient S.fibres)} (hT : IsPreconnected T) :
    IsPreconnected (S.fibreMk ⁻¹' T) := by
  rintro u v hu hv huv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  obtain ⟨b, hb, ⟨a, hau, rfl⟩, a', hav, he⟩ := hT _ _ (S.isOpenMap_fibreMk u hu)
    (S.isOpenMap_fibreMk v hv) (fun b hb => by
      obtain ⟨z, rfl⟩ := S.fibreMk_surjective b
      exact (huv hb).imp (mem_image_of_mem _) (mem_image_of_mem _))
    ⟨_, hx, x, hxu, rfl⟩ ⟨_, hy, y, hyv, rfl⟩
  obtain ⟨e⟩ := S.nonempty_fibre_homeomorph a
  have hF : IsPreconnected {z | S.fibres.r z a} := by
    have : PreconnectedSpace {z | S.fibres.r z a} :=
      ⟨by simpa using isPreconnected_univ.image e.symm e.symm.continuous.continuousOn⟩
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hsub : {z | S.fibres.r z a} ⊆ S.fibreMk ⁻¹' T := fun z hz => by
    rw [mem_preimage, S.fibreMk_eq_iff.2 hz]
    exact hb
  obtain ⟨z, hz, hzuv⟩ := hF u v hu hv (hsub.trans huv) ⟨a, S.fibres.refl a, hau⟩
    ⟨a', S.fibreMk_eq_iff.1 he, hav⟩
  exact ⟨z, hsub hz, hzuv⟩

/-- **Meridian fibres about one circle and a plane as base: every fibre is regular.** -/
theorem mem_regularPart_of_meridians {g : Circle × ℂ → SphereThree} (hg : IsOpenEmbedding g)
    (hU : U = (range fun w => g (w, 0))ᶜ) (S : SeifertFibration ↥U)
    (hs : S.HasLinearShell g 0 1 (Ioo 0 2)) (hB : Nonempty (Quotient S.fibres ≃ₜ ℂ)) (x : ↥U) :
    S.fibreMk x ∈ S.regularPart := by
  classical
  obtain ⟨Φ⟩ := hB
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hUo : IsOpen U := hU ▸ (isCompact_range
    (hg.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  -- a radius about the core which stays off the fibre of `x`
  have hC : IsCompact (Subtype.val '' {z : ↥U | S.fibres.r z x}) := by
    obtain ⟨e⟩ := S.nonempty_fibre_homeomorph x
    have : CompactSpace {z : ↥U | S.fibres.r z x} := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).image continuous_subtype_val
  obtain ⟨ε, hε0, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ w (z : ℂ), ‖z‖ ≤ ε → g (w, z) ∉ Subtype.val '' {z : ↥U | S.fibres.r z x} := by
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ w ∈ (univ : Set Circle),
        g (w, z) ∉ Subtype.val '' {z : ↥U | S.fibres.r z x} :=
      isCompact_univ.eventually_forall_of_forall_eventually fun w _ => by
        refine (hC.isClosed.isOpen_compl.preimage
          (hg.continuous.comp continuous_swap)).mem_nhds ?_
        rintro ⟨y, -, hy⟩
        exact hU.subset y.2 ⟨w, hy.symm⟩
    obtain ⟨r, hr, hrC⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, fun w z hz => ?_⟩
    refine hrC ?_ w (mem_univ w)
    rw [dist_zero_right]
    linarith [min_le_left (r / 2) 1]
  -- a tube about the fibre, off that neighbourhood of the core
  obtain ⟨p, q, φ, hφ, hφW, hφx⟩ := S.exists_isTube (boundary_eq_empty_of_isOpen_sphere hUo) x
    (W := Subtype.val ⁻¹' (g '' (univ ×ˢ closedBall 0 ε))ᶜ) ((isOpen_compl_iff.2
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed).preimage
        continuous_subtype_val |>.mem_nhdsSet.2 fun y hy ⟨⟨w, z⟩, ⟨_, hz⟩, he⟩ =>
          hεC w z (mem_closedBall_zero_iff.1 hz) ⟨y, hy, he.symm⟩)
  suffices hq1 : q = 1 by
    subst hq1
    exact hφx ▸ hφ.mem_regularPart (0, 1)
  obtain ⟨c, hc, hcφ, -⟩ := hφ.exists_chart
  have hc0 : c 0 = S.fibreMk x := by
    rw [← hφx, ← hcφ, (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr rfl]
  let Ψ : Quotient S.fibres ≃ₜ ℂ := Φ.trans (Homeomorph.addRight (-Φ (S.fibreMk x)))
  have hΨ0 : Ψ (S.fibreMk x) = 0 := add_neg_cancel _
  -- the two solid tori
  have hεn : ∀ z : ClosedDisc, ‖(ε : ℂ) * z‖ ≤ ε := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    exact mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.1 z.2)
  have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  let h : Bool → SolidTorus → SphereThree := fun b =>
    cond b (fun s => (φ ((s.2 : ℂ), s.1) : SphereThree)) fun s => g (s.1, (ε : ℂ) * s.2)
  have hh : ∀ b, IsClosedEmbedding (h b) := by
    rintro (_ | _)
    · refine (hg.continuous.comp (by fun_prop)).isClosedEmbedding fun s t hst => ?_
      have := hg.injective hst
      exact Prod.ext (congrArg Prod.fst this :)
        (Subtype.ext (mul_left_cancel₀ hεne (congrArg Prod.snd this :)))
    · refine (continuous_subtype_val.comp (hφ.isOpenEmbedding.continuous.comp
        (by fun_prop))).isClosedEmbedding fun s t hst => ?_
      have := hφ.isOpenEmbedding.injective (Subtype.ext hst)
      exact Prod.ext (congrArg Prod.snd this :) (Subtype.ext (congrArg Prod.fst this :))
  have hsep : ∀ s t, h false s ≠ h true t := fun s t he =>
    hφW (mem_range_self ((t.2 : ℂ), t.1))
      ⟨(s.1, (ε : ℂ) * s.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hεn s.2)⟩, he⟩
  have hdisj : ∀ i j s t, h i s = h j t → i = j := by
    rintro (_ | _) (_ | _) s t he
    exacts [rfl, absurd he (hsep s t), absurd he.symm (hsep t s), rfl]
  have hopen : ∀ b, IsOpen (h b '' SolidTorus.openPart) := by
    rintro (_ | _)
    · rw [show h false '' SolidTorus.openPart = g '' (univ ×ˢ ball 0 ε) from ?_]
      · exact hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
      ext y
      constructor
      · rintro ⟨s, hs', rfl⟩
        refine ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, rfl⟩
        change ‖(ε : ℂ) * (s.2 : ℂ)‖ < ε
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        exact mul_lt_of_lt_one_right hε0 hs'
      · rintro ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩
        have hn : ‖z / (ε : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, div_lt_one hε0]
          exact mem_ball_zero_iff.1 hz
        exact ⟨(w, ⟨z / ε, mem_closedBall_zero_iff.2 hn.le⟩), hn,
          congrArg g (Prod.ext rfl (mul_div_cancel₀ z hεne))⟩
    · rw [show h true '' SolidTorus.openPart =
        Subtype.val '' (φ '' (ball (0 : ℂ) 1 ×ˢ univ)) from ?_]
      · exact hUo.isOpenMap_subtype_val _
          (hφ.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_univ))
      ext y
      constructor
      · rintro ⟨s, hs', rfl⟩
        exact ⟨φ ((s.2 : ℂ), s.1), ⟨((s.2 : ℂ), s.1),
          ⟨mem_ball_zero_iff.2 (show ‖(s.2 : ℂ)‖ < 1 from hs'), mem_univ _⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, w⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
        exact ⟨(w, ⟨z, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le⟩),
          mem_ball_zero_iff.1 hz, rfl⟩
  have hcoreU : ∀ y, y ∈ SolidTorusCore.coresCompl h ↔
      ∃ hy : y ∈ U, S.fibreMk ⟨y, hy⟩ ≠ S.fibreMk x := by
    intro y
    constructor
    · intro hy
      have hyU : y ∈ U := hU.superset fun ⟨w, hw⟩ => hy (mem_iUnion.2
        ⟨false, w, by simpa [h, SolidTorus.core] using hw⟩)
      refine ⟨hyU, fun he => hy (mem_iUnion.2 ?_)⟩
      rw [← hφx] at he
      obtain ⟨θ, hθ⟩ := (hφ.rel_iff _ _).1 (S.fibreMk_eq_iff.1 he.symm)
      refine ⟨true, θ ^ q, ?_⟩
      simpa [h, SolidTorus.core, tubeAct] using (congrArg Subtype.val hθ).symm
    · rintro ⟨hy, hne⟩ hmem
      obtain ⟨_ | _, w, hw⟩ := mem_iUnion.1 hmem
      · refine hU.subset hy ⟨w, ?_⟩
        simpa [h, SolidTorus.core] using hw
      · refine hne ?_
        rw [show (⟨y, hy⟩ : ↥U) = φ (0, w) from Subtype.ext hw.symm, ← hcφ,
          (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr rfl, hc0]
  have hcon : IsConnected (SolidTorusCore.coresCompl h) := by
    have hT : IsConnected ({S.fibreMk x}ᶜ : Set (Quotient S.fibres)) := by
      rw [show ({S.fibreMk x}ᶜ : Set (Quotient S.fibres)) = Ψ.symm '' {0}ᶜ by
        rw [image_compl_eq Ψ.symm.bijective, image_singleton, ← hΨ0, Ψ.symm_apply_apply]]
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).image _
        Ψ.symm.continuous.continuousOn
    rw [show SolidTorusCore.coresCompl h = Subtype.val '' (S.fibreMk ⁻¹' {S.fibreMk x}ᶜ) from ?_]
    · exact ⟨(hT.nonempty.preimage S.fibreMk_surjective).image _,
        (isPreconnected_preimage_fibreMk S hT.isPreconnected).image _
          continuous_subtype_val.continuousOn⟩
    ext y
    rw [hcoreU]
    exact ⟨fun ⟨hy, hne⟩ => ⟨⟨y, hy⟩, hne, rfl⟩, fun ⟨z, hne, he⟩ => he ▸ ⟨z.2, hne⟩⟩
  have : PathConnectedSpace (SolidTorusCore.coresCompl h) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((SolidTorusCore.isOpen_coresCompl hh).isConnected_iff_isPathConnected.1 hcon)
  -- the function with one zero
  let f : SolidTorusCore.coresCompl h → ℂ := fun y => Ψ (S.fibreMk ⟨y, ((hcoreU y).1 y.2).1⟩)
  have hf : Continuous f :=
    Ψ.continuous.comp (S.continuous_fibreMk.comp (continuous_subtype_val.subtype_mk _))
  have hf0 : ∀ y, f y ≠ 0 := fun y he => ((hcoreU y).1 y.2).2 (Ψ.injective (he.trans hΨ0.symm))
  -- a loop which winds once
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ closedBall (0 : ℂ) ρ ⊆ range (Ψ ∘ c) :=
    (Metric.nhds_basis_closedBall.mem_iff).1
      (((Ψ.isOpenEmbedding.comp hc).isOpen_range).mem_nhds ⟨0, by simp [hc0, hΨ0]⟩)
  obtain ⟨s, t, hst⟩ := hφ.isCoprime
  let γ : I → ℂ := fun u => (ρ : ℂ) * Complex.exp (2 * π * Complex.I * u)
  have hγn : ∀ u, ‖γ u‖ = ρ := fun u => by
    simp [γ, Complex.norm_exp, abs_of_pos hρ0]
  let E := (Ψ.isOpenEmbedding.comp hc).isEmbedding.toHomeomorph
  let v : I → ℂ := fun u => E.symm ⟨γ u, hρ (mem_closedBall_zero_iff.2 (hγn u).le)⟩
  have hvγ : ∀ u, Ψ (c (v u)) = γ u := fun u =>
    congrArg Subtype.val (E.apply_symm_apply _)
  have hv0 : ∀ u, v u ≠ 0 := fun u he => by
    have := congrArg norm (hvγ u)
    rw [he, hc0, hΨ0, norm_zero, hγn] at this
    exact hρ0.ne this
  have hvc : Continuous v := E.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  obtain ⟨ℓ, hℓ, hℓexp⟩ := Complex.exists_continuous_log_of_ne_zero hvc hv0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ℓ 1 = ℓ 0 + k * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by
      rw [hℓexp, hℓexp]
      refine (Ψ.isOpenEmbedding.comp hc).injective ((hvγ 1).trans (Eq.trans ?_ (hvγ 0).symm))
      simp [γ, Complex.exp_two_pi_mul_I])
  let a : I → ℂ × Circle := fun u =>
    (Complex.exp (((ℓ u).re : ℂ) / q + t * (ℓ u).im * Complex.I), Circle.exp (-s * (ℓ u).im))
  have ha : ∀ u, tubeProj p q (a u) = v u := fun u => by
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hφ.ne_zero
    have hst' : (s : ℂ) * p + t * q = 1 := by exact_mod_cast hst
    rw [tubeProj, ← Circle.exp_zsmul, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← hℓexp u]
    congr 1
    conv_rhs => rw [← Complex.re_add_im (ℓ u)]
    simp only [zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast,
      Int.cast_neg]
    field_simp
    linear_combination ((ℓ u).im : ℂ) * Complex.I * hst'
  have haC : ∀ u, (φ (a u) : SphereThree) ∈ SolidTorusCore.coresCompl h := fun u => by
    refine (hcoreU _).2 ⟨(φ (a u)).2, fun he => hv0 u ?_⟩
    refine hc.injective ?_
    rw [← ha u, hcφ, hc0]
    exact he
  have hac : Continuous fun u => (⟨φ (a u), haC u⟩ : SolidTorusCore.coresCompl h) :=
    (continuous_subtype_val.comp (hφ.isOpenEmbedding.continuous.comp (by fun_prop))).subtype_mk _
  have ha01 : a 1 = a 0 := by
    refine Prod.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨t * k, ?_⟩)
      (Circle.exp_eq_exp.2 ⟨-s * k, ?_⟩) <;> simp [hk] <;> ring
  let x₀ : SolidTorusCore.coresCompl h := ⟨φ (a 0), haC 0⟩
  let δ : Path x₀ x₀ :=
    { toFun := fun u => ⟨φ (a u), haC u⟩
      continuous_toFun := hac
      source' := rfl
      target' := Subtype.ext (congrArg (fun z => (φ z : SphereThree)) ha01) }
  have hδ : Complex.pathLogChange f δ = 2 * π * Complex.I := by
    rw [Complex.pathLogChange, show (fun u => f (δ u)) = γ from funext fun u => by
      rw [← hvγ u, ← ha u, hcφ]
      rfl]
    rw [Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hρ0.ne') (by fun_prop)
      fun u => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  -- the winding, counted mod `q`
  let W : FundamentalGroup (SolidTorusCore.coresCompl h) x₀ →* Multiplicative ℂ :=
    MonoidHom.mk' (fun γ => Complex.windingHom f hf hf0 x₀ (MulOpposite.op γ)) fun γ γ' => by
      rw [MulOpposite.op_mul, map_mul, mul_comm]
  let H : Subgroup (Multiplicative ℂ) :=
    Subgroup.zpowers (Multiplicative.ofAdd ((q : ℂ) * (2 * π * Complex.I)))
  have hW : ∀ l : Path x₀ x₀, W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      Multiplicative.ofAdd (Complex.pathLogChange f l) := fun _ => rfl
  have hcirc : ∀ (b : Bool) (w : Circle) (l : Path w w), ∃ k : ℤ, Complex.pathLogChange f
      (l.map (SolidTorusCore.coresMeridian hh hdisj b).continuous) =
        k * q * (2 * π * Complex.I) := by
    rintro (_ | _) w l
    · refine ⟨0, ?_⟩
      rw [Int.cast_zero, zero_mul, zero_mul, Complex.pathLogChange]
      rw [show (fun u => f (l.map (SolidTorusCore.coresMeridian hh hdisj false).continuous u)) =
        fun _ => f (SolidTorusCore.coresMeridian hh hdisj false 1) from funext fun u =>
          congrArg Ψ ?_]
      · exact Complex.logChange_const (hf0 _)
      have hsf : S.SameFibre (g (1, (ε : ℂ) * (l u : ℂ))) (g (1, (ε : ℂ) * ((1 : Circle) : ℂ))) :=
        (hs 1 _ ⟨by simpa using hε0.ne', by simp [abs_of_pos hε0, Circle.norm_coe]; linarith⟩ _).2
          ⟨(l u)⁻¹, by simp [mul_left_comm]⟩
      obtain ⟨_, _, hr⟩ := hsf
      exact S.fibreMk_eq_iff.2 hr
    · obtain ⟨k, hk⟩ := exists_logChange_pow_eq (G := fun z => Ψ (c z))
        (Ψ.continuous.comp hc.continuous).continuousOn
        (fun z hz he =>
          hz (hc.injective (Ψ.injective (he.trans (hΨ0.symm.trans (congrArg Ψ hc0.symm))))))
        q (v := fun u => (l u : ℂ)) (by fun_prop) (fun u => Circle.coe_ne_zero _) (by simp)
      refine ⟨k, Eq.trans ?_ hk⟩
      refine congrArg Complex.logChange (funext fun u => congrArg Ψ ?_)
      rw [show c ((l u : ℂ) ^ q) = S.fibreMk (φ ((l u : ℂ), 1)) by rw [← hcφ]; simp [tubeProj]]
      rfl
  have htriv := SolidTorusCore.eq_one_of_meridians hh hdisj hopen (EuclideanSpace ℝ (Fin 3))
    ((QuotientGroup.mk' H).comp W) fun b w C l => by
      rw [MonoidHom.comp_apply, hW, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      obtain ⟨k, hk⟩ := hcirc b w l
      refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
      rw [Complex.pathLogChange_trans hf hf0, Complex.pathLogChange_trans hf hf0,
        Complex.pathLogChange_symm hf hf0, hk, ← ofAdd_zsmul, zsmul_eq_mul]
      congr 1
      ring
  have h1 := DFunLike.congr_fun htriv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
  rw [MonoidHom.comp_apply, hW, hδ, MonoidHom.one_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff] at h1
  obtain ⟨m, hm⟩ := h1
  rw [← ofAdd_zsmul, zsmul_eq_mul, Multiplicative.ofAdd.injective.eq_iff, ← mul_assoc,
    mul_eq_right₀ Complex.two_pi_I_ne_zero] at hm
  have : m * (q : ℤ) = 1 := by exact_mod_cast hm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- **Meridian fibres about the cores of some tubes: one tube, no exceptional fibre, and a plane
as base.** -/
theorem exists_regular_plane_of_meridians {ι : Type} [Finite ι] [Nonempty ι]
    (g : ι → Circle × ℂ → SphereThree) (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i)))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ) (S : SeifertFibration ↥U)
    (hs : ∀ i, S.HasLinearShell (g i) 0 1 (Ioo 0 2)) :
    Subsingleton ι ∧ (∀ x, S.fibreMk x ∈ S.regularPart) ∧
      Nonempty (Quotient S.fibres ≃ₜ ℂ) := by
  obtain ⟨hι, hB⟩ := S.subsingleton_and_nonempty_homeomorph_of_meridians hg hd hU hs
  have i : ι := Classical.arbitrary ι
  refine ⟨hι, fun x => S.mem_regularPart_of_meridians (hg i) ?_ (hs i) hB x, hB⟩
  rw [hU]
  congr 1
  exact Subset.antisymm (iUnion_subset fun j => by rw [Subsingleton.elim j i])
    (subset_iUnion (fun j => range fun w => g j (w, 0)) i)

end SeifertFibration

end Manifold3

end
