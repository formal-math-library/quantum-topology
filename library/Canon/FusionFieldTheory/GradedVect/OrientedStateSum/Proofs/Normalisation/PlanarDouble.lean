/-
The double of a planar region without holes as the sphere.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.SignatureBallHom
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Knot.SumPrinciple.HalfSphere
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# The double of a region without holes

A compact plane set whose vertical slices are preconnected has logarithms of all nowhere vanishing
functions, so its complement is connected.  If the region where a function on the plane is not
negative is compact, connected and has all such logarithms, and each zero is a limit of negative
values, then its zeros form a connected set, and the surface `z² = F(x, y)` over it is the oriented
sphere: every map of the surface to the circle has a logarithm.

## Main results

* `FusionFieldTheory.Normalisation.isLogTrivial_of_slices`: **sets with preconnected slices.**
* `FusionFieldTheory.Normalisation.exists_diffeomorph_sphere_of_subsingleton`: a closed oriented
  connected surface with logarithms of all maps to the circle is the oriented sphere.
* `FusionFieldTheory.Normalisation.exists_diffeomorph_sphere_of_double`: **the double.**
-/

open Set Function Module BordismB ContinuousLog Jordan
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- **Sets with preconnected slices.** A compact plane set with preconnected vertical slices has
logarithms of all continuous nowhere vanishing functions. -/
theorem isLogTrivial_of_slices {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ x : ℝ, IsPreconnected (K ∩ Complex.re ⁻¹' {x})) : IsLogTrivial K := by
  intro f hf hf0
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(K, ℂ))
  have hGK : ∀ z ∈ K, G z = f z := fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩
  have hU : IsOpen {z | G z ≠ 0} := isOpen_ne.preimage G.continuous
  have hloc : ∀ x : ℝ, ∃ ε > 0, ∀ a b, Icc a b ⊆ Metric.ball x ε →
      HasLogOn f (K ∩ Complex.re ⁻¹' Icc a b) := fun x => by
    have hsl : IsCompact (K ∩ Complex.re ⁻¹' {x}) :=
      hK.inter_right (isClosed_singleton.preimage Complex.continuous_re)
    rcases (K ∩ Complex.re ⁻¹' {x}).eq_empty_or_nonempty with he | hne
    · have hx : x ∉ Complex.re '' K := fun ⟨z, hz, hzx⟩ =>
        eq_empty_iff_forall_notMem.1 he z ⟨hz, hzx⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
        (hK.image Complex.continuous_re).isClosed.isOpen_compl x hx
      exact ⟨ε, hε, fun a b hab => ⟨fun _ => 0, continuousOn_const, fun z hz =>
        absurd ⟨z, hz.1, rfl⟩ (hball (hab hz.2))⟩⟩
    obtain ⟨zl, hzl, hl⟩ := hsl.exists_isMinOn hne Complex.continuous_im.continuousOn
    obtain ⟨zh, hzh, hh⟩ := hsl.exists_isMaxOn hne Complex.continuous_im.continuousOn
    have hseg : Icc zl.im zh.im ⊆ (fun y : ℝ => (⟨x, y⟩ : ℂ)) ⁻¹' K := fun y hy => by
      obtain ⟨z, hz, hzy⟩ := (h x).intermediate_value hzl hzh Complex.continuous_im.continuousOn hy
      have hxy : (⟨x, y⟩ : ℂ) = z := Complex.ext hz.2.symm hzy.symm
      rw [mem_preimage, hxy]
      exact hz.1
    have hc : IsCompact ((fun y : ℝ => (⟨x, y⟩ : ℂ)) '' Icc zl.im zh.im) :=
      isCompact_Icc.image (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    obtain ⟨δ, hδ, hthick⟩ := hc.exists_cthickening_subset_open hU (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hGK _ (hseg hy)).trans_ne (hf0 _ (hseg hy)))
    let box := Icc (x - δ / 2) (x + δ / 2) ×ℂ Icc (zl.im - δ / 2) (zh.im + δ / 2)
    have hbox : box ⊆ {z | G z ≠ 0} := fun z hz => hthick (by
      obtain ⟨hzre, hzim⟩ := Complex.mem_reProdIm.1 hz
      let y := max zl.im (min z.im zh.im)
      have hyle : zl.im ≤ zh.im := hh hzl
      have hy : y ∈ Icc zl.im zh.im := ⟨le_max_left _ _, max_le hyle (min_le_right _ _)⟩
      refine Metric.mem_cthickening_of_dist_le z ⟨x, y⟩ δ _ (mem_image_of_mem _ hy) ?_
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |z.re - x| ≤ δ / 2 := abs_le.2 ⟨by linarith [hzre.1], by linarith [hzre.2]⟩
      have h2 : |z.im - y| ≤ δ / 2 := by
        rcases le_total z.im zh.im with h3 | h3 <;> rcases le_total zl.im z.im with h4 | h4
        all_goals simp only [y, min_eq_left, min_eq_right, h3, max_eq_left, max_eq_right, h4, hyle]
        all_goals exact abs_le.2 ⟨by linarith [hzim.1, hδ], by linarith [hzim.2, hδ]⟩
      simpa using (add_le_add h1 h2).trans (add_halves δ).le)
    obtain ⟨φ, hφ, hφe⟩ := hasLogOn_of_isCompact_convex
      (IsCompact.reProdIm isCompact_Icc isCompact_Icc : IsCompact box)
      (((convex_Icc _ _).linear_preimage Complex.reLm).inter
        ((convex_Icc _ _).linear_preimage Complex.imLm))
      G.continuous.continuousOn fun z hz => hbox hz
    have hrest : IsCompact (K \ Complex.im ⁻¹' Ioo (zl.im - δ / 2) (zh.im + δ / 2)) :=
      hK.diff (isOpen_Ioo.preimage Complex.continuous_im)
    have hx : x ∉ Complex.re '' (K \ Complex.im ⁻¹' Ioo (zl.im - δ / 2) (zh.im + δ / 2)) := by
      rintro ⟨z, ⟨hz, hzo⟩, hzx⟩
      have h1 : zl.im ≤ z.im := hl ⟨hz, hzx⟩
      have h2 : z.im ≤ zh.im := hh ⟨hz, hzx⟩
      exact hzo ⟨by linarith, by linarith⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hrest.image Complex.continuous_re).isClosed.isOpen_compl x hx
    refine ⟨min ε (δ / 2), lt_min hε (by linarith), fun a b hab => ?_⟩
    have hsub : K ∩ Complex.re ⁻¹' Icc a b ⊆ box := fun z hz => by
      have hzb := hab hz.2
      have h1 : Complex.im z ∈ Ioo (zl.im - δ / 2) (zh.im + δ / 2) := by
        by_contra hzo
        exact hball (Metric.ball_subset_ball (min_le_left _ _) hzb) ⟨z, ⟨hz.1, hzo⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hzb
      have h2 := abs_lt.1 (hzb.trans_le (min_le_right _ _))
      exact Complex.mem_reProdIm.2
        ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, Ioo_subset_Icc_self h1⟩
    exact ⟨φ, hφ.mono hsub, fun z hz => (hGK z hz.1).symm.trans (hφe z (hsub hz))⟩
  choose ε hε hlog using hloc
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (s := Icc (-R) (R + 1))
    (c := fun x : ℝ => Metric.ball x (ε x)) isCompact_Icc (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hε x)⟩
  let d := min (δ / 2) 1
  have hd : 0 < d := lt_min (by linarith) one_pos
  have hstep : ∀ n : ℕ, -R + n * d ≤ R + 1 →
      HasLogOn f (K ∩ Complex.re ⁻¹' Icc (-R) (-R + n * d)) := fun n => by
    induction n with
    | zero =>
      intro hn
      obtain ⟨x, hx⟩ := hcover (-R) ⟨le_rfl, by simpa using hn⟩
      refine hlog x _ _ fun y hy => hx ?_
      simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self, mem_singleton_iff] at hy
      rw [hy]
      exact Metric.mem_ball_self hδ
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have hnd : 0 ≤ (n : ℝ) * d := by positivity
      obtain ⟨x, hx⟩ := hcover (-R + n * d) ⟨by linarith, by linarith⟩
      have h2 : HasLogOn f (K ∩ Complex.re ⁻¹' Icc (-R + n * d) (-R + (n + 1) * d)) :=
        hlog x _ _ fun y hy => hx (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
          linarith [hy.2, min_le_left (δ / 2) (1 : ℝ)])
      have hu := HasLogOn.union (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re))
        (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)) ?_ (ih (by linarith)) h2
      · rwa [← inter_union_distrib_left, ← preimage_union,
          Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hu
      · convert h (-R + n * d) using 1
        rw [← inter_inter_distrib_left, ← preimage_inter,
          Icc_inter_Icc_eq_singleton (by linarith) (by linarith)]
  have hRn : ∀ z ∈ K, |z.re| ≤ R := fun z hz =>
    (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 (hR hz))
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, continuousOn_const, fun z hz => absurd hz (notMem_empty z)⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hRn z₀ hz₀)
  have hn := hstep ⌊(2 * R + 1) / d⌋₊ (by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2 * R + 1) hd.le)
    rw [le_div_iff₀ hd] at this
    linarith)
  refine hn.mono fun z hz => ⟨hz, ⟨(abs_le.1 (hRn z hz)).1, ?_⟩⟩
  have := Nat.lt_floor_add_one ((2 * R + 1) / d)
  rw [div_lt_iff₀ hd] at this
  linarith [(abs_le.1 (hRn z hz)).2, min_le_right (δ / 2) (1 : ℝ)]

/-- A connected closed oriented surface with logarithms of all maps to the circle has the type
of the sphere. -/
theorem isOfType_zero_of_subsingleton (M : ClosedOrientedManifold 2) [ConnectedSpace M.carrier]
    [Subsingleton (Bruschlinsky.H1 M.carrier)] : Surface.IsOfType M.carrier 0 0 0 := by
  let e : M.toBordism.carrier ≃ₜ M.carrier :=
    (Manifold.OverHalfSpace.diffeomorph 2 M.carrier ∞).toHomeomorph
  have : ConnectedSpace M.toBordism.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  have : Subsingleton (Bruschlinsky.H1 M.toBordism.carrier) :=
    (Bruschlinsky.pullbackEquiv e).symm.injective.subsingleton
  obtain ⟨x⟩ : Nonempty M.toBordism.carrier := inferInstance
  have hfib : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} :
      Set M.toBordism.carrier) = univ := eq_univ_of_forall fun _ => Subsingleton.elim _ _
  have h := ((isTyped M.toBordism (ConnectedComponents.mk x)).of_homeomorph
    ((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ M.toBordism.carrier))).of_homeomorph e
  rw [genus_eq_zero_of_subsingleton, endCount_of_connectedSpace] at h
  simpa using h

/-- A connected closed oriented surface with logarithms of all maps to the circle is the oriented
sphere. -/
theorem exists_diffeomorph_sphere_of_subsingleton (M : ClosedOrientedManifold 2)
    [ConnectedSpace M.carrier] [Subsingleton (Bruschlinsky.H1 M.carrier)] :
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves M.orientation γ := by
  have : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : Subsingleton (Bruschlinsky.H1 (ClosedOrientedManifold.sphere 2).carrier) :=
    Knot.subsingleton_H1_unitSphere
  exact Surface.exists_diffeomorph_of_isOfType_punctured _ _
    (isOfType_zero_of_subsingleton _) (isOfType_zero_of_subsingleton M)

/-- **The double.** See the module's doc. -/
theorem exists_diffeomorph_sphere_of_double {F : ℂ → ℝ} (hF : Continuous F)
    (hK : IsCompact {z | 0 ≤ F z}) (hlog : IsLogTrivial {z | 0 ≤ F z})
    (hconn : IsConnected {z | 0 ≤ F z}) (hzero : ∀ z, F z = 0 → z ∈ closure {z | F z < 0})
    {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : Continuous Ψ) (hΨi : Injective Ψ) (hΨr : range Ψ = {q | q 2 ^ 2 = F ⟨q 0, q 1⟩}) :
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves S.orientation γ := by
  set D : Set ℂ := {z | 0 ≤ F z}
  have hDc : Dᶜ = {z | F z < 0} := Set.ext fun z => (not_le : ¬0 ≤ F z ↔ F z < 0)
  have hcl : ∀ z ∈ closure {z | F z < 0}, F z ≤ 0 := fun z hz =>
    closure_minimal (fun _ (h : _ < _) => h.le) (isClosed_le hF continuous_const) hz
  have hcover : D ∪ closure {z | F z < 0} = univ := eq_univ_of_forall fun z =>
    (le_or_gt 0 (F z)).imp id fun h => subset_closure h
  have hZ : IsPreconnected {z | F z = 0} := by
    convert Canon.isPreconnected_inter_of_isClosed_of_union_eq_univ hK.isClosed isClosed_closure
      hconn.isPreconnected (hDc ▸ hlog.isPreconnected_compl hK).closure hcover using 1
    exact Set.ext fun z => ⟨fun h => ⟨h.ge, hzero z h⟩, fun h => le_antisymm (hcl z h.2) h.1⟩
  obtain ⟨z₀, hz₀⟩ : ({z | F z = 0}).Nonempty := by
    have hne : D ≠ univ := fun h => noncompact_univ ℂ (h ▸ hK)
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem D).1 hne
    obtain ⟨v, hv⟩ := hconn.nonempty
    exact (isPreconnected_univ.intermediate_value (mem_univ w) (mem_univ v) hF.continuousOn
      ⟨(not_le.1 hw).le, hv⟩).imp fun z hz => hz.2
  have hS : ∀ x, Ψ x 2 ^ 2 = F ⟨Ψ x 0, Ψ x 1⟩ := fun x => hΨr.subset (mem_range_self x)
  let π : S.carrier → ℂ := fun x => ⟨Ψ x 0, Ψ x 1⟩
  have hco : ∀ i, Continuous fun x => Ψ x i := fun i => (PiLp.continuous_apply 2 _ i).comp hΨ
  have hπ : Continuous π :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))
  obtain ⟨x₀, hx₀⟩ := hΨr.superset (show !₂[z₀.re, z₀.im, 0] ∈ _ by
    simpa using (hz₀ : F z₀ = 0).symm)
  have : Nonempty S.carrier := ⟨x₀⟩
  -- each half is a copy of the region
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 →
      InjOn π {x | 0 ≤ e * Ψ x 2} ∧ π '' {x | 0 ≤ e * Ψ x 2} = D := fun e he => by
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> ring
    refine ⟨fun x hx y hy hxy => hΨi (PiLp.ext fun i => ?_), Set.ext fun z => ⟨?_, fun hz => ?_⟩⟩
    · have h0 : Ψ x 0 = Ψ y 0 := congrArg Complex.re hxy
      have h1 : Ψ x 1 = Ψ y 1 := congrArg Complex.im hxy
      have h2 : Ψ x 2 = Ψ y 2 := by
        have hsq : (e * Ψ x 2) ^ 2 = (e * Ψ y 2) ^ 2 := by rw [mul_pow, mul_pow, hS, hS, h0, h1]
        have h := (sq_eq_sq₀ hx hy).1 hsq
        rw [← one_mul (Ψ x 2), ← hee, mul_assoc, h, ← mul_assoc, hee, one_mul]
      fin_cases i <;> assumption
    · rintro ⟨x, -, rfl⟩
      exact (sq_nonneg _).trans_eq (hS x)
    · obtain ⟨x, hx⟩ := hΨr.superset (show !₂[z.re, z.im, e * √(F z)] ∈ _ by
        simp [mul_pow, sq e, hee, Real.sq_sqrt hz])
      refine ⟨x, ?_, ?_⟩
      · show 0 ≤ e * Ψ x 2
        simp [hx, ← mul_assoc, hee]
      · simp [π, hx]
  have hclosed : ∀ e : ℝ, IsClosed {x | 0 ≤ e * Ψ x 2} := fun e =>
    isClosed_le continuous_const (continuous_const.mul (hco 2))
  have hpre : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ {T : Set ℂ}, IsPreconnected T → T ⊆ D →
      IsPreconnected ({x | 0 ≤ e * Ψ x 2} ∩ π ⁻¹' T) := fun e he T hT hTD => by
    obtain ⟨hi, himg⟩ := key e he
    convert hT.image _ ((continuousOn_invFunOn (hclosed e).isCompact hπ.continuousOn hi).mono
      (himg.superset.trans' hTD)) using 1
    refine Set.ext fun x => ⟨fun hx => ⟨π x, hx.2, hi.leftInvOn_invFunOn hx.1⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hz' := himg.superset (hTD hz)
    refine ⟨invFunOn_mem hz', ?_⟩
    rw [mem_preimage, invFunOn_eq hz']
    exact hz
  have hall : ∀ e : ℝ, e = 1 ∨ e = -1 → IsPreconnected {x | 0 ≤ e * Ψ x 2} := fun e he => by
    have := hpre e he hconn.isPreconnected Subset.rfl
    rwa [inter_eq_left.2 (show _ ⊆ π ⁻¹' D from fun x _ => (sq_nonneg _).trans_eq (hS x))] at this
  have hcover' : {x | 0 ≤ 1 * Ψ x 2} ∪ {x | 0 ≤ -1 * Ψ x 2} = univ :=
    eq_univ_of_forall fun x => (le_total 0 (Ψ x 2)).imp
      (fun h => by simpa using h) fun h => by simpa using h
  have hx₀' : ∀ e : ℝ, 0 ≤ e * Ψ x₀ 2 := fun e => by simp [hx₀]
  have hmeet : IsPreconnected ({x | 0 ≤ 1 * Ψ x 2} ∩ {x | 0 ≤ -1 * Ψ x 2}) := by
    convert hpre 1 (Or.inl rfl) hZ (fun z hz => (hz : F z = 0).ge) using 1
    refine Set.ext fun x => and_congr_right fun hx => ?_
    show 0 ≤ -1 * Ψ x 2 ↔ F (π x) = 0
    rw [← hS x, pow_eq_zero_iff two_ne_zero]
    simp only [mem_ofPred_eq, one_mul] at hx
    constructor <;> intro h <;> linarith
  have : ConnectedSpace S.carrier := connectedSpace_iff_univ.2 ⟨univ_nonempty, hcover' ▸
    (hall 1 (Or.inl rfl)).union x₀ (hx₀' 1) (hx₀' (-1)) (hall (-1) (Or.inr rfl))⟩
  have hnull : ∀ u : C(S.carrier, Circle), Bruschlinsky.IsNull u := fun u => by
    have hA : ∀ e : ℝ, e = 1 ∨ e = -1 →
        HasLogOn (fun x => (u x : ℂ)) {x | 0 ≤ e * Ψ x 2} := fun e he => by
      obtain ⟨hi, himg⟩ := key e he
      have hinv := continuousOn_invFunOn (hclosed e).isCompact hπ.continuousOn hi
      rw [himg] at hinv
      have hd := hlog (fun z => (u (invFunOn π {x | 0 ≤ e * Ψ x 2} z) : ℂ))
        ((continuous_subtype_val.comp u.continuous).comp_continuousOn hinv)
        fun z _ => Circle.coe_ne_zero _
      refine (HasLogOn.comp hd hπ.continuousOn fun x hx => himg.subset ⟨x, hx, rfl⟩).congr
        fun x hx => ?_
      rw [hi.leftInvOn_invFunOn hx]
    obtain ⟨φ, hφ, hφe⟩ := hcover' ▸
      HasLogOn.union (hclosed 1) (hclosed (-1)) hmeet (hA 1 (Or.inl rfl)) (hA (-1) (Or.inr rfl))
    rw [continuousOn_univ] at hφ
    refine ⟨⟨fun x => (φ x).im, Complex.continuous_im.comp hφ⟩, fun x => ?_⟩
    have h := hφe x (mem_univ x)
    have hre : (φ x).re = 0 := by
      have := congrArg norm h
      rw [Circle.norm_coe, Complex.norm_exp] at this
      exact Real.exp_eq_one_iff _ |>.1 this.symm
    refine Circle.ext ?_
    refine h.trans (Eq.trans ?_ (Circle.coe_exp (φ x).im).symm)
    congr 1
    apply Complex.ext <;> simp [hre]
  have : Subsingleton (Bruschlinsky.H1 S.carrier) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
    rw [Bruschlinsky.cls_eq_cls_iff]
    exact hnull _⟩
  exact exists_diffeomorph_sphere_of_subsingleton S

end FusionFieldTheory.Normalisation
