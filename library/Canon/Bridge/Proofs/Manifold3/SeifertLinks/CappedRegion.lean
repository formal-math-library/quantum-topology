import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A region whose capped surface is simply connected is a disc

Let an open connected region of a compact surface have for frontier the middle circle of an
annulus, the region lying on one side, and let every loop of the region be homotopic there to a
loop in the annulus.  The region with the annulus and one point at the outer end is a compact
simply connected surface, so a sphere, and the Jordan-Schoenflies theorem makes the closure of
the region the closed disc of a plane chart.

## Main results

* `Manifold3.simplyConnectedSpace_capped`: the capped region is simply connected.
* `Manifold3.exists_discChart_of_loops`: the chart.
-/

open Set Metric Topology OnePoint

noncomputable section

namespace Manifold3

variable {B : Type*} [TopologicalSpace B]

/-- A region with an open annulus about its frontier and one point at the far end is a surface
with simply connected total space, when the loops of the region are homotopic into the annulus. -/
theorem simplyConnectedSpace_capped [T2Space B] {U : Set B} (hU : IsOpen U)
    (hUc : IsPathConnected U) {c : Circle × ℝ → B} (hc : IsOpenEmbedding c)
    (hcU : ∀ z t, c (z, t) ∈ U ↔ t < 0) (w : U) (hw : (w : B) ∈ range c)
    (hloop : ∀ γ : Path w w, ∃ δ : Path w w, γ.Homotopic δ ∧ ∀ t, (δ t : B) ∈ range c)
    {κ : ℂ → OnePoint (U ∪ range c : Set B)} (hκ : IsOpenEmbedding κ) (hκ0 : κ 0 = ∞)
    (hκc : range κ = insert ∞ ((↑) '' {x : (U ∪ range c : Set B) | (x : B) ∈ range c})) :
    SimplyConnectedSpace (OnePoint (U ∪ range c : Set B)) := by
  let P : Set B := U ∪ range c
  let i : C(U, OnePoint P) := ⟨fun x => ((⟨x, Or.inl x.2⟩ : P) : OnePoint P),
    OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk _)⟩
  let A : Set (OnePoint P) := range i
  have hA : IsOpen A := by
    have : A = (↑) '' ((↑) ⁻¹' U : Set P) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨x, Or.inl x.2⟩, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hU.preimage continuous_subtype_val)
  have hAV : A ∪ range κ = univ := eq_univ_of_forall fun y => by
    induction y using OnePoint.rec with
    | infty => exact Or.inr ⟨0, hκ0⟩
    | coe x =>
      rcases x.2 with hx | hx
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr (hκc ▸ Or.inr ⟨x, hx, rfl⟩)
  have hAc : IsPathConnected A := by
    have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
    exact isPathConnected_range i.continuous
  have hV1 : IsSimplyConnected (range κ) :=
    hκ.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hcoe : ∀ x : P, (x : OnePoint P) ∈ range κ ↔ (x : B) ∈ range c := fun x => by
    rw [hκc]
    simp
  have hW : IsPathConnected (A ∩ range κ) := by
    have h : A ∩ range κ = (fun q : Circle × Iio (0 : ℝ) =>
        ((⟨c (q.1, q.2), Or.inr (mem_range_self _)⟩ : P) : OnePoint P)) '' univ := by
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        obtain ⟨⟨z, t⟩, hq⟩ := (hcoe _).1 hx
        have ht : t < 0 := (hcU z t).1 (show c (z, t) ∈ U from hq ▸ x.2)
        exact ⟨(z, ⟨t, ht⟩), trivial, congrArg _ (Subtype.ext hq)⟩
      · rintro ⟨⟨z, t⟩, -, rfl⟩
        exact ⟨⟨⟨c (z, t), (hcU z t).2 t.2⟩, rfl⟩, (hcoe _).2 (mem_range_self _)⟩
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    have : PathConnectedSpace (Iio (0 : ℝ)) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Iio 0).isPathConnected ⟨-1, by simp⟩)
    rw [h, image_univ]
    exact isPathConnected_range (OnePoint.continuous_coe.comp
      ((hc.continuous.comp (by fun_prop)).subtype_mk _))
  have hwV : i w ∈ range κ := (hcoe _).2 hw
  have hnull : ∀ γ : Path (i w) (i w), γ.Homotopic (Path.refl _) := fun γ => by
    obtain ⟨q, hq, hγq⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union hA hκ.isOpen_range
      hAV hAc hV1 hW ⟨mem_range_self w, hwV⟩ γ
    have hiE : IsEmbedding i := OnePoint.isOpenEmbedding_coe.isEmbedding.comp
      (IsEmbedding.inclusion (subset_union_left : U ⊆ P))
    choose v hv using hq
    have hvc : Continuous v := hiE.continuous_iff.2 (by
      rw [show i ∘ v = fun t => q t from funext hv]
      exact q.continuous)
    let q' : Path w w := ⟨⟨v, hvc⟩, hiE.injective (by rw [hv, q.source]),
      hiE.injective (by rw [hv, q.target])⟩
    obtain ⟨δ, hδ, hδc⟩ := hloop q'
    have hq'q : q'.map i.continuous = q := Path.ext (funext fun t => hv t)
    refine hγq.trans ((hq'q ▸ hδ.map i).trans ?_)
    exact Path.Homotopic.of_forall_mem_of_isSimplyConnected hV1 _ _
      (fun t => (hcoe _).2 (hδc t)) fun _ => hwV
  have hp : PathConnectedSpace (OnePoint P) := by
    rw [pathConnectedSpace_iff_univ, ← hAV]
    have hrκ : IsPathConnected (range κ) := isPathConnected_range hκ.continuous
    exact hAc.union hrκ ⟨i w, mem_range_self w, hwV⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => ?_⟩
  have : Subsingleton (FundamentalGroup (OnePoint P) (i w)) := by
    refine subsingleton_of_forall_eq (FundamentalGroup.fromPath ⟦Path.refl _⟧) fun g => ?_
    induction g using Quotient.inductionOn with
    | h γ => exact Quotient.sound (hnull γ)
  have : Subsingleton (FundamentalGroup (OnePoint P) y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (hp.somePath (i w) y)).toEquiv.symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- **A region whose loops die in its capped surface is the inside of a disc.** -/
theorem exists_discChart_of_loops [T2Space B] [CompactSpace B]
    (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source) {U : Set B} (hU : IsOpen U)
    (hUc : IsPathConnected U) {c : Circle × ℝ → B} (hc : IsOpenEmbedding c)
    (hfr : range (fun z => c (z, 0)) = frontier U) (hcU : ∀ z t, c (z, t) ∈ U ↔ t < 0)
    (w : U) (hw : (w : B) ∈ range c)
    (hloop : ∀ γ : Path w w, ∃ δ : Path w w, γ.Homotopic δ ∧ ∀ t, (δ t : B) ∈ range c) :
    ∃ j : ℂ → B, IsOpenEmbedding j ∧ j '' closedBall 0 1 = closure U ∧ j '' ball 0 1 = U := by
  classical
  let P : Set B := U ∪ range c
  have hP : IsOpen P := hU.union hc.isOpen_range
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  have hclP : closure U ⊆ P := fun y hy => by
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · obtain ⟨z, rfl⟩ := hfr.symm.subset (hU.frontier_eq ▸ ⟨hy, hyU⟩ : y ∈ frontier U)
      exact Or.inr (mem_range_self _)
  -- the cap
  let cP : ℂ → P := fun z =>
    ⟨c (Circle.exp (Complex.arg z), -Real.log ‖z‖), Or.inr (mem_range_self _)⟩
  let κ : ℂ → OnePoint P := fun z => if z = 0 then ∞ else (cP z : OnePoint P)
  have hκ0 : κ 0 = ∞ := if_pos rfl
  have hκne : ∀ {z}, z ≠ 0 → κ z = (cP z : OnePoint P) := fun {z} hz => if_neg hz
  have hcPc : ContinuousOn cP {0}ᶜ := by
    have hdir : ContinuousOn (fun z : ℂ => Circle.exp (Complex.arg z)) {0}ᶜ := by
      refine (IsInducing.continuousOn_iff (g := fun u : Circle => (u : ℂ)) ⟨rfl⟩).2 ?_
      refine (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz => by simpa using hz).congr fun z hz => ?_
      show ((Circle.exp (Complex.arg z) : Circle) : ℂ) = z / (‖z‖ : ℂ)
      rw [Circle.coe_exp, eq_div_iff (by simpa using hz), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z
    exact IsInducing.subtypeVal.continuousOn_iff.2 (hc.continuous.comp_continuousOn
      (hdir.prodMk ((continuous_norm.continuousOn.log fun z hz => by simpa using hz).neg)))
  -- compact sets of the region with its annulus stay off the far end
  have hfar : ∀ C : Set P, IsCompact C → ∃ N : ℝ, ∀ z t, N ≤ t →
      ∀ h, (⟨c (z, t), h⟩ : P) ∉ C := by
    intro C hC
    obtain ⟨n, hn⟩ := hC.elim_directed_cover
      (fun n : ℕ => (Subtype.val ⁻¹' (U ∪ c '' (univ ×ˢ Iio (n : ℝ))) : Set P))
      (fun n => (hU.union (hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio))).preimage
        continuous_subtype_val)
      (fun y _ => by
        rcases y.2 with hy | ⟨⟨z, t⟩, hy⟩
        · exact mem_iUnion.2 ⟨0, Or.inl hy⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt t
          exact mem_iUnion.2 ⟨n, Or.inr ⟨(z, t), ⟨trivial, hn⟩, hy⟩⟩)
      (Monotone.directed_le fun m n h => preimage_mono (union_subset_union_right _
        (image_mono (prod_mono_right (Iio_subset_Iio (Nat.cast_le.2 h))))))
    refine ⟨(n : ℝ), fun z t ht h hmem => ?_⟩
    rcases hn hmem with hU' | ⟨q, ⟨-, hq⟩, he⟩
    · exact absurd ((hcU z t).1 hU') (not_lt.2 ((Nat.cast_nonneg n).trans ht))
    · rw [hc.injective he] at hq
      exact absurd hq (not_lt.2 ht)
  have hκc : Continuous κ := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, hκ0, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro C ⟨-, hC⟩
      obtain ⟨N, hN⟩ := hfar C hC
      filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-N))] with z hz
      by_cases hz0 : z = 0
      · exact Or.inr (by simp [hz0, hκ0])
      · refine Or.inl ⟨cP z, hN _ _ ?_ (cP z).2, (hκne hz0).symm⟩
        have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
        linarith
    · refine ((OnePoint.continuous_coe.continuousAt.comp
        (hcPc.continuousAt (isOpen_compl_singleton.mem_nhds hz)))).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
      exact (hκne hy).symm
  -- its coordinate
  let f : Circle × ℝ → ℂ := fun q => (Real.exp (-q.2) : ℂ) * q.1
  have hfne : ∀ q, f q ≠ 0 := fun q =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)
  have hfn : ∀ q, ‖f q‖ = Real.exp (-q.2) := fun q => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_pos (Real.exp_pos _)]
  have hg : ∀ z : ℂ, z ≠ 0 → f (Circle.exp (Complex.arg z), -Real.log ‖z‖) = z := fun z hz => by
    simp only [f, neg_neg, Real.exp_log (norm_pos_iff.2 hz), Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hcPf : ∀ q, (cP (f q) : B) = c q := fun q => by
    refine congrArg c (Prod.ext (Circle.ext ?_) (by simp [hfn]))
    have h := Complex.norm_mul_exp_arg_mul_I (f q)
    rw [hfn] at h
    rw [Circle.coe_exp]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) h
  have hκi : Function.Injective κ := fun y z h => by
    by_cases hy : y = 0 <;> by_cases hz : z = 0
    · rw [hy, hz]
    · simp [hy, hκ0, hκne hz] at h
    · simp [hz, hκ0, hκne hy] at h
    · rw [hκne hy, hκne hz, OnePoint.coe_eq_coe] at h
      rw [← hg y hy, ← hg z hz, hc.injective (congrArg Subtype.val h)]
  have hκO : ∀ O : Set ℂ, ((↑) ⁻¹' (κ '' O) : Set P) = Subtype.val ⁻¹' (c '' (f ⁻¹' O)) := by
    intro O
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hz0 : z ≠ 0 := fun h => OnePoint.infty_ne_coe x (by rw [← hκ0, ← h, hzx])
      rw [hκne hz0, OnePoint.coe_eq_coe] at hzx
      exact ⟨_, show f _ ∈ O by rwa [hg z hz0], congrArg Subtype.val hzx⟩
    · rintro ⟨q, hq, hqx⟩
      exact ⟨f q, hq, (hκne (hfne q)).trans (congrArg _ (Subtype.ext ((hcPf q).trans hqx)))⟩
  have hfO : ∀ O, IsOpen O → IsOpen ((↑) ⁻¹' (κ '' O) : Set P) := fun O hO =>
    hκO O ▸ (hc.isOpenMap _ (hO.preimage (by fun_prop))).preimage continuous_subtype_val
  have hκop : IsOpenEmbedding κ := .of_continuous_injective_isOpenMap hκc hκi fun O hO => by
    by_cases h0 : (0 : ℂ) ∈ O
    · refine (OnePoint.isOpen_iff_of_mem'
        (show (∞ : OnePoint P) ∈ κ '' O from ⟨0, h0, hκ0⟩)).2 ⟨?_, hfO O hO⟩
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO 0 h0
      refine IsCompact.of_isClosed_subset (s := Subtype.val ⁻¹'
        (closure U ∪ c '' (univ ×ˢ Icc 0 (max 0 (-Real.log r))))) ?_ (hfO O hO).isClosed_compl ?_
      · rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
          inter_eq_right.2 (union_subset hclP
            ((image_subset_range _ _).trans subset_union_right))]
        exact isClosed_closure.isCompact.union
          ((isCompact_univ.prod isCompact_Icc).image hc.continuous)
      · intro x hx
        rcases x.2 with hxU | ⟨⟨z, t⟩, hq⟩
        · exact Or.inl (subset_closure hxU)
        · by_cases ht : t < 0
          · exact Or.inl (subset_closure (show (x : B) ∈ U from hq ▸ (hcU z t).2 ht))
          refine Or.inr ⟨(z, t), ⟨trivial, not_lt.1 ht, not_lt.1 fun htr => hx ?_⟩, hq⟩
          rw [hκO]
          refine ⟨(z, t), hrO ?_, hq⟩
          rw [mem_ball_zero_iff, hfn]
          exact (Real.lt_log_iff_exp_lt hr).1
            (by linarith [le_max_right (0 : ℝ) (-Real.log r)])
    · have hn : (∞ : OnePoint P) ∉ κ '' O := by
        rintro ⟨z, hz, hze⟩
        rw [hκi (hze.trans hκ0.symm)] at hz
        exact h0 hz
      exact (OnePoint.isOpen_iff_of_notMem hn).2 (hfO O hO)
  have hκr : range κ = insert ∞ ((↑) '' {x : P | (x : B) ∈ range c}) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : z = 0
      · exact Or.inl (by rw [hz, hκ0])
      · exact Or.inr ⟨cP z, mem_range_self _, (hκne hz).symm⟩
    · rintro (rfl | ⟨x, ⟨q, hq⟩, rfl⟩)
      · exact ⟨0, hκ0⟩
      · exact ⟨f q, (hκne (hfne q)).trans (congrArg _ (Subtype.ext ((hcPf q).trans hq)))⟩
  have := simplyConnectedSpace_capped hU hUc hc hcU w hw hloop hκop hκ0 hκr
  -- the capped surface is a sphere
  have hint : Canon.manifoldInterior 2 (OnePoint P) = univ := eq_univ_of_forall fun y => by
    let R := Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
    induction y using OnePoint.rec with
    | infty =>
      exact ⟨(hκop.toOpenPartialHomeomorph κ).symm.trans R, by simp [R, ← hκ0]⟩
    | coe x =>
      have : Nonempty P := ⟨x⟩
      obtain ⟨e, he⟩ := hB x
      refine ⟨((OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _).symm.trans
        (hP.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans (e.trans R), ?_⟩
      simp [R, he, OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv (x := x)]
  obtain ⟨Θ⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hint
  -- the region with its annulus is a plane
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let st := stereographic' 2 (Θ ∞)
  have hsrc : st.source = {Θ ∞}ᶜ := stereographic'_source _
  have hmem : ∀ x : P, Θ (x : OnePoint P) ∈ st.source := fun x => hsrc ▸ fun h =>
    OnePoint.coe_ne_infty x (Θ.injective h)
  let h : P → ℂ := fun x => Complex.orthonormalBasisOneI.repr.symm (st (Θ (x : OnePoint P)))
  have hhc : Continuous h := Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    (st.continuousOn.comp_continuous (Θ.continuous.comp OnePoint.continuous_coe) hmem)
  have hhs : Function.Surjective h := fun z => by
    have hz : Complex.orthonormalBasisOneI.repr z ∈ st.target :=
      (stereographic'_target (n := 2) (Θ ∞)).symm ▸ mem_univ _
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1
      (show Θ.symm (st.symm (Complex.orthonormalBasisOneI.repr z)) ≠ ∞ from fun e => by
        have := st.map_target hz
        rw [hsrc] at this
        exact this (by rw [← e]; simp))
    exact ⟨x, by simp [h, hx, st.right_inv hz]⟩
  have hhi : Function.Injective h := fun x y e => OnePoint.coe_injective (Θ.injective
    (st.injOn (hmem x) (hmem y) (Complex.orthonormalBasisOneI.repr.symm.injective e)))
  have hho : IsOpenMap h := fun O hO => by
    rw [show h '' O = Complex.orthonormalBasisOneI.repr.symm '' (st '' (Θ '' ((↑) '' O))) by
      simp only [← image_comp]; rfl]
    refine Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenMap _
      (st.isOpen_image_of_subset_source
        (Θ.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO)) ?_)
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact hmem x
  let H : P ≃ₜ ℂ := (Equiv.ofBijective h ⟨hhi, hhs⟩).toHomeomorphOfContinuousOpen hhc hho
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
  let γ : Circle → P := fun z => ⟨c (z, 0), Or.inr (mem_range_self _)⟩
  have hγ : Continuous γ := (hc.continuous.comp (by fun_prop)).subtype_mk _
  obtain ⟨Ψ, hΨ⟩ := Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere
    (J := range (H ∘ γ)) ⟨_, H.continuous.comp hγ, H.injective.comp fun z z' e =>
      (Prod.ext_iff.1 (hc.injective (congrArg Subtype.val e))).1, rfl⟩
  let G : P ≃ₜ ℂ := H.trans Ψ
  have hGsph : ∀ x : P, ‖G x‖ = 1 ↔ (x : B) ∈ frontier U := fun x => by
    rw [← mem_sphere_zero_iff_norm, ← hΨ, show G x = Ψ (H x) from rfl,
      Ψ.injective.mem_set_image, ← hfr]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg Subtype.val (H.injective hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg H (Subtype.ext hz)⟩
  let A : Set ℂ := G '' ((↑) ⁻¹' U)
  have hAo : IsOpen A := G.isOpenMap _ (hU.preimage continuous_subtype_val)
  have hApre : IsPreconnected A := by
    have : A = range (G ∘ fun x : U => (⟨x, Or.inl x.2⟩ : P)) := by
      ext z
      exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨_, x.2, e⟩⟩
    rw [this]
    exact isPreconnected_range (G.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hAcl : closure A = G '' ((↑) ⁻¹' closure U) := by
    rw [← G.image_closure, IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe, inter_eq_right.2 (show U ⊆ P from subset_union_left)]
  have hAb : Bornology.IsBounded (closure A) := by
    rw [hAcl]
    refine ((IsInducing.subtypeVal.isCompact_iff.2 ?_).image G.continuous).isBounded
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hclP]
    exact isClosed_closure.isCompact
  have hAs : ∀ z ∈ A, ‖z‖ ≠ 1 := by
    rintro _ ⟨x, hx, rfl⟩ h1
    exact (hU.frontier_eq ▸ (hGsph x).1 h1).2 hx
  have hAin : ∀ z ∈ closure A, ‖z‖ ≠ 1 → z ∈ A := by
    rw [hAcl]
    rintro _ ⟨x, hx, rfl⟩ h1
    exact ⟨x, by_contra fun hxU => h1 ((hGsph x).2 (hU.frontier_eq ▸ ⟨hx, hxU⟩)), rfl⟩
  have hAball : A ⊆ ball 0 1 := by
    have hout : IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ) :=
      Jordan.isPreconnected_compl_closedBall 0 1
    rcases hApre.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => by
        rcases lt_or_gt_of_ne (hAs z hz) with h | h
        · exact Or.inl (mem_ball_zero_iff.2 h)
        · exact Or.inr fun h' => (mem_closedBall_zero_iff.1 h').not_gt h) with hsub | hsub
    · exact hsub
    · exfalso
      obtain ⟨x, hx⟩ := hUc.nonempty
      have hfull := hout.subset_of_closure_inter_subset hAo
        ⟨G ⟨x, Or.inl hx⟩, hsub ⟨_, hx, rfl⟩, ⟨_, hx, rfl⟩⟩ fun z hz => hAin z hz.1 fun h1 =>
          hz.2 (mem_closedBall_zero_iff.2 h1.le)
      obtain ⟨R, hR⟩ := hAb.subset_closedBall 0
      have hz : ((max R 1 + 1 : ℝ) : ℂ) ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [le_max_right R 1]), not_le]
        linarith [le_max_right R 1]
      have := mem_closedBall_zero_iff.1 (hR (subset_closure (hfull hz)))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 1])] at this
      linarith [le_max_left R 1]
  have hA : A = ball 0 1 := by
    refine hAball.antisymm ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      hAo ?_ fun z hz => hAin z hz.1 (mem_ball_zero_iff.1 hz.2).ne)
    obtain ⟨x, hx⟩ := hUc.nonempty
    exact ⟨G ⟨x, Or.inl hx⟩, hAball ⟨_, hx, rfl⟩, ⟨_, hx, rfl⟩⟩
  refine ⟨fun z => (G.symm z : B), hP.isOpenEmbedding_subtypeVal.comp G.symm.isOpenEmbedding,
    ?_, ?_⟩
  · rw [← closure_ball (0 : ℂ) one_ne_zero, ← hA, hAcl, ← image_image Subtype.val G.symm,
      ← image_comp G.symm G, G.symm_comp_self, image_id,
      Subtype.image_preimage_coe, inter_eq_right.2 hclP]
  · rw [← hA, ← image_image Subtype.val G.symm, ← image_comp G.symm G, G.symm_comp_self,
      image_id,
      Subtype.image_preimage_coe, inter_eq_right.2 (show U ⊆ P from subset_union_left)]

end Manifold3
