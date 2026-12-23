/-
Cut maps of a side of a collared surface, dual to the loops through slabs.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabLoops
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Cut maps of a side

A body which slabs cut into a simply connected piece has, on itself and a collar of its boundary,
smooth circle maps with disjoint supports, dual to free generators of its group: the phase of a
slab, pulled back by the retraction of the collar, smoothed.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_slabs_notMem`: slabs moved off a point.
* `FarTopology.InstantonClosed.Casson.exists_isCutSystem`: the cut maps.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff unitInterval

namespace FarTopology.InstantonClosed.Casson

open Canon

section Thin

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → SlabDom → X}
  {U F : Set X} (h : SlabsInBody e U F)
include h

/-- **Slabs can be thinned to miss a point**, still cutting the body into a simply connected
piece. -/
theorem exists_slabs_notMem (hK : IsSimplyConnected (slabComplement e U)) (x : X) :
    ∃ e' : Fin m → SlabDom → X, SlabsInBody e' U F ∧ IsSimplyConnected (slabComplement e' U) ∧
      ∀ i, x ∉ range (e' i) := by
  obtain ⟨a, b, ha, hab, hb, hx⟩ : ∃ a b : ℝ, -1 < a ∧ a < b ∧ b < 1 ∧
      ∀ i w, e i w = x → (w.2 : ℝ) ∉ Icc a b := by
    by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = x
    · obtain ⟨⟨i, w⟩, hw⟩ := hx
      rcases le_or_gt 0 (w.2 : ℝ) with h0 | h0
      · refine ⟨-3 / 4, -1 / 4, by norm_num, by norm_num, by norm_num, fun j w' hw' hm => ?_⟩
        obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint (hw'.trans hw.symm)
        linarith [hm.2]
      · refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun j w' hw' hm => ?_⟩
        obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint (hw'.trans hw.symm)
        linarith [hm.1]
    · exact ⟨-1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        fun i w hw => absurd ⟨(i, w), hw⟩ hx⟩
  have hψ : ∀ t : Icc (-1 : ℝ) 1, (a + b) / 2 + t * ((b - a) / 2) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let ψ : SlabDom → SlabDom := fun w =>
    (w.1, ⟨(a + b) / 2 + w.2 * ((b - a) / 2), Icc_subset_Icc ha.le hb.le (hψ w.2)⟩)
  have hψc : Continuous ψ := by fun_prop
  have hψi : Injective ψ := fun v w hvw => by
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq, add_right_inj] at hvw
    exact Prod.ext hvw.1 (Subtype.ext (mul_right_cancel₀ (by linarith) hvw.2))
  let e' : Fin m → SlabDom → X := fun i => e i ∘ ψ
  have hsub : ∀ i, range (e' i) ⊆ range (e i) := fun i => range_comp_subset_range _ _
  have h' : SlabsInBody e' U F :=
    { h with
      isEmbedding := fun i => (h.isEmbedding i).comp (hψc.isClosedEmbedding hψi).isEmbedding
      range_subset := fun i => (hsub i).trans (h.range_subset i)
      mem_iff := fun i w => h.mem_iff i (ψ w)
      disjoint := fun i j hij => (h.disjoint hij).mono (hsub i) (hsub j) }
  refine ⟨e', h', ?_, fun i => ?_⟩
  · have heq : slabComplement e' U = levelPart e U {s | s ∉ Ioo a b} := by
      ext y
      simp only [slabComplement, slabInterior, levelPart, Set.mem_sdiff, mem_iUnion, mem_image,
        mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun hy i w hw hs => hy ?_, ?_⟩
      · have h2 : 0 < (b - a) / 2 := by linarith
        refine ⟨i, (w.1, ⟨((w.2 : ℝ) - (a + b) / 2) / ((b - a) / 2),
          (le_div_iff₀ h2).2 (by linarith [hs.1]), (div_le_iff₀ h2).2 (by linarith [hs.2])⟩),
          ?_, ?_⟩
        · rw [abs_lt]
          exact ⟨(lt_div_iff₀ h2).2 (by linarith [hs.1]), (div_lt_iff₀ h2).2 (by linarith [hs.2])⟩
        · rw [← hw]
          exact congrArg (e i) (Prod.ext rfl (Subtype.ext (by
            simp only [ψ, div_mul_cancel₀ _ h2.ne']; ring)))
      · rintro hy ⟨i, w, hw, rfl⟩
        refine hy i (ψ w) rfl ?_
        rw [abs_lt] at hw
        constructor <;> simp only [ψ] <;> nlinarith [hw.1, hw.2]
    rw [heq]
    refine isSimplyConnected_levels h hK (c := (a + b) / 2) ⟨by linarith, by linarith⟩
      (by simp only [mem_ofPred_eq, not_not, mem_Ioo]; constructor <;> linarith)
      (fun s hs t ht => ?_) ⟨by simp; intros; linarith, by simp; intros; linarith⟩
    simp only [mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hs ⊢
    rcases hs with hs | hs
    · have hs' : s < (a + b) / 2 := by linarith
      rw [sideLevel, if_pos hs']
      left
      nlinarith [ht.1, ht.2]
    · have hs' : ¬ s < (a + b) / 2 := by linarith
      rw [sideLevel, if_neg hs']
      right
      nlinarith [ht.1, ht.2]
  · rintro ⟨w, hw⟩
    exact hx i (ψ w) hw (hψ w.2)

omit [T2Space X] in
/-- The body is a neighbourhood of each of its points off its boundary. -/
theorem mem_nhds_of_notMem [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {x : X} (hx : x ∈ U)
    (hxF : x ∉ F) : U ∈ 𝓝 x := by
  have hy : (⟨x, hx⟩ : U) ∈ manifoldInterior 3 U := by
    by_contra hb
    exact hxF (h.boundary_eq ▸ ⟨_, hb, rfl⟩)
  obtain ⟨d, hd⟩ := hy
  have ho := isOpen_image_of_injOn_of_chartedSpace (n := 3) finrank_euclideanSpace_fin d.open_target
    (continuous_subtype_val.comp_continuousOn d.continuousOn_symm)
    fun u hu v hv huv => d.symm.injOn hu hv (Subtype.ext huv)
  refine mem_of_superset (ho.mem_nhds ⟨d ⟨x, hx⟩, d.map_source hd, ?_⟩) ?_
  · simp [d.left_inv hd]
  · rintro _ ⟨v, -, rfl⟩
    exact (d.symm v).2

/-- The phase of the `i`-th slab: a whole turn from its lower face to its upper one. -/
theorem exists_slabPhase (i : Fin m) :
    ∃ G : X → ℂ, ContinuousOn G U ∧ (∀ y, ‖G y‖ = 1) ∧ (∀ y, y ∉ range (e i) → G y = 1) ∧
      (∀ y ∈ slabComplement e U, G y = 1) ∧
      ∀ w : SlabDom, G (e i w) =
        Complex.exp (2 * Real.pi * ((((w.2 : ℝ) + 1) / 2 : ℝ) : ℂ) * Complex.I) := by
  set E : SlabDom → ℂ := fun w =>
    Complex.exp (2 * Real.pi * ((((w.2 : ℝ) + 1) / 2 : ℝ) : ℂ) * Complex.I)
  let G : X → ℂ := extend (e i) E 1
  have hGe : ∀ w, G (e i w) = E w := (h.isEmbedding i).injective.extend_apply _ _
  have hG1 : ∀ y, y ∉ range (e i) → G y = 1 := fun y hy => by
    simp only [G, extend_apply' _ _ _ hy, Pi.one_apply]
  have hGK : ∀ y ∈ slabComplement e U, G y = 1 := fun y hy => by
    by_cases hr : y ∈ range (e i)
    · obtain ⟨w, rfl⟩ := hr
      rw [hGe]
      rcases abs_eq (zero_le_one' ℝ) |>.1 (abs_level_eq_one h hy rfl) with e' | e' <;>
        simp [E, e', Complex.exp_two_pi_mul_I]
    · exact hG1 y hr
  refine ⟨G, ?_, fun y => ?_, hG1, hGK, hGe⟩
  · have hcov : U ⊆ ⋃ o : Option (Fin m),
        o.elim (slabComplement e U) (fun j => range (e j)) := fun y hy => by
      by_cases hr : ∃ p : Fin m × SlabDom, e p.1 p.2 = y
      · obtain ⟨⟨j, w⟩, hw⟩ := hr
        exact mem_iUnion.2 ⟨some j, w, hw⟩
      · exact mem_iUnion.2 ⟨none, mem_slabComplement_of_notMem hy fun j w hw => hr ⟨(j, w), hw⟩⟩
    refine ContinuousOn.mono (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun o => ?_) fun o => ?_) hcov
    · cases o with
      | none => exact h.isCompact_slabComplement.isClosed
      | some j => exact (isCompact_range (h.isEmbedding j).continuous).isClosed
    · cases o with
      | none => exact continuousOn_const.congr hGK
      | some j =>
        rcases eq_or_ne j i with rfl | hji
        · rw [continuousOn_iff_continuous_domRestrict]
          have hE : Continuous E := by fun_prop
          refine (hE.comp (h.isEmbedding j).toHomeomorph.symm.continuous).congr fun y => ?_
          obtain ⟨w, rfl⟩ := (h.isEmbedding j).toHomeomorph.surjective y
          simp only [comp_apply, Homeomorph.symm_apply_apply]
          exact (hGe w).symm
        · exact continuousOn_const.congr fun y hy =>
            hG1 y (Set.disjoint_left.1 (h.disjoint hji) hy)
  · by_cases hr : y ∈ range (e i)
    · obtain ⟨w, rfl⟩ := hr
      rw [hGe]
      simp [E, Complex.norm_exp]
    · rw [hG1 y hr, norm_one]

end Thin

section Side

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **Cut maps of a side.**  On a handlebody with a smooth collar of its boundary there are cut
maps for suitable free generators, as soon as slabs cut it into a simply connected piece. -/
theorem exists_isCutSystem {U : Set M} {collar : S × ℝ → M}
    (hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar) (hinj : Injective collar)
    (hU : ∀ p t, collar (p, t) ∈ U ↔ t ≤ 0) {g : ℕ} (hg : Canon.IsHandlebody g U)
    {e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Icc (-1 : ℝ) 1 → M} (he : SlabsInBody e U (collar '' (univ ×ˢ {0})))
    (hsc : IsSimplyConnected (slabComplement e U)) (x₀ : ↥U) :
    ∃ free f, IsCutSystem (g := g) U (U ∪ range collar) x₀ free f := by
  obtain ⟨e, he, hsc, hx₀⟩ := exists_slabs_notMem he hsc (x₀ : M)
  have hx₀K : (x₀ : M) ∈ slabComplement e U :=
    mem_slabComplement_of_notMem x₀.2 fun i w hw => hx₀ i ⟨w, hw⟩
  -- the generators
  obtain ⟨lo, hi, a, s, b, ha, hb, hs, hsurj⟩ := exists_coreLoops he hsc x₀ hx₀K
  set φ := FreeGroup.lift fun i => FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((a i).trans (s i)).trans (b i)))
  obtain ⟨ψ⟩ := hg.nonempty_mulEquiv_freeGroup x₀
  have hbij : Bijective φ := ⟨Injective.of_comp (f := ψ.symm)
    (FreeGroup.injective_of_surjective_endomorphism (f := ψ.symm.toMonoidHom.comp φ)
      (ψ.symm.surjective.comp hsurj)), hsurj⟩
  -- the open set and its retraction onto the side
  have hemb : IsOpenEmbedding collar := hloc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  have hnhds : ∀ y ∈ U, y ∉ range collar → U ∈ 𝓝 y := fun y hy hyc =>
    mem_nhds_of_notMem he hy fun hyF => hyc (image_subset_range _ _ hyF)
  set L : Set M := U ∪ range collar
  have hLo : IsOpen L := isOpen_iff_mem_nhds.2 fun y hy => by
    by_cases hyc : y ∈ range collar
    · exact mem_of_superset (hemb.isOpen_range.mem_nhds hyc) subset_union_right
    · exact mem_of_superset (hnhds y (hy.resolve_right hyc) hyc) subset_union_left
  let r : M → M := extend collar (fun z => collar (z.1, min z.2 0)) id
  have hrc : ∀ z, r (collar z) = collar (z.1, min z.2 0) := hinj.extend_apply _ _
  have hrU : ∀ y ∈ U, r y = y := fun y hy => by
    by_cases hyc : y ∈ range collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyc
      rw [hrc, min_eq_left ((hU p t).1 hy)]
    · exact extend_apply' _ _ _ hyc
  have hrL : MapsTo r L U := fun y hy => by
    by_cases hyc : y ∈ range collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyc
      rw [hrc]
      exact (hU p _).2 (min_le_right _ _)
    · rw [hrU y (hy.resolve_right hyc)]
      exact hy.resolve_right hyc
  have hrco : ContinuousOn r L := fun y hy => ContinuousAt.continuousWithinAt <| by
    by_cases hyc : y ∈ range collar
    · obtain ⟨z, rfl⟩ := hyc
      rw [← hemb.continuousAt_iff]
      refine Continuous.continuousAt ?_
      simp only [comp_def, hrc]
      exact hloc.contMDiff.continuous.comp (continuous_fst.prodMk (continuous_snd.min
        continuous_const))
    · exact continuousAt_id.congr (mem_of_superset (hnhds y (hy.resolve_right hyc) hyc)
        fun v hv => (hrU v hv).symm)
  -- the smoothed phases
  choose G hGc hGn hG1 hGK hGe using exists_slabPhase he
  let O : TopologicalSpace.Opens M := ⟨L, hLo⟩
  have : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.1 (by
    show IsSigmaCompact L
    have : L = ⋃ c : Bool, bif c then U else range collar := Set.union_eq_iUnion
    rw [this]
    refine isSigmaCompact_iUnion _ fun c => ?_
    cases c
    · exact isSigmaCompact_range hemb.continuous
    · exact he.isCompact.isSigmaCompact)
  have hF : ∀ i, Continuous fun y : O => G i (r y) - 1 := fun i =>
    (((hGc i).comp hrco hrL).domRestrict).sub continuous_const
  choose h hdist hsupp using fun i => (hF i).exists_contMDiff_approx (𝓡 3) ⊤
    (continuous_const (y := (1 / 2 : ℝ))) fun _ => by norm_num
  have hne : ∀ i (y : O), 1 + h i y ≠ 0 := fun i y e' => by
    have h1 := hdist i y
    rw [dist_eq_norm, eq_neg_of_add_eq_zero_right e',
      show (-1 : ℂ) - (G i (r y) - 1) = -G i (r y) by ring, norm_neg, hGn] at h1
    norm_num at h1
  classical
  let f : Fin g → M → ℂ := fun i y =>
    if hy : y ∈ L then ‖1 + h i ⟨y, hy⟩‖⁻¹ • (1 + h i ⟨y, hy⟩) else 1
  have hfL : ∀ i (y : O), f i y = ‖1 + h i y‖⁻¹ • (1 + h i y) := fun i y => dif_pos y.2
  have hone : ∀ i, ∀ y ∈ L, G i (r y) = 1 → f i y = 1 := fun i y hy hG => by
    have h0 : h i ⟨y, hy⟩ = 0 := by_contra fun h' => hsupp i h' (by simp [hG])
    rw [hfL i ⟨y, hy⟩, h0, add_zero, norm_one, inv_one, one_smul]
  have hev : ∀ i, ∀ y ∈ L, r y ∉ range (e i) → f i =ᶠ[𝓝 y] fun _ => 1 := fun i y hy hr =>
    mem_of_superset ((hrco.isOpen_inter_preimage hLo
      (isCompact_range (he.isEmbedding i).continuous).isClosed.isOpen_compl).mem_nhds ⟨hy, hr⟩)
      fun v hv => hone i v hv.1 (hG1 i _ hv.2)
  refine ⟨MulEquiv.ofBijective φ hbij, f,
    { contMDiffOn := fun i y hy => ContMDiffAt.contMDiffWithinAt ?_
      norm_eq_one := fun i y hy => ?_
      disjoint := fun y hy i j hij => ?_
      eventually_one := fun i => hev i x₀ (Or.inl x₀.2) (by rw [hrU _ x₀.2]; exact hx₀ i)
      exists_loop := fun i => ?_ }⟩
  · refine (contMDiffAt_subtype_iff (U := O) (x := ⟨y, hy⟩)).1 ?_
    simp only [hfL]
    refine ContDiffAt.comp_contMDiffAt (f := h i)
      (g := fun z : ℂ => ‖1 + z‖⁻¹ • (1 + z)) ?_ ((h i).contMDiff _)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + z) (h i ⟨y, hy⟩) := by fun_prop
    exact (((contDiffAt_norm ℝ (hne i ⟨y, hy⟩)).comp _ h1).inv
      (norm_ne_zero_iff.2 (hne i ⟨y, hy⟩))).smul h1
  · rw [hfL i ⟨y, hy⟩]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hne i ⟨y, hy⟩)
  · by_cases hr : r y ∈ range (e i)
    · exact Or.inr (hev j y hy (Set.disjoint_left.1 (he.disjoint hij) hr))
    · exact Or.inl (hev i y hy hr)
  -- the loop of a generator
  set p := ((a i).trans (s i)).trans (b i)
  let P : Path (0 : ℝ) 1 := ((Path.refl (0 : ℝ)).trans
    ({ toFun := fun t => (t : ℝ)
       source' := rfl
       target' := rfl } : Path (0 : ℝ) 1)).trans (Path.refl 1)
  let E : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * t * Complex.I)
  have hp : ∀ τ, G i (p τ : M) = E (P τ) ∧ ∀ j, j ≠ i → G j (p τ : M) = 1 := fun τ => by
    simp only [p, P, Path.trans_apply]
    split_ifs
    · exact ⟨by simp [E, hGK i _ (ha i _)], fun j _ => hGK j _ (ha i _)⟩
    · rw [hs, hGe]
      refine ⟨?_, fun j hj => hG1 j _ (Set.disjoint_right.1 (he.disjoint hj) ⟨_, rfl⟩)⟩
      simp only [E, Path.coe_mk_mk]
      congr 4
      ring
    · exact ⟨by simp [E, hGK i _ (hb i _), Complex.exp_two_pi_mul_I],
        fun j _ => hGK j _ (hb i _)⟩
  have hpL : ∀ τ, (p τ : M) ∈ L := fun τ => Or.inl (p τ).2
  have hGr : ∀ τ j, G j (r (p τ : M)) = G j (p τ : M) := fun τ j => by rw [hrU _ (p τ).2]
  let q : I → ℂ := fun τ => f i (p τ : M) / E (P τ)
  have hqn : ∀ τ, ‖q τ‖ = 1 ∧ 0 < (q τ).re := fun τ => by
    set y : O := ⟨(p τ : M), hpL τ⟩
    have hd : ‖(1 + h i y) - E (P τ)‖ < 1 / 2 := by
      have := hdist i y
      rw [dist_eq_norm, hGr τ i, (hp τ).1] at this
      rwa [show h i y - (E (P τ) - 1) = 1 + h i y - E (P τ) by ring] at this
    have hEn : ‖E (P τ)‖ = 1 := by simp [E, Complex.norm_exp]
    have hE0 : E (P τ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hEn]; norm_num)
    have hd' : ‖(1 + h i y) / E (P τ) - 1‖ < 1 / 2 := by
      rwa [div_sub_one hE0, norm_div, hEn, div_one]
    have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans hd'.le)).1
    rw [Complex.sub_re, Complex.one_re] at hre
    have hq : q τ = ‖1 + h i y‖⁻¹ • ((1 + h i y) / E (P τ)) := by
      show f i (y : M) / _ = _
      rw [hfL i y, smul_div_assoc]
    refine ⟨?_, ?_⟩
    · rw [hq, norm_smul, norm_inv, norm_norm, norm_div, hEn, div_one,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i y))]
    · rw [hq, Complex.smul_re, smul_eq_mul]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne i y))) (by linarith)
  have hfc : Continuous fun τ => f i (p τ : M) := by
    have : ∀ τ, f i (p τ : M) = ‖1 + h i ⟨_, hpL τ⟩‖⁻¹ • (1 + h i ⟨_, hpL τ⟩) := fun τ =>
      hfL i ⟨_, hpL τ⟩
    simp only [this]
    have hc : Continuous fun τ => 1 + h i ⟨_, hpL τ⟩ :=
      continuous_const.add ((h i).contMDiff.continuous.comp
        ((continuous_subtype_val.comp p.continuous).subtype_mk hpL))
    exact (hc.norm.inv₀ fun τ => norm_ne_zero_iff.2 (hne i _)).smul hc
  have hEc : Continuous fun τ => E (P τ) := by
    simp only [E]
    fun_prop
  let θ : C(I, ℝ) := ⟨fun τ => P τ + Complex.arg (q τ) / (2 * Real.pi),
    P.continuous.add ((continuous_iff_continuousAt.2 fun τ =>
      (Complex.continuousAt_arg (Or.inl (hqn τ).2)).comp
        (hfc.div hEc fun τ => Complex.exp_ne_zero _).continuousAt).div_const _)⟩
  refine ⟨p, θ, ?_, ?_, ?_, fun τ => ?_, fun j hj τ => hone j _ (hpL τ)
    ((hGr τ j).trans ((hp τ).2 j hj))⟩
  · exact (FreeGroup.lift_apply_of (f := fun i => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((a i).trans (s i)).trans (b i))))).symm
  · have : f i (p 0 : M) = 1 :=
      hone i _ (hpL 0) (by rw [hGr, p.source]; exact hGK i _ hx₀K)
    show P 0 + Complex.arg (f i (p 0 : M) / E (P 0)) / _ = 0
    rw [this]
    simp [E]
  · have : f i (p 1 : M) = 1 :=
      hone i _ (hpL 1) (by rw [hGr, p.target]; exact hGK i _ hx₀K)
    show P 1 + Complex.arg (f i (p 1 : M) / E (P 1)) / _ = 1
    rw [this]
    simp [E, Complex.exp_two_pi_mul_I]
  · show _ = Complex.exp (2 * Real.pi * ((P τ + Complex.arg (q τ) / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.I)
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [show 2 * (Real.pi : ℂ) * ((P τ + Complex.arg (q τ) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (P τ : ℝ) * Complex.I + Complex.arg (q τ) * Complex.I by
        push_cast; field_simp, Complex.exp_add]
    have := Complex.norm_mul_exp_arg_mul_I (q τ)
    rw [(hqn τ).1, Complex.ofReal_one, one_mul] at this
    rw [this]
    exact (mul_div_cancel₀ _ (Complex.exp_ne_zero _)).symm

end Side

end FarTopology.InstantonClosed.Casson

end
