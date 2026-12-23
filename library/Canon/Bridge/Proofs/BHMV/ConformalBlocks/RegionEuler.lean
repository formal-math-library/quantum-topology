import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairCapping
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Extension

/-!
# The Euler characteristic of a region off a primitive diagram

A component of the complement of a primitive diagram with at least two curves on a closed
connected surface is the capped surface without the centres of its ends. If a curve in it does
not separate it, cutting shows that the capped surface has Euler characteristic at most `0`;
otherwise the region is a holed disc, and then it has at least three ends. So its Euler
characteristic is at most `-1`, and at most `2` minus the number of ends.

## Main results

* `Canon.HasEulerChar.compl_finset`: removing finitely many points of a surface;
* `Canon.CappedRegion.exists_hasEulerChar`: the bound.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- Finitely many points removed lower the Euler characteristic of a surface by their number. -/
theorem HasEulerChar.compl_finset {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T1Space X] (s : Finset X) {χ : ℤ}
    (h : HasEulerChar X χ) : HasEulerChar ↥((s : Set X)ᶜ) (χ - s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact h.of_homeomorph ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (by simp)))
  | @insert a s ha ih =>
    let O : Opens X := ⟨(s : Set X)ᶜ, s.finite_toSet.isClosed.isOpen_compl⟩
    let a' : O := ⟨a, ha⟩
    have h2 := HasEulerChar.compl_point (X := O) (a := a')
      (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ _) ih
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← sub_sub]
    refine h2.of_homeomorph
      { toFun := fun y => ⟨y.1.1, fun hy => by
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hy | hy
          · exact y.2 (Subtype.ext hy)
          · exact y.1.2 hy⟩
        invFun := fun y => ⟨⟨y.1, fun hy => y.2 (Finset.mem_insert_of_mem hy)⟩, fun hy =>
          y.2 (Finset.mem_insert.2 (.inl (congrArg Subtype.val hy)))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {P : SimpleDiagram (𝓡 2) F} {x : F}

namespace CappedRegion

variable (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The region is homeomorphic to the capped surface without the centres. -/
theorem nonempty_homeomorph_compl_centres :
    Nonempty (↥((Set.range fun k => C.chart k 0)ᶜ) ≃ₜ ↥(connectedComponentIn P.supportᶜ x)) := by
  set Z := (Set.range fun k => C.chart k 0)ᶜ
  have hld : ∀ w : Z, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ C.toRegion w := fun w =>
    C.isLocalDiffeomorphAt_toRegion w fun k hk => w.2 ⟨k, hk.symm⟩
  have hZ : IsOpen Z := (finite_range _).isClosed.isOpen_compl
  have hloc : IsLocalHomeomorph fun w : Z => C.toRegion w :=
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
      ((IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
        (s := Z) fun w => hld w).comp
            hZ.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        fun w _ => w.2))
  have he : IsOpenEmbedding fun w : Z => C.toRegion w :=
    hloc.isOpenEmbedding_of_injective fun v w h => Subtype.ext (C.injOn_toRegion v.2 w.2 h)
  exact ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    ((image_eq_range C.toRegion Z).symm.trans C.image_toRegion))⟩

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- If a curve of the region does not separate it, the capped surface has nonpositive Euler
characteristic. -/
theorem le_zero_of_nonseparating {δ : SimpleClosedCurve (𝓡 2) F}
    (hδ : δ.range ⊆ connectedComponentIn P.supportᶜ x)
    (hpre : IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range)) {χ : ℤ}
    (hχ : HasEulerChar C.surface.carrier χ) : χ ≤ 0 := by
  classical
  have := C.connectedSpace
  let R := connectedComponentIn P.supportᶜ x
  set Z := Set.range fun k => C.chart k 0
  have hRne : R.Nonempty := ⟨δ 0, hδ ⟨0, rfl⟩⟩
  have : Nonempty C.surface.carrier := C.connectedSpace.toNonempty
  set inv := invFunOn C.toRegion Zᶜ
  have hmem : ∀ y ∈ R, inv y ∈ Zᶜ ∧ C.toRegion (inv y) = y := fun y hy =>
    ⟨invFunOn_mem (C.image_toRegion.ge hy), invFunOn_eq (C.image_toRegion.ge hy)⟩
  have hZ : IsOpen Zᶜ := (finite_range _).isClosed.isOpen_compl
  have hinv : ∀ y ∈ R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ inv y := by
    intro y hy
    obtain ⟨Φ, hw, hΦ⟩ := C.isLocalDiffeomorphAt_toRegion (inv y) fun k hk =>
      (hmem y hy).1 ⟨k, hk.symm⟩
    have hy' : Φ.toPartialEquiv (inv y) = y := (hΦ hw).symm.trans (hmem y hy).2
    have hyT : y ∈ Φ.target := hy' ▸ Φ.map_source hw
    have hsrc : IsOpen (Φ.target ∩ Φ.toPartialEquiv.symm ⁻¹' Zᶜ) :=
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hZ
    refine ⟨
      { toPartialEquiv :=
          (Φ.toOpenPartialHomeomorph.restrOpen Zᶜ hZ).toPartialEquiv.symm
        open_source := (Φ.toOpenPartialHomeomorph.restrOpen Zᶜ hZ).open_target
        open_target := (Φ.toOpenPartialHomeomorph.restrOpen Zᶜ hZ).open_source
        contMDiffOn_toFun := Φ.contMDiffOn_invFun.mono fun z hz => hz.1
        contMDiffOn_invFun := Φ.contMDiffOn_toFun.mono fun z hz => hz.1 }, ?_, fun z hz => ?_⟩
    · refine ⟨hyT, ?_⟩
      show Φ.toPartialEquiv.symm y ∈ Zᶜ
      rw [← hy', Φ.toPartialEquiv.left_inv hw]
      exact (hmem y hy).1
    · obtain ⟨hz1, hz2⟩ : z ∈ Φ.target ∧ Φ.toPartialEquiv.symm z ∈ Zᶜ := hz
      have hs := Φ.toPartialEquiv.map_target hz1
      have hzz : C.toRegion (Φ.toPartialEquiv.symm z) = z :=
        (hΦ hs).trans (Φ.toPartialEquiv.right_inv hz1)
      have hzR : z ∈ R := hzz ▸ C.image_toRegion.le (mem_image_of_mem _ hz2)
      exact C.injOn_toRegion (hmem z hzR).1 hz2 ((hmem z hzR).2.trans hzz.symm)
  have hinvinj : InjOn inv R := fun a ha b hb h => by
    rw [← (hmem a ha).2, h, (hmem b hb).2]
  obtain ⟨δ₁, hδ₁⟩ := δ.exists_range_eq_image (fun y hy => hinv y (hδ hy)) (hinvinj.mono hδ)
  have himg : δ₁.rangeᶜ ∩ Zᶜ = inv '' (R \ δ.range) := by
    ext w
    constructor
    · rintro ⟨hw, hwZ⟩
      have hR : C.toRegion w ∈ R := C.image_toRegion.le (mem_image_of_mem _ hwZ)
      have hww : inv (C.toRegion w) = w :=
        C.injOn_toRegion (hmem _ hR).1 hwZ (hmem _ hR).2
      exact ⟨_, ⟨hR, fun h => hw (hδ₁.ge ⟨_, h, hww⟩)⟩, hww⟩
    · rintro ⟨y, ⟨hy, hyδ⟩, rfl⟩
      refine ⟨fun h => ?_, (hmem y hy).1⟩
      obtain ⟨y', hy', he⟩ := hδ₁.le h
      exact hyδ (hinvinj (hδ hy') hy he ▸ hy')
  have hden : δ₁.rangeᶜ ⊆ closure (δ₁.rangeᶜ ∩ Zᶜ) := fun w hw => by
    have hW := δ₁.isCompact_range.isClosed.isOpen_compl
    have hd : Dense (Zᶜ) := by
      simpa using dense_compl_finset_surface (finite_range fun k => C.chart k 0).toFinset
    exact hd.open_subset_closure_inter hW hw
  have hcut : IsPreconnected δ₁.rangeᶜ := (himg ▸ hpre.image inv fun y hy =>
    (hinv y hy.1).contMDiffAt.continuousAt.continuousWithinAt).subset_closure
    inter_subset_left hden
  obtain ⟨K⟩ := SimpleClosedCurve.nonempty_cutAndCap δ₁
  have hne : K.disc₁ 0 ≠ K.disc₂ 0 := fun h =>
    disjoint_left.1 K.disjoint_discs ⟨0, rfl⟩ ⟨0, h.symm⟩
  have h2 := ClosedOrientedManifold.hasEulerChar_add_two_of_cut δ₁ hne
    K.contMDiffOn_toFun.continuousOn K.contMDiffOn_invFun.continuousOn K.mapsTo_toFun
    K.mapsTo_invFun K.leftInvOn K.rightInvOn hχ
  have : ConnectedSpace K.surface.carrier := by
    have hpre' : IsPreconnected ({K.disc₁ 0, K.disc₂ 0}ᶜ : Set K.surface.carrier) := by
      rw [← image_eq_iff_surjOn_mapsTo.2 ⟨K.rightInvOn.surjOn K.mapsTo_invFun, K.mapsTo_toFun⟩]
      exact hcut.image _ K.contMDiffOn_toFun.continuousOn
    have hd : Dense ({K.disc₁ 0, K.disc₂ 0}ᶜ : Set K.surface.carrier) := by
      simpa using dense_compl_finset_surface (Set.toFinite {K.disc₁ 0, K.disc₂ 0}).toFinset
    exact { toPreconnectedSpace := ⟨hd.closure_eq ▸ hpre'.closure⟩
            toNonempty := ⟨K.disc₁ 0⟩ }
  obtain ⟨χ', hχ', hle⟩ := K.surface.exists_hasEulerChar_le_two
  have := hχ'.unique h2
  omega

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A region off at least two curves on a connected surface has an end. -/
theorem numEnds_ne_zero [ConnectedSpace F]
    (hn : 1 < P.numComponents) (hx : x ∉ P.support) : C.numEnds ≠ 0 := fun h0 => by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : IsEmpty (Fin C.numEnds) := h0 ▸ inferInstance
  refine false_of_isClopen hn hx ∅ subsingleton_empty ⟨?_, ?_⟩
  · simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
    exact isClosed_of_closure_subset (C.closure_subset.trans (by simp))
  · simpa using P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A region which its curves separate has more than one end. -/
theorem false_of_one_end_of_separates (hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F,
      δ.range ⊆ connectedComponentIn P.supportᶜ x →
        ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range))
    (k : Fin C.numEnds) {others : Fin 0 → Fin C.numEnds} (hor : Set.range others = {k}ᶜ) :
    False := by
  have hoi : Injective others := fun i => i.elim0
  obtain ⟨e, he⟩ := C.exists_regionChart_of_separates hsep k hoi hor Fin.elim0 one_pos one_lt_two
    (fun i => i.elim0) fun i => i.elim0
  have hK : ∀ v : ℂ, v ∈ closedBall (0 : ℂ) 1 →
      (3 : ℝ) • Complex.orthonormalBasisOneI.repr v ∈ holedDisc (Fin.elim0 : Fin 0 → _) 1 := by
    intro v hv
    simp only [holedDisc, iUnion_of_empty, sdiff_empty, mem_closedBall_zero_iff, norm_smul,
      LinearIsometryEquiv.norm_map] at hv ⊢
    norm_num
    linarith
  refine P.not_boundsDisc (C.curve k) (SimpleClosedCurve.boundsDisc_of_isDiscMap
    (F := fun v => e ((3 : ℝ) • Complex.orthonormalBasisOneI.repr v)) ⟨?_, ?_⟩ ?_)
  · exact fun v hv => ((he.isLocalDiffeomorphAt _ (hK v hv)).contMDiffAt.continuousAt.comp
      (f := fun v : ℂ => (3 : ℝ) • Complex.orthonormalBasisOneI.repr v)
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt
  · exact (he.injOn_holedDisc (fun i => i.elim0) fun i => i.elim0).comp
      ((smul_right_injective _ three_ne_zero).comp
        Complex.orthonormalBasisOneI.repr.injective).injOn hK
  · rw [← he.image_outer, ← image_image e]
    congr 1
    rw [← image_image (fun v : EuclideanSpace ℝ (Fin 2) => (3 : ℝ) • v),
      LinearIsometryEquiv.image_sphere, map_zero, image_smul, smul_sphere' three_ne_zero,
      smul_zero]
    norm_num

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A region off a primitive diagram with at least two curves which its curves separate has at
least three ends. -/
theorem three_le_numEnds_of_separates [ConnectedSpace F] (hprim : P.IsPrimitive)
    (hn : 1 < P.numComponents) (hx : x ∉ P.support) (hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F,
      δ.range ⊆ connectedComponentIn P.supportᶜ x →
        ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range)) :
    3 ≤ C.numEnds := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨m, hm⟩ : ∃ m, C.numEnds = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (C.numEnds_ne_zero hn hx)
  obtain ⟨k, others, hoi, hor⟩ := exists_range_eq_compl hm
  by_contra hlt
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact C.false_of_one_end_of_separates hsep k hor
  · by_cases hcur : C.curve (others 0) = C.curve k
    · have hclosed : IsClosed (connectedComponentIn P.supportᶜ x ∪
          ⋃ i ∈ ({C.curve k} : Set (Fin P.numComponents)), (P.component i).range) := by
        rw [biUnion_singleton]
        refine isClosed_of_closure_subset ?_
        rw [closure_union, (P.component _).isCompact_range.isClosed.closure_eq]
        refine union_subset (C.closure_subset.trans (union_subset_union_right _
          (iUnion_subset fun l => ?_))) subset_union_right
        rcases eq_or_ne l k with rfl | hl
        · rfl
        · obtain ⟨i, rfl⟩ := hor.ge hl
          rw [Subsingleton.elim i 0, hcur]
      refine false_of_isClopen hn hx {C.curve k} subsingleton_singleton ⟨hclosed, ?_⟩
      simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
      exact C.isOpen_union_curve (fun h => hor.le (mem_range_self 0) h.symm) hcur.symm
    · obtain ⟨e, he⟩ := C.exists_regionChart_of_separates hsep k hoi hor
        (fun _ => 0) one_pos one_lt_two
        (fun _ => ball_subset_ball (by norm_num)) fun i j h => (h (Subsingleton.elim i j)).elim
      set L := Complex.orthonormalBasisOneI.repr
      set a : Circle × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
        (1 + 2 * (p.2 : ℝ)) • L p.1
      have hnorm : ∀ p, ‖a p‖ = 1 + 2 * (p.2 : ℝ) := fun p => by
        rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [p.2.2.1])]
      have hmem : ∀ p, a p ∈ holedDisc (fun _ : Fin 1 => 0) 1 := fun p => by
        simp only [holedDisc, iUnion_const, Set.mem_sdiff, mem_closedBall_zero_iff,
          mem_ball_zero_iff, hnorm]
        exact ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩
      have hai : Injective a := fun p p' h => by
        have h2 : (p.2 : ℝ) = p'.2 := by linarith [hnorm p, hnorm p', congrArg norm h]
        refine Prod.ext (Subtype.ext (L.injective ?_)) (Subtype.ext h2)
        simp only [a, h2] at h
        exact smul_right_injective _ (by linarith [p'.2.2.1]) h
      have hinj := he.injOn_holedDisc (fun i => by rwa [Subsingleton.elim i 0])
        fun i j _ => Subsingleton.elim i j
      have hac : Continuous a := by fun_prop
      refine (hprim hcur) ⟨e ∘ a, ((continuous_iff_continuousAt.2 fun p =>
        (he.isLocalDiffeomorphAt _ (hmem p)).contMDiffAt.continuousAt.comp
          hac.continuousAt).isClosedEmbedding
        fun p p' h => hai (hinj (hmem p) (hmem p') h)).isEmbedding, ?_, ?_⟩
      all_goals
        first
          | rw [← he.image_inner 0, image_comp]
          | rw [← he.image_outer, image_comp]
        refine congrArg _ (Subset.antisymm ?_ fun v hv => ?_)
        · rintro _ ⟨p, hp, rfl⟩
          simp only [mem_sphere_zero_iff_norm, hnorm, show p.2 = _ from hp]
          norm_num
        · rw [mem_sphere_zero_iff_norm] at hv
          refine ⟨(⟨L.symm ((‖v‖)⁻¹ • v), mem_sphere_zero_iff_norm.2 (by
            rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (by linarith)])⟩, _), rfl, ?_⟩
          simp only [a]
          rw [L.apply_symm_apply, smul_smul, hv]
          norm_num

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- **The Euler characteristic of a region** off a primitive diagram with at least two curves on
a closed connected surface is at most `-1` and at most `2` minus the number of its ends. -/
theorem exists_hasEulerChar [ConnectedSpace F] (hprim : P.IsPrimitive)
    (hn : 1 < P.numComponents) (hx : x ∉ P.support) :
    ∃ χ : ℤ, HasEulerChar ↥(connectedComponentIn P.supportᶜ x) χ ∧ χ ≤ -1 ∧
      χ + C.numEnds ≤ 2 := by
  classical
  have := C.connectedSpace
  have := C.numEnds_ne_zero hn hx
  obtain ⟨χ, hχ, hle⟩ := C.surface.exists_hasEulerChar_le_two
  have hinj : Injective fun k => C.chart k 0 := fun k l h => by_contra fun hne =>
    disjoint_left.1 (C.disjoint_chart hne) ⟨0, rfl⟩ ⟨0, h.symm⟩
  obtain ⟨e⟩ := C.nonempty_homeomorph_compl_centres
  have h := (hχ.compl_finset (Finset.univ.image fun k => C.chart k 0)).of_homeomorph
    ((Homeomorph.setCongr (by simp)).trans e)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  refine ⟨_, h, ?_⟩
  by_cases hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F, δ.range ⊆ connectedComponentIn P.supportᶜ x →
      ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range)
  · have := C.three_le_numEnds_of_separates hprim hn hx hsep
    omega
  · simp only [not_forall, not_not] at hsep
    obtain ⟨δ, hδ, hpre⟩ := hsep
    have := C.le_zero_of_nonseparating hδ hpre hχ
    omega

end CappedRegion

end Canon

end
