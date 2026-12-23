/-
New curves in the pieces of a surface cut along essential curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.Checks.SurfaceCurves.AnnulusCurves
import Canon.Lemmas.Checks.SurfaceCurves.PieceCurves
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.Surface.PlaneChartsDomain
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# New curves in the pieces of a cut surface

## Main statements

* `Checks.exists_curve_of_piece`: a piece of positive genus or with at least four ends holds an
  essential simple closed curve which is parallel to no cut, if no two cuts are parallel.
-/

open Set Function Topology Metric Surface

noncomputable section

namespace Checks

variable {X : Type*} [TopologicalSpace X] {P : Set (Set X)} {K : Set X} {h n : ℕ}

/-- An open disc or annulus that meets a piece of a cut surface, and is bounded by the cuts and a
curve of the piece, holds a point of a cut if no side of the curve in the piece is of its type. -/
private theorem inter_nonempty (hK : ∀ x ∈ K, connectedComponentIn (⋃₀ P)ᶜ x = K) {N : Type*}
    [TopologicalSpace N] {p : ℕ} (hN : IsOfType N 0 0 p) {u : N → X} (hu : IsOpenEmbedding u)
    {C : Set K} (hC : ∀ x ∉ C, ∃ g q, IsOfType ↥(connectedComponentIn Cᶜ x) g 0 q ∧ (g, q) ≠ (0, p))
    (hCu : Disjoint (Subtype.val '' C) (range u))
    (hfr : closure (range u) ⊆ range u ∪ (Subtype.val '' C ∪ ⋃₀ P)) (hne : (K ∩ range u).Nonempty) :
    (⋃₀ P ∩ range u).Nonempty := by
  by_contra hempty
  have hPu : range u ⊆ (⋃₀ P)ᶜ := fun y hy hyP => hempty ⟨y, hyP, hy⟩
  have := hN.connectedSpace
  have hup : IsPreconnected (range u) := isPreconnected_range hu.continuous
  obtain ⟨y, hyK, hyu⟩ := hne
  have huK : range u ⊆ K := hK y hyK ▸ hup.subset_connectedComponentIn hyu hPu
  have hKP : K ⊆ (⋃₀ P)ᶜ := hK y hyK ▸ connectedComponentIn_subset _ _
  have hyC : (⟨y, hyK⟩ : K) ∉ C := fun h => disjoint_left.1 hCu ⟨⟨y, hyK⟩, h, rfl⟩ hyu
  obtain ⟨g, q, hW, hgq⟩ := hC _ hyC
  set W := connectedComponentIn Cᶜ (⟨y, hyK⟩ : K)
  have hWu : Subtype.val '' W = range u := by
    refine Subset.antisymm ?_ ?_
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_left_of_subset_union hu.isOpen_range
        isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) ?_
        ⟨y, ⟨_, mem_connectedComponentIn hyC, rfl⟩, hyu⟩
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzu : (z : X) ∈ closure (range u)
      · refine Or.inl ((hfr hzu).resolve_right fun h' => ?_)
        rcases h' with ⟨z', hz', hzz⟩ | h'
        · exact connectedComponentIn_subset _ _ hz (Subtype.ext hzz ▸ hz')
        · exact hKP z.2 h'
      · exact Or.inr hzu
    · have h1 : IsPreconnected (Subtype.val ⁻¹' range u : Set K) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_self_of_subset_right huK]
        exact hup
      have h2 := h1.subset_connectedComponentIn (F := Cᶜ) (x := ⟨y, hyK⟩) hyu fun z hz hzC =>
        disjoint_left.1 hCu ⟨z, hzC, rfl⟩ hz
      exact fun z hz => ⟨⟨z, huK hz⟩, h2 hz, rfl⟩
  have e : N ≃ₜ W := hu.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hWu.symm).trans
    (IsEmbedding.subtypeVal.homeomorphImage W).symm)
  obtain ⟨h1, h2⟩ := BordismPresentation.Markings.eq_of_isOfType hW (hN.of_homeomorph e)
  exact hgq (Prod.ext h1 h2)

/-- A plane or open annulus mapped injectively into a surface is open in it. -/
private theorem isOpenEmbedding_of_injective (hX : ∀ x : X, IsPlanarAt x) {N : Type*}
    [TopologicalSpace N] {p : ℕ} (hN : IsOfType N 0 0 p) {u : N → X} (hu : Continuous u)
    (hi : Injective u) : IsOpenEmbedding u :=
  .of_continuous_injective_isOpenMap hu hi
    (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id injective_id hN.isPlanarAt hX
      hu hi)

/-- **New curves in the pieces.**  Let a surface be cut along disjoint essential simple closed
curves.  A piece of positive genus or with at least four ends holds an essential simple closed curve
that is parallel to none of the cuts, unless two cuts are parallel to each other. -/
theorem exists_curve_of_piece [T2Space X] (hX : ∀ x : X, IsPlanarAt x)
    (hP : ∀ c ∈ P, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) (hd : P.Pairwise Disjoint)
    (hK : ∀ x ∈ K, connectedComponentIn (⋃₀ P)ᶜ x = K) (hKo : IsOpen K) (hKt : IsOfType ↥K h 0 n)
    (hn : 1 ≤ h ∨ 4 ≤ n) :
    ∃ C ⊆ K, IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve C ∧
      ∀ c ∈ P, CoboundAnnulus C c → ∃ c' ∈ P, c' ≠ c ∧ CoboundAnnulus c' c := by
  obtain ⟨C', hC', hC'n⟩ := exists_curve_of_isOfType hKt hn
  have := hKt.connectedSpace
  obtain ⟨⟨k, hk⟩⟩ : Nonempty K := inferInstance
  have hKP : K ⊆ (⋃₀ P)ᶜ := hK k hk ▸ connectedComponentIn_subset _ _
  set C : Set X := Subtype.val '' C' with hC
  have hCK : C ⊆ K := Subtype.coe_image_subset K C'
  have hCs : IsSimpleClosedCurve C := hC'.image IsEmbedding.subtypeVal
  -- a cut that meets an open set bounded by the curve and other cuts lies in it
  have hsub : ∀ {U T : Set X}, IsOpen U → closure U ⊆ U ∪ (C ∪ T) → ∀ c ∈ P, Disjoint c T →
      (c ∩ U).Nonempty → c ⊆ U := fun {U T} hU hUT c hc hcT hne => by
    obtain ⟨γ, hγ, rfl⟩ := (hP c hc).1
    refine (isPreconnected_range hγ.continuous).subset_left_of_subset_union hU
      isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
      (fun y hy => ?_) hne
    by_cases hyU : y ∈ closure U
    · refine Or.inl ((hUT hyU).resolve_right fun h' => ?_)
      rcases h' with h' | h'
      · exact hKP (hCK h') ⟨_, hc, hy⟩
      · exact disjoint_left.1 hcT hy h'
    · exact Or.inr hyU
  -- a path that begins on the curve meets the piece again
  have hpath : ∀ {p : unitInterval → X}, Continuous p → p 0 ∈ C →
      ∃ t ∈ Ioo (0 : unitInterval) 1, p t ∈ K := fun {p} hp h0 => by
    have hdense : Dense (Ioo (0 : unitInterval) 1) := fun t => by
      rw [closure_Ioo zero_ne_one]
      exact ⟨t.2.1, t.2.2⟩
    obtain ⟨t, h1, h2⟩ := hdense.inter_open_nonempty _ (hKo.preimage hp) ⟨0, hCK h0⟩
    exact ⟨t, h2, h1⟩
  refine ⟨C, hCK, hCs, fun hcon => ?_, fun c hc ⟨f, hf, hf0, hf1⟩ => ?_⟩
  · -- the curve bounds no disc
    obtain ⟨f, hf, hfC⟩ := hcon.boundsDisk_of_hasPlaneCharts fun x => by
      obtain ⟨e, he⟩ := hX x
      exact ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, he⟩
    let u : ℂ → X := fun w =>
      f ⟨Homeomorph.unitBall w, ball_subset_closedBall (Homeomorph.unitBall w).2⟩
    have hu : IsOpenEmbedding u := isOpenEmbedding_of_injective hX isOfType_complex
      (hf.continuous.comp (by fun_prop)) fun v w h =>
        Homeomorph.unitBall.injective (Subtype.ext (Subtype.mk.inj (hf.injective h)))
    have hur : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → f z ∈ range u := fun z hz =>
      ⟨Homeomorph.unitBall.symm ⟨z, mem_ball_zero_iff.2 hz⟩, congrArg f (Subtype.ext (by simp))⟩
    have hcl : closure (range u) ⊆ range u ∪ (C ∪ ∅) := by
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      refine (closure_minimal (range_comp_subset_range _ f)
        (isCompact_range hf.continuous).isClosed).trans ?_
      rintro _ ⟨z, rfl⟩
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h1 | h1
      · exact Or.inl (hur z h1)
      · exact Or.inr (Or.inl (hfC.le ⟨z, h1, rfl⟩))
    have hCu : Disjoint C (range u) := disjoint_right.2 (by
      rintro _ ⟨w, rfl⟩ hw
      obtain ⟨z, hz, hzw⟩ := hfC.ge hw
      have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
      rw [hf.injective hzw] at hz
      exact h1.ne hz)
    have hne : (K ∩ range u).Nonempty := by
      have hm : ∀ t : unitInterval, ((1 - t : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
        linarith [t.2.1]
      obtain ⟨t, ht, htK⟩ := hpath (p := fun t => f ⟨_, hm t⟩) (hf.continuous.comp (by fun_prop))
        (hfC.le ⟨⟨_, hm 0⟩, by simp, rfl⟩)
      refine ⟨_, htK, hur _ ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
      linarith [show (0 : ℝ) < t from ht.1]
    obtain ⟨y, ⟨c, hc, hyc⟩, hyu⟩ := inter_nonempty hK isOfType_complex hu (fun x hx => by
      obtain ⟨g, q, h1, h2, -⟩ := hC'n x hx
      exact ⟨g, q, h1, h2⟩) hCu (hcl.trans (by gcongr; exact empty_subset _)) hne
    have hcu := hsub hu.isOpen_range hcl c hc (disjoint_empty c) ⟨y, hyc, hyu⟩
    obtain ⟨γ, hγ, rfl⟩ := (hP c hc).1
    let δ : C(Circle, ℂ) :=
      ⟨fun z => hu.isEmbedding.toHomeomorph.symm ⟨γ z, hcu (mem_range_self z)⟩,
        hu.isEmbedding.toHomeomorph.symm.continuous.comp (hγ.continuous.subtype_mk _)⟩
    refine (hP _ hc).2 ⟨⟨γ, hγ.continuous⟩, hγ, rfl, ?_⟩
    convert ((id_nullhomotopic ℂ).comp_left δ).comp_right ⟨u, hu.continuous⟩ using 1
    ext z
    exact (congrArg Subtype.val
      (hu.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ z, hcu (mem_range_self z)⟩)).symm
  · -- an annulus between the curve and a cut
    by_cases h4 : 4 ≤ 3 * h + n
    · let u : Circle × ℝ → X := fun q => f (q.1, unitInterval.sigmoid q.2)
      have hu : IsOpenEmbedding u := isOpenEmbedding_of_injective hX isOfType_circle_prod_real
        (hf.continuous.comp (by fun_prop)) fun p q hpq => by
          have h1 := hf.injective hpq
          exact Prod.ext (Prod.mk.inj h1).1 (unitInterval.sigmoid_injective (Prod.mk.inj h1).2)
      have hui : range u ⊆ f '' {q | q.2 ≠ 0 ∧ q.2 ≠ 1} := by
        rintro _ ⟨q, rfl⟩
        exact ⟨_, ⟨(unitInterval.sigmoid_pos _).ne', (unitInterval.sigmoid_lt_one _).ne⟩, rfl⟩
      have hur : ∀ z : Circle, ∀ t ∈ Ioo (0 : unitInterval) 1, f (z, t) ∈ range u :=
        fun z t ht => by
          obtain ⟨s, rfl⟩ := unitInterval.range_sigmoid.ge ht
          exact ⟨(z, s), rfl⟩
      have hcl : closure (range u) ⊆ range u ∪ (C ∪ c) := by
        refine (closure_minimal (range_comp_subset_range _ f)
          (isCompact_range hf.continuous).isClosed).trans ?_
        rintro _ ⟨⟨z, t⟩, rfl⟩
        rcases eq_or_ne t 0 with rfl | h0
        · exact Or.inr (Or.inl (hf0.le ⟨_, rfl, rfl⟩))
        rcases eq_or_ne t 1 with rfl | h1
        · exact Or.inr (Or.inr (hf1.le ⟨_, rfl, rfl⟩))
        · exact Or.inl (hur z t
            ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)
      have hCu : Disjoint C (range u) := by
        rw [← hf0]
        exact ((disjoint_image_iff hf.injective).2
          (disjoint_left.2 fun q h0 h1 => h1.1 h0)).mono_right hui
      have hcu : Disjoint c (range u) := by
        rw [← hf1]
        exact ((disjoint_image_iff hf.injective).2
          (disjoint_left.2 fun q h0 h1 => h1.2 h0)).mono_right hui
      obtain ⟨t, ht, htK⟩ := hpath (p := fun t => f (1, t)) (hf.continuous.comp (by fun_prop))
        (hf0.le ⟨_, rfl, rfl⟩)
      obtain ⟨y, ⟨c', hc', hyc⟩, hyu⟩ := inter_nonempty hK isOfType_circle_prod_real hu
        (fun x hx => by
          obtain ⟨g, q, h1, -, h2⟩ := hC'n x hx
          exact ⟨g, q, h1, h2 h4⟩) hCu (hcl.trans (by gcongr; exact subset_sUnion_of_mem hc))
        ⟨_, htK, hur 1 t ht⟩
      have hne : c' ≠ c := by
        rintro rfl
        exact disjoint_left.1 hcu hyc hyu
      exact ⟨c', hc', hne, hf1 ▸ coboundAnnulus_of_subset_annulus hf (hP c' hc').1
        ((hsub hu.isOpen_range hcl c' hc' (hd hc' hc hne) ⟨y, hyc, hyu⟩).trans hui)
        fun h => (hP c' hc').2 h.isContractibleCurve⟩
    · -- the piece is the whole surface
      obtain ⟨rfl, rfl⟩ : h = 1 ∧ n = 0 := by omega
      have hKc : IsClopen K := ⟨(isCompact_iff_compactSpace.2 hKt.compactSpace).isClosed, hKo⟩
      have h1 := (isPreconnected_range hf.continuous).subset_isClopen hKc
        ⟨f (1, 0), mem_range_self _, hCK (hf0.le ⟨_, rfl, rfl⟩)⟩
      exact absurd ⟨c, hc, hf1.le ⟨(1, 1), rfl, rfl⟩⟩ (hKP (h1 (mem_range_self (1, 1))))

end Checks
