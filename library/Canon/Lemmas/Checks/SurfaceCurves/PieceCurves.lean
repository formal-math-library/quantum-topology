/-
Curves that cut an open surface into parts which are neither planes nor annuli.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Curves in open surfaces

## Main statements

* `Checks.exists_curve_of_isOfType`: an open surface of positive genus or with at least four ends
  has a simple closed curve none of whose sides is a plane and, the torus apart, none an annulus.
-/

open Set Function Topology Surface FurtherTheory.CutPieces

noncomputable section

namespace Checks

/-- Finitely many points taken out of a part of a surface without boundary become ends. -/
theorem isOfType_of_range_eq {S K : Type*} [TopologicalSpace S] [TopologicalSpace K] {W : Set S}
    {g p : ℕ} (hW : IsOfType ↥W g 0 p) {V : Finset S} (hV : (V : Set S) ⊆ W) {f : K → S}
    (hf : IsEmbedding f) (hr : range f = W \ V) : IsOfType K g 0 (p + V.card) := by
  classical
  let V' : Finset W := V.subtype (· ∈ W)
  have hV' : V'.card = V.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv => hV hv]
  let i : {x : W // x ∉ V'} → S := fun x => x.1
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hir : range i = range f := by
    rw [hr]
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x.2, fun h => hx (Finset.mem_subtype.2 h)⟩
    · exact fun ⟨h1, h2⟩ => ⟨⟨⟨y, h1⟩, fun h => h2 (Finset.mem_subtype.1 h)⟩, rfl⟩
  exact hV' ▸ (hW.compl_finset V').of_homeomorph
    (hi.toHomeomorph.trans ((Homeomorph.setCongr hir).trans hf.toHomeomorph.symm))

/-- The sides of a curve in a surface without finitely many points. -/
private theorem exists_curve_of_model {S K : Type*} [TopologicalSpace S] [TopologicalSpace K]
    {V : Finset S} (e : {x : S // x ∉ V} ≃ₜ K) {C₀ : Set S} (hC₀ : IsSimpleClosedCurve C₀)
    (hV : Disjoint C₀ V) {Q : ℕ → ℕ → Prop}
    (hQ : ∀ x ∉ C₀, ∃ g p, ∃ V₀ : Finset S, (V₀ : Set S) = connectedComponentIn C₀ᶜ x ∩ V ∧
      IsOfType ↥(connectedComponentIn C₀ᶜ x) g 0 p ∧ Q g (p + V₀.card)) :
    ∃ C : Set K, IsSimpleClosedCurve C ∧ ∀ x ∉ C, ∃ g p,
      IsOfType ↥(connectedComponentIn Cᶜ x) g 0 p ∧ Q g p := by
  let f : K → S := fun y => e.symm y
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hfr : range f = (V : Set S)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).2
    · exact fun hx => ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  have hC₀r : C₀ ⊆ range f := hfr ▸ hV.subset_compl_right
  refine ⟨f ⁻¹' C₀, ?_, fun y hy => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := hC₀
    choose δ hδ using fun z => hC₀r (mem_range_self z)
    have hfδ : f ∘ δ = γ := funext hδ
    refine ⟨δ, hf.of_comp_iff.1 (hfδ ▸ hγ), ?_⟩
    rw [← hfδ, range_comp, preimage_image_eq _ hf.injective]
  · obtain ⟨g, p, V₀, hV₀, hp, hQp⟩ := hQ (f y) hy
    refine ⟨g, _, ?_, hQp⟩
    set W := connectedComponentIn C₀ᶜ (f y)
    have hfC : f '' (f ⁻¹' C₀)ᶜ = C₀ᶜ \ V := by
      rw [← preimage_compl, image_preimage_eq_inter_range, hfr, sdiff_eq]
    have hyV : f y ∉ V := (e.symm y).2
    have hcomp : f '' connectedComponentIn (f ⁻¹' C₀)ᶜ y = W \ V₀ := by
      have hVW : (V₀ : Set S) ⊆ W := hV₀ ▸ inter_subset_left
      have hy0 : f y ∈ C₀ᶜ \ V := ⟨hy, hyV⟩
      have hconn := (isOfType_of_range_eq (K := ↥(W \ (V₀ : Set S))) hp hVW IsEmbedding.subtypeVal
        Subtype.range_coe).connectedSpace
      rw [hf.image_connectedComponentIn_eq, hfC]
      refine Subset.antisymm (fun z hz => ⟨?_, fun h => ?_⟩)
        ((isConnected_iff_connectedSpace.2 hconn).isPreconnected.subset_connectedComponentIn ?_ ?_)
      · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy0) ((connectedComponentIn_subset _ _).trans sdiff_subset) hz
      · exact (connectedComponentIn_subset _ _ hz).2 (hV₀.le h).2
      · exact ⟨mem_connectedComponentIn hy, fun h => hyV (hV₀.le h).2⟩
      · exact fun z hz => ⟨connectedComponentIn_subset _ _ hz.1, fun h => hz.2 (hV₀.ge ⟨hz.1, h⟩)⟩
    refine isOfType_of_range_eq hp (hV₀ ▸ inter_subset_left) (f := fun x => f x)
      (hf.comp IsEmbedding.subtypeVal) ?_
    rw [← hcomp, image_eq_range]

/-- The sides of the core of the open annulus are open annuli. -/
private theorem isOfType_half {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x : Circle × ℝ} (hx : 0 < ε * x.2) :
    connectedComponentIn {q : Circle × ℝ | q.2 = 0}ᶜ x = {q | 0 < ε * q.2} ∧
      IsOfType ↥{q : Circle × ℝ | 0 < ε * q.2} 0 0 2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hf : IsEmbedding fun q : Circle × ℝ => (q.1, ε * Real.exp q.2) :=
    IsEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ ε hε0).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding)
  have hr : (range fun q : Circle × ℝ => (q.1, ε * Real.exp q.2)) = {q | 0 < ε * q.2} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      show 0 < ε * (ε * Real.exp p.2)
      rw [← mul_assoc, hε2, one_mul]
      positivity
    · intro (hq : 0 < ε * q.2)
      exact ⟨(q.1, Real.log (ε * q.2)), Prod.ext rfl (by
        show ε * Real.exp (Real.log (ε * q.2)) = q.2
        rw [Real.exp_log hq, ← mul_assoc, hε2, one_mul])⟩
  refine ⟨Subset.antisymm ?_ ?_,
    isOfType_circle_prod_real.of_homeomorph (hf.toHomeomorph.trans (Homeomorph.setCongr hr))⟩
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (v := {q | ε * q.2 < 0}) (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt (by fun_prop) continuous_const)
      (disjoint_left.2 fun q (h : 0 < ε * q.2) (h' : ε * q.2 < 0) => h.not_gt h')
      (fun q hq => ?_) ⟨x, mem_connectedComponentIn fun h : x.2 = 0 => by simp [h] at hx, hx⟩
    exact (mul_ne_zero hε0 (connectedComponentIn_subset _ _ hq : q.2 ≠ 0)).symm.lt_or_gt
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun q hq (h : q.2 = 0) => by
      simp [h] at hq
    exact hr ▸ isPreconnected_range hf.continuous

/-- **Curves in open surfaces.**  An open surface of positive genus or with at least four ends has a
simple closed curve none of whose sides is a plane.  Nor is one an annulus, unless the surface is a
torus. -/
theorem exists_curve_of_isOfType {K : Type*} [TopologicalSpace K] {h n : ℕ} (hK : IsOfType K h 0 n)
    (hn : 1 ≤ h ∨ 4 ≤ n) :
    ∃ C : Set K, IsSimpleClosedCurve C ∧ ∀ x ∉ C, ∃ g p,
      IsOfType ↥(connectedComponentIn Cᶜ x) g 0 p ∧
        ((g, p) ≠ (0, 1) ∧ (4 ≤ 3 * h + n → (g, p) ≠ (0, 2))) := by
  classical
  obtain _ | k := h
  · -- an annulus without points on both sides of its core
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    let V₁ : Finset (Circle × ℝ) := {(1, -1)}
    let V₂ : Finset (Circle × ℝ) :=
      (Finset.range (m + 1)).image fun k : ℕ => ((1 : Circle), (k : ℝ) + 1)
    have hV₂ : V₂.card = m + 1 := by
      rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
    have h1 : ∀ q ∈ V₁, q.2 < 0 := by simp [V₁]
    have h2 : ∀ q ∈ V₂, 0 < q.2 := by
      simp only [V₂, Finset.mem_image]
      rintro _ ⟨k, -, rfl⟩
      positivity
    have hV : (V₁ ∪ V₂).card = m + 2 := by
      rw [Finset.card_union_of_disjoint, hV₂, Finset.card_singleton]
      · omega
      · exact Finset.disjoint_left.2 fun q hq hq' => (h1 q hq).not_gt (h2 q hq')
    have hM := isOfType_circle_prod_real.compl_finset (V₁ ∪ V₂)
    rw [hV] at hM
    obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hM (by convert hK using 1; omega)
    refine exists_curve_of_model e (isSimpleClosedCurve_circle_prod_level 0) ?_ fun x hx => ?_
    · refine disjoint_right.2 fun q hq (h : q.2 = 0) => ?_
      rcases Finset.mem_union.1 hq with hq | hq
      · exact (h1 q hq).ne h
      · exact (h2 q hq).ne' h
    · rcases lt_or_gt_of_ne (hx : x.2 ≠ 0) with hx | hx
      · obtain ⟨hc, ht⟩ := isOfType_half (ε := -1) (.inr rfl) (x := x) (by linarith)
        refine ⟨0, 2, V₁, ?_, hc ▸ ht, by simp [V₁]⟩
        ext q
        rw [hc]
        constructor
        · exact fun hq => ⟨by simpa using h1 q hq, Finset.mem_union_left _ hq⟩
        · rintro ⟨hq, hqV⟩
          refine (Finset.mem_union.1 hqV).resolve_right fun h => ?_
          have : 0 < -1 * q.2 := hq
          linarith [h2 q h]
      · obtain ⟨hc, ht⟩ := isOfType_half (ε := 1) (.inl rfl) (x := x) (by linarith)
        refine ⟨0, 2, V₂, ?_, hc ▸ ht, by rw [hV₂]; simp; omega⟩
        ext q
        rw [hc]
        constructor
        · exact fun hq => ⟨by simpa using h2 q hq, Finset.mem_union_right _ hq⟩
        · rintro ⟨hq, hqV⟩
          refine (Finset.mem_union.1 hqV).resolve_left fun h => ?_
          have : 0 < 1 * q.2 := hq
          linarith [h1 q h]
  · -- a circle round a hole
    have hpl : ∀ q : standard (k + 1), IsPlanarAt q := StandardModel.exists_chart (k + 1)
    set O : Set (standard (k + 1)) := (range (holeLoop (k + 1) 0))ᶜ with hOdef
    have hO : IsOpen O := (isCompact_range (holeLoop (k + 1) 0).continuous).isClosed.isOpen_compl
    have hOc : IsConnected O := isConnected_compl_range_holeLoop (k + 1) 0
    obtain ⟨x, hx⟩ := hOc.nonempty
    obtain ⟨D, hD, hDd, hDO⟩ := exists_discs_range_subset hO hx (hpl x) n
    have hinj : Injective fun j => D j 0 := fun i j (hij : D i 0 = D j 0) => by
      by_contra hne
      exact disjoint_left.1 (hDd hne)
        (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one))
        (hij ▸ mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one))
    let V : Finset (standard (k + 1)) := Finset.univ.map ⟨_, hinj⟩
    have hVO : (V : Set (standard (k + 1))) ⊆ O := fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact hDO j (mem_range_self _)
    have hVn : V.card = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hS : IsOfType (standard (k + 1)) (k + 1) 0 0 := isOfType_of_homeomorph_standard (.refl _)
    have hM := hS.compl_finset_of_closed V
    rw [hVn] at hM
    obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hM hK
    have hc : IsSimpleClosedCurve (range (holeLoop (k + 1) 0)) :=
      ⟨_, isEmbedding_holeLoop (k + 1) 0, rfl⟩
    obtain ⟨g, hg, hgt⟩ := exists_isOfType_compl hS (ι := Unit) (fun _ => hc)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (by rwa [iUnion_const])
    rw [iUnion_const, Nat.card_unique] at hgt
    refine exists_curve_of_model e hc (disjoint_left.2 fun y hy hyV => hVO hyV hy) fun y hy => ?_
    have hOy : connectedComponentIn O y = O := hOc.isPreconnected.connectedComponentIn hy
    refine ⟨g, 2 * 1, V, ?_, ?_, ?_⟩
    · rw [hOy, inter_eq_self_of_subset_right hVO]
    · rw [hOy]
      exact hgt
    · rw [Nat.card_unique] at hg
      simp only [ne_eq, Prod.mk.injEq, not_and]
      omega

end Checks
