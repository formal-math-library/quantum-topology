/-
The two halves of a curve which crosses the two curves of a marking once each.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Bicollar
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Surface.CrossOnce

/-!
# The two halves of a curve

A closed curve which crosses each of the two curves of a marking once is cut by them into two arcs.
These run in different pairs of pants: otherwise one pair of pants would have four circles, namely
both sides of both curves.

## Main results

* `AdditionalLemmas.Lego.side_eq_of_crossOnce`: a curve which runs in one pair of pants.
* `AdditionalLemmas.Lego.exists_arcs_of_crossOnce`: the two halves.
-/

open scoped Manifold ContDiff Topology
open Set Surface BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {P c c' w : Set S} {p p' : S}

/-- If a curve which crosses `c` once runs in one pair of pants only, then this lies on both sides
of `c`. -/
theorem side_eq_of_crossOnce (hc : c ∈ M.curves) (h : CrossOnce c w) (hP : IsPants M P)
    (hwP : w ∩ region I M.curves ⊆ P) {s : Side M} (hs : sideCurve s = c) : s.1.1 = P := by
  obtain ⟨φ, hφ, hcw, hφc, hφw⟩ := h
  have h0 : φ (0, 0) ∈ c := (hcw.ge rfl).1
  have h0O : φ (0, 0) ∈ region I (M.curves \ {c}) := mem_region.2
    ⟨disjoint_left.1 (M.disjoint_boundary c hc) h0, fun d hd =>
      disjoint_left.1 (M.pairwise_disjoint hc hd.1 fun e => hd.2 e.symm) h0⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1
    ((isOpen_region M sdiff_subset).preimage hφ.continuous) (0, 0) h0O
  rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add] at hrO
  have hr' : -r < 0 := neg_lt_zero.2 hr
  have hreg : ∀ x ∈ Ioo (-r) r ×ˢ Ioo (-r) r, x.2 ≠ 0 → φ x ∈ region I M.curves := by
    intro x hx hx2
    have hxO : φ x ∈ region I (M.curves \ {c}) := hrO hx
    refine mem_region.2 ⟨(mem_region.1 hxO).1, fun d hd hxd => ?_⟩
    by_cases hdc : d = c
    · exact hx2 (hφc.le (hdc ▸ hxd : φ x ∈ c))
    · exact (mem_region.1 hxO).2 d ⟨hd, hdc⟩ hxd
  -- each half of the square lies in the pair of pants
  have hhalf : ∀ a b, a < b → Ioo a b ⊆ Ioo (-r) r → 0 ∉ Ioo a b →
      φ '' (Ioo (-r) r ×ˢ Ioo a b) ⊆ P := by
    intro a b hab hsub h0
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
    have hm : ∀ x ∈ Ioo (-r) r ×ˢ Ioo a b, φ x ∈ region I M.curves := fun x hx =>
      hreg x ⟨hx.1, hsub hx.2⟩ fun e => h0 (e ▸ hx.2)
    have ht' : ((0, t) : ℝ × ℝ) ∈ Ioo (-r) r ×ˢ Ioo a b := ⟨⟨hr', hr⟩, ht⟩
    exact subset_of_isPreconnected hP
      ((isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ.continuous.continuousOn)
      (image_subset_iff.2 hm) ⟨_, mem_image_of_mem φ ht', hwP ⟨hφw.ge rfl, hm _ ht'⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxs⟩ := mem_closure_iff_nhds.1
    (sideCurve_subset_closure s (hs.symm ▸ h0 : φ (0, 0) ∈ sideCurve s)) _
      (hφ.isOpenMap.image_mem_nhds (prod_mem_nhds (Ioo_mem_nhds hr' hr) (Ioo_mem_nhds hr' hr)))
  have hxP : φ x ∈ P := by
    rcases lt_trichotomy x.2 0 with h | h | h
    · exact hhalf (-r) 0 hr' (Ioo_subset_Ioo_right hr.le) (fun h => h.2.false)
        ⟨x, ⟨hx.1, hx.2.1, h⟩, rfl⟩
    · exact absurd (hφc.ge h) ((mem_region.1 (subset_region s.1.2 hxs)).2 c hc)
    · exact hhalf 0 r hr (Ioo_subset_Ioo_left hr'.le) (fun h => h.1.false)
        ⟨x, ⟨hx.1, h, hx.2.2⟩, rfl⟩
  exact (eq_or_disjoint hP s.1.2).resolve_right fun hd => disjoint_left.1 hd hxs hxP

/-- **The two halves of a curve which crosses two curves once.**  If these are the curves of a
marking, the halves run in two different pairs of pants. -/
theorem exists_arcs_of_crossOnce (hM : M.curves = {c, c'}) (hd : Disjoint c c')
    (hw : IsSimpleClosedCurve w) (hwI : w ⊆ I.interior S) (h : CrossOnce c w)
    (h' : CrossOnce c' w) (hp : c ∩ w = {p}) (hp' : c' ∩ w = {p'}) :
    ∃ P Q A B : Set S, IsPants M P ∧ IsPants M Q ∧ P ≠ Q ∧ Jordan.IsArc A p' p ∧
      Jordan.IsArc B p p' ∧ A ∪ B = w ∧ A \ {p', p} ⊆ P ∧ B \ {p, p'} ⊆ Q := by
  have hpc := hp.ge rfl
  have hpc' := hp'.ge rfl
  have hcM : c ∈ M.curves := hM ▸ Or.inl rfl
  have hcM' : c' ∈ M.curves := hM ▸ Or.inr rfl
  obtain ⟨γ, hγ, hγw⟩ := hw
  obtain ⟨A, B, hA, hB, hAB, -⟩ := Jordan.IsJordanCurve.exists_isArc_union_eq
    ⟨γ, hγ.continuous, hγ.injective, hγw⟩ hpc.2 hpc'.2
      fun e => disjoint_left.1 hd hpc.1 (e ▸ hpc'.1)
  have hreg : ∀ x ∈ w, x ∉ ({p, p'} : Set S) → x ∈ region I M.curves := fun x hx hxp => by
    rw [hM]
    refine mem_region.2 ⟨?_, ?_⟩
    · rw [← mem_compl_iff, ModelWithCorners.compl_boundary]
      exact hwI hx
    · rintro d (rfl | rfl) hxd
      exacts [hxp (.inl (hp.le ⟨hxd, hx⟩)), hxp (.inr (hp'.le ⟨hxd, hx⟩))]
  have key : ∀ D : Set S, Jordan.IsArc D p p' → D ⊆ w → ∃ P, IsPants M P ∧ D \ {p, p'} ⊆ P := by
    intro D hD hDw
    obtain ⟨x, hx⟩ : (D \ {p, p'}).Nonempty :=
      closure_nonempty_iff.1 ⟨p, hD.left_mem_closure_diff⟩
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (hreg x (hDw hx.1) hx.2)
    exact ⟨P, hP, subset_of_isPreconnected hP hD.isPreconnected_diff
      (fun y hy => hreg y (hDw hy.1) hy.2) ⟨x, hx, hxP⟩⟩
  obtain ⟨P, hP, hAP⟩ := key A hA (hAB ▸ subset_union_left)
  obtain ⟨Q, hQ, hBQ⟩ := key B hB (hAB ▸ subset_union_right)
  refine ⟨P, Q, A, B, hP, hQ, ?_, hA.symm, hB, hAB, pair_comm p p' ▸ hAP, hBQ⟩
  -- otherwise all four sides of the two curves belong to one pair of pants
  rintro rfl
  have hwP : w ∩ region I M.curves ⊆ P := fun x hx => by
    have hxp : x ∉ ({p, p'} : Set S) := by
      rintro (rfl | rfl)
      exacts [(mem_region.1 hx.2).2 c hcM hpc.1, (mem_region.1 hx.2).2 c' hcM' hpc'.1]
    rcases hAB.ge hx.1 with h | h
    exacts [hAP ⟨h, hxp⟩, hBQ ⟨h, hxp⟩]
  obtain ⟨s, t, hst⟩ := exists_areOpposite hcM
  obtain ⟨s', t', hst'⟩ := exists_areOpposite hcM'
  have e1 := side_eq_of_crossOnce hcM h hP hwP hst.left
  have e2 := side_eq_of_crossOnce hcM h hP hwP hst.right
  have e3 := side_eq_of_crossOnce hcM' h' hP hwP hst'.left
  have e4 := side_eq_of_crossOnce hcM' h' hP hwP hst'.right
  have hne : ∀ u v : Side M, u.1.1 = P → v.1.1 = P → u ≠ v → u.2 ≠ v.2 := fun u v hu hv huv e =>
    huv (Prod.ext (Subtype.ext (hu.trans hv.symm)) e)
  have hcc : ∀ u v : Side M, sideCurve u = c → sideCurve v = c' → u ≠ v := by
    rintro u _ hu hv rfl
    exact disjoint_left.1 hd hpc.1 (hu.symm.trans hv ▸ hpc.1)
  have h1 := hne _ _ e1 e2 hst.ne
  have h2 := hne _ _ e3 e4 hst'.ne
  have h3 := hne _ _ e1 e3 (hcc _ _ hst.left hst'.left)
  have h4 := hne _ _ e1 e4 (hcc _ _ hst.left hst'.right)
  have h5 := hne _ _ e2 e3 (hcc _ _ hst.right hst'.left)
  have h6 := hne _ _ e2 e4 (hcc _ _ hst.right hst'.right)
  omega

end AdditionalLemmas.Lego
