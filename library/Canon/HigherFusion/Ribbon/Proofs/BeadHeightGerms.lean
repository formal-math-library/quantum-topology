import Canon.HigherFusion.Ribbon.Proofs.BeadHeights

/-!
# Germs of heights glue along finite closed covers of the parameters

The height of a family read at the values of a retraction of the times onto it is a function of
all nearby times.  Over each member of a finite closed cover it is smooth along fibres when the
family there has germs of heights, so it is so everywhere, and it rises at the beads as they do.

## Main results

* `HigherFusion.Bead.HasHeightGerms.of_closedCover`
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P]

/-- A map that fixes a set near a point fixes its tangent vectors there. -/
theorem apply_eq_self_of_mem_span_tangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {A : E →L[ℝ] E} {s : Set E} {x : E} (hf : HasFDerivAt f A x)
    (hx : f x = x) (hid : ∀ᶠ y in 𝓝[s] x, f y = y) {w : E}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) : A w = w := by
  have h : EqOn A (ContinuousLinearMap.id ℝ E) (tangentConeAt ℝ s x) :=
    hf.hasFDerivWithinAt.unique_on
      ((hasFDerivWithinAt_id x s).congr_of_eventuallyEq hid hx)
  exact LinearMap.eqOn_span' (f := A.toLinearMap) (g := LinearMap.id) (fun y hy ↦ h hy) hw

/-- The height read at a retraction, from a germ of heights over a set of parameters. -/
theorem isHeight_comp_retraction {v : P → TangMember (beadPlane S) K} (hv : IsTangFamily v)
    {W : Set (Times × P)} (hW : IsOpen W) {R : Times × P → Times}
    (hR : IsSmoothAlongFibres R W) (hfix : ∀ q ∈ W, q ∈ timesTotal v → R q = q.1)
    {C : Set P} {Wj : Set (Times × C)} {Hj : Times × C → ℝ} (hHj : IsSmoothAlongFibres Hj Wj)
    (hHjv : ∀ x ∈ Wj, IsHeight c (fun s : C ↦ v s) Hj x) {H : Times × P → ℝ} {q : Times × P}
    (hq : q ∈ W) (hqC : q.2 ∈ C) (hqWj : (q.1, ⟨q.2, hqC⟩) ∈ Wj)
    (hH : (fun e ↦ H (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ Hj (R (e, q.2), ⟨q.2, hqC⟩)) :
    IsHeight c v H q := by
  refine IsHeight.congr (H := fun x ↦ Hj (R (x.1, q.2), ⟨q.2, hqC⟩)) hH fun z hz ↦ ?_
  obtain ⟨h₁, h₂⟩ := hHjv _ hqWj z hz
  have hqt : q ∈ timesTotal v := hv.mem_union hz
  have hRq : R (q.1, q.2) = q.1 := hfix q hq hqt
  refine ⟨h₁.trans ?_, fun hm w hw ↦ ?_⟩
  · simp only [hRq]
  have hd₁ : HasFDerivAt (fun e ↦ R (e, q.2)) (fibreDeriv R q) q.1 := hR.hasFDerivAt hq
  have hd₂ : HasFDerivAt (fun e ↦ Hj (e, ⟨q.2, hqC⟩)) (fibreDeriv Hj (q.1, ⟨q.2, hqC⟩))
      (R (q.1, q.2)) := by
    rw [hRq]
    exact hHj.hasFDerivAt hqWj
  have hkeep : fibreDeriv R q (timesDirection w) = timesDirection w := by
    refine apply_eq_self_of_mem_span_tangentConeAt hd₁ hRq ?_ (timesDirection_mem_span hv hz hw)
    filter_upwards [nhdsWithin_le_nhds
      ((hW.preimage (Continuous.prodMk_left q.2)).mem_nhds hq), self_mem_nhdsWithin]
      with e heW het
    exact hfix _ heW het
  change 0 < fderiv ℝ (fun e ↦ Hj (R (e, q.2), ⟨q.2, hqC⟩)) q.1 _
  erw [(hd₂.comp q.1 hd₁).fderiv]
  rw [ContinuousLinearMap.comp_apply, hkeep]
  exact h₂ hm w hw

/-- **Germs of heights glue** along finite closed covers of the parameters. -/
theorem HasHeightGerms.of_closedCover {v : P → TangMember (beadPlane S) K} (hv : IsTangFamily v)
    {ι : Type} [Finite ι] (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ s, ∃ j, s ∈ C j)
    (h : ∀ j, HasHeightGerms c fun s : C j ↦ v s) : HasHeightGerms c v := by
  classical
  intro p hp
  obtain ⟨W₀, R, hW₀, hpW₀, hR, hval, hfix⟩ := exists_retraction_timesTotal hv hp
  -- on the pieces through the point the germs, off them nothing
  have key : ∀ j, ∃ (O : Set (Times × P)) (Hj : Times × C j → ℝ), IsOpen O ∧
      (p.2 ∈ C j → p ∈ O) ∧ (p.2 ∉ C j → O = ∅) ∧
      IsSmoothAlongFibres Hj {x | (x.1, (x.2 : P)) ∈ O} ∧
      ∀ x : Times × C j, (x.1, (x.2 : P)) ∈ O → IsHeight c (fun s : C j ↦ v s) Hj x := by
    intro j
    by_cases hj : p.2 ∈ C j
    · obtain ⟨Wj, Hj, hWj, hpWj, hHj, hHjv⟩ := h j (p.1, ⟨p.2, hj⟩) hp
      obtain ⟨O, hO, hOW⟩ := (Topology.IsInducing.id.prodMap
        (Topology.IsInducing.subtypeVal (t := C j))).isOpen_iff.1 hWj
      refine ⟨O, Hj, hO, fun _ ↦ ?_, fun h' ↦ absurd hj h', hHj.mono ?_, fun x hx ↦ hHjv x ?_⟩
      · exact (Set.ext_iff.1 hOW (p.1, ⟨p.2, hj⟩)).2 hpWj
      · exact fun x hx ↦ (Set.ext_iff.1 hOW x).1 hx
      · exact (Set.ext_iff.1 hOW x).1 hx
    · exact ⟨∅, fun _ ↦ 0, isOpen_empty, fun h' ↦ absurd h' hj, fun _ ↦ rfl,
        ⟨fun _ hx ↦ hx.elim, fun _ _ hx ↦ hx.elim⟩, fun _ hx ↦ hx.elim⟩
  choose O Hj hO hpO hO' hHj hHjv using key
  let good : Set (Times × P) :=
    W₀ ∩ ⋂ j, {q | q.2 ∈ C j → q ∈ O j ∧ (R q, q.2) ∈ O j}
  obtain ⟨W, hWg, hW, hpW⟩ : ∃ W ⊆ good, IsOpen W ∧ p ∈ W := by
    refine mem_nhds_iff.1 (inter_mem (hW₀.mem_nhds hpW₀) (iInter_mem.2 fun j ↦ ?_))
    by_cases hj : p.2 ∈ C j
    · have hRp : R p = p.1 := hfix p hpW₀ hp
      have hc : ContinuousAt (fun q ↦ (R q, q.2)) p :=
        (hR.continuousOn.continuousAt (hW₀.mem_nhds hpW₀)).prodMk continuousAt_snd
      filter_upwards [(hO j).mem_nhds (hpO j hj), hc.preimage_mem_nhds
        ((hO j).mem_nhds (show (R p, p.2) ∈ O j by rw [hRp]; exact hpO j hj))] with q h₁ h₂ _
      exact ⟨h₁, h₂⟩
    · filter_upwards [continuousAt_snd.preimage_mem_nhds ((hC j).isOpen_compl.mem_nhds hj)]
        with q hq h'
      exact absurd h' hq
  have hW₀' : ∀ q ∈ W, q ∈ W₀ := fun q hq ↦ (hWg hq).1
  have hgood : ∀ j, ∀ q ∈ W, q.2 ∈ C j → q ∈ O j ∧ (R q, q.2) ∈ O j := fun j q hq hj ↦
    mem_iInter.1 (hWg hq).2 j hj
  -- the height read at the retraction
  let H : Times × P → ℝ := fun q ↦
    (((v q.2).label (inclLinear (2 + 1) 0 (R q))).map (·.1.1.2)).getD 0
  have hHeq : ∀ j, ∀ q ∈ W, ∀ hj : q.2 ∈ C j, H q = Hj j (R q, ⟨q.2, hj⟩) := fun j q hq hj ↦ by
    have ht : inclLinear (2 + 1) 0 (R q) ∈ (v q.2).base.union := hval q (hW₀' q hq)
    obtain ⟨z, hz⟩ : ∃ z, (v q.2).label (inclLinear (2 + 1) 0 (R q)) = some z := by
      obtain ⟨w, -, hw⟩ := hv.exists_label
      exact ⟨_, (hw ⟨(_, q.2), ht⟩).1⟩
    have h₁ := ((hHjv j (R q, ⟨q.2, hj⟩) (hgood j q hq hj).2) z hz).1
    simp only [H, hz, Option.map_some, Option.getD_some, h₁]
  have hev : ∀ j, ∀ q ∈ W, ∀ hj : q.2 ∈ C j,
      (fun e ↦ H (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ Hj j (R (e, q.2), ⟨q.2, hj⟩) := fun j q hq hj ↦
    eventually_of_mem ((hW.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ hHeq j (e, q.2) he hj
  have hcomp : ∀ j, IsSmoothAlongFibres (fun x : Times × C j ↦ Hj j (R (x.1, x.2), x.2))
      {x | (x.1, (x.2 : P)) ∈ W} := fun j ↦
    (hHj j).comp ((hR.mono hW₀').pullback continuous_subtype_val)
      (hW.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      ((hO j).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      fun x hx ↦ (hgood j _ hx x.2.2).2
  refine ⟨W, H, hW, hpW, ⟨fun q hq ↦ ?_, fun i ↦ ?_⟩, fun q hq ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hcov q.2
    exact ((hcomp j).1 (q.1, ⟨q.2, hj⟩) hq).congr_of_eventuallyEq (hev j q hq hj)
  · intro q hq
    have hsub : W ⊆ ⋃ j, W ∩ Prod.snd ⁻¹' C j := fun x hx ↦ by
      obtain ⟨j, hj⟩ := hcov x.2
      exact mem_iUnion.2 ⟨j, hx, hj⟩
    have := Fintype.ofFinite ι
    refine ContinuousWithinAt.mono (t := ⋃ j, W ∩ Prod.snd ⁻¹' C j) ?_ hsub
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro j
    change ContinuousWithinAt _ _ q
    by_cases hj : q.2 ∈ C j
    · have hc := (hcomp j).2 i (q.1, ⟨q.2, hj⟩) hq
      let ι' : Times × C j → Times × P := Prod.map id Subtype.val
      have hind : Topology.IsInducing ι' :=
        Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
      have himg : W ∩ Prod.snd ⁻¹' C j = ι' '' {x | (x.1, (x.2 : P)) ∈ W} := by
        ext x
        exact ⟨fun hx ↦ ⟨(x.1, ⟨x.2, hx.2⟩), hx.1, rfl⟩, by
          rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2.2⟩⟩
      have hc' : ContinuousWithinAt
          ((fun x : Times × P ↦ iteratedFDeriv ℝ i (fun e ↦ H (e, x.2)) x.1) ∘ ι')
          {x | (x.1, (x.2 : P)) ∈ W} (q.1, ⟨q.2, hj⟩) :=
        hc.congr (fun x hx ↦ ((hev j (x.1, x.2) hx x.2.2).iteratedFDeriv ℝ i).eq_of_nhds)
          ((hev j q hq hj).iteratedFDeriv ℝ i).eq_of_nhds
      unfold ContinuousWithinAt at hc' ⊢
      rw [himg, show q = ι' (q.1, ⟨q.2, hj⟩) from rfl, ← hind.map_nhdsWithin_eq, tendsto_map'_iff]
      exact hc'
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦
        hj ((hC j).closure_subset_iff.2 Subset.rfl
          (continuous_snd.closure_preimage_subset _ (closure_mono inter_subset_right hcl)))
  · obtain ⟨j, hj⟩ := hcov q.2
    exact isHeight_comp_retraction hv hW (hR.mono hW₀') (fun x hx ↦ hfix x (hW₀' x hx))
      (hHj j) (hHjv j) hq hj (hgood j q hq hj).1 (hev j q hq hj)

end HigherFusion.Bead

end
