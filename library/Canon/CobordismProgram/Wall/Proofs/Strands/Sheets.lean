import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Curves moving in time are unions of sheets

A family of curves on which the time has no critical point is, over the box, a finite covering of
the times and parameters.  These form a contractible space, so through each point goes one sheet:
the graph of a continuous map of times and parameters into `ℝ^∞`, smooth in the time.

## Main definitions

* `CobordismProgram.Strands.span I`: the times and parameters over the box.
* `CobordismProgram.Strands.IsSheet M f`: a map whose graph over the span lies in a family.

## Main results

* `CobordismProgram.Strands.exists_isSheet`, `IsSheet.eq_of_apply_eq`: one sheet through each
  point.
* `CobordismProgram.Strands.finite_setOf_isSheet`: there are finitely many sheets.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Strands

variable {l : ℕ} {k : Fin 1 → ℕ}

/-- The times and parameters over the box of a grid in one direction. -/
def span (I : IntervalGrid k l) : Set (ℝ × TopologicalSimplex l) :=
  {q | (I 0).lo 0 q.2 < q.1 ∧ q.1 < (I 0).hi (Fin.last _) q.2}

/-- A point is over the box when its time and parameter are in the span. -/
theorem timeParam_mem_box_iff (I : IntervalGrid k l) (p : Point 1 l) :
    timeParam p ∈ I.box ↔ (p.1.2 0, p.2) ∈ span I :=
  ⟨fun h ↦ h 0, fun h i ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact h⟩

/-- The lower end of the box is below the upper one. -/
theorem lo_zero_lt_hi_last (I : IntervalFamily (k 0) l) (s : TopologicalSimplex l) :
    I.lo 0 s < I.hi (Fin.last _) s :=
  (I.lo_lt_hi 0 s).trans_le (I.monotone_hi s (Fin.le_last 0))

/-- The span is open. -/
theorem isOpen_span (I : IntervalGrid k l) : IsOpen (span I) :=
  (isOpen_lt (((I 0).continuous_lo _).comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst (((I 0).continuous_hi _).comp continuous_snd))

/-- The middle of the box. -/
def centre (I : IntervalGrid k l) (s : TopologicalSimplex l) : ℝ :=
  ((I 0).lo 0 s + (I 0).hi (Fin.last _) s) / 2

/-- The middle lies in the box. -/
theorem centre_mem_span (I : IntervalGrid k l) (s : TopologicalSimplex l) :
    (centre I s, s) ∈ span I := by
  have := lo_zero_lt_hi_last (I 0) s
  constructor <;> simp only [centre] <;> linarith

/-- The middle moves continuously. -/
theorem continuous_centre (I : IntervalGrid k l) : Continuous (centre I) :=
  (((I 0).continuous_lo _).add ((I 0).continuous_hi _)).div_const 2

/-- The span is the product of the unit interval and the simplex. -/
def spanHomeo (I : IntervalGrid k l) : span I ≃ₜ Ioo (0 : ℝ) 1 × TopologicalSimplex l where
  toFun q := (⟨(q.1.1 - (I 0).lo 0 q.1.2) / ((I 0).hi (Fin.last _) q.1.2 - (I 0).lo 0 q.1.2), by
      have := q.2.1
      have := q.2.2
      rw [mem_Ioo, lt_div_iff₀ (sub_pos.2 (lo_zero_lt_hi_last _ _)),
        div_lt_one (sub_pos.2 (lo_zero_lt_hi_last _ _))]
      constructor <;> linarith⟩, q.1.2)
  invFun x := ⟨((I 0).lo 0 x.2 + x.1.1 * ((I 0).hi (Fin.last _) x.2 - (I 0).lo 0 x.2), x.2), by
      have h := sub_pos.2 (lo_zero_lt_hi_last (I 0) x.2)
      constructor <;> simp only
      · nlinarith [mul_pos x.1.2.1 h]
      · nlinarith [mul_pos (sub_pos.2 x.1.2.2) h]⟩
  left_inv q := by
    have h := (sub_pos.2 (lo_zero_lt_hi_last (I 0) q.1.2)).ne'
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp [div_mul_cancel₀ _ h]
  right_inv x := by
    have h := (sub_pos.2 (lo_zero_lt_hi_last (I 0) x.2)).ne'
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [mul_div_cancel_right₀ _ h]
  continuous_toFun := by
    have hlo := (I 0).continuous_lo 0
    have hhi := (I 0).continuous_hi (Fin.last _)
    have ht : Continuous fun q : span I ↦
        (q.1.1 - (I 0).lo 0 q.1.2) / ((I 0).hi (Fin.last _) q.1.2 - (I 0).lo 0 q.1.2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun q ↦
        (sub_pos.2 (lo_zero_lt_hi_last (I 0) q.1.2)).ne'
    exact (ht.subtype_mk _).prodMk (by fun_prop)
  continuous_invFun := by
    have hlo := (I 0).continuous_lo 0
    have hhi := (I 0).continuous_hi (Fin.last _)
    fun_prop

/-- The span is contractible. -/
theorem contractibleSpace_span (I : IntervalGrid k l) : ContractibleSpace (span I) := by
  have : ContractibleSpace (TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  exact (spanHomeo I).contractibleSpace

/-- The span is locally path connected. -/
theorem locallyPathConnectedSpace_span (I : IntervalGrid k l) :
    LocallyPathConnectedSpace (span I) :=
  have : LocallyPathConnectedSpace (TopologicalSimplex l) :=
    (convex_stdSimplex ℝ (Fin (l + 1))).locallyPathConnectedSpace
  (isOpen_span I).locallyPathConnectedSpace

/-- The time is nowhere critical on a family of curves. -/
def IsMoving (M : Set (Point 1 l)) : Prop :=
  ∀ p ∈ M, ∃ v ∈ verticalTangent M p, v.2 0 ≠ 0

variable {I : IntervalGrid k l} {M : Set (Point 1 l)} {N : ℕ}

/-- Near a point where the time moves a family of curves is the graph of a map of times and
parameters. -/
theorem exists_localSection (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' M)) (hr : IsMoving M) {p : Point 1 l}
    (hp : p ∈ M) :
    ∃ (O : Set (ℝ × TopologicalSimplex l)) (W : Set (Point 1 l))
      (f : ℝ × TopologicalSimplex l → (Fin N → ℝ) × (Fin 1 → ℝ)),
      IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres f O ∧
        (∀ q ∈ O, inclPoint N (f q, q.2) ∈ M ∧ (f q).2 0 = q.1) ∧
        ∀ x ∈ W, x ∈ M → (x.1.2 0, x.2) ∈ O ∧ inclPoint N (f (x.1.2 0, x.2), x.2) = x := by
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))
  obtain ⟨v, hv, hv0⟩ := hr p hp
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  rw [verticalTangent_inclPoint hN] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hw0 : τ w ≠ 0 := hv0
  obtain ⟨T, π, O, W, g, hT, hπ, hπτ, hO, hW, hqW, hg, hval, huniq⟩ :=
    hfam.exists_graph_preserving hp τ ⟨w, hw, hw0⟩
  have : FiniteDimensional ℝ T := Module.finite_of_finrank_eq_succ hT
  have hsurj : Function.Surjective (τ.toLinearMap ∘ₗ T.subtype) := fun r ↦
    ⟨(r / τ w) • π w, by simp [hπτ, hw0]⟩
  have hinj : Function.Injective (τ.toLinearMap ∘ₗ T.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hT])).2 hsurj
  let w₁ : T := (τ w)⁻¹ • π w
  have hw₁ : τ (w₁ : (Fin N → ℝ) × (Fin 1 → ℝ)) = 1 := by simp [w₁, hπτ, hw0]
  let r : ℝ →L[ℝ] T := ContinuousLinearMap.toSpanSingleton ℝ w₁
  have hτr : ∀ t, τ (r t : (Fin N → ℝ) × (Fin 1 → ℝ)) = t := fun t ↦ by simp [r, hw₁]
  let P : Point 1 l → ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l :=
    fun x ↦ (projLinear 1 N x.1, x.2)
  refine ⟨{s | (r s.1, s.2) ∈ O}, P ⁻¹' W, fun s ↦ g (r s.1, s.2), ?_, ?_, ?_,
    hg.comp_right hO r, fun s hs ↦ ⟨(hval _ hs).1, ?_⟩, fun x hxW hx ↦ ?_⟩
  · exact hO.preimage ((r.continuous.comp continuous_fst).prodMk continuous_snd)
  · exact hW.preimage (((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd)
  · change (projLinear 1 N (inclPoint N q).1, (inclPoint N q).2) ∈ W
    rw [inclPoint_eq, projLinear_inclLinear]
    exact hqW
  · change τ (g (r s.1, s.2)) = s.1
    rw [← hπτ, (hval _ hs).2, hτr]
  · have ex : inclPoint N (P x) = x := inclPoint_projLinear (hN x hx)
    obtain ⟨hxO, hxg⟩ := huniq (P x) hxW (by rw [mem_preimage, ex]; exact hx)
    have e : r (x.1.2 0) = π (P x).1 := hinj <| by
      change τ (r (x.1.2 0) : (Fin N → ℝ) × (Fin 1 → ℝ)) =
        τ (π (P x).1 : (Fin N → ℝ) × (Fin 1 → ℝ))
      rw [hτr, hπτ]
      rfl
    refine ⟨?_, ?_⟩
    · change (r (x.1.2 0), x.2) ∈ O
      rw [e]
      exact hxO
    · change inclPoint N (g (r (x.1.2 0), x.2), x.2) = x
      rw [e]
      exact (congrArg (fun y ↦ inclPoint N (y, x.2)) hxg).trans ex

/-- Over the box the time and parameter. -/
def spanMap (hM : IsBordismFamily I M) (p : M) : span I :=
  ⟨(p.1.1.2 0, p.1.2), (timeParam_mem_box_iff I p.1).1 (hM.mem_box p.1 p.2)⟩

/-- The time and parameter are continuous. -/
theorem continuous_spanMap (hM : IsBordismFamily I M) : Continuous (spanMap hM) :=
  ((((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).prodMk
    continuous_snd).comp continuous_subtype_val).subtype_mk _

/-- The time and parameter form a proper map. -/
theorem isProperMap_spanMap (hM : IsBordismFamily I M) : IsProperMap (spanMap hM) := by
  have : LocallyCompactSpace (span I) := (isOpen_span I).locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_spanMap hM, fun K hK ↦ ?_⟩
  let K' : Set ((Fin 1 → ℝ) × TopologicalSimplex l) :=
    (fun q : span I ↦ ((fun _ ↦ q.1.1), q.1.2)) '' K
  have hK' : IsCompact K' := hK.image
    (show Continuous fun q : span I ↦ (((fun _ ↦ q.1.1) : Fin 1 → ℝ), q.1.2) by fun_prop)
  have hsub : K' ⊆ I.box := by
    rintro _ ⟨q, -, rfl⟩ i
    obtain rfl := Subsingleton.elim i 0
    exact q.2
  refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
  convert hM.proper K' hK' hsub using 1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, spanMap hM x, hx, Prod.ext (funext fun i ↦ by
      obtain rfl := Subsingleton.elim i 0
      rfl) rfl⟩
  · rintro ⟨hp, x, hx, hxp⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    have e : spanMap hM ⟨p, hp⟩ = x := Subtype.ext (Prod.ext
      (congrFun (congrArg Prod.fst hxp) 0).symm (congrArg Prod.snd hxp).symm)
    exact mem_preimage.2 (e ▸ hx)

variable (hM : IsBordismFamily I M) (hr : IsMoving M)

include hr in
/-- The time and parameter form a covering map. -/
theorem isCoveringMap_spanMap : IsCoveringMap (spanMap hM) := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hloc : IsLocalHomeomorph (spanMap hM) := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro p
    obtain ⟨O, W, f, hO, hW, hpW, hf, hval, huniq⟩ := exists_localSection hN hfam hr p.2
    refine ⟨Subtype.val ⁻¹' W, (hW.preimage continuous_subtype_val).mem_nhds hpW,
      .of_continuous_injective_isOpenMap ((continuous_spanMap hM).comp continuous_subtype_val) ?_
        (IsOpenMap.of_nhds_le ?_)⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : spanMap hM x = spanMap hM y)
      have h' := congrArg Subtype.val h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
      refine Subtype.ext (Subtype.ext ?_)
      rw [← (huniq x.1 hx x.2).2, ← (huniq y.1 hy y.2).2,
        show x.1.1.2 0 = y.1.1.2 0 from h₁, show x.1.2 = y.1.2 from h₂]
    · intro x V hV
      rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hV
      obtain ⟨V₁, hV₁, hsub₁⟩ := hV
      rw [nhds_subtype_eq_comap, mem_comap] at hV₁
      obtain ⟨V₀, hV₀, hsub₀⟩ := hV₁
      let c : span I → Point 1 l := fun q ↦ inclPoint N (f q.1, q.1.2)
      obtain ⟨hxO, hxc⟩ := huniq x.1.1 x.2 x.1.2
      have hc : ContinuousAt c (spanMap hM x.1) := by
        refine (continuous_inclPoint N).continuousAt.comp (ContinuousAt.prodMk ?_ (by fun_prop))
        exact ContinuousAt.comp (g := f) (f := Subtype.val) (x := spanMap hM x.1)
          (hf.continuousOn.continuousAt (hO.mem_nhds hxO)) continuous_subtype_val.continuousAt
      have hcx : c (spanMap hM x.1) = x.1.1 := hxc
      have hV' : ∀ᶠ q in 𝓝 (spanMap hM x.1), c q ∈ V₀ ∩ W :=
        hc.eventually_mem (by rw [hcx]; exact inter_mem hV₀ (hW.mem_nhds x.2))
      have hO' : ∀ᶠ q in 𝓝 (spanMap hM x.1), q.1 ∈ O :=
        continuous_subtype_val.continuousAt.eventually_mem (hO.mem_nhds hxO)
      filter_upwards [hV', hO'] with q hq hqO
      obtain ⟨hqM, hqt⟩ := hval _ hqO
      have e : spanMap hM ⟨c q, hqM⟩ = q := Subtype.ext (Prod.ext hqt rfl)
      have := hsub₁ (a := ⟨⟨c q, hqM⟩, hq.2⟩) (hsub₀ (a := ⟨c q, hqM⟩) hq.1)
      exact e ▸ this
  have hP := isProperMap_spanMap hM
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hP.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ ↦ ?_)
      hloc.isLocalHomeomorphOn)
  have hd : _root_.IsDiscrete (spanMap hM ⁻¹' {q}) := by
    refine (_root_.IsDiscrete.of_openPartialHomeomorph (spanMap hM) subset_rfl fun e _ ↦ ?_)
    obtain ⟨φ, he, hφ⟩ := hloc e
    exact ⟨φ, he, hφ.symm⟩
  exact (hP.isCompact_preimage isCompact_singleton).finite hd

/-- A sheet of a family: a continuous map of times and parameters whose graph lies in it. -/
structure IsSheet (I : IntervalGrid k l) (M : Set (Point 1 l))
    (f : C(span I, ℕ → ℝ)) : Prop where
  /-- The graph lies in the family. -/
  mem : ∀ q : span I, (((f q, fun _ ↦ q.1.1), q.1.2) : Point 1 l) ∈ M

include hM hr in
/-- **Through each point of a family goes a sheet.** -/
theorem exists_isSheet {p : Point 1 l} (hp : p ∈ M) :
    ∃ f, IsSheet I M f ∧ f (spanMap hM ⟨p, hp⟩) = p.1.1 := by
  have := contractibleSpace_span I
  have := locallyPathConnectedSpace_span I
  obtain ⟨F, ⟨h₁, h₂⟩, -⟩ := (isCoveringMap_spanMap hM hr).existsUnique_continuousMap_lifts
    (.id _) (spanMap hM ⟨p, hp⟩) ⟨p, hp⟩ rfl
  refine ⟨⟨fun q ↦ (F q).1.1.1, by fun_prop⟩, ⟨fun q ↦ ?_⟩, ?_⟩
  · have e := congrArg Subtype.val (congrFun h₂ q)
    convert (F q).2 using 1
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) (congrArg Prod.snd e).symm
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg Prod.fst e).symm
  · change (F _).1.1.1 = p.1.1
    rw [h₁]

include hM hr in
/-- Sheets which meet are equal. -/
theorem IsSheet.eq_of_apply_eq {f f' : C(span I, ℕ → ℝ)} (hf : IsSheet I M f)
    (hf' : IsSheet I M f') {q : span I} (h : f q = f' q) : f = f' := by
  have := contractibleSpace_span I
  have := locallyPathConnectedSpace_span I
  let G : ∀ g : C(span I, ℕ → ℝ), IsSheet I M g → C(span I, M) := fun g hg ↦
    ⟨fun q ↦ ⟨((g q, fun _ ↦ q.1.1), q.1.2), hg.mem q⟩, by fun_prop⟩
  have e : ∀ g hg, spanMap hM ∘ G g hg = ContinuousMap.id _ := fun g hg ↦
    funext fun q ↦ Subtype.ext rfl
  have := ((isCoveringMap_spanMap hM hr).existsUnique_continuousMap_lifts (.id _) q
    (G f hf q) rfl).unique ⟨rfl, e f hf⟩
    (y₂ := G f' hf') ⟨Subtype.ext (by simp [G, h]), e f' hf'⟩
  exact ContinuousMap.ext fun x ↦ congrArg (fun H : C(span I, M) ↦ (H x).1.1.1) this

include hM hr in
/-- **There are finitely many sheets.** -/
theorem finite_setOf_isSheet : {f | IsSheet I M f}.Finite := by
  let q : span I := ⟨_, centre_mem_span I (stdSimplex.vertex 0)⟩
  let ev : C(span I, ℕ → ℝ) → Point 1 l := fun f ↦ ((f q, fun _ ↦ q.1.1), q.1.2)
  refine Finite.of_finite_image (f := ev) ?_ fun f hf f' hf' e ↦
    hf.eq_of_apply_eq hM hr hf' (congrArg (fun p : Point 1 l ↦ p.1.1) e)
  have hfin := (isCoveringMap_spanMap hM hr q).discreteTopology_fiber
  refine (((isProperMap_spanMap hM).isCompact_preimage isCompact_singleton).finite
    (isDiscrete_iff_discreteTopology.2 hfin) |>.image Subtype.val).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨_, hf.mem q⟩, Subtype.ext rfl, rfl⟩

open scoped Classical in
/-- A map on the span as a map of all times and parameters. -/
def onPlane (f : C(span I, ℕ → ℝ)) (q : ℝ × TopologicalSimplex l) : ℕ → ℝ :=
  if h : q ∈ span I then f ⟨q, h⟩ else 0

/-- The extension on the span. -/
theorem onPlane_apply (f : C(span I, ℕ → ℝ)) {q : ℝ × TopologicalSimplex l} (h : q ∈ span I) :
    onPlane f q = f ⟨q, h⟩ :=
  dif_pos h

/-- The extension is continuous on the span. -/
theorem continuousOn_onPlane (f : C(span I, ℕ → ℝ)) : ContinuousOn (onPlane f) (span I) :=
  continuousOn_iff_continuous_domRestrict.2 <| f.continuous.congr fun q ↦ (onPlane_apply f q.2).symm

include hr in
/-- The sheets are smooth in the time, in the first coordinates. -/
theorem IsSheet.exists_isSmoothAlongFibres {f : C(span I, ℕ → ℝ)} (hf : IsSheet I M f)
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' M)) :
    IsSmoothAlongFibres (fun q ↦ fun j : Fin N ↦ onPlane f q j)
      (span I) := by
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  obtain ⟨O, W, g, hO, hW, hpW, hg, hval, huniq⟩ :=
    exists_localSection hN hfam hr (hf.mem ⟨q, hq⟩)
  let c : span I → Point 1 l := fun x ↦ ((f x, fun _ ↦ x.1.1), x.1.2)
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.1
    (hW.preimage (show Continuous c by fun_prop))
  have hqO : q ∈ O := (huniq _ hpW (hf.mem ⟨q, hq⟩)).1
  have hqU : q ∈ U := (Set.ext_iff.1 hUW ⟨q, hq⟩).2 hpW
  refine ⟨O ∩ U ∩ span I, (hO.inter hU).inter (isOpen_span I), ⟨⟨hqO, hqU⟩, hq⟩, ?_⟩
  refine ((hg.comp_left (ContinuousLinearMap.fst ℝ _ _)).mono
    fun x hx ↦ hx.1.1).congr ((hO.inter hU).inter (isOpen_span I)) fun x hx ↦ ?_
  have e := (huniq _ ((Set.ext_iff.1 hUW ⟨x, hx.2⟩).1 hx.1.2) (hf.mem ⟨x, hx.2⟩)).2
  funext j
  rw [onPlane_apply f hx.2]
  have := congrArg (fun p : Point 1 l ↦ p.1.1 j) e
  simpa [inclPoint] using this.symm

end CobordismProgram.Strands
