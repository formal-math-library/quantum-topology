/-
Representatives of arcs and essential loops are connected irreducible diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.MarkedSurface.ArcCurve.Charts
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.BandGraph.CurveIsotopy
import Canon.Lemmas.MarkedSurface.NoCircleInArc
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Contractible

/-!
# The curves of arcs and essential loops

A curve that represents an arc or an essential loop is, with no regularity assumed, a connected
irreducible curve diagram: it is locally flat, a circle inside it is all of it, and a disc bounded
by it would make the loop null-homotopic or be an unpunctured monogon cut out by the arc.

## Main results

* `MarkedSurface.isIrreducible_range_of_forall_disc`;
* `MarkedSurface.IsSimpleArcCurve.isIrreducible`;
* `MarkedSurface.IsEssentialLoopCurve.isIrreducible`;
* `MarkedSurface.CurveClass.IsRepresentative.isIrreducible`.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A circle inside the image of a path that is simple up to its ends is all of it, and the path
is closed. -/
theorem eq_range_of_range_circle_subset {γ : unitInterval → S} (hγ : Continuous γ)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) {σ : Circle → S}
    (hσ : Continuous σ) (hσi : Function.Injective σ) (h : range σ ⊆ range γ) :
    γ 0 = γ 1 ∧ range σ = range γ := by
  have hloop : γ 0 = γ 1 := by
    by_contra hne
    have hγi : Function.Injective γ := fun s t e => by
      rcases hinj s t e with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h', absurd e hne, absurd e.symm hne]
    have hemb := (hγ.isClosedEmbedding hγi).isEmbedding
    let e := hemb.toHomeomorph
    refine Circle.not_injective_of_continuous
      (f := fun z => (e.symm ⟨σ z, h ⟨z, rfl⟩⟩ : ℝ))
      (continuous_subtype_val.comp (e.symm.continuous.comp (hσ.subtype_mk _))) fun z w hzw =>
        hσi ?_
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hzw))
  refine ⟨hloop, ?_⟩
  -- the closed path as a map of the circle
  set f : ℝ → S := IccExtend zero_le_one γ with hf
  let c : Circle → S := AddCircle.liftIco (1 : ℝ) 0 f ∘ (AddCircle.homeomorphCircle one_ne_zero).symm
  have hc : Continuous c := (AddCircle.liftIco_continuous
    (show f 0 = f (0 + 1) by simp [hf, hloop])
    hγ.Icc_extend'.continuousOn).comp (Homeomorph.continuous _)
  have hval : ∀ x ∈ Ico (0 : ℝ) 1,
      c (AddCircle.homeomorphCircle one_ne_zero (x : AddCircle (1 : ℝ))) = f x := fun x hx => by
    show AddCircle.liftIco (1 : ℝ) 0 f
      ((AddCircle.homeomorphCircle one_ne_zero).symm _) = _
    rw [Homeomorph.symm_apply_apply, AddCircle.liftIco_coe_apply (by rwa [zero_add])]
  have hparam : ∀ z, ∃ x ∈ Ico (0 : ℝ) 1,
      AddCircle.homeomorphCircle one_ne_zero (x : AddCircle (1 : ℝ)) = z := fun z => by
    obtain ⟨x, hx, e⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge
      (mem_univ ((AddCircle.homeomorphCircle one_ne_zero).symm z))
    exact ⟨x, by rwa [zero_add] at hx, by rw [e, Homeomorph.apply_symm_apply]⟩
  have hci : Function.Injective c := fun z w hzw => by
    obtain ⟨x, hx, rfl⟩ := hparam z
    obtain ⟨y, hy, rfl⟩ := hparam w
    rw [hval x hx, hval y hy, hf, IccExtend_of_mem zero_le_one γ (Ico_subset_Icc_self hx),
      IccExtend_of_mem zero_le_one γ (Ico_subset_Icc_self hy)] at hzw
    rcases hinj _ _ hzw with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [show x = y from congrArg Subtype.val e]
    · exact absurd (congrArg Subtype.val e) hy.2.ne
    · exact absurd (congrArg Subtype.val e) hx.2.ne
  have hcr : range c = range γ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hparam z
      rw [hval x hx, hf, IccExtend_of_mem zero_le_one γ (Ico_subset_Icc_self hx)]
      exact mem_range_self _
    · rintro _ ⟨t, rfl⟩
      rcases t.2.2.lt_or_eq with ht | ht
      · exact ⟨_, (hval t ⟨t.2.1, ht⟩).trans (IccExtend_val zero_le_one γ t)⟩
      · refine ⟨_, (hval 0 ⟨le_rfl, one_pos⟩).trans ?_⟩
        rw [show t = 1 from Subtype.ext ht, ← hloop, hf]
        simp
  exact (Canon.MarkedSurface.range_eq_of_range_subset hσ hσi hc hci (h.trans hcr.ge)).trans hcr

variable [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- A simple path between marked points, interior off them and off the boundary, is an
irreducible diagram if it bounds no disc whose only marked point is its vertex. -/
theorem isIrreducible_range_of_forall_disc {γ : unitInterval → S} (hγ : Continuous γ)
    (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S)
    (hno : ∀ f : closedBall (0 : ℂ) 1 → S, IsEmbedding f → γ 0 = γ 1 →
      f '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = range γ → range f ∩ ↑M = {γ 0} → False) :
    IsIrreducible (↑M) (range γ) ∧ IsConnected (range γ \ ↑M) ∧ (range γ ∩ ↑M).Nonempty := by
  have hdiff : range γ \ (↑M : Set S) = γ '' {t | t ≠ 0 ∧ t ≠ 1} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hM⟩
      exact ⟨t, ⟨fun e => hM (e ▸ h0), fun e => hM (e ▸ h1)⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mem_range_self _, (hint t ht0 ht1).1⟩
  have hends : ∀ t, γ t ∈ M → t = 0 ∨ t = 1 := fun t ht => by
    by_contra h
    push Not at h
    exact (hint t h.1 h.2).1 ht
  -- a circle inside the curve is all of it
  have key : ∀ {B C' K' : Set S}, IsDisk B C' → range γ = K' ∪ C' →
      γ 0 = γ 1 ∧ C' = range γ := by
    rintro B C' K' ⟨f, hf, -, rfl⟩ hK
    obtain ⟨h01, hC'⟩ := eq_range_of_range_circle_subset hγ hinj
      (σ := f ∘ Canon.MarkedSurface.circleInDisc)
      (hf.continuous.comp (continuous_subtype_val.subtype_mk _))
      (hf.injective.comp fun z w e =>
        Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) e))
      (by rw [Canon.MarkedSurface.range_comp_circleInDisc, hK]; exact subset_union_right)
    exact ⟨h01, by rwa [Canon.MarkedSurface.range_comp_circleInDisc] at hC'⟩
  have hremoval : ∀ K' P, ¬ IsLoopRemoval (↑M) (range γ) K' P := by
    rintro K' P ⟨B, C', hD, hK, -, hBM, hPC⟩
    obtain ⟨-, rfl⟩ := key hD hK
    obtain ⟨f, -, hfB, hfC⟩ := hD
    have h0B : γ 0 ∈ B := hfB ▸ image_subset_range _ _ (hfC ▸ mem_range_self (0 : unitInterval))
    have : γ 0 ∈ P ∩ range γ := ⟨hBM ▸ ⟨h0B, h0⟩, mem_range_self _⟩
    rw [hPC] at this
    exact this
  refine ⟨⟨isCurveDiagram_range hγ h0 h1 hinj hint,
    fun p hp hpM => planarAt_line_range hγ h0 h1 hinj hint hp hpM, fun K' => hremoval K' ∅,
    fun K' p => hremoval K' {p}, ?_⟩, ?_, γ 0, mem_range_self _, h0⟩
  · rintro ⟨B, C', K', p, hD, -, hK, -, hBM, hpC⟩
    obtain ⟨h01, rfl⟩ := key hD hK
    obtain ⟨f, hf, rfl, hfC⟩ := hD
    have hp : γ 0 ∈ range f ∩ (↑M : Set S) :=
      ⟨image_subset_range _ _ (hfC ▸ mem_range_self (0 : unitInterval)), h0⟩
    refine hno f hf h01 (by rw [← hfC]; simp) ?_
    rw [hBM] at hp ⊢
    rw [show γ 0 = p from hp]
  · rw [hdiff]
    refine IsConnected.image ?_ _ hγ.continuousOn
    have : {t : unitInterval | t ≠ 0 ∧ t ≠ 1} = Ioo 0 1 := by
      ext t
      exact ⟨fun h => ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩,
        fun h => ⟨h.1.ne', h.2.ne⟩⟩
    rw [this]
    exact isConnected_Ioo zero_lt_one

/-- **The curve of an arc is an irreducible diagram.** -/
theorem IsSimpleArcCurve.isIrreducible {C : Set S} (hC : IsSimpleArcCurve (𝓡∂ 2) M C) :
    IsIrreducible (↑M) C ∧ IsConnected (C \ ↑M) ∧ (C ∩ ↑M).Nonempty := by
  obtain ⟨⟨γ, hγ, rfl, h0, h1, hinj, hint⟩, hpoly⟩ := hC
  refine isIrreducible_range_of_forall_disc hγ h0 h1 hinj hint fun f hf h01 hfC hfM => ?_
  obtain ⟨w, hw, hwv⟩ : γ 0 ∈ f '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} := hfC ▸ mem_range_self _
  replace hw : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  -- the disc turned so that the vertex is the marked point
  let r : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(w : ℂ) * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, hw, one_mul]
      exact mem_closedBall_zero_iff.1 z.2)⟩
  have hr : Continuous r :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hw0 : (w : ℂ) ≠ 0 := fun e => by simp [e] at hw
  have hri : Function.Injective r := fun z z' e =>
    Subtype.ext (mul_left_cancel₀ hw0 (congrArg Subtype.val e))
  have hrs : f '' (r '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = range γ := by
    rw [← hfC]
    refine congrArg (f '' ·) (Subset.antisymm ?_ fun z hz => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      show (w : ℂ) * z ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, hw, one_mul]
      exact mem_sphere_zero_iff_norm.1 hz
    · have hn : ‖(w : ℂ)⁻¹ * (z : ℂ)‖ = 1 := by
        rw [norm_mul, norm_inv, hw, mem_sphere_zero_iff_norm.1 hz]
        simp
      exact ⟨⟨(w : ℂ)⁻¹ * z, mem_closedBall_zero_iff.2 hn.le⟩, mem_sphere_zero_iff_norm.2 hn,
        Subtype.ext (mul_inv_cancel_left₀ hw0 _)⟩
  refine hpoly ⟨f ∘ r, hf.continuous.comp hr, fun z z' e => Or.inl (hri (hf.injective e)),
    ?_, ?_, fun z hz => ?_⟩
  · rw [image_comp, hrs]
  · rw [image_comp, hrs]
    exact subset_union_left
  · have hzw : f (r z) = γ 0 := hfM.subset ⟨mem_range_self _, hz⟩
    have h1' : (w : ℂ) * z = w := congrArg Subtype.val (hf.injective (hzw.trans hwv.symm))
    refine ⟨Or.inl (mul_left_cancel₀ hw0 (h1'.trans (mul_one _).symm)), ?_⟩
    show f (r z) ∈ range γ
    rw [hzw]
    exact mem_range_self _

/-- The open disc of an embedded disc misses the boundary. -/
theorem notMem_boundary_of_mem_ball {f : closedBall (0 : ℂ) 1 → S} (hf : Continuous f)
    (hfi : Function.Injective f) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    f z ∉ (𝓡∂ 2).boundary S := by
  intro hb
  obtain ⟨e, hxe, h0⟩ := exists_halfPlanarChart_of_mem_boundary hb
  classical
  let F : ℂ → S := fun u => if h : u ∈ closedBall (0 : ℂ) 1 then f ⟨u, h⟩ else f z
  have hF : ∀ u (h : u ∈ closedBall (0 : ℂ) 1), F u = f ⟨u, h⟩ := fun u h => dif_pos h
  have hFc : ContinuousOn F (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.comp (continuous_subtype_val.subtype_mk fun u : ball (0 : ℂ) 1 =>
      ball_subset_closedBall u.2)).congr fun u => ?_
    exact (hF u (ball_subset_closedBall u.2)).symm
  set O : Set ℂ := ball 0 1 ∩ F ⁻¹' e.source
  have hO : IsOpen O := hFc.isOpen_inter_preimage isOpen_ball e.open_source
  have hzO : (z : ℂ) ∈ O := ⟨mem_ball_zero_iff.2 hz, by rw [mem_preimage, hF _ z.2]; exact hxe⟩
  have hopen : IsOpen ((fun u => (e (F u) : ℂ)) '' O) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO (continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp (hFc.mono inter_subset_left) fun u hu => hu.2)) fun u hu v hv huv => ?_
    have h := e.injOn hu.2 hv.2 (Subtype.ext huv)
    rw [hF u (ball_subset_closedBall hu.1), hF v (ball_subset_closedBall hv.1)] at h
    exact congrArg Subtype.val (hfi h)
  refine not_subset_halfPlane_of_isOpen_of_im_eq_zero hopen ⟨z, hzO, rfl⟩ ?_ ?_
  · show (e (F z) : ℂ).im = 0
    rw [hF _ z.2, h0, Complex.zero_im]
  · rintro _ ⟨u, -, rfl⟩
    exact (e (F u)).2

/-- An essential loop runs through no marked point. -/
theorem IsEssentialLoopCurve.inter_marked_eq_empty {C : Set S}
    (hC : IsEssentialLoopCurve (𝓡∂ 2) M C) : C ∩ ↑M = ∅ := by
  obtain ⟨f, -, rfl, hint, -⟩ := hC
  exact eq_empty_of_forall_notMem fun x ⟨⟨z, hz⟩, hx⟩ => (hint z).1 (hz ▸ hx)

/-- **The curve of an essential loop of a surface without punctures is an irreducible diagram.** -/
theorem IsEssentialLoopCurve.isIrreducible {C : Set S} (hC : IsEssentialLoopCurve (𝓡∂ 2) M C)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) :
    IsIrreducible (↑M) C ∧ IsConnected (C \ ↑M) ∧ C ∩ ↑M = ∅ := by
  obtain ⟨f, hf, rfl, hint, hess⟩ := hC
  have hM : range f ∩ (↑M : Set S) = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨⟨z, hz⟩, hx⟩ => (hint z).1 (hz ▸ hx)
  have hline : ∀ p ∈ range f, PlanarAt (range f) p {z | z.im = 0} := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨E, hE, -⟩ := exists_planarChart_of_notMem_boundary (hint z).2
    exact planarAt_range_circle_of_mem_source E f.continuous hf hE
  have key : ∀ {B C' K' : Set S}, IsDisk B C' → range f = K' ∪ C' → False := by
    rintro B C' K' ⟨e, he, -, rfl⟩ hK
    have hei : Function.Injective (e ∘ Canon.MarkedSurface.circleInDisc) :=
      he.injective.comp fun z w h =>
        Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) h)
    have hec : Continuous (e ∘ Canon.MarkedSurface.circleInDisc) :=
      he.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hr : range (e ∘ Canon.MarkedSurface.circleInDisc) = range f :=
      Canon.MarkedSurface.range_eq_of_range_subset hec hei f.continuous hf
        (by rw [Canon.MarkedSurface.range_comp_circleInDisc, hK]; exact subset_union_right)
    have hmem : ∀ z, f z ∈ range e := fun z =>
      range_comp_subset_range _ _ (hr.ge (mem_range_self z))
    let τ : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => he.toHomeomorph.symm ⟨f z, hmem z⟩,
        he.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk _)⟩
    have hfac : f = (⟨e, he.continuous⟩ : C(closedBall (0 : ℂ) 1, S)).comp τ :=
      ContinuousMap.ext fun z =>
        (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨f z, hmem z⟩)).symm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hemem : ∀ x, e x ∈ (↑M : Set S)ᶜ := fun x hxM => by
      rcases (mem_closedBall_zero_iff.1 x.2).eq_or_lt with h | h
      · obtain ⟨w, hw⟩ := hr.le ⟨⟨x.1, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
        exact (hint w).1 (hw.trans (congrArg e (Subtype.ext rfl)) ▸ hxM)
      · exact notMem_boundary_of_mem_ball he.continuous he.injective h (hb _ hxM)
    let E : C(closedBall (0 : ℂ) 1, ↥((↑M : Set S)ᶜ)) :=
      ⟨fun x => ⟨e x, hemem x⟩, he.continuous.subtype_mk _⟩
    refine hess (E.comp τ) (fun z => (ContinuousMap.congr_fun hfac z).symm)
      (((id_nullhomotopic _).comp_left τ).comp_right _)
  refine ⟨⟨⟨isCompact_range f.continuous, fun p hp _ => Or.inl (hline p hp), fun p hp hpM =>
    absurd ⟨hp, hpM⟩ (eq_empty_iff_forall_notMem.1 hM p), by simp [hM]⟩,
    fun p hp _ => hline p hp, fun K' ⟨_, _, hD, hK, _⟩ => key hD hK,
    fun K' p ⟨_, _, hD, hK, _⟩ => key hD hK, fun ⟨_, _, _, _, hD, _, hK, _⟩ => key hD hK⟩, ?_, hM⟩
  rw [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 hM)]
  exact isConnected_range f.continuous

/-- **Representatives of arcs and loops are connected irreducible diagrams.** -/
theorem CurveClass.IsRepresentative.isIrreducible {a : CurveClass (𝓡∂ 2) M} {C : Set S}
    (h : a.IsRepresentative C) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) :
    IsIrreducible (↑M) C ∧ IsConnected (C \ ↑M) := by
  rcases a with γ | ℓ
  · obtain ⟨hC, -⟩ := h
    exact ⟨hC.isIrreducible.1, hC.isIrreducible.2.1⟩
  · obtain ⟨hC, -⟩ := h
    exact ⟨(hC.isIrreducible hb).1, (hC.isIrreducible hb).2.1⟩

end MarkedSurface

end
