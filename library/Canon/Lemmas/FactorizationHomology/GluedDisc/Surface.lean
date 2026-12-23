/-
The surface of a gluing pattern is a disc with handles.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.Lemmas.FactorizationHomology.GluedDisc.Basic
import Canon.Lemmas.FactorizationHomology.GluedDisc.Handle
import Canon.Lemmas.Topology.QuotientHomeomorph

/-!
# The surface of a gluing pattern is a disc with handles

The surface `Σ(P)` of a gluing pattern `P` is spread over the plane, without its boundary.  It is
the closed disc with closed handles glued to it, as `P` tells, less the boundary.

## Main results

* `GluingPattern.exists_homeomorph_gluedDisc`: the disc with handles without its boundary is `Σ(P)`.
-/

universe u

open Complex Set Filter Metric
open scoped Topology ContDiff unitInterval

noncomputable section

namespace GluingPattern

variable {n : ℕ} (P : Surface.GluingPattern n) (A : RimIntervals n)

namespace GluedDisc

/-- The place of the first leg of a handle, from the left. -/
theorem leg_add_one_le (i : Fin n) :
    ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 4 + 1 ≤ (P.toEquiv (.inr i) : ℕ) + 1 / 4 := by
  have h : ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 ≤ (P.toEquiv (.inr i) : ℕ) := by
    exact_mod_cast P.lt' i
  linarith

/-- The handles hang under the strip. -/
theorem exists_handleMap (i : Fin n) : ∃ H : I × I → ℝ × ℝ, Continuous H ∧ Function.Injective H ∧
    (∀ t, H (0, t) = (A.place (P.toEquiv (.inl i)) t, 0)) ∧
    (∀ t, H (1, t) = (A.place (P.toEquiv (.inr i)) (σ t), 0)) ∧
    (∀ s t, s ≠ 0 → s ≠ 1 → (H (s, t)).2 < 0) ∧
      H '' (univ ×ˢ Ioo 0 1) = underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4)
        ((P.toEquiv (.inr i) : ℕ) + 1 / 4) :=
  exists_handle (leg_add_one_le P i) (A.continuous_place _) (A.strictMono_place _) (A.place_zero _)
    ((A.place_one _).trans (by ring)) (A.continuous_place _) (A.strictMono_place _) (A.place_zero _)
    ((A.place_one _).trans (by ring))

/-- The handle `i` as a part of the plane under the strip. -/
def handleMap (i : Fin n) : I × I → ℝ × ℝ := (exists_handleMap P A i).choose

/-- The disc and the handles are mapped to space. -/
def toSpace : Pieces n → EuclideanSpace ℝ (Fin 2) × ℝ :=
  Sum.elim (fun z => (!₂[(A.toPlane z).re, (A.toPlane z).im], 0)) fun h =>
    (!₂[(handleMap P A h.1 h.2).1, (handleMap P A h.1 h.2).2],
      ((h.1 : ℕ) + 1) * (handleMap P A h.1 h.2).2)

/-- Glued points have the same place in space. -/
theorem toSpace_eq {x y : Pieces n} (h : IsGluedTo P A x y) :
    toSpace P A x = toSpace P A y := by
  obtain ⟨i, t⟩ | ⟨i, t⟩ := h
  · obtain ⟨-, -, h1, -⟩ := (exists_handleMap P A i).choose_spec
    have h2 := A.toPlane_exp (P.toEquiv (.inl i)) t
    simp [toSpace, handleMap, h1, RimIntervals.point, h2]
  · obtain ⟨-, -, -, h1, -⟩ := (exists_handleMap P A i).choose_spec
    have h2 := A.toPlane_exp (P.toEquiv (.inr i)) (σ t)
    simp [toSpace, handleMap, h1, RimIntervals.point, h2]

/-- The part of a band of the surface under the strip. -/
theorem mem_band_iff (i : Fin n) {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0) :
    q ∈ markedInterval.band P i ↔ (q 0, q 1) ∈ underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4)
      ((P.toEquiv (.inr i) : ℕ) + 1 / 4) := by
  have h : ∀ k : ℝ, k + 1 / 4 + 1 / 2 = k + 3 / 4 := fun k => by ring
  have hq' : q 1 < 1 := by linarith
  simp only [markedInterval.band, underLine, mem_ofPred_eq, h, hq, hq', true_and]

/-- An interval of the lower edge belongs to the band that is glued to it. -/
theorem edge_mem_underLine {i : Fin n} {e : Fin n ⊕ Fin n} (he : e = .inl i ∨ e = .inr i) {x : ℝ}
    (hx : x ∈ Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4)) :
    (x, (0 : ℝ)) ∈ underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4)
      ((P.toEquiv (.inr i) : ℕ) + 1 / 4) := by
  refine ⟨le_rfl, by norm_num, Or.inl ?_⟩
  rcases he with rfl | rfl
  · exact Or.inl ⟨hx.1, hx.2.trans_eq (by ring)⟩
  · exact Or.inr ⟨hx.1, hx.2.trans_eq (by ring)⟩

/-- The points of a band on the lower edge are on the intervals. -/
theorem exists_mem_Ioo {i : Fin n} {x : ℝ} (h : (x, (0 : ℝ)) ∈
    underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4) ((P.toEquiv (.inr i) : ℕ) + 1 / 4)) :
    ∃ l : Fin (2 * n), x ∈ Ioo ((l : ℕ) + 1 / 4 : ℝ) ((l : ℕ) + 3 / 4) := by
  obtain ⟨-, -, (h | h) | ⟨h, -⟩⟩ := h
  · exact ⟨_, h.1, h.2.trans_eq (by ring)⟩
  · exact ⟨_, h.1, h.2.trans_eq (by ring)⟩
  · norm_num at h

/-- The disc and the handles without the free edge go to the surface. -/
theorem toSpace_mem_points {x : Pieces n} (hx : x ∉ freeEdge A) :
    toSpace P A x ∈ points P := by
  rcases x with z | ⟨i, x⟩
  · by_cases hz : ‖(z : ℂ)‖ = 1
    · obtain ⟨k, t, ht, rfl⟩ : ∃ k : Fin (2 * n), ∃ t ∈ Ioo 0 1, z = A.point k.succ t := by
        by_contra! h
        exact hx (Or.inl ⟨z, ⟨hz, h⟩, rfl⟩)
      obtain ⟨e, rfl⟩ := P.toEquiv.surjective k
      obtain ⟨i, he⟩ : ∃ i, e = .inl i ∨ e = .inr i := by
        rcases e with i | i
        exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩]
      have h1 : toSpace P A (.inl (A.point (P.toEquiv e).succ t)) =
          (!₂[A.place (P.toEquiv e) t, 0], 0) := by
        simp [toSpace, RimIntervals.point, A.toPlane_exp]
      rw [h1]
      refine Or.inr ⟨i, (mem_band_iff P i le_rfl).2 (edge_mem_underLine P he
        (A.place_mem_Ioo _ ht)), ?_⟩
      simp
    · obtain ⟨h1, h2⟩ := A.toPlane_im_mem ((mem_closedBall_zero_iff.1 z.2).lt_of_ne hz)
      exact Or.inl ⟨h1, h2, rfl⟩
  · obtain ⟨-, -, -, -, -, h⟩ := (exists_handleMap P A i).choose_spec
    have h1 : handleMap P A i x ∈ underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4)
        ((P.toEquiv (.inr i) : ℕ) + 1 / 4) := by
      rw [← h]
      refine ⟨x, ⟨mem_univ _, ?_⟩, rfl⟩
      have hx' : ¬(x.2 = 0 ∨ x.2 = 1) := fun h => hx (Or.inr ⟨(i, x), h, rfl⟩)
      exact ⟨unitInterval.pos_iff_ne_zero.2 fun h => hx' (Or.inl h),
        unitInterval.lt_one_iff_ne_one.2 fun h => hx' (Or.inr h)⟩
    refine Or.inr ⟨i, (mem_band_iff P i h1.1).2 h1, ?_⟩
    show ((i : ℕ) + 1 : ℝ) * (handleMap P A i x).2 = (i + 1) * min (handleMap P A i x).2 0
    rw [min_eq_left h1.1]

/-- The handles hang under the strip, and only their ends are on the lower edge. -/
theorem handleMap_snd_nonpos (i : Fin n) (x : I × I) : (handleMap P A i x).2 ≤ 0 ∧
    ((handleMap P A i x).2 = 0 → (∃ k t, (k = .inl i ∨ k = .inr i) ∧
      handleMap P A i x = (A.place (P.toEquiv k) t, 0) ∧
        IsGluedTo P A (.inr (i, x)) (.inl (A.point (P.toEquiv k).succ t)))) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := (exists_handleMap P A i).choose_spec
  obtain ⟨s, t⟩ := x
  by_cases hs : s = 0
  · subst hs
    exact ⟨(congrArg Prod.snd (h1 t)).le, fun _ => ⟨.inl i, t, Or.inl rfl, h1 t, .first i t⟩⟩
  by_cases hs' : s = 1
  · subst hs'
    exact ⟨(congrArg Prod.snd (h2 t)).le, fun _ => ⟨.inr i, σ t, Or.inr rfl, h2 t, .second i t⟩⟩
  · exact ⟨(h3 s t hs hs').le, fun h => absurd h (h3 s t hs hs').ne⟩

/-- The free sides of the handles do not go to the surface. -/
theorem mem_Ioo_of_mem_points {i : Fin n} {x : I × I}
    (h : toSpace P A (.inr (i, x)) ∈ points P) : x.2 ∈ Ioo 0 1 := by
  obtain ⟨-, hinj, -, -, -, himg⟩ := (exists_handleMap P A i).choose_spec
  obtain ⟨hle, h0⟩ := handleMap_snd_nonpos P A i x
  suffices H : handleMap P A i x ∈ underLine ((P.toEquiv (.inl i) : ℕ) + 1 / 4)
      ((P.toEquiv (.inr i) : ℕ) + 1 / 4) by
    rw [← himg] at H
    obtain ⟨y, hy, hyx⟩ := H
    exact hinj hyx ▸ hy.2
  obtain ⟨h1, -⟩ | ⟨j, h1, h2⟩ := h
  · exact absurd h1 hle.not_gt
  have h1' : handleMap P A i x ∈ underLine ((P.toEquiv (.inl j) : ℕ) + 1 / 4)
      ((P.toEquiv (.inr j) : ℕ) + 1 / 4) := (mem_band_iff P j hle).1 h1
  have h2' : ((i : ℕ) + 1 : ℝ) * (handleMap P A i x).2 = (j + 1) * min (handleMap P A i x).2 0 := h2
  rw [min_eq_left hle] at h2'
  rcases hle.lt_or_eq with hlt | heq
  · have h3 := mul_right_cancel₀ hlt.ne h2'
    obtain rfl : i = j := Fin.ext (by exact_mod_cast add_right_cancel h3)
    exact h1'
  · obtain ⟨e, t, he, h4, -⟩ := h0 heq
    rw [h4] at h1' ⊢
    obtain ⟨l, hl⟩ := exists_mem_Ioo P h1'
    obtain ⟨s, -, hs⟩ := A.exists_place_eq l hl
    obtain ⟨rfl, -⟩ := A.place_inj hs
    exact edge_mem_underLine P he hl

/-- Each handle is mapped continuously to space. -/
theorem continuous_toSpace_handle (i : Fin n) : Continuous fun x => toSpace P A (.inr (i, x)) := by
  have he : Continuous fun q : ℝ × ℝ => !₂[q.1, q.2] := by fun_prop
  have h : Continuous (handleMap P A i) := (exists_handleMap P A i).choose_spec.1
  have h' : Continuous fun x => ((i : ℕ) + 1 : ℝ) * (handleMap P A i x).2 :=
    continuous_const.mul (continuous_snd.comp h)
  exact (he.comp h).prodMk h'

/-- Off the free edge the map to space is continuous. -/
theorem continuousAt_toSpace {x : Pieces n} (hx : x ∉ freeEdge A) :
    ContinuousAt (toSpace P A) x := by
  have he : Continuous fun q : ℝ × ℝ => !₂[q.1, q.2] := by fun_prop
  rcases x with z | ⟨i, x⟩
  · refine Topology.IsOpenEmbedding.inl.continuousAt_iff.1 ?_
    have h := (A.contDiffOn_toPlane.continuousOn.continuousAt
      (A.isOpen_slit.mem_nhds (mem_slit_of_notMem_freeEdge A hx))).comp
        (f := (Subtype.val : closedBall (0 : ℂ) 1 → ℂ)) continuous_subtype_val.continuousAt
    exact (he.continuousAt.comp (equivRealProdCLM.continuous.continuousAt.comp h)).prodMk
      continuousAt_const
  · exact Topology.IsOpenEmbedding.inr.continuousAt_iff.1
      (continuous_prod_of_discrete_left.2 (continuous_toSpace_handle P A)).continuousAt

/-- A point of the disc with handles on the disc is found from its place in space. -/
theorem exists_mk_eq {x : Pieces n} (hx : x ∉ freeEdge A) (h0 : 0 ≤ (toSpace P A x).1 1) :
    ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) = A.ofPlane ⟨(toSpace P A x).1 0, (toSpace P A x).1 1⟩ ∧
      (Quot.mk _ x : GluedDisc P A) = Quot.mk _ (.inl z) := by
  rcases x with z | ⟨i, x⟩
  · exact ⟨z, (A.ofPlane_toPlane (mem_slit_of_notMem_freeEdge A hx)).symm, rfl⟩
  · obtain ⟨h1, h2⟩ := handleMap_snd_nonpos P A i x
    obtain ⟨e, t, -, h3, h4⟩ := h2 (h1.antisymm h0)
    refine ⟨_, ?_, Quot.sound h4⟩
    rw [toSpace_eq P A h4]
    exact (A.ofPlane_toPlane (A.exp_mem_slit _ t)).symm

/-- The disc lies above the lower edge. -/
theorem toSpace_inl_nonneg {z : closedBall (0 : ℂ) 1} (hz : .inl z ∉ freeEdge A) :
    0 ≤ (toSpace P A (.inl z)).1 1 := by
  show 0 ≤ (A.toPlane z).im
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
  · exact (A.toPlane_im_mem h).1.le
  · exact (A.toPlane_im_eq_zero (mem_slit_of_notMem_freeEdge A hz) h).ge

/-- Points of the disc with handles with the same place in space are the same. -/
theorem mk_eq_of_toSpace_eq {x y : Pieces n} (hx : x ∉ freeEdge A) (hy : y ∉ freeEdge A)
    (h : toSpace P A x = toSpace P A y) : (Quot.mk _ x : GluedDisc P A) = Quot.mk _ y := by
  by_cases h0 : 0 ≤ (toSpace P A x).1 1
  · obtain ⟨z, hz, hxz⟩ := exists_mk_eq P A hx h0
    obtain ⟨w, hw, hyw⟩ := exists_mk_eq P A hy (h ▸ h0)
    rw [hxz, hyw, Subtype.ext (hz.trans ((congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      A.ofPlane ⟨p.1 0, p.1 1⟩) h).trans hw.symm))]
  · rcases x with z | ⟨i, x⟩
    · exact absurd (toSpace_inl_nonneg P A hx) h0
    rcases y with z | ⟨j, y⟩
    · exact absurd (h ▸ toSpace_inl_nonneg P A hy) h0
    have h1 : handleMap P A i x = handleMap P A j y :=
      Prod.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) h)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) h)
    have h2 : ((i : ℕ) + 1 : ℝ) * (handleMap P A i x).2 = ((j : ℕ) + 1) * (handleMap P A j y).2 :=
      congrArg Prod.snd h
    rw [← h1] at h2
    have h3 : ((i : ℕ) + 1 : ℝ) = (j : ℕ) + 1 := mul_right_cancel₀ (fun h => h0 h.ge) h2
    obtain rfl : i = j := Fin.ext (by exact_mod_cast add_right_cancel h3)
    rw [(exists_handleMap P A i).choose_spec.2.1 h1]

/-- A map with continuous sections over the sets of a finite closed cover is a quotient map. -/
theorem isQuotientMap_of_sections {ι Y Z : Type*} [Finite ι] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Z → Y} (hg : Continuous g) {C : ι → Set Y} (hC : ∀ i, IsClosed (C i))
    (hC' : ∀ y, ∃ i, y ∈ C i) (h : ∀ i, ∃ s : C i → Z, Continuous s ∧ ∀ y, g (s y) = y) :
    Topology.IsQuotientMap g := by
  choose s hs hgs using h
  refine Topology.isQuotientMap_iff_isClosed.2 ⟨fun y => ?_, fun V => ⟨fun hV => hV.preimage hg,
    fun hV => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hC' y
    exact ⟨s i ⟨y, hi⟩, hgs i _⟩
  · have hV' : V = ⋃ i, Subtype.val '' (s i ⁻¹' (g ⁻¹' V)) := by
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨i, hi⟩ := hC' y
        exact mem_iUnion.2 ⟨i, ⟨y, hi⟩, show g (s i ⟨y, hi⟩) ∈ V from (hgs i _).symm ▸ hy, rfl⟩
      · obtain ⟨i, y', hy', rfl⟩ := mem_iUnion.1 hy
        exact mem_of_eq_of_mem (hgs i y').symm hy'
    rw [hV']
    exact isClosed_iUnion_of_finite fun i =>
      (hC i).isClosedEmbedding_subtypeVal.isClosedMap _ ((hV.preimage (hs i)))

/-- The part of the surface on the disc comes continuously from the disc. -/
theorem exists_section_disc : ∃ s : {m : points P | 0 ≤ m.1.1 1} → ↥(freeEdge A)ᶜ, Continuous s ∧
    ∀ m, toSpace P A (s m) = m.1.1 := by
  let ζ : {m : points P | 0 ≤ m.1.1 1} → ℂ := fun m => ⟨m.1.1.1 0, m.1.1.1 1⟩
  have hpos (m) : 0 ≤ (ζ m).im := m.2
  have hζ (m) : (ζ m).im < 1 ∧ m.1.1.2 = 0 := by
    obtain ⟨⟨m, hm⟩, h0⟩ := m
    obtain ⟨-, h1, h2⟩ | ⟨i, h1, h2⟩ := hm
    · exact ⟨h1, h2⟩
    · refine ⟨h1.2.elim (fun h => h.1) fun h => h.1.trans (by norm_num), h2.trans ?_⟩
      rw [min_eq_right h0, mul_zero]
  have hmem (m) : ∃ h : A.ofPlane (ζ m) ∈ closedBall 0 1, .inl ⟨_, h⟩ ∉ freeEdge A := by
    rcases (hpos m).lt_or_eq with h0 | h0
    · have h := A.norm_ofPlane_lt_one h0 (hζ m).1
      exact ⟨mem_closedBall_zero_iff.2 h.le, (inl_notMem_freeEdge_iff A).2 (Or.inl h)⟩
    · obtain ⟨⟨⟨q, z⟩, hq⟩, h1⟩ := m
      have h0' : q 1 = 0 := h0.symm
      obtain ⟨h, -⟩ | ⟨i, h, -⟩ := hq
      · exact absurd h0' h.ne'
      · have h2 := (mem_band_iff P i h0'.le).1 h
        rw [h0'] at h2
        obtain ⟨l, hl⟩ := exists_mem_Ioo P h2
        obtain ⟨t, ht, hlt⟩ := A.exists_place_eq l hl
        have h3 : A.ofPlane ⟨q 0, q 1⟩ = A.point l.succ t := by
          rw [← A.ofPlane_place, hlt]
          exact congrArg A.ofPlane (Complex.ext rfl h0')
        exact ⟨h3 ▸ (A.point l.succ t).2,
          (inl_notMem_freeEdge_iff A).2 (Or.inr ⟨l, t, ht, Subtype.ext h3⟩)⟩
  choose h1 h2 using hmem
  refine ⟨fun m => ⟨.inl ⟨_, h1 m⟩, h2 m⟩, ?_, fun m => ?_⟩
  · refine Continuous.subtype_mk (continuous_inl.comp (Continuous.subtype_mk ?_ _)) _
    refine A.continuousOn_ofPlane.comp_continuous ?_ fun m => ⟨m.2, (hζ m).1.le⟩
    have hc (j : Fin 2) : Continuous fun m : {m : points P | 0 ≤ m.1.1 1} => m.1.1.1 j :=
      (FactorizationHomology.continuous_coord j).comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    exact equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1))
  · have h3 := A.toPlane_ofPlane (hpos m) (hζ m).1.le
    refine Prod.ext (PiLp.ext fun j => ?_) (hζ m).2.symm
    fin_cases j
    · exact congrArg re h3
    · exact congrArg im h3

/-- The part of the surface on a handle comes continuously from the handle. -/
theorem exists_section_handle (i : Fin n) :
    ∃ s : {m : points P | m.1 ∈ range fun x => toSpace P A (.inr (i, x))} → ↥(freeEdge A)ᶜ,
      Continuous s ∧ ∀ m, toSpace P A (s m) = m.1.1 := by
  let f : I × I → EuclideanSpace ℝ (Fin 2) × ℝ := fun x => toSpace P A (.inr (i, x))
  have hf : Continuous f := continuous_toSpace_handle P A i
  have hinj : Function.Injective f := fun x y h => (exists_handleMap P A i).choose_spec.2.1
    (Prod.ext (congrArg (fun p => p.1 0) h) (congrArg (fun p => p.1 1) h))
  let e := (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have he (m : {m : points P | m.1 ∈ range f}) : f (e.symm ⟨m.1.1, m.2⟩) = m.1.1 :=
    congrArg Subtype.val (e.apply_symm_apply ⟨m.1.1, m.2⟩)
  refine ⟨fun m => ⟨.inr (i, e.symm ⟨m.1.1, m.2⟩), ?_⟩, ?_, he⟩
  · have h := mem_Ioo_of_mem_points P A (mem_of_eq_of_mem (he m) m.1.2)
    simp [freeEdge, h.1.ne', h.2.ne]
  · have h : Continuous fun m : {m : points P | m.1 ∈ range f} => (⟨m.1.1, m.2⟩ : range f) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    exact Continuous.subtype_mk (continuous_inr.comp
      (continuous_const.prodMk (e.symm.continuous.comp h))) _

/-- The disc and the handles without the free edge are mapped to the surface. -/
def toSurface (x : ↥(freeEdge A)ᶜ) : (markedInterval.{u} P).1 :=
  ULift.up (⟨toSpace P A x, toSpace_mem_points P A x.2⟩ : points P)

/-- The surface is a quotient of the disc and the handles. -/
theorem isQuotientMap_toSurface : Topology.IsQuotientMap (toSurface.{u} P A) := by
  have hc : Continuous fun x : ↥(freeEdge A)ᶜ => toSpace P A x := continuous_iff_continuousAt.2
    fun x => (continuousAt_toSpace P A x.2).comp continuous_subtype_val.continuousAt
  let g : ↥(freeEdge A)ᶜ → points P := fun x => ⟨toSpace P A x, toSpace_mem_points P A x.2⟩
  suffices H : Topology.IsQuotientMap g from
    (Homeomorph.ulift (X := points P)).symm.isQuotientMap.comp H
  refine isQuotientMap_of_sections (ι := Option (Fin n)) (hc.subtype_mk _)
    (C := fun o => o.elim {m | 0 ≤ m.1.1 1} fun i =>
      {m | m.1 ∈ range fun x => toSpace P A (.inr (i, x))})
    (fun o => ?_) (fun m => ?_) fun o => ?_
  · rcases o with _ | i
    · exact isClosed_le continuous_const ((FactorizationHomology.continuous_coord 1).comp
        (continuous_fst.comp continuous_subtype_val))
    · exact (isCompact_range (continuous_toSpace_handle P A i)).isClosed.preimage
        continuous_subtype_val
  · by_cases h0 : 0 ≤ m.1.1 1
    · exact ⟨none, h0⟩
    obtain ⟨h1, -⟩ | ⟨i, h1, h2⟩ := m.2
    · exact absurd h1.le h0
    have hq : m.1.1 1 ≤ 0 := (not_le.1 h0).le
    have h3 := (mem_band_iff P i hq).1 h1
    rw [← (exists_handleMap P A i).choose_spec.2.2.2.2.2] at h3
    obtain ⟨x, -, hx⟩ := h3
    refine ⟨some i, x, Prod.ext (PiLp.ext fun j => ?_) ?_⟩
    · fin_cases j
      · exact congrArg Prod.fst hx
      · exact congrArg Prod.snd hx
    · rw [min_eq_left hq] at h2
      exact (congrArg (fun p : ℝ × ℝ => ((i : ℕ) + 1 : ℝ) * p.2) hx).trans h2.symm
  · rcases o with _ | i
    · obtain ⟨s, hs, h⟩ := exists_section_disc P A
      exact ⟨s, hs, fun m => Subtype.ext (h m)⟩
    · obtain ⟨s, hs, h⟩ := exists_section_handle P A i
      exact ⟨s, hs, fun m => Subtype.ext (h m)⟩

end GluedDisc

open GluedDisc

/-- **The surface of a gluing pattern is a disc with handles.**  Take any disjoint closed intervals
`0, …, 2 n` on the rim of the closed unit disc, in counterclockwise order, and glue the two ends of
the `i`-th handle to the intervals `P(i)` and `P(i')`, against the orientation of the rim.  What is
glued, without its boundary, is homeomorphic to `Σ(P)`.  Inside the disc the homeomorphism is
smooth and preserves orientation, as a map to the plane over which `Σ(P)` is spread, and the
interval `0` becomes the upper edge `y = 1` of the strip, the marked interval of `Σ(P)`. -/
theorem exists_homeomorph_gluedDisc :
    ∃ (Φ : ↥(GluedDisc.boundary P A)ᶜ ≃ₜ (markedInterval.{u} P).1) (f : ℂ → ℂ),
      (∀ (x : ↥(GluedDisc.boundary P A)ᶜ) (z : closedBall (0 : ℂ) 1), x.1 = Quot.mk _ (.inl z) →
        (proj.{u} P (Φ x)).val = !₂[(f z).re, (f z).im]) ∧
      ContDiffOn ℝ ∞ f (ball 0 1) ∧ (∀ z ∈ ball 0 1, 0 < (fderiv ℝ f z).det) ∧
      ∀ t ∈ Ioo 0 1, Tendsto (fun z => (f z).im) (𝓝[ball 0 1] (A.point 0 t)) (𝓝 1) := by
  have hker (x y : ↥(freeEdge A)ᶜ) : (⟨Quot.mk _ x, (mk_mem_boundary_iff P A).not.2 x.2⟩ :
      ↥(GluedDisc.boundary P A)ᶜ) = ⟨Quot.mk _ y, (mk_mem_boundary_iff P A).not.2 y.2⟩ ↔
        toSurface.{u} P A x = toSurface P A y :=
    ⟨fun h => ULift.ext _ _ (Subtype.ext (congrArg (Quot.lift (toSpace P A) fun _ _ h =>
      toSpace_eq P A h) (Subtype.ext_iff.1 h))), fun h => Subtype.ext (mk_eq_of_toSpace_eq P A
        x.2 y.2 (congrArg (fun m : Carrier.{u} P => m.down.1) h))⟩
  obtain ⟨Φ, hΦ⟩ := (isQuotientMap_mk P A).exists_homeomorph (isQuotientMap_toSurface.{u} P A) hker
  refine ⟨Φ, A.toPlane, fun x z hz => ?_, A.contDiffOn_toPlane.mono fun z hz =>
    A.mem_slit (mem_ball_zero_iff.1 hz), fun z hz =>
      A.det_fderiv_toPlane_pos (A.mem_slit (mem_ball_zero_iff.1 hz)), fun t ht =>
        A.tendsto_toPlane_im ht.1 ht.2⟩
  have hzf : .inl z ∉ freeEdge A := fun h => x.2 (hz ▸ (mk_mem_boundary_iff P A).2 h)
  obtain rfl : x = ⟨Quot.mk _ (.inl z), (mk_mem_boundary_iff P A).not.2 hzf⟩ := Subtype.ext hz
  exact congrArg (fun m : Carrier.{u} P => m.down.1.1) (hΦ ⟨.inl z, hzf⟩)

end GluingPattern

end
