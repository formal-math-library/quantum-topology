/-
A closed disc with closed handles glued to it as a gluing pattern tells.
-/
import Canon.Lemmas.FactorizationHomology.GluedDisc.Disc
import Canon.Surface.GluingPattern

/-!
# The disc with handles of a gluing pattern

A gluing pattern `P` of rank `n` tells how `n` handles are glued to a disc with the boundary
intervals `0, …, 2 n`: the ends of the `i`-th handle are glued to the intervals `P(i)` and `P(i')`.

## Main definitions

* `GluingPattern.GluedDisc P A`: the closed disc with the closed handles glued to it.
* `GluingPattern.GluedDisc.boundary P A`: its boundary.

## Main results

* `GluingPattern.GluedDisc.isQuotientMap_mk`: the topology off the boundary.
-/

open Complex Set Metric
open scoped Topology unitInterval

noncomputable section

namespace GluingPattern

variable {n : ℕ}

/-- The point `t` of the interval `k` on the rim of the disc. -/
def RimIntervals.point (A : RimIntervals n) (k : Fin (2 * n + 1)) (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨exp (A.angle k t * Complex.I), by rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]⟩

/-- A point of a glued interval is found from its place. -/
theorem RimIntervals.ofPlane_place (A : RimIntervals n) (k : Fin (2 * n)) (t : I) :
    A.ofPlane (A.place k t) = A.point k.succ t :=
  (congrArg A.ofPlane (A.toPlane_exp k t).symm).trans (A.ofPlane_toPlane (A.exp_mem_slit k t))

/-- The closed unit disc and `n` closed squares, the handles. -/
abbrev GluedDisc.Pieces (n : ℕ) : Type := closedBall (0 : ℂ) 1 ⊕ Fin n × I × I

variable (P : Surface.GluingPattern n) (A : RimIntervals n)

/-- The side `{0} × [0, 1]` of the `i`-th handle is glued to the interval `P(i)` of the rim, and the
side `{1} × [0, 1]` to the interval `P(i')`.  The counterclockwise directions of the rim and of the
boundary of the handle are opposite on them. -/
inductive GluedDisc.IsGluedTo : GluedDisc.Pieces n → GluedDisc.Pieces n → Prop
  /-- The first end of a handle. -/
  | first (i : Fin n) (t : I) :
    IsGluedTo (.inr (i, 0, t)) (.inl (A.point (P.toEquiv (.inl i)).succ t))
  /-- The second end of a handle. -/
  | second (i : Fin n) (t : I) :
    IsGluedTo (.inr (i, 1, t)) (.inl (A.point (P.toEquiv (.inr i)).succ (σ t)))

/-- The closed disc with the closed handles glued to it. -/
def GluedDisc : Type := Quot (GluedDisc.IsGluedTo P A)

/-- The disc with handles has the quotient topology. -/
instance : TopologicalSpace (GluedDisc P A) := inferInstanceAs (TopologicalSpace (Quot _))

namespace GluedDisc

/-- The rim of the disc without the inner points of the glued intervals, and the sides of the
handles that are not glued. -/
def freeEdge : Set (Pieces n) :=
  Sum.inl '' {z | ‖(z : ℂ)‖ = 1 ∧ ∀ k : Fin (2 * n), ∀ t ∈ Ioo 0 1, z ≠ A.point k.succ t} ∪
    Sum.inr '' {h | h.2.2 = 0 ∨ h.2.2 = 1}

/-- The boundary of the disc with handles. -/
def boundary : Set (GluedDisc P A) := Quot.mk _ '' freeEdge A

/-- The points of the glued intervals are distinct. -/
theorem point_inj {k l : Fin (2 * n)} {s t : I} (h : A.point k.succ s = A.point l.succ t) :
    k = l ∧ s = t :=
  A.place_inj (ofReal_injective ((A.toPlane_exp k s).symm.trans
    ((congrArg (fun z : closedBall (0 : ℂ) 1 => A.toPlane z.1) h).trans (A.toPlane_exp l t))))

/-- Gluing respects the free edge. -/
theorem mem_freeEdge_iff_of_isGluedTo {x y : Pieces n} (h : IsGluedTo P A x y) :
    x ∈ freeEdge A ↔ y ∈ freeEdge A := by
  have key (k : Fin (2 * n)) (t : I) : (.inl (A.point k.succ t) : Pieces n) ∈ freeEdge A ↔
      t = 0 ∨ t = 1 := by
    refine ⟨fun h => ?_, fun h => Or.inl ⟨_, ⟨norm_exp_ofReal_mul_I _, fun l s hs hp => ?_⟩, rfl⟩⟩
    · by_contra! ht
      obtain ⟨w, ⟨-, h⟩, hw⟩ | ⟨w, -, hw⟩ := h
      · exact h k t ⟨unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2⟩
          (Sum.inl_injective hw)
      · cases hw
    · obtain ⟨-, rfl⟩ := point_inj A hp
      exact h.elim hs.1.ne' hs.2.ne
  obtain ⟨i, t⟩ | ⟨i, t⟩ := h <;> rw [key]
  · simp [freeEdge]
  · rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
    simp [freeEdge]

/-- The free edge is the part of the disc and the handles over the boundary. -/
theorem mk_mem_boundary_iff {x : Pieces n} :
    (Quot.mk _ x : GluedDisc P A) ∈ boundary P A ↔ x ∈ freeEdge A := by
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨y, hy, hxy⟩
  exact (congrArg (Quot.lift (· ∈ freeEdge A) fun _ _ h =>
    propext (mem_freeEdge_iff_of_isGluedTo P A h)) hxy).mp hy

/-- The disc without its free edge is the inside of the disc and of the glued intervals. -/
theorem inl_notMem_freeEdge_iff {z : closedBall (0 : ℂ) 1} : .inl z ∉ freeEdge A ↔
    ‖(z : ℂ)‖ < 1 ∨ ∃ k : Fin (2 * n), ∃ t ∈ Ioo 0 1, z = A.point k.succ t := by
  have h : .inl z ∈ freeEdge A ↔
      ‖(z : ℂ)‖ = 1 ∧ ∀ k : Fin (2 * n), ∀ t ∈ Ioo 0 1, z ≠ A.point k.succ t := by
    simp [freeEdge]
  rw [h, not_and_or]
  refine or_congr (mem_closedBall_zero_iff.1 z.2).lt_iff_ne.symm ?_
  push Not
  rfl

/-- Off the free edge the map to the plane is smooth. -/
theorem mem_slit_of_notMem_freeEdge {z : closedBall (0 : ℂ) 1} (hz : .inl z ∉ freeEdge A) :
    (z : ℂ) ∈ A.slit := by
  obtain h | ⟨k, t, -, rfl⟩ := (inl_notMem_freeEdge_iff A).1 hz
  · exact A.mem_slit h
  · exact A.exp_mem_slit k t

/-- The free edge is closed. -/
theorem isClosed_freeEdge : IsClosed (freeEdge A) := by
  refine isClosed_sum_iff.2 ⟨isOpen_compl_iff.1 ?_, ?_⟩
  · have h : (Sum.inl ⁻¹' freeEdge A)ᶜ = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} ∪
        Subtype.val ⁻¹' (A.slit ∩ A.toPlane ⁻¹'
          (re ⁻¹' ⋃ k : Fin (2 * n), Ioo ((k : ℕ) + 1 / 4 : ℝ) ((k : ℕ) + 3 / 4))) := by
      ext z
      refine (inl_notMem_freeEdge_iff A).trans ⟨?_, ?_⟩
      · rintro (h | ⟨k, t, ht, rfl⟩)
        · exact Or.inl h
        · refine Or.inr ⟨A.exp_mem_slit k t, mem_iUnion.2 ⟨k, ?_⟩⟩
          rw [RimIntervals.point, A.toPlane_exp, ofReal_re]
          exact A.place_mem_Ioo k ht
      · rintro (h | ⟨h, hk⟩)
        · exact Or.inl h
        · refine (mem_closedBall_zero_iff.1 z.2).lt_or_eq.imp_right fun hz => ?_
          obtain ⟨k, hk⟩ := mem_iUnion.1 hk
          obtain ⟨t, ht, hkt⟩ := A.exists_place_eq k hk
          refine ⟨k, t, ht, Subtype.ext ((A.ofPlane_toPlane h).symm.trans ?_)⟩
          rw [← A.ofPlane_place, hkt]
          exact congrArg A.ofPlane (Complex.ext rfl (A.toPlane_im_eq_zero h hz))
    rw [h]
    exact (isOpen_lt continuous_subtype_val.norm continuous_const).union
      ((A.contDiffOn_toPlane.continuousOn.isOpen_inter_preimage A.isOpen_slit
        ((isOpen_iUnion fun _ => isOpen_Ioo).preimage continuous_re)).preimage
          continuous_subtype_val)
  · have h : Sum.inr ⁻¹' freeEdge A = {h : Fin n × I × I | h.2.2 = 0 ∨ h.2.2 = 1} := by
      ext h
      simp [freeEdge]
    rw [h]
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)

/-- The disc with handles without its boundary is a quotient of the disc and the handles. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (fun x : ↥(freeEdge A)ᶜ =>
    (⟨Quot.mk _ x, (mk_mem_boundary_iff P A).not.2 x.2⟩ : ↥(boundary P A)ᶜ)) := by
  have h : (Quot.mk (IsGluedTo P A)) ⁻¹' (boundary P A)ᶜ = (freeEdge A)ᶜ :=
    ext fun x => (mk_mem_boundary_iff P A).not
  have ho : IsOpen (boundary P A)ᶜ :=
    isQuotientMap_quot_mk.isOpen_preimage.1 (h ▸ (isClosed_freeEdge A).isOpen_compl)
  exact (isQuotientMap_quot_mk.restrictPreimage_isOpen ho).comp
    (Homeomorph.setCongr h.symm).isQuotientMap

end GluedDisc

end GluingPattern

end
