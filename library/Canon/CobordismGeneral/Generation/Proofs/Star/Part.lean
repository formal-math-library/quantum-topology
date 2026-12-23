import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart
import Canon.CobordismGeneral.Generation.Proofs.Steps.BirthStep

/-!
# The star part of a step of births

Let the data of a chart of the form of a birth with axis `p` be allowed at the end of the step of
index `p + 1`.  A family of one part with this form which is not in the middle of the step has a
birth, so every level inside the intervals of the last time is taken once on its axis, rising: it
has a chart of a star.  The families with such charts whose critical points have allowed data with
a slope form a part at each index, which with the middle of the step covers the families of one
allowed part.  A star family is in the class before
the step exactly when its fold has no critical point, and then it has none at all; it is new in the
middle of the step exactly when its fold descends in every member.

## Main definitions

* `CobordismGeneral.Generation.starPart`, `pairPart`: the families with a chart and slopes at
  their births, and those with a chart whose fold descends in every member.

## Main results

* `CobordismGeneral.Generation.starPart_sup_middle`: the cover.
* `CobordismGeneral.Generation.BirthChart.hasCriticalPointsIn_old_iff`,
  `starPart_inf_filtration`: the old star families have no critical points.
* `CobordismGeneral.Generation.mem_pairPart_iff`: the new star families of the middle.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (IsStarFold)
open CobordismGeneral.Sites (IsPatchOf)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop} (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))

namespace BirthChart

variable {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a} (C : BirthChart p Q σ)

/-- The second derivative along the fold is the derivative of the derivative. -/
theorem iteratedDeriv_two_profile (s : Canon.TopologicalSimplex a.len) (X : ℝ) :
    iteratedDeriv 2 (fun Y ↦ C.profile (Y, s)) X =
      deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) X := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- A point of a family with a chart is a point of the patch. -/
theorem exists_eq (x : σ.family.total) :
    ∃ q ∈ C.dom, inclPoint C.size (C.map q, q.2) = x.1 := by
  have h : x.1 ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
    rw [C.isPatch.image_eq]
    exact ⟨mem_univ _, x.2⟩
  exact h

include hQ in
/-- The data of a family with a chart are allowed at the end of the step. -/
theorem isCriticalIn_isAllowed (C : BirthChart p Q σ) (x : σ.family.total) :
    IsCriticalIn (fun J ↦ J.IsAllowed ((p : ℕ) + 1)) σ x := by
  obtain ⟨q, hq, hx⟩ := C.exists_eq x
  refine (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hq hx
    (isOpenCondition_isAllowed _).isKernelDetermined).2 fun hax _ ↦ hQ _ ?_
  refine C.form.data q hq hax x hx _ (fun i ↦ ?_) _ right_mem_uIcc
  obtain rfl : x = ⟨_, (C.isPatch.mem_inter hq).2⟩ := Subtype.ext hx.symm
  exact C.isPatch.fibreDeriv_frame hq i

include hQ

/-- **The middle of the step**: no degenerate critical point on the fold. -/
theorem hasCriticalPointsIn_middle_iff :
    HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ ↔
      ∀ z ∈ axisSet C.dom (axisLine p), deriv (fun Y ↦ C.profile (Y, z.2)) z.1 = 0 →
        iteratedDeriv 2 (fun Y ↦ C.profile (Y, z.2)) z.1 ≠ 0 := by
  refine ⟨fun h z hz hd ↦ ?_, fun h x ↦ ?_⟩
  · rw [C.iteratedDeriv_two_profile]
    have h' := (C.isPatch.isCriticalIn_isBeforeBirths_iff C.smooth C.axis C.time_last hz
      (x := ⟨_, (C.isPatch.mem_inter hz).2⟩) rfl (C.isCriticalIn_isAllowed hQ _)).1 (h _)
    have e : axisLine p z p = z.1 := Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p z.1
    dsimp only at h'
    rw [e] at h'
    exact h' rfl hd
  · obtain ⟨q, hq, hx⟩ := C.exists_eq x
    refine (C.isPatch.isCriticalIn_isBeforeBirths_iff C.smooth C.axis C.time_last hq hx
      (C.isCriticalIn_isAllowed hQ x)).2 fun hax hd ↦ ?_
    rw [← C.iteratedDeriv_two_profile]
    refine h (q.1 p, q.2) ?_ hd
    rw [mem_axisSet, axisLine, ← hax]
    exact hq

omit hQ in
/-- A family whose fold has no critical point has none. -/
theorem hasCriticalPointsIn_of_forall_deriv_ne_zero
    (hno : ∀ z ∈ axisSet C.dom (axisLine p), deriv (fun Y ↦ C.profile (Y, z.2)) z.1 ≠ 0)
    {Q' : CriticalData (j + 2) → Prop} (hQ' : IsKernelDetermined Q') :
    HasCriticalPointsIn Q' σ := fun x ↦ by
  obtain ⟨q, hq, hx⟩ := C.exists_eq x
  refine (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hq hx hQ').2
    fun hax hd ↦ absurd hd (hno (q.1 p, q.2) ?_)
  rw [mem_axisSet, axisLine, ← hax]
  exact hq

/-- **The class before the step**: no critical point on the fold. -/
theorem hasCriticalPointsIn_old_iff :
    HasCriticalPointsIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ ↔
      ∀ z ∈ axisSet C.dom (axisLine p), deriv (fun Y ↦ C.profile (Y, z.2)) z.1 ≠ 0 := by
  rw [show CriticalData.IsInFiltration ((p : ℕ) + 1) =
    fun J : CriticalData (j + 2) ↦ J.IsAllowed p from
      funext fun J ↦ propext J.isInFiltration_succ]
  refine ⟨fun h ↦ ?_, fun h ↦ C.hasCriticalPointsIn_of_forall_deriv_ne_zero h
    (isOpenCondition_isAllowed _).isKernelDetermined⟩
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  refine C.isFoldCurve.forall_deriv_ne_zero C.isStarFold fun z hz hd ↦ ?_
  rw [C.iteratedDeriv_two_profile]
  have h' := (C.isPatch.isCriticalIn_isAllowed_iff C.smooth C.axis C.time_last hz
    (x := ⟨_, (C.isPatch.mem_inter hz).2⟩) rfl (C.isCriticalIn_isAllowed hQ _)).1 (h _)
  have e : axisLine p z p = z.1 := Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p z.1
  dsimp only at h'
  rw [e] at h'
  exact h' rfl hd

/-- **The new families of the middle**: the fold descends in every member. -/
theorem forall_exists_deriv_neg_iff :
    (HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ ∧
      ¬ HasCriticalPointsIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ) ↔
      ∀ s, ∃ X ∈ C.foldSet s, deriv (fun Y ↦ C.profile (Y, s)) X < 0 := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have : Nonempty (Canon.TopologicalSimplex a.len) := ⟨stdSimplex.vertex 0⟩
  rw [C.hasCriticalPointsIn_middle_iff hQ, C.hasCriticalPointsIn_old_iff hQ]
  simp only [not_forall, not_not, exists_prop]
  exact C.isFoldCurve.forall_exists_deriv_neg_iff C.isStarFold

end BirthChart

/-- **A chart at a birth.** A family with the form on all members which is not in the middle of
the step is a star. -/
theorem nonempty_birthChart {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
    (hform : birthFormPart (n := j + 1) p Q σ univ) (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hnew : ¬ HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ) :
    Nonempty (BirthChart p Q σ) := by
  obtain ⟨N, dom, φ, F, sh, h⟩ := hform
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have hpen : ∀ q ∈ dom, (φ q).2 (Fin.last j).castSucc = q.1 p := fun q hq ↦ by
    have e := h.row q hq (Fin.last (p : ℕ)) (by simp)
    rw [show ((Fin.last (p : ℕ)).castLE p.isLt : Fin (j + 2)) = p from Fin.ext rfl,
      h.shift_axis, add_zero, show (rowDir (Fin.last (p : ℕ)) : Fin (j + 1 + 1)) =
        (Fin.last j).castSucc from Fin.ext (by simp [val_rowDir_last])] at e
    exact e
  have hcurve := h.isPatch.isFoldCurve_axisLine h.smooth h.isAxisFunction hpen h.last
  obtain ⟨x, hx⟩ : ∃ x : σ.family.total,
      ¬ IsCriticalIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ x := not_forall.1 hnew
  obtain ⟨q, hq, hqx⟩ : x.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [h.isPatch.image_eq]
    exact ⟨mem_univ _, x.2⟩
  obtain rfl : x = ⟨_, (h.isPatch.mem_inter hq).2⟩ := Subtype.ext hqx.symm
  have hall : IsCriticalIn (fun J ↦ J.IsAllowed ((p : ℕ) + 1)) σ
      ⟨_, (h.isPatch.mem_inter hq).2⟩ :=
    (h.isPatch.isCriticalIn_iff_axisJet h.smooth h.isAxisFunction h.last hq rfl
      (isOpenCondition_isAllowed _).isKernelDetermined).2 fun hax _ ↦ hQ _
        (h.data q hq hax _ rfl _ (fun i ↦ h.isPatch.fibreDeriv_frame hq i) _ right_mem_uIcc)
  rw [h.isPatch.isCriticalIn_isBeforeBirths_iff h.smooth h.isAxisFunction h.last hq rfl hall,
    Classical.not_imp, Classical.not_imp, not_not] at hx
  obtain ⟨hax, hd₁, hd₂⟩ := hx
  exact ⟨⟨N, dom, φ, F, sh, h, hcurve.isStarFold_of_birth (x₀ := q.1 p) (s₀ := q.2)
    (by rw [mem_axisSet, axisLine, ← hax]; exact hq) hd₁
    (by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd₂)⟩⟩

/-- The families with a chart in which the births have slopes. -/
def starPart (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop) (d : Local.Index (j + 2)) :
    ((fieldBord (labelType (j + 2))).obj d).Subcomplex where
  obj L := {z | Nonempty (BirthChart p Q
      (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop)) ∧
    HasCriticalPointsIn
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ))
      (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop)}
  map f z h := ⟨h.1.map fun C ↦ C.reindex f.unop,
    h.2.piece (Stage.isPiece_simplicial 0 f z)⟩

/-- The families with a chart whose fold descends in every member. -/
def pairPart (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop) (d : Local.Index (j + 2)) :
    ((fieldBord (labelType (j + 2))).obj d).Subcomplex where
  obj L := {z | ∃ C : BirthChart p Q
    (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ L.unop),
      ∀ s, ∃ X ∈ C.foldSet s, deriv (fun Y ↦ C.profile (Y, s)) X < 0}
  map f _ := fun ⟨C, hC⟩ ↦ ⟨C.reindex f.unop, fun s ↦ by
    obtain ⟨X, hX, hd⟩ := hC (Canon.TopologicalSimplex.map f.unop s)
    exact ⟨X, (C.foldSet_reindex f.unop s).symm ▸ hX, hd⟩⟩

variable {d : Local.Index (j + 2)} {L : SimplexCategoryᵒᵖ}
include hQ

/-- **The new star families of the middle** are those whose fold descends in every member. -/
theorem mem_pairPart_iff (z : ((fieldBord (labelType (j + 2))).obj d).obj L) :
    z ∈ (pairPart p Q d).obj L ↔ z ∈ (starPart p Q d).obj L ∧
      (criticalSub fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).Mem z ∧
        ¬ (filtration (j + 1) ((p : ℕ) + 1)).Mem z :=
  ⟨fun ⟨C, hC⟩ ↦
    have h := (C.forall_exists_deriv_neg_iff hQ).2 hC
    ⟨⟨⟨C⟩, fun x c hc hcrit ↦ ⟨(h.1 x c hc hcrit).isAllowed, isBirthSlope_of_isBeforeBirths
      (isRegular_criticalData hc.contDiffAt_snd _) (h.1 x c hc hcrit)⟩⟩, h⟩,
    fun ⟨⟨⟨C⟩, _⟩, h⟩ ↦ ⟨C, (C.forall_exists_deriv_neg_iff hQ).1 h⟩⟩

/-- **The old star families have no critical points.** -/
theorem starPart_inf_filtration :
    starPart p Q d ⊓ (filtration (j + 1) ((p : ℕ) + 1)).set d =
      starPart p Q d ⊓ (filtration (j + 1) 0).set d := by
  refine le_antisymm (fun L z hz ↦ ⟨hz.1, ?_⟩)
    (inf_le_inf_left _ fun L z hz ↦ monotone_filtration (Nat.zero_le _) z hz)
  obtain ⟨⟨⟨C⟩, -⟩, hold⟩ := hz
  exact C.hasCriticalPointsIn_of_forall_deriv_ne_zero
    ((C.hasCriticalPointsIn_old_iff hQ).1 hold)
    (isOpenCondition_isInFiltration 0).isKernelDetermined

/-- **The cover.** The star part and the middle of the step are all families of one allowed
part. -/
theorem starPart_sup_middle
    (hΦ : Tower.IsPartProperty (birthFormPart (n := j + 1) p Q)) :
    starPart p Q d ⊔
      (criticalSub fun J : CriticalData (j + 1 + 1) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).set d =
        (birthStepSub (p : ℕ) hΦ birthFormPart_mono).set d := by
  have hres := fun {m : ℕ} {k : Fin (j + 1 + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (labelType (j + 1 + 1))) m k a)
    (W : Set (Point (j + 1 + 1) a.len)) ↦ birthFormPart_univ (p := p) (Q := Q) σ W
  refine le_antisymm (sup_le (fun L z hz ↦ ?_)
    fun L z hz ↦ beforeBirths_le_birthStepSub _ hΦ birthFormPart_mono z hz) fun L z hz ↦ ?_
  · obtain ⟨⟨C⟩, hdata⟩ := hz
    exact (mem_birthStepSub_iff _ hΦ birthFormPart_mono hres).2
      (Or.inr ⟨hdata, C.size, C.dom, C.map, C.func, C.shift, C.form⟩)
  · rcases (mem_birthStepSub_iff _ hΦ birthFormPart_mono hres).1 hz with hmid | ⟨hdata, hform⟩
    · exact Or.inr hmid
    · exact (em (HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1))
        (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _))).symm.imp
          (fun h ↦ ⟨nonempty_birthChart hform hQ h, hdata⟩) id

end CobordismGeneral.Generation
