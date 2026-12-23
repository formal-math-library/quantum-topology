/-
Maps of the boundary model given on its three pieces.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# The pieces of the boundary model

The model surface is the union of the raised `F_g`, the vertical faces and the lowered `F_f`.
The ends are disjoint, each meets the faces only along a rim, and a map is given by its
restrictions to the three pieces.

## Main results

* `FiniteTypeFoundations.modelTop_eq_modelSide_iff`, `modelBottom_eq_modelSide_iff`: the overlaps.
* `FiniteTypeFoundations.exists_map_modelSurface`: maps given on the pieces.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The vertical faces are compact. -/
theorem isCompact_sideFaces : IsCompact sideFaces := by
  have hcl : IsClosed sideFaces :=
    IsClosed.inter (s₁ := {q : Space | max |q 0| |q 1| = 1}) (s₂ := {q : Space | |q 2| ≤ 1})
      (isClosed_eq (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
  refine (isCompact_closedBall (0 : Space) 3).of_isClosed_subset hcl fun q hq => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_le.1 ((le_max_left _ _).trans hq.1.le),
    abs_le.1 ((le_max_right _ _).trans hq.1.le), abs_le.1 hq.2]

instance compactSpace_sideFaces : CompactSpace sideFaces :=
  isCompact_iff_compactSpace.1 isCompact_sideFaces

/-- A standard surface lies below the height `1/3`. -/
theorem apply_two_le_third {n : ℕ} {q : Space} (hq : q ∈ standardSurface n) : q 2 ≤ 1 / 3 := by
  rcases hq.2.2.2 with ⟨e, -⟩ | ⟨i, hi⟩
  · linarith
  · exact (le_abs_self _).trans ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
      (bounds_of_coreDistSq_le hi.le).2.1)

/-- A point over the rim of the square has height zero on the surface. -/
theorem apply_two_eq_zero_of_rim {n : ℕ} {q : Space} (hq : q ∈ standardSurface n)
    (h : max |q 0| |q 1| = 1) : q 2 = 0 := by
  rcases hq.2.2.2 with ⟨e, -⟩ | ⟨i, hi⟩
  · exact e
  · have h0 := abs_zero_lt_one (i := i) (q := q)
      (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hi.le) (by norm_num))
    have h1 := (bounds_of_coreDistSq_le hi.le).2.2
    exact absurd h (max_lt h0 (by linarith)).ne

/-- The rim of the square lies in every surface. -/
theorem rim_mem_standardSurface {n : ℕ} {a b : ℝ} (h : max |a| |b| = 1) :
    (!₂[a, b, 0] : Space) ∈ standardSurface n := by
  refine ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le, le_rfl,
    Or.inl ⟨rfl, fun i => ?_⟩⟩
  by_contra hc
  have h0 := abs_zero_lt_one (i := i) (q := (!₂[a, b, 0] : Space))
    (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le (not_le.1 hc).le) (by norm_num))
  have h1 := (bounds_of_coreDistSq_le (not_le.1 hc).le).2.2
  have ha : |a| < 1 := h0
  have hb : |b| ≤ 1 / 12 := h1
  exact absurd h (max_lt ha (by linarith)).ne

/-- A point is given by its coordinates. -/
theorem eq_iff_coord {q q' : Space} : q = q' ↔ q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 :=
  ⟨fun e => by subst e; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => PiLp.ext fun i => by
    fin_cases i <;> assumption⟩

/-- The coordinates of a raised point. -/
theorem coe_modelTop (x : standardSurface g) :
    (modelTop g f x : Space) 0 = (x : Space) 0 ∧ (modelTop g f x : Space) 1 = (x : Space) 1 ∧
      (modelTop g f x : Space) 2 = (x : Space) 2 + 1 := by
  simp [modelTop, vertical]

/-- The coordinates of a lowered point. -/
theorem coe_modelBottom (x : standardSurface f) :
    (modelBottom g f x : Space) 0 = (x : Space) 0 ∧ (modelBottom g f x : Space) 1 = (x : Space) 1 ∧
      (modelBottom g f x : Space) 2 = (x : Space) 2 - 1 := by
  simp [modelBottom, vertical]

/-- **The top meets the faces along its rim**. -/
theorem modelTop_eq_modelSide_iff {x : standardSurface g} {y : sideFaces} :
    modelTop g f x = modelSide g f y ↔
      (x : Space) 0 = (y : Space) 0 ∧ (x : Space) 1 = (y : Space) 1 ∧ (y : Space) 2 = 1 := by
  obtain ⟨c0, c1, c2⟩ := coe_modelTop (f := f) x
  rw [Subtype.ext_iff, eq_iff_coord, c0, c1, c2]
  refine and_congr_right fun e0 => and_congr_right fun e1 => ?_
  change (x : Space) 2 + 1 = (y : Space) 2 ↔ (y : Space) 2 = 1
  have hx : (x : Space) 2 = 0 := apply_two_eq_zero_of_rim x.2 (by rw [e0, e1]; exact y.2.1)
  constructor <;> intro e <;> linarith

/-- **The bottom meets the faces along its rim**. -/
theorem modelBottom_eq_modelSide_iff {x : standardSurface f} {y : sideFaces} :
    modelBottom g f x = modelSide g f y ↔
      (x : Space) 0 = (y : Space) 0 ∧ (x : Space) 1 = (y : Space) 1 ∧ (y : Space) 2 = -1 := by
  obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := g) x
  rw [Subtype.ext_iff, eq_iff_coord, c0, c1, c2]
  refine and_congr_right fun e0 => and_congr_right fun e1 => ?_
  change (x : Space) 2 - 1 = (y : Space) 2 ↔ (y : Space) 2 = -1
  have hx : (x : Space) 2 = 0 := apply_two_eq_zero_of_rim x.2 (by rw [e0, e1]; exact y.2.1)
  constructor <;> intro e <;> linarith

/-- The two ends are disjoint. -/
theorem modelTop_ne_modelBottom (x : standardSurface g) (y : standardSurface f) :
    modelTop g f x ≠ modelBottom g f y := fun e => by
  have h := congrArg (fun p : modelSurface g f => (p : Space) 2) e
  simp only [(coe_modelTop x).2.2, (coe_modelBottom y).2.2] at h
  linarith [x.2.2.2.1, apply_two_le_third y.2]

/-- The pieces cover the model. -/
theorem modelSurface_cases' (p : modelSurface g f) :
    (∃ x, p = modelTop g f x) ∨ (∃ y, p = modelSide g f y) ∨ ∃ x, p = modelBottom g f x := by
  rcases p.2 with (⟨q, hq, e⟩ | hq) | ⟨q, hq, e⟩
  · exact Or.inl ⟨⟨q, hq⟩, Subtype.ext e.symm⟩
  · exact Or.inr (Or.inl ⟨⟨p, hq⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨q, hq⟩, Subtype.ext e.symm⟩)

/-- The top is injective. -/
theorem modelTop_injective : Function.Injective (modelTop g f) :=
  fun _ _ e => Subtype.ext (add_right_cancel (congrArg Subtype.val e))

/-- The bottom is injective. -/
theorem modelBottom_injective : Function.Injective (modelBottom g f) :=
  fun _ _ e => Subtype.ext (sub_left_injective (congrArg Subtype.val e))

/-- The faces are injective. -/
theorem modelSide_injective : Function.Injective (modelSide g f) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : modelSurface g f => (z : Space)) e)

instance compactSpace_modelSurface : CompactSpace (modelSurface g f) :=
  isCompact_iff_compactSpace.1 ((((isCompact_standardSurface g).image (by fun_prop)).union
    isCompact_sideFaces).union ((isCompact_standardSurface f).image (by fun_prop)))

/-- **A map of the model is given on its three pieces**, by maps agreeing on the rims. -/
theorem exists_map_modelSurface {P : Type*} [TopologicalSpace P] (u : C(standardSurface g, P))
    (s : C(sideFaces, P)) (w : C(standardSurface f, P))
    (hu : ∀ (x : standardSurface g) (y : sideFaces), (x : Space) 0 = (y : Space) 0 →
      (x : Space) 1 = (y : Space) 1 → (y : Space) 2 = 1 → u x = s y)
    (hw : ∀ (x : standardSurface f) (y : sideFaces), (x : Space) 0 = (y : Space) 0 →
      (x : Space) 1 = (y : Space) 1 → (y : Space) 2 = -1 → w x = s y) :
    ∃ m : C(modelSurface g f, P), (∀ x, m (modelTop g f x) = u x) ∧
      (∀ y, m (modelSide g f y) = s y) ∧ ∀ x, m (modelBottom g f x) = w x := by
  let e : C((standardSurface g ⊕ sideFaces) ⊕ standardSurface f, modelSurface g f) :=
    ⟨Sum.elim (Sum.elim (modelTop g f) (modelSide g f)) (modelBottom g f),
      ((modelTop g f).continuous.sumElim (modelSide g f).continuous).sumElim
        (modelBottom g f).continuous⟩
  let v : C((standardSurface g ⊕ sideFaces) ⊕ standardSurface f, P) :=
    ⟨Sum.elim (Sum.elim u s) w, (u.continuous.sumElim s.continuous).sumElim w.continuous⟩
  have hs : Function.Surjective e := fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨Sum.inl (Sum.inl x), rfl⟩, ⟨Sum.inl (Sum.inr x), rfl⟩, ⟨Sum.inr x, rfl⟩]
  have hq : IsQuotientMap e := e.continuous.isClosedMap.isQuotientMap e.continuous hs
  have hts : ∀ x y, modelTop g f x = modelSide g f y → u x = s y := fun x y h =>
    (modelTop_eq_modelSide_iff.1 h).elim fun a b => hu x y a b.1 b.2
  have hbs : ∀ x y, modelBottom g f x = modelSide g f y → w x = s y := fun x y h =>
    (modelBottom_eq_modelSide_iff.1 h).elim fun a b => hw x y a b.1 b.2
  have hf : Function.FactorsThrough v e := by
    rintro ((a | a) | a) ((b | b) | b) h <;>
      simp only [e, v, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · rw [modelTop_injective h]
    · exact hts a b h
    · exact absurd h (modelTop_ne_modelBottom a b)
    · exact (hts b a h.symm).symm
    · rw [modelSide_injective h]
    · exact (hbs b a h.symm).symm
    · exact absurd h.symm (modelTop_ne_modelBottom b a)
    · exact hbs a b h
    · rw [modelBottom_injective h]
  exact ⟨hq.lift v hf, fun x => DFunLike.congr_fun (hq.lift_comp v hf) (Sum.inl (Sum.inl x)),
    fun x => DFunLike.congr_fun (hq.lift_comp v hf) (Sum.inl (Sum.inr x)),
    fun x => DFunLike.congr_fun (hq.lift_comp v hf) (Sum.inr x)⟩

end FiniteTypeFoundations

end
