/-
The left and right faces of the side of a cobordism as seams for gluing.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamSide

/-!
# Side faces as seams

The right and the left face of the side of a cobordism are squares in its boundary with outer
collars, running into the top, the bottom and the two neighbouring faces.

## Main results

* `FiniteTypeFoundations.Cobordism.isSeamSide_faceMap`.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

/-- The coordinate `2 t - 1` on the interval. -/
def signedUnit : C(unitInterval, Icc (-1 : ℝ) 1) :=
  ⟨fun t => ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

/-- The boundary of the square. -/
theorem boundary_unitSquare : boundary 2 (unitInterval × unitInterval) =
    {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
  ext p
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 1) (y := p.1) (x := p.2)
    (exists_halfSpaceChart_unitInterval p.1) (exists_halfSpaceChart_unitInterval p.2)
  show p ∈ boundary (1 + 1) (unitInterval × unitInterval) ↔ _
  rw [h, TopManifold.boundary_unitInterval]
  simp [or_assoc]

/-- A boundary point of the square has second or third signed coordinate `±1`. -/
theorem abs_eq_one_of_mem_boundary_unitSquare {p : unitInterval × unitInterval}
    (hp : p ∈ boundary 2 (unitInterval × unitInterval)) :
    |(signedUnit p.1 : ℝ)| = 1 ∨ |(signedUnit p.2 : ℝ)| = 1 := by
  rw [boundary_unitSquare] at hp
  rcases hp with e | e | e | e <;> simp [e, signedUnit] <;> norm_num

/-- An interior point of the square has both signed coordinates inside. -/
theorem abs_lt_one_of_notMem_boundary_unitSquare {p : unitInterval × unitInterval}
    (hp : p ∉ boundary 2 (unitInterval × unitInterval)) :
    |(signedUnit p.1 : ℝ)| < 1 ∧ |(signedUnit p.2 : ℝ)| < 1 := by
  rw [boundary_unitSquare] at hp
  simp only [mem_ofPred_eq, not_or] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have key : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → |(signedUnit t : ℝ)| < 1 := fun t a b => by
    have ha : (0 : ℝ) < t := t.2.1.lt_of_ne fun e => a (Subtype.ext e.symm)
    have hb : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => b (Subtype.ext e)
    show |2 * (t : ℝ) - 1| < 1
    rw [abs_lt]; constructor <;> linarith
  exact ⟨key _ h1 h2, key _ h3 h4⟩

/-- The right face of the side for `b`, the left one otherwise. -/
def face (b : Bool) (y z : Icc (-1 : ℝ) 1) : sideFaces :=
  if b then rightFace y z else leftFace y z

/-- The first coordinate of a face. -/
def faceSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The coordinates of a point of a face. -/
theorem face_coe (b : Bool) (y z : Icc (-1 : ℝ) 1) :
    (face b y z : Space) = !₂[faceSign b, (y : ℝ), (z : ℝ)] := by
  cases b <;> rfl

/-- A point with one of the first two coordinates `±1`, or height `±1` and near an end of the
first axis, in the square `[-1, 1]²` lies in the model surface. -/
theorem frame_mem_modelSurface {g f : ℕ} {x y z : ℝ} (hx : |x| ≤ 1)
    (hend : 1 - |x| ≤ 1 / ((g : ℝ) + f + 2)) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : |y| = 1 ∨ |z| = 1) : !₂[x, y, z] ∈ modelSurface g f := by
  rcases h with h | h
  · exact Or.inl (Or.inr ⟨le_antisymm (max_le hx hy) (h.ge.trans (le_max_right _ _)), hz⟩)
  · have hflat : ∀ n : ℕ, (n : ℝ) ≤ g + f → !₂[x, y, 0] ∈ standardSurface n := fun n hn => by
      refine ⟨hx, hy, le_rfl, Or.inl ⟨rfl, fun i => ?_⟩⟩
      by_contra hc
      have hd := abs_le.1 (abs_handleCoord_le (not_le.1 hc).le)
      simp only [handleCoord, Matrix.cons_val_zero] at hd
      have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      rw [le_div_iff₀ (by positivity)] at hend
      have hx1 : |x| ≤ 1 := hx
      rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hend hx1 <;> nlinarith
    rcases (abs_eq zero_le_one).1 h with e | e
    · exact Or.inl (Or.inl ⟨_, hflat g (by linarith [(Nat.cast_nonneg f : (0 : ℝ) ≤ f)]),
        by rw [e]; ext i; fin_cases i <;> simp [vertical]⟩)
    · exact Or.inr ⟨_, hflat f (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]),
        by rw [e]; ext i; fin_cases i <;> simp [vertical]⟩

namespace Cobordism

variable {g f : ℕ}

/-- The right or left face of the side of a cobordism, parametrised by the unit square. -/
def faceMap (M : Cobordism g f) (b : Bool) : C(unitInterval × unitInterval, M.carrier) :=
  M.side.comp ⟨fun p => face b (signedUnit p.1) (signedUnit p.2), by
    cases b <;> simp only [face, rightFace, leftFace, Bool.false_eq_true, if_false, if_true] <;>
      fun_prop⟩

/-- The faces are embedded. -/
theorem faceMap_injective (M : Cobordism g f) (b : Bool) : Function.Injective (M.faceMap b) := by
  intro p q e
  have e' := congrArg Subtype.val (M.isEmbedding_param.injective e)
  replace e' : (face b (signedUnit p.1) (signedUnit p.2) : Space) =
      face b (signedUnit q.1) (signedUnit q.2) := e'
  rw [face_coe, face_coe] at e'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simpa [signedUnit] using congrArg (fun s : Space => s 1) e'
  · simpa [signedUnit] using congrArg (fun s : Space => s 2) e'

/-- **A face of the side is a seam**: it has an outer collar in the boundary. -/
theorem isSeamSide_faceMap (M : Cobordism g f) (b : Bool) : IsSeamSide (M.faceMap b) := by
  have := M.compactSpace
  have := M.isTopologicalManifold.2.1
  refine ⟨isTopologicalManifold_square, inferInstance, M.isTopologicalManifold, M.compactSpace,
    ((M.faceMap b).continuous.isClosedEmbedding (M.faceMap_injective b)).isEmbedding, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact M.range_param.subset ⟨_, rfl⟩
  set c : ℝ := 1 / ((g : ℝ) + f + 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g), (Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
  have hσ : |faceSign b| = 1 := by cases b <;> simp [faceSign]
  have habs : ∀ t : unitInterval, |faceSign b * (1 - c * t)| = 1 - c * t := fun t => by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by nlinarith [t.2.1, t.2.2])]
  let e : boundary 2 (unitInterval × unitInterval) × unitInterval → modelSurface g f := fun p =>
    ⟨!₂[faceSign b * (1 - c * p.2), signedUnit p.1.1.1, signedUnit p.1.1.2],
      frame_mem_modelSurface (by rw [habs]; nlinarith [p.2.2.1])
        (by rw [habs]; nlinarith [p.2.2.2]) (abs_le.2 (signedUnit _).2) (abs_le.2 (signedUnit _).2)
        (abs_eq_one_of_mem_boundary_unitSquare p.1.2)⟩
  have hec : Continuous e := Continuous.subtype_mk (by fun_prop) _
  refine ⟨M.param.comp ⟨e, hec⟩, fun p q hpq => ?_, ?_, fun y => ?_, fun p hp => ?_⟩
  · have h' := congrArg Subtype.val (M.isEmbedding_param.injective hpq)
    refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) (Subtype.ext ?_)
    · simpa [e, signedUnit] using congrArg (fun s : Space => s 1) h'
    · simpa [e, signedUnit] using congrArg (fun s : Space => s 2) h'
    · have h0 : faceSign b * (1 - c * p.2) = faceSign b * (1 - c * q.2) :=
        congrArg (fun s : Space => s 0) h'
      have hne : faceSign b ≠ 0 := by cases b <;> simp [faceSign]
      exact mul_left_cancel₀ hc0.ne' (by linarith [mul_left_cancel₀ hne h0])
  · rintro _ ⟨p, rfl⟩
    exact M.range_param.subset ⟨_, rfl⟩
  · refine congrArg M.param (Subtype.ext ?_)
    show _ = (face b (signedUnit y.1.1) (signedUnit y.1.2) : Space)
    rw [face_coe]
    simp [e]
  · obtain ⟨t, ht⟩ := hp
    have h' := congrArg Subtype.val (M.isEmbedding_param.injective ht)
    replace h' : (face b (signedUnit t.1) (signedUnit t.2) : Space) = (e p : Space) := h'
    rw [face_coe] at h'
    have h0 : faceSign b = faceSign b * (1 - c * p.2) := congrArg (fun s : Space => s 0) h'
    have hne : faceSign b ≠ 0 := by cases b <;> simp [faceSign]
    have h1 : c * (p.2 : ℝ) = 0 := by
      have := mul_left_cancel₀ hne ((mul_one _).trans h0)
      linarith
    exact Subtype.ext ((mul_eq_zero.1 h1).resolve_left hc0.ne')

end Cobordism

end FiniteTypeFoundations

end
