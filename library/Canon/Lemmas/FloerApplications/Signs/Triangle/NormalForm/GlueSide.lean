/-
The order of the pieces glued at an outer end of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceGluing
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting

/-!
# Both outer ends at once

At the first corner a piece of the strip stands before the piece on the triangle, at the last
corner after it.  With the choice of the object at the first corner the two cases are one: the
order of appended borders, the sign of reordering and the ends.  A pair glued along the strip is
read at an outer end as two borders at two times.

## Main definitions

* `FarFloer.Signs.firstOf`: of two objects at the two outer ends, that at the first corner.
* `FarFloer.Signs.sideAppend`: a border at the end `σ` appended to another on its side.
* `FarFloer.Signs.sideReorder`: the sign of reordering of such a pair.

## Main results

* `FarFloer.Signs.sideReorder_assoc`, `FarFloer.Signs.sideReorder_comm`: signs of three pieces.
* `FarFloer.Signs.IsTriangleModelSign.sideAppend_assoc`,
  `FarFloer.Signs.IsTriangleModelSign.sideAppend_comm`: orientations of three pieces.
* `FarFloer.Signs.exists_isTrianglePotential_side`: glued potentials at either end.
* `FarFloer.Signs.isPotential_sideField_strip`, `FarFloer.Signs.sideBorder_gluedBorder`: pairs
  glued along the strip.
-/

open Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripShift stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Of the objects `x` at the end `σ` and `o` at the other end, that at the first corner. -/
def firstOf {A : Type*} (σ : ℤˣ) (x o : A) : A :=
  if σ = 1 then o else x

/-- At the last corner it is the other one. -/
@[simp]
theorem firstOf_one {A : Type*} (x o : A) : firstOf 1 x o = o := if_pos rfl

/-- At the first corner it is the one at the end. -/
@[simp]
theorem firstOf_neg_one {A : Type*} (x o : A) : firstOf (-1) x o = x := if_neg (by decide)

/-- Seen from the opposite end. -/
theorem firstOf_neg {A : Type*} (σ : ℤˣ) (x o : A) : firstOf (-σ) x o = firstOf σ o x := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- A choice among generic ends is generic. -/
theorem isGeneric_firstOf {x o : Fin d → ℝ} (hx : IsGeneric x) (ho : IsGeneric o) (σ : ℤˣ) :
    IsGeneric (firstOf σ x o) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa

/-- The border `h` at the end `σ` appended to `g` on that side. -/
def sideAppend (σ : ℤˣ) (h g : StripBorder d) : StripBorder d :=
  (firstOf σ h g).append (firstOf (-σ) h g)

/-- The sign of reordering of the piece `f` at the end `σ` and the piece `g`. -/
def sideReorder (σ : ℤˣ) (f g : StripBorder d) : ℤ :=
  (-1) ^ ((firstOf σ f g).m * ((firstOf (-σ) f g).m + (firstOf (-σ) f g).n))

/-- The level of appended borders. -/
theorem append_level (f g : StripBorder d) :
    (f.append g).m = f.m + g.m ∧ (f.append g).n = f.n + g.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  exact ⟨rfl, rfl⟩

/-- The level on either side. -/
theorem sideAppend_level (σ : ℤˣ) (h g : StripBorder d) :
    (sideAppend σ h g).m = h.m + g.m ∧ (sideAppend σ h g).n = h.n + g.n := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [sideAppend, append_level, add_comm]

/-- A border read at an end keeps its level. -/
theorem sideBorder_level (σ : ℤˣ) (f : StripBorder d) (T : ℝ) :
    (sideBorder σ f T).m = f.m ∧ (sideBorder σ f T).n = f.n := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  exact ⟨rfl, rfl⟩

/-- A border read at an end is read piece by piece. -/
theorem sideBorder_sideAppend (σ σ' : ℤˣ) (h g : StripBorder d) (T : ℝ) :
    sideBorder σ (sideAppend σ' h g) T =
      sideAppend σ' (sideBorder σ h T) (sideBorder σ g T) := by
  rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    simp [sideAppend, sideBorder, transport_append]

/-- A bounded inverse in both orders gives one on either side. -/
theorem HasInverse.sideAppend {L : TriangleW d →L[ℝ] TriangleE d} {h g : StripBorder d} {C : ℝ}
    (h₁ : HasInverse (W := TriangleW d) rep (triangleSpaces d) L (g.append h) C ∧
      HasInverse (W := TriangleW d) rep (triangleSpaces d) L (h.append g) C) (σ : ℤˣ) :
    HasInverse (W := TriangleW d) rep (triangleSpaces d) L (sideAppend σ h g) C := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp only [Signs.sideAppend, neg_neg,
    firstOf_one, firstOf_neg_one]
  exacts [h₁.1, h₁.2]

/-- The sign of reordering is that of the levels. -/
theorem sideReorder_congr (σ : ℤˣ) {f f' g g' : StripBorder d} (hfm : f.m = f'.m)
    (hfn : f.n = f'.n) (hgm : g.m = g'.m) (hgn : g.n = g'.n) :
    sideReorder σ f g = sideReorder σ f' g' := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [sideReorder, hfm, hfn, hgm, hgn]

/-- Signs of reordering of three pieces at one end. -/
theorem sideReorder_assoc (σ : ℤˣ) (A B g : StripBorder d) :
    sideReorder σ A (sideAppend σ B g) * sideReorder σ B g =
      sideReorder σ (sideAppend σ A B) g * sideReorder σ A B := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideReorder, sideAppend, append_level, neg_neg, firstOf_one, firstOf_neg_one,
      ← pow_add] <;>
    ring_nf

/-- Signs of reordering of pieces at the two ends. -/
theorem sideReorder_comm (σ : ℤˣ) (A B g : StripBorder d) :
    sideReorder σ A (sideAppend (-σ) B g) * sideReorder (-σ) B g =
      sideReorder (-σ) B (sideAppend σ A g) * sideReorder σ A g := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideReorder, sideAppend, append_level, neg_neg, firstOf_one, firstOf_neg_one,
      ← pow_add] <;>
    ring_nf

section Signs

variable {a b c : Fin d → ℝ} {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : IsGeneric a) (hb : IsGeneric b)
  (hc : IsGeneric c) (h : IsTriangleModelSign a b c sgn) (hS : IsTrianglePotential a b c S)

include ha hb hc h hS

/-- An orientation does not see bracketing. -/
theorem IsTriangleModelSign.append_assoc {f g k : StripBorder d}
    (h₁ : IsTriangleFraming (f.append (g.append k)) S) :
    IsTriangleFraming ((f.append g).append k) S ∧
      sgn S ((f.append g).append k) = sgn S (f.append (g.append k)) := by
  obtain ⟨hf, hrel⟩ := relSign_append_assoc (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (Q0 := triangleForms d)
    (realises_triangleModelMap ha hb hc hS).isLinearMap h₁
  refine ⟨hf, ?_⟩
  rw [h.mul_relSign S _ _ hS hf h₁]
  exact (((congrArg _ hrel)).trans (mul_one _)).symm

/-- Three pieces at one end, bracketed either way. -/
theorem IsTriangleModelSign.sideAppend_assoc (σ : ℤˣ) {A B g : StripBorder d}
    (h₁ : IsTriangleFraming (sideAppend σ A (sideAppend σ B g)) S)
    (h₂ : IsTriangleFraming (sideAppend σ (sideAppend σ A B) g) S) :
    sgn S (sideAppend σ A (sideAppend σ B g)) = sgn S (sideAppend σ (sideAppend σ A B) g) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideAppend, neg_neg, firstOf_one, firstOf_neg_one] at h₁ h₂ ⊢
  exacts [(h.append_assoc ha hb hc hS h₂).2, (h.append_assoc ha hb hc hS h₁).2.symm]

/-- Pieces at the two ends, appended either way. -/
theorem IsTriangleModelSign.sideAppend_comm (σ : ℤˣ) {A B g : StripBorder d}
    (h₁ : IsTriangleFraming (sideAppend σ A (sideAppend (-σ) B g)) S)
    (h₂ : IsTriangleFraming (sideAppend (-σ) B (sideAppend σ A g)) S) :
    sgn S (sideAppend σ A (sideAppend (-σ) B g)) =
      sgn S (sideAppend (-σ) B (sideAppend σ A g)) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideAppend, neg_neg, firstOf_one, firstOf_neg_one] at h₁ h₂ ⊢
  exacts [(h.append_assoc ha hb hc hS h₂).2, (h.append_assoc ha hb hc hS h₁).2.symm]

end Signs

variable {x y z o b : Fin d → ℝ} {σ : ℤˣ} {R V : ℝ}
  {S S' S'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Static pieces with a common end are joined at it. -/
theorem isJunction_side
    (hS : IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R S)
    (hS' : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S') :
    IsJunction σ R (diagI x) S S' := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [neg_neg, firstOf_one, firstOf_neg_one] at hS hS'
  exacts [isJunction_outgoing hS hS', isJunction_incoming hS' hS]

/-- **Glued potentials at either end.** -/
theorem exists_isTrianglePotential_side (σ : ℤˣ) (y x o b : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) S →
      IsPotential (firstOf σ y x) (firstOf (-σ) y x) S' → IsJunction σ R W S S' →
        IsTrianglePotential (firstOf σ y o) b (firstOf (-σ) y o) (sideField σ S S' T) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp only [neg_neg, firstOf_one, firstOf_neg_one]
  · exact exists_isTrianglePotential_junction_outgoing o b x y R
  · exact exists_isTrianglePotential_junction_incoming y x b o R

/-- Glued static potentials at either end are static. -/
theorem exists_isTriangleStaticPotential_side (σ : ℤˣ) (y x o b : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential (firstOf σ x o) b (firstOf (-σ) x o) S →
      IsTriangleStaticPotential (firstOf σ x o) b (firstOf (-σ) x o) R S →
      IsPotential (firstOf σ y x) (firstOf (-σ) y x) S' →
      IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S' →
        IsTriangleStaticPotential (firstOf σ y o) b (firstOf (-σ) y o) (2 * T + R)
          (sideField σ S S' T) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp only [neg_neg, firstOf_one, firstOf_neg_one]
  · obtain ⟨L, h⟩ := exists_isTrianglePotential_outgoing o b x y R
    exact ⟨L, fun T hT S S' h₁ h₂ h₃ h₄ => (h T hT S S' h₁ h₂ h₃ h₄).2⟩
  · obtain ⟨L, h⟩ := exists_isTrianglePotential_incoming y x b o R
    exact ⟨L, fun T hT S S' h₁ h₂ h₃ h₄ => (h T hT S' S h₃ h₄ h₁ h₂).2⟩

/-- Static pieces on the strip with a common end are joined at it. -/
theorem isJunction_strip (hR : 0 ≤ R) (hS' : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S')
    (hS'' : IsStatic (firstOf σ z y) (firstOf (-σ) z y) R S'') :
    IsJunction σ R (diagI y) S' S'' := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [neg_neg, firstOf_one, firstOf_neg_one] at hS' hS''
  · exact ⟨hR, fun s t h => (hS' s t).2 (by simpa using h),
      fun s t h => (hS'' s t).1 (by simpa using h)⟩
  · exact ⟨hR, fun s t h => (hS' s t).1 (by simp at h; linarith),
      fun s t h => (hS'' s t).2 (by simp at h; linarith)⟩

/-- Gluing along the strip at an end is gluing, moved in time. -/
theorem sideField_eq_glueField {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsJunction σ R W S' S'') (hV : R ≤ V) :
    sideField σ S' S'' V = fun q =>
      glueField (firstOf σ S'' S') (firstOf (-σ) S'' S') V (q.1, q.2 - ((σ : ℤ) : ℝ) * V) := by
  funext q
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [neg_neg, firstOf_one, firstOf_neg_one, sideField, glueField, sideShift, moveTime,
      Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  · split_ifs with h₁ h₂ h₂
    · rw [h.2.2 q.1 _ (by simp; linarith [h.1]), h.2.1 q.1 _ (by simp; linarith)]
    · ring_nf
    · ring_nf
    · linarith
  · split_ifs with h₁ h₂ h₂
    · ring_nf
    · linarith
    · linarith
    · ring_nf

/-- **Pairs glued along the strip.** -/
theorem isPotential_sideField_strip (hR : 0 ≤ R)
    (hS' : IsPotential (firstOf σ y x) (firstOf (-σ) y x) S')
    (hR' : IsStatic (firstOf σ y x) (firstOf (-σ) y x) R S')
    (hS'' : IsPotential (firstOf σ z y) (firstOf (-σ) z y) S'')
    (hR'' : IsStatic (firstOf σ z y) (firstOf (-σ) z y) R S'') (hV : R < V) :
    IsPotential (firstOf σ z x) (firstOf (-σ) z x) (sideField σ S' S'' V) ∧
      IsStatic (firstOf σ z x) (firstOf (-σ) z x) (2 * V + R) (sideField σ S' S'' V) := by
  rw [sideField_eq_glueField (isJunction_strip hR hR' hR'') hV.le]
  have hVR : |R| < V := by rwa [abs_of_nonneg hR]
  have hab : R + V + |((σ : ℤ) : ℝ) * V| = 2 * V + R := by
    rw [abs_mul, abs_coe_units, one_mul, abs_of_pos (hR.trans_lt hV)]
    ring
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [neg_neg, firstOf_one, firstOf_neg_one] at hS' hR' hS'' hR'' ⊢
  · exact ⟨(hS'.glue hR' hS'' hR'' hVR).translate _, hab ▸ (hR'.glue hR'' hVR).translate _⟩
  · exact ⟨(hS''.glue hR'' hS' hR' hVR).translate _, hab ▸ (hR''.glue hR' hVR).translate _⟩

/-- A moved border read at an end is read at the later time. -/
theorem sideBorder_shift (σ : ℤˣ) (f : StripBorder d) (V T : ℝ) :
    sideBorder σ (f.transport (stripShift (sideShift σ V)) (stripShift (-sideShift σ V))) T =
      sideBorder σ f (T + V) := by
  have h : sideShift σ T + sideShift σ V = sideShift σ (T + V) := by simp only [sideShift]; ring
  rw [sideBorder, sideBorder, transport_transport]
  congr 1
  · funext u q
    simp only [movedTarget, Function.comp_apply, stripShift_stripShift, h]
  · rw [stripShift_comp, ← neg_add, add_comm, h]

/-- **A pair glued along the strip read at an end.** -/
theorem sideBorder_gluedBorder (σ : ℤˣ) (f'' f' : StripBorder d) (V T : ℝ) :
    sideBorder σ ((gluedBorder (firstOf σ f'' f') (firstOf (-σ) f'' f') V).transport
        (stripShift (((σ : ℤ) : ℝ) * V)) (stripShift (-(((σ : ℤ) : ℝ) * V)))) T =
      sideAppend σ (sideBorder σ f'' (T + V)) (sideBorder σ f' T) := by
  have h0 : sideBorder σ (f'.transport (stripShift (sideShift σ 0))
      (stripShift (-sideShift σ 0))) T = sideBorder σ f' T := by
    rw [sideBorder_shift, add_zero]
  rw [← sideBorder_shift σ f'' V T, ← h0, ← sideBorder_sideAppend]
  congr 1
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [sideAppend, neg_neg, firstOf_one, firstOf_neg_one, transport_gluedBorder,
      stripShift_comp, sideShift, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, mul_zero, neg_zero] <;>
    ring_nf

end FarFloer.Signs
