import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.NullSlide
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Paths

/-!
# The diagonal of the families bounded below with levels as paths

Sliding between levels makes a family bounded below with a chain of empty levels a family of
paths of members joined to the empty one ending at it.  This is a weak equivalence from the
diagonal to the paths, over the map from the diagonal of the families above levels to the starts.

## Main definitions

* `CobordismProgram.Delooping.lowerSlide`: the map.

## Main results

* `CobordismProgram.Delooping.lowerSlide_startHom`: the square commutes.
* `CobordismProgram.Delooping.isWeakEquivalence_lowerSlide`
* `CobordismProgram.Delooping.slideMember_eq_comeUp`: below a single level sliding is coming up.
-/

open CategoryTheory Simplicial Opposite Set Filter
open CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}

/-- Below a single level, sliding at the time `1 - t` is coming up at the time `t`. -/
theorem slideMember_eq_comeUp {a : Fin 1 → ℝ} (s : TopologicalSimplex 0) {μ : Member D}
    (hμ : ∀ x ∈ carrier μ, x i < a 0) (t : I) :
    slideMember i a s (σ t) μ = comeUp i t μ := by
  rcases t.2.1.eq_or_lt with h | h
  · obtain rfl : t = 0 := Subtype.ext h.symm
    rw [unitInterval.symm_zero, slideMember_one_of_lt hμ, comeUp_zero]
  · rw [slideMember_of_lt hμ (by simpa using h), comeUp_of_pos h, slideSpeed,
      unitInterval.coe_symm_eq, sub_sub_cancel]

variable (D i d)

/-- Families with levels bounded below as families of paths. -/
def lowerSlide : diag.obj (levels (lowerClass D i d) (EmptyAt (height i))) ⟶
    ((nullClass D i d).pathsTo (lowerClass D i d)).space where
  app L := ↾fun x : Σ _, _ => ⟨fun s t => slideMember i x.1 s (σ t) (x.2.1 s),
    isMember_null_slideMember (v := fun p : _ × I => x.2.1 p.1)
      (isMember_null_of_lower (FamilyClass.comp _ x.2.2.1 (ContinuousMap.fst)))
      (fun k p => x.2.2.2 p.1 k) continuous_fst (unitInterval.continuous_symm.comp continuous_snd),
    by simpa [slideMember_zero] using x.2.2.1⟩
  naturality L L' α := by
    ext x
    exact Subtype.ext (funext fun s => funext fun t => slideMember_comp α.unop s)

/-- The square of the two slides commutes. -/
theorem lowerSlide_startHom :
    lowerSlide D i d ≫ (nullClass D i d).startHom (lowerClass D i d) =
      diag.map (lowerToUpper D i d) ≫ upperSlide D i d := by
  ext L x
  refine Subtype.ext (funext fun s => ?_)
  show slideMember i x.1 s (σ 0) (x.2.1 s) = slideMember i x.1 s 1 (cutAbove _ (x.1 0) (x.2.1 s))
  rw [unitInterval.symm_zero]
  exact slideMember_one x.1.monotone (x.2.2.2 s 0)

/-- The diagonal of the families bounded below with levels models the paths. -/
theorem isWeakEquivalence_lowerSlide : Canon.IsWeakEquivalence (lowerSlide D i d) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((nullClass D i d).isWeakEquivalence_targetHom fun _ hv => isMember_null_of_lower hv)).1 ?_
  convert isWeakEquivalence_forgetLevels_lower D i d using 1
  ext L x
  refine Subtype.ext (funext fun s => ?_)
  show slideMember i x.1 s (σ 1) (x.2.1 s) = x.2.1 s
  rw [unitInterval.symm_one, slideMember_zero]

end CobordismProgram.Delooping
