import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.SlideUp
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Union

/-!
# Families bounded below with empty levels

Families bounded below in height consist of members joined to the empty one, as they slide up;
in particular the parts above empty levels of any confined family do.  Hence cutting at empty
levels sends the families with levels bounded below to those with nothing below the first level
among the members joined to the empty one.

## Main definitions

* `CobordismProgram.Delooping.lowerToUpper`: cutting at the first level.

## Main results

* `CobordismProgram.Delooping.isMember_null_of_lower`, `isCuttable_nullClass`.
-/

open CategoryTheory Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}
  {P : Type} [TopologicalSpace P] {v : P → Member D}

/-- Members of families bounded below are joined to the empty member. -/
theorem isNull_of_boundedBelow (hv : (confinedClass D d ((i : ℕ) + 1)).IsMember v)
    (hb : IsBoundedBelow i v) (s : P) : IsNull D d ((i : ℕ) + 1) (v s) :=
  ⟨fun u => slideUp i u (v s), FamilyClass.comp _ (isMember_slideUp (Nat.lt_succ_self _) hv hb)
    (⟨fun u => (s, u), continuous_const.prodMk continuous_id⟩ : C(I, P × I)),
    slideUp_zero i _, slideUp_one i _⟩

/-- Families bounded below are families of members joined to the empty one. -/
theorem isMember_null_of_lower (hv : (lowerClass D i d).IsMember v) :
    (nullClass D i d).IsMember v :=
  ⟨hv.1, isNull_of_boundedBelow hv.1 hv.2⟩

variable (D i d)

/-- The null class can be cut. -/
theorem isCuttable_nullClass : IsCuttable (nullClass D i d) (height i) := fun _ a hv ha =>
  isMember_null_of_lower
    ⟨⟨hv.1.1.cutAbove ha, hv.1.2.of_carrier_subset fun _ =>
        carrier_cutAbove.trans_subset inter_subset_left⟩,
      fun _ _ => ⟨a, Eventually.of_forall fun _ _ he _ => (carrier_cutAbove.le he).2.le⟩⟩

/-- Cutting families bounded below at their first level. -/
def lowerToUpper : levels (lowerClass D i d) (EmptyAt (height i)) ⟶
    upperLevels (isCuttable_nullClass D i d) :=
  levelsIncl (EmptyAt (height i)) (fun _ hv => isMember_null_of_lower hv) ≫ toUpperLevels _

end CobordismProgram.Delooping
