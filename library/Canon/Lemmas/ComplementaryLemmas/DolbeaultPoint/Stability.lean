import Canon.Lemmas.ComplementaryLemmas.DolbeaultPoint.NoDifferentials
import Canon.Lemmas.ComplementaryLemmas.HilbertDataPoint

/-!
# Higgs bundles on a point

On the spectrum of a field there are no differentials and all slopes are zero. So a Higgs bundle is
a finite-dimensional vector space. It is semistable if it is not zero, and stable if it is a line.

## Main results

* `ComplementaryLemmas.DolbeaultPoint.hom_kaehlerTwist_eq`: there is only one Higgs field on a sheaf.
* `ComplementaryLemmas.DolbeaultPoint.isSemistable`, `ComplementaryLemmas.DolbeaultPoint.isStable`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Opposite

noncomputable section

namespace ComplementaryLemmas.DolbeaultPoint

open HilbertDataPoint (data sections)

variable {k : Type u} [Field k]

/-- On the spectrum of a field all functions are constants. -/
theorem surjective_baseFieldToPresheaf (U : (Spec (.of k)).Opensᵒᵖ) :
    Function.Surjective ((data k).baseFieldToPresheaf.app U) := by
  obtain ⟨U⟩ := U
  obtain rfl | rfl := U.eq_bot_or_top
  · exact fun y => ⟨0, Subsingleton.elim _ _⟩
  · have h : (data k).baseFieldToPresheaf.app (op ⊤) = (ΓSpecIso (.of k)).inv := by
      change (ΓSpecIso (.of k)).inv ≫ (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ _).appTop ≫
        (Spec (.of k)).presheaf.map (𝟙 (op ⊤)) = _
      rw [Scheme.Hom.id_appTop, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of k)).inv).2

/-- On a point there is only one map to a sheaf tensored with the differentials. -/
theorem hom_kaehlerTwist_eq {E F : (Spec (.of k)).Modules} (f g : E ⟶ (data k).kaehlerTwist.obj F) :
    f = g :=
  (isZero_twist_differentials surjective_baseFieldToPresheaf F).eq_of_tgt f g

/-- The functions on a point are the constants. -/
theorem finrank_unit :
    Module.finrank k (sections (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)) = 1 := by
  let r : k ≃+* Γ(Spec (.of k), ⊤) := (ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let e : k ≃ₗ[k] sections (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) :=
    { r.toAddEquiv with map_smul' := fun a b => r.map_mul a b }
  exact e.symm.finrank_eq.trans (Module.finrank_self k)

/-- On a point the Hilbert polynomial is the dimension. -/
theorem hilbertPoly_eq (E : (Spec (.of k)).Modules) :
    (data k).hilbertPoly E = Polynomial.C (Module.finrank k (sections E) : ℚ) := rfl

/-- The Hilbert polynomial of the structure sheaf of a point is `1`. -/
theorem hilbertPoly_unit :
    (data k).hilbertPoly (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) = 1 :=
  (congrArg (fun n : ℕ => Polynomial.C (n : ℚ)) finrank_unit).trans (by simp)

/-- On a point the rank is the dimension. -/
theorem genericRank_eq (E : (Spec (.of k)).Modules) :
    (data k).genericRank E = Module.finrank k (sections E) := by
  simp [HilbertPolynomialData.genericRank, HilbertPolynomialData.ambientDegree,
    HilbertPolynomialData.rank, hilbertPoly_eq E, hilbertPoly_unit]

/-- On a point all slopes are zero. -/
theorem bundleSlope_eq (E : (Spec (.of k)).Modules) : (data k).bundleSlope E = 0 := by
  simp [HilbertPolynomialData.bundleSlope, HilbertPolynomialData.degree, genericRank_eq,
    hilbertPoly_eq E, hilbertPoly_unit]

/-- Coherent sheaves on a point are pure. -/
theorem isPure (E : (Spec (.of k)).Modules) [Module.Finite k (sections E)] : E.IsPure := by
  intro F i _ hF
  have hi : Function.Injective ((moduleSpecΓFunctor (R := .of k)).map i).hom :=
    have := HilbertDataPoint.isRightAdjoint (k := k)
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Module.Finite k (sections F) := Module.Finite.of_injective _ hi
  have h0 : Module.finrank k (sections F) ≠ 0 := fun h => hF <| by
    have : Subsingleton Γ(F, ⊤) := (Module.finrank_zero_iff (R := k) (M := sections F)).1 h
    refine (IsZero.iff_id_eq_zero F).2 (Modules.hom_ext _ _ fun U => ?_)
    ext x
    obtain rfl | rfl := U.eq_bot_or_top
    · have := Module.subsingleton Γ(Spec (.of k), ⊥) Γ(F, ⊥)
      exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  have h1 : Module.finrank k (sections F) ≤ Module.finrank k (sections E) :=
    LinearMap.finrank_le_finrank_of_injective hi
  rw [HilbertDataPoint.dimension_eq, HilbertDataPoint.dimension_eq, if_neg h0, if_neg]
  omega

/-- A Higgs sheaf on a point is semistable if it is coherent and not zero. -/
theorem isSemistable {E : (Spec (.of k)).HiggsSheaf (data k)}
    (hE : SheafOfModules.IsFinitePresentation (R := (Spec (.of k)).ringCatSheaf) E.sheaf)
    (h : 0 < Module.finrank k (sections E.sheaf)) : E.IsSemistable :=
  have := HilbertDataPoint.finite_sections E.sheaf
  ⟨hE, isPure E.sheaf, by rwa [genericRank_eq, Nat.cast_pos], fun F _ _ _ => by
    rw [bundleSlope_eq, bundleSlope_eq]⟩

/-- A Higgs sheaf on a point is stable if it is a line. -/
theorem isStable {E : (Spec (.of k)).HiggsSheaf (data k)}
    (hE : SheafOfModules.IsFinitePresentation (R := (Spec (.of k)).ringCatSheaf) E.sheaf)
    (h : Module.finrank k (sections E.sheaf) = 1) : E.IsStable := by
  refine ⟨isSemistable hE (h ▸ one_pos), fun F _ _ h0 h1 => ?_⟩
  rw [genericRank_eq, Nat.cast_pos] at h0
  rw [genericRank_eq, genericRank_eq, h, Nat.cast_lt] at h1
  omega

end ComplementaryLemmas.DolbeaultPoint
