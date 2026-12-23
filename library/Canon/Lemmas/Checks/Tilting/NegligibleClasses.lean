/-
The classes of the tilting modules whose highest weights lie outside the Weyl alcove.
-/
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# Highest weights outside the alcove

In the category of a quantum group at a complex root of unity the indecomposable tilting modules
with a highest weight in the Weyl alcove become the simple objects, and all others vanish.

* `Checks.NegligibleClasses.isZero_functor_obj`: an indecomposable tilting module whose highest
  weight is not in the alcove has the class zero.
* `Checks.NegligibleClasses.hasHighestWeight_iff_isZero`: for a dominant weight outside the alcove
  the objects with this highest weight are the zero objects; a weight that is not dominant has none.
-/

open CategoryTheory Limits QuantumGroup Tilting

namespace Checks.NegligibleClasses

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ) {x : I → ℤ}

/-- The quantum trace vanishes on the endomorphisms of an indecomposable tilting module whose
highest weight is not in the alcove. -/
theorem quantumTrace_eq_zero (hC : C.IsSimple) (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)))
    (hx : x ∉ C.alcove (orderOf (ζ ^ 2)))
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)))
    [P.IsMonoidal] (hP : P = isTilting C ζ) (T : P.FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) (f : T ⟶ T) :
    Hopf.quantumTraceB T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) ℂ ζ C.twoRho) f.hom.1 =
      0 := by
  subst hP
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have h := (((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0
    (isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hT) T hT).2 hx).2 f).2
  rw [RestrictedUq.rightTrace_eq_smul] at h
  exact TensorCat.smul_id_injective ℂ
    (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ (isTilting C ζ))
    (h.trans (zero_smul ℂ _).symm)

/-- **An indecomposable tilting module whose highest weight is not in the alcove vanishes** in the
category of the quantum group. -/
theorem isZero_functor_obj (hC : C.IsSimple) (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)))
    (hx : x ∉ C.alcove (orderOf (ζ ^ 2))) (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    IsZero ((quantumGroupCategory.functor C ζ).obj T) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).2
    ((quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C ζ hC.1 _).2 fun g => ?_)
  exact quantumTrace_eq_zero C ζ hC h0 hx _
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC.1) T hT _

/-- **The objects whose highest weight lies outside the alcove** are the zero objects, for a
dominant weight; a weight that is not dominant is the highest weight of no object. -/
theorem hasHighestWeight_iff_isZero (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) (hx : x ∉ C.alcove (orderOf (ζ ^ 2)))
    (S : quantumGroupCategory C ζ) :
    quantumGroupCategory.HasHighestWeight C ζ x S ↔ C.IsDominant x ∧ IsZero S := by
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hZ,
      (isZero_functor_obj C ζ hC h0 hx Z.as hZ).of_iso e⟩
  · rintro ⟨hd, hS⟩
    obtain ⟨M, hM⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1 hd
    let T : (quantumGroupCategory.tilting C ζ).FullSubcategory := ⟨M, fun _ _ hle => hle _ hM.1⟩
    exact ⟨(quantumGroupCategory.functor C ζ).obj T, hM,
      ⟨hS.iso (isZero_functor_obj C ζ hC h0 hx T hM)⟩⟩

end Checks.NegligibleClasses
