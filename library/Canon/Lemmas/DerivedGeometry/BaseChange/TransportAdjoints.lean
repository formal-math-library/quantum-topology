import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleTransport
import Canon.Lemmas.DerivedGeometry.StableSheaves.BaseChange
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Restriction of scalars is cocontinuous

Base change along a map of semifree algebras over a field of characteristic zero carries the
shifts of the algebra to shifts of the algebra, which are compact and detect invertible edges.  So
its right adjoint preserves small colimits, and so does the right adjoint of every transport of
the family of modules over semifree algebras.

## Main results

* `DerivedGeometry.SemifreeModule.baseChange_shift_unit`: base change of the shifted algebra.
* `DerivedGeometry.exists_adjunction_transport_moduleOne`: the cocontinuous right adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open scoped Cardinal

noncomputable section

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The base change of a shift of the algebra is the shift of the new algebra. -/
theorem SemifreeModule.baseChange_shift_unit {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (n : ℤ) :
    ((SemifreeModule.unit A).shift n).baseChange φ = (SemifreeModule.unit B).shift n := by
  have h : ∀ C : DGAlgCat.{u} k, (SemifreeModule.unit C).shiftDifferential n = fun _ => 0 :=
    fun C => funext fun i => by
      show ((n.negOnePow : ℤ)) • (SemifreeModule.unit C).suspend n 0 = 0
      rw [map_zero, smul_zero]
  unfold SemifreeModule.shift SemifreeModule.baseChange
  simp only [h, Finsupp.mapRange_zero]
  rfl

/-- **Every transport of modules along an edge of semifree algebras has a right adjoint that
preserves small colimits.** -/
theorem exists_adjunction_transport_moduleOne {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t)
    (hs : Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}))
    (ht : Quasicategory (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1})) :
    ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩) (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
      IsAssociatedFunctor (moduleOneProj k) f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
        ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K G.hom := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := Edge.ext hφ
  obtain ⟨F, F₁, G₁, hF, hF₁, hR, hS, ⟨adj⟩⟩ := exists_adjunction_baseChange R S φ
  obtain ⟨F₂, hF₂, hE⟩ := exists_isAssociatedFunctor_fibre_one
    (isCoCartesianFibration_moduleFamilyProj k) (algebraEdge φ) hF hF₁
  let eR := moduleFibreIso (algebraVertex R)
  let eS := moduleFibreIso (algebraVertex S)
  -- base change keeps the shifts of the algebra compact
  have hFS : ∀ n : ℤ, SSet.IsCardinalCompact.{u} ℵ₀
      (F₁.app _ (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := fun n => by
    let P := (SemifreeModule.unit R.1.obj).shift n
    obtain ⟨i⟩ := nonempty_hoObj_iso_transport (φ := φ) rfl hF₂ (fibreObject P)
    obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hE (fibreObject P)
    rw [fibreModule_fibreObject, SemifreeModule.baseChange_shift_unit] at i
    have hx : (eR.hom ≫ F₁ ≫ eS.inv).app _ (fibreObject P) =
        eS.inv.app _ (F₁.app _ (moduleObject R P)) := by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, fibreObject, Iso.inv_hom_id_app_apply]
    have c : SSet.IsCardinalCompact.{u} ℵ₀
        ((eR.hom ≫ F₁ ≫ eS.inv).app _ (fibreObject P)) :=
      isCardinalCompact_of_retract ⟨(j ≪≫ i).hom, (j ≪≫ i).inv, (j ≪≫ i).hom_inv_id⟩
        ((StableSheaves.isCardinalCompact_shift_unit S n).app_of_iso eS.symm)
    rw [hx] at c
    have c' := c.app_of_iso eS
    rwa [Iso.inv_hom_id_app_apply] at c'
  obtain ⟨hRc, hRs, -⟩ := (exists_isPresentable_moduleCategory R).choose_spec
  obtain ⟨hSc, hSs, -⟩ := (exists_isPresentable_moduleCategory S).choose_spec
  have hG₁ : SSet.PreservesSmallColimits.{u} G₁ :=
    adj.preservesSmallColimits_of_detectsInvertible
      (StableSheaves.isStableCategory_moduleCategory R)
      (StableSheaves.isStableCategory_moduleCategory S) hRc hSc hRs hSs
      (S := Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
      (by rintro _ ⟨n, rfl⟩; exact StableSheaves.isCardinalCompact_shift_unit R n)
      (by rintro _ ⟨n, rfl⟩; exact hFS n) (detectsInvertible_unitShifts R)
      (Set.range fun n : ℤ => moduleObject S ((SemifreeModule.unit S.1.obj).shift n))
      (by rintro _ ⟨n, rfl⟩; exact StableSheaves.isCardinalCompact_shift_unit S n)
      (detectsInvertible_unitShifts S)
  -- transport along the isomorphisms with the fibres
  have heR : InfinityCat.IsEquivalence eR.hom := isEquivalence_of_isIso _
  have heS : InfinityCat.IsEquivalence eS.hom := isEquivalence_of_isIso _
  obtain ⟨G, hadj, hG⟩ := exists_rightAdjoint_square
    (C := (⟨_, hs⟩ : SSet.QCat.{u + 1})) (D := (⟨_, ht⟩ : SSet.QCat.{u + 1}))
    (C' := (⟨_, hR⟩ : SSet.QCat.{u + 1})) (D' := (⟨_, hS⟩ : SSet.QCat.{u + 1}))
    (ObjectProperty.homMk F₂) adj (ΦC := ObjectProperty.homMk eR.hom)
    (ΦD := ObjectProperty.homMk eS.hom) heR heS (by
      have h := hE.symm.comp_right eS.hom
      simp only [Category.assoc] at h
      exact h)
  refine ⟨ObjectProperty.homMk F₂, G, hF₂, hadj, fun K hK => ?_⟩
  have hG' := hG.comp_right eR.inv
  simp only [Category.assoc] at hG'
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := G) (g := ObjectProperty.homMk (eS.hom ≫ G₁ ≫ eR.inv)) hG'
  exact TwoCells.preservesColimitsOfShape_of_iso j.symm
    (hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory (algebraVertex R) hK)
    (((preservesSmallColimits_iff _).1 hG₁ K hK).iso_comp_iso eS eR.symm)

end DerivedGeometry
