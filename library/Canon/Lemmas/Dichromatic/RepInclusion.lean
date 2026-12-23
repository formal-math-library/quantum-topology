/-
The inclusion of Rep G in Z(Vec_G) as the objects of degree 1.
-/
import Canon.Lemmas.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.GroupTheoretical.RepLagrangian

/-!
# The representations of a finite group as a subcategory of the double

The objects of degree `1` of `Z(Vec_G)` are closed under retracts, their braiding exchanges
basis vectors and their twist is the identity; the equivalence with `Rep G` gives an inclusion
in the sense of `Dichromatic.IsUnitDegreeInclusion`.

## Main results

* `Dichromatic.doubleTwist_app_eq_id_of_centerDegreeOne`.
* `Dichromatic.exists_isUnitDegreeInclusion`.
-/

open CategoryTheory MonoidalCategory Limits
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter groupCohomology

noncomputable section

namespace Dichromatic

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]

/-- On a simple object of degree `1` the twist is the identity: the trace of its braiding is its
dimension. -/
theorem doubleTwist_app_eq_id_of_simple {Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    [Simple Z] (hZ : centerDegreeOne k (1 : mulCocycles₃ G kˣ) Z) :
    (doubleTwist k G).hom.app Z = 𝟙 Z := by
  classical
  obtain ⟨hfus, hrib⟩ := (isModular_doubleTwist k G).1
  have hend := IsLocallyFinite.bijective_algebraMap_end k Z
  have hunit := hfus.unit_end
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend ((doubleTwist k G).inv.app Z)
  have hsq : (β_ Z Z).hom ≫ (β_ Z Z).hom = 𝟙 (Z ⊗ Z) := by
    apply DrinfeldCenter.hom_ext
    apply VecG.hom_ext
    rintro ⟨i, y⟩ ⟨i', y'⟩
    refine (mat_monodromy_degreeOne hZ Z i i' y y').trans ?_
    rw [hZ y, centerNormMat_one hZ]
    refine Eq.trans ?_ (mat_id_apply ((forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (Z ⊗ Z))
      (i, y) (i', y')).symm
    by_cases hy : y = y'
    · subst hy
      refine (if_pos rfl).trans ((Matrix.one_apply).trans ?_)
      by_cases h1 : i = i'
      · subst h1
        exact (if_pos rfl).trans (if_pos rfl).symm
      · exact (if_neg h1).trans (if_neg fun h => h1 (congrArg Prod.fst h)).symm
    · exact (if_neg hy).trans (if_neg fun h => hy (congrArg Prod.snd h)).symm
  have hinv : (β_ Z Z).inv = (β_ Z Z).hom := by
    rw [← Category.comp_id (β_ Z Z).inv, ← hsq, Iso.inv_hom_id_assoc]
  have htr : (mat ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map (β_ Z Z).hom)).trace =
      (Fintype.card (centerι Z) : k) := by
    refine (Fintype.sum_prod_type _).trans ?_
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
      mat_braiding_degreeOne hZ hZ i y i y).trans ?_
    refine (Finset.sum_congr rfl fun i _ =>
      show (∑ y : centerι Z, if y = i then (if i = y then (1 : k) else 0) else 0) = 1 from
        (Finset.sum_eq_single i (fun y _ hy => if_neg hy)
          fun h => absurd (Finset.mem_univ _) h).trans ((if_pos rfl).trans (if_pos rfl))).trans ?_
    exact (Finset.sum_const _).trans (nsmul_one _)
  have key := congrArg (endScalar k) (hrib.ribbonTrace_braiding_inv_self Z)
  rw [hinv, ← hc, doubleTwist, ribbonTrace_pivotalTwist_drinfeldCenter, ← doubleTwist,
    ribbonTrace_smul, endScalar_smul hunit, endScalar_id k
      (id_ne_zero_of_bijective_algebraMap hunit), mul_one, htr, endScalar_smul hunit] at key
  have hdim : endScalar k (ribbonTrace (doubleTwist k G) (𝟙 Z)) =
      (Fintype.card (centerι Z) : k) := ribbonScalarDim_doubleTwist Z
  rw [hdim] at key
  have hne : (Fintype.card (centerι Z) : k) ≠ 0 := Nat.cast_ne_zero.2 fun h0 =>
    id_nonzero Z (DrinfeldCenter.hom_ext (VecG.hom_ext fun i =>
      (Fintype.card_eq_zero_iff.1 h0).elim i))
  have hc1 : c = 1 := mul_right_cancel₀ hne (by rw [one_mul]; exact key.symm)
  rw [hc1, one_smul] at hc
  have h1 := (doubleTwist k G).hom_inv_id_app Z
  rw [← hc] at h1
  exact (Category.comp_id _).symm.trans h1

omit [CharZero k] [IsAlgClosed k] in
/-- The objects of degree `1` are closed under retracts. -/
theorem centerDegreeOne_of_retract {X Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    (r : Retract X Y) (h : centerDegreeOne k (1 : mulCocycles₃ G kˣ) Y) :
    centerDegreeOne k (1 : mulCocycles₃ G kˣ) X := by
  rw [← centralizer_centerDegreeOne] at h ⊢
  exact centralizer_of_retract r h

/-- The twist of the double is the identity on the objects of degree `1`. -/
theorem doubleTwist_app_eq_id_of_centerDegreeOne
    {Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    (hZ : centerDegreeOne k (1 : mulCocycles₃ G kˣ) Z) :
    (doubleTwist k G).hom.app Z = 𝟙 Z := by
  have := (isModular_doubleTwist k G).1.1
  obtain ⟨P⟩ := nonempty_decomposition_out k Z
  have hj : ∀ j, (doubleTwist k G).hom.app Z ≫ P.π j = P.π j := fun j => by
    have hdeg : centerDegreeOne k (1 : mulCocycles₃ G kˣ) (P.idx j).out :=
      centerDegreeOne_of_retract ⟨P.ι j, P.π j, P.ι_π j⟩ hZ
    refine ((doubleTwist k G).hom.naturality (P.π j)).symm.trans ?_
    rw [Functor.id_map, doubleTwist_app_eq_id_of_simple hdeg]
    exact Category.comp_id _
  refine ((Category.comp_id _).symm.trans
    (congrArg ((doubleTwist k G).hom.app Z ≫ ·) P.total.symm)).trans
    (((Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)).trans P.total)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hj j))

/-- A linear braided equivalence of the objects of degree `1` with `Rep G` gives an inclusion. -/
theorem exists_isUnitDegreeInclusion_of_equivalence
    (E : (centerDegreeOne k (1 : mulCocycles₃ G kˣ)).FullSubcategory ≌ FDRep k G)
    [E.functor.Braided] [E.functor.Additive] [E.functor.Linear k] :
    ∃ (F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (_ : F.Monoidal),
      IsUnitDegreeInclusion F := by
  let _ : E.inverse.Braided := inverseBraided E
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := Equivalence.inverseLinear k E
  let P := centerDegreeOne k (1 : mulCocycles₃ G kˣ)
  refine ⟨E.inverse ⋙ P.ι, inferInstance,
    { finite := inferInstance
      isModular := isModular_doubleTwist k G
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      map_braiding := fun X Y => Functor.LaxBraided.braided X Y
      twist_obj := fun X =>
        doubleTwist_app_eq_id_of_centerDegreeOne (E.inverse.obj X).property
      essImage_iff_supported := fun Z => ?_ }⟩
  rw [forall_hom_eq_zero_iff_centerDegreeOne]
  exact ⟨fun ⟨X, ⟨e⟩⟩ => centerDegreeOne_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩
    (E.inverse.obj X).property,
    fun hZ => ⟨E.functor.obj ⟨Z, hZ⟩, ⟨P.ι.mapIso (E.unitIso.app ⟨Z, hZ⟩).symm⟩⟩⟩

variable (k G) in
/-- `Rep G` is included in the double as the objects of degree `1`. -/
theorem exists_isUnitDegreeInclusion :
    ∃ (F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (_ : F.Monoidal),
      IsUnitDegreeInclusion F :=
  @exists_isUnitDegreeInclusion_of_equivalence k _ _ _ G _ _
    (centerRepFunctor (MulEquiv.refl G)).asEquivalence
    (inferInstanceAs (centerRepFunctor _).Braided) (inferInstanceAs (centerRepFunctor _).Additive)
    (inferInstanceAs ((centerRepFunctor _).Linear k))

end Dichromatic
