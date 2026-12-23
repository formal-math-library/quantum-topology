import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.Lemmas.ComplementaryLemmas.ConicalSupport.LocalObjects
import Canon.Lemmas.ComplementaryLemmas.IndCoh.ContinuousExact
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Vect
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Sheaves on a point and their singular supports

On the spectrum of a field `k` of characteristic zero the quasi-coherent and the ind-coherent
sheaves are the complexes of `k`-vector spaces.  The point is smooth, so zero is its only
codirection, and the singular support of a complex is the point or empty.

## Main definitions and results

* `ComplementaryLemmas.SheavesOnPoint.sheaves`, `ComplementaryLemmas.SheavesOnPoint.support`.
* `ComplementaryLemmas.SheavesOnPoint.range_tensor_le`: tensor products keep the singular support.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.SheavesOnPoint

variable (k : Type u) [Field k] [Algebra ℚ k]

/-- Complexes of `k`-vector spaces. -/
abbrev complexes : SSet.{u + 1} := moduleCategory (groundSemifree k)

/-- The complexes form a stable infinity-category. -/
theorem isStableCategory_complexes : IsStableCategory (complexes k) :=
  FurtherNotions.PerfectModules.isStableCategory_moduleCategory _

/-- **The complex `k` is not zero.** -/
theorem not_isZeroVertex_unitObject :
    ¬ IsZeroVertex (complexes k) (unitObject (groundSemifree k)) := by
  intro h
  have := (isStableCategory_complexes k).quasicategory
  let Z : (semifreeModules (groundSemifree k)).Obj :=
    SemifreeModule.free (groundAlgebra k).obj (PEmpty.elim : PEmpty.{u + 1} → ℤ)
  have : IsEmpty (SemifreeModule.basis Z) := inferInstanceAs (IsEmpty PEmpty)
  have hZ : IsZeroVertex (complexes k) (moduleObject (groundSemifree k) Z) :=
    toModuleCategory_vertexOf (R := groundSemifree k) Z ▸
      isZeroVertex_app_iso (moduleNerveIso (groundSemifree k))
        (FurtherNotions.PerfectModules.isZeroVertex_of_isEmpty Z _ rfl)
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex hZ h
  have h' : (moduleOf _ (moduleObject (groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj
      fun _ : PUnit.{u + 1} => 0))).toDGModule.HomologyVanishes 0 :=
    homologyVanishes_of_hoIso e ((moduleOf_moduleObject Z).symm ▸
      (homologyVanishes_free_iff _ 0).2 fun i => i.elim)
  rw [moduleOf_moduleObject] at h'
  exact (homologyVanishes_free_iff _ 0).1 h' PUnit.unit rfl

/-- The hypothesis `P` of a construction `P → α`. -/
abbrev Hypothesis {P : Prop} {α : Sort*} (_ : P → α) : Prop := P

/-- The hypothesis of `moduleMonoidalData` for the complexes: the chosen associativity and unit
homotopies of their tensor product obey the pentagon and triangle rules. -/
abbrev IsCoherentTensor : Prop :=
  Hypothesis (α := SSet.MonoidalData (complexes k)) fun h => by
    first
    | exact @moduleMonoidalData (groundSemifree k) h
    | exact @moduleMonoidalData _ (groundSemifree k) h
    | exact @moduleMonoidalData _ _ (groundSemifree k) h
    | exact @moduleMonoidalData _ _ _ (groundSemifree k) h

/-- The sheaves on a point: quasi-coherent and ind-coherent sheaves are complexes, and the perfect
and the coherent ones are the compact complexes. -/
def sheaves [IsCoherentTensor k] : SheafCategories.{u} (Discrete PUnit.{1}) (complexes k)
    (moduleMonoidalData (groundSemifree k)) :=
  have hC := isStableCategory_complexes k
  have hid : IsContinuousExact.{u} (𝟙 (complexes k)) :=
    isContinuousExact_of_preservesSmallColimits hC hC fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc
  { qc _ := moduleDGCat _
    pullback _ := 𝟙 _
    pullback_id _ := rfl
    pullback_comp _ _ := (Category.id_comp _).symm
    indCoh _ := moduleDGCat _
    shriek _ := 𝟙 _
    shriek_id _ := rfl
    shriek_comp _ _ := (Category.id_comp _).symm
    isPerf F := IsCompactObject.{u} F
    isPerf_congr e :=
      have := hC.quasicategory
      ⟨isCardinalCompact_of_retract (D := complexes k) ⟨e.inv, e.hom, e.inv_hom_id⟩,
        isCardinalCompact_of_retract (D := complexes k) ⟨e.hom, e.inv, e.hom_inv_id⟩⟩
    isCoh F := IsCompactObject.{u} F
    isCoh_iff _ := Iff.rfl
    isCompactlyGenerated _ := isCompactlyGenerated_moduleCategory _
    psi _ := 𝟙 _
    xi _ := 𝟙 _
    adj _ := Bicategory.Adjunction.id _
    isIso_unit _ := inferInstanceAs (IsIso (λ_ _).inv)
    continuousExact_psi _ := hid
    continuousExact_xi _ := hid
    isCoh_xi h := h }

/-- The singularities of a point: zero is the only codirection. -/
def spaces : SingularitySpaces.{u + 1} (Discrete PUnit.{1}) where
  k := AlgebraicClosure (ULift.{u + 1} k)
  points := (Functor.const _).obj PUnit
  codirections := (Functor.const _).obj (ModuleCat.of _ PUnit)
  topology _ := ⊤
  isClosed_zeroSection _ := (congrArg (@IsClosed _ ⊤) (Set.eq_univ_of_forall fun _ => rfl)).mpr
    (@isClosed_univ _ ⊤)
  continuous_dilation _ _ := continuous_top

instance (X : Discrete PUnit.{1}) : Subsingleton ((spaces k).Sing X) :=
  ⟨fun (⟨_, _⟩ : Σ _ : PUnit.{u + 2}, PUnit.{u + 2}) ⟨_, _⟩ => rfl⟩

variable [IsCoherentTensor k]

/-- The singular supports on a point: that of a nonzero complex is the point. -/
def support : (sheaves k).SingularSupport :=
  let hC := isStableCategory_complexes k
  have (X : Discrete PUnit.{1}) (_ : (spaces k).Sing X) :
      (⊤ : ObjectProperty (SatakeTheory.StableHomotopy hC)).IsStableUnderShift ℤ :=
    ⟨fun _ => ⟨fun _ _ => trivial⟩⟩
  { spaces := spaces k
    support _ := .ofLocalObjects (hC := hC) (fun _ => ⊤) fun _ h =>
      (FurtherTheory.isZeroVertex_iff_isZero hC).2 ((Limits.IsZero.iff_id_eq_zero
        (C := SatakeTheory.StableHomotopy hC) _).2 (h ⟨PUnit.unit, 0⟩ (𝟙 _) trivial))
    supp_shriek_subset _ _ := fun p hp => subset_closure ⟨p, hp, rfl, rfl⟩
    supp_xi_le _ := fun _ _ => rfl
    exists_xi_of_supp_le F _ := ⟨F, ⟨Iso.refl _⟩⟩ }

instance (X : (Discrete PUnit.{1})ᵒᵖ) : Subsingleton ((support k).sing X) :=
  inferInstanceAs (Subsingleton ((spaces k).Sing X.unop))

/-- **Tensor products keep the singular support.** -/
theorem range_tensor_le {X : (Discrete PUnit.{1})ᵒᵖ} (Y : Set ((support k).sing X)) :
    Subcomplex.range (complexes k ◁ ((support k).indCohWithSupport Y).ι ≫
      moduleTensor (groundSemifree k)) ≤ (support k).indCohWithSupport Y := by
  rintro n _ ⟨⟨x, y⟩, rfl⟩ f
  have hC := isStableCategory_complexes k
  have := hC.quasicategory
  let T : complexes k ⊗ complexes k ⟶ complexes k := moduleTensor _
  let x' : (complexes k) _⦋0⦌ := (complexes k).map f.op x
  let y' : (complexes k) _⦋0⦌ := (complexes k).map f.op y.1
  have e : (complexes k).map f.op (T.app n (x, y.1)) = (lift (SSet.const x') (𝟙 _) ≫ T).app _ y' :=
    Eq.trans (b := T.app _ (x', y')) (congrArg (fun g => g (x, y.1)) (T.naturality f.op)).symm
      (congrArg (T.app _) (Prod.ext (SSet.const_app_vertex x' y').symm rfl))
  change (support k).singSupp (X := X) ((complexes k).map f.op (T.app n (x, y.1))) ⊆ Y
  rw [e]
  obtain hy | ⟨p, hp⟩ := ((support k).singSupp (X := X) y').eq_empty_or_nonempty
  · refine (((support k).singSupp_eq_empty_iff _).2 ?_).trans_subset (Set.empty_subset Y)
    exact isZeroVertex_app_of_preservesSmallColimits
      ((preservesColimitsInEachVariable_moduleTensor _).2 x') hC.exists_zero
        (((support k).singSupp_eq_empty_iff _).1 hy)
  · exact fun q _ => Subsingleton.elim p q ▸ y.2 f hp

end ComplementaryLemmas.SheavesOnPoint
