import Canon.AlgebraicTopology.Localization.Homology
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts

universe w w'

open CategoryTheory Limits HomotopicalAlgebra AlgebraicTopology TopPair
open TopCat.modelCategoryQuillen

namespace LocalizationHomologySanity

/-- The map from the empty space to the point. -/
def emptyToPoint : TopCat.of PEmpty.{1} ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩

/-- The map out of an empty space. -/
def fromEmpty (B Z : TopCat.{0}) [IsEmpty B] : B ⟶ Z :=
  TopCat.ofHom ⟨isEmptyElim, by
    have : DiscreteTopology B := Subsingleton.discreteTopology
    exact continuous_of_discreteTopology⟩

/-- The zero pretheory: every (relative) group is `0`, all boundaries zero. -/
noncomputable def zeroTheory : HomologyPretheory.{0} AddCommGrpCat.{0} (ComplexShape.down ℤ) where
  Hₚ _ := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  H _ := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  iso _ := Iso.refl _
  δ _ _ := 0
  shape_δ _ _ _ := rfl

/-- Relative groups of `freeTheory`: `ℤ[X]` for a pair `(X, A)` in negative degrees, else `0`. -/
noncomputable def freeRel : ℤ → (TopPair.{0} ⥤ AddCommGrpCat.{0})
  | Int.ofNat _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)
  | Int.negSucc _ => proj₁ ⋙ forget TopCat ⋙ AddCommGrpCat.free

/-- The pretheory `E_n(X) = ℤ[X]` (free on the points of `X`) for `n < 0`, `E_n = 0` for
`n ≥ 0`, all boundaries zero. -/
noncomputable def freeTheory : HomologyPretheory.{0} AddCommGrpCat.{0} (ComplexShape.down ℤ) where
  Hₚ := freeRel
  H n := incl ⋙ freeRel n
  iso _ := Iso.refl _
  δ _ _ := 0
  shape_δ _ _ _ := rfl

/-- `X ↦ PLift (Nonempty X)`. -/
def nonemptyFunctor : TopCat.{0} ⥤ Type where
  obj X := PLift (Nonempty X)
  map f := TypeCat.ofHom fun h => ⟨h.down.map fun x => f x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isZero_sigmaConst_empty (R : Type) [CommRing R] :
    IsZero (∐ fun _ : PEmpty.{1} => ModuleCat.of R R) :=
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (PEmpty.{1} → R))).of_iso
    ((biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _)

theorem nonempty_of_weakEquivalences {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : weakEquivalences TopCat.{0} f) (hY : Nonempty Y) : Nonempty X := by
  unfold weakEquivalences TopCat.modelCategoryQuillen.instWeakEquivalences at hf
  dsimp only at hf
  unfold TopCat.quillenWeakEquivalencesOf MorphismProperty.inverseImage
    DeltaGenerated.weakHomotopyEquivalences at hf
  obtain ⟨y⟩ := hY
  obtain ⟨z, -⟩ := hf.1.2 (ZerothHomotopy.mk y)
  obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective z
  exact ⟨x⟩

theorem nonemptyFunctor_inverts : (weakEquivalences TopCat.{0}).IsInvertedBy nonemptyFunctor :=
  fun _ _ f hf => (isIso_iff_bijective _).2
    ⟨fun a b _ => Subsingleton.elim (α := PLift (Nonempty ↑_)) a b,
      fun b => ⟨(⟨nonempty_of_weakEquivalences f hf (b : PLift (Nonempty ↑_)).down⟩ :
        PLift (Nonempty ↑_)), Subsingleton.elim (α := PLift (Nonempty ↑_)) _ _⟩⟩

theorem isEmpty_hom_empty {D : Type w} [Category.{w'} D] (γ : TopCat.{0} ⥤ D)
    [γ.IsLocalization (weakEquivalences TopCat.{0})] (Y : TopCat.{0}) (hY : Nonempty Y) :
    IsEmpty (γ.obj Y ⟶ γ.obj (TopCat.of PEmpty.{1})) := by
  refine ⟨fun g => ?_⟩
  let e := Localization.fac nonemptyFunctor nonemptyFunctor_inverts γ
  have hx : PLift (Nonempty ↑(TopCat.of PEmpty.{1})) := (e.inv.app Y ≫
    (Localization.lift nonemptyFunctor nonemptyFunctor_inverts γ).map g ≫
      e.hom.app (TopCat.of PEmpty.{1})) (show PLift (Nonempty ↑Y) from ⟨hY⟩)
  obtain ⟨⟨x⟩⟩ := hx
  exact PEmpty.elim x

theorem isFibrant_empty : IsFibrant (TopCat.of PEmpty.{1}) := by
  rw [isFibrant_iff, fibration_iff]
  exact fun _ g _ _ => isEmptyElim (g fun _ => 0)

theorem nonempty_of_isIso_freeTheory {X Y : TopCat.{0}} (ξ : X ⟶ Y)
    (h : IsIso ((freeTheory.H (Int.negSucc 0)).map ξ)) (hY : Nonempty Y) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  obtain ⟨y⟩ := hY
  let ψ : (freeTheory.H (Int.negSucc 0)).obj Y ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun _ => (1 : ℤ))
  have hZ : IsZero ((freeTheory.H (Int.negSucc 0)).obj X) :=
    AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (FreeAbelianGroup X))
  have hψ : ψ = 0 := (cancel_epi ((freeTheory.H (Int.negSucc 0)).map ξ)).1 (hZ.eq_of_src _ _)
  have h1 : (FreeAbelianGroup.lift fun _ : ↑Y => (1 : ℤ)) (FreeAbelianGroup.of y) = 0 :=
    congrArg (fun g => g.hom (FreeAbelianGroup.of y)) hψ
  rw [FreeAbelianGroup.lift_apply_of] at h1
  exact one_ne_zero h1

theorem isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{0} 0) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨v, hv⟩⟩ := (x : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1))
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hv
  simp only [Finset.univ_eq_empty, Real.norm_eq_abs, sq_abs, Finset.sum_empty, Real.sqrt_zero,
    zero_ne_one] at hv

theorem cofibrations_diskBoundaryInclusion (n : ℕ) :
    cofibrations TopCat.{0} (TopCat.diskBoundaryInclusion.{0} n) := by
  unfold cofibrations TopCat.modelCategoryQuillen.instCofibrations
  dsimp only
  unfold cellRetracts
  apply MorphismProperty.le_retracts
  unfold IsRelativeCellComplex
  have hc : Nonempty (AttachCells.{0} (fun m => TopCat.diskBoundaryInclusion.{0} m)
      (TopCat.diskBoundaryInclusion n)) := by
    rw [nonempty_attachCells_iff]
    exact MorphismProperty.le_pushouts _ _
      (MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk n))
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ toTransfiniteCompositionOfShape :=
        (MorphismProperty.TransfiniteCompositionOfShape.ofMem (W := ⊤)
          (TopCat.diskBoundaryInclusion n) trivial).toTransfiniteCompositionOfShape
       attachCells := fun j hj => Classical.choice (by
        fin_cases j
        · exact hc
        · exact (hj fun b _ => Fin.le_last b).elim) }⟩⟩

/-- Agreement: for `𝒜` all abelian groups, an `𝒜`-cohomology isomorphism is exactly a
`ℤ`-cohomology isomorphism (Definition 3.3.10(ii) with `R = ℤ`). -/
theorem isACohomologyIso_univ_iff {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.IsACohomologyIso (fun _ _ => True) f ↔ TopCat.IsCohomologyIso (ULift.{0} ℤ) f :=
  ⟨fun h M n => h M trivial n, fun h M _ n => h M n⟩

/-- Degenerate case: for the empty class `𝒜 = ∅` every map is an `𝒜`-cohomology isomorphism. -/
theorem isACohomologyIso_empty_class {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.IsACohomologyIso (fun _ _ => False) f :=
  fun _ h => h.elim

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If `ℤ ∈ 𝒜`, the map `∅ → ⋆` is not an `𝒜`-cohomology isomorphism:
`H⁰(⋆; ℤ) = ℤ`, `H⁰(∅; ℤ) = 0`. -/
theorem not_isACohomologyIso_emptyToPoint (A : ∀ (M : Type) [CommGroup M], Prop)
    (hA : A (Multiplicative (ULift.{0} ℤ))) : ¬ TopCat.IsACohomologyIso A emptyToPoint := by
  intro h
  let R := ULift.{0} ℤ
  let C := (singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let Y := (linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let K : TopCat.{0} → HomologicalComplex (ModuleCat.{0} R) (ComplexShape.down ℕ).symm :=
    fun X => (Y.mapHomologicalComplex _).obj
      ((HomologicalComplex.opFunctor _ _).obj (Opposite.op (C.obj X)))
  have hZ : IsZero ((C.obj (TopCat.of PEmpty.{1})).X 0) :=
    (isZero_sigmaConst_empty R).of_iso ((HomologicalComplex.eval _ _ 0).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} R)
        (ModuleCat.of R R) (TopCat.of PEmpty.{1})))
  have hKX : IsZero ((K (TopCat.of PEmpty.{1})).X 0) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun a b => hZ.eq_of_src a b⟩
  have hA' : IsZero ((K (TopCat.of PEmpty.{1})).homology 0) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hKX
  have hB : IsZero ((K (TopCat.of PUnit.{1})).homology 0) :=
    hA'.of_iso (@asIso _ _ _ _ _ (h (ModuleCat.of R R) hA 0))
  let e1 := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} R)
    (ModuleCat.of R R) (TopCat.of PUnit.{1})
  have hC : (C.obj (TopCat.of PUnit.{1})).d 1 0 = 0 := by
    have hc := e1.inv.comm 1 0
    have hAC : (ChainComplex.alternatingConst.obj
        (∐ fun _ : ↑(TopCat.of PUnit.{1}) => ModuleCat.of R R)).d 1 0 = 0 := by
      simp only [ChainComplex.alternatingConst_obj, HomologicalComplex.alternatingConst_X,
        HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, zero_add, ↓reduceIte,
        Nat.not_even_one]
    rw [hAC, Limits.zero_comp] at hc
    have hc' : (C.obj (TopCat.of PUnit.{1})).d 1 0 =
        e1.hom.f 1 ≫ e1.inv.f 1 ≫ (C.obj (TopCat.of PUnit.{1})).d 1 0 := by
      rw [← Category.assoc, ← HomologicalComplex.comp_f, e1.hom_inv_id, HomologicalComplex.id_f,
        Category.id_comp]
    rw [hc', hc, Limits.comp_zero]
  have hd : (K (TopCat.of PUnit.{1})).d 0 1 = 0 := by
    change Y.map ((C.obj (TopCat.of PUnit.{1})).d 1 0).op = 0
    rw [hC]
    simp only [op_zero, Functor.map_zero]
  let Kp := K (TopCat.of PUnit.{1})
  have eH : Kp.homology 0 ≅ Kp.X 0 :=
    (Kp.isoHomologyπ _ 0 rfl (Kp.shape _ _ fun hr => by
      simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel, Nat.add_eq_zero_iff, one_ne_zero,
        and_false] at hr)).symm ≪≫
      Kp.iCyclesIso 0 1 ((ComplexShape.down ℕ).symm.next_eq' (by
        simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel, zero_add])) hd
  have hX : IsZero (Kp.X 0) := hB.of_iso eH.symm
  have hsub : Subsingleton ((C.obj (TopCat.of PUnit.{1})).X 0 ⟶ ModuleCat.of R R) :=
    ModuleCat.subsingleton_of_isZero hX
  let e10 := (HomologicalComplex.eval _ _ 0).mapIso e1
  have key := hsub.elim (e10.hom ≫ Sigma.desc fun _ => 𝟙 (ModuleCat.of R R))
    (e10.hom ≫ Sigma.desc fun _ => 0)
  have key2 := congrArg (fun φ => Sigma.ι (fun _ : ↑(TopCat.of PUnit.{1}) => ModuleCat.of R R)
    PUnit.unit ≫ e10.inv ≫ φ) key
  simp only [Iso.inv_hom_id_assoc, Sigma.ι_desc] at key2
  have := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R R => φ.hom (1 : R)) key2
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply,
    one_ne_zero] at this

/-- Degenerate case: for the zero pretheory every map is an `E`-equivalence. -/
theorem equivalences_zeroTheory {X Y : TopCat.{0}} (f : X ⟶ Y) : zeroTheory.equivalences f :=
  fun _ => by
    change IsIso (𝟙 (AddCommGrpCat.of PUnit))
    infer_instance

/-- `∅ → ⋆` is not a `freeTheory`-equivalence: in degree `-1` it is `0 = ℤ[∅] → ℤ[⋆] = ℤ`.
The degree is negative, so a definition reading `E_*` as graded by `n ≥ 0` gets this wrong. -/
theorem not_equivalences_emptyToPoint_freeTheory : ¬ freeTheory.equivalences emptyToPoint := by
  intro h
  obtain ⟨x⟩ := nonempty_of_isIso_freeTheory emptyToPoint (h (Int.negSucc 0)) ⟨PUnit.unit⟩
  exact PEmpty.elim x

section Local

variable {D : Type w} [Category.{w'} D] (γ : TopCat.{0} ⥤ D)
  [γ.IsLocalization (weakEquivalences TopCat.{0})]

/-- Test (non-instance): for the zero pretheory, `∅` is not `E`-local: `∅ → ⋆` is an
`E`-equivalence, `[⋆, ∅]` is empty and `[∅, ∅]` is not. -/
theorem not_isLocalSpace_empty_zeroTheory :
    ¬ zeroTheory.IsLocalSpace γ (TopCat.of PEmpty.{1}) := by
  rintro ⟨-, h⟩
  obtain ⟨g, -⟩ := (h emptyToPoint (equivalences_zeroTheory _)).2 (𝟙 _)
  exact (isEmpty_hom_empty γ (TopCat.of PUnit.{1}) ⟨PUnit.unit⟩).false g

/-- Instance: for `freeTheory`, `∅` is `E`-local: an `E`-equivalence is bijective on points in
degree `-1`, so `X` and `Y` are both empty (then `ξ` is an isomorphism) or both nonempty (then
`[Y, ∅]` and `[X, ∅]` are both empty). -/
theorem isLocalSpace_empty_freeTheory : freeTheory.IsLocalSpace γ (TopCat.of PEmpty.{1}) := by
  refine ⟨isFibrant_empty, fun X Y ξ hξ => ?_⟩
  by_cases hY : Nonempty Y
  · have := isEmpty_hom_empty γ Y hY
    have := isEmpty_hom_empty γ X (nonempty_of_isIso_freeTheory ξ (hξ (Int.negSucc 0)) hY)
    exact ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  · rw [not_nonempty_iff] at hY
    have : IsEmpty X := ⟨fun x => hY.false (ξ x)⟩
    have : IsIso ξ := ⟨fromEmpty Y X, by ext x; exact isEmptyElim x, by ext y; exact isEmptyElim y⟩
    exact ⟨fun a b hab => (cancel_epi (γ.map ξ)).1 hab,
      fun b => ⟨inv (γ.map ξ) ≫ b, by simp only [IsIso.hom_inv_id_assoc]⟩⟩

/-- Non-instance: for the zero pretheory, `𝟙 ∅` is an `E`-equivalence but not a localization at
`E`, since `∅` is not `E`-local. -/
theorem not_isLocalizationMap_id_empty_zeroTheory :
    ¬ zeroTheory.IsLocalizationMap γ (𝟙 (TopCat.of PEmpty.{1})) :=
  fun h => not_isLocalSpace_empty_zeroTheory γ h.2

/-- Instance: for `freeTheory`, `𝟙 ∅` is a localization of `∅` at `E`. -/
theorem isLocalizationMap_id_empty_freeTheory :
    freeTheory.IsLocalizationMap γ (𝟙 (TopCat.of PEmpty.{1})) :=
  ⟨fun n => by rw [CategoryTheory.Functor.map_id]; infer_instance, isLocalSpace_empty_freeTheory γ⟩

end Local

/-- Test (non-instance): for the zero pretheory, `S⁻¹ = ∂𝔻⁰ → 𝔻⁰` is not an `E`-fibration: it is
an `E`-acyclic q-cofibration without a lift against itself (`∂𝔻⁰ = ∅`, `𝔻⁰ = ⋆`). -/
theorem not_fibrations_diskBoundaryInclusion_zeroTheory :
    ¬ zeroTheory.fibrations (TopCat.diskBoundaryInclusion.{0} 0) := by
  intro h
  have := h (TopCat.diskBoundaryInclusion.{0} 0)
    (⟨equivalences_zeroTheory _, cofibrations_diskBoundaryInclusion 0⟩ : _ ∧ _)
  have sq : CommSq (𝟙 _) (TopCat.diskBoundaryInclusion.{0} 0)
      (TopCat.diskBoundaryInclusion.{0} 0) (𝟙 _) :=
    ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  exact isEmpty_diskBoundary_zero.false (sq.lift (show ↑(TopCat.disk.{0} 0) from
    ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩))

/-- Instance: for `freeTheory`, `∂𝔻⁰ → 𝔻⁰` is an `E`-fibration: a lifting problem against an
`E`-equivalence `i : A → B` has `A = ∅` (it maps to `∂𝔻⁰ = ∅`), hence `B = ∅`. -/
theorem fibrations_diskBoundaryInclusion_freeTheory :
    freeTheory.fibrations (TopCat.diskBoundaryInclusion.{0} 0) := by
  intro A B i hi
  obtain ⟨hi, -⟩ := hi
  refine ⟨fun {f _} _ => ?_⟩
  have hA : IsEmpty A := ⟨fun a => isEmpty_diskBoundary_zero.false (f a)⟩
  have : IsEmpty B := by
    rw [← not_nonempty_iff]
    intro hB
    obtain ⟨a⟩ := nonempty_of_isIso_freeTheory i (hi (Int.negSucc 0)) hB
    exact hA.false a
  exact ⟨⟨{ l := fromEmpty B _
            fac_left := by ext a; exact isEmptyElim a
            fac_right := by ext b; exact isEmptyElim b }⟩⟩

end LocalizationHomologySanity
