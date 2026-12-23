import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.ConnectiveTensor
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.PerfectStacks.HomotopyCriterion
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor

/-!
# Line bundles in the monoidal homotopy category

A sheaf is a line bundle exactly when it is connective and its class has a connective inverse in
the symmetric monoidal homotopy category of sheaves.  Tensor products of connective sheaves are
connective, so tensor products of line bundles are line bundles.

See more: Lurie, *Higher algebra*, Section 7.2.1.

## Main results

* `DerivedGeometry.Prestack.exists_homotopyClass_iso`: every class is that of a sheaf;
* `DerivedGeometry.Prestack.isTensorOf_nil_iff`, `DerivedGeometry.Prestack.hasUnitTensor_iff`:
  units and inverses in the homotopy category;
* `DerivedGeometry.Prestack.isConnectiveSheaf_of_iso_tensor`: tensor products of connective
  sheaves are connective;
* `DerivedGeometry.Prestack.isLineBundle_iff`, `DerivedGeometry.Prestack.IsLineBundle.of_iso_tensor`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace DerivedGeometry.Prestack

open PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj Y))

/-- Every class is that of a sheaf. -/
theorem exists_homotopyClass_iso (A : HomotopyQCoh Y hY) :
    ∃ x, Nonempty (homotopyClass hY x ≅ A) := by
  have := isEquivalence_underlyingToColours (C := qcohTensorCategory Y hY)
  let F := underlyingToColours (qcohTensorCategory Y hY)
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (F.objPreimage A)
  exact ⟨x, ⟨eqToIso (congrArg F.obj hx) ≪≫ F.objObjPreimageIso A⟩⟩

/-- Sheaves with isomorphic classes are isomorphic in the homotopy category. -/
theorem nonempty_hoObj_iso_iff {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    Nonempty (hoObj x ≅ hoObj y) ↔ Nonempty (homotopyClass hY x ≅ homotopyClass hY y) := by
  have := isEquivalence_underlyingToColours (C := qcohTensorCategory Y hY)
  let F := underlyingToColours (qcohTensorCategory Y hY)
  exact ⟨fun ⟨i⟩ => ⟨F.mapIso i⟩, fun ⟨i⟩ => ⟨F.preimageIso i⟩⟩

/-- A sheaf is a tensor product of no sheaf exactly when its class is the unit. -/
theorem isTensorOf_nil_iff {t : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsTensorOf (qcohProj Y) ![] t.1 ↔ Nonempty (homotopyClass hY t ≅ 𝟙_ _) := by
  let C := qcohTensorCategory Y hY
  refine ⟨fun h => nonempty_iso_unit_of_isTensorOf (C := C) h (underlyingColour (C := C) t).2,
    fun ⟨i⟩ => ?_⟩
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨e, he, hce, h0⟩ := id (isUnitVertex_structureSheaf Y)
  have hu : IsTensorOf (qcohProj Y) ![] (structureSheaf Y).1 :=
    ⟨(QCohTensor Y : SSet.{u + 1}).δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h0, hce, he⟩
  obtain ⟨j⟩ := nonempty_iso_unit_of_isTensorOf (C := C) (t := (structureSheaf Y).1) hu
    (underlyingColour (C := C) (structureSheaf Y)).2
  exact isTensorOf_of_iso (C := C) hu ((underlyingToColours C).preimageIso (j ≪≫ i.symm))

/-- The product of two sheaves is a unit exactly when that of their classes is. -/
theorem hasUnitTensor_iff {M N : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    HasUnitTensor Y M N ↔ Nonempty (homotopyClass hY M ⊗ homotopyClass hY N ≅ 𝟙_ _) := by
  let C := qcohTensorCategory Y hY
  refine ⟨fun ⟨o, h, h₀⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨_, -, e, he, hpe⟩ := id h₀
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
    obtain ⟨a₂⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := N) h ht
    obtain ⟨a₀⟩ := nonempty_iso_unit_of_isTensorOf (C := C) h₀ ht
    exact ⟨a₂.symm ≪≫ a₀⟩
  · obtain ⟨t, ⟨j⟩⟩ := exists_homotopyClass_iso hY (𝟙_ _)
    exact ⟨t.1, (isTensorOf_pair_iff (C := C)).2 ⟨j ≪≫ i.symm⟩, (isTensorOf_nil_iff hY).2 ⟨j⟩⟩

/-- **A tensor product of connective sheaves is connective.** -/
theorem isConnectiveSheaf_of_iso_tensor {L M T : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsConnectiveSheaf Y L) (hM : IsConnectiveSheaf Y M)
    (i : homotopyClass hY T ≅ homotopyClass hY L ⊗ homotopyClass hY M) :
    IsConnectiveSheaf Y T := by
  have := quasicategory_dgAlgebra k
  intro y
  suffices key : ∀ (w : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod w)
      (_ : IsSymMonFunctor (qcohProj Y) (modProj w) F),
      (∀ x ∈ ({L, M} : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌)), ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((F ≫ (Mod w).ι).app _ x.1)).obj a).toDGModule.HomologyVanishes i) →
      ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((F ≫ (Mod w).ι).app _ T.1)).obj a).toDGModule.HomologyVanishes i by
    refine key _ (evaluation Y y)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y y) fun x hx => ?_
    rcases hx with rfl | rfl
    exacts [hL y, hM y]
  intro w F hF hconn
  obtain ⟨R, rfl⟩ : ∃ R, w = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let C := qcohTensorCategory Y hY
  let D := modTensorCategory R
  let E := colourMap (C := C) (D := D) hF
  let LD := underlyingToColours D
  have hval : ∀ x, ∃ P : SemifreeModule R.1.obj,
      tupleOf ((F ≫ (Mod (algebraVertex R)).ι).app _ x.1) = oneTuple R P ∧
        Nonempty (E.obj (homotopyClass hY x) ≅ moduleColour R P) := by
    intro x
    let z := (InfinityCat.underlyingMap F hF.1).app _ x
    have hz : moduleObject R (moduleOf R z) = z := by
      rw [← toModuleCategory_vertexOf]
      exact (congrArg ((moduleNerveIso R).hom.app _)
        (eq_vertexOf_semifreeModules R _).symm).trans (Iso.inv_hom_id_app_apply _ _ _)
    exact ⟨moduleOf R z, tupleOf_moduleCategoryIncl R z,
      ⟨((underlyingColoursIso (C := C) (D := D) hF).app
        (Truncated.HomotopyCategory.mk x)).symm ≪≫
          eqToIso ((congrArg (fun z => LD.obj (Truncated.HomotopyCategory.mk z)) hz.symm).trans
            (colour_moduleObject _))⟩⟩
  obtain ⟨P, hPt, ⟨eP⟩⟩ := hval T
  obtain ⟨P₁, h₁, ⟨e₁⟩⟩ := hval L
  obtain ⟨P₂, h₂, ⟨e₂⟩⟩ := hval M
  have hv : ∀ {Q : SemifreeModule R.1.obj} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌},
      x ∈ ({L, M} : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌)) →
      tupleOf ((F ≫ (Mod (algebraVertex R)).ι).app _ x.1) = oneTuple R Q →
      ∀ m < 0, Q.toDGModule.HomologyVanishes m := by
    intro Q x hx h m hm
    have h' := hconn x hx
    rw [h] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1) m hm
  rw [hPt]
  intro a m hm
  exact homologyVanishes_of_iso_tensor (hv (Set.mem_insert _ _) h₁)
    (hv (Set.mem_insert_of_mem _ rfl) h₂)
    (eP.symm ≪≫ E.mapIso i ≪≫ (Functor.Monoidal.μIso E _ _).symm ≪≫ tensorIso e₁ e₂) hm

/-- **A sheaf is a line bundle exactly when it is connective and its class has a connective
inverse.** -/
theorem isLineBundle_iff {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsLineBundle Y L ↔ IsConnectiveSheaf Y L ∧ ∃ L', IsConnectiveSheaf Y L' ∧
      Nonempty (homotopyClass hY L ⊗ homotopyClass hY L' ≅ 𝟙_ _) :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => hasUnitTensor_iff hY

/-- **A tensor product of line bundles is a line bundle.** -/
theorem IsLineBundle.of_iso_tensor {L M T : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Y L) (hM : IsLineBundle Y M)
    (i : homotopyClass hY T ≅ homotopyClass hY L ⊗ homotopyClass hY M) : IsLineBundle Y T := by
  obtain ⟨hLc, L', hL'c, ⟨a⟩⟩ := (isLineBundle_iff hY).1 hL
  obtain ⟨hMc, M', hM'c, ⟨b⟩⟩ := (isLineBundle_iff hY).1 hM
  obtain ⟨T', ⟨j⟩⟩ := exists_homotopyClass_iso hY (homotopyClass hY L' ⊗ homotopyClass hY M')
  exact (isLineBundle_iff hY).2 ⟨isConnectiveSheaf_of_iso_tensor hY hLc hMc i, T',
    isConnectiveSheaf_of_iso_tensor hY hL'c hM'c j,
    ⟨tensorIso i j ≪≫ ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, by simp, by simp⟩ ≪≫
      tensorIso a b ≪≫ λ_ _⟩⟩

end DerivedGeometry.Prestack

end
