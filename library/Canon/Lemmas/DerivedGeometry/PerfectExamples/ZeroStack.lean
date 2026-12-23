import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ZeroLocus
import Canon.Lemmas.InfinityCat.CoherentNerveZero
import Canon.Lemmas.InfinityCat.ContractibleFibres

/-!
# Quasi-coherent sheaves on the empty stack

An algebra in which one is a boundary has only null-homotopic maps of modules, so its modules
form a contractible infinity-category.  All algebras of the points of the zero locus are of this
kind, so its quasi-coherent sheaves form a contractible infinity-category.

## Main results

* `DerivedGeometry.trivialFibrations_toUnit_moduleCategory`: modules over such an algebra.
* `DerivedGeometry.trivialFibrations_toUnit_qcoh_zeroLocus`: sheaves on the zero locus.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- When one is a boundary every map of modules is homotopic to zero. -/
theorem homClass_eq_of_one_eq_d {y : R.1.obj.carrier} (hy : y ∈ R.1.obj.deg 1)
    (hd : R.1.obj.d y = 1) {M N : DGModule R.1.obj} (f g : M ⟶ N) :
    DGModule.homClass (DGModule.homCycleOfHom f) =
      DGModule.homClass (DGModule.homCycleOfHom g) := by
  suffices h : ∀ f : M ⟶ N, DGModule.homClass (DGModule.homCycleOfHom f) = 0 from
    (h f).trans (h g).symm
  intro f
  let h : M.carrier →+ N.carrier :=
    (DistribSMul.toAddMonoidHom N.carrier y).comp f.toLinearMap.toAddMonoidHom
  refine (DGModule.homClass_eq_zero_iff _).2 ⟨h, ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩,
    ?_⟩
  · show y • f.toLinearMap x ∈ N.deg (m + (0 + 1))
    rw [show m + (0 + 1) = 1 + m by ring]
    exact N.smul_mem hy (f.map_mem hx)
  · show y • f.toLinearMap (a • x) =
        ((((0 : ℤ) + 1) * e).negOnePow : ℤ) • (a • y • f.toLinearMap x)
    rw [map_smul, smul_smul, smul_smul, zero_add, ← smul_assoc]
    exact congrArg (· • f.toLinearMap x) (R.1.property hy ha)
  · ext x
    show N.d (y • f.toLinearMap x) - (((0 : ℤ) + 1).negOnePow : ℤ) •
        (y • f.toLinearMap (M.d x)) =
      f.toLinearMap x
    rw [N.d_smul _ hy, hd, one_smul, f.map_d]
    simp

/-- A module without generators is a zero vertex. -/
theorem isZeroVertex_vertexOf_of_isEmpty [Quasicategory (SimplicialNerve (semifreeModules R).Obj)]
    (Z : SemifreeModule R.1.obj) [IsEmpty Z.basis] :
    IsZeroVertex (SimplicialNerve (semifreeModules R).Obj)
      (CoherentNerve.vertexOf (Z : (semifreeModules R).Obj)) :=
  CoherentNerve.isZeroVertex_of_unique
    (fun _ d => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective
        ((DGModule.levelMod Z d).hom_ext fun i => isEmptyElim (α := Z.basis) i) })
    (fun T d => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective
        ((DGModule.levelMod (T : SemifreeModule R.1.obj) d).hom_ext fun _ =>
          Finsupp.ext fun i => isEmptyElim (α := Z.basis) i) })
    _ rfl

variable [Algebra ℚ k]

/-- When one is a boundary the modules form a contractible infinity-category. -/
theorem trivialFibrations_toUnit_moduleCategory {y : R.1.obj.carrier} (hy : y ∈ R.1.obj.deg 1)
    (hd : R.1.obj.d y = 1) : trivialFibrations (toUnit (moduleCategory R)) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    quasicategory_of_iso (moduleNerveIso R).symm
  let Z : SemifreeModule R.1.obj := SemifreeModule.free _ fun e : PEmpty.{u + 1} => e.elim
  have : IsEmpty Z.basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have hz : IsStronglyInitial (moduleObject R Z) := by
    refine isStronglyInitial_of_isHomInitial ?_
    rw [← toModuleCategory_vertexOf]
    exact isHomInitial_map_of_iso (moduleNerveIso R) (isZeroVertex_vertexOf_of_isEmpty Z).1
  refine trivialFibrations_toUnit_of_forall_isStronglyInitial (moduleObject R Z) fun x => ?_
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  have heq : ∀ {P Q : SemifreeModule R.1.obj} (f g : P.toDGModule ⟶ Q.toDGModule),
      moduleClass f = moduleClass g :=
    fun f g => homMk_chainMapEdge_eq_iff.2 (homClass_eq_of_one_eq_d hy hd f g)
  have : IsIso (moduleClass (R := R) (0 : Z.toDGModule ⟶ M.toDGModule)) :=
    ⟨moduleClass 0,
      (moduleClass_comp _ _).trans ((heq _ (𝟙 _)).trans homMk_chainMapEdge_id),
      (moduleClass_comp _ _).trans ((heq _ (𝟙 _)).trans homMk_chainMapEdge_id)⟩
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ this
  exact hz.of_invStruct I

/-- An algebra with zero components has one as a boundary. -/
theorem exists_d_eq_one (h : Subsingleton ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ (algebraVertex R))).obj (0 : Fin 1))) :
    ∃ y ∈ R.1.obj.deg 1, R.1.obj.d y = 1 := by
  have h₁ : Subsingleton ((tensorForms R.1).obj (op ⦋0⦌)).zeroHomology :=
    (CommAlgCat.algEquivOfIso (simplexPiZeroIso (algebraVertex R) 0)).toEquiv.subsingleton
  have := (zeroHomologyPointEquiv R.1).symm.toEquiv.subsingleton
  have h₂ := CommDGAlgCat.toZeroHomology_eq_iff.1
    (Subsingleton.elim (CommDGAlgCat.toZeroHomology R.1 1) (CommDGAlgCat.toZeroHomology R.1 0))
  rw [sub_zero] at h₂
  obtain ⟨y, hy, hd⟩ := h₂
  exact ⟨y, hy, hd⟩

variable (k)

/-- The quasi-coherent sheaves on the zero locus form a contractible infinity-category. -/
theorem trivialFibrations_toUnit_qcoh_zeroLocus :
    trivialFibrations (toUnit
      (Prestack.QCoh
        (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k) : SSet.{u + 1})) := by
  let Y : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨Ψ, -⟩ := Prestack.exists_qcohIso hM Y
  let P : (DGAlgebra k) _⦋0⦌ → Prop := fun s =>
    Subsingleton ((animatedAlgebras.piZeroChain ((toAnimated k).app _ s)).obj (0 : Fin 1))
  have hproj : trivialFibrations (coCartesianSectionsProj (moduleOneProj k)
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ Prestack.dgPoints.algebra Y)) := by
    refine hq.trivialFibrations_sectionsProj_of_contractible (P := P)
      (fun e h => subsingleton_piZero_of_edge (e.map (toAnimated k)) h) (fun s hs => ?_) _
      fun v => ?_
    · obtain ⟨S, rfl⟩ := CoherentNerve.exists_eq_vertexOf s
      obtain ⟨y, hy, hd⟩ := exists_d_eq_one (R := S) hs
      have := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (moduleFibreIso _).hom _
        (MorphismProperty.rlp_of_isIso _ _) (trivialFibrations_toUnit_moduleCategory hy hd)
      rwa [CartesianMonoidalCategory.comp_toUnit] at this
    · obtain ⟨⟨⟨a, b⟩, hab⟩, w⟩ := v
      show Subsingleton ((animatedAlgebras.piZeroChain ((toAnimated k).app _ b)).obj (0 : Fin 1))
      rw [← show Y.proj.app _ a = (toAnimated k).app _ b from hab]
      exact vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 a.2
  have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
    ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have h := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp Ψ.inv _
    (MorphismProperty.rlp_of_isIso _ _)
    (MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _ hproj
      (MorphismProperty.rlp_of_isIso _ (toUnit (Δ[0] : SSet.{u + 1}))))
  rwa [CartesianMonoidalCategory.comp_toUnit, CartesianMonoidalCategory.comp_toUnit] at h

end DerivedGeometry
