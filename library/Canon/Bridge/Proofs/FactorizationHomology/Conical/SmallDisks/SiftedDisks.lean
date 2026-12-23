/-
The disks over a B-manifold have small sifted final parts.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.SmallDisks.Sifted
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DisksSifted
import Canon.Bridge.Proofs.FactorizationHomology.Conical.ModelDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer

/-!
# The disks over a B-manifold have small sifted final parts

Over a `B`-manifold every disk space has a `B`-structure, so the families over `⟨1⟩` underlying
disks over it are the disk spaces over its singular manifold, which are sifted.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.isSmallSiftedShape_disksOver`
-/

open CategoryTheory Simplicial Opposite InfinityCat Topology
open SSet.coneSlice (point)
open SSet.overVertex (fullSlice)
open HomologyTheories (objectVertex)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A `B`-manifold is a disk exactly when its singular manifold is a disk space. -/
theorem mem_diskFamilies_iff_isDiskSpace
    (u : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    u.1 ∈ diskFamilies B P ↔ SnglrInfty.IsDiskSpace (memberObj u) := by
  rw [mem_diskFamilies_underlying_iff]
  constructor
  · rintro ⟨N, hN, hs⟩
    have key : ∀ Z : ConicallySmoothStratifiedSpace, N.space = Z →
        ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of Z),
          (∀ i, (U i).toSpace.IsBasic) ∧
            Pairwise (fun i j => Disjoint (Set.range (f i).1) (Set.range (f j).1)) ∧
              ⋃ i, Set.range (f i).1 = Set.univ := by
      rintro _ rfl
      exact hN
    exact key _ hs
  · exact fun h => underDisk_of_cover (v := u) rfl h

variable [∀ X Y : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace X Y)]
  [IsManifoldProperty P] [SSet.Quasicategory snglrNerve]
  [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})]

omit [∀ X Y : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace X Y)]
  [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})] in
/-- The families over `⟨1⟩` underlying disks, over the family of a `B`-manifold, are those of
disk spaces. -/
theorem baseDiskSlice_eq_fullSlice (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    baseDiskSlice B P ((fibreBase (forgetOn B P) 1).app _ M) =
      fullSlice _ fun v => SnglrInfty.IsDiskSpace
        (point ((fibreMark ≫ snglrMarkedNerve.member).app _ v)) := by
  let p := fibreBase (forgetOn B P) 1
  refine congrArg (SSet.fullSubcomplex_o _) (funext fun w => propext ⟨?_, fun h => ?_⟩)
  · rintro ⟨u, hu, hd⟩
    rw [← hu]
    exact (mem_diskFamilies_iff_isDiskSpace u).1 hd
  · let T := SSet.overVertex.mapTo p M
    have hT := SSet.trivialFibrations_mapTo
      (fibreBase_isRightFibration _ (forgetOn_isRightFibration B P)) M
      (⊥ : (Δ[0] : SSet.{1}).Subcomplex).ι (inferInstance : Mono _)
    have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{1}).Subcomplex).ι T
        (SSet.yonedaEquiv.symm w) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    let u := SSet.yonedaEquiv sq.lift
    have hu : p.app _ ((SSet.overVertex.forget M).app _ u) =
        (SSet.overVertex.forget _).app _ w := by
      have hw : T.app _ u = w := (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg _ sq.fac_right).trans (Equiv.apply_symm_apply _ _))
      rw [← hw]
      exact (ConcreteCategory.congr_hom
        (congr_app (SSet.overVertex.mapTo_forget p M) _) u).symm
    refine ⟨_, hu, (mem_diskFamilies_iff_isDiskSpace _).2 ?_⟩
    exact (congrArg (fun v => SnglrInfty.IsDiskSpace
      (point ((fibreMark ≫ snglrMarkedNerve.member).app _ v))) hu).mpr h

/-- **The disks over a `B`-manifold have small sifted final parts**, if the spaces of embeddings
are Kan complexes. -/
theorem isSmallSiftedShape_disksOver (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    InfinityCat.Rectification.IsSmallSiftedShape (memberDiskSlice M : SSet.{1}) := by
  refine isSmallSiftedShape_memberDiskSlice (forgetOn_isRightFibration B P) M ?_
  rw [baseDiskSlice_eq_fullSlice]
  have hq := SSet.RightFibrationCover.trivialFibrations_partAlong
    (fibreMark ≫ snglrMarkedNerve.member) (x := (fibreBase (forgetOn B P) 1).app _ M)
    (underlyingMember_eq_objectVertex M) (fun z => SnglrInfty.IsDiskSpace (point z))
    fibreMember_isRightFibration
  obtain ⟨s, -, hsr, -⟩ := SSet.exists_rightAnodyne_section hq
  exact (SnglrInfty.isSifted_diskSpaces (memberObj M)).of_rightAnodyne hsr

end BManifold

end
