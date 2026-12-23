import Canon.CobordismLow.Structured.Proofs.Assembly.CellularBase
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Over

/-!
# Exhaustion inside a class given at points

Trimming deforms every family into tame ones and keeps a class given at points.  Over a CW
complex the values of a tame family lie over a finite subcomplex, so the bordisms with classes
satisfying a condition and lying over finite subcomplexes include locally in all those satisfying
it, and the comparison is local as soon as it is over every finite subcomplex.

## Main results

* `CobordismProgram.isWeakEquivalence_homOfLE_of_tame`: exhaustion inside a class closed under
  trimming.
* `CobordismProgram.isLocal_classWholeMap_of_cellUnion`: from the finite subcomplexes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismProgram

variable {n : ℕ}

section Tame

variable {D : FieldType n} {V S : Local.Sub (fieldBord D)}

/-- **Exhaustion by tame families.** A part of a class closed under trimming which is itself
closed under trimming and contains the tame members includes in the class by a weak equivalence at
every index. -/
theorem isWeakEquivalence_homOfLE_of_tame (hVS : V ≤ S) (hS : Tower.IsTrimClosed S)
    (hV : Tower.IsTrimClosed V)
    (htame : ∀ {d : Local.Index n} {l : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj l},
      S.Mem x → (Tower.tameSub D).Mem x → V.Mem x)
    (d : Local.Index n) : HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hVS).app d) := by
  let A := V.set d
  let B := S.set d
  let i : (A : SSet.{0}) ⟶ (B : SSet.{0}) := (Local.Sub.homOfLE hVS).app d
  let r : (B : SSet.{0}) ⟶ (A : SSet.{0}) :=
    Subfunctor.lift (B.ι ≫ SSet.ι₁ ≫ Tower.trimHomotopy d) (by
      rintro l - ⟨z, rfl⟩
      exact htame (hS _ z.2) (Tower.ι₁_trimHomotopy_mem d l z.1))
  let H : (A : SSet.{0}) ⊗ Δ[1] ⟶ (A : SSet.{0}) :=
    Subfunctor.lift (A.ι ▷ _ ≫ Tower.trimHomotopy d) (by
      rintro l - ⟨z, rfl⟩
      exact hV _ z.1.2)
  let K : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    Subfunctor.lift (B.ι ▷ _ ≫ Tower.trimHomotopy d) (by
      rintro l - ⟨z, rfl⟩
      exact hS _ z.1.2)
  have hi : i ≫ B.ι = A.ι := rfl
  have hr : r ≫ A.ι = B.ι ≫ SSet.ι₁ ≫ Tower.trimHomotopy d := Subfunctor.lift_ι _ _
  have hH : H ≫ A.ι = A.ι ▷ _ ≫ Tower.trimHomotopy d := Subfunctor.lift_ι _ _
  have hK : K ≫ B.ι = B.ι ▷ _ ≫ Tower.trimHomotopy d := Subfunctor.lift_ι _ _
  refine isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := i ≫ r)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono A.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, Tower.ι₀_trimHomotopy]
      simp
    · rw [← cancel_mono A.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hr)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi))).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r ≫ i)
      { h := K
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono B.ι, Category.assoc, hK, SSet.ι₀_comp_assoc, Tower.ι₀_trimHomotopy]
      simp
    · rw [← cancel_mono B.ι, Category.assoc, hK, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hi)).trans hr).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end Tame

attribute [local instance] labelledModObj labelledIsModHom

variable {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] {π : C(P, X)}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
  {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))

/-- **From the finite subcomplexes.** The comparison for the whole class is local when it is local
over every finite subcomplex. -/
theorem isLocal_classWholeMap_of_cellUnion
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    (hloc : ∀ S : Finset (Σ m, cell (univ : Set X) m), IsClosedCells S →
      Local.IsLocal (classOverMap hπ hR hF hC (cellUnion S))) :
    Local.IsLocal (classWholeMap hR hF hC) := by
  classical
  let _ : SemilatticeInf {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} :=
    Subtype.semilatticeInf fun {_ _} hS hT => hS.inter hT
  have : Nonempty {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} :=
    ⟨⟨∅, fun _ he => absurd he (Finset.notMem_empty _)⟩⟩
  have hle : Local.Sub.iUnion
      (fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} ↦
        classesOverSub hπ hC (cellUnion S.1)) ≤ Tower.pointSub hC := fun _ _ _ ⟨_, hS⟩ ↦ hS.1
  refine isLocal_classWholeMap_of_family hπ hR hF hC h
    (fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} => cellUnion S.1)
    (fun S T hST => cellUnion_mono hST) (fun S T => (cellUnion_inter S.1 T.1).symm.subset)
    (fun S T => ?_) (fun K hK => ?_) (fun S => hloc S.1 S.2) hle ?_
  · obtain ⟨W, hW, hsub⟩ := exists_isClosedCells_superset (S.1 ∪ T.1)
    exact ⟨⟨W, hW⟩, (cellUnion_mono Finset.subset_union_left).trans hsub,
      (cellUnion_mono Finset.subset_union_right).trans hsub⟩
  · obtain ⟨S, hS, hKS⟩ := exists_isClosedCells_of_isCompact hK (Set.subset_univ K)
    exact ⟨⟨S, hS⟩, hKS⟩
  · have hS : Tower.IsTrimClosed (Tower.pointSub hC) :=
      Tower.isTrimClosed_of_isHereditary (Tower.isHereditary_pointSub hC 0)
    refine Local.isLocal_of_levelwise fun d ↦ isWeakEquivalence_homOfLE_of_tame hle hS
      (fun {d l} r {x} hx ↦ ?_) (fun {d l x} hx htame ↦ ?_) d
    · obtain ⟨S, hxS⟩ := hx
      refine ⟨S, hS r hxS.1, fun p ↦ ?_⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      exact hxS.2 ⟨p.1, mem_iUnion.2 ⟨β, (Tower.mem_trim_part_iff.1 hβ).2⟩⟩
    · obtain ⟨S, hS, hxS⟩ :=
        Tower.IsTame.exists_cellUnion_value htame (classBase (labelBase L π) (labelBase_smul hπ))
      exact ⟨⟨S, hS⟩, hx, hxS⟩

end CobordismProgram
