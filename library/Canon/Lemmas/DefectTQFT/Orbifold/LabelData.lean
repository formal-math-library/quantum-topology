/-
Defect data for given labels.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereDual

/-!
# Defect data for given labels

Every tuple of labels is compatible with some defect data: with those that put around each stratum
the sphere transverse to it in the duals decorated with the tuple.

## Main definitions

* `DefectTQFT.plainData L a`: data with the labels `L` and plain spheres.
* `DefectTQFT.OrbifoldLabels.transverseData`: data with the transverse spheres.

## Main results

* `DefectTQFT.exists_defectData_hasLowerSpheres`: the compatible data.
-/

noncomputable section

namespace DefectTQFT

universe u

open StratifiedComplex

variable {n : ℕ}

/-- Plain spheres are spheres of the plain data. -/
theorem isDefectSphere_joinSphere (i : Fin n) (o : ℤˣ) :
    IsDefectSphere (DefectData.closed.{u} n).adjacency (i := i) (joinSphere (L := bulkLabels.{u} n)
      (i + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1))) := by
  have hrfl {c : ℕ} {P Q : StratifiedComplex (bulkLabels.{u} n) c} (h : P = Q) : Equivalent P Q :=
    h ▸ equivalence_equivalent.refl _
  refine ⟨fun v hv => ?_, o, hrfl (underlying_eq_self _)⟩
  have hk : ((Fin.last n : Fin (n + 1)) : ℕ) + 1 = i + (n - i + 1) := by
    have := i.isLt
    rw [Fin.val_last]
    omega
  have e := link_joinSphere (L := bulkLabels.{u} n) (x := ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩) (o := o)
    (S := empty (bulkLabels.{u} n) (n + 1)) hk
  rw [← e] at hv ⊢
  exact FurtherTheory.PointDefects.isModelledAt_link (D := DefectData.closed.{u} n)
    ⟨_, o, label_joinSphere_last hk, i.isLt.le, .inl ⟨rfl, fun h => absurd h i.isLt.ne', hrfl e⟩⟩ hv

/-- The defect data with labels `L` in which the sphere around each stratum is plain, with the
label `a`. -/
def plainData (L : Fin (n + 1) → Type u) (a : L (Fin.last n)) : DefectData.{u} n where
  Label := L
  adjacency i _ ε := Class.mk (joinSphere (i + 1) ⟨Fin.last n, a⟩ ε (empty L (n + 1)))
  adjacency_neg _ _ := congrArg Class.mk (reverse_joinSphere _ _ 1 _).symm
  exists_isDefectSphere i _ ε :=
    ⟨_, congrArg Class.mk (joinSphere_mapLabel (fun j (y : bulkLabels.{u} n j) => y.2 ▸ a) _ _ _ _),
      (isDefectSphere_joinSphere i ε).mapLabel _
        fun _ y => isEmptyElim (α := bulkLabels.{u} n (Fin.castSucc _)) y⟩

namespace OrbifoldLabels

variable {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The class of the sphere transverse to the strata of index `i` in the duals decorated with `A`,
and of its reverse for the negative sign. -/
def transverseSphere (i : Fin n) (ε : ℤˣ) : Class D.Label (i + 1) :=
  Class.mk (if ε = 1 then A.lowerSphere (n + 1 - i) i else (A.lowerSphere (n + 1 - i) i).reverse)

/-- The defect data with the labels of `D` in which the sphere around each stratum is the one
transverse to it in the duals decorated with `A`. -/
def transverseData : DefectData.{u} n where
  Label := D.Label
  adjacency i _ ε := A.transverseSphere i ε
  adjacency_neg i _ := by
    rw [transverseSphere, transverseSphere, if_neg (by decide), if_pos rfl]
    rfl
  exists_isDefectSphere i _ ε := by
    have hi := i.isLt
    have h : IsDefectSphere (fun i _ ε => A.transverseSphere i ε) (A.lowerSphere (n + 1 - i) i) :=
      ⟨fun v hv => A.isModelledAt_lowerSphere (fun j hj => by
        rw [transverseSphere, if_pos rfl, Nat.add_sub_add_right]) (by omega) (by omega) hv,
        A.exists_equivalent_underlying_lowerSphere (by omega) (by omega)⟩
    refine ⟨_, rfl, ?_⟩
    split_ifs
    exacts [h, h.reverse]

/-- The data of the transverse spheres put these spheres around the labels. -/
theorem hasLowerSpheres_transverseData :
    (mk (D := A.transverseData) A.label A.pos A.neg).HasLowerSpheres where
  adjacency_label j h := by
    refine (congrArg Class.mk (if_pos rfl)).trans ?_
    rw [Nat.add_sub_add_right]
    rfl
  adjacency_pos h := congrArg Class.mk (if_pos rfl)
  adjacency_neg h := congrArg Class.mk (if_neg (by decide))

end OrbifoldLabels

/-- **Every tuple of labels is compatible with some defect data**: there are data with the given
labels that put around each label of the tuple the sphere transverse to its stratum in a dual. -/
theorem exists_defectData_hasLowerSpheres {m : ℕ} (L : Fin (m + 1 + 1) → Type u)
    (label : ∀ j : Fin (m + 1), L j.succ) (pos neg : L 0) :
    ∃ (D : DefectData.{u} (m + 1)) (h : D.Label = L),
      (OrbifoldLabels.mk (D := D) (fun j => h ▸ label j) (h ▸ pos) (h ▸ neg)).HasLowerSpheres :=
  let A : OrbifoldLabels (plainData L (label (Fin.last m))) := .mk label pos neg
  ⟨A.transverseData, rfl, A.hasLowerSpheres_transverseData⟩

end DefectTQFT

end
