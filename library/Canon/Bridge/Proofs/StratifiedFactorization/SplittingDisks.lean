/-
Disks along splittings of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.SmallDisks.Model
import Canon.Bridge.Proofs.StratifiedFactorization.FamilyRightFibration
import Canon.Bridge.Proofs.StratifiedFactorization.SplittingFibrations
import Canon.Lemmas.StratifiedFactorization.DiskCover
import Canon.Lemmas.StratifiedFactorization.DiskUnion

/-!
# Disks along splittings

The members of the source of a splitting onto one index cover its target and are disjoint in it,
so the target is a disk exactly when they are disks.  So the sources are families of disks exactly
when the targets and the discarded members underlie disks.

## Main results

* `BManifold.exists_members_of_base_eq`
* `BManifold.forall_isDiskBase_outMap_iff`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
  Topology.SnglrFam Set

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The members of a family with structures, and when it is a family of disks. -/
theorem exists_members_of_base_eq {X : SnglrFam} {x : (mfldTensor B P) _⦋0⦌}
    (hx : x.base = famVertex X) :
    ∃ M : Fin X.card → BManifold B, (∀ i, (M i).space = (X.mem i).space) ∧
      (x ∈ diskFamilies B P ↔ ∀ i, M i ∈ IsDisk B) := by
  have hm : ∀ i, snglrMarkedNerve.forget.app _ (ptVertex X i) =
      snglrTensorNerve.map (𝟙 _) x.base := fun i => by
    rw [forget_ptVertex, hx, Functor.map_id_apply]
  refine ⟨fun i => (x.lift (𝟙 _) (ptVertex X i) (hm i)).1, fun i => congrArg snglrNerve.space
    ((x.over (𝟙 _) (ptVertex X i) (hm i)).trans (member_ptVertex X i)),
    fun h i => h _ (hm i), fun h m hm' => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : SnglrFamPt,
      m = (CoherentNerve.ofNerve SnglrFamPt).app (op ⦋0⦌) (ComposableArrows.mk₀ Z) :=
    ⟨_, eq_ofNerve_mk₀ m⟩
  obtain ⟨Y, i⟩ := Z
  obtain rfl : Y = X := famVertex_injective (by
    rw [← forget_ptVertex Y i, ← hx]
    exact ((congrArg (snglrMarkedNerve.forget.app _) hZ.symm).trans hm').trans
      (Members.map_id_base x))
  subst hZ
  exact h i

variable {n : ℕ} {α : Fin n → Option (Fin 1)}

/-- The sources of a splitting onto one index are a family of disks exactly when its target and
its discarded members underlie disks. -/
theorem forall_isDiskBase_outMap_iff (S : (SimplicialNerve (Splitting α)) _⦋0⦌)
    (w : (fibre (mfldTensor.proj B P) (NFin.pt n) : SSet.{1}) _⦋0⦌)
    (hw : (fibreBase (forgetOn B P) n).app _ w = (Splitting.srcMap α).app _ S)
    (y : (fibre (mfldTensor.proj B P) (NFin.pt 1) : SSet.{1}) _⦋0⦌)
    (hy : (fibreBase (forgetOn B P) 1).app _ y = (Splitting.outMap α none).app _ S) :
    (∀ a, IsDiskBase B P ((Splitting.outMap α a).app _ S)) ↔ w.1 ∈ diskFamilies B P := by
  let s := S.obj ⟨⟨0⟩⟩
  obtain ⟨Y, hY, hYd⟩ := exists_members_of_base_eq (x := y.1) (X := s.tgtFam)
    ((congrArg Subtype.val hy).trans (eq_ofNerve_mk₀ _))
  have hmem : ∀ i, (fibreBase (forgetOn B P) 1).app _ ((familyMember (forgetOn B P) n i).app _ w) =
      (Splitting.partMap α i).app _ S := fun i => by
    have h := (NatTrans.comp_app_apply (Splitting.srcMap α) (SnglrFam.memberFunctor n i) _ S).symm
    rw [Splitting.srcMap_comp_memberFunctor] at h
    exact (fibreBase_familyMember_app (forgetOn B P) n i w).trans
      ((congrArg ((SnglrFam.memberFunctor n i).app (op ⦋0⦌)) hw).trans h)
  have hsrc : ∀ i, ∃ M : BManifold B, M.space = (s.src i).space ∧
      (((familyMember (forgetOn B P) n i).app _ w).1 ∈ diskFamilies B P ↔ M ∈ IsDisk B) :=
    fun i => by
    obtain ⟨M, hM, hMd⟩ := exists_members_of_base_eq
      (X := (Splitting.partFunctor α i).obj s)
      ((congrArg Subtype.val (hmem i)).trans (eq_ofNerve_mk₀ _))
    exact ⟨M (0 : Fin 1), hM (0 : Fin 1), hMd.trans ⟨fun h => h (0 : Fin 1), fun h j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h⟩⟩
  choose M hM hMd using hsrc
  have hpart : ∀ i, IsDiskBase B P ((Splitting.partMap α i).app _ S) ↔ M i ∈ IsDisk B := fun i => by
    rw [← hmem i]
    exact (mem_diskFamilies_iff_isDiskBase _).symm.trans (hMd i)
  have htgt : IsDiskBase B P ((Splitting.outMap α none).app _ S) ↔ Y (0 : Fin 1) ∈ IsDisk B := by
    rw [← hy]
    exact (mem_diskFamilies_iff_isDiskBase _).symm.trans (hYd.trans
      ⟨fun h => h (0 : Fin 1), fun h j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact h⟩)
  let κ := {i : Fin n // α i = some (0 : Fin 1)}
  have key : ∀ (Z : ConicallySmoothStratifiedSpace) (W : κ → ConicallySmoothStratifiedSpace),
      (Y (0 : Fin 1)).space = Z → (∀ i : κ, (M i.1).space = W i) →
      ∀ f : ∀ i, (Fin 0 → ℝ) × (W i).carrier → Z.carrier,
        (∀ i, IsOpenEmbeddingFamily (Fin 0 → ℝ) (f i)) →
        Pairwise (fun i i' =>
          Disjoint (range fun x => f i (0, x)) (range fun x => f i' (0, x))) →
        ⋃ i, range (fun x => f i (0, x)) = univ →
          (Y (0 : Fin 1) ∈ IsDisk B ↔ ∀ i : κ, M i.1 ∈ IsDisk B) := by
    intro Z W hZ hW f hf hd hc
    subst hZ
    obtain rfl : (fun i : κ => (M i.1).space) = W := funext hW
    exact mem_isDisk_iff_of_cover (fun i : κ => M i.1) f hf hd hc
  have hcov : Y (0 : Fin 1) ∈ IsDisk B ↔ ∀ i : κ, M i.1 ∈ IsDisk B :=
    key (s.tgt 0).space (fun i => (s.src i.1).space) (hY 0) (fun i => hM i.1)
      (fun i => (HomSimplex.map s.hom i.1 (0 : Fin 1)
        ((congrFun s.index_hom i.1).trans i.2)).1)
      (fun i => (HomSimplex.map s.hom i.1 (0 : Fin 1)
        ((congrFun s.index_hom i.1).trans i.2)).2)
      (fun i i' hne => HomSimplex.disjoint s.hom i.1 i'.1 (0 : Fin 1) _ _
        (fun e => hne (Subtype.ext e)) 0)
      (eq_univ_of_forall fun p => by
        obtain ⟨i, h, x, hx⟩ := s.exists_eq (0 : Fin 1) p
        exact mem_iUnion.2 ⟨⟨i, (congrFun s.index_hom i).symm.trans h⟩, x, hx⟩)
  refine Iff.trans ?_ (((mem_diskFamilies_iff (isOverPt_base (forgetOn B P) w.2)).trans
    (forall_congr' hMd)).symm)
  constructor
  · intro h i
    rcases hi : α i with _ | j
    · exact (hpart i).1 (h (some ⟨i, hi⟩))
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hcov.1 (htgt.1 (h none)) ⟨i, hi⟩
  · rintro h (_ | i)
    · exact htgt.2 (hcov.2 fun i => h i.1)
    · exact (hpart i.1).2 (h i.1)

end BManifold
