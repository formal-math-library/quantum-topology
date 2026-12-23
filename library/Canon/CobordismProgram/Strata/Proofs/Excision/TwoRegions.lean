import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts
import Canon.CobordismProgram.Strata.Proofs.Excision.OneRegion

/-!
# Excision for two regions

Let two open conditions at points hold between them at every point of a family with a side
condition, and let thin members be thin for the side condition.  Then the families with the side
condition which satisfy one of the two conditions everywhere include locally in all families with
the side condition: those inside one region include locally in those which split near each
parameter into parts inside one, and these in all.

## Main results

* `CobordismProgram.Excision.singleSub_eq_union`: one allowed open set is one of two regions.
* `CobordismProgram.Excision.isLocal_union_le_sideSub`: excision for two regions.
* `CobordismProgram.Excision.isLocal_union_le_sideSub_of_singleSub`: from one allowed open set.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty pointParts pointSub singleSub narrowSub)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} {P Q : PointProperty D}
  (hP : IsPointProperty P) (hQ : IsPointProperty Q)

/-- The families inside one allowed open set, when the allowed ones lie in one of two regions, are
those inside one of the regions. -/
theorem singleSub_eq_union :
    singleSub (hP.isPartProperty.or hQ.isPartProperty) =
      Local.Sub.union (pointSub hP) (pointSub hQ) := by
  refine Local.Sub.ext fun {d L} σ ↦ ?_
  let σ' : StructuredFamily (fieldStructure D) _ _ _ := σ
  refine (Tower.mem_singleSub_iff (hP.isPartProperty.or hQ.isPartProperty) fun W _ hW h ↦ ?_).trans
    ⟨fun h ↦ h.imp (fun h p ↦ h p trivial) fun h p ↦ h p trivial,
      fun h ↦ h.imp (fun h p _ ↦ h p) fun h p _ ↦ h p⟩
  rcases σ'.family.total.eq_empty_or_nonempty with he | hne
  · exact Or.inl fun p _ ↦ (eq_empty_iff_forall_notMem.1 he p.1 p.2).elim
  · exact (h hne).imp (fun h' p _ ↦ h' p (hW p.2)) fun h' p _ ↦ h' p (hW p.2)

variable {S : Side D}
  (hcov : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌)
    (p : y.family.total), S.everywhere y p → P y p ∨ Q y p)

include hP hQ hcov in
/-- Each point of a family with the side condition has a neighbourhood inside one of two regions
which between them hold all points. -/
theorem exists_nhds_or {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌)
    (hy : (sideSub S).Mem y) (e : Ambient n) (he : (e, stdSimplex.vertex 0) ∈
      (StructuredFamily.family (y : StructuredFamily (fieldStructure D) _ _ _)).total) :
    ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
      (pointParts P (y : StructuredFamily (fieldStructure D) _ _ _) W ∨
        pointParts Q (y : StructuredFamily (fieldStructure D) _ _ _) W) := by
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  rcases hcov y' ⟨(e, stdSimplex.vertex 0), he⟩ (hy.1 _) with h | h
  · obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP.isOpen y')
    exact ⟨V, hV, (Set.ext_iff.1 hVP ⟨_, he⟩).2 h, Or.inl fun p hp ↦ (Set.ext_iff.1 hVP p).1 hp⟩
  · obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hQ.isOpen y')
    exact ⟨V, hV, (Set.ext_iff.1 hVP ⟨_, he⟩).2 h, Or.inr fun p hp ↦ (Set.ext_iff.1 hVP p).1 hp⟩

/-- The families inside one of two regions are local when those inside one allowed open set
are. -/
theorem isLocal_union_le_sideSub_of_singleSub
    (h : Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right
      (singleSub (hP.isPartProperty.or hQ.isPartProperty)) (sideSub S)))) :
    Local.IsLocal (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (Local.Sub.union (pointSub hP) (pointSub hQ)) (sideSub S))) := by
  suffices ∀ T, T = singleSub (hP.isPartProperty.or hQ.isPartProperty) →
      ∀ hle : Local.Sub.inter T (sideSub S) ≤ sideSub S,
      Local.IsLocal (Local.Sub.homOfLE hle) from
    this _ (singleSub_eq_union hP hQ).symm _
  rintro T rfl hle
  exact h

include hcov in
/-- **Excision for two regions.** The families with the side condition inside one of two regions
which between them hold all points include locally in all families with the side condition. -/
theorem isLocal_union_le_sideSub
    (hthin : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ (lo hi : Fin n → ℝ),
        (lo = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
        IsThinFor S (y : StructuredFamily (fieldStructure D) _ _ _) (stdSimplex.vertex 0) lo hi) :
    Local.IsLocal (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (Local.Sub.union (pointSub hP) (pointSub hQ)) (sideSub S))) :=
  isLocal_union_le_sideSub_of_singleSub hP hQ
    (isLocal_singleSub_le_sideSub _ hthin (exists_nhds_or hP hQ hcov))

end CobordismProgram.Excision
