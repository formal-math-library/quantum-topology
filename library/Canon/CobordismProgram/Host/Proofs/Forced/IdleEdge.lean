import Canon.CobordismGeneral.Values.Proofs.Forced.IdleEdge
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# Bordisms without turns of one time, in any dimension, in a host

When the members of a labelled bordism submerse onto the times from one direction on, the intervals
of that direction may be widened to its whole span, the lower ones being kept, and then the bordism
is degenerate in that direction. So in every class of critical data such a bordism lies in the
component of a degenerate one: as an edge it is an identity. This is shown here in the classes of a
host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow

open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace)

open CobordismLow.Opens (fieldBord fieldBord_map_apply)

open CobordismLow.Sites (wholeSpan edgeParam_id_const regrid regrid_congr regrid_reindex regrid_self
  isPiece_regrid IsRegridding)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {N l : ℕ} {k : Fin N → ℕ} (i₀ : Fin N)

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

variable (I : IntervalGrid k (⦋0⦌ : SimplexCategory).len)

/-- **A bordism without turns of one time is idle.** If the members of a bordism submerse onto
the times from `i₀` on, it lies in the component of a bordism degenerate in that direction,
whatever the allowed critical data. -/
theorem exists_π₀_mk_idle {n : ℕ}
    (Q : ℕ) (i₀ : Fin (n + 1))
    {d d₀ : Local.Index (n + 1)} (u : d₀ ⟶ d) (w : d ⟶ d₀) (hfst : (w ≫ u).1 = 𝟙 d.1)
    (he : ∀ i, i ≠ i₀ → (w ≫ u).2.unop i = 𝟙 _)
    (z : ((criticalSub Q).toDiagram.obj d) _⦋0⦌)
    (hz : ∀ p ∈ (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent
        (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.total p) i₀) :
    ∃ x : ((criticalSub Q).toDiagram.obj d₀) _⦋0⦌,
      SSet.π₀.mk (((criticalSub Q).toDiagram.map u).app (op ⦋0⦌) x) = SSet.π₀.mk z := by
  obtain ⟨σ, hσ⟩ := z
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _
    (fun i ↦ (d.2.unop i).len) ⦋0⦌ := σ
  let I : IntervalGrid (fun i ↦ (d.2.unop i).len) (⦋0⦌ : SimplexCategory).len := σ.family.intervals
  have hsurj : ∀ p ∈ σ.family.total, ∀ i, ¬ i < i₀ →
      SurjectsOntoTimesFrom (verticalTangent σ.family.total p) i := fun p hp i hi w ↦
    let ⟨a, ha, h⟩ := hz p hp w
    ⟨a, ha, fun j hj ↦ h j ((not_lt.1 hi).trans hj)⟩
  have hJ : IsRegridding σ (Canon.TopologicalSimplex.map (SimplexCategory.σ 0))
      (stretchEdge i₀ I) :=
    ⟨fun i s ↦ ⟨(stretchEdge_span i₀ I i s).1.ge, (stretchEdge_span i₀ I i s).2.le⟩,
      fun p _ hp i j hj ↦ if hi : i < i₀ then
        σ.family.isBordismFamily_total.submersive _ hp i j (by
          rwa [(stretchEdge_of_ne i₀ I hi.ne j p.2).1,
            (stretchEdge_of_ne i₀ I hi.ne j p.2).2] at hj)
        else hsurj _ hp i hi⟩
  have hmem : (criticalSub Q).Mem (CobordismLow.Sites.regrid hJ) := Host.regrid hJ hσ
  let S := (criticalSub Q).toDiagram.obj d
  let y : S _⦋1⦌ := ⟨CobordismLow.Sites.regrid hJ, hmem⟩
  -- the first end is the bordism itself
  have hJ₀ : IsRegridding σ (ContinuousMap.id _) I :=
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ hp i j hj ↦ σ.family.isBordismFamily_total.submersive _ hp i j hj⟩
  have hJ₁ : IsRegridding σ (ContinuousMap.id _) (stretchInterval i₀ I) :=
    ⟨fun i s ↦ ⟨(stretchInterval_span i₀ _ i s).1.ge, (stretchInterval_span i₀ _ i s).2.le⟩,
      fun p _ hp i j hj ↦ if hi : i < i₀ then
        σ.family.isBordismFamily_total.submersive _ hp i j (by
          rwa [show stretchInterval i₀ I i = I i from if_neg hi.ne] at hj)
        else hsurj _ hp i hi⟩
  have e₀ := regrid_reindex_vertex hJ 1 (stretchEdge_reindex_one i₀ I) hJ₀
  have e₁ := regrid_reindex_vertex hJ 0 (stretchEdge_reindex_zero i₀ I) hJ₁
  have h₁ : S.δ 1 y = ⟨σ, hσ⟩ := Subtype.ext (e₀.trans (regrid_self hJ₀))
  -- the second end is degenerate
  refine ⟨((criticalSub Q).toDiagram.map w).app (op ⦋0⦌) (S.δ 0 y),
    ?_⟩
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_))
    ((SSet.π₀.sound (SSet.Edge.mk' y)).symm.trans (congrArg SSet.π₀.mk h₁))
  refine Eq.trans ?_ e₁.symm
  change ((fieldBord (labelType (n + 1))).map u).app _
    (((fieldBord (labelType (n + 1))).map w).app _
      ((CobordismLow.Sites.regrid hJ).reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0))) = _
  rw [e₁]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((fieldBord (labelType (n + 1))).map_comp w u) (op ⦋0⦌)) _).symm.trans ?_
  exact map_eq_self_of_intervals (w ≫ u) hfst _ fun i j s ↦
    stretchInterval_map (k := fun i ↦ (d.2.unop i).len) i₀ σ.family.intervals (i := i)
      (θ := ((w ≫ u).2.unop i).toOrderHom) (fun hi ↦ by rw [he i hi]; rfl) j s

/-- **Edges without turns of the first of the last two times are idle**, for a map into any class
of labelled bordisms. -/
theorem hasIdleEdge_of_surjects {j : ℕ}
    (Q : ℕ) {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (v : (Local.part s).toDiagram ⟶ lastTwo j ⋙ (criticalSub Q).toDiagram)
    (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) {h}
    (hz : ∀ p ∈ (((v.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
        ⟨pairFace α β, h⟩).1 :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (((v.app (Local.Index.mk 1
        (cellIndex 1 0))).app (op ⦋0⦌) ⟨pairFace α β, h⟩).1 :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _).family.total p)
        (⟨j, by omega⟩ : Fin (j + 2))) :
    HasIdleEdge v α β h := by
  let U : Local.Index.mk 1 (cellIndex 1 0) ⟶
      Local.Index.mk 1 (cellIndex 1 0) :=
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) ≫
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))
  obtain ⟨h₁, h₂⟩ := lastTwo_map_endomorphism j U (Category.id_comp _)
    (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [Functor.map_comp] at h₁ h₂
  obtain ⟨x, hx⟩ := exists_π₀_mk_idle (n := j + 1) Q ⟨j, by omega⟩ _ _ h₁
    (fun i hi ↦ h₂ i fun e ↦ hi (Fin.ext e))
    ((v.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
      ⟨pairFace α β, h⟩) hz
  exact ⟨x, hx.symm⟩

end CobordismProgram.Host

end
