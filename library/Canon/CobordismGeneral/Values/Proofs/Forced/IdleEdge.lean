import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.IdleEdge

/-!
# Bordisms without turns of one time, in any dimension

When the members of a labelled bordism submerse onto the times from one direction on, the
intervals of that direction may be widened to its whole span, the lower ones being kept, and then
the bordism is degenerate in that direction.  So in every class of critical data such a bordism
lies in the component of a degenerate one: as an edge it is an identity.

## Main definitions

* `CobordismGeneral.Values.stretchInterval`: the intervals of one direction made the whole span.
* `CobordismGeneral.Values.stretchEdge`: the straight path of intervals to the stretched ones.

## Main results

* `CobordismGeneral.Values.exists_π₀_mk_idle`
* `CobordismGeneral.Values.hasIdleEdge_of_surjects`: idle edges of maps into a class of bordisms,
  read in the last two directions.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Sites (wholeSpan edgeParam_id_const regrid regrid_congr regrid_reindex regrid_self
  isPiece_regrid IsRegridding)

noncomputable section

namespace CobordismGeneral.Values

variable {N l : ℕ} {k : Fin N → ℕ} (i₀ : Fin N)

/-- The intervals of one direction made the whole span, the others kept. -/
def stretchInterval (I : IntervalGrid k l) : IntervalGrid k l :=
  fun i ↦ if i = i₀ then wholeSpan (I i) else I i

/-- In two directions, stretching the first is `Sites.stretchGrid`. -/
theorem stretchInterval_eq_stretchGrid {k : Fin 2 → ℕ} (I : IntervalGrid k l) :
    stretchInterval 0 I = CobordismLow.Sites.stretchGrid I :=
  rfl

/-- The stretched intervals have the span of the old ones. -/
theorem stretchInterval_span (I : IntervalGrid k l) (i : Fin N)
    (s : Canon.TopologicalSimplex l) :
    (stretchInterval i₀ I i).lo 0 s = (I i).lo 0 s ∧
      (stretchInterval i₀ I i).hi (Fin.last _) s = (I i).hi (Fin.last _) s := by
  unfold stretchInterval
  split <;> exact ⟨rfl, rfl⟩

/-- Stretched intervals do not see the maps of levels of their direction. -/
theorem stretchInterval_map (I : IntervalGrid k l) {i : Fin N}
    {θ : Fin (k i + 1) →o Fin (k i + 1)} (h : i ≠ i₀ → θ = OrderHom.id) (j : Fin (k i + 1))
    (s : Canon.TopologicalSimplex l) :
    (stretchInterval i₀ I i).lo (θ j) s = (stretchInterval i₀ I i).lo j s ∧
      (stretchInterval i₀ I i).hi (θ j) s = (stretchInterval i₀ I i).hi j s := by
  unfold stretchInterval
  split
  · exact ⟨rfl, rfl⟩
  · next hi =>
    rw [h hi]
    exact ⟨rfl, rfl⟩

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

variable (I : IntervalGrid k (⦋0⦌ : SimplexCategory).len)

/-- The straight path from intervals to the stretched ones. -/
def stretchEdge : IntervalGrid k (⦋1⦌ : SimplexCategory).len :=
  fun i ↦ (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0) i).combine
    (stretchInterval i₀ (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)) i)
    (edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

/-- In two directions, the path stretching the first is `Sites.stretchPath`. -/
theorem stretchEdge_eq_stretchPath {k : Fin 2 → ℕ}
    (I : IntervalGrid k (⦋0⦌ : SimplexCategory).len) :
    stretchEdge 0 I = CobordismLow.Sites.stretchPath I :=
  rfl

/-- In another direction the path does not move the intervals. -/
theorem stretchEdge_of_ne {i : Fin N} (hi : i ≠ i₀) (j : Fin (k i + 1))
    (s : Canon.TopologicalSimplex (⦋1⦌ : SimplexCategory).len) :
    (stretchEdge i₀ I i).lo j s =
        (I i).lo j (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) ∧
      (stretchEdge i₀ I i).hi j s =
        (I i).hi j (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) := by
  simp only [stretchEdge, IntervalFamily.combine, stretchInterval, if_neg hi]
  constructor <;> rw [← add_mul, sub_add_cancel, one_mul] <;> rfl

/-- The path stays in the span. -/
theorem stretchEdge_span (i : Fin N) (s : Canon.TopologicalSimplex (⦋1⦌ : SimplexCategory).len) :
    (stretchEdge i₀ I i).lo 0 s =
        (I i).lo 0 (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) ∧
      (stretchEdge i₀ I i).hi (Fin.last _) s =
        (I i).hi (Fin.last _) (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) := by
  obtain ⟨h₀, h₁⟩ :=
    stretchInterval_span i₀ (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)) i s
  constructor
  · change (1 - _) * _ + _ * (stretchInterval i₀ _ i).lo 0 s = _
    rw [h₀, ← add_mul, sub_add_cancel, one_mul]
    rfl
  · change (1 - _) * _ + _ * (stretchInterval i₀ _ i).hi (Fin.last _) s = _
    rw [h₁, ← add_mul, sub_add_cancel, one_mul]
    rfl

/-- The path starts at the intervals. -/
theorem stretchEdge_reindex_one :
    (stretchEdge i₀ I).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = I := by
  funext i
  ext j s <;>
  · simp only [stretchEdge, IntervalGrid.reindex, IntervalFamily.reindex, IntervalFamily.combine,
      show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
    dsimp only [Function.comp_apply]
    rw [edgeParam_id_const]
    simp [Subsingleton.elim _ s]

/-- The path ends at the stretched intervals. -/
theorem stretchEdge_reindex_zero :
    (stretchEdge i₀ I).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) =
      stretchInterval i₀ I := by
  funext i
  ext j s <;>
  · simp only [stretchEdge, IntervalGrid.reindex, IntervalFamily.reindex, IntervalFamily.combine,
      show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]
    dsimp only [Function.comp_apply]
    rw [edgeParam_id_const]
    unfold stretchInterval
    split <;>
      simp [wholeSpan, IntervalGrid.reindex, IntervalFamily.reindex, Subsingleton.elim _ s]

section

variable {m : ℕ} {D : FieldType N}

/-- An end of an edge of regriddings is the regridding at the end. -/
theorem regrid_reindex_vertex {σ : StructuredFamily (fieldStructure D) m k ⦋0⦌}
    {J : IntervalGrid k (⦋1⦌ : SimplexCategory).len}
    (hJ : IsRegridding σ (Canon.TopologicalSimplex.map (SimplexCategory.σ 0)) J) (v : Fin 2)
    {J' : IntervalGrid k (⦋0⦌ : SimplexCategory).len}
    (hv : J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ v) = J')
    (h' : IsRegridding σ (ContinuousMap.id _) J') :
    (regrid hJ).reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ v) = regrid h' := by
  have hid : (Canon.TopologicalSimplex.map (SimplexCategory.σ (0 : Fin 1))).comp
      (Canon.TopologicalSimplex.map (SimplexCategory.δ v)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  subst hv
  have h'' : IsRegridding σ ((Canon.TopologicalSimplex.map (SimplexCategory.σ (0 : Fin 1))).comp
      (Canon.TopologicalSimplex.map (SimplexCategory.δ v)))
      (J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ v)) := hid ▸ h'
  exact (regrid_reindex hJ _ h'').trans (regrid_congr hid rfl h'' h')

end

/-- A bordism whose intervals do not see an endomorphism of indices comes back along it. -/
theorem map_eq_self_of_intervals {D : FieldType N} {d : Local.Index N} (v : d ⟶ d)
    (hv : v.1 = 𝟙 d.1) (τ : ((fieldBord D).obj d) _⦋0⦌)
    (h : ∀ i j s,
      ((τ : StructuredFamily (fieldStructure D) _ _ _).family.intervals i).lo
          ((v.2.unop i).toOrderHom j) s =
        ((τ : StructuredFamily (fieldStructure D) _ _ _).family.intervals i).lo j s ∧
      ((τ : StructuredFamily (fieldStructure D) _ _ _).family.intervals i).hi
          ((v.2.unop i).toOrderHom j) s =
        ((τ : StructuredFamily (fieldStructure D) _ _ _).family.intervals i).hi j s) :
    ((fieldBord D).map v).app (op ⦋0⦌) τ = τ := by
  have h₁ : (Bridge.toCanonGamma.map v.1).toFun = fun β ↦ some β := by
    rw [hv, CategoryTheory.Functor.map_id]
    rfl
  rw [fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext (funext fun i ↦ ?_)
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · ext j s
    · exact ((h i j _).1).trans (congrArg _ (Subsingleton.elim _ _))
    · exact ((h i j _).2).trans (congrArg _ (Subsingleton.elim _ _))
  · refine ⟨?_, fun hp ↦ ⟨fun i ↦ ?_, β, ?_, ?_⟩⟩
    · rintro ⟨-, β', hβ, hp⟩
      obtain rfl : β' = β := Option.some_injective _ ((congrFun h₁ β').symm.trans hβ)
      convert hp using 1
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · obtain ⟨h₀, h₁⟩ := (τ.family.isBordismFamily β).mem_box _ hp i
      exact ⟨lt_of_eq_of_lt ((h i 0 _).1.trans (congrArg _ (Subsingleton.elim _ _))) h₀,
        lt_of_lt_of_eq h₁
          ((h i (Fin.last _) _).2.trans (congrArg _ (Subsingleton.elim _ _))).symm⟩
    · exact congrFun h₁ β
    · convert hp using 1
      exact Prod.ext rfl (Subsingleton.elim _ _)
  · exact congrArg (Opens.value τ) (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))

/-- **A bordism without turns of one time is idle.** If the members of a bordism submerse onto
the times from `i₀` on, it lies in the component of a bordism degenerate in that direction,
whatever the allowed critical data. -/
theorem exists_π₀_mk_idle {n : ℕ} {L : Type} [TopologicalSpace L]
    (Q : CriticalData (n + 1) L → Prop) (i₀ : Fin (n + 1))
    {d d₀ : Local.Index (n + 1)} (u : d₀ ⟶ d) (w : d ⟶ d₀) (hfst : (w ≫ u).1 = 𝟙 d.1)
    (he : ∀ i, i ≠ i₀ → (w ≫ u).2.unop i = 𝟙 _)
    (z : ((criticalSub Q).toDiagram.obj d) _⦋0⦌)
    (hz : ∀ p ∈ (z.1 : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent
        (z.1 : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _).family.total p) i₀) :
    ∃ x : ((criticalSub Q).toDiagram.obj d₀) _⦋0⦌,
      SSet.π₀.mk (((criticalSub Q).toDiagram.map u).app (op ⦋0⦌) x) = SSet.π₀.mk z := by
  obtain ⟨σ, hσ⟩ := z
  let σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) _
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
  have hmem : HasCriticalPointsIn Q (regrid hJ) := HasCriticalPointsIn.piece hσ (isPiece_regrid hJ)
  let S := (criticalSub Q).toDiagram.obj d
  let y : S _⦋1⦌ := ⟨regrid hJ, hmem⟩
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
  change ((fieldBord (labelType (n + 1) L)).map u).app _
    (((fieldBord (labelType (n + 1) L)).map w).app _
      ((regrid hJ).reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0))) = _
  rw [e₁]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((fieldBord (labelType (n + 1) L)).map_comp w u) (op ⦋0⦌)) _).symm.trans ?_
  exact map_eq_self_of_intervals (w ≫ u) hfst _ fun i j s ↦
    stretchInterval_map (k := fun i ↦ (d.2.unop i).len) i₀ σ.family.intervals (i := i)
      (θ := ((w ≫ u).2.unop i).toOrderHom) (fun hi ↦ by rw [he i hi]; rfl) j s

/-- Endomorphisms fixing the labels and the last of two directions fix all directions but the
first of the last two. -/
theorem lastTwo_map_endomorphism (j : ℕ) {a : Local.Index 2} (U : a ⟶ a) (hU : U.1 = 𝟙 a.1)
    (h : U.2.unop 1 = 𝟙 _) :
    ((lastTwo j).map U).1 = 𝟙 ((lastTwo j).obj a).1 ∧
      ∀ i : Fin (j + 2), (i : ℕ) ≠ j → ((lastTwo j).map U).2.unop i = 𝟙 _ := by
  induction j with
  | zero =>
    refine ⟨hU, fun i hi ↦ ?_⟩
    obtain rfl : i = 1 := Fin.ext (by
      have := i.isLt
      change (i : ℕ) = 1
      omega)
    exact h
  | succ j ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    refine ⟨ih₁, fun i hi ↦ ?_⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih₂ i fun e ↦ hi (by rw [Fin.val_succ, e])

/-- **Edges without turns of the first of the last two times are idle**, for a map into any class
of labelled bordisms. -/
theorem hasIdleEdge_of_surjects {j : ℕ} {L : Type} [TopologicalSpace L]
    (Q : CriticalData (j + 2) L → Prop) {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (v : (Local.part s).toDiagram ⟶ lastTwo j ⋙ (criticalSub Q).toDiagram)
    (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋0⦌ ⟶ ⦋2⦌) {h}
    (hz : ∀ p ∈ (((v.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌)
        ⟨pairFace α β, h⟩).1 :
          StructuredFamily (fieldStructure (labelType (j + 2) L)) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (((v.app (Local.Index.mk 1
        (cellIndex 1 0))).app (op ⦋0⦌) ⟨pairFace α β, h⟩).1 :
          StructuredFamily (fieldStructure (labelType (j + 2) L)) _ _ _).family.total p)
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

end CobordismGeneral.Values

end
