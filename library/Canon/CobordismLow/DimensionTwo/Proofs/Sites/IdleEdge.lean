import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero

/-!
# Bordisms without turns of the first time

When the members of a bordism submerse onto the times everywhere, the intervals of the first
direction may be widened to its whole span, and then the bordism is degenerate in that direction.
So in every class of critical data such a bordism lies in the component of a degenerate one: as
an edge it is an identity.

## Main definitions

* `CobordismLow.Sites.stretchGrid`: the intervals of the first direction made the whole span.
* `CobordismLow.Sites.stretchPath`: the straight path of intervals to the stretched ones.

## Main results

* `CobordismLow.Sites.exists_π₀_mk_idle`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType criticalSub HasCriticalPointsIn)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)

noncomputable section

namespace CobordismLow.Sites

variable {l : ℕ}

/-- All intervals the whole span. -/
def wholeSpan {k : ℕ} (I : IntervalFamily k l) : IntervalFamily k l where
  lo _ := I.lo 0
  hi _ := I.hi (Fin.last _)
  continuous_lo _ := I.continuous_lo 0
  continuous_hi _ := I.continuous_hi _
  lo_lt_hi _ s := (I.monotone_lo s (Fin.zero_le (Fin.last _))).trans_lt (I.lo_lt_hi _ s)
  monotone_lo _ _ _ _ := le_rfl
  monotone_hi _ _ _ _ := le_rfl

/-- The intervals of the first direction made the whole span, the others kept. -/
def stretchGrid {k : Fin 2 → ℕ} (I : IntervalGrid k l) : IntervalGrid k l :=
  fun i ↦ if i = 0 then wholeSpan (I i) else I i

/-- The stretched intervals have the span of the old ones. -/
theorem stretchGrid_span {k : Fin 2 → ℕ} (I : IntervalGrid k l) (i : Fin 2)
    (s : Canon.TopologicalSimplex l) :
    (stretchGrid I i).lo 0 s = (I i).lo 0 s ∧
      (stretchGrid I i).hi (Fin.last _) s = (I i).hi (Fin.last _) s := by
  unfold stretchGrid
  split <;> exact ⟨rfl, rfl⟩

/-- Stretched intervals do not see the maps of levels of the first direction. -/
theorem stretchGrid_map {k : Fin 2 → ℕ} (I : IntervalGrid k l) {i : Fin 2}
    {θ : Fin (k i + 1) →o Fin (k i + 1)} (h : i ≠ 0 → θ = OrderHom.id) (j : Fin (k i + 1))
    (s : Canon.TopologicalSimplex l) :
    (stretchGrid I i).lo (θ j) s = (stretchGrid I i).lo j s ∧
      (stretchGrid I i).hi (θ j) s = (stretchGrid I i).hi j s := by
  unfold stretchGrid
  split
  · exact ⟨rfl, rfl⟩
  · next hi =>
    rw [h hi]
    exact ⟨rfl, rfl⟩

section

variable {n m : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {σ : StructuredFamily (fieldStructure D) m k b}

/-- Cuts along equal maps of parameters to equal intervals are equal. -/
theorem regrid_congr
    {c c' : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)}
    {J J' : IntervalGrid k' a.len} (hc : c = c') (hJ : J = J') (h : IsRegridding σ c J)
    (h' : IsRegridding σ c' J') : regrid h = regrid h' := by
  subst hc hJ
  rfl

end

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

/-- The time of the standard edge at its vertices. -/
theorem edgeParam_id_const (v : Fin 2)
    (s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    (edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) s) : ℝ) = (v : ℕ) := by
  refine Eq.trans ?_ (edgeParam_const (L := op ⦋0⦌) v s)
  exact congrArg Subtype.val ((DFunLike.congr_fun (edgeParam_map (L := op ⦋1⦌) (L' := op ⦋0⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op _) s).symm.trans (congrArg (fun t ↦ edgeParam t s)
    (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)))))

section

variable {k : Fin 2 → ℕ} (I : IntervalGrid k (⦋0⦌ : SimplexCategory).len)

/-- The straight path from intervals to the stretched ones. -/
def stretchPath : IntervalGrid k (⦋1⦌ : SimplexCategory).len :=
  fun i ↦ (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0) i).combine
    (stretchGrid (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)) i)
    (edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

/-- The path stays in the span. -/
theorem stretchPath_span (i : Fin 2)
    (s : Canon.TopologicalSimplex (⦋1⦌ : SimplexCategory).len) :
    (stretchPath I i).lo 0 s = (I i).lo 0 (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) ∧
      (stretchPath I i).hi (Fin.last _) s =
        (I i).hi (Fin.last _) (Canon.TopologicalSimplex.map (SimplexCategory.σ 0) s) := by
  obtain ⟨h₀, h₁⟩ := stretchGrid_span (I.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)) i s
  constructor
  · show (1 - _) * _ + _ * (stretchGrid _ i).lo 0 s = _
    rw [h₀, ← add_mul, sub_add_cancel, one_mul]
    rfl
  · show (1 - _) * _ + _ * (stretchGrid _ i).hi (Fin.last _) s = _
    rw [h₁, ← add_mul, sub_add_cancel, one_mul]
    rfl

/-- The path starts at the intervals. -/
theorem stretchPath_reindex_one :
    (stretchPath I).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = I := by
  funext i
  ext j s <;>
  · simp only [stretchPath, IntervalGrid.reindex, IntervalFamily.reindex, IntervalFamily.combine,
      show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
    dsimp only [Function.comp_apply]
    erw [edgeParam_id_const]
    simp [Subsingleton.elim _ s]

/-- The path ends at the stretched intervals. -/
theorem stretchPath_reindex_zero :
    (stretchPath I).reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = stretchGrid I := by
  funext i
  ext j s <;>
  · simp only [stretchPath, IntervalGrid.reindex, IntervalFamily.reindex, IntervalFamily.combine,
      show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]
    dsimp only [Function.comp_apply]
    erw [edgeParam_id_const]
    unfold stretchGrid
    split <;>
      simp [wholeSpan, IntervalGrid.reindex, IntervalFamily.reindex, Subsingleton.elim _ s]

end

/-- An end of a path of regriddings is the regridding at the end. -/
theorem regrid_reindex_δ {m : ℕ} {k : Fin 2 → ℕ}
    {σ : StructuredFamily (fieldStructure labelType) m k ⦋0⦌}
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

/-- A bordism whose intervals do not see a map of levels comes back along it. -/
theorem map_map_eq_self {r : ℕ} {k k₀ : Fin 2 → SimplexCategory} (e : ∀ i, k₀ i ⟶ k i)
    (g : ∀ i, k i ⟶ k₀ i) (τ : ((fieldBord labelType).obj (Local.Index.mk r k)) _⦋0⦌)
    (h : ∀ i j s,
      ((τ : StructuredFamily (fieldStructure labelType) _ _ _).family.intervals i).lo
          ((g i ≫ e i).toOrderHom j) s =
        ((τ : StructuredFamily (fieldStructure labelType) _ _ _).family.intervals i).lo j s ∧
      ((τ : StructuredFamily (fieldStructure labelType) _ _ _).family.intervals i).hi
          ((g i ≫ e i).toOrderHom j) s =
        ((τ : StructuredFamily (fieldStructure labelType) _ _ _).family.intervals i).hi j s) :
    ((fieldBord labelType).map
      ((𝟙 _, Quiver.Hom.op g) : Local.Index.mk r k₀ ⟶ Local.Index.mk r k)).app (op ⦋0⦌)
      (((fieldBord labelType).map
        ((𝟙 _, Quiver.Hom.op e) : Local.Index.mk r k ⟶ Local.Index.mk r k₀)).app (op ⦋0⦌) τ) =
      τ := by
  let u : Local.Index.mk r k ⟶ Local.Index.mk r k₀ := (𝟙 _, Quiver.Hom.op e)
  let v : Local.Index.mk r k₀ ⟶ Local.Index.mk r k := (𝟙 _, Quiver.Hom.op g)
  have h₁ : (Bridge.toCanonGamma.map (u ≫ v).1).toFun = fun β ↦ some β := by
    rw [show (u ≫ v).1 = 𝟙 _ from Category.id_comp _, CategoryTheory.Functor.map_id]
    rfl
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, fieldBord_map_apply]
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

variable (Q : DimensionTwo.Framed.CriticalData → Prop)

/-- **A bordism without turns of the first time is idle.** If the members of a bordism submerse
onto the times everywhere, it lies in the component of a bordism degenerate in the first
direction, whatever the allowed critical data. -/
theorem exists_π₀_mk_idle {r : ℕ} {k k₀ : Fin 2 → SimplexCategory} (e : ∀ i, k₀ i ⟶ k i)
    (g : ∀ i, k i ⟶ k₀ i) (he : ∀ i, i ≠ 0 → g i ≫ e i = 𝟙 _)
    (z : ((criticalSub Q).toDiagram.obj (Local.Index.mk r k)) _⦋0⦌)
    (hz : ∀ p ∈ (z.1 : StructuredFamily (fieldStructure labelType) _ _ _).family.total,
      SurjectsOntoTimesFrom
        (verticalTangent (z.1 : StructuredFamily (fieldStructure labelType) _ _ _).family.total p)
        0) :
    ∃ x : ((criticalSub Q).toDiagram.obj (Local.Index.mk r k₀)) _⦋0⦌,
      SSet.π₀.mk (((criticalSub Q).toDiagram.map
        ((𝟙 _, Quiver.Hom.op g) : Local.Index.mk r k₀ ⟶ Local.Index.mk r k)).app (op ⦋0⦌) x) =
        SSet.π₀.mk z := by
  obtain ⟨σ, hσ⟩ := z
  let σ : StructuredFamily (fieldStructure labelType) _ (fun i ↦ (k i).len) ⦋0⦌ := σ
  let I : IntervalGrid (fun i ↦ (k i).len) (⦋0⦌ : SimplexCategory).len := σ.family.intervals
  have hsurj : ∀ p ∈ σ.family.total, ∀ i,
      SurjectsOntoTimesFrom (verticalTangent σ.family.total p) i := fun p hp i w ↦
    let ⟨a, ha, h⟩ := hz p hp w
    ⟨a, ha, fun j _ ↦ h j (Fin.zero_le j)⟩
  have hJ : IsRegridding σ (Canon.TopologicalSimplex.map (SimplexCategory.σ 0)) (stretchPath I) :=
    ⟨fun i s ↦ ⟨(stretchPath_span I i s).1.ge, (stretchPath_span I i s).2.le⟩,
      fun p _ hp i _ _ ↦ hsurj _ hp i⟩
  have hmem : HasCriticalPointsIn Q (regrid hJ) := HasCriticalPointsIn.piece hσ (isPiece_regrid hJ)
  let S := (criticalSub Q).toDiagram.obj (Local.Index.mk r k)
  let y : S _⦋1⦌ := ⟨regrid hJ, hmem⟩
  -- the first end is the bordism itself
  have hJ₀ : IsRegridding σ (ContinuousMap.id _) I :=
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun p _ hp i _ _ ↦ hsurj _ hp i⟩
  have hJ₁ : IsRegridding σ (ContinuousMap.id _) (stretchGrid I) :=
    ⟨fun i s ↦ ⟨(stretchGrid_span _ i s).1.ge, (stretchGrid_span _ i s).2.le⟩,
      fun p _ hp i _ _ ↦ hsurj _ hp i⟩
  have e₀ := regrid_reindex_δ hJ 1 (stretchPath_reindex_one I) hJ₀
  have e₁ := regrid_reindex_δ hJ 0 (stretchPath_reindex_zero I) hJ₁
  have h₁ : S.δ 1 y = ⟨σ, hσ⟩ := Subtype.ext (e₀.trans (regrid_self hJ₀))
  -- the second end is degenerate
  refine ⟨((criticalSub Q).toDiagram.map
    ((𝟙 _, Quiver.Hom.op e) : Local.Index.mk r k ⟶ Local.Index.mk r k₀)).app (op ⦋0⦌) (S.δ 0 y),
    ?_⟩
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_))
    ((SSet.π₀.sound (SSet.Edge.mk' y)).symm.trans (congrArg SSet.π₀.mk h₁))
  refine Eq.trans ?_ e₁.symm
  show ((fieldBord labelType).map
      ((𝟙 _, Quiver.Hom.op g) : Local.Index.mk r k₀ ⟶ Local.Index.mk r k)).app _
    (((fieldBord labelType).map
      ((𝟙 _, Quiver.Hom.op e) : Local.Index.mk r k ⟶ Local.Index.mk r k₀)).app _
      ((regrid hJ).reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0))) = _
  rw [e₁]
  exact map_map_eq_self e g _ fun i j s ↦
    stretchGrid_map (k := fun i ↦ (k i).len) σ.family.intervals (i := i)
      (θ := (g i ≫ e i).toOrderHom) (fun hi ↦ by rw [he i hi]; rfl) j s

end CobordismLow.Sites
