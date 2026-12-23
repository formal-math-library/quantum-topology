import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Slices.Proofs.Suspension
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.CapShapes.LastZero
import Canon.CobordismProgram.UnitSourceArrows
import Canon.CobordismProgram.Wall.Proofs.Overlap.WallFrames

/-!
# The crossing interval read in one direction more

The index of the 1-morphisms in `n + 2` directions forgets to the one in `n + 1`.  So the crossing
interval read in one direction more generates the framed bordisms with walls so read, and its
product with the interval consists of the points of the crossing interval one dimension up.

## Main definitions

* `CobordismProgram.Walls.crossingRead n`: the crossing interval read in one direction more.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_crossingRead`
* `CobordismProgram.Walls.suspBordism_crossingRead`: the product with the interval.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.model Local.Sub Opens.value Opens.fieldBord)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast suspBordism)
open CobordismGeneral.Values (initRead initCorep)
open CobordismProgram.Wall (crossingIndex sideCrossing)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-- The levels of the 1-morphisms in one direction more, the last forgotten. -/
theorem arrowIndex_castSucc (n : ℕ) :
    (fun i : Fin (n + 1) ↦ arrowIndex (n + 1) i.castSucc) = arrowIndex n :=
  funext fun i ↦ by cases i using Fin.cases <;> rfl

section Read

variable {m r : ℕ} {k : Fin (m + 1) → SimplexCategory} {k₀ : Fin m → SimplexCategory}
  (h : (fun i : Fin m ↦ k i.castSucc) = k₀) {D : FieldType m}
  (x : ((Opens.fieldBord D).obj (Local.Index.mk r k₀)) _⦋0⦌)

/-- A bordism at the other entries of an index, read at the index with the last entry forgotten,
has the old parts. -/
theorem mem_part_map_initRead (β : Fin r) (p : Point m 0) :
    p ∈ ((((Opens.fieldBord D).map (initRead h)).app (op ⦋0⦌) x :
        StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.part β ↔
      p ∈ (x : StructuredFamily (fieldStructure D) r _ ⦋0⦌).family.part β := by
  subst h
  change p ∈ (((Opens.fieldBord D).map (𝟙 _)).app (op ⦋0⦌) x :
    StructuredFamily (fieldStructure D) _ _ ⦋0⦌).family.part β ↔ _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- It has the old values. -/
theorem exists_value_map_initRead
    (p : ((((Opens.fieldBord D).map (initRead h)).app (op ⦋0⦌) x :
      StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.total) :
    ∃ q : (x : StructuredFamily (fieldStructure D) r _ ⦋0⦌).family.total,
      Opens.value ((((Opens.fieldBord D).map (initRead h)).app (op ⦋0⦌) x :
        StructuredFamily (fieldStructure D) _ _ ⦋0⦌)) p =
      Opens.value (x : StructuredFamily (fieldStructure D) r _ ⦋0⦌) q := by
  subst h
  have key : ∀ (z : StructuredFamily (fieldStructure D) r
      (fun i : Fin m ↦ (k i.castSucc).len) ⦋0⦌), z = x → ∀ p' : z.family.total,
      ∃ q : (x : StructuredFamily (fieldStructure D) r _ ⦋0⦌).family.total,
        Opens.value z p' = Opens.value (x : StructuredFamily (fieldStructure D) r _ ⦋0⦌) q := by
    rintro z rfl p'
    exact ⟨p', rfl⟩
  refine key _ ?_ p
  change ((Opens.fieldBord D).map (𝟙 _)).app (op ⦋0⦌) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- It has the old intervals. -/
theorem intervals_map_initRead (i : Fin m) (j : Fin ((k i.castSucc).len + 1))
    (j' : Fin ((k₀ i).len + 1)) (hj : (j : ℕ) = j') :
    ((((((Opens.fieldBord D).map (initRead h)).app (op ⦋0⦌) x :
        StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.intervals i).lo j =
      ((x : StructuredFamily (fieldStructure D) r _ ⦋0⦌).family.intervals i).lo j') ∧
    ((((((Opens.fieldBord D).map (initRead h)).app (op ⦋0⦌) x :
        StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.intervals i).hi j =
      ((x : StructuredFamily (fieldStructure D) r _ ⦋0⦌).family.intervals i).hi j') := by
  subst h
  obtain rfl : j = j' := Fin.ext hj
  change (((((Opens.fieldBord D).map (𝟙 _)).app (op ⦋0⦌) x :
    StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.intervals i).lo j = _ ∧
      (((((Opens.fieldBord D).map (𝟙 _)).app (op ⦋0⦌) x :
    StructuredFamily (fieldStructure D) _ _ ⦋0⦌)).family.intervals i).hi j = _
  rw [CategoryTheory.Functor.map_id]
  exact ⟨rfl, rfl⟩

end Read

variable (n : ℕ)

/-- The crossing interval read in one direction more. -/
def crossingRead : ((forgetLast (n + 1) ⋙ (wallFrames n).toDiagram).obj
    (crossingIndex (n + 1))) _⦋0⦌ :=
  ((wallFrames n).toDiagram.map (initRead (r := 1) (arrowIndex_castSucc n))).app (op ⦋0⦌)
    (crossingFrames n)

/-- **The crossing read in one direction more generates**, when field theories with a domain wall
one dimension down are their values at the crossing. -/
theorem isWeakEquivalence_precomp_crossingRead
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing n D)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (crossingRead n)) (Local.model C)) := by
  have hT := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  let i := initCorep (r := 1) (k := arrowIndex (n + 1)) (arrowIndex_castSucc n)
  have : IsIso i := CobordismGeneral.Values.isIso_initCorep _ rfl
  have he : i ≫ Functor.whiskerLeft (forgetLast (n + 1)) (elementMap (crossingFrames n)) =
      elementMap (crossingRead n) := by
    refine (CobordismGeneral.Slices.elementMap_comp _ _).trans ?_
    refine congrArg (elementMap (F := forgetLast (n + 1) ⋙ (wallFrames n).toDiagram)
      (d := crossingIndex (n + 1))) ?_
    refine congrArg (fun y ↦ ((wallFrames n).toDiagram.map
      (initRead (r := 1) (arrowIndex_castSucc n))).app (op ⦋0⦌) y) ?_
    change ((wallFrames n).toDiagram.obj (crossingIndex n)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (crossingFrames n) = crossingFrames n
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  rw [← he, Canon.mapSpace.precomp_comp]
  exact (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast_of hC
    (isWeakEquivalence_precomp_crossingFrames n _ hT
      (hlow _ hT (CobordismGeneral.Slices.hasDuals_truncation n.succ_pos hd)))).comp
    ((CobordismLow.Local.isLocal_of_isIso i).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))

/-- Its parts are those of the crossing interval. -/
theorem mem_part_crossingRead (β : Fin 1) (p : Point (n + 1) 0) :
    p ∈ (crossingRead n).1.family.part β ↔ p ∈ (sideCrossing n).1.family.part β :=
  mem_part_map_initRead (arrowIndex_castSucc n) (sideCrossing n).1 β p

/-- Its frame is that of the crossing interval. -/
theorem value_crossingRead (p : (crossingRead n).1.family.total) :
    Opens.value (crossingRead n).1 p = Wall.crossingVec n := by
  obtain ⟨q, hq⟩ := exists_value_map_initRead (arrowIndex_castSucc n) (sideCrossing n).1 p
  exact hq.trans (Wall.value_sideCrossing n q)

/-- The first time of a point of a product with the interval. -/
theorem dropPoint_time_zero (p : Point (n + 1 + 1) 0) :
    (CobordismGeneral.Slices.dropPoint p).1.2 0 = p.1.2 0 :=
  rfl

/-- **The product of the crossing with the interval** consists of the points of the crossing one
dimension up. -/
theorem suspBordism_crossingRead :
    suspBordism (k := fun i ↦ (arrowIndex (n + 1) i).len) (crossingRead n).1.family =
      (crossingFrames (n + 1)).1.family := by
  refine BordismFamily.ext (funext fun i ↦ ?_) (funext fun β ↦ Set.ext fun p ↦ ?_)
  · induction i using Fin.lastCases with
    | last =>
      change CobordismGeneral.Slices.suspGrid (k := fun i ↦ (arrowIndex (n + 1) i).len)
        (crossingRead n).1.family.intervals (Fin.last (n + 1)) = _
      refine (CobordismGeneral.Slices.suspGrid_last _).trans ?_
      exact IntervalFamily.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
    | cast i =>
      change CobordismGeneral.Slices.suspGrid (k := fun i ↦ (arrowIndex (n + 1) i).len)
        (crossingRead n).1.family.intervals i.castSucc = _
      refine (CobordismGeneral.Slices.suspGrid_castSucc _ i).trans ?_
      have h := fun j j' hj ↦
        intervals_map_initRead (arrowIndex_castSucc n) (sideCrossing n).1 i j j' hj
      refine IntervalFamily.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      · revert j
        cases i using Fin.cases with
        | zero =>
          intro j
          first
            | exact (h j j rfl).1
            | exact (h j j rfl).2
        | succ i =>
          intro j
          first
            | exact (h j j rfl).1
            | exact (h j j rfl).2
  · refine Iff.trans ?_ (Wall.mem_part_sideCrossing (n + 1)).symm
    have hdrop := (mem_part_crossingRead n β (CobordismGeneral.Slices.dropPoint p)).trans
      (Wall.mem_part_sideCrossing n)
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.2 _, hdrop.2 ⟨h.1, fun i ↦ h.2 i.castSucc⟩⟩⟩
    obtain ⟨h₁, h₂⟩ := hdrop.1 h.2
    exact ⟨h₁, Fin.lastCases h.1 h₂⟩

end CobordismProgram.Walls
