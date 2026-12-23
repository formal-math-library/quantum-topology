import Canon.CobordismProgram.Wall.Proofs.Strands.Classes
import Canon.CobordismProgram.Wall.Proofs.Strands.SheetCurves
import Canon.CobordismProgram.Wall.Proofs.Strands.Signs

/-!
# Strands as curves labelled by classes

Labelling each sheet of a family of strands by its label and its class forgets the wall and the
condition along it, naturally in labels, levels and parameters.

## Main definitions

* `CobordismProgram.Strands.classLevels`: the regrading by classes which keeps the levels.
* `CobordismProgram.Strands.risingSub`: the families increasing in time.
* `CobordismProgram.Strands.toClasses`: strands as increasing curves labelled by classes.

## Main results

* `CobordismProgram.Strands.sheetClass_pullSheet`: classes of the sheets of reindexed families.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.fieldBord_map_apply Semiadditive.rank)
open CobordismLow.Local (Index)
open CobordismLow.Tower (pointSub)
open CobordismLow.DimensionOne.Lists (slabMap slabMap_le lt_slabMap_iff)

noncomputable section

namespace CobordismProgram.Strands

/-- The same maps with other labels. -/
def Curves.relabel {m m' l : ℕ} {k : Fin 1 → ℕ} (C : Curves m k l) (lab : C.Idx → Fin m') :
    Curves m' k l where
  Idx := C.Idx
  finite := C.finite
  grid := C.grid
  map := C.map
  scale := C.scale
  label := lab
  isGraphData := C.isGraphData
  scale_pos := C.scale_pos
  continuousOn_scale := C.continuousOn_scale

/-- Along the families of labelled maps the time increases. -/
theorem Curves.isIncreasing_family {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (C : Curves m k a.len) : IsIncreasing C.family := fun p ↦ by
  exact (C.scale_pos _ _ (C.mem_span p)).trans_eq (C.frame_time p).symm

/-- The regrading by classes which keeps the levels. -/
def classLevels : Index 1 ⥤ Index 1 where
  obj U := ((classIndex.obj U).1, U.2)
  map u := ((classIndex.map u).1, u.2)
  map_id U := Prod.ext (congrArg Prod.fst (classIndex.map_id U) :) rfl
  map_comp u v := Prod.ext (congrArg Prod.fst (classIndex.map_comp u v) :) rfl

/-- The families increasing in time. -/
def risingSub : CobordismLow.Local.Sub (Opens.fieldBord (frameType 1 1)) :=
  pointSub isPointProperty_increasingInTime

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

/-- A family of strands with its sheets labelled by label and class. -/
def classCurves {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}
    (hσ : IsStrandFamily σ) : Curves (m * (k 0 + 2)) k a.len :=
  (sheetCurves hσ.increasing).relabel fun f ↦ finProdFinEquiv (sheetLabel f, sheetClass σ f.1)

section Pull

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b} {φ : Fin m → Option (Fin m')}
  {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {f : a ⟶ b}

/-- **Classes of the sheets of a reindexed family**: the slabs of the new levels. -/
theorem sheetClass_pullSheet (hσ : IsStrandFamily σ)
    (hσ' : IsStrandFamily (σ.reindex φ g f))
    (x : {x : Sheet σ × Fin m' // φ (sheetLabel x.1) = some x.2}) :
    (sheetClass (σ.reindex φ g f) (pullSheet σ φ g f x).1).val =
      slabMap (g 0) (sheetClass σ x.1.1.1).val := by
  set s := stdSimplex.vertex (S := ℝ) (X := Fin (a.len + 1)) 0
  set c' := (sheetClass (σ.reindex φ g f) (pullSheet σ φ g f x).1).val
  set c := slabMap (g 0) (sheetClass σ x.1.1.1).val
  have key : ∀ j : Fin (k' 0 + 1), j.val < c' ↔ j.val < c := fun j ↦ by
    have hq : ((((σ.family.intervals.reindex g f) 0).mid j s, s) : ℝ × _) ∈
        span (σ.family.intervals.reindex g f) := mid_mem_span _ j s
    have h₁ := hσ'.height_mid_neg_iff_lt (pullSheet σ φ g f x).2 j (s := s)
    have h₂ := hσ.height_mid_neg_iff_lt x.1.1.2 (g 0 j) (s := TopologicalSimplex.map f s)
    have h₃ := congrFun (onPlane_pullSheet σ φ g f x hq) 0
    rw [lt_slabMap_iff, ← h₁, ← h₂]
    change onPlane (pullSheet σ φ g f x).1
      (((σ.family.intervals.reindex g f) 0).mid j s, s) 0 < 0 ↔ _
    rw [h₃]
    exact Iff.rfl
  have hc : c ≤ k' 0 + 1 := slabMap_le _ _
  have hc' : c' ≤ k' 0 + 1 := Nat.lt_succ_iff.1 (Fin.isLt _)
  rcases lt_trichotomy c' c with h | h | h
  · exact absurd ((key ⟨c', by omega⟩).2 h) (lt_irrefl _)
  · exact h
  · exact absurd ((key ⟨c, by omega⟩).1 h) (lt_irrefl _)

/-- Labelling by classes commutes with reindexing. -/
theorem classCurves_reindex (hσ : IsStrandFamily σ) (hσ' : IsStrandFamily (σ.reindex φ g f))
    {φ' : Fin (m * (k 0 + 2)) → Option (Fin (m' * (k' 0 + 2)))}
    (hφ : ∀ β (c : Fin (k 0 + 2)), φ' (finProdFinEquiv (β, c)) = (φ β).map fun β' ↦
      finProdFinEquiv (β', ⟨slabMap (g 0) c, Nat.lt_succ_of_le (slabMap_le _ _)⟩)) :
    (classCurves hσ).family.reindex φ' g f = (classCurves hσ').family := by
  rw [Curves.reindex_family]
  have hlab : ∀ x : ((classCurves hσ).pull φ' g f).Idx,
      ∃ β', φ (sheetLabel x.1.1) = some β' ∧ finProdFinEquiv (β', (⟨slabMap (g 0)
        (sheetClass σ x.1.1.1).val, Nat.lt_succ_of_le (slabMap_le _ _)⟩ : Fin (k' 0 + 2))) =
          x.1.2 :=
    fun x ↦ Option.map_eq_some_iff.1 ((hφ _ _).symm.trans x.2)
  choose β' hβ' hpair using hlab
  let e : ((classCurves hσ).pull φ' g f).Idx → Sheet (σ.reindex φ g f) := fun x ↦
    pullSheet σ φ g f ⟨(x.1.1, β' x), hβ' x⟩
  refine Curves.family_congr rfl e (fun f' ↦ ?_) (fun x ↦ ?_)
    (fun x q hq ↦ onPlane_pullSheet σ φ g f _ hq) fun x q hq ↦ ?_
  · obtain ⟨⟨⟨f₀, γ⟩, hγ⟩, rfl⟩ := surjective_pullSheet φ g f hσ.increasing f'
    let x : ((classCurves hσ).pull φ' g f).Idx := ⟨(f₀, finProdFinEquiv (γ,
      (⟨slabMap (g 0) (sheetClass σ f₀.1).val, Nat.lt_succ_of_le (slabMap_le _ _)⟩ :
        Fin (k' 0 + 2)))), (hφ (sheetLabel f₀) (sheetClass σ f₀.1)).trans
          (congrArg (Option.map _) hγ)⟩
    have hx : β' x = γ := Option.some_injective _ ((hβ' x).symm.trans hγ)
    exact ⟨x, congrArg (pullSheet σ φ g f) (Subtype.ext (Prod.ext rfl hx))⟩
  · refine Eq.trans ?_ (hpair x)
    exact congrArg finProdFinEquiv (Prod.ext (sheetLabel_pullSheet σ φ g f _)
      (Fin.ext (sheetClass_pullSheet hσ hσ' _)))
  · have hq' : q ∈ span (σ.family.intervals.reindex g f) := hq
    have hq₂ := Curves.mapsTo_span_reindex g f (I := σ.family.intervals) hq'
    refine (sheetScale_of_mem (e x) hq').trans (Eq.trans ?_ (sheetScale_of_mem x.1.1 hq₂).symm)
    refine congrArg (fun p ↦ (frameVec σ p).2 0) (a₁ := CobordismLow.Opens.basePoint σ φ g f _)
      (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
    exact onPlane_pullSheet σ φ g f _ hq'

end Pull

/-- The new labels of a label with class along a map of indices. -/
theorem toCanonGamma_classIndex_map {U V : Index 1} (u : U ⟶ V) (β : Fin (Semiadditive.rank U.1))
    (c : Fin (levels U + 2)) :
    (Bridge.toCanonGamma.map (classLevels.map u).1).toFun (finProdFinEquiv (β, c)) =
      ((Bridge.toCanonGamma.map u.1).toFun β).map fun β' ↦ finProdFinEquiv (β', classSlab u c) := by
  change finSuccEquiv _ (classFun u (finProdFinEquiv (β, c))) =
    (finSuccEquiv _ (u.1.hom.toFun β.succ)).map _
  simp only [classFun, Equiv.symm_apply_apply]
  generalize u.1.hom.toFun β.succ = x
  cases x using Fin.cases with
  | zero => rfl
  | succ β' => rfl

/-- **Strands as increasing curves labelled by classes.** -/
def toClasses : strandSub.toDiagram ⟶ classLevels ⋙ risingSub.toDiagram where
  app d :=
    { app := fun L ↦ ↾fun x ↦
        ⟨(classCurves (k := fun i ↦ (d.2.unop i).len) (a := L.unop)
            (mem_strandSub_iff.1 x.2)).family, Curves.isIncreasing_family _⟩
      naturality := fun L L' v ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
        refine (classCurves_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop) (φ := some)
          (g := fun _ ↦ OrderHom.id) (f := v.unop) (φ' := some) (mem_strandSub_iff.1 x.2)
          (mem_strandSub_iff.1 ((strandSub.toDiagram.obj d).map v x).2) fun β c ↦ ?_).symm
        exact congrArg (fun c ↦ some (finProdFinEquiv (β, c))) (Fin.ext
          (CobordismLow.DimensionOne.Lists.slabMap_id (Nat.lt_succ_iff.1 c.isLt)).symm)) }
  naturality d d' u := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    have h' : IsStrandFamily (((Opens.fieldBord (frameType 1 1)).map u).app L x.1 :
        StructuredFamily (fieldStructure (frameType 1 1)) _ _ _) :=
      mem_strandSub_iff.1 ((strandSub.toDiagram.map u).app L x).2
    refine Eq.trans ?_ (Opens.fieldBord_map_apply (classLevels.map u) _).symm
    change (classCurves (k := fun i ↦ (d'.2.unop i).len) (a := L.unop) h').family = _
    revert h'
    rw [Opens.fieldBord_map_apply u x.1]
    intro h'
    exact (classCurves_reindex (k := fun i ↦ (d.2.unop i).len) (b := L.unop)
      (g := fun i ↦ (u.2.unop i).toOrderHom) (f := 𝟙 L.unop) (mem_strandSub_iff.1 x.2) h'
      (φ' := (Bridge.toCanonGamma.map (classLevels.map u).1).toFun)
      fun β c ↦ toCanonGamma_classIndex_map u β c).symm)

end CobordismProgram.Strands
