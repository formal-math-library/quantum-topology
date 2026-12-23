import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading
import Canon.CobordismProgram.Wall.Proofs.Relative.CentredStep

/-!
# Readings at the new points of a step whose new points are centres

A step may ask its old condition only at some of the critical points, as along a wall.  As long as
its new points are centres, a quantity which can be read at critical data gives at the new points
a map to the singular simplices of the values, natural in faces and images.

## Main definitions

* `CobordismProgram.Relative.NewPointsAreCentres G₀`.
* `CobordismProgram.Relative.stepValues`, `stepReading`: the values at the new points.

## Main results

* `CobordismProgram.Relative.read_stepValues`, `stepReading_map`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (CriticalData labelType IsCriticalIn SymmetricJet ofJet criticalData
  criticalData_eq_ofJet chartJet chartJet_symm)
open CobordismGeneral.Generation (IsCentre IsCentredStep IsNewPoint IsReadable readAt readAt_eq
  readAt_piece continuous_readAt family isNewPoint_simplicial_iff isNewPoint_map_iff)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Relative

variable {n : ℕ}

/-- A point where the condition fails is a centre. -/
def NewPointsAreCentres {D : FieldType (n + 1)} (G₀ : Tower.PointProperty D) : Prop :=
  ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total),
      ¬ G₀ σ p → IsCentre σ p.1.1 p.1.2

variable {G₀ : Tower.PointProperty (labelType (n + 1))} {hG₀ : Tower.IsPointProperty G₀}
  {W : Sub (fieldBord (labelType (n + 1)))} (h : IsCentredStep hG₀ W)
  {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}

include h in
/-- The new points of a new family form a section over its parameters. -/
theorem exists_newSection (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L) :
    ∃ c : C(Canon.TopologicalSimplex L.unop.len, (family z.1).total),
      ∀ s, IsNewPoint G₀ L z.1 (c s).1 ∧ (c s).1.2 = s := by
  obtain ⟨p, hp⟩ := (h.isSiteMarking d).exists_point z.2
  obtain ⟨c, hc, hiff⟩ := h.exists_centre z.2.1 hp
  have hmem : ∀ s, IsNewPoint G₀ L z.1 (c s, s) := fun s ↦ (hiff _).2 rfl
  exact ⟨⟨fun s ↦ ⟨(c s, s), (hmem s).1⟩, (hc.prodMk continuous_id).subtype_mk _⟩,
    fun s ↦ ⟨hmem s, rfl⟩⟩

include h in
/-- A member has one new point. -/
theorem newPoint_eq {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (hz : W.Mem z)
    {p q : (family z).total} (hp : IsNewPoint G₀ L z p.1) (hq : IsNewPoint G₀ L z q.1)
    (hs : p.1.2 = q.1.2) : p = q := by
  obtain ⟨c, -, hiff⟩ := h.exists_centre hz hp
  exact Subtype.ext (Prod.ext
    (((hiff _).1 hp).trans ((congrArg c hs).trans ((hiff _).1 hq).symm)) hs)

variable {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
  {f : CriticalData (n + 1) → Y} (hcentre : NewPointsAreCentres G₀) (hf : IsReadable R f)
  (hR : ∀ {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (p : (family z).total),
      W.Mem z → IsNewPoint G₀ L z p.1 →
        IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)
  {P : Y → Prop} (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))

include hcentre hf hR hP in
/-- The values at the new points lie in the space of values. -/
theorem readAt_mem {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (hz : W.Mem z)
    {p : (family z).total} (hp : IsNewPoint G₀ L z p.1) :
    P (readAt f (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p) := by
  obtain ⟨c, hc, hcrit⟩ := (CobordismGeneral.Generation.isCentre_iff_exists_frameChart _ p).1
    (hcentre _ p hp.2)
  have hdata := hR p hz hp c hc hcrit
  refine (congrArg P (readAt_eq hf hc hcrit)).mpr ?_
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hdata ⊢
  exact hP ⟨chartJet c _, chartJet_symm hc.contDiffAt_snd _⟩ hdata

/-- The values at the new points, as maps of the parameters. -/
def stepValues (d : Index (n + 1)) :
    DimensionOne.SimplexReading (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0})
      {y // P y} where
  read L z :=
    { toFun := fun s ↦
        ⟨readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
          ((exists_newSection h z).choose s),
          readAt_mem hcentre hf hR hP z.2.1 ((exists_newSection h z).choose_spec s).1⟩
      continuous_toFun := (continuous_readAt hf (exists_newSection h z).choose.continuous
        (fun s ↦ hcentre _ _ ((exists_newSection h z).choose_spec s).1.2)
        fun s ↦ hR _ z.2.1 ((exists_newSection h z).choose_spec s).1).subtype_mk _ }
  read_map L L' g z := by
    refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
    set z' := (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).map g z with hz'
    obtain ⟨hnew, hs⟩ := (exists_newSection h z').choose_spec s
    refine (readAt_piece hf (Stage.isPiece_simplicial 0 g z.1) _ (hcentre _ _ hnew.2)).trans
      (congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)) ?_)
    refine newPoint_eq h z.2.1 ((isNewPoint_simplicial_iff hG₀ g z.1 _).1 hnew)
      ((exists_newSection h z).choose_spec _).1 ?_
    exact (congrArg (Canon.TopologicalSimplex.map g.unop) hs).trans
      ((exists_newSection h z).choose_spec _).2.symm

/-- The values at a new point. -/
theorem read_stepValues (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L)
    (p : (family z.1).total) (hp : IsNewPoint G₀ L z.1 p.1) :
    ((stepValues h hcentre hf hR hP d).read z p.1.2).1 =
      readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p :=
  congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _))
    (newPoint_eq h z.2.1 ((exists_newSection h z).choose_spec _).1 hp
      ((exists_newSection h z).choose_spec _).2)

/-- The values at the new points as singular simplices. -/
abbrev stepReading (d : Index (n + 1)) :
    (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of {y // P y}) :=
  Sites.readingMap (stepValues h hcentre hf hR hP d)

/-- An image of a new family which is new has the same values. -/
theorem stepReading_map {d' : Index (n + 1)} (g : d ⟶ d')
    (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L)
    (hz : ((fieldBord (labelType (n + 1))).map g).app L z.1 ∈
      (Sub.newPart (W := W) h.mem_of_simplicial d').obj L) :
    (stepReading h hcentre hf hR hP d').app L ⟨_, hz⟩ =
      (stepReading h hcentre hf hR hP d).app L z := by
  refine congrArg ((TopCat.of {y // P y}).toSSetObjEquiv L).symm
    (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨hnew, hs⟩ := (exists_newSection h ⟨_, hz⟩).choose_spec s
  obtain ⟨hmem, hold⟩ := (isNewPoint_map_iff hG₀ g z.1 _).1 hnew
  refine (readAt_piece hf (Stage.isPiece_map 0 g z.1) _ (hcentre _ _ hnew.2)).trans ?_
  exact congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _))
    (newPoint_eq h z.2.1 hold ((exists_newSection h z).choose_spec s).1
      (hs.trans ((exists_newSection h z).choose_spec s).2.symm))

end CobordismProgram.Relative
