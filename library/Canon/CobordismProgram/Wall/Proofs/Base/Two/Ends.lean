import Canon.CobordismProgram.Wall.Proofs.Line.Crossing
import Canon.CobordismProgram.Wall.Proofs.Line.RisingPoints
import Canon.CobordismProgram.Wall.Proofs.Sides.Evaluation
import Canon.CobordismProgram.Wall.Proofs.Base.SideTilts

/-!
# The ends of the crossing interval

At an object a bordism in one direction has no point on the wall, as the times are submersive
there and it crosses the wall keeping them.  The two ends of the crossing interval lie on the two
sides of the wall, and on its side each is in the component of the translated point: both are one
point increasing in time, and the space of such points is connected.

## Main definitions

* `CobordismProgram.Walls.endSign j`: the side of an end.
* `CobordismProgram.Walls.crossingEndSide j`: an end on its side.

## Main results

* `CobordismProgram.Walls.wallCoord_ne_zero_of_object`
* `CobordismProgram.Walls.π₀_mk_crossingEndSide`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Local.Index Local.Sub objectIndex Opens.value Opens.fieldBord)
open CobordismLow.DimensionOne (vertexIndex)
open CobordismGeneral.DimensionZero (bordDiagram pointsHom)
open CobordismProgram.Strands

noncomputable section

namespace CobordismProgram.Walls

/-- **An object in one direction has no point on the wall.** -/
theorem wallCoord_ne_zero_of_object {D : FieldType 1} {m : ℕ} {k : Fin 1 → ℕ} (hk : k 0 = 0)
    {a : SimplexCategory} (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsTransverse σ.family) (p : σ.family.total) : wallCoord p.1.1 ≠ 0 := fun h0 ↦ by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hbox := (σ.family.isBordismFamily β).mem_box p.1 hβ 0
  rw [show Fin.last (k 0) = 0 from Fin.ext hk] at hbox
  have hij : p.1.1.2 0 ∈ Icc ((σ.family.intervals 0).lo 0 p.1.2)
      ((σ.family.intervals 0).hi 0 p.1.2) := Ioo_subset_Icc_self hbox
  obtain ⟨e, he, he0, het⟩ := (h p.1 p.2 h0).2 0 0 hij
  obtain ⟨v, hv, hvw⟩ := σ.family.isBordismFamily_total.submersive p.1 p.2 0 0 hij 1
  obtain ⟨hdim, -⟩ := σ.family.finrank_verticalTangent_total p.2
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : verticalTangent σ.family.total p.1)
    fun e' ↦ by simpa [show v = 0 from congrArg Subtype.val e'] using hvw 0 le_rfl).1 hdim ⟨e, he⟩
  have hcv : c • v = e := congrArg Subtype.val hc
  have hc0 : c = 0 := by
    have h2 := congrFun (congrArg Prod.snd hcv) 0
    simpa [hvw 0 le_rfl, het 0 le_rfl] using h2
  exact he0 (by rw [← hcv, hc0, zero_smul]; rfl)

/-- **Curves increasing in time with one point in the middle form one component.** -/
theorem π₀_mk_eq_of_middle_point
    (z z' : (risingSub.toDiagram.obj (objectIndex 1)) _⦋0⦌) (v v' : ℕ → ℝ)
    (hv : ∃ N, ∀ i, N ≤ i → v i = 0) (hv' : ∃ N, ∀ i, N ≤ i → v' i = 0)
    (hz : ∀ p : Point 0 0, p ∈ (middleSlice (Line.isIncreasing_val z) (fun i : Fin 0 ↦
      ((Line.plainIndex.obj (objectIndex 1)).2.unop i).len)).family.part (0 : Fin 1) ↔ p.1.1 = v)
    (hz' : ∀ p : Point 0 0, p ∈ (middleSlice (Line.isIncreasing_val z') (fun i : Fin 0 ↦
      ((Line.plainIndex.obj (objectIndex 1)).2.unop i).len)).family.part (0 : Fin 1) ↔
        p.1.1 = v') :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  let d := Line.plainIndex.obj (objectIndex 1)
  let u : ((CobordismLow.Local.corep (CobordismGeneral.DimensionZero.tupleIndex 1)).obj d) _⦋0⦌ :=
    (((𝟙 (objectIndex 1) : _ ⟶ _).1, ⟨fun i ↦ i.elim0⟩) :
      CobordismGeneral.DimensionZero.tupleIndex 1 ⟶ d)
  have key : ∀ (w : (risingSub.toDiagram.obj (objectIndex 1)) _⦋0⦌) (e : ℕ → ℝ)
      (he : ∃ N, ∀ i, N ≤ i → e i = 0),
      (∀ p : Point 0 0, p ∈ (middleSlice (Line.isIncreasing_val w) (fun i : Fin 0 ↦
        (d.2.unop i).len)).family.part (0 : Fin 1) ↔ p.1.1 = e) →
      SSet.π₀.mk w = SSet.π₀.mk ((Line.toRisingPlain.app (objectIndex 1)).app (op ⦋0⦌)
        ((CobordismGeneral.DimensionZero.pointHom.app d).app (op ⦋0⦌) u)) := fun w e he hw ↦ by
    let s : CobordismGeneral.DimensionZero.Sect 0 :=
      { toFun := ContinuousMap.const _ e
        exists_bound := he.imp fun N hN _ j hj ↦ hN j hj }
    have hs : ((pointsHom.app d).app (op ⦋0⦌) (u, s)) =
        (Line.middleHom (objectIndex 1)).app (op ⦋0⦌) w := by
      refine CobordismGeneral.DimensionZero.simplex_ext (funext fun β ↦ Set.ext fun p ↦ ?_)
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine Iff.trans ?_ (hw p).symm
      let x := (CobordismGeneral.DimensionZero.single (q := op ⦋0⦌) s).element
      change p ∈ ((bordDiagram.map u).app (op ⦋0⦌) x :
        StructuredFamily (framingStructure 0) 1 _ ⦋0⦌).family.part (0 : Fin 1) ↔ _
      rw [CobordismLow.Opens.gammaSpace_map_apply u x]
      have hl : CobordismGeneral.DimensionZero.parts x (0 : Fin 1) =
          ((CobordismGeneral.DimensionZero.single (q := op ⦋0⦌) s).enum 0).graph := rfl
      rw [CobordismGeneral.DimensionZero.enum_single] at hl
      have hg : ∀ q : Point 0 (⦋0⦌ : SimplexCategory).len,
          q ∈ CobordismGeneral.DimensionZero.parts x (0 : Fin 1) ↔ q.1.1 = e := fun q ↦ by
        rw [hl, CobordismGeneral.DimensionZero.Sect.mem_graph]
        exact eq_comm
      constructor
      · rintro ⟨-, γ, -, hp⟩
        obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).1 hp
      · exact fun h ↦ ⟨fun i ↦ i.elim0, (0 : Fin 1), rfl,
          (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).2 h⟩
    obtain ⟨y, hy⟩ := (Line.isWeakEquivalence_toRisingPlain_app (objectIndex 1)).bijective_mapπ₀.2
      (SSet.π₀.mk w)
    obtain ⟨y, rfl⟩ := y.mk_surjective
    have hw' := congrArg (SSet.mapπ₀ (Line.middleHom (objectIndex 1))) hy
    rw [← SSet.mapπ₀_comp_apply, Line.toRisingPlain_middleHom, SSet.mapπ₀_mk,
      SSet.mapπ₀_mk, ← hs] at hw'
    change SSet.π₀.mk y = _ at hw'
    have hu : SSet.π₀.mk ((pointsHom.app d).app (op ⦋0⦌) (u, s)) =
        SSet.π₀.mk ((CobordismGeneral.DimensionZero.pointHom.app d).app (op ⦋0⦌) u) := by
      let us : (CobordismGeneral.DimensionZero.pointsDiagram.obj d) _⦋0⦌ := (u, s)
      obtain ⟨x, hx⟩ := (CobordismGeneral.DimensionZero.isWeakEquivalence_zeroPoints_app
        d).bijective_mapπ₀.2 (SSet.π₀.mk us)
      obtain ⟨x, rfl⟩ := x.mk_surjective
      replace hx := (SSet.mapπ₀_mk (CobordismGeneral.DimensionZero.zeroPoints.app d) x).symm.trans
        hx
      have hxu : SSet.π₀.mk x = SSet.π₀.mk u := by
        let pr := CartesianMonoidalCategory.fst
          ((CobordismLow.Local.corep (CobordismGeneral.DimensionZero.tupleIndex 1)).obj d)
          CobordismGeneral.DimensionZero.sectSet
        exact (SSet.mapπ₀_mk pr _).symm.trans ((congrArg (SSet.mapπ₀ pr) hx).trans
          (SSet.mapπ₀_mk pr us))
      have h := (SSet.mapπ₀_mk (pointsHom.app d) _).symm.trans
        ((congrArg (SSet.mapπ₀ (pointsHom.app d)) hx).trans (SSet.mapπ₀_mk (pointsHom.app d) us))
      have h' := (congrArg (SSet.mapπ₀ (CobordismGeneral.DimensionZero.pointHom.app d)) hxu)
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
      exact h.symm.trans h'
    rw [← hy, hw', hu, SSet.mapπ₀_mk]
  exact (key z v hv hz).trans (key z' v' hv' hz').symm

/-- The side of an end of the crossing: negative at the first, positive at the last. -/
def endSign : Fin 2 → ℝ := ![-1, 1]

/-- The sign of an end is not zero. -/
theorem endSign_ne_zero (j : Fin 2) : endSign j ≠ 0 := by
  fin_cases j <;> simp [endSign]

/-- The index of an edge as that of the crossing interval. -/
def lineIndexIso : CobordismLow.DimensionOne.Index.mk 1 1 ≅ Wall.crossingIndex 0 where
  hom := (𝟙 _, Quiver.Hom.op fun i ↦
    eqToHom (by obtain rfl := Subsingleton.elim i 0; rfl))
  inv := (𝟙 _, Quiver.Hom.op fun i ↦
    eqToHom (by obtain rfl := Subsingleton.elim i 0; rfl))
  hom_inv_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rfl))
  inv_hom_id := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rfl))

/-- An end of the crossing interval among the framed bordisms. -/
def crossingEndFrames (j : Fin 2) :
    ((Opens.fieldBord (frameType 1 1)).obj (CobordismLow.DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
  ((Opens.fieldBord (frameType 1 1)).map
      (lineIndexIso.inv ≫ vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
    (Wall.sideCrossing 0).1

/-- The points of an end. -/
theorem mem_part_crossingEndFrames (j : Fin 2) {p : Point 1 0} :
    p ∈ (crossingEndFrames j : StructuredFamily (fieldStructure (frameType 1 1)) 1
        (fun _ ↦ 0) ⦋0⦌).family.part (0 : Fin 1) ↔
      p.1.1 = Pi.single 0 (p.1.2 0 - 1 / 2) ∧
        p.1.2 0 ∈ Ioo (![(0 : ℝ), 3 / 4] j) (![(1 : ℝ) / 4, 1] j) := by
  rw [crossingEndFrames, CobordismLow.Opens.fieldBord_map_apply]
  constructor
  · rintro ⟨hbox, γ, -, hp⟩
    refine ⟨((Wall.mem_part_sideCrossing 0).1 hp).1, ?_⟩
    have h := hbox 0
    fin_cases j <;> exact h
  · rintro ⟨hx, ht⟩
    have h01 : p.1.2 0 ∈ Ioo (0 : ℝ) 1 := by
      fin_cases j <;> simp at ht <;> constructor <;> linarith [ht.1, ht.2]
    refine ⟨fun i ↦ ?_, (0 : Fin 1), rfl, (Wall.mem_part_sideCrossing 0).2 ⟨?_, fun i ↦ ?_⟩⟩
    · obtain rfl := Subsingleton.elim i 0
      fin_cases j <;> exact ht
    · simpa using hx
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact h01

/-- The frame of an end increases in time. -/
theorem mem_risingSub_crossingEndFrames (j : Fin 2) :
    risingSub.Mem (d := CobordismLow.DimensionOne.Index.mk 1 0) (crossingEndFrames j) := by
  rw [crossingEndFrames, CobordismLow.Opens.fieldBord_map_apply]
  exact IsIncreasing.reindex Line.isStrandFamily_crossingFamily.increasing _ _ _

/-- An end lies on its side. -/
theorem mem_sideOf_crossingEndFrames (j : Fin 2) :
    (sideOf (frameType 1 1) (endSign j)).Mem (d := CobordismLow.DimensionOne.Index.mk 1 0)
      (crossingEndFrames j) :=
  fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨hx, ht⟩ := (mem_part_crossingEndFrames j).1 hβ
    change 0 < endSign j * p.1.1.1 0
    rw [hx, Pi.single_eq_same]
    fin_cases j <;> simp [endSign] at ht ⊢ <;> linarith [ht.1, ht.2]

/-- **An end of the crossing interval on its side.** -/
def crossingEndSide (j : Fin 2) :
    ((sideOf (frameType 1 1) (endSign j)).toDiagram.obj (objectIndex 1)) _⦋0⦌ :=
  ⟨crossingEndFrames j, mem_sideOf_crossingEndFrames j⟩

/-- **On its side an end is in the component of the translated point.** -/
theorem π₀_mk_crossingEndSide (j : Fin 2) :
    SSet.π₀.mk (crossingEndSide j) = SSet.π₀.mk (sidePoint 1 (endSign_ne_zero j)) := by
  refine (isWeakEquivalence_sideOf_ι_app (endSign_ne_zero j)
    (objectIndex 1)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  let z : (risingSub.toDiagram.obj (objectIndex 1)) _⦋0⦌ :=
    ⟨crossingEndFrames j, mem_risingSub_crossingEndFrames j⟩
  let z' : (risingSub.toDiagram.obj (objectIndex 1)) _⦋0⦌ :=
    ⟨(sidePoint 1 (endSign_ne_zero j)).1, fun p ↦ by
      change 0 < (Opens.value (sidePoint 1 (endSign_ne_zero j)).1 p 0).2 0
      rw [value_sidePoint]
      simp⟩
  suffices SSet.π₀.mk z = SSet.π₀.mk z' by
    have h := congrArg (SSet.mapπ₀ (risingSub.ι.app (objectIndex 1))) this
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact h
  have hsingle : ∀ c : ℝ, ∃ N, ∀ i, N ≤ i → (Pi.single 0 c : ℕ → ℝ) i = 0 :=
    fun c ↦ ⟨1, fun i hi ↦ Pi.single_eq_of_ne (by omega) _⟩
  refine π₀_mk_eq_of_middle_point z z'
    (Pi.single 0 ((![(0 : ℝ), 3 / 4] j + ![(1 : ℝ) / 4, 1] j) / 2 - 1 / 2))
    (Pi.single 0 (endSign j)) (hsingle _) (hsingle _) (fun p ↦ ?_) fun p ↦ ?_
  · refine (mem_part_middleSlice_iff _).trans ((mem_part_crossingEndFrames j).trans ?_)
    have e : centre (crossingEndFrames j : StructuredFamily (fieldStructure (frameType 1 1)) 1
        (fun _ ↦ 0) ⦋0⦌).family.intervals p.2 =
          (![(0 : ℝ), 3 / 4] j + ![(1 : ℝ) / 4, 1] j) / 2 := by
      rw [crossingEndFrames, CobordismLow.Opens.fieldBord_map_apply]
      fin_cases j <;> rfl
    refine ⟨fun h ↦ h.1.trans (by simp only [sheetPoint]; rw [e]), fun h ↦ ⟨?_, ?_⟩⟩
    · simp only [sheetPoint]
      rw [e]
      exact h
    · simp only [sheetPoint]
      rw [e]
      fin_cases j <;> norm_num
  · refine (mem_part_middleSlice_iff _).trans
      ((mem_part_translate_framesPoint (r := endSign j) 1).trans ?_)
    have e : centre (sidePoint 1 (endSign_ne_zero j)).1.family.intervals p.2 = ((0 : ℝ) + 1) / 2 :=
      rfl
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ ?_⟩⟩
    simp only [sheetPoint]
    rw [e]
    norm_num

end CobordismProgram.Walls
