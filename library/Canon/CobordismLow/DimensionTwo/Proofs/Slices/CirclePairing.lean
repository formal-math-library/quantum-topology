import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Circle
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.CobordismLow.Structured.Proofs.Opens.Relabel

/-!
# The upper elbow as a coloured pairing

The upper half of the cut circle is a curve from two points, told apart by the side of the axis
on which they lie, to no point: a pairing.  With the stereographic coordinate as real colour it is
one map out of the diagram of a pairing, and with any colours along the line it is that map
followed by reading the line along them; these are the upper halves of the coloured circles.

## Main definitions

* `CobordismLow.Slices.halfElbow l`: a half of the cut circle with real colours.
* `CobordismLow.Slices.lineElbow`, `lineEnds`: the upper elbow with real colours and its two ends.
* `CobordismLow.Slices.linePairing`: its map out of the diagram of a pairing.
* `CobordismLow.Slices.circleVertex g`: a coloured circle as a vertex.

## Main results

* `CobordismLow.Slices.map_circleVertex_upper`: the upper edge of a coloured circle.
* `CobordismLow.Slices.isHomotopic_precomp_linePairing`: a pairing with turning colours may be
  replaced by the plain one.
-/

open CategoryTheory Limits Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y]

/-- A map of indices followed by the map of a vertex is the map of the image of the vertex. -/
theorem corepMap_elementMap {N : ℕ} {F : Local.Diagram N} {d d' : Local.Index N} (f : d ⟶ d')
    (x : (F.obj d) _⦋0⦌) :
    Local.corepMap f ≫ elementMap x = elementMap ((F.map f).app _ x) := by
  ext e l u
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f u) l) _).trans ?_
  exact congrArg ((F.map u).app l) (NatTrans.naturality_apply (F.map f) _ x)

/-- A half of the cut circle, coloured by its stereographic coordinate from the pole off it. -/
def halfElbow (l : Fin 2) :
    StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1 (fun _ ↦ 1) ⦋0⦌ :=
  Opens.mapValue (D := colouredFrameType (TopologicalSimplex (⦋0⦌ : SimplexCategory).len × ℝ))
    (E := colouredFrameType ℝ)
    ⟨fun v ↦ (v.1, v.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩
    (elbowLine ⦋0⦌ l) fun p ↦ ⟨(((elbowLine ⦋0⦌ l).str : TangentField
      (colouredFrameType (TopologicalSimplex (⦋0⦌ : SimplexCategory).len × ℝ)) _).isAdmissible p).1,
        trivial⟩

/-- The upper elbow coloured by its stereographic coordinate. -/
abbrev lineElbow : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1 (fun _ ↦ 1) ⦋0⦌ :=
  halfElbow 1

/-- The source of the upper elbow. -/
abbrev lineMiddle : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1 (fun _ ↦ 0) ⦋0⦌ :=
  lineElbow.reindex some (fun _ ↦ (SimplexCategory.δ (n := 0) 1).toOrderHom) (𝟙 _)

/-- The sources of the upper elbow are off the axis. -/
theorem ne_zero_of_mem_lineMiddle {p : Point 1 (⦋0⦌ : SimplexCategory).len}
    (hp : p ∈ lineMiddle.family.total) : p.1.1 0 ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := lineMiddle.family.isBordismFamily_total.mem_box p hp 0
  change 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < p.1.2 0 at h₁
  change p.1.2 0 < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 at h₂
  intro h0
  have hc : p.1.1 0 ^ 2 + p.1.2 0 ^ 2 = 1 :=
    (mem_circlePart_of_mem_reindex (a := ⦋0⦌) (mem_iUnion.2
      ⟨0, (by
        obtain ⟨β, -, γ, -, h⟩ := mem_iUnion.1 hp
        simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at h
        obtain rfl : γ = 0 := Subsingleton.elim _ _
        exact h)⟩ : p ∈ ((circleCurve _).reindex some (fun _ ↦ shortEdge 1) (𝟙 _)).total)).2
  norm_num at h₁ h₂
  rw [h0] at hc
  nlinarith

/-- The side of the axis on which a source lies. -/
def lineSide (p : lineMiddle.family.total) : Bool := decide (0 < p.1.1.1 0)

/-- The side is locally constant. -/
theorem isLocallyConstant_lineSide : IsLocallyConstant lineSide := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun b ↦ ?_
  have hc : Continuous fun p : lineMiddle.family.total ↦ p.1.1.1 0 := by fun_prop
  cases b
  · have e : lineSide ⁻¹' {false} = (fun p : lineMiddle.family.total ↦ p.1.1.1 0) ⁻¹' Iio 0 := by
      ext p
      simp only [lineSide, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt,
        mem_Iio]
      exact ⟨fun h ↦ h.lt_of_ne (ne_zero_of_mem_lineMiddle p.2), le_of_lt⟩
    rw [e]
    exact isOpen_Iio.preimage hc
  · have e : lineSide ⁻¹' {true} = (fun p : lineMiddle.family.total ↦ p.1.1.1 0) ⁻¹' Ioi 0 := by
      ext p
      simp [lineSide]
    rw [e]
    exact isOpen_Ioi.preimage hc

/-- The positive side first, the negative second. -/
def sideLabel (_ : Fin 1) (b : Bool) : Option (Fin 2) := some (cond b 0 1)

/-- The two sources of the upper elbow, with a label each. -/
def lineEnds : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 2 (fun _ ↦ 0) ⦋0⦌ :=
  ⟨Opens.relabelFamily lineMiddle.family lineSide sideLabel isLocallyConstant_lineSide,
    (fieldStructure (colouredFrameType ℝ)).pull
      (Opens.isOpenPullback_relabelFamily isLocallyConstant_lineSide) lineMiddle.str⟩

/-- The empty target of the upper elbow. -/
def lineUnit : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 0 (fun _ ↦ 0) ⦋0⦌ :=
  lineElbow.reindex (fun _ ↦ none) (fun _ ↦ (SimplexCategory.δ (n := 0) 0).toOrderHom) (𝟙 _)

/-- The upper elbow as a vertex. -/
abbrev lineArrowVertex :
    ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌ := lineElbow

/-- The two ends as a vertex. -/
abbrev lineEndsVertex :
    ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌ := lineEnds

/-- No point as a vertex. -/
abbrev lineUnitVertex :
    ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌ := lineUnit

/-- The source of the upper elbow is the fold of its two ends. -/
theorem map_lineElbow_source :
    ((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 1)).app _ lineArrowVertex =
      ((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.foldTwo).app _ lineEndsVertex := by
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun _ _ _ ↦ rfl
  show (timeParam p ∈ _ ∧ ∃ γ, _) ↔ (timeParam p ∈ _ ∧ ∃ γ, _)
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
  constructor
  · rintro ⟨hbox, γ, -, hγ⟩
    have hm : p ∈ lineMiddle.family.part 0 := by
      refine ⟨?_, 0, rfl, ?_⟩
      · exact hbox
      · simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
        obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact hγ
    refine ⟨hbox, cond (lineSide ⟨p, lineMiddle.family.mem_total_of_mem_part hm⟩) (0 : Fin 2)
      (1 : Fin 2), ?_, 0, hm,
      rfl⟩
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases lineSide ⟨p, lineMiddle.family.mem_total_of_mem_part hm⟩ <;> rfl
  · rintro ⟨hbox, γ, -, δ, hδ, -⟩
    obtain ⟨-, ε, -, hε⟩ := hδ
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at hε
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : ε = 0 := Subsingleton.elim _ _
    exact ⟨hbox, (0 : Fin 1), rfl, hε⟩

/-- The target of the upper elbow is no point. -/
theorem map_lineElbow_target :
    ((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 0)).app _ lineArrowVertex =
      ((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app _
        lineUnitVertex := by
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun _ _ _ ↦ rfl
  show (timeParam p ∈ _ ∧ ∃ γ, _) ↔ (timeParam p ∈ _ ∧ ∃ γ, _)
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
  refine ⟨fun h ↦ False.elim ?_, fun ⟨_, γ, _⟩ ↦ γ.elim0⟩
  obtain ⟨hbox, γ, -, hγ⟩ := h
  have h₁ := (hbox 0).1
  change 5 / 2 * ((1 + 1 : ℕ) : ℝ) - 3 < p.1.2 0 at h₁
  obtain ⟨-, δ, -, hδ⟩ : p ∈ (elbowLine ⦋0⦌ 1).family.part γ := hγ
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at hδ
  have h₂ := (abs_le.1 (abs_le_one_of_mem_circlePart hδ).2).2
  norm_num at h₁
  linarith

/-- **The upper elbow with real colours, as a map out of the diagram of a pairing.** -/
def linePairing : DimensionOne.dualBase ⟶ Opens.fieldBord (colouredFrameType ℝ) :=
  pushout.desc (elementMap lineArrowVertex)
    (coprod.desc (elementMap lineEndsVertex) (elementMap lineUnitVertex))
    (coprod.hom_ext
      ((coprod.inl_desc_assoc _ _ _).trans ((corepMap_elementMap _ _).trans
        ((congrArg elementMap map_lineElbow_source).trans
          ((corepMap_elementMap _ _).symm.trans ((congrArg (_ ≫ ·) (coprod.inl_desc _ _).symm).trans
            (coprod.inl_map_assoc _ _ _).symm)))))
      ((coprod.inr_desc_assoc _ _ _).trans ((corepMap_elementMap _ _).trans
        ((congrArg elementMap map_lineElbow_target).trans
          ((corepMap_elementMap _ _).symm.trans ((congrArg (_ ≫ ·) (coprod.inr_desc _ _).symm).trans
            (coprod.inr_map_assoc _ _ _).symm))))))

/-- **The pairing with colours along the line has, in every theory, the value of the plain pairing
with the colour at zero.** -/
theorem isHomotopic_precomp_linePairing (h : C(ℝ, Y)) (G : Local.Diagram 1) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (linePairing ≫ recolour h) G)
      (Canon.mapSpace.precomp (linePairing ≫ recolour (ContinuousMap.const ℝ (h 0))) G) := by
  rw [Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  exact Canon.IsHomotopic.postcomp (isHomotopic_precomp_recolour_line h G) _

/-- A coloured circle as a vertex. -/
def circleVertex (g : C(UnitCircle, Y)) :
    ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 2)) _⦋0⦌ :=
  circleColoured (a := ⦋0⦌) (g.comp ⟨Prod.snd, continuous_snd⟩)

/-- The upper edge of the cut of a circle. -/
def upperEdge : DimensionOne.Index.mk 1 2 ⟶ DimensionOne.Index.mk 1 1 :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge 1))

/-- **The upper edge of a coloured circle is the line elbow with the colours along it.** -/
theorem map_circleVertex_upper (g : C(UnitCircle, Y)) :
    ((Opens.fieldBord (colouredFrameType Y)).map upperEdge).app _ (circleVertex g) =
      ((recolour (g.comp (circlePoint 1))).app _).app _ lineArrowVertex := by
  rw [Opens.fieldBord_map_apply]
  have e : (Bridge.toCanonGamma.map upperEdge.1).toFun = (some : Fin 1 → Option (Fin 1)) :=
    funext fun i : Fin 1 ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  show (circleColoured (a := ⦋0⦌) (g.comp ⟨Prod.snd, continuous_snd⟩)).reindex
    (Bridge.toCanonGamma.map upperEdge.1).toFun (fun _ ↦ shortEdge 1) (𝟙 _) = _
  rw [e]
  refine (reindex_circleColoured (g.comp ⟨Prod.snd, continuous_snd⟩) 1).trans ?_
  rfl

end CobordismLow.Slices
