import Canon.CobordismGeneral.Values.Proofs.Forced.Vertex

/-!
# The mirrored configuration of a cancelling pair

With the first direction read backwards the configuration of a pair has its critical boxes at the
lower left and the upper right.  A map out of it with invertible regular and long boxes and idle
bottom and top has a surjective cap in its lower left box, which is a corner after a shift of the
cuts.

## Main definitions

* `CobordismGeneral.Values.mirrorRegion`: the mirrored configuration.
* `CobordismGeneral.Values.cornerShift`: the corner inside it.
* `CobordismGeneral.Values.mirroredLowerSlab`, `mirroredUpperSlab`, `mirroredMiddle`: its slabs.

## Main results

* `CobordismGeneral.Values.mirroredSlabs_spec`: the slabs of a mirrored configuration.
* `CobordismGeneral.Values.isSurjectiveCorner_cornerShift`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- The mirrored configuration: the second cut of direction zero is valid only on the lower slab,
the first only on the upper one. -/
def mirrorRegion : LowerSet (Local.Face 1 Local.pairIndex) :=
  Local.avoiding (k := Local.pairIndex) ({1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) ⊓
    Local.avoiding (k := Local.pairIndex) ({1} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) ⊓
    Local.avoiding (k := Local.pairIndex) ({2} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) ⊓
    Local.avoiding (k := Local.pairIndex) ({2} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3))

/-- A face with given vertices lies in the mirrored configuration when in each of the four
excluded boxes it misses a vertex. -/
theorem pairFace_mem_mirror {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h₁ : (∀ x, α.toOrderHom x ≠ 1) ∨ ((∀ x, β.toOrderHom x ≠ 0) ∨
      (∀ x, β.toOrderHom x ≠ 1) ∧ ∀ x, β.toOrderHom x ≠ 2))
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ((∀ x, β.toOrderHom x ≠ 2) ∨
      (∀ x, β.toOrderHom x ≠ 1) ∧ ∀ x, β.toOrderHom x ≠ 0)) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ mirrorRegion := by
  have not0 : ∀ {x : Fin 4}, (∀ q, α.toOrderHom q ≠ x) →
      ¬ ({x} : Finset (Fin 4)) ⊆ (Local.face (d := Local.Index.mk 1 (cellIndex a b))
        (pairFace α β)).1 0 := fun hx h => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h (Finset.mem_singleton_self _))
    exact hx q hq
  have not1 : ∀ {x : Fin 3} {s : Finset (Fin 3)}, x ∈ s → (∀ q, β.toOrderHom q ≠ x) →
      ¬ s ⊆ (Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β)).1 1 :=
    fun hs hx h => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h hs)
    exact hx q hq
  refine ⟨⟨⟨fun ⟨_, ha, hb⟩ => ?_, fun ⟨_, ha, hb⟩ => ?_⟩, fun ⟨_, ha, hb⟩ => ?_⟩,
    fun ⟨_, ha, hb⟩ => ?_⟩
  · rcases h₁ with h | h | ⟨h, -⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₁ with h | h | ⟨-, h⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₂ with h | h | ⟨h, -⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₂ with h | h | ⟨-, h⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]

/-- The shift of the cuts which carries the cuts of the corner to the first three. -/
abbrev shiftCuts : (⦋3⦌ : SimplexCategory) ⟶ ⦋3⦌ :=
  SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)

/-- The shift on the vertices of the index of a pair: the cuts of the first time shift. -/
abbrev shiftVertices : Local.pairIndex ⟶ Local.pairIndex := fun i => match i with
  | 0 => shiftCuts
  | 1 => 𝟙 _

/-- The index map of the shift. -/
abbrev shiftIndex : Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 Local.pairIndex :=
  Local.vertexIndex 1 shiftVertices

/-- Shifting a face shifts its cuts. -/
theorem shiftIndex_pairFace {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    shiftIndex ≫ pairFace α β = pairFace (α ≫ shiftCuts) β :=
  (Local.vertexIndex_comp 1 _ _).trans
    (congrArg (Local.vertexIndex 1) (funext fun i => by
      fin_cases i
      · rfl
      · exact Category.comp_id β))

/-- A shifted face of the corner lies in the mirrored configuration. -/
theorem face_shiftIndex_comp_mem {d : Local.Index 2} (g : Local.Index.mk 1 Local.pairIndex ⟶ d)
    (hg : Local.face g ∈ Local.pairCorner) :
    Local.face (shiftIndex ≫ g) ∈ mirrorRegion := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hg
  have mem0 : ∀ x, x ∈ (Local.face (shiftIndex ≫ g)).1 0 →
      ∃ y : Fin 4, y ∈ (Local.face g).1 0 ∧ shiftCuts.toOrderHom y = x := fun x hx => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
  have mem1 : (Local.face (shiftIndex ≫ g)).1 1 ⊆ (Local.face g).1 1 := fun x hx => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩
  have lab : (Local.face (shiftIndex ≫ g)).2 = (Local.face g).2 := by
    change Local.labels (shiftIndex ≫ g) = Local.labels g
    rw [show (shiftIndex ≫ g) = (⟨g.1, (shiftIndex ≫ g).2⟩ :
      Local.Index.mk 1 Local.pairIndex ⟶ d) from Prod.ext (Category.id_comp g.1) rfl]
    rfl
  have two : ∀ {s : Finset (Fin 3)}, (2 : Fin 3) ∈ s →
      ¬ s ⊆ (Local.face (shiftIndex ≫ g)).1 1 := fun hs h =>
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (h1 (mem1 (h hs)))
  have one : ∀ {s : Finset (Fin 3)}, (0 : Fin 3) ∈ s → ¬ (0 ∈ (Local.face (shiftIndex ≫ g)).2 ∧
      ({1} : Finset (Fin 4)) ⊆ (Local.face (shiftIndex ≫ g)).1 0 ∧
      s ⊆ (Local.face (shiftIndex ≫ g)).1 1) := fun hs ⟨hl, ha, hb⟩ => by
    obtain ⟨y, hy, e⟩ := mem0 1 (ha (Finset.mem_singleton_self _))
    have hy2 : y = 2 := (by decide : ∀ y : Fin 4, shiftCuts.toOrderHom y = 1 → y = 2) y e
    exact h2 ⟨lab ▸ hl, Finset.singleton_subset_iff.2 (hy2 ▸ hy),
      Finset.singleton_subset_iff.2 (mem1 (hb hs))⟩
  exact ⟨⟨⟨one (by decide), one (by decide)⟩, fun h => two (by decide) h.2.2⟩,
    fun h => two (by decide) h.2.2⟩

/-- **The corner inside the mirrored configuration**, along the shift of the cuts. -/
def cornerShift : (Local.part Local.pairCorner).toDiagram ⟶ (Local.part mirrorRegion).toDiagram :=
  Local.Sub.lift ((Local.part Local.pairCorner).ι ≫ Local.corepMap shiftIndex) _
    fun z => face_shiftIndex_comp_mem _ z.2

variable {Z : Local.Diagram 2}

/-- The values on the corner inside the mirrored configuration. -/
theorem cellValue_cornerShift (y : (mapSpace (Local.part mirrorRegion).toDiagram Z) _⦋0⦌)
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) {h} {h'} :
    cellValue ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌) y) α β h =
      cellValue y (α ≫ shiftCuts) β h' :=
  congrArg (fun t => (y.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext (shiftIndex_pairFace α β))

/-- The values at the two ends of a box in the second direction. -/
theorem map_snd_cellValue_const {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (y : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌) {a : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    {e : Fin 2} {c : Fin 3} (hc : β.toOrderHom e = c) {h} {h'} :
    (((diagramCells Z).obj (op ⦋a⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op ⦋0⦌)
        (cellValue y α β h) = cellValue y α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c) h' := by
  have he : SimplexCategory.const ⦋0⦌ ⦋1⦌ e ≫ β = SimplexCategory.const ⦋0⦌ ⦋2⦌ c := by
    rw [SimplexCategory.const_comp, hc]
  exact (map_snd_cellValue y _ (h' := he ▸ h')).trans (cellValue_congr y rfl he)

section Slabs

variable (y : (mapSpace (Local.part mirrorRegion).toDiagram Z) _⦋0⦌)

/-- The lower slab of a mirrored configuration. -/
def mirroredLowerSlab : (((diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))

/-- Its upper slab. -/
def mirroredUpperSlab : (((diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))

/-- Its middle level. -/
def mirroredMiddle : levelPoint (diagramCells Z) 3 :=
  cellValue y (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_mirror (by decide) (by decide))

/-- A triangle of the middle level. -/
theorem triangleOf_mirroredMiddle {i₀ i₁ i₂ : Fin 4} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) {hm'} :
    triangleOf (diagramCells Z) (mirroredMiddle y) i₀ i₁ i₂ =
      cellValue y (SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) hm' := by
  have e : SimplexCategory.mkOfLeComp i₀ (i₀ ⊔ i₁) (i₀ ⊔ i₁ ⊔ i₂) le_sup_left le_sup_left ≫
      𝟙 ⦋3⦌ = SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂ := by
    rw [Category.comp_id]
    simp [sup_of_le_right h₀₁, sup_of_le_right h₁₂]
  exact (map_fst_cellValue y _ (h' := e.symm ▸ hm')).trans (cellValue_congr y e rfl)

/-- **The slabs of a mirrored configuration.**  When the regular boxes and the long box are
invertible and the bottom of the lower left and the top of the upper right box idle, the two slabs
over the middle level have invertible outer boxes and composite and idle edges. -/
theorem mirroredSlabs_spec
    (hright : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hleft : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hlong : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    {x₁ x₂ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂)) :
    (((diagramCells Z) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        (mirroredLowerSlab y) = triangleOf (diagramCells Z) (mirroredMiddle y) 0 2 3 ∧
    (((diagramCells Z) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
        (mirroredUpperSlab y) = triangleOf (diagramCells Z) (mirroredMiddle y) 0 1 3 ∧
    SSet.π₀.mk (edgeOf (diagramCells Z) ((((diagramCells Z) _⦋2⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (mirroredLowerSlab y)) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁) ∧
    SSet.π₀.mk (edgeOf (diagramCells Z) ((((diagramCells Z) _⦋2⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (mirroredUpperSlab y)) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂) ∧
    ((HoArrow.ofEdge (mirroredLowerSlab y)).map ((diagramCells Z).δ 0)).IsIso ∧
    ((HoArrow.ofEdge (mirroredUpperSlab y)).map ((diagramCells Z).δ 2)).IsIso ∧
    ∃ r : HoArrow ((diagramCells Z) _⦋1⦌),
      HoArrow.IsComposite ((HoArrow.ofEdge (mirroredLowerSlab y)).map ((diagramCells Z).δ 1))
        ((HoArrow.ofEdge (mirroredUpperSlab y)).map ((diagramCells Z).δ 1)) r ∧ r.IsIso := by
  have side : ∀ {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {hm} (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 4} {hij} {hm'},
      θ ≫ α = SimplexCategory.mkOfLe (n := 3) i j hij →
        (HoArrow.ofEdge (cellValue y α β hm)).map ((diagramCells Z).map θ.op) =
          HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) i j hij) β hm') :=
    fun {α β hm} θ {i j hij hm'} e => (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge
      ((map_fst_cellValue y θ (h' := e.symm ▸ hm')).trans (cellValue_congr y e rfl)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3
    (by decide)) (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))),
    ?_, hlong⟩
  · exact ((map_snd_cellValue_const y (c := 1) rfl
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans
      (triangleOf_mirroredMiddle y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide))).symm)
  · exact ((map_snd_cellValue_const y (c := 1) rfl
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans
      (triangleOf_mirroredMiddle y (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide))).symm)
  · exact (Eq.trans (congrArg SSet.π₀.mk ((congrArg (levelMap _)
      (map_snd_cellValue_const y (c := 0) rfl
      (h' := pairFace_mem_mirror (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem_mirror (by decide) (by decide))).trans
        (cellValue_congr y (by decide) rfl)))) hbottom)
  · exact (Eq.trans (congrArg SSet.π₀.mk ((congrArg (levelMap _)
      (map_snd_cellValue_const y (c := 2) rfl
      (h' := pairFace_mem_mirror (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem_mirror (by decide) (by decide))).trans
        (cellValue_congr y (by decide) rfl)))) htop)
  · exact (Eq.mpr (congrArg HoArrow.IsIso (side (SimplexCategory.δ (0 : Fin 3)) (i := 2) (j := 3)
      (hij := by decide) (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide))) hright)
  · exact (Eq.mpr (congrArg HoArrow.IsIso (side (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1)
      (hij := by decide) (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide))) hleft)
  · have h := HoArrow.isComposite_of_triangle (X := (diagramCells Z) _⦋1⦌)
      (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
        (pairFace_mem_mirror (by decide) (by decide)))
    have part : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {hm}, HoArrow.ofEdge ((((diagramCells Z) _⦋1⦌).map θ.op).app
        (op ⦋0⦌) (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
          (pairFace_mem_mirror (by decide) (by decide)))) = HoArrow.ofEdge (cellValue y
            (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) θ hm) :=
      fun θ {hm} => congrArg HoArrow.ofEdge ((map_snd_cellValue y θ
        (h' := (Category.comp_id θ).symm ▸ hm)).trans (cellValue_congr y rfl (Category.comp_id θ)))
    unfold mirroredLowerSlab mirroredUpperSlab
    erw [side (SimplexCategory.δ (1 : Fin 3)) (i := 0) (j := 3) (hij := by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide),
      side (SimplexCategory.δ (1 : Fin 3)) (i := 0) (j := 3) (hij := by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide)]
    rw [← part (SimplexCategory.δ (2 : Fin 3)), ← part (SimplexCategory.δ (0 : Fin 3)),
      ← part (SimplexCategory.δ (1 : Fin 3))]
    exact h

/-- The first box of the lower slab is the shifted corner. -/
theorem δ_mirroredLowerSlab_eq_cornerBox :
    (((diagramCells Z).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (mirroredLowerSlab y) =
      cornerBox ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌) y) :=
  ((map_fst_cellValue y (SimplexCategory.δ (2 : Fin 3))
    (h' := pairFace_mem_mirror (by decide) (by decide))).trans
    (cellValue_congr y (by decide) rfl)).trans
      (cellValue_cornerShift y _ _ (h' := pairFace_mem_mirror (by decide) (by decide))).symm

/-- The first triangle of the middle level is the top of the shifted corner. -/
theorem triangleOf_mirroredMiddle_eq_cornerTop :
    triangleOf (diagramCells Z) (mirroredMiddle y) 0 1 2 =
      cornerTop ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌) y) :=
  ((triangleOf_mirroredMiddle y (by decide) (by decide)
    (hm' := pairFace_mem_mirror (by decide) (by decide))).trans
    (cellValue_congr y (by decide) rfl)).trans
      (cellValue_cornerShift y _ _ (h' := pairFace_mem_mirror (by decide) (by decide))).symm

end Slabs

/-- **A mirrored configuration gives a surjective corner.**  The regular boxes are those at the
lower right and the upper left, the idle edges the bottom of the lower left and the top of the
upper right box. -/
theorem isSurjectiveCorner_cornerShift (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace (Local.part mirrorRegion).toDiagram Z) _⦋0⦌)
    (hright : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hleft : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hlong : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    {x₁ x₂ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂)) :
    IsSurjectiveCorner hZ ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌) y) := by
  obtain ⟨hU, hV, hb, ht, hA, hB, r, hr, hri⟩ :=
    mirroredSlabs_spec y hright hleft hlong hbottom htop
  have key := hasSurjectiveCap_of_mirroredSlabs (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (fun i => rlp_map_column hF hZ _ (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
    hU hV hb ht hA hB hr hri
  rwa [δ_mirroredLowerSlab_eq_cornerBox, triangleOf_mirroredMiddle_eq_cornerTop] at key

end CobordismGeneral.Values

end
