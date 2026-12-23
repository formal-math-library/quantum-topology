import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.CosliceCategory
import Canon.FusionFieldTheory.Proofs.LaxCoslice.DiagonalArrows
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkedDecalage

/-!
# The coslice in a Segal space under the diagonal of the décalage

A marked space whose edges form a complete Segal space has a homotopy bicategory. For a mark `s`
and a map from the diagonal of the décalage at `s` to a Segal space `L`, the category under `s`
maps to the homotopy category of `L`: a lax triangle goes to the horizontal arrow of a triangle
followed by the vertical arrow of its cell.

## Main definitions and results

* `FusionFieldTheory.MarkedDecalage.cellArrow`, `triangleArrow`: the two kinds of arrows.
* `FusionFieldTheory.MarkedDecalage.cellArrow_comp_triangleArrow`: their exchange.
* `FusionFieldTheory.MarkedDecalage.realise`: the functor on the category under `s`.
-/

universe u

open CategoryTheory Simplicial Opposite

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.MarkedDecalage

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) {L : SimplicialObject SSet.{u}}
  (hL : IsSegalSpace L) (s : S) (φ : diagonalSpace (space σ s) ⟶ L)

variable {s}

/-- The object of an edge out of `s`. -/
def edgePoint (e : levelPoint W 1) (he : markAt σ e 0 = s) :
    HoPoint (isSegalSpace_space h s (op ⦋0⦌)) :=
  ⟨point (a := 0) e he⟩

/-- The edge under the object of an edge. -/
theorem forgetFunctor_edgePoint (e : levelPoint W 1) (he : markAt σ e 0 = s) :
    (forgetFunctor h s).obj (edgePoint h e he) = ⟨e⟩ :=
  congrArg HoPoint.mk (forget_point (a := 0) e he)

variable {e e' e'' : levelPoint W 1} (he : markAt σ e 0 = s) (he' : markAt σ e' 0 = s)
  (he'' : markAt σ e'' 0 = s)

/-- A cell between edges out of `s`, between their objects. -/
def cellLift (c : h.isPinned.Cell e e') : edgePoint h e he ⟶ edgePoint h e' he' :=
  ((bijective_forgetFunctor_map s h (edgePoint h e he) (edgePoint h e' he')).2
    (eqToHom (forgetFunctor_edgePoint h e he) ≫ c ≫
      eqToHom (forgetFunctor_edgePoint h e' he').symm)).choose

/-- The cell under its lift. -/
theorem forgetFunctor_map_cellLift (c : h.isPinned.Cell e e') :
    (forgetFunctor h s).map (cellLift h he he' c) =
      eqToHom (forgetFunctor_edgePoint h e he) ≫ c ≫
        eqToHom (forgetFunctor_edgePoint h e' he').symm :=
  ((bijective_forgetFunctor_map s h (edgePoint h e he) (edgePoint h e' he')).2 _).choose_spec

/-- The lift is the only morphism over its cell. -/
theorem eq_cellLift (c : h.isPinned.Cell e e') (w : edgePoint h e he ⟶ edgePoint h e' he')
    (hw : HoPoint.arrow ((forgetFunctor h s).map w) = HoPoint.arrow c) :
    w = cellLift h he he' c := by
  refine (bijective_forgetFunctor_map s h _ _).1 (HoPoint.arrow_injective (hw.trans ?_))
  rw [forgetFunctor_map_cellLift]
  exact (HoPoint.arrow_eqToHom_comp_comp_eqToHom (forgetFunctor_edgePoint h e he)
    (forgetFunctor_edgePoint h e' he').symm c).symm

variable {φ} in
/-- The object of `L` of an edge out of `s`. -/
abbrev edgeObject : HoPoint hL :=
  (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).obj (edgePoint h e he)

/-- The arrow of `L` of a cell between edges out of `s`. -/
def cellArrow (c : h.isPinned.Cell e e') :
    edgeObject h hL (φ := φ) he ⟶ edgeObject h hL (φ := φ) he' :=
  (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map (cellLift h he he' c)

/-- The arrows of cells compose. -/
theorem cellArrow_comp (c : h.isPinned.Cell e e') (c' : h.isPinned.Cell e' e'') :
    cellArrow h hL φ he he' c ≫ cellArrow h hL φ he' he'' c' =
      cellArrow h hL φ he he'' (c ≫ c') := by
  rw [cellArrow, cellArrow, cellArrow, ← Functor.map_comp]
  refine congrArg _ ((bijective_forgetFunctor_map s h _ _).1 ?_)
  simp [forgetFunctor_map_cellLift]

/-- The arrow of an identity cell is the identity. -/
theorem cellArrow_id : cellArrow h hL φ he he (𝟙 _) = 𝟙 (edgeObject h hL (φ := φ) he) := by
  rw [cellArrow, ← (verticalFunctor φ _ hL).map_id]
  refine congrArg _ ((bijective_forgetFunctor_map s h _ _).1 ?_)
  simp [forgetFunctor_map_cellLift]

variable {N : ℕ} {ω : levelPoint W N} {i j k l : Fin (N + 1)}

/-- The mark of the start of an edge of a simplex. -/
theorem markAt_edgeOf (hij : i ≤ j) (hi : markAt σ ω i = s) :
    markAt σ (edgeOf W ω i j) 0 = s := by
  rw [← hi]
  have hd : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  exact congrArg (markOf σ) ((congrArg (fun θ => levelMap θ (edgeOf W ω i j)) hd).trans
    (IsPinned.levelMap_edge_vertex ω hij).1)

/-- The mark of the first vertex of a triangle of a simplex. -/
theorem markAt_triangleOf (hi : markAt σ ω i = s) : markAt σ (triangleOf W ω i j k) 0 = s := by
  rw [← hi]
  exact congrArg (markOf σ) (IsPinned.levelMap_levelMap (SimplexCategory.const_comp _ _ _) ω)

/-- The point of the décalage of a triangle of a simplex. -/
def trianglePoint (hi : markAt σ ω i = s) : HoPoint (isSegalSpace_space h s (op ⦋1⦌)) :=
  ⟨point (a := 1) (triangleOf W ω i j k) (markAt_triangleOf hi)⟩

/-- Adjoining a first vertex to the ends of an edge gives two faces of a triangle. -/
theorem shiftHom_const :
    shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = SimplexCategory.δ (2 : Fin 3) ∧
      shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = SimplexCategory.δ (1 : Fin 3) := by
  constructor <;> decide

/-- The first end of the point of a triangle. -/
theorem endFunctor_trianglePoint_zero (hij : i ≤ j) (hi : markAt σ ω i = s) :
    (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) 0).obj
        (trianglePoint h (j := j) (k := k) hi) =
      edgePoint h (edgeOf W ω i j) (markAt_edgeOf hij hi) :=
  congrArg HoPoint.mk (levelMap_point _ _ _
    ((congrArg (fun θ => levelMap θ _) shiftHom_const.1).trans
      (IsPinned.levelMap_δ_two ω i j k)) _)

/-- The second end of the point of a triangle. -/
theorem endFunctor_trianglePoint_one (hij : i ≤ j) (hjk : j ≤ k) (hi : markAt σ ω i = s) :
    (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) 1).obj
        (trianglePoint h (j := j) (k := k) hi) =
      edgePoint h (edgeOf W ω i k) (markAt_edgeOf (hij.trans hjk) hi) :=
  congrArg HoPoint.mk (levelMap_point _ _ _
    ((congrArg (fun θ => levelMap θ _) shiftHom_const.2).trans
      (IsPinned.levelMap_δ_one ω hij hjk)) _)

/-- The arrow of `L` of a triangle with first vertex marked `s`. -/
def triangleArrow (hij : i ≤ j) (hjk : j ≤ k) (hi : markAt σ ω i = s) :
    edgeObject h hL (φ := φ) (markAt_edgeOf hij hi) ⟶
      edgeObject h hL (φ := φ) (markAt_edgeOf (hij.trans hjk) hi) :=
  horizontalArrowOf (φ := φ) hL (trianglePoint h (j := j) (k := k) hi)
    (endFunctor_trianglePoint_zero h hij hi) (endFunctor_trianglePoint_one h hij hjk hi)

/-- Triangle arrows compose along tetrahedra. -/
theorem triangleArrow_comp (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hi : markAt σ ω i = s) :
    triangleArrow h hL φ hij hjk hi ≫ triangleArrow h hL φ (hij.trans hjk) hkl hi =
      triangleArrow h hL φ hij (hjk.trans hkl) hi := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := tetrahedron_faces ω hij hjk hkl
  let τ := levelMap (IsPinned.tetrahedronMap i j k l) ω
  have hτ : markAt σ τ 0 = s := by
    rw [← hi]
    exact congrArg (markOf σ) (IsPinned.levelMap_levelMap (SimplexCategory.const_comp _ _ _) ω)
  have d : shiftHom (SimplexCategory.δ (2 : Fin 3)) = SimplexCategory.δ (3 : Fin 4) ∧
      shiftHom (SimplexCategory.δ (0 : Fin 3)) = SimplexCategory.δ (1 : Fin 4) ∧
      shiftHom (SimplexCategory.δ (1 : Fin 3)) = SimplexCategory.δ (2 : Fin 4) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide
  exact horizontalArrowOf_comp (φ := φ) (hL := hL) (point (a := 2) τ hτ)
    (levelMap_point _ τ hτ ((congrArg (fun θ => levelMap θ τ) d.1).trans h₃) _)
    (levelMap_point _ τ hτ ((congrArg (fun θ => levelMap θ τ) d.2.1).trans h₁) _)
    (levelMap_point _ τ hτ ((congrArg (fun θ => levelMap θ τ) d.2.2).trans h₂) _) _ _ _ _ _ _

/-- The arrow of a degenerate triangle is the identity. -/
theorem triangleArrow_self (hij : i ≤ j) (hi : markAt σ ω i = s) :
    triangleArrow h hL φ hij (le_refl j) hi = 𝟙 _ := by
  have hd : shiftHom (SimplexCategory.σ (0 : Fin 1)) ≫
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left =
        SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ j) le_sup_left le_sup_left := by
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe, shiftHom,
      shiftHomFun, sup_of_le_right hij] <;> rfl
  exact horizontalArrowOf_degenerate (φ := φ) (hL := hL)
    (edgePoint h (edgeOf W ω i j) (markAt_edgeOf hij hi))
    (levelMap_point _ _ _ (IsPinned.levelMap_levelMap hd ω) _) _ _

/-- Being a path arrow depends on the arrow alone. -/
theorem isPath_of_arrow_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} {f : p ⟶ q} {g : p' ⟶ q'}
    (e : HoPoint.arrow f = HoPoint.arrow g) (hg : HoPoint.IsPath g) : HoPoint.IsPath f := by
  obtain ⟨a, hs, ht, ha⟩ := hg
  exact ⟨a, hs.trans (congrArg HoArrow.src e).symm, ht.trans (congrArg HoArrow.tgt e).symm,
    ha.trans e.symm⟩

variable {M : ℕ} {ω' : levelPoint W M} {i' j' k' : Fin (M + 1)}

/-- **Exchange.** Cells between triangles commute with their arrows, if their last sides are
paths. -/
theorem cellArrow_comp_triangleArrow (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j')
    (hjk' : j' ≤ k') (hi : markAt σ ω i = s) (hi' : markAt σ ω' i' = s)
    (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : h.isPinned.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) (hβ : HoPoint.IsPath β) :
    cellArrow h hL φ (markAt_edgeOf hij hi) (markAt_edgeOf hij' hi') α ≫
        triangleArrow h hL φ hij' hjk' hi' =
      triangleArrow h hL φ hij hjk hi ≫ cellArrow h hL φ (markAt_edgeOf (hij.trans hjk) hi)
        (markAt_edgeOf (hij'.trans hjk') hi') (paste h.isPinned hij hjk hij' hjk' α β) := by
  obtain ⟨w, ⟨h₂, h₀⟩, -⟩ := h.isPinned.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  rw [paste_eq_face h.isPinned w h₂ h₀]
  have hp : HoPoint.IsPath (h.isPinned.face (SimplexCategory.δ (0 : Fin 3)) rfl rfl w) := by
    refine isPath_of_arrow_eq ?_ hβ
    rw [IsPinned.arrow_face, ← h₀, IsPinned.arrow_face]
  obtain ⟨u, hus, hut, hu⟩ := exists_arrow (s := s) h (markAt_triangleOf hi)
    (markAt_triangleOf hi') w hp
  obtain ⟨m, hm⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_space h s (op ⦋1⦌)) u
    (p := trianglePoint h (j := j) (k := k) hi) (q := trianglePoint h (j := j') (k := k') hi')
    hus hut
  have hend : ∀ (v : Fin 2) {x y : levelPoint W 1} {hx : markAt σ x 0 = s}
      {hy : markAt σ y 0 = s}
      (px : (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) v).obj
        (trianglePoint h (j := j) (k := k) hi) = edgePoint h x hx)
      (py : (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) v).obj
        (trianglePoint h (j := j') (k := k') hi') = edgePoint h y hy) (c : h.isPinned.Cell x y),
      (HoPoint.arrow w).map (W.map (shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op) =
        HoPoint.arrow c →
      eqToHom px.symm ≫ (endFunctor (isSegalSpace_space h s (op ⦋0⦌))
          (isSegalSpace_space h s (op ⦋1⦌)) v).map m ≫ eqToHom py = cellLift h hx hy c := by
    intro v x y hx hy px py c hc
    refine eq_cellLift h hx hy c _ (Eq.trans ?_ hc)
    refine (HoPoint.arrow_map (hZ' := h.isPinned.segal 1) ((forget σ s).app (op ⦋0⦌)) _).trans ?_
    rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, ← hu, ← hm]
    refine (congrArg (HoArrow.map _) (HoPoint.arrow_map _ m)).trans ?_
    exact (HoArrow.map_map _ _ _).trans ((congrArg (fun t => (HoPoint.arrow m).map t)
      ((forget σ s).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).trans
        (HoArrow.map_map _ _ _).symm)
  have e₀ := hend 0 (endFunctor_trianglePoint_zero h hij hi)
    (endFunctor_trianglePoint_zero h hij' hi') α (by
      rw [← h₂, IsPinned.arrow_face, shiftHom_const.1])
  have e₁ := hend 1 (endFunctor_trianglePoint_one h hij hjk hi)
    (endFunctor_trianglePoint_one h hij' hjk' hi')
    (h.isPinned.face _ (IsPinned.levelMap_δ_one ω hij hjk)
      (IsPinned.levelMap_δ_one ω' hij' hjk') w) (by
      rw [IsPinned.arrow_face, shiftHom_const.2])
  have ex := vertical_comp_horizontal (hY₀ := isSegalSpace_space h s (op ⦋0⦌)) (hL := hL) φ m
  rw [cellArrow, cellArrow, ← e₀, ← e₁, triangleArrow, triangleArrow, horizontalArrowOf,
    horizontalArrowOf]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% ex]

section Realise

variable (hpath : ∀ {x y : levelPoint W 1} (c : h.isPinned.Cell x y) [IsIso c],
  HoPoint.IsPath c)

variable {a b c : MarkedBicat h} {o : MarkedBicat h}

/-- The mark of the start of an arrow out of `o`. -/
theorem markAt_start (ho : o.mark = s) (f : MarkedArr h o a) : markAt σ f.edge 0 = s :=
  (markAt_self f).1.trans ho

/-- The mark of the first vertex of the chosen triangle. -/
theorem markAt_filler (ho : o.mark = s) (f : MarkedArr h o a) (g : MarkedArr h a b) :
    markAt σ (filler f g) 0 = s :=
  (markAt_eq_of_cell (by decide) (fillerFirst f g).hom).1.trans ho

/-- The arrow of composing with an edge. -/
def composeArrow (ho : o.mark = s) (f : MarkedArr h o a) (g : MarkedArr h a b) :
    edgeObject h hL (φ := φ) (markAt_start h ho f) ⟶
      edgeObject h hL (φ := φ) (markAt_start h ho (compArr f g)) :=
  cellArrow h hL φ _ (markAt_edgeOf (by decide) (markAt_filler h ho f g)) (fillerFirst f g).inv ≫
    triangleArrow h hL φ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (markAt_filler h ho f g)

include hpath in
/-- Composing after a cell, read in any triangle over the two edges. -/
theorem cellArrow_comp_composeArrow (ho : o.mark = s) {f : MarkedArr h o a}
    {g : MarkedArr h a b} (hij : i ≤ j) (hjk : j ≤ k) (hi : markAt σ ω i = s)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge)
    [IsIso β] :
    cellArrow h hL φ (markAt_edgeOf hij hi) (markAt_start h ho f) α ≫
        composeArrow h hL φ ho f g =
      triangleArrow h hL φ hij hjk hi ≫
        cellArrow h hL φ (markAt_edgeOf (hij.trans hjk) hi) (markAt_start h ho (compArr f g))
          (bracket hij hjk α β) := by
  have : IsIso (β ≫ (fillerSecond f g).inv) := IsIso.comp_isIso
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (cellArrow_comp h hL φ _ _ _ _ _)).trans ?_)
  exact cellArrow_comp_triangleArrow h hL φ hij hjk _ _ hi (markAt_filler h ho f g) _ _
    (hpath _)

include hpath in
/-- Composing with an edge after a cell is composing before the whiskered cell. -/
theorem cellArrow_composeArrow (ho : o.mark = s) {f f' : MarkedArr h o a}
    (φ' : f.point ⟶ f'.point) {g g' : MarkedArr h a b} (ψ : g.point ⟶ g'.point) [IsIso ψ] :
    cellArrow h hL φ (markAt_start h ho f) (markAt_start h ho f') φ' ≫
        composeArrow h hL φ ho f' g' =
      composeArrow h hL φ ho f g ≫ cellArrow h hL φ (markAt_start h ho (compArr f g))
        (markAt_start h ho (compArr f' g')) (horCell φ' ψ) := by
  have hfill := markAt_filler h ho f g
  have : IsIso ((fillerSecond f g).hom ≫ ψ) := IsIso.comp_isIso
  have key := cellArrow_comp_composeArrow h hL φ hpath ho (f := f') (g := g')
    (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) hfill
    ((fillerFirst f g).hom ≫ φ') ((fillerSecond f g).hom ≫ ψ)
  refine Eq.trans ?_ ((congrArg (cellArrow h hL φ (markAt_start h ho f)
    (markAt_edgeOf (by decide) hfill) (fillerFirst f g).inv ≫ ·) key).trans
      (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (cellArrow_comp h hL φ _ _ _ _ _).symm
  exact congrArg (cellArrow h hL φ _ _) (Iso.inv_hom_id_assoc (fillerFirst f g) φ').symm

include hpath in
/-- Composing with two edges is composing with their composite. -/
theorem composeArrow_comp (ho : o.mark = s) (f : MarkedArr h o a) (g : MarkedArr h a b)
    (g' : MarkedArr h b c) :
    composeArrow h hL φ ho f g ≫ composeArrow h hL φ ho (compArr f g) g' =
      composeArrow h hL φ ho f (compArr g g') ≫ cellArrow h hL φ _ _ (assocIso f g g').inv := by
  obtain ⟨t, ⟨A⟩, ⟨B⟩, ⟨D⟩⟩ := exists_threeFiller f g g'
  have h01 : (0 : Fin 5) ≤ 1 := by decide
  have h12 : (1 : Fin 5) ≤ 2 := by decide
  have h23 : (2 : Fin 5) ≤ 3 := by decide
  have ht : markAt σ t 0 = s := (markAt_eq_of_cell h01 A.hom).1.trans ho
  have hA : IsIso A.hom := inferInstance
  have hB : IsIso B.hom := inferInstance
  have hD : IsIso D.hom := inferInstance
  have := isIso_bracket (hij := h12) (hjk := h23) B.hom D.hom
  have e : cellArrow h hL φ (markAt_edgeOf h01 ht) (markAt_start h ho f) A.hom ≫
      cellArrow h hL φ (markAt_start h ho f) (markAt_edgeOf h01 ht) A.inv = 𝟙 _ :=
    (cellArrow_comp h hL φ _ _ _ _ _).trans
      ((congrArg (cellArrow h hL φ _ _) A.hom_inv_id).trans (cellArrow_id h hL φ _))
  have e' : cellArrow h hL φ (markAt_start h ho f) (markAt_edgeOf h01 ht) A.inv ≫
      cellArrow h hL φ (markAt_edgeOf h01 ht) (markAt_start h ho f) A.hom = 𝟙 _ :=
    (cellArrow_comp h hL φ _ _ _ _ _).trans
      ((congrArg (cellArrow h hL φ _ _) A.inv_hom_id).trans (cellArrow_id h hL φ _))
  have : IsIso (cellArrow h hL φ (markAt_edgeOf h01 ht) (markAt_start h ho f) A.hom) := ⟨_, e, e'⟩
  refine (cancel_epi (cellArrow h hL φ (markAt_edgeOf h01 ht) (markAt_start h ho f) A.hom)).1 ?_
  rw [← Category.assoc, cellArrow_comp_composeArrow h hL φ hpath ho h01 h12 ht A.hom B.hom,
    Category.assoc, cellArrow_comp_composeArrow h hL φ hpath ho (h01.trans h12) h23 ht
      (bracket h01 h12 A.hom B.hom) D.hom, ← Category.assoc, triangleArrow_comp,
    ← Category.assoc,
    cellArrow_comp_composeArrow h hL φ hpath ho h01 (h12.trans h23) ht A.hom
      (bracket h12 h23 B.hom D.hom), Category.assoc, cellArrow_comp,
    ← bracket_bracket_associator h01 h12 h23 A.hom B.hom D.hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

include hpath in
/-- Composing with an identity edge is the inverse unitor. -/
theorem composeArrow_idArr (ho : o.mark = s) (f : MarkedArr h o a) :
    composeArrow h hL φ ho f (idArr a) ≫
      cellArrow h hL φ _ (markAt_start h ho f) (rightUnitorIso f).hom = 𝟙 _ := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have key := cellArrow_comp_composeArrow h hL φ hpath ho (g := idArr a) h01 (le_refl 1)
    (markAt_start h ho f) (selfCell f) (unitCell f.edge 1 (markAt_self f).2)
  rw [triangleArrow_self, Category.id_comp] at key
  have e : cellArrow h hL φ (markAt_edgeOf h01 (markAt_start h ho f)) (markAt_start h ho f)
      (selfCell f) ≫ cellArrow h hL φ (markAt_start h ho f)
        (markAt_edgeOf h01 (markAt_start h ho f)) (inv (selfCell f)) = 𝟙 _ := by
    rw [cellArrow_comp, IsIso.hom_inv_id, cellArrow_id]
  have e' : cellArrow h hL φ (markAt_start h ho f) (markAt_edgeOf h01 (markAt_start h ho f))
      (inv (selfCell f)) ≫ cellArrow h hL φ (markAt_edgeOf h01 (markAt_start h ho f))
        (markAt_start h ho f) (selfCell f) = 𝟙 _ := by
    rw [cellArrow_comp, IsIso.inv_hom_id, cellArrow_id]
  have : IsIso (cellArrow h hL φ (markAt_edgeOf h01 (markAt_start h ho f)) (markAt_start h ho f)
      (selfCell f)) := ⟨_, e, e'⟩
  rw [← cancel_epi (cellArrow h hL φ (markAt_edgeOf h01 (markAt_start h ho f))
    (markAt_start h ho f) (selfCell f)), ← Category.assoc, key, cellArrow_comp,
    bracket_rightUnitor, Category.comp_id]

/-- The arrow of a lax triangle. -/
def triangleImage (ho : o.mark = s) {X Y : BicatCoslice o} (p : BicatCoslice.Triangle X Y) :
    edgeObject h hL (φ := φ) (markAt_start h ho X.hom) ⟶
      edgeObject h hL (φ := φ) (markAt_start h ho Y.hom) :=
  composeArrow h hL φ ho X.hom p.map ≫ cellArrow h hL φ _ _ p.cell

include hpath in
/-- Related lax triangles have the same arrow. -/
theorem triangleImage_eq (ho : o.mark = s) {X Y : BicatCoslice o}
    {p q : BicatCoslice.Triangle X Y} (hpq : p.Rel q) :
    triangleImage h hL φ ho p = triangleImage h hL φ ho q := by
  obtain ⟨θ, hθ⟩ := hpq
  let ψ : p.map.point ⟶ q.map.point := θ.hom
  have : IsIso ψ := ⟨(θ.inv : q.map.point ⟶ p.map.point), θ.hom_inv_id, θ.inv_hom_id⟩
  have key := cellArrow_composeArrow h hL φ hpath ho (𝟙 X.hom.point) ψ
  rw [cellArrow_id, Category.id_comp] at key
  rw [triangleImage, triangleImage, key, Category.assoc, cellArrow_comp]
  exact congrArg (fun t => composeArrow h hL φ ho X.hom p.map ≫ cellArrow h hL φ _ _ t) hθ.symm

/-- **The category under `o` in a Segal space under the diagonal of the décalage.** -/
def realise (ho : o.mark = s) : BicatCoslice o ⥤ HoPoint hL where
  obj X := edgeObject h hL (φ := φ) (markAt_start h ho X.hom)
  map := Quot.lift (fun p => triangleImage h hL φ ho p)
    fun _ _ hpq => triangleImage_eq h hL φ hpath ho hpq
  map_id X := composeArrow_idArr h hL φ hpath ho X.hom
  map_comp := by
    rintro X Y Z ⟨p⟩ ⟨q⟩
    change triangleImage h hL φ ho (p.comp q) =
      triangleImage h hL φ ho p ≫ triangleImage h hL φ ho q
    symm
    rw [triangleImage, triangleImage, Category.assoc,
      ← Category.assoc (cellArrow h hL φ _ _ p.cell),
      cellArrow_composeArrow h hL φ hpath ho p.cell (𝟙 q.map.point), Category.assoc, cellArrow_comp,
      ← Category.assoc]
    refine (congrArg (· ≫ _) (composeArrow_comp h hL φ hpath ho X.hom p.map q.map)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (composeArrow h hL φ ho X.hom (p.comp q).map ≫ ·)
      (cellArrow_comp h hL φ _ _ _ _ _)

/-- The arrow of a lax triangle under the functor. -/
theorem realise_map_homMk (ho : o.mark = s) {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj)
    (α : X.hom ≫ g ⟶ Y.hom) :
    (realise h hL φ hpath ho).map (BicatCoslice.homMk g α) =
      composeArrow h hL φ ho X.hom g ≫ cellArrow h hL φ _ _ α :=
  rfl

end Realise

end FusionFieldTheory.MarkedDecalage
