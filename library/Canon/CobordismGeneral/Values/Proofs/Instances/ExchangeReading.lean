import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedReading
import Canon.CobordismGeneral.Values.Proofs.Cap.SidesBottom
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleFace
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.CutRows
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SliceValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardSheet
import Canon.CobordismGeneral.Values.Proofs.Instances.CornerReading
import Canon.CobordismGeneral.Values.Proofs.StepPath.Start

/-!
# Values of the corner of the exchange as values of planar models

In the edge of the last three directions a theory gives the box of the exchange at minus one a
value at each face of the corner.  It is the value of any planar model of the sheared exchange
whose parameter is at minus one and whose intervals there are those of the box at the face.

## Main definitions

* `CobordismGeneral.Values.IsFaceVertex`: the vertices of a face with the cube in front.

## Main results

* `CobordismGeneral.Values.sliceIso_planarValue_eq_cellValue`
* `CobordismGeneral.Values.imageAt_forgetEdge_point_eq_cellValue`: for the points of sheets of
  the exchange.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation
open CobordismGeneral.Exchange
open CobordismLow.Local (vertexMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-! ### The cube in front of a face -/

/-- With the cube in front a map keeps the vertices of the cube and has its own after them. -/
theorem vertexMap_prefixHom (j : ℕ) {p : Fin 2 → SimplexCategory} {d : Local.Index 2}
    (z : Local.Index.mk 1 p ⟶ d) (r : Fin (j + 2))
    (i : Fin ((((lastTwo j).obj d).2.unop r).len + 1)) :
    ((r : ℕ) < j → (vertexMap (k := prefixIndex j p) (prefixHom j z) r i : ℕ) = i) ∧
      ∀ (t : Fin 2) (x : Fin ((d.2.unop t).len + 1)), (r : ℕ) = j + t → (x : ℕ) = i →
        (vertexMap (k := prefixIndex j p) (prefixHom j z) r i : ℕ) = vertexMap z t x := by
  induction j with
  | zero =>
    refine ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun t x ht hx ↦ ?_⟩
    obtain rfl : r = t := Fin.ext (ht.trans (Nat.zero_add _))
    obtain rfl : x = i := Fin.ext hx
    rfl
  | succ j ih =>
    induction r using Fin.cases with
    | zero => exact ⟨fun _ ↦ rfl, fun t x ht _ ↦ absurd ht (by simp; omega)⟩
    | succ r =>
      exact ⟨fun h ↦ (ih r i).1 (by simpa using h),
        fun t x ht hx ↦ (ih r i).2 t x (by simp at ht ⊢; omega) hx⟩

/-- Equal indices are read with the same vertices. -/
theorem vertexMap_comp_eqToHom {N : ℕ} {k : Fin N → SimplexCategory} {d d' : Local.Index N}
    (z : Local.Index.mk 1 k ⟶ d) (h : d = d') (r : Fin N)
    (i : Fin ((d'.2.unop r).len + 1)) (i₀ : Fin ((d.2.unop r).len + 1)) (hi : (i₀ : ℕ) = i) :
    (vertexMap (z ≫ eqToHom h) r i : ℕ) = vertexMap z r i₀ := by
  subst h
  obtain rfl : i₀ = i := Fin.ext hi
  rw [eqToHom_refl, Category.comp_id]

/-- Equal indices are read with the same labels. -/
theorem face_comp_eqToHom_snd {N : ℕ} {k : Fin N → SimplexCategory} {d d' : Local.Index N}
    (z : Local.Index.mk 1 k ⟶ d) (h : d = d') :
    (Local.face (z ≫ eqToHom h)).2 = (Local.face z).2 := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The labels of a map with the cube in front are those of the map. -/
theorem face_prefixHom_snd (j : ℕ) {p : Fin 2 → SimplexCategory} {d : Local.Index 2}
    (z : Local.Index.mk 1 p ⟶ d) : (Local.face (prefixHom j z)).2 = (Local.face z).2 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

variable {j c a b : ℕ}

/-- The vertices of a face of the configuration with the cube in front. -/
def IsFaceVertex (j : ℕ) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (r i v : ℕ) : Prop :=
  (r < j + 1 → v = i) ∧
    (r = j + 1 → ∀ x : Fin (a + 1), (x : ℕ) = i → v = α.toOrderHom x) ∧
      (r = j + 2 → ∀ x : Fin (b + 1), (x : ℕ) = i → v = β.toOrderHom x)

/-- The cells in the last two directions are the levels at the edge. -/
theorem lastTwo_cellIndex (j a b : ℕ) :
    (lastTwo (j + 1)).obj (Local.Index.mk 1 (DualPart.cellIndex a b)) =
      Local.Index.mk 1 (levelVector j ⦋1⦌ ⦋a⦌ ⦋b⦌) := by
  rw [← fixIndex_comp_lastThree]
  exact (levelSliceIndex_eq a b).symm

/-- Maps of diagrams commute with maps of indices at a simplex. -/
theorem app_map_app {N : ℕ} {X Y : Local.Diagram N} (φ : X ⟶ Y) {d d' : Local.Index N}
    (e : d ⟶ d') {l : SimplexCategoryᵒᵖ} (u : (X.obj d).obj l) :
    (φ.app d').app l ((X.map e).app l u) = (Y.map e).app l ((φ.app d).app l u) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality e) l) u

/-- Equal changes of directions at an index. -/
theorem eqToHom_comp_app {N M : ℕ} {F G : Local.Index N ⥤ Local.Index M} (e : F = G)
    (Y : Local.Diagram M) (d : Local.Index N) :
    (eqToHom (congrArg (fun F : Local.Index N ⥤ Local.Index M ↦ F ⋙ Y) e)).app d =
      Y.map (eqToHom (Functor.congr_obj e d)) := by
  subst e
  simp

/-- A face of the corner with the cube in front. -/
abbrev cubeFace (j : ℕ) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.pairCorner) :
    ((Local.part (cubeCorner (j + 1))).toDiagram.obj
      ((lastTwo (j + 1)).obj (Local.Index.mk 1 (DualPart.cellIndex a b)))).obj (op ⦋0⦌) :=
  ((toLastTwo (j + 1) (cubeAll Local.pairCorner (j + 1))).app _).app (op ⦋0⦌) ⟨pairFace α β, h⟩

/-- It is the face with the identities of the cube in front. -/
theorem cubeFace_map_val (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (h) :
    (((Local.part (cubeCorner (j + 1))).toDiagram.map (eqToHom (lastTwo_cellIndex j a b))).app
      (op ⦋0⦌) (cubeFace j α β h)).1 =
      prefixHom (j + 1) (pairFace α β) ≫ eqToHom (lastTwo_cellIndex j a b) :=
  congrArg (· ≫ eqToHom (lastTwo_cellIndex j a b))
    (cubeUnit_cubeAll_val Local.pairCorner (j + 1) _ _ _)

/-- Its vertices at a level. -/
theorem isFaceVertex_prefixHom (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (r : Fin (j + 3))
    (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1)) :
    IsFaceVertex j α β r i (vertexMap (k := cubePairIndex (j + 1))
      (prefixHom (j + 1) (pairFace α β) ≫ eqToHom (lastTwo_cellIndex j a b)) r i) := by
  let i₀ : Fin ((((lastTwo (j + 1)).obj
      (Local.Index.mk 1 (DualPart.cellIndex a b))).2.unop r).len + 1) :=
    Fin.cast (by rw [lastTwo_cellIndex]) i
  obtain ⟨h₀, h₁⟩ := vertexMap_prefixHom (j + 1) (pairFace α β) r i₀
  rw [IsFaceVertex, vertexMap_comp_eqToHom (k := cubePairIndex (j + 1))
    (prefixHom (j + 1) (pairFace α β)) (lastTwo_cellIndex j a b) r i i₀ rfl]
  exact ⟨h₀, fun hr x hx ↦ h₁ 0 x hr hx, fun hr x hx ↦ h₁ 1 x hr hx⟩

/-- It keeps the label. -/
theorem colour_prefixHom (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    colour (k := cubePairIndex (j + 1))
      (prefixHom (j + 1) (pairFace α β) ≫ eqToHom (lastTwo_cellIndex j a b)) =
        some (0 : Fin 1) := by
  have h₁ : (0 : Fin 1) ∈ (Local.face (prefixHom (j + 1) (pairFace α β) ≫
      eqToHom (lastTwo_cellIndex j a b))).2 := by
    rw [face_comp_eqToHom_snd, face_prefixHom_snd]
    exact Local.mem_labels.2 (fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e)
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ((isSome_colour_iff _).2 h₁)
  exact ho.trans (congrArg some (Subsingleton.elim (α := Fin 1) o 0))

variable (hk : c + 2 ≤ j + 3) (hc : c ≤ j + 1) {P' : Type} [TopologicalSpace P'] [T2Space P']
  {D' : MovingGrid P' (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌)} {τ : C(P', ℝ)}
  {h' : IsPlanarModel D' (exchangeProfile τ) (pathFraming hk P')}

/-- **The member of a planar model at minus one is the box of the exchange at the face.** -/
theorem planarMembers_app_eq_exchangeCorner
    (hQ' : HasPlanarCriticalPoints h'
      (Generation.saddleLabel (pathFraming hk P') (exchangeCovector P'))
      (CriticalData.IsInFiltration (c + 2)))
    (p : P') (hτ : τ p = -1) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (h)
    (hgrid : ∀ (r : Fin (j + 3)) (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)), IsFaceVertex j α β r i v →
      D'.lo r i p = (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).lo r v () ∧
      D'.hi r i p =
        (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).hi r v ()) :
    (planarMembers (k := levelVector j ⦋1⦌ ⦋a⦌ ⦋b⦌) h'
      (Generation.saddleLabel (pathFraming hk P') (exchangeCovector P')) hQ').app (op ⦋0⦌)
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of P')).symm p) =
      ((exchangeCorner hk hc).app _).app (op ⦋0⦌)
        (((Local.part (cubeCorner (j + 1))).toDiagram.map
          (eqToHom (lastTwo_cellIndex j a b))).app (op ⦋0⦌) (cubeFace j α β h)) := by
  let s := (TopCat.toSSetObj₀Equiv (X := TopCat.of P')).symm p
  have hs : ∀ u, (Sites.singReading P').read (L := op ⦋0⦌) s u = p := fun u ↦
    (congrArg _ (Subsingleton.elim u default)).trans
      ((TopCat.toSSetObj₀Equiv_apply s).symm.trans (Equiv.apply_symm_apply _ p))
  have hval := cubeFace_map_val (j := j) α β h
  refine Subtype.ext (Eq.symm ?_)
  refine (exchangeCorner_app_eq_family hk hc _ h' ((Sites.singReading P').read s)
    (fun u ↦ (congrArg τ (hs u)).trans hτ) (fun r i u ↦ ?_) fun r i u ↦ ?_).trans ?_
  · rw [hs u, hval]
    exact (hgrid r i _ (isFaceVertex_prefixHom α β r i)).1
  · rw [hs u, hval]
    exact (hgrid r i _ (isFaceVertex_prefixHom α β r i)).2
  · exact IsProfileModel.family_congr _ _ _ (isProfileModel_planar h')
      (Generation.saddleLabel _ _).continuous.continuousOn _
      ((congrArg (colour (k := cubePairIndex (j + 1))) hval).trans (colour_prefixHom α β)) rfl
      (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

variable {Z : Local.Diagram (j + 3)} (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Z)

/-- **Values at faces of the corner of the exchange are values of planar models**: a model of
the sheared exchange at a point where its parameter is minus one and its intervals are those of
the face. -/
theorem sliceIso_planarValue_eq_cellValue
    (hQ' : HasPlanarCriticalPoints h'
      (Generation.saddleLabel (pathFraming hk P') (exchangeCovector P'))
      (CriticalData.IsInFiltration (c + 2)))
    (p : P') (hτ : τ p = -1) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.pairCorner)
    (hgrid : ∀ (r : Fin (j + 3)) (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)), IsFaceVertex j α β r i v →
      D'.lo r i p = (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).lo r v () ∧
      D'.hi r i p =
        (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).hi r v ()) :
    imageAt (sliceIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue f h' hQ')) =
      cellValue ((mapSpace.precomp
          (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) α β h := by
  refine Exchange.sliceIso_planarValue_eq_cellValue f h' hQ' p
    (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc) α β h ?_
  rw [parameterPoint, Equiv.apply_symm_apply,
    planarMembers_app_eq_exchangeCorner hk hc hQ' p hτ α β h hgrid, app_map_app]
  have key : ∀ {Y : Local.Diagram (j + 3)} {I J K : Local.Index (j + 3)} (e₁ : I = J) (e₂ : J = K)
      (e₃ : I = K) (x : (Y.obj I).obj (op ⦋0⦌)), (Y.map (eqToHom e₂)).app (op ⦋0⦌)
        ((Y.map (eqToHom e₁)).app (op ⦋0⦌) x) = (Y.map (eqToHom e₃)).app (op ⦋0⦌) x := by
    rintro Y I J K rfl rfl e₃ x
    simp
  refine Eq.trans ?_ (key (Y := (filtration (j + 2) (c + 2)).toDiagram) (lastTwo_cellIndex j a b)
    (levelSliceIndex_eq a b) (Functor.congr_obj (fixIndex_comp_lastThree j).symm _) _).symm
  exact congrArg (fun t ↦ t.app (op ⦋0⦌)
      (((exchangeCorner hk hc).app _).app (op ⦋0⦌) (cubeFace j α β h)))
    (eqToHom_comp_app (fixIndex_comp_lastThree j).symm (filtration (j + 2) (c + 2)).toDiagram _)

/-- **Points of the exchange give the values of the corner.** At the parameter minus one a part
over the cuts `1` and `3` whose rows are strips of the rows cut at zero, off the lowest, is the box
of the exchange at the face of its rows and strips of the last time. -/
theorem imageAt_forgetEdge_point_eq_cellValue {σ : C(P', ℝ)} (hσ : ∀ p, |σ p| ≤ 1)
    {f₁ : ⦋1⦌ ⟶ ⦋3⦌} (hf₁ : f₁.toOrderHom 0 = 1 ∧ f₁.toOrderHom 1 = 3) {g : ⦋a⦌ ⟶ ⦋3⦌}
    {Bs : Strips} (α : ⦋a⦌ ⟶ ⦋3⦌) (hα : ∀ i, α.toOrderHom i ≠ 0)
    (hBs : ∀ i, Bs.lo (g.toOrderHom i) = cutRows.lo (α.toOrderHom i) ∧
      Bs.hi (g.toOrderHom i) = cutRows.hi (α.toOrderHom i))
    {k : ⦋b⦌ ⟶ ⦋1⦌}
    (h : (exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ Bs σ hσ).IsPiece
      f₁ g k)
    (p : P') (hp : σ p = -1) {o o' : Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩).object f
      ((exchangeSheet hc ⟨coordinateTuple hk, coordinateTuple_mem hk⟩ Bs σ hσ).word
        (f₁.toOrderHom i)) = ![o, o'] i)
    (β : ⦋b⦌ ⟶ ⦋2⦌) (hβ : ∀ i, (β.toOrderHom i : ℕ) = k.toOrderHom i)
    (hmem : Local.face (d := Local.Index.mk 1 (DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.pairCorner) :
    imageAt (forgetEdge o o') (Sheet.point f h p hmk) =
      cellValue ((mapSpace.precomp
          (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) α β hmem := by
  refine (Sheet.imageAt_forgetEdge_point f h p hmk).trans
    (sliceIso_planarValue_eq_cellValue hk hc f h.hasCritical p hp α β hmem fun r i v hv ↦ ?_)
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  obtain ⟨hcut, hrow, htime⟩ := levelFace_vertices (j := j) f₁ g k
  obtain ⟨ec, er, et⟩ := exists_vertices (j := j) (A := 1) (G := a) (E := b)
  rcases (show (r : ℕ) < j ∨ (r : ℕ) = j ∨ (r : ℕ) = j + 1 ∨ (r : ℕ) = j + 2 by omega) with
    hr | hr | hr | hr
  · have e : (v : ℕ) = levelFace j f₁ g k r i := by
      rw [val_levelFace_of_lt f₁ g k hr i, hv₀ (by omega)]
    have hl : (levelFace j f₁ g k r i : ℕ) ≤ 1 := by
      have := (levelFace j f₁ g k r i).2
      simp only [levelLens, levelVector_len, if_pos hr] at this
      omega
    simp only [exchangeSheet, MovingGrid.reindex, stripGrid, ContinuousMap.coe_mk, hp,
      directionStrips_of_lt hr, saddleGrid, if_pos hr]
    simp only [sideVertex, e]
    generalize (levelFace j f₁ g k r i : ℕ) = n at hl ⊢
    interval_cases n <;> norm_num [exchangeEdge, edgeGrid, farStrips, Strips.two]
  · obtain rfl : r = (planeDir j 0).castSucc := Fin.ext (by simp [hr])
    obtain ⟨i', rfl⟩ := ec i
    have e : (v : ℕ) = i' := hv₀ (by simp)
    simp only [exchangeSheet, MovingGrid.reindex, stripGrid, ContinuousMap.coe_mk, hp,
      congrArg Fin.val (hcut i'), directionStrips_planeDir_zero, saddleGrid, if_neg (lt_irrefl j),
      show ((planeDir j 0).castSucc : ℕ) = j from hr, if_true]
    simp only [sideVertex, e]
    fin_cases i' <;>
      norm_num [gammaEdge, edgeGrid, leftCuts, Strips.four, Exchange.cutVertex, hf₁.1, hf₁.2]
  · obtain rfl : r = (planeDir j 1).castSucc := Fin.ext (by simp [hr])
    obtain ⟨i', rfl⟩ := er i
    have e : (v : ℕ) = α.toOrderHom i' := hv₁ hr i' rfl
    simp only [exchangeSheet, MovingGrid.reindex, stripGrid, ContinuousMap.coe_mk, hp,
      congrArg Fin.val (hrow i'), directionStrips_planeDir_one, saddleGrid,
      if_neg (show ¬ j + 1 < j by omega),
      show ((planeDir j 1).castSucc : ℕ) = j + 1 from hr, if_neg (show ¬ j + 1 = j by omega)]
    obtain ⟨el, eh⟩ := prefixGrid_of_eq (gammaGrid Unit) (j + 1) _ (0 : Fin 2) hr v ()
      (α.toOrderHom i') e.symm
    rw [el, eh]
    simp only [rowVertex, (hBs i').1, (hBs i').2]
    have hne := hα i'
    revert hne
    generalize α.toOrderHom i' = n
    intro hne
    fin_cases n
    · exact absurd rfl hne
    all_goals norm_num [gammaGrid, Sites.Exchange.boxGrid, cutRows, Strips.four]
  · obtain rfl : r = Fin.last (j + 2) := Fin.ext hr
    obtain ⟨i', rfl⟩ := et i
    have e : (v : ℕ) = k.toOrderHom i' := (hv₂ hr i' rfl).trans (hβ i')
    simp only [exchangeSheet, MovingGrid.reindex, stripGrid, ContinuousMap.coe_mk, hp,
      congrArg Fin.val (htime i'), directionStrips_last, saddleGrid,
      if_neg (show ¬ j + 2 < j by omega),
      Fin.val_last, if_neg (show ¬ j + 2 = j by omega)]
    obtain ⟨el, eh⟩ := prefixGrid_of_eq (gammaGrid Unit) (j + 1) (Fin.last (j + 2))
      (1 : Fin 2) (by simp) v ()
      (⟨k.toOrderHom i', Nat.lt_succ_of_lt (k.toOrderHom i').2⟩ : Fin 3) e.symm
    rw [el, eh]
    generalize k.toOrderHom i' = n
    fin_cases n <;>
      norm_num [gammaGrid, Sites.Exchange.boxGrid, lastStrips, Strips.two, timeVertex]

end CobordismGeneral.Values
