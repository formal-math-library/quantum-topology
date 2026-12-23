import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeReading
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.StandardSheet
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.SliceValues
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.SheetValues
import Canon.CobordismProgram.Host.Proofs.StepPath.Start

/-!
# Values of the corner of the exchange as values of planar models, in a host

In the edge of the last three directions a theory gives the box of the exchange at minus one a value
at each face of the corner. It is the value of any planar model of the sheared exchange whose
parameter is at minus one and whose intervals there are those of the box at the face. This is shown
here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow

open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

open CobordismGeneral.Generation

open CobordismGeneral.Exchange

open CobordismLow.Local (vertexMap)

open Canon (mapSpace)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c a b : ℕ}

variable (hk : c + 2 ≤ j + 2) (hc : c ≤ j + 1) {P' : Type} [TopologicalSpace P'] [T2Space P']
  {D' : MovingGrid P' (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌)} {τ : C(P', ℝ)}
  {h' : IsPlanarModel D' (exchangeProfile τ) (pathFraming (hk.trans (j + 2).le_succ) P')}

/-- **The member of a planar model at minus one is the box of the exchange at the face.** -/
theorem planarMembers_app_eq_exchangeCorner
    (hQ' : HasPlanarCriticalPoints h'
      (Generation.saddleLabel (pathFraming (hk.trans (j + 2).le_succ) P') (exchangeCovector P'))
      (c + 2))
    (p : P') (hτ : τ p = -1) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (h)
    (hgrid : ∀ (r : Fin (j + 3)) (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)), IsFaceVertex j α β r i v →
      D'.lo r i p = (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).lo r v () ∧
      D'.hi r i p =
        (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).hi r v ()) :
    (planarMembers (k := levelVector j ⦋1⦌ ⦋a⦌ ⦋b⦌) h'
      (Generation.saddleLabel (pathFraming (hk.trans (j + 2).le_succ) P') (exchangeCovector P'))
          hQ').app (op ⦋0⦌)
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
theorem sliceIso_exchange_eq_cellValue
    (hQ' : HasPlanarCriticalPoints h'
      (Generation.saddleLabel (pathFraming (hk.trans (j + 2).le_succ) P') (exchangeCovector P'))
      (c + 2))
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
  refine Host.sliceIso_planarValue_eq_cellValue f h' hQ' p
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
    (h : (exchangeSheet hc (levelCoordinatePoint hk) Bs σ hσ).IsPiece
      f₁ g k)
    (p : P') (hp : σ p = -1) {o o' : Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc (levelCoordinatePoint hk)).object f
      ((exchangeSheet hc (levelCoordinatePoint hk) Bs σ hσ).word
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
    (sliceIso_exchange_eq_cellValue hk hc f h.hasCritical p hp α β hmem fun r i v hv ↦ ?_)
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

end CobordismProgram.Host
