import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare

/-!
# Pinned spaces along levelwise weak equivalences

A levelwise weak equivalence of bisimplicial spaces induces a map of pinned spaces which makes
the pinned source, at every level, the homotopy pullback of the pinned target along the map of
marks.  So it is full and faithful on cells between points with given marks, and points, cells
and triangle identities lift along it to any marks over those of the target.

## Main definitions and results

* `HigherCat.Bridge.hoPullbackRows.snd`, `marksOf`, `marksOf_levelMap`, `marksOf_mapPoint`
* `HigherCat.Bridge.isHomotopyPullback_pinnedMap`
* `HigherCat.Bridge.exists_pinnedPoint_lift`, `exists_pinnedCell_lift`, `pinnedCell_ext`
* `HigherCat.Bridge.exists_isTriangleData_lift`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- The second projection of homotopy fibre products, row by row. -/
noncomputable def hoPullbackRows.snd {A B C : SimplicialObject (SimplicialObject SSet.{u})}
    (f : A ⟶ C) (g : B ⟶ C) : hoPullbackRows f g ⟶ B where
  app a := hoPullbackFunctor.snd (f.app a) (g.app a)
  naturality _ _ φ := NatTrans.ext (funext fun b => hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app b) (f.naturality φ)).symm
    (congrArg (fun t => t.app b) (g.naturality φ)).symm)

/-- The families of marks, as a row. -/
abbrev marksRow (W : SimplicialObject (SimplicialObject SSet.{u})) (a : SimplexCategoryᵒᵖ) :
    SimplicialObject SSet.{u} :=
  (vertexRows (discreteSpace (levelPoint W 0))).obj a

/-- The families of marks of the points of a level. -/
noncomputable abbrev marksLeg (W : SimplicialObject (SimplicialObject SSet.{u})) :
    pinned W ⟶ vertexRows (discreteSpace (levelPoint W 0)) :=
  hoPullbackRows.snd (vertexLeg W) (markLeg W)

/-- The marks of the vertices of a point of a pinned space. -/
noncomputable abbrev marksOf {W : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (x : levelPoint (pinned W) a) : Fin (a + 1) → levelPoint W 0 :=
  (((marksLeg W).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- A row of families of marks is constant discrete. -/
noncomputable def marksRowMap (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a : SimplexCategoryᵒᵖ) :
    marksRow W a ⟶ discreteSpace (Fin (a.unop.len + 1) → levelPoint W 0) where
  app _ := { app := fun _ => ↾fun x => x }

/-- A row of families of marks is a Segal space. -/
theorem isSegalSpace_marksRow (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace (marksRow W a) :=
  isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace _) a

/-- A row of families of marks is levelwise discrete. -/
theorem isWeakEquivalence_marksRowMap (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a b : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((marksRowMap W a).app b) :=
  @isWeakEquivalence_of_isIso _ _ _
    ⟨{ app := fun _ => ↾fun x => x }, rfl, rfl⟩

/-- Marks go along operators. -/
theorem marksOf_levelMap {W : SimplicialObject (SimplicialObject SSet.{u})} {a c : ℕ}
    (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint (pinned W) a) (v : Fin (c + 1)) :
    marksOf (levelMap θ x) v = marksOf x (θ.toOrderHom v) :=
  congrFun (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((marksLeg W).naturality θ.op)) v

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}

/-- Marks go along maps. -/
theorem marksOf_mapPoint {a : ℕ} (x : levelPoint (pinned Y') a) (v : Fin (a + 1)) :
    marksOf (mapPoint (pinnedMap ψ) x) v = mapPoint ψ (marksOf x v) := by
  exact congrFun (congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (vertexLeg_naturality ψ))
    (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (markLeg_naturality ψ)))) v

variable (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY' : ∀ a, IsSegalSpace (Y'.obj a))
  (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))

include hY hY' hψ

/-- The pinned source is levelwise the homotopy pullback of the pinned target along marks. -/
theorem isHomotopyPullback_pinnedMap (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pinnedMap ψ).app a).app b) (((marksLeg Y').app a).app b)
      (((marksLeg Y).app a).app b)
      (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b) := by
  have := (hY a).kanComplex_obj b
  have := (hY' a).kanComplex_obj b
  have := (hY (op ⦋0⦌)).kanComplex_obj b
  have := (hY' (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{u} (levelPoint Y 0)
  have := discrete_kanComplex.{u} (levelPoint Y' 0)
  have := kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  have : SSet.KanComplex ((marksRow Y a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y 0))
  have : SSet.KanComplex ((marksRow Y' a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y' 0))
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have : SSet.KanComplex (((vertexRows (Y' _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  let f : (Y.obj a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((vertexLeg Y).app a).app b
  let g : (marksRow Y a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((markLeg Y).app a).app b
  let d : (marksRow Y' a).obj b ⟶ (marksRow Y a).obj b :=
    ((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b
  have h₁ := congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ)
  have h₂ : ((markLeg Y').app a).app b ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b =
      𝟙 _ ≫ d ≫ g :=
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)).trans (Category.id_comp _).symm
  have hω : IsWeakEquivalence (hoPullback.map (f' := f) (g' := d ≫ g) ((ψ.app a).app b) (𝟙 _)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b) h₁ h₂) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hψ a b) (isWeakEquivalence_id _)
      ((hψ (op ⦋0⦌) b).vertexPower_map a) h₁ h₂
  have h := isHomotopyPullback_hoPullback_map_snd f g d
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ h.w).2 h
  · refine (Category.comp_id _).trans (Eq.trans ?_
      (hoPullback.map_comp _ _ _ h₁ h₂ (f'' := f) (g'' := g) _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).symm)
    exact hoPullback.map_congr h₁ (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))
      (Category.comp_id _).symm (Category.id_comp _).symm (Category.comp_id _).symm
  · exact (Category.comp_id _).trans
      ((hoPullback.map_snd _ _ _ h₁ h₂).trans (Category.comp_id _)).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact hoPullback.map_snd _ _ _ h₁
      (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))

/-- Points lift to any marks over theirs. -/
theorem exists_pinnedPoint_lift {a : ℕ} (ω : levelPoint (pinned Y) a)
    (m : Fin (a + 1) → levelPoint Y' 0) (hm : ∀ v, mapPoint ψ (m v) = marksOf ω v) :
    ∃ ω' : levelPoint (pinned Y') a, marksOf ω' = m ∧
      SSet.π₀.mk (mapPoint (pinnedMap ψ) ω') = SSet.π₀.mk ω := by
  obtain ⟨ω', h₁, h₂⟩ := exists_point_of_cover
    (fun b => ((isSegalSpace_pinned_row hY _).kanComplex_obj b))
    (fun b => (isSegalSpace_marksRow Y' (op ⦋a⦌)).kanComplex_obj b)
    (fun b => (isSegalSpace_marksRow Y (op ⦋a⦌)).kanComplex_obj b)
    (fun b => isHomotopyPullback_pinnedMap hY hY' hψ (op ⦋a⦌) b) ω m
    (congrArg SSet.π₀.mk (funext fun v => (hm v).symm))
  refine ⟨ω', funext fun v => ?_, h₁⟩
  have e : SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (marksOf ω' v) =
      SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (m v) :=
    π₀_mk_app_eq (vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint Y' 0)) v) h₂
  have : SSet.KanComplex (discrete.obj (levelPoint Y' 0)) := discrete_kanComplex _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj (levelPoint Y' 0)) e
  exact γ.src_eq.symm.trans γ.tgt_eq

/-- Classes of arrows of a level of the pinned source are those of the pinned target, between
points with equal marks. -/
theorem bijective_mapπ₀_pinnedMap {a : ℕ} (x y : levelPoint (pinned Y') a) :
    Function.Bijective fun c => (SSet.mapπ₀ (mapSpace.map ((pinnedMap ψ).app (op ⦋a⦌)) x y) c,
      SSet.mapπ₀ (mapSpace.map ((marksLeg Y').app (op ⦋a⦌)) x y) c) :=
  bijective_mapπ₀_pair (marksRowMap Y (op ⦋a⦌)) (isSegalSpace_pinned_row hY' _)
    (isSegalSpace_pinned_row hY _) (isSegalSpace_marksRow Y' _) (isSegalSpace_marksRow Y _)
    (isWeakEquivalence_marksRowMap Y _)
    (fun b => isHomotopyPullback_pinnedMap hY hY' hψ (op ⦋a⦌) b) x y

variable (hW : IsPinned (pinned Y')) (hW' : IsPinned (pinned Y))

/-- A cell between images of points with equal marks is the image of a cell. -/
theorem exists_pinnedCell_lift {a : ℕ} {x y : levelPoint (pinned Y') a}
    {x' y' : levelPoint (pinned Y) a} (hx : mapPoint (pinnedMap ψ) x = x')
    (hy : mapPoint (pinnedMap ψ) y = y') (hxy : marksOf x = marksOf y) (f : hW'.Cell x' y') :
    ∃ g : hW.Cell x y, hW.mapCell hW' (pinnedMap ψ) hx hy g = f := by
  subst hx hy
  obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace (marksRow Y' (op ⦋a⦌))
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y))) := by
    rw [show ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) =
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y) from hxy]
    exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
  obtain ⟨g, hg⟩ := (bijective_mapπ₀_pinnedMap hY hY' hψ x y).2 (f, d)
  exact ⟨g, congrArg Prod.fst hg⟩

/-- Cells with equal images are equal. -/
theorem pinnedCell_ext {a : ℕ} {x y : levelPoint (pinned Y') a} {x' y' : levelPoint (pinned Y) a}
    (hx : mapPoint (pinnedMap ψ) x = x') (hy : mapPoint (pinnedMap ψ) y = y') {g g' : hW.Cell x y}
    (e : hW.mapCell hW' (pinnedMap ψ) hx hy g = hW.mapCell hW' (pinnedMap ψ) hx hy g') :
    g = g' := by
  subst hx hy
  refine (bijective_mapπ₀_pinnedMap hY hY' hψ x y).1 (Prod.ext e ?_)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (arrow_ext_of_discrete
    (marksRowMap Y' (op ⦋a⦌)) (isSegalSpace_marksRow Y' _)
    (isWeakEquivalence_marksRowMap Y' _)
    (a := ((HoPoint.arrow g).map ((marksLeg Y').app (op ⦋a⦌))))
    (b := ((HoPoint.arrow g').map ((marksLeg Y').app (op ⦋a⦌)))) rfl rfl)).2)).2

/-- Invertible cells between images of points with equal marks are images of invertible cells. -/
theorem exists_pinnedIso_lift {a : ℕ} {x y : levelPoint (pinned Y') a}
    {x' y' : levelPoint (pinned Y) a} (hx : mapPoint (pinnedMap ψ) x = x')
    (hy : mapPoint (pinnedMap ψ) y = y') (hxy : marksOf x = marksOf y) (f : hW'.Cell x' y')
    [IsIso f] : ∃ g : hW.Cell x y, IsIso g ∧ hW.mapCell hW' (pinnedMap ψ) hx hy g = f := by
  obtain ⟨g, hg⟩ := exists_pinnedCell_lift hY hY' hψ hW hW' hx hy hxy f
  obtain ⟨g', hg'⟩ := exists_pinnedCell_lift hY hY' hψ hW hW' hy hx hxy.symm (inv f)
  refine ⟨g, ⟨g', pinnedCell_ext hY hY' hψ hW hW' hx hx ?_,
    pinnedCell_ext hY hY' hψ hW hW' hy hy ?_⟩, hg⟩
  · rw [hW.mapCell_comp hW' _ (hy := hy), hg, hg', IsIso.hom_inv_id, hW.mapCell_id hW']
  · rw [hW.mapCell_comp hW' _ (hy := hx), hg, hg', IsIso.inv_hom_id, hW.mapCell_id hW']

/-- Units and counits with the triangle identities lift to marks repeated in the pattern of an
adjunction. -/
theorem exists_isTriangleData_lift {ω : levelPoint (pinned Y) 4}
    {a : hW'.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4)}
    {b : hW'.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)} [IsIso a] [IsIso b]
    {η : hW'.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3)}
    {ε : hW'.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)}
    (hd : hW'.IsTriangleData a b η ε) (u v : levelPoint Y' 0)
    (hm : ∀ q, mapPoint ψ (![v, u, v, u, v] q) = marksOf ω q) :
    ∃ (ω' : levelPoint (pinned Y') 4)
      (a' : hW.Cell (edgeOf (pinned Y') ω' 1 2) (edgeOf (pinned Y') ω' 3 4))
      (b' : hW.Cell (edgeOf (pinned Y') ω' 0 1) (edgeOf (pinned Y') ω' 2 3))
      (_ : IsIso a') (_ : IsIso b')
      (η' : hW.Cell (edgeOf (pinned Y') ω' 1 1) (edgeOf (pinned Y') ω' 1 3))
      (ε' : hW.Cell (edgeOf (pinned Y') ω' 0 2) (edgeOf (pinned Y') ω' 2 2)),
      hW.IsTriangleData a' b' η' ε' ∧ marksOf ω' = ![v, u, v, u, v] ∧
        SSet.π₀.mk (mapPoint (pinnedMap ψ) ω') = SSet.π₀.mk ω := by
  obtain ⟨ω', hω', e⟩ := exists_pinnedPoint_lift hY hY' hψ ω _ hm
  obtain ⟨Θ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW'.segal 4) (p := ⟨ω⟩)
    (q := ⟨mapPoint (pinnedMap ψ) ω'⟩) e.symm
  let Θ₁ : hW'.Cell ω (mapPoint (pinnedMap ψ) ω') := Θ.hom
  have : IsIso Θ₁ := Θ.isIso_hom
  have marks : ∀ i k i' k' : Fin 5, (![v, u, v, u, v] : Fin 5 → _) i = ![v, u, v, u, v] i' →
      (![v, u, v, u, v] : Fin 5 → _) (i ⊔ k) = ![v, u, v, u, v] (i' ⊔ k') →
      marksOf (edgeOf (pinned Y') ω' i k) = marksOf (edgeOf (pinned Y') ω' i' k') := by
    intro i k i' k' h₀ h₁
    funext q
    rw [edgeOf, edgeOf]
    refine (marksOf_levelMap _ ω' q).trans (Eq.trans ?_ (marksOf_levelMap _ ω' q).symm)
    rw [hω']
    fin_cases q <;> assumption
  obtain ⟨a', ha', ea⟩ := exists_pinnedIso_lift hY hY' hψ hW hW'
    (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 1 2) (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 3 4)
    (marks 1 2 3 4 rfl rfl) (inv (hW'.edgeCell Θ₁ 1 2) ≫ a ≫ hW'.edgeCell Θ₁ 3 4)
  obtain ⟨b', hb', eb⟩ := exists_pinnedIso_lift hY hY' hψ hW hW'
    (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 0 1) (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 2 3)
    (marks 0 1 2 3 rfl rfl) (inv (hW'.edgeCell Θ₁ 0 1) ≫ b ≫ hW'.edgeCell Θ₁ 2 3)
  obtain ⟨η', eη⟩ := exists_pinnedCell_lift hY hY' hψ hW hW'
    (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 1 1) (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 1 3)
    (marks 1 1 1 3 rfl rfl) (inv (hW'.edgeCell Θ₁ 1 1) ≫ η ≫ hW'.edgeCell Θ₁ 1 3)
  obtain ⟨ε', eε⟩ := exists_pinnedCell_lift hY hY' hψ hW hW'
    (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 0 2) (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 2 2)
    (marks 0 2 2 2 rfl rfl) (inv (hW'.edgeCell Θ₁ 0 2) ≫ ε ≫ hW'.edgeCell Θ₁ 2 2)
  have : IsIso (hW.mapEdge hW' (pinnedMap ψ) a') := hW.isIso_mapCell hW' _ a'
  have : IsIso (hW.mapEdge hW' (pinnedMap ψ) b') := hW.isIso_mapCell hW' _ b'
  have h := IsPinned.IsTriangleData.transport hW' hd (Θ := Θ₁)
    (a' := hW.mapEdge hW' (pinnedMap ψ) a') (b' := hW.mapEdge hW' (pinnedMap ψ) b')
    (η' := hW.mapEdge hW' (pinnedMap ψ) η') (ε' := hW.mapEdge hW' (pinnedMap ψ) ε')
    (by rw [show hW.mapEdge hW' (pinnedMap ψ) a' = _ from ea, IsIso.hom_inv_id_assoc])
    (by rw [show hW.mapEdge hW' (pinnedMap ψ) b' = _ from eb, IsIso.hom_inv_id_assoc])
    (by rw [show hW.mapEdge hW' (pinnedMap ψ) η' = _ from eη, IsIso.hom_inv_id_assoc])
    (by rw [show hW.mapEdge hW' (pinnedMap ψ) ε' = _ from eε, IsIso.hom_inv_id_assoc])
  refine ⟨ω', a', b', ha', hb', η', ε',
    ⟨pinnedCell_ext hY hY' hψ hW hW' (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 1 2)
      (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 1 2) ?_,
    pinnedCell_ext hY hY' hψ hW hW' (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 0 1)
      (IsPinned.mapPoint_edgeOf (pinnedMap ψ) ω' 2 3) ?_⟩, hω', e⟩
  · change hW.mapEdge hW' (pinnedMap ψ) _ = hW.mapEdge hW' (pinnedMap ψ) _
    rw [hW.mapEdge_comp hW', hW.mapCell_leftZigzag hW', h.left, hW.mapEdge_id hW']
  · change hW.mapEdge hW' (pinnedMap ψ) _ = hW.mapEdge hW' (pinnedMap ψ) _
    rw [hW.mapCell_rightZigzag hW', h.right]

end HigherCat.Bridge
