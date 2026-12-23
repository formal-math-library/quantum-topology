import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreSetup
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ReversedPinned
import Canon.Lemmas.HigherCat.DiscreteSegal

/-!
# The fibre over a marked point

For a map `s : Y ⟶ X` of bisimplicial spaces with a section, the paths in `X` starting at the
images of the points of `Y` form a bisimplicial space equivalent to `Y`, whose end point map has
the homotopy fibres of `s` as strict fibres.  Pinning keeps the square of such a fibre homotopy
cartesian, so the pinned homotopy fibre over a point is a fibre over a point with a diagonal.

## Main definitions and results

* `HigherCat.Bridge.markedPoint`, `pairTotal`, `pairProj`, `pairLift`, `pairFibre`, `pairIncl`
* `HigherCat.Bridge.isFibreOver_pinned`
* `HigherCat.Bridge.isBasedFibre_pinned`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The constant bisimplicial space on a point. -/
abbrev terminalRows : SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.const SimplexCategoryᵒᵖ).obj terminalSpace

/-- The point of level `(0, 0)` of the constant bisimplicial space on a point. -/
noncomputable abbrev terminalPoint : levelPoint terminalRows.{u} 0 :=
  SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))

/-- The degeneracies of a point of level `(0, 0)`, as a map from the point. -/
noncomputable def pointRows (x : levelPoint W 0) : terminalRows ⟶ W where
  app a := basePoint x a
  naturality _ _ φ := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [← W.map_comp]
    exact congrArg (fun t => pointMap (W _⦋0⦌) x ≫ W.map t)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The degenerate point of dimension zero is the point. -/
theorem levelMap_zero (x : levelPoint W 0) (θ : ⦋0⦌ ⟶ ⦋0⦌) : levelMap θ x = x := by
  rw [show θ = 𝟙 _ from Subsingleton.elim _ _]
  simp [levelMap]

/-- The value of the map from the point at level `(0, 0)`. -/
theorem mapPoint_pointRows (x : levelPoint W 0) : mapPoint (pointRows x) terminalPoint = x :=
  (basePoint_app_zero x 0 _).trans (levelMap_zero x _)

/-- At level `0` the map from the points is the identity. -/
theorem pointsMap_app_zero (Z : SimplicialObject SSet.{u}) (y : (Z _⦋0⦌) _⦋0⦌) :
    ((pointsMap Z).app (op ⦋0⦌)).app (op ⦋0⦌) y = y := by
  change (discreteVertexMap id ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Z.map_id,
    Category.comp_id, discreteVertexMap_app_zero]
  rfl

/-- A point of level `(0, 0)` and its constant family of marks. -/
theorem vertexLeg_app_eq_markLeg_app (y : levelPoint W 0) :
    (((vertexLeg W).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y =
      (((markLeg W).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) fun _ => y := by
  funext v
  exact (levelMap_zero y (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)).trans
    (pointsMap_app_zero (W _⦋0⦌) y).symm

/-- A point of level `(0, 0)`, marked by itself. -/
noncomputable def markedPoint (y : levelPoint W 0) : levelPoint (pinned W) 0 :=
  hoPullbackFunctor.pairPoint ((vertexLeg W).app (op ⦋0⦌)) ((markLeg W).app (op ⦋0⦌))
    (x := y) (x' := fun _ => y) (vertexLeg_app_eq_markLeg_app y)

/-- The marked point forgets to the point. -/
theorem mapPoint_pinnedι_markedPoint (y : levelPoint W 0) :
    mapPoint (pinnedι W) (markedPoint y) = y :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-- Maps send marked points to marked points. -/
theorem mapPoint_markedPoint (φ : W ⟶ W') (y : levelPoint W 0) :
    mapPoint (pinnedMap φ) (markedPoint y) = markedPoint (mapPoint φ y) :=
  hoPullbackFunctor.map_pairPoint _ _ _
    (congrArg (fun t => t.app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => t.app (op ⦋0⦌)) (markLeg_naturality φ)) _ rfl rfl _

/-- The pinned space of a point has one simplex in every dimension and level. -/
theorem terminal_pinned_hom_ext {K : SSet.{u}} {a b : SimplexCategoryᵒᵖ}
    (α β : K ⟶ ((pinned terminalRows.{u}).obj a).obj b) : α = β := by
  have hT : ∀ {L : SSet.{u}} (f g : L ⟶ (vertexPower.obj a).obj (Δ[0] : SSet.{u})), f = g :=
    fun f g => vertexPower.hom_ext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (vertexPower.hom_ext fun _ => NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun z =>
        SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
    (MonoidalClosed.uncurry_injective (hT _ _))

/-- A change of the right leg of a homotopy fibre product is a pullback. -/
theorem isPullback_hoPullback_map_snd {A B C D : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) (b : D ⟶ B) :
    IsPullback (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 A) b (𝟙 C)
      (by simp) (by simp)) (hoPullback.snd f (b ≫ g)) (hoPullback.snd f g) b := by
  refine IsPullback.mk' (hoPullback.map_snd _ _ _ _ _) (fun T φ φ' h₁ h₂ => ?_)
    fun T k m h => ?_
  · refine hoPullback.hom_ext ?_ h₂ ?_
    · simpa using congrArg (· ≫ hoPullback.fst f g) h₁
    · simpa using congrArg (· ≫ hoPullback.path f g) h₁
  · refine ⟨hoPullback.mk (k ≫ hoPullback.fst f g) m (k ≫ hoPullback.path f g)
      (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
      (by rw [Category.assoc, ← hoPullback.condition₁, reassoc_of% h]),
      hoPullback.hom_ext ?_ ?_ ?_, hoPullback.mk_snd _ _ _ _ _⟩
    · rw [Category.assoc, hoPullback.map_fst, Category.comp_id, hoPullback.mk_fst]
    · rw [Category.assoc, hoPullback.map_snd, reassoc_of% (hoPullback.mk_snd _ _ _ _ _), h]
    · rw [Category.assoc, hoPullback.map_path, CategoryTheory.Functor.map_id, Category.comp_id,
        hoPullback.mk_path]

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} (s : Y ⟶ X) (y : levelPoint X 0)

/-- The paths of `X` from images of points of `Y`. -/
noncomputable abbrev pairTotal : SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows s (𝟙 X)

/-- The end points of the paths. -/
noncomputable abbrev pairProj : pairTotal s ⟶ X :=
  hoPullbackRows.snd s (𝟙 X)

/-- The starting points of the paths. -/
noncomputable abbrev pairFst : pairTotal s ⟶ Y :=
  hoPullbackRows.fst s (𝟙 X)

/-- The paths ending at the point: the homotopy fibre. -/
noncomputable abbrev pairFibre : SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows s (pointRows y ≫ 𝟙 X)

/-- The inclusion of the homotopy fibre into the paths. -/
noncomputable def pairIncl : pairFibre s y ⟶ pairTotal s :=
  hoPullbackRows.map (𝟙 _) (pointRows y) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)

/-- The constant paths at the images. -/
noncomputable def pairLift : Y ⟶ pairTotal s where
  app a := hoPullbackFunctor.lift (a := 𝟙 _) (b := s.app a)
    (f := s.app a) (g := 𝟙 _) (by simp)
  naturality a a' φ := by
    symm
    refine hoPullbackFunctor.lift_comp_map _ _ _ _ (s.naturality φ).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm) (Y.map φ) _ ?_ ?_
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (s.naturality φ).symm

/-- The constant paths lie over the images. -/
theorem pairLift_comp_pairProj : pairLift s ≫ pairProj s = s := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app]
  exact hoPullback.lift_snd ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The constant paths start where they are. -/
theorem pairLift_comp_pairFst : pairLift s ≫ pairFst s = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app]
  exact hoPullback.lift_fst ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The inclusion ends at the point. -/
theorem pairIncl_comp_pairProj :
    pairIncl s y ≫ pairProj s = hoPullbackRows.snd _ _ ≫ pointRows y :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => hoPullback.map_snd _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)))

variable {s} (hX : ∀ a, IsSegalSpace (X.obj a)) (hY : ∀ a, IsSegalSpace (Y.obj a))

include hX hY

/-- The levels of the paths are Segal spaces. -/
theorem isSegalSpace_pairTotal_row (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pairTotal s).obj a) :=
  isSegalSpace_hoPullbackFunctor _ _ (hY a) (hX a) (hX a)

/-- The levels of the homotopy fibre are Segal spaces. -/
theorem isSegalSpace_pairFibre_row (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pairFibre s y).obj a) :=
  have := kanComplex_stdSimplex_zero.{u}
  isSegalSpace_hoPullbackFunctor _ _ (hY a) (hX a) (isSegalSpace_const _)

omit hX hY in
/-- The end point map has the homotopy fibre as homotopy fibre. -/
theorem isHomotopyPullback_pairIncl (hX : ∀ a, IsSegalSpace (X.obj a))
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pairIncl s y).app a).app b)
      (((hoPullbackRows.snd s (pointRows y ≫ 𝟙 X)).app a).app b)
      (((pairProj s).app a).app b) (((pointRows y).app a).app b) := by
  have := (hX a).kanComplex_obj b
  have := (hY a).kanComplex_obj b
  have : SSet.KanComplex ((terminalRows.{u}.obj a).obj b) := kanComplex_stdSimplex_zero
  exact isHomotopyPullback_hoPullback_map_snd ((s.app a).app b) (𝟙 ((X.obj a).obj b))
    (((pointRows y).app a).app b)

omit hX hY in
/-- The marks of the homotopy fibre are the marks of the paths over the point. -/
theorem isPullback_marks :
    IsPullback (C := Type u)
      (((pairIncl s y).app (op ⦋0⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌))
      (((hoPullbackRows.snd s (pointRows y ≫ 𝟙 X)).app (op ⦋0⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌))
      (((pairProj s).app (op ⦋0⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌))
      (((pointRows y).app (op ⦋0⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌)) :=
  (isPullback_hoPullback_map_snd ((s.app (op ⦋0⦌)).app (op ⦋0⦌)) (𝟙 ((X _⦋0⦌) _⦋0⦌))
    (((pointRows y).app (op ⦋0⦌)).app (op ⦋0⦌))).map
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))

/-- The pinned homotopy fibre is the homotopy fibre of the pinned end point map over the marked
point. -/
theorem isFibreOver_pinned (a : SimplexCategoryᵒᵖ) :
    IsFibreOver ((pinnedMap (pairIncl s y)).app a) ((pinnedMap (pairProj s)).app a)
      (basePoint (markedPoint y) a) := by
  refine ⟨isSegalSpace_pinned_row (isSegalSpace_pairFibre_row y hX hY) a,
    isSegalSpace_pinned_row (isSegalSpace_pairTotal_row hX hY) a,
    isSegalSpace_pinned_row hX a, fun b => ?_⟩
  have hT : ∀ a, IsSegalSpace (terminalRows.{u}.obj a) := fun _ =>
    have := kanComplex_stdSimplex_zero.{u}
    isSegalSpace_const _
  have hF := isSegalSpace_pairFibre_row (s := s) y hX hY
  have hQ := isSegalSpace_pairTotal_row (s := s) hX hY
  have := (isSegalSpace_pinned_row hX a).kanComplex_obj b
  have := (isSegalSpace_pinned_row hQ a).kanComplex_obj b
  have := (isSegalSpace_pinned_row hT a).kanComplex_obj b
  have : ∀ (V : SimplicialObject (SimplicialObject SSet.{u})),
      SSet.KanComplex ((marksRow V a).obj b) := fun V =>
    (isSegalSpace_marksRow V a).kanComplex_obj b
  have := (hX a).kanComplex_obj b
  have := (hQ a).kanComplex_obj b
  have := (hF a).kanComplex_obj b
  have := (hT a).kanComplex_obj b
  have := (hF (op ⦋0⦌)).kanComplex_obj b
  have := (hQ (op ⦋0⦌)).kanComplex_obj b
  have := (hX (op ⦋0⦌)).kanComplex_obj b
  have := (hT (op ⦋0⦌)).kanComplex_obj b
  let j := pairIncl s y
  let p := pairProj s
  let q := hoPullbackRows.snd s (pointRows y ≫ 𝟙 X)
  let t : terminalRows ⟶ X := pointRows y
  have hw : j ≫ p = q ≫ t := pairIncl_comp_pairProj s y
  have hD := (isHomotopyPullback_discrete_iff _ _ _ _).2 (isPullback_marks (s := s) y)
  have w : ((pinnedMap j).app a).app b ≫ ((pinnedMap p).app a).app b =
      ((pinnedMap q).app a).app b ≫ ((pinnedMap t).app a).app b :=
    congrArg (fun f => (f.app a).app b)
      ((pinnedMap_comp j p).trans ((congrArg pinnedMap hw).trans (pinnedMap_comp q t).symm))
  have hV := isHomotopyPullback_pairIncl (s := s) y hX hY (op ⦋0⦌) b
  have wY := ((vertexPower.obj a).map_comp _ _).symm.trans
    ((congrArg (vertexPower.obj a).map hD.w).trans ((vertexPower.obj a).map_comp _ _))
  have wZ := ((vertexPower.obj a).map_comp _ _).symm.trans
    ((congrArg (vertexPower.obj a).map hV.w).trans ((vertexPower.obj a).map_comp _ _))
  have : ∀ T : Type u, SSet.KanComplex ((vertexPower.obj a).obj (discrete.obj T)) :=
    fun T => have := discrete_kanComplex.{u} T; kanComplex_vertexPower a _
  have := kanComplex_vertexPower a ((pairFibre s y _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((pairTotal s _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((X _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((terminalRows.{u} _⦋0⦌).obj b)
  have sq : IsHomotopyPullback (((pinnedMap j).app a).app b) (((pinnedMap q).app a).app b)
      (((pinnedMap p).app a).app b) (((pinnedMap t).app a).app b) :=
    .of_isWeakEquivalence_lift w (isWeakEquivalence_lift_hoPullback_map
      (congrArg (fun f => (f.app a).app b) (vertexLeg_naturality j))
      (congrArg (fun f => (f.app a).app b) (markLeg_naturality j))
      (congrArg (fun f => (f.app a).app b) (vertexLeg_naturality q))
      (congrArg (fun f => (f.app a).app b) (markLeg_naturality q))
      (congrArg (fun f => (f.app a).app b) (vertexLeg_naturality p))
      (congrArg (fun f => (f.app a).app b) (markLeg_naturality p))
      (congrArg (fun f => (f.app a).app b) (vertexLeg_naturality t))
      (congrArg (fun f => (f.app a).app b) (markLeg_naturality t))
      (wY := wY) (wZ := wZ)
      (isHomotopyPullback_pairIncl (s := s) y hX hY a b).isWeakEquivalence_lift
      (isWeakEquivalence_lift_vertexPower_map a hD.isWeakEquivalence_lift wY)
      (isWeakEquivalence_lift_vertexPower_map a hV.isWeakEquivalence_lift wZ) w)
  let e := (basePoint (markedPoint (W := terminalRows.{u}) terminalPoint) a).app b
  let d : ((pinned terminalRows.{u}).obj a).obj b ⟶ terminalSpace.{u}.obj b :=
    SSet.stdSimplex.isTerminalObj₀.from _
  have hd : IsWeakEquivalence d := @isWeakEquivalence_of_isIso _ _ _
    ⟨e, terminal_pinned_hom_ext _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have he : ((pinnedMap t).app a).app b = d ≫ (basePoint (markedPoint y) a).app b := by
    have nat : (basePoint (markedPoint (W := terminalRows.{u}) terminalPoint) a) ≫
        (pinnedMap t).app a = basePoint (markedPoint y) a := by
      refine (Category.assoc _ _ _).trans ?_
      rw [(pinnedMap t).naturality, ← Category.assoc]
      refine congrArg (· ≫ (pinned X).map _) (NatTrans.ext (funext fun b => ?_))
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (((pinnedMap t).app (op ⦋0⦌)).naturality _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      rw [SSet.const_comp]
      exact congrArg SSet.const ((mapPoint_markedPoint t terminalPoint).trans
        (congrArg markedPoint (mapPoint_pointRows y)))
    refine Eq.trans ?_ (congrArg (d ≫ ·) (congrArg (fun f => f.app b) nat))
    rw [NatTrans.comp_app, ← Category.assoc, terminal_pinned_hom_ext (d ≫ e) (𝟙 _),
      Category.id_comp]
  have w' : ((pinnedMap j).app a).app b ≫ ((pinnedMap p).app a).app b =
      ((toTerminalSpace _).app b) ≫ (basePoint (markedPoint y) a).app b := by
    rw [w, he, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hd (isWeakEquivalence_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans he) w w').1 sq

omit hX hY in
/-- The pinned homotopy fibre is a fibre over a point with a diagonal. -/
theorem isBasedFibre_pinned (hX : ∀ a, IsSegalSpace (X.obj a))
    (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b)) (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (Δ : X ⟶ Y) (hΔ : Δ ≫ s = 𝟙 X)
    (o : levelPoint (pairFibre s y) 0)
    (ho : mapPoint (pairIncl s y) o = mapPoint (Δ ≫ pairLift s) y) :
    IsBasedFibre (pinnedMap (pairIncl s y)) (pinnedMap (pairProj s))
      (pinnedMap (Δ ≫ pairLift s)) (markedPoint y) (markedPoint o) (pinnedMark (pairFibre s y))
      (pinnedMark (pairTotal s)) (pinnedMark X) := by
  have hF : ∀ b, IsSegalSpace (pairFibre s y ⋙ (evaluation _ _).obj b) := fun b =>
    have := kanComplex_stdSimplex_zero.{u}
    isSegalSpace_hoPullbackFunctor (Functor.whiskerRight s ((evaluation _ _).obj b))
      (Functor.whiskerRight (pointRows y ≫ 𝟙 X) ((evaluation _ _).obj b)) (hY' b) (hX' b)
      (isSegalSpace_const (Δ[0] : SSet.{u}))
  have hQ : ∀ b, IsSegalSpace (pairTotal s ⋙ (evaluation _ _).obj b) := fun b =>
    isSegalSpace_hoPullbackFunctor (Functor.whiskerRight s ((evaluation _ _).obj b))
      (Functor.whiskerRight (𝟙 X) ((evaluation _ _).obj b)) (hY' b) (hX' b) (hX' b)
  exact ⟨isMarked_pinned (isSegalSpace_pairFibre_row y hX hY) hF,
    isMarked_pinned (isSegalSpace_pairTotal_row hX hY) hQ, isMarked_pinned hX hX',
    isFibreOver_pinned (s := s) y hX hY,
    by rw [pinnedMap_comp, Category.assoc, pairLift_comp_pairProj, hΔ, pinnedMap_id],
    congrArg SSet.π₀.mk (((mapPoint_markedPoint _ o).trans (congrArg markedPoint ho)).trans
      (mapPoint_markedPoint _ y).symm)⟩

end HigherCat.Bridge
