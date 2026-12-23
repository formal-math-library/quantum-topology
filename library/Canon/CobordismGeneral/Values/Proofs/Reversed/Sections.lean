import Canon.CobordismGeneral.Values.Proofs.Exchange.Chain
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# The fibres over chains at the last index zero

At the last index zero a trisimplicial space is a bisimplicial space in the first two directions.
The fibre over a chain of objects, at that index, is a union of components of the level of the
chain in the pinned space: that of the points whose vertices have the objects of the chain as
marks. So an object of the homotopy bicategory of the fibre is an edge between two marks and a
1-morphism gives a cell between two such edges.

## Main definitions and results

* `CobordismGeneral.Values.plane`: the bisimplicial space at the last index zero.
* `CobordismGeneral.Values.sectionCells`: the inclusion, with `sectionCells_comp` and
  `isComponentInclusion_sectionCells`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismGeneral.Exchange

noncomputable section

namespace CobordismGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- A trisimplicial space at the last index zero. -/
abbrev plane (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  W ⋙ (Functor.whiskeringRight _ _ _).obj
    ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌))

/-- The marks of a chain, as a point of the powers of the marks by its vertices. -/
def chainMarks (c : ChainShape (Objects W)) :
    terminalSpace.{0} ⟶ (vertexRows (discreteSpace (levelPoint (plane W) 0))).obj (op ⦋c.len⦌) where
  app p := vertexPower.lift _ fun v => (SSet.const (c.mark v) :
    (Δ[0] : SSet.{0}) ⟶ (discreteSpace (levelPoint (plane W) 0)).obj p)

/-- The maps from the marks of a chain. -/
theorem chainMarks_markLeg (c : ChainShape (Objects W)) :
    Functor.whiskerRight (pointRows (chainPoint c)) ((evaluation _ _).obj (op ⦋0⦌)) =
      chainMarks c ≫ (markLeg (plane W)).app (op ⦋c.len⦌) := by
  have key : ∀ γ : terminalSpace.{0} ⟶
      (vertexRows ((plane W) _⦋0⦌)).obj (op ⦋c.len⦌), ∀ p, γ.app p = γ.app (op ⦋0⦌) ≫
        ((vertexRows ((plane W) _⦋0⦌)).obj (op ⦋c.len⦌)).map
          (SimplexCategory.const p.unop ⦋0⦌ 0).op := fun γ p =>
    (Category.id_comp _).symm.trans (γ.naturality (SimplexCategory.const p.unop ⦋0⦌ 0).op)
  refine NatTrans.ext (funext fun p => (key _ p).trans
      (Eq.trans (congrArg (· ≫ _) ?_) (key _ p).symm))
  refine SSet.yonedaEquiv.injective ((mapPoint_pointRows (chainPoint c)).trans (funext fun v => ?_))
  exact (pointsMap_app_zero ((plane W) _⦋0⦌) (c.mark v)).symm

/-- The fibre over a chain at the last index zero, in the level of the chain of the pinned
space. -/
def sectionCells (c : ChainShape (Objects W)) :
    (chainFibre W).obj c ⋙ (evaluation _ _).obj (op ⦋0⦌) ⟶
      (pinned (plane W)).obj (op ⦋c.len⦌) :=
  hoPullbackFunctor.map (f := Functor.whiskerRight (objectLeg W (op ⦋c.len⦌))
      ((evaluation _ _).obj (op ⦋0⦌)))
    (g := Functor.whiskerRight (pointRows (chainPoint c)) ((evaluation _ _).obj (op ⦋0⦌)))
    (f' := (vertexLeg (plane W)).app (op ⦋c.len⦌)) (g' := (markLeg (plane W)).app (op ⦋c.len⦌))
    (𝟙 _) (chainMarks c) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (chainMarks_markLeg c))

/-- The inclusion commutes with the maps of chains. -/
theorem sectionCells_comp {c d : ChainShape (Objects W)} (f : c ⟶ d) :
    Functor.whiskerRight ((chainFibre W).map f) ((evaluation _ _).obj (op ⦋0⦌)) ≫ sectionCells d =
      sectionCells c ≫ (pinned (plane W)).map f.index.op := by
  refine NatTrans.ext (funext fun p => ?_)
  simp only [sectionCells, chainFibre, Bridge.pinned, hoPullbackRows, hoPullbackRows.map,
    hoPullbackFunctor.map]
  erw [NatTrans.comp_app, NatTrans.comp_app]
  dsimp only [Functor.whiskerRight_app, evaluation_obj_map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _)) (f.mark_eq v).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The marks of a chain are a component of the families of marks. -/
theorem isComponentInclusion_chainMarks (c : ChainShape (Objects W)) (p : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((chainMarks c).app p) := by
  refine ⟨fun l x y _ => (SSet.stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _),
    ?_⟩
  rintro m s v ⟨x, hx⟩
  exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0), hx⟩

/-- The inclusion is levelwise an inclusion of path components. -/
theorem isComponentInclusion_sectionCells (c : ChainShape (Objects W)) (p : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((sectionCells c).app p) :=
  (IsComponentInclusion.of_isIso (𝟙 _)).hoPullback_map (isComponentInclusion_chainMarks c p)
    (.of_isIso (𝟙 _)) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (congrArg (fun t => t.app p) (chainMarks_markLeg c)))

/-- The points with the marks of a chain are in the image. -/
theorem mem_range_sectionCells (c : ChainShape (Objects W)) {p : SimplexCategoryᵒᵖ}
    (P : (((pinned (plane W)).obj (op ⦋c.len⦌)).obj p) _⦋0⦌)
    (hP : (((marksLeg (plane W)).app (op ⦋c.len⦌)).app p).app (op ⦋0⦌) P = c.mark) :
    P ∈ Set.range (((sectionCells c).app p).app (op ⦋0⦌)) := by
  have hid : ∀ {X : SSet.{0}}, IsComponentInclusion (𝟙 X) := fun {X} => .of_isIso (𝟙 X)
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (iX := 𝟙 (((plane W).obj (op ⦋c.len⦌)).obj p)) (iY := (chainMarks c).app p)
    (iZ := 𝟙 (((vertexRows ((plane W) _⦋0⦌)).obj (op ⦋c.len⦌)).obj p))
    hid (isComponentInclusion_chainMarks c p) hid
    (f' := ((objectLeg W (op ⦋c.len⦌)).app p).app (op ⦋0⦌))
    (g' := ((pointRows (chainPoint c)).app p).app (op ⦋0⦌))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (congrArg (fun t => t.app p) (chainMarks_markLeg c)))
    (SSet.yonedaEquiv.symm P) (fun t => ⟨_, rfl⟩) fun t =>
        ⟨t, (((congrArg (fun k : Δ[0] ⟶ _ => k.app (op ⦋0⦌) t) (symm_comp_eq_const P
      (hoPullback.snd (((objectLeg W (op ⦋c.len⦌)).app p).app (op ⦋0⦌))
        (((markLeg (plane W)).app (op ⦋c.len⦌)).app p)))).trans (const_app_vertex _ t)).trans
            hP).symm⟩
  exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩

/-- The marks of the points of a fibre are those of the chain. -/
theorem sectionCells_marksLeg (c : ChainShape (Objects W)) (p : SimplexCategoryᵒᵖ) :
    (sectionCells c).app p ≫ ((marksLeg (plane W)).app (op ⦋c.len⦌)).app p =
      hoPullback.snd _ _ ≫ (chainMarks c).app p :=
  hoPullback.map_snd (𝟙 _) ((chainMarks c).app p) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (congrArg (fun t => t.app p) (chainMarks_markLeg c)))

/-- A point of a fibre, as a point of the pinned space with the marks of the chain. -/
abbrev sectionPoint (c : ChainShape (Objects W)) (z : levelPoint ((chainFibre W).obj c) 0) :
    levelPoint (pinned (plane W)) c.len :=
  ((sectionCells c).app (op ⦋0⦌)).app (op ⦋0⦌) z

/-- Its marks are the objects of the chain. -/
theorem marksOf_sectionPoint (c : ChainShape (Objects W))
    (z : levelPoint ((chainFibre W).obj c) 0) : marksOf (sectionPoint c z) = c.mark :=
  congrArg (fun k => k.app (op ⦋0⦌) z) (sectionCells_marksLeg c (op ⦋0⦌))

/-- It commutes with the maps of chains. -/
theorem levelMap_sectionPoint {c d : ChainShape (Objects W)} (f : c ⟶ d)
    (z : levelPoint ((chainFibre W).obj c) 0) :
    levelMap f.index (sectionPoint c z) = sectionPoint d (mapPoint ((chainFibre W).map f) z) :=
  (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (sectionCells_comp f)).symm

/-- The inclusion contains the arrows between its points. -/
theorem containsArrows_sectionCells (c : ChainShape (Objects W)) :
    ContainsArrows (sectionCells c) := by
  intro e he _
  obtain ⟨z, hz⟩ := he
  let M := (marksLeg (plane W)).app (op ⦋c.len⦌)
  have hnat : (M.app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeSource ((pinned (plane W)).obj (op ⦋c.len⦌)) e) = (M.app (op ⦋1⦌)).app (op ⦋0⦌) e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (M.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (op ⦋0⦌)) e
  refine mem_range_sectionCells c e (hnat.symm.trans ?_)
  rw [← hz]
  exact marksOf_sectionPoint c z

end CobordismGeneral.Values
