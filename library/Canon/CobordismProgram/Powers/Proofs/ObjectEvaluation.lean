import Canon.CobordismProgram.Powers.Proofs.ArrowFamilies
import Canon.CobordismLow.Powers.Proofs.Cell

/-!
# Evaluation of maps at objects

An object of a diagram evaluates the spaces of maps out of it to the level of the target at the
same finite set.  An edge of the spaces of maps out of a diagram that is degenerate above every
vanishing index is invertible as soon as its values at the objects are, and a value at a finite
set is invertible as soon as its projections are.

## Main definitions

* `CobordismProgram.Powers.objectEval`

## Main results

* `CobordismProgram.Powers.isInvertibleEdge_level`
* `CobordismProgram.Powers.isInvertibleEdge_homSpaces_of_objects`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace CobordismProgram.Powers

open Canon Canon.GammaSpace CobordismLow.Powers
open Canon.MultiSimplicialSpace (directionFunctor zeroAbove toZeroAbove)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The index of the objects at a finite set. -/
abbrev objectsAt (n m : ℕ) : SegalGamma × (MultiSimplex n)ᵒᵖ :=
  (SegalGamma.mk m, op (HigherCat.zeroIndex n))

variable {Y Z : GammaSpace.{0} n} {m : ℕ}

/-- The degenerate cell of an object, with the generic simplex. -/
def degeneratePoint (y : (Y.obj (objectsAt n m)) _⦋0⦌) (κ : (MultiSimplex n)ᵒᵖ) :
    ((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)) _⦋0⦌ :=
  (((Y.map ((𝟙 _, (HigherCat.toZero κ.unop).op) :
      objectsAt n m ⟶ (SegalGamma.mk m, κ))).app (op ⦋0⦌) y, 𝟙 κ.unop) :
    (Y.obj (SegalGamma.mk m, κ)).obj (op ⦋0⦌) × (κ.unop ⟶ κ.unop))

variable (Z) in
/-- The evaluation of maps at an object. -/
noncomputable def objectEval (y : (Y.obj (objectsAt n m)) _⦋0⦌) :
    homSpaces Y Z ⟶ Z.level m where
  app κ := mapEval (Y ⊗ shape κ.unop) Z (SegalGamma.mk m, κ) (degeneratePoint y κ)
  naturality κ κ' g := by
    ext l φ
    let φ' : (Y ⊗ shape κ.unop) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z := φ
    let u : (SegalGamma.mk m, κ) ⟶ (SegalGamma.mk m, κ') := (𝟙 _, g)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ'.naturality u) l)
      (((((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op (degeneratePoint y κ)), mapSpace.idSimplex l) :
        ((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)).obj l × (SSet.stdSimplex.obj l.unop).obj l)
    refine Eq.trans ?_ h
    refine congrArg ((φ'.app _).app l) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · refine Eq.trans ?_ (NatTrans.naturality_apply (Y.map u)
        (SimplexCategory.const l.unop ⦋0⦌ 0).op (degeneratePoint y κ).1).symm
      refine congrArg ((Y.obj _).map _) ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Y.map_comp _ _) (op ⦋0⦌)) y)
      exact congrArg (fun v => (Y.map v).app (op ⦋0⦌) y)
        (Prod.ext (Category.comp_id _).symm
          (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)))
    · exact (Category.id_comp g.unop).trans (Category.comp_id g.unop).symm

/-- Evaluations at objects commute with the maps of finite sets. -/
theorem objectEval_levelMap {m' : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (y : (Y.obj (objectsAt n m)) _⦋0⦌) :
    objectEval Z y ≫ Z.levelMap f =
      objectEval Z ((Y.map ((f, 𝟙 _) : objectsAt n m ⟶ objectsAt n m')).app (op ⦋0⦌) y) := by
  ext κ l φ
  let φ' : (Y ⊗ shape κ.unop) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z := φ
  let u : (SegalGamma.mk m, κ) ⟶ (SegalGamma.mk m', κ) := (f, 𝟙 _)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ'.naturality u) l)
    (((((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op (degeneratePoint y κ)), mapSpace.idSimplex l) :
      ((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)).obj l × (SSet.stdSimplex.obj l.unop).obj l)
  refine Eq.trans h.symm ?_
  refine congrArg ((φ'.app _).app l) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · let z := (Y.map ((𝟙 _, (HigherCat.toZero κ.unop).op) :
      objectsAt n m ⟶ (SegalGamma.mk m, κ))).app (op ⦋0⦌) y
    change (Y.map u).app l ((Y.obj (SegalGamma.mk m, κ)).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op z) =
      (Y.obj (SegalGamma.mk m', κ)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        ((Y.map ((𝟙 _, (HigherCat.toZero κ.unop).op) :
          objectsAt n m' ⟶ (SegalGamma.mk m', κ))).app (op ⦋0⦌)
            ((Y.map ((f, 𝟙 _) : objectsAt n m ⟶ objectsAt n m')).app (op ⦋0⦌) y))
    refine (NatTrans.naturality_apply (Y.map u) _ z).trans ?_
    refine congrArg ((Y.obj _).map _) ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Y.map_comp _ _) (op ⦋0⦌)) y).symm.trans (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _) (op ⦋0⦌)) y))
    exact congrArg (fun v => (Y.map v).app (op ⦋0⦌) y)
      (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact Category.id_comp (𝟙 κ.unop)

/-- Evaluations at objects commute with change of source. -/
theorem homSpacesMap_objectEval {X : GammaSpace.{0} n} (x : X ⟶ Y)
    (w : (X.obj (objectsAt n m)) _⦋0⦌) :
    homSpacesMap x Z ≫ objectEval Z w = objectEval Z ((x.app _).app (op ⦋0⦌) w) := by
  ext κ l φ
  refine congrArg ((NatTrans.app (F := (Y ⊗ shape κ.unop) ⋙ tensorRight _) φ _).app l)
    (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine (NatTrans.naturality_apply (x.app _) _ _).trans ?_
  exact congrArg ((Y.obj _).map _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (x.naturality _) (op ⦋0⦌)) w)

/-- The product of a corepresented object with a shape is corepresented. -/
def objectShapeIso (m : ℕ) (κ : (MultiSimplex n)ᵒᵖ) :
    levelCorep m (HigherCat.zeroIndex n) ⊗ shape κ.unop ≅
      mapSpace.corep ((SegalGamma.mk m, κ) : SegalGamma × (MultiSimplex n)ᵒᵖ) :=
  NatIso.ofComponents
    (fun p =>
      { hom := { app := fun _ => ↾fun x => ((x.1.1, x.2.op) : (SegalGamma.mk m, κ) ⟶ p) }
        inv := { app := fun _ => ↾fun x =>
          (((x.1, (HigherCat.toZero p.2.unop).op) : objectsAt n m ⟶ p), x.2.unop) }
        hom_inv_id := by
          ext l x
          obtain ⟨⟨x₁, x₂⟩, h⟩ := x
          exact Prod.ext (Prod.ext rfl
            (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))) rfl })
    fun {p q} g => SSet.hom_ext fun l => by
      ext x
      rfl

variable (Z m) in
/-- The spaces of maps out of a corepresented object form a level. -/
theorem isIso_objectEval_corep :
    IsIso (objectEval Z (Y := levelCorep m (HigherCat.zeroIndex n))
      (𝟙 (objectsAt n m))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro κ
  have e : (objectEval Z (Y := levelCorep m (HigherCat.zeroIndex n))
      (𝟙 (objectsAt n m))).app κ =
      (mapSpace.isoOfIso (objectShapeIso m κ) Z ≪≫ mapSpace.evalCorep _ Z).hom := by
    ext l φ
    refine congrArg ((NatTrans.app (F := (_ ⊗ shape κ.unop) ⋙ tensorRight _) φ _).app l)
      (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl)
    · exact Category.id_comp _
    · exact Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    · rfl
  rw [e]
  exact Iso.isIso_hom _

/-- In a complete space with Segal maps an edge of a level is invertible when its projections
are. -/
theorem isInvertibleEdge_level (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (i : Fin n) (k : MultiSimplex n)
    (e : (((Z.level m).direction i k) _⦋1⦌) _⦋0⦌)
    (h : ∀ β, ((Z.level 1).direction i k).IsInvertibleEdge
      (((Z.levelMap (SegalGamma.proj m β)).app _).app (op ⦋0⦌) e)) :
    ((Z.level m).direction i k).IsInvertibleEdge e := by
  let L : ℕ → SimplicialSpace := fun m => (Z.level m).direction i k
  have hL : (L 1).IsCompleteSegalSpace :=
    (hZ.isComplete 1).isCompleteSegalSpace_direction (hZ'.gammaLevel (SegalGamma.mk 1)) i k
  choose d hd using fun β => exists_π₀_eq_degeneracy hL (h β)
  obtain ⟨c, hc⟩ := exists_mapπ₀_eq_of_forall
    (f := fun β => (Z.levelMap (SegalGamma.proj m β)).app (op ((directionFunctor i k).obj ⦋0⦌)))
    (hZ.segal m _) d
  obtain ⟨z, rfl⟩ := c.mk_surjective
  refine isInvertibleEdge_of_π₀_eq_degeneracy (z := z)
    (eq_of_forall_mapπ₀_eq
      (f := fun β => (Z.levelMap (SegalGamma.proj m β)).app (op ((directionFunctor i k).obj ⦋1⦌)))
      (hZ.segal m _) fun β => ?_)
  refine Eq.trans ?_ (SSet.mapπ₀_mk _ e).symm
  refine Eq.trans ?_ (hd β)
  rw [← hc β]
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ ((congrArg (SSet.mapπ₀ ((L 1).degeneracy ⦋1⦌))
    (SSet.mapπ₀_mk _ z)).trans (SSet.mapπ₀_mk _ _)).symm)
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Z.levelMap (SegalGamma.proj m β)).naturality
      ((directionFunctor i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) (op ⦋0⦌)) z)

/-- Restriction along composites. -/
theorem homSpacesMap_comp {X X' : GammaSpace.{0} n} (a : X' ⟶ X) (b : X ⟶ Y) :
    homSpacesMap (a ≫ b) Z = homSpacesMap b Z ≫ homSpacesMap a Z := by
  ext κ : 2
  change mapSpace.precomp ((a ≫ b) ▷ _) Z = mapSpace.precomp _ Z ≫ mapSpace.precomp _ Z
  rw [comp_whiskerRight, mapSpace.precomp_comp]

/-- Restriction along composites, at a point. -/
theorem homSpacesMap_comp_apply {X X' : GammaSpace.{0} n} (a : X' ⟶ X) (b : X ⟶ Y)
    (κ : (MultiSimplex n)ᵒᵖ) (z : ((homSpaces Y Z).obj κ) _⦋0⦌) :
    ((homSpacesMap a Z).app κ).app (op ⦋0⦌) (((homSpacesMap b Z).app κ).app (op ⦋0⦌) z) =
      ((homSpacesMap (a ≫ b) Z).app κ).app (op ⦋0⦌) z := by
  rw [homSpacesMap_comp]
  rfl

/-- A value of an edge at a point only depends on the component of the point. -/
theorem isInvertibleEdge_homSpacesMap_congr (i : Fin n) (k : MultiSimplex n)
    (η : (((homSpaces Y Z).direction i k) _⦋1⦌) _⦋0⦌)
    {p : SegalGamma × (MultiSimplex n)ᵒᵖ} {x x' : mapSpace.corep p ⟶ Y}
    (e : SSet.π₀.mk ((x.app p).app (op ⦋0⦌) (𝟙 p)) =
      SSet.π₀.mk ((x'.app p).app (op ⦋0⦌) (𝟙 p)))
    (h : ((homSpaces (mapSpace.corep p) Z).direction i k).IsInvertibleEdge
      (((homSpacesMap x' Z).app (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) η)) :
    ((homSpaces (mapSpace.corep p) Z).direction i k).IsInvertibleEdge
      (((homSpacesMap x Z).app (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) η) := by
  obtain ⟨u, rfl⟩ := exists_ofHom_powerMaps (Z := Z) Y _ η
  have hx : ∀ x : mapSpace.corep p ⟶ Y, mapSpace.ofHom x =
      (mapSpace.evalCorep p Y).inv.app (op ⦋0⦌) ((x.app p).app (op ⦋0⦌) (𝟙 p)) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (mapSpace.evalCorep p Y).hom_inv_id (op ⦋0⦌))
      (mapSpace.ofHom x)).symm
  have key := congrArg (SSet.mapπ₀ (u.app p ≫ (powerLevel Z p _).hom)) e.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at key
  refine isInvertibleEdge_congr ?_ h
  rw [← powerLevel_hom_app Y _ u p _ x (hx x), ← powerLevel_hom_app Y _ u p _ x' (hx x')]
  exact key

/-- An edge of the spaces of maps out of a diagram that is degenerate above a vanishing index in
the first direction is invertible when its values at the objects are. -/
theorem isInvertibleEdge_homSpaces_of_objects {N : ℕ} {Y Z : GammaSpace.{0} (N + 1)}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (hY : ∀ (m : SegalGamma) (l : MultiSimplex (N + 1)), l 0 = ⦋0⦌ →
      IsWeakEquivalence ((Y.levels.obj m).map (toZeroAbove 0 l).op))
    (k : MultiSimplex (N + 1)) (η : (((homSpaces Y Z).direction 0 k) _⦋1⦌) _⦋0⦌)
    (h : ∀ m (y : (Y.obj (objectsAt (N + 1) m)) _⦋0⦌),
      ((Z.level m).direction 0 k).IsInvertibleEdge
        (((objectEval Z y).app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) η)) :
    ((homSpaces Y Z).direction 0 k).IsInvertibleEdge η := by
  refine isInvertibleEdge_homSpaces hZ hZ' Y 0 k η fun p x => ?_
  obtain ⟨⟨m⟩, ⟨l⟩⟩ := p
  refine isInvertibleEdge_homSpaces_corep m 0 l hZ hZ' k _ fun v => ?_
  refine (congrArg (SimplicialSpace.IsInvertibleEdge _) (homSpacesMap_comp_apply _ x _ η)).mpr ?_
  generalize mapSpace.corepMap _ ≫ x = x'
  have hl : Function.update l 0 ⦋0⦌ 0 = ⦋0⦌ := Function.update_self _ _ _
  generalize Function.update l 0 ⦋0⦌ = l' at x' hl ⊢
  let a : objectsAt (N + 1) m ⟶ (SegalGamma.mk m, op l') := (𝟙 _, (HigherCat.toZero l').op)
  obtain ⟨c, hc⟩ : ∃ c, SSet.mapπ₀ (Y.map a) c =
      SSet.π₀.mk ((x'.app _).app (op ⦋0⦌) (𝟙 _)) := by
    obtain ⟨d, hd⟩ := (hY (SegalGamma.mk m) l' hl).bijective_mapπ₀.2
      (SSet.π₀.mk ((x'.app _).app (op ⦋0⦌) (𝟙 _)))
    have hz : zeroAbove 0 l' = HigherCat.zeroIndex (N + 1) := funext fun j => by
      change ite _ _ _ = _
      split_ifs with hj
      · rfl
      · rw [show j = 0 from le_antisymm (not_lt.1 hj) (Fin.zero_le j), hl]
    let b : (SegalGamma.mk m, op (zeroAbove 0 l')) ⟶ objectsAt (N + 1) m :=
      (𝟙 _, (eqToHom hz.symm).op)
    refine ⟨SSet.mapπ₀ (Y.map b) d, ?_⟩
    refine (SSet.mapπ₀_comp_apply (Y.map b) (Y.map a) d).symm.trans ?_
    refine (congrArg (fun g => SSet.mapπ₀ g d) (Y.map_comp b a).symm).trans ?_
    refine Eq.trans (congrArg (fun g => SSet.mapπ₀ (Y.map g) d) ?_) hd
    exact Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun j => by
      have : Subsingleton (l' j ⟶ zeroAbove 0 l' j) := by
        rw [hz]
        infer_instance
      exact Subsingleton.elim _ _))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨x₀, hx₀⟩ := mapSpace.ofHom_surjective
    ((mapSpace.evalCorep (objectsAt (N + 1) m) Y).inv.app (op ⦋0⦌) y)
  have hy : (x₀.app _).app (op ⦋0⦌) (𝟙 (objectsAt (N + 1) m)) = y :=
    (congrArg ((mapSpace.evalCorep (objectsAt (N + 1) m) Y).hom.app (op ⦋0⦌)) hx₀).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (mapSpace.evalCorep (objectsAt (N + 1) m) Y).inv_hom_id (op ⦋0⦌)) y)
  refine isInvertibleEdge_homSpacesMap_congr 0 k η (x' := mapSpace.corepMap a ≫ x₀) ?_ ?_
  · refine hc.symm.trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
    rw [← hy]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (x₀.naturality a) (op ⦋0⦌))
      (𝟙 (objectsAt (N + 1) m))).symm.trans ?_
    exact congrArg ((x₀.app _).app (op ⦋0⦌)) ((Category.id_comp a).trans (Category.comp_id a).symm)
  · refine (congrArg (SimplicialSpace.IsInvertibleEdge _)
      (homSpacesMap_comp_apply (mapSpace.corepMap a) x₀ _ η)).mp ?_
    refine SimplicialSpace.IsInvertibleEdge.map
      (Functor.whiskerLeft (directionFunctor 0 k).op (homSpacesMap (mapSpace.corepMap a) Z)) ?_
    let ev := objectEval Z (Y := levelCorep m (HigherCat.zeroIndex (N + 1)))
      (𝟙 (objectsAt (N + 1) m))
    have := isIso_objectEval_corep (Z := Z) (n := N + 1) m
    have hev := (h m y).map (Functor.whiskerLeft (directionFunctor 0 k).op (inv ev))
    rw [← hy, ← homSpacesMap_objectEval x₀] at hev
    refine (congrArg (SimplicialSpace.IsInvertibleEdge _) ?_).mp hev
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.hom_inv_id ev) (op ((directionFunctor 0 k).obj ⦋1⦌))) (op ⦋0⦌))
        (((homSpacesMap x₀ Z).app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) η))

end CobordismProgram.Powers
