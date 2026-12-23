import Canon.CobordismProgram.Powers.Proofs.GlobularCore
import Canon.CobordismProgram.Powers.Proofs.ObjectEvaluation
import Canon.CobordismLow.Powers.Proofs.Principle

/-!
# Essential constancy from fully dualizable objects

Let `A` be a functor on Segal's category with globular values, every object of which lies, up to
homotopy, in the image of a tuple of objects that every map out of `A` carries to fully
dualizable ones.  An edge between maps out of `A` then gives at each such object a map into the
power of the target by the arrow, so it is invertible there and hence everywhere.  So the
symmetric monoidal functors out of `A` into every target form an `∞`-groupoid.

## Main results

* `CobordismProgram.Powers.isInvertibleEdge_core_homSpaces`
* `CobordismProgram.Powers.isEssentiallyConstant_symmMonoidalFun_of_fullyDualizable`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd)

namespace CobordismProgram.Powers

open Canon Canon.GammaSpace CobordismLow.Powers HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor toZeroAbove)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The value of a map into a power at a point of the shape is that of the map out of the
product. -/
theorem curry_app_comp_evalPow {W : MultiSimplicialSpace.{0} n} {X Z : GammaSpace.{0} n}
    (v : constantLevels W ⊗ X ⟶ Z) (p : SegalGamma × (MultiSimplex n)ᵒᵖ) (w : (W.obj p.2) _⦋0⦌) :
    (MonoidalClosed.curry v).app p ≫ evalPow Z W p w =
      lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 (X.obj p)) ≫ v.app p := by
  have h : (constantLevels W ◁ MonoidalClosed.curry v) ≫ (ihom.ev
      (constantLevels W)).app Z = v := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have e : (MonoidalClosed.curry v).app p ≫
        lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 _) =
      lift (SSet.const (Y := (constantLevels W).obj p) w) (𝟙 (X.obj p)) ≫
        (constantLevels W ◁ MonoidalClosed.curry v).app p := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [SSet.comp_const]
    · simp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·) (NatTrans.congr_app h p))))

/-- The value of an edge at an object only depends on the component of the object. -/
theorem π₀_mk_objectEval_congr {Y Z : GammaSpace.{0} n} {m : ℕ} {κ : (MultiSimplex n)ᵒᵖ}
    (η : ((homSpaces Y Z).obj κ) _⦋0⦌) {y y' : (Y.obj (objectsAt n m)) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (((objectEval Z y).app κ).app (op ⦋0⦌) η) =
      SSet.π₀.mk (((objectEval Z y').app κ).app (op ⦋0⦌) η) := by
  obtain ⟨φ, rfl⟩ := mapSpace.ofHom_surjective η
  let g : Y.obj (objectsAt n m) ⟶ Z.obj (SegalGamma.mk m, κ) :=
    lift (Y.map ((𝟙 _, (HigherCat.toZero κ.unop).op) : objectsAt n m ⟶ (SegalGamma.mk m, κ)))
      (SSet.const (Y := (shape κ.unop).obj (SegalGamma.mk m, κ)) (𝟙 κ.unop)) ≫
        φ.app (SegalGamma.mk m, κ)
  have hg : ∀ y, ((objectEval Z y).app κ).app (op ⦋0⦌) (mapSpace.ofHom φ) =
      g.app (op ⦋0⦌) y := fun y => by
    refine congrArg ((φ.app (SegalGamma.mk m, κ)).app (op ⦋0⦌)) ?_
    change ((Y ⊗ shape κ.unop).obj (SegalGamma.mk m, κ)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (degeneratePoint y κ) = _
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    rfl
  have := congrArg (SSet.mapπ₀ g) e
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hg, ← hg] at this

/-- The pointed form of a functor on Segal's category. -/
abbrev pointedForm (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n) :
    GammaSpace.{0} n :=
  (indexEquivalence n).inverse ⋙ Functor.uncurry.obj A

variable (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n)

/-- A functor on Segal's category is read off its pointed form. -/
noncomputable def pointedFormIso : A ≅ ofGammaSpace (pointedForm A) :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change _ = (A.map (fromCanonGamma.map (𝟙 (toCanonGamma.obj m)))).app k ≫ (A.obj m).map g
      exact ((congrArg (· ≫ _) ((congrArg (fun u => (A.map u).app k)
        (fromCanonGamma.map_id (toCanonGamma.obj m))).trans
          (NatTrans.congr_app (A.map_id m) k))).trans (Category.id_comp _)).symm)
    fun {m m'} f => by
      refine NatTrans.ext (funext fun k => ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change _ = (A.map (fromCanonGamma.map (toCanonGamma.map f))).app k ≫ (A.obj m').map (𝟙 k)
      rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm

variable {N : ℕ} {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)}
  (hglob : ∀ (m : HigherCat.SegalGamma) (i : Fin (N + 1)) (k : Fin (N + 1) → SimplexCategory),
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ A.obj m))

/-- An object is **sent to fully dualizable objects** when every map into a complete target
carries it to one. -/
def IsSentToFullyDualizable (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  ∀ (B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)),
    HigherCat.IsSymmetricMonoidalComplete B → ∀ G : A ⟶ B, HigherCat.IsFullyDualizable B
      (((G.app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) x)

variable {Z : GammaSpace.{0} (N + 1)} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : IsInjectivelyFibrant Z)

include hglob hZ hZ'

/-- **The edge at an object.** At an object sent to fully dualizable objects the edges of the core
of the spaces of maps are invertible. -/
theorem isInvertibleEdge_objectEval_of_fullyDualizable
    (y : ((pointedForm A).obj (objectsAt (N + 1) 1)) _⦋0⦌) (hy : IsSentToFullyDualizable y)
    (k : MultiSimplex (N + 1))
    (f : (((homSpaces (pointedForm A) Z).core.direction 0 k) _⦋1⦌) _⦋0⦌) :
    ((Z.level 1).direction 0 k).IsInvertibleEdge
      (((objectEval Z y).app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌)
        (((homSpaces (pointedForm A) Z).coreι.app (op ((directionFunctor 0 k).obj ⦋1⦌))).app
          (op ⦋0⦌) f)) := by
  let Y := pointedForm A
  let κ := (directionFunctor 0 k).obj ⦋1⦌
  let W := cellShape κ
  let U := homSpaces Y Z
  have hC := isCompleteSegalSpace_direction_homSpaces hZ hZ' Y
  have hU := isInjectivelyFibrant_homSpaces Y hZ'
  -- the edge is a map out of the walking cell
  obtain ⟨c, hc⟩ := (isWeakEquivalence_mapEval_cellShape
    (MultiSimplicialSpace.isInjectivelyFibrant_core hU)
    (MultiSimplicialSpace.isCompleteNFoldSegalSpace_core hC hU).toIsNFoldSegalSpace
    κ).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨c, rfl⟩ := c.mk_surjective
  obtain ⟨ψ₀, rfl⟩ := mapSpace.ofHom_surjective c
  let ψ : W ⟶ U := ψ₀ ≫ U.coreι
  have hψ : SSet.π₀.mk ((ψ.app (op κ)).app (op ⦋0⦌) (cellPoint (𝟙 κ))) =
      SSet.π₀.mk ((U.coreι.app (op κ)).app (op ⦋0⦌) f) := by
    have e := ((SSet.mapπ₀_mk (U.coreι.app (op κ)) _).symm.trans
      (congrArg (SSet.mapπ₀ (U.coreι.app (op κ))) ((SSet.mapπ₀_mk _ _).symm.trans hc))).trans
        (SSet.mapπ₀_mk (U.coreι.app (op κ)) f)
    refine Eq.trans ?_ e
    refine congrArg SSet.π₀.mk (congrArg ((U.coreι.app (op κ)).app (op ⦋0⦌))
      (congrArg ((ψ₀.app (op κ)).app (op ⦋0⦌)) ?_))
    change cellPoint (𝟙 κ) =
      ((cellShape κ).obj (op κ)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (cellPoint (𝟙 κ))
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  -- read as a map into the power by the walking cell
  let v : constantLevels W ⊗ Y ⟶ Z := (β_ _ _).hom ≫ homSpacesEquiv Y Z W ψ
  let φ₀ : Y ⟶ cotensor Z W := MonoidalClosed.curry v
  have hι := isIso_postcomp_corePowerι Z W (X := Y) (isWeakEquivalence_map_toZeroAbove hglob)
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((mapSpace.postcomp Y (corePowerι Z W)).app (op ⦋0⦌)))).2
      (mapSpace.ofHom φ₀)
  obtain ⟨φ, rfl⟩ := mapSpace.ofHom_surjective x
  have hφ : φ ≫ corePowerι Z W = φ₀ :=
    mapSpace.ofHom_injective ((mapSpace.postcomp_ofHom φ _).symm.trans hx)
  -- a fully dualizable object of the power is an invertible cell
  let B := ofGammaSpace (corePower Z W)
  have hB := isSymmetricMonoidalComplete_ofGammaSpace
    (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower W hZ hZ')
  have mem := coreEval_mem_invertibleSimplices k ⦋1⦌ hZ hZ'
    (hy B hB ((pointedFormIso A).hom ≫ gammaMap φ)) (𝟙 ⦋1⦌)
  obtain ⟨g, hg, hg'⟩ := Eq.mp (congrArg (· ∈ ((Z.level 1).direction 0 k).invertibleClasses)
    ((congrArg (fun g => SSet.mapπ₀ g _) (((Z.level 1).direction 0 k).map_id (op ⦋1⦌))).trans
      (SSet.mapπ₀_id_apply _))) mem
  refine isInvertibleEdge_congr (hg.trans ?_) hg'
  let t : ((SegalGamma.mk 1, op (HigherCat.zeroIndex (N + 1))) :
      SegalGamma × (MultiSimplex (N + 1))ᵒᵖ) ⟶ (SegalGamma.mk 1, op κ) :=
    (𝟙 _, (HigherCat.toZero κ).op)
  have key : φ.app _ ≫ coreEval Z κ =
      Y.map t ≫ lift (SSet.const (Y := (constantLevels W).obj (SegalGamma.mk 1, op κ))
        (cellPoint (𝟙 κ))) (𝟙 _) ≫ v.app _ := by
    refine Eq.trans ?_ (congrArg (Y.map t ≫ ·)
      (curry_app_comp_evalPow v (SegalGamma.mk 1, op κ) (cellPoint (𝟙 κ))))
    refine Eq.trans ?_ ((congrArg (· ≫ evalPow Z W (SegalGamma.mk 1, op κ) (cellPoint (𝟙 κ)))
      (φ₀.naturality t)).symm.trans (Category.assoc _ _ _))
    rw [← hφ]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  refine (congrArg SSet.π₀.mk (Eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) y)
    (show _ = ((objectEval Z y).app (op κ)).app (op ⦋0⦌)
      ((ψ.app (op κ)).app (op ⦋0⦌) (cellPoint (𝟙 κ))) from ?_))).trans ?_
  · refine congrArg ((NatTrans.app (F := (Y ⊗ shape κ) ⋙ tensorRight _)
      ((ψ.app (op κ)).app (op ⦋0⦌) (cellPoint (𝟙 κ))) _).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    change _ = ((Y ⊗ shape κ).obj (SegalGamma.mk 1, op κ)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (degeneratePoint y (op κ))
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    rfl
  · have e := congrArg (SSet.mapπ₀ ((objectEval Z y).app (op κ))) hψ
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e

/-- The edges of the core of the spaces of maps are invertible when every object comes from a
tuple of objects sent to fully dualizable ones. -/
theorem isInvertibleEdge_core_homSpaces
    (hdual : ∀ x : (A.obj (1 : ℕ)).Obj, ∃ (m : ℕ) (u : SegalGamma.mk m ⟶ SegalGamma.mk 1)
      (y : ((pointedForm A).obj (objectsAt (N + 1) m)) _⦋0⦌),
      SSet.π₀.mk x = SSet.π₀.mk (((pointedForm A).map
        ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) ∧
      ∀ β, IsSentToFullyDualizable (((pointedForm A).map ((SegalGamma.proj m β, 𝟙 _) :
        objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y))
    (k : MultiSimplex (N + 1))
    (f : (((homSpaces (pointedForm A) Z).core.direction 0 k) _⦋1⦌) _⦋0⦌) :
    ((homSpaces (pointedForm A) Z).direction 0 k).IsInvertibleEdge
      (((homSpaces (pointedForm A) Z).coreι.app (op ((directionFunctor 0 k).obj ⦋1⦌))).app
        (op ⦋0⦌) f) := by
  let η := ((homSpaces (pointedForm A) Z).coreι.app (op ((directionFunctor 0 k).obj ⦋1⦌))).app
    (op ⦋0⦌) f
  have hnat : ∀ {m m' : ℕ} (u : SegalGamma.mk m ⟶ SegalGamma.mk m')
      (y : ((pointedForm A).obj (objectsAt (N + 1) m)) _⦋0⦌),
      ((Z.levelMap u).app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌)
          (((objectEval Z y).app _).app (op ⦋0⦌) η) =
        ((objectEval Z (((pointedForm A).map ((u, 𝟙 _) :
          objectsAt (N + 1) m ⟶ objectsAt (N + 1) m')).app (op ⦋0⦌) y)).app _).app (op ⦋0⦌) η :=
    fun u y => ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (objectEval_levelMap u y) _) (op ⦋0⦌)) η
  have one : ∀ x, ((Z.level 1).direction 0 k).IsInvertibleEdge
      (((objectEval Z x).app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) η) := fun x => by
    obtain ⟨m, u, y, e, hy⟩ := hdual x
    refine isInvertibleEdge_congr (π₀_mk_objectEval_congr η e).symm ?_
    rw [← hnat u y]
    refine SimplicialSpace.IsInvertibleEdge.map
      (Functor.whiskerLeft (directionFunctor 0 k).op (Z.levelMap u)) ?_
    refine isInvertibleEdge_level hZ hZ' 0 k _ fun β => ?_
    refine (congrArg (SimplicialSpace.IsInvertibleEdge _) (hnat (SegalGamma.proj m β) y)).mpr ?_
    exact isInvertibleEdge_objectEval_of_fullyDualizable hglob hZ hZ' _ (hy β) k f
  refine isInvertibleEdge_homSpaces_of_objects hZ hZ'
    (fun m l hl => isWeakEquivalence_map_toZeroAbove hglob m 0 l hl) k η fun m y => ?_
  refine isInvertibleEdge_level hZ hZ' 0 k _ fun β => ?_
  exact (congrArg (SimplicialSpace.IsInvertibleEdge _) (hnat (SegalGamma.proj m β) y)).mpr (one _)

omit hZ hZ'

/-- **Essential constancy.** Symmetric monoidal functors out of `A` into every target form an
`∞`-groupoid when every object of `A` comes from a tuple of objects sent to fully dualizable
ones. -/
theorem isEssentiallyConstant_symmMonoidalFun_of_fullyDualizable
    (hdual : ∀ x : (A.obj (1 : ℕ)).Obj, ∃ (m : ℕ) (u : SegalGamma.mk m ⟶ SegalGamma.mk 1)
      (y : ((pointedForm A).obj (objectsAt (N + 1) m)) _⦋0⦌),
      SSet.π₀.mk x = SSet.π₀.mk (((pointedForm A).map
        ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) ∧
      ∀ β, IsSentToFullyDualizable (((pointedForm A).map ((SegalGamma.proj m β, 𝟙 _) :
        objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y))
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant (HigherCat.symmMonoidalFun A C) := by
  intro k
  obtain ⟨Z, β, hZ, hZ', hβ⟩ := exists_fibrant_model hC
  change HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp (Functor.uncurry.obj A ◁
    (Functor.whiskerLeft _ ((HigherCat.NUpleSimplicialSpace.cell.{0} (N + 1)).map
      (HigherCat.toZero k)) : cellDiagram k ⟶ cellDiagram (HigherCat.zeroIndex (N + 1))))
        (Functor.uncurry.obj C))
  refine isWeakEquivalence_precomp_cell hC hZ' hβ (Functor.uncurry.obj A) k ?_
  let Y := pointedForm A
  let V := constantLevels (cellShape k)
  let V₀ : GammaSpace.{0} (N + 1) := constantLevels (cellShape (HigherCat.zeroIndex (N + 1)))
  let T := (HigherCat.NUpleSimplicialSpace.cell.{0} (N + 1)).map (HigherCat.toZero k)
  let T' : V ⟶ V₀ := Functor.whiskerLeft _ T
  have hT : IsWeakEquivalence (mapSpace.precomp (Y ◁ T') Z) :=
    (isWeakEquivalence_precomp_homSpaces_iff T).1
      (isWeakEquivalence_precomp_cellShape_of_isInvertibleEdge
        (isCompleteSegalSpace_direction_homSpaces hZ hZ' Y) (isInjectivelyFibrant_homSpaces Y hZ')
        (isInvertibleEdge_core_homSpaces hglob hZ hZ' hdual) k)
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (mapSpace.diagramExpIso V Y Z).hom)).1 ?_
  rw [postcomp_constPow_comp_diagramExpIso,
    show snd V Y = ((β_ V Y).hom ≫ Y ◁ T') ≫ fst Y V₀ by simp,
    mapSpace.precomp_comp, mapSpace.precomp_comp]
  have : IsIso (fst Y V₀) := by
    have : ∀ p q, IsIso (((fst Y V₀).app p).app q) := fun p q => by
      rw [isIso_iff_bijective]
      refine ⟨fun x y h => Prod.ext h ?_, fun x =>
        ⟨(x, ULift.up (Quot.mk _ (HigherCat.toZero p.2.unop))), rfl⟩⟩
      obtain ⟨_, ⟨⟨f⟩⟩⟩ := x
      obtain ⟨_, ⟨⟨g⟩⟩⟩ := y
      exact congrArg (fun e => ULift.up (Quot.mk _ e)) (funext fun _ => Subsingleton.elim _ _)
    have : ∀ p, IsIso ((fst Y V₀).app p) := fun p => NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (mapSpace.precomp (fst Y V₀) Z) :=
    Iso.isIso_hom (mapSpace.isoOfIso (asIso (fst Y V₀)).symm Z)
  have : IsIso (mapSpace.precomp (β_ V Y).hom Z) :=
    Iso.isIso_hom (mapSpace.isoOfIso (β_ V Y).symm Z)
  exact (IsWeakEquivalence.of_isIso _).comp (hT.comp (IsWeakEquivalence.of_isIso _))

end CobordismProgram.Powers
