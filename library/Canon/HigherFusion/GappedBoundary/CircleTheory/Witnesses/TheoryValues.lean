import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.GappedBoundary.CatCPresentation.Sanity
import Canon.HigherFusion.GappedBoundary.DiscLoop.Sanity
import Canon.Lemmas.HigherCat.ArrowEnds
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Values of theories on the framed bordisms of dimensions one to three

* A theory respects the faces of bordisms up to a path, so their sources and targets, and carries
  equivalent 1-manifolds to equivalent objects.
* The source of the disc, an empty 1-manifold, goes to the unit.
* In `Cat_ℂ` a 2-dimensional bordism goes to a right exact linear functor between the categories
  at its ends.
-/

noncomputable section

namespace HigherFusion.TheoryValues

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

universe u

/-- The target of a 1-morphism from `x` to `y` lies in the component of `y`. -/
theorem π₀_mk_target_homSpaceArrow (X : NUpleSimplicialSpace.{u} 2) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) :
    SSet.π₀.mk ((X.map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌)
      (objMap (homSpaceArrow X x y) f)) = SSet.π₀.mk y := by
  let v : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
    fun _ => SimplexCategory.const ⦋0⦌ _ 0
  have h := congrArg (SSet.mapπ₀ (X.map v.op)) (X.π₀_mk_map_homSpaceCell (K := zeroIndex 1) f 1)
  have h1 : v ≫ consEnd (zeroIndex 1) 1 = DiscLoopSanity.endOf 1 := by
    funext i
    fin_cases i
    · rfl
    · exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  have h2 : v ≫ toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) = 𝟙 _ :=
    funext fun i => Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have key : ∀ {k : Fin 2 → SimplexCategory} (g : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ k)
      (a : (X.obj (op k)) _⦋0⦌), (X.map v.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) a) =
        (X.map (v ≫ g).op).app (op ⦋0⦌) a := fun g a =>
    (congrArg (fun t => t.app (op ⦋0⦌) a) (X.map_comp g.op v.op)).symm
  rw [key, key, h1, h2] at h
  refine h.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) y) (X.map_id _)

/-- A 1-morphism is one between any two objects equivalent to its source and its target. -/
theorem exists_homSpaceArrow_eq {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (a : (X.obj (op loopArrowLevel)) _⦋0⦌)
    (hx : IsEquivalentObj X x ((X.map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) a))
    (hy : IsEquivalentObj X y ((X.map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) a)) :
    ∃ f : (X.homSpace x y).Obj, objMap (homSpaceArrow X x y) f = a := by
  have := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  have key (j : Fin 2) {z : X.Obj}
      (h : IsEquivalentObj X z ((X.map (DiscLoopSanity.endOf j).op).app (op ⦋0⦌) a)) :
      ∃ p : Δ[1] ⟶ X.zeroSlice _⦋0⦌,
        intervalVertex 0 ≫ p = SSet.const
          ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a) ∧
        intervalVertex 1 ≫ p = SSet.const (X.objZero z) := by
    have e : toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫ DiscLoopSanity.endOf j =
        (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) :
          ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 1)) := by
      funext i
      fin_cases i
      · rfl
      · exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋0⦌)
      ((congrArg (fun f : X.obj (op loopArrowLevel) ⟶ _ => SSet.π₀.mk (f.app (op ⦋0⦌) a))
        ((X.map_comp (DiscLoopSanity.endOf j).op (toZero _).op).symm.trans
          (congrArg (fun u => X.map u.op) e))).symm.trans
        (congrArg (SSet.mapπ₀ (X.map (toZero _).op))
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 h).symm))
    exact ⟨SSet.yonedaEquiv.symm γ.edge,
      (HigherBord.intervalVertex_zero_comp_yonedaEquiv_symm _).trans (congrArg SSet.const γ.src_eq),
      (HigherBord.intervalVertex_one_comp_yonedaEquiv_symm _).trans (congrArg SSet.const γ.tgt_eq)⟩
  obtain ⟨p, hp₀, hp₁⟩ := key 0 hx
  obtain ⟨q, hq₀, hq₁⟩ := key 1 hy
  exact ⟨SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁),
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const a))⟩

section Functor

variable {A K : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (Z : (symmMonoidalFun A K).Obj)

/-- A symmetric monoidal functor respects faces up to a path: the source and the target of its value
at a cell are its values at the source and the target. -/
theorem π₀_mk_evalAt_map {k k' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt K k'
        (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((K.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt K k p).app (op ⦋0⦌) Z)) := by
  have e : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2, (Functor.uncurry.obj B).map
      ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k')) =
      (B.obj (1 : ℕ)).map f := fun B => by
    simp [Functor.uncurry]
  have h := MonoidalFunSanity.π₀_mk_evalAt_map
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} 2).obj (zeroIndex 2)))
    (G := Functor.uncurry.obj K) Z
    ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k'))
    ⟨p, ULift.up (Quot.mk _ (toZero k.unop))⟩
  rw [e K] at h
  refine Eq.trans (congrArg (fun v => SSet.π₀.mk ((coherentNat.evalAt
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} 2).obj (zeroIndex 2)))
    (G := Functor.uncurry.obj K) (((1 : ℕ), k') : SegalGamma × _) v).app (op ⦋0⦌) Z)) ?_) h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun g : (A.obj (1 : ℕ)).obj k ⟶ _ => g.app (op ⦋0⦌) p) (e A).symm
  · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (hom_zeroIndex_ext _ _)

/-- A symmetric monoidal functor carries equivalent objects to equivalent objects. -/
theorem isEquivalentObj_evalAt (hK : IsCompleteNFoldSegal (K.obj (1 : ℕ)))
    {x y : (A.obj (1 : ℕ)).Obj} (h : IsEquivalentObj (A.obj (1 : ℕ)) x y) :
    IsEquivalentObj (K.obj (1 : ℕ))
      ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) x).app (op ⦋0⦌) Z)
      ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) y).app (op ⦋0⦌) Z) := by
  have hR : IsCompleteNFoldSegal ((symmMonoidalFun.resolution K).obj (1 : ℕ)) :=
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence
      ((symmMonoidalFun.resolutionUnit K).app (1 : ℕ))
      (fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app K _ M)
      (fun M => hK.2.1 M.unop) fun _ => inferInstance).1 hK
  have h' := (isEquivalentObj_iff_of_isCompleteNFoldSegal hR _ _).1
    (isEquivalentObj_objMap ((symmMonoidalFun.strictify Z).app (1 : ℕ)) h)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).2
    ((IsWeakEquivalence.bijective_mapπ₀ (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app K
      (1 : ℕ) (op (zeroIndex 2)))).1 ?_)
  exact ((symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (zeroIndex 2)) x).symm.trans h').trans
    (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (zeroIndex 2)) y)

/-- A symmetric monoidal functor carries the unit to a unit. -/
theorem isUnitObj_evalAt_unit (hK : IsSymmetricMonoidalComplete K) (e : (A.obj (0 : ℕ)).Obj) :
    IsUnitObj K ((symmMonoidalFun.evalAt K (op (zeroIndex 2))
      (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e)).app (op ⦋0⦌) Z) :=
  ⟨⟨fun m => (hK.2 m).1, hK.1.2⟩, _, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (hK.2 (1 : ℕ)) _ _).2 (MonoidalFunSanity.π₀_mk_coherentHom_evalAt_map
      (SegalGamma.unitHom (1 : ℕ)) (op (zeroIndex 2)) e Z).symm⟩

end Functor

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (Z : (symmMonoidalFun framedBordLoop.{1} K).Obj)

/-- The source of the disc, an empty 1-manifold, goes to a unit. -/
theorem isUnitObj_source_disc (hK : IsSymmetricMonoidalComplete K) :
    IsUnitObj K ((symmMonoidalFun.evalAt K (op (zeroIndex 2))
      ((((framedBordLoop.{1}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌)
        boundingDiscLoop)).app (op ⦋0⦌) Z) :=
  IsUnitObj.of_isEquivalentObj (hK.2 (1 : ℕ)) (isUnitObj_evalAt_unit Z hK _)
    (isEquivalentObj_symm
      (isEquivalentObj_evalAt Z (hK.2 (1 : ℕ)) DiscLoopSanity.source_boundingDiscLoop))

/-- A 2-dimensional bordism `w` goes to a right exact linear functor between the categories that
are the values at its source and at its target. -/
theorem exists_functor (P : CatCPresentation K)
    (w : (((framedBordLoop.{1}).obj (1 : ℕ)).obj (op loopArrowLevel)) _⦋0⦌) {A B : CatCObj}
    (hA : IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) ((symmMonoidalFun.evalAt K (op (zeroIndex 2))
      ((((framedBordLoop.{1}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w)).app
        (op ⦋0⦌) Z))
    (hB : IsEquivalentObj (K.obj (1 : ℕ)) (P.obj B) ((symmMonoidalFun.evalAt K (op (zeroIndex 2))
      ((((framedBordLoop.{1}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w)).app
        (op ⦋0⦌) Z)) :
    ∃ f : A ⟶ B, IsEquivalentObj ((K.obj (1 : ℕ)).curry _⦋1⦌)
      (objMap (homSpaceArrow _ (P.obj A) (P.obj B)) (P.one f))
      ((symmMonoidalFun.evalAt K (op loopArrowLevel) w).app (op ⦋0⦌) Z) := by
  have hK := P.monoidal.2 (1 : ℕ)
  have e (j : Fin 2) {E : CatCObj} (h : IsEquivalentObj (K.obj (1 : ℕ)) (P.obj E)
      ((symmMonoidalFun.evalAt K (op (zeroIndex 2))
        ((((framedBordLoop.{1}).obj (1 : ℕ)).map (DiscLoopSanity.endOf j).op).app (op ⦋0⦌) w)).app
          (op ⦋0⦌) Z)) :
      IsEquivalentObj (K.obj (1 : ℕ)) (P.obj E)
        (((K.obj (1 : ℕ)).map (DiscLoopSanity.endOf j).op).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt K (op loopArrowLevel) w).app (op ⦋0⦌) Z)) :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 h).trans
        (π₀_mk_evalAt_map Z (DiscLoopSanity.endOf j).op w))
  obtain ⟨g, hg⟩ := exists_homSpaceArrow_eq hK _ (e 0 hA) (e 1 hB)
  obtain ⟨f, hf⟩ := P.isCatC.one_essSurj g
  exact ⟨f, Eq.subst (motive := fun t => IsEquivalentObj _ _ t) hg
    (isEquivalentObj_objMap (homSpaceArrow _ _ _) hf)⟩

end HigherFusion.TheoryValues

end
