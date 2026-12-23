/-
Families of pinned loops as families of arrows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHomCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue

/-!
# Families of pinned loops

A family of pinned edges with the marks of two objects is a family of arrows between them.  Then
the arrow of a path of the pinned edges is the image of the morphism of the path of the arrows,
and homotopic families of objects give objects of the homotopy category isomorphic naturally in
the paths of the parameters.

## Main results

* `FusionFieldTheory.Handles.arrow_edgeFunctor_map_pathHom`: paths of arrows as cells.
* `FusionFieldTheory.Handles.exists_iso_of_homotopy`: **homotopic families are isomorphic.**
* `FusionFieldTheory.Handles.exists_family_arrFunctor`: **pinned families are families of
  arrows.**
* `FusionFieldTheory.Handles.exists_family_read`: **and are read in a target as such.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor zeroFunctor pairPins
  objMark)

noncomputable section

namespace FusionFieldTheory.Handles

section Homotopy

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- A path and its endpoint, after a map. -/
theorem intervalVertex_comp_family {K Z : SSet.{0}} (σ : K ⟶ Z) {δ : Δ[1] ⟶ K} {c : K _⦋0⦌}
    {i : Fin 2} (h : intervalVertex i ≫ δ = SSet.const c) :
    intervalVertex i ≫ δ ≫ σ = SSet.const (σ.app (op ⦋0⦌) c) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) h).trans (SSet.const_comp _ _))

/-- **Homotopic families of objects are isomorphic, naturally in the paths of the parameters.** -/
theorem exists_iso_of_homotopy {K : SSet.{0}} {σ σ' : K ⟶ Y.obj (op (zeroIndex (n + 1)))}
    (h : K ⊗ Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1)))) (h₀ : SSet.ι₀ ≫ h = σ)
    (h₁ : SSet.ι₁ ≫ h = σ') :
    ∃ e : ∀ c : K _⦋0⦌, hoCat.mk (show Y.Obj from σ.app (op ⦋0⦌) c) ≅
        hoCat.mk (show Y.Obj from σ'.app (op ⦋0⦌) c),
      ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (u₀ : intervalVertex 0 ≫ δ = SSet.const c)
        (u₁ : intervalVertex 1 ≫ δ = SSet.const c'),
        pathHom (δ ≫ σ) (intervalVertex_comp_family σ u₀) (intervalVertex_comp_family σ u₁) ≫
            (e c').hom =
          (e c).hom ≫
            pathHom (δ ≫ σ') (intervalVertex_comp_family σ' u₀)
              (intervalVertex_comp_family σ' u₁) := by
  subst h₀ h₁
  let t : K _⦋0⦌ → (Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1)))) :=
    fun c => lift (SSet.const c) (𝟙 Δ[1]) ≫ h
  have ht : ∀ c (i : Fin 2), intervalVertex i ≫ t c =
      SSet.const ((lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h).app
        (op ⦋0⦌) c) := fun c i => by
    simp only [t]
    rw [← SSet.const_comp, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ h) ?_
    simp [comp_lift, intervalVertex]
  let e : ∀ c : K _⦋0⦌, hoCat.mk (show Y.Obj from (SSet.ι₀ ≫ h).app (op ⦋0⦌) c) ≅
      hoCat.mk (show Y.Obj from (SSet.ι₁ ≫ h).app (op ⦋0⦌) c) := fun c =>
    @asIso _ _ _ _ _ (isIso_pathHom (t c) (ht c 0) (ht c 1))
  refine ⟨e, fun δ c c' u₀ u₁ => ?_⟩
  refine pathHom_comp_pathHom_of_square ((δ ▷ Δ[1]) ≫ h) ?_ ?_ ?_ ?_ (ht c 0) (ht c 1)
    (intervalVertex_comp_family _ u₀) (intervalVertex_comp_family _ u₁)
    (intervalVertex_comp_family _ u₀) (intervalVertex_comp_family _ u₁) (ht c' 0) (ht c' 1)
  all_goals simp only [t, ← Category.assoc]
  all_goals refine congrArg (· ≫ h) ?_
  all_goals
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.const_comp]
  all_goals
    first
    | exact congrArg SSet.const (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₀))
    | exact congrArg SSet.const (eq_of_const_eq ((SSet.const_comp _ δ).symm.trans u₁))

end Homotopy

section Paths

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- The map of the objects to the objects of the levels is invertible. -/
instance instIsIsoObjLevel : IsIso (objLevel Y) := by
  let s : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun _ => SimplexCategory.const ⦋0⦌ _ 0
  have hs : toZero _ ≫ s = 𝟙 ((consFunctor n).obj (⦋0⦌, zeroIndex n)) := funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
    · exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
  exact ⟨Y.map s.op, (Y.map_comp _ _).symm.trans ((congrArg (fun t => Y.map t)
      (congrArg Quiver.Hom.op (hom_zeroIndex_ext (s ≫ toZero _) (𝟙 _)))).trans (Y.map_id _)),
    (Y.map_comp _ _).symm.trans ((congrArg (fun t => Y.map t)
      (congrArg Quiver.Hom.op hs)).trans (Y.map_id _))⟩

end Paths

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj}

/-- The arrow of a path of arrows is the cell of the path of their pinned edges. -/
theorem arrow_edgeFunctor_map_pathHom {a b : (X.homSpace x y).Obj}
    (γ : Δ[1] ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1))))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b) :
    HoPoint.arrow ((edgeFunctor hX x y).map (pathHom γ h₀ h₁)) =
      (pathArrow (γ ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌))).map (constMap _) := by
  have g : ∀ {p : (X.homSpace x y).Obj} {i : Fin 2},
      intervalVertex i ≫ γ = SSet.const p →
        pathEnd (γ ≫ objLevel _) i = (X.homSpace x y).objZero p := fun h =>
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  refine (congrArg HoPoint.arrow (congrArg
    (HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map
      (FusionFieldTheory.zeroFunctor_map_pathHom (isCompleteNFoldSegal_homSpace hX x y) γ h₀ h₁
        (g h₀) (g h₁)))).trans ?_
  refine (HoPoint.arrow_map _ _).trans
    ((congrArg (HoArrow.map (pairPins X x y)) (HoPoint.arrow_pathCell _ _ _)).trans ?_)
  rw [HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
  exact congrArg (fun t => (pathArrow t).map _) (Category.assoc _ _ _)

/-- **A family of pinned edges with the marks of two objects is a family of arrows between them**,
and the cell of a path of the edges is the arrow of the path. -/
theorem exists_family_arrFunctor {K : SSet.{0}}
    (Q : K ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (hQ : ∀ c, (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (Q.app (op ⦋0⦌) c) = ![objMark X x, objMark X y])
    (f : K _⦋0⦌ → (pt hX x ⟶ pt hX y)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c) :
    ∃ σ : K ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1))),
      σ ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌) = Q ∧
      ∃ e : ∀ c, f c = (arrFunctor hX x y).obj (hoCat.mk (σ.app (op ⦋0⦌) c)),
        ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (h₀ : intervalVertex 0 ≫ δ = SSet.const c)
          (h₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c'),
          HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
              (pathArrow (δ ≫ Q)).map (constMap _) →
            η ≫ eqToHom (e c') = eqToHom (e c) ≫ (arrFunctor hX x y).map
              (pathHom (δ ≫ σ) (intervalVertex_comp_family σ h₀)
                (intervalVertex_comp_family σ h₁)) := by
  obtain ⟨L, hL⟩ := (Dualizable.isComponentInclusion_pairPins X x y (op ⦋0⦌)).exists_lift Q
    fun c => Dualizable.mem_range_pairPins X _ (hQ c)
  have hσ : (L ≫ inv (objLevel (X.homSpace x y))) ≫ objLevel _ ≫
      (pairPins X x y).app (op ⦋0⦌) = Q := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, hL]
  refine ⟨_, hσ, fun c => MarkedArr.ext' ((hf c).trans
    (congrArg (fun t => t.app (op ⦋0⦌) c) hσ).symm), fun δ c c' h₀ h₁ η hη => ?_⟩
  have key : ∀ {a b : pt hX x ⟶ pt hX y} (ea : f c = a) (eb : f c' = b) (ξ : a ⟶ b),
      HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) ξ =
          HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η →
        η ≫ eqToHom eb = eqToHom ea ≫ ξ := by
    rintro a b rfl rfl ξ hξ
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (HoPoint.arrow_injective hξ).symm
  refine key _ _ _ ((arrow_edgeFunctor_map_pathHom hX _ _ _).trans ?_)
  rw [Category.assoc, hσ]
  exact hη.symm

end Arrows

section Inverse

variable {n : ℕ} {Y Z : NUpleSimplicialSpace.{0} (n + 1)}

/-- The objects of a family, read back through an equivalence and mapped on. -/
theorem exists_inv_map_iso {B : Type} [Category B] (E : hoCat Y ⥤ B) [E.IsEquivalence]
    (T : Y ⟶ Z) {K : SSet.{0}} (σ : K ⟶ Y.obj (op (zeroIndex (n + 1)))) (f : K _⦋0⦌ → B)
    (e : ∀ c, f c = E.obj (hoCat.mk (σ.app (op ⦋0⦌) c))) :
    ∃ i : ∀ c, (E.inv ⋙ hoCat.map T).obj (f c) ≅
        hoCat.mk (show Z.Obj from (σ ≫ T.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) c),
      ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (h₀ : intervalVertex 0 ≫ δ = SSet.const c)
        (h₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c'),
        η ≫ eqToHom (e c') = eqToHom (e c) ≫ E.map (pathHom (δ ≫ σ)
            (intervalVertex_comp_family σ h₀) (intervalVertex_comp_family σ h₁)) →
          (E.inv ⋙ hoCat.map T).map η ≫ (i c').hom = (i c).hom ≫
            pathHom (δ ≫ σ ≫ T.app (op (zeroIndex (n + 1))))
              (intervalVertex_comp_family _ h₀) (intervalVertex_comp_family _ h₁) := by
  let U := E.asEquivalence.unitIso.symm
  have key : ∀ (G : hoCat Y ⥤ hoCat Z) {a b : hoCat Y} {x y : B} (ex : x = E.obj a)
      (ey : y = E.obj b) (η : x ⟶ y) (ξ : a ⟶ b), η ≫ eqToHom ey = eqToHom ex ≫ E.map ξ →
        (E.inv ⋙ G).map η ≫ ((E.inv ⋙ G).mapIso (eqToIso ey) ≪≫ G.mapIso (U.app b)).hom =
          ((E.inv ⋙ G).mapIso (eqToIso ex) ≪≫ G.mapIso (U.app a)).hom ≫ G.map ξ := by
    intro G a b x y ex ey η ξ h
    subst ex ey
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    subst h
    simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, Functor.comp_map]
    exact (G.map_comp _ _).symm.trans
      ((congrArg G.map (U.hom.naturality ξ)).trans (G.map_comp _ _))
  refine ⟨fun c => (E.inv ⋙ hoCat.map T).mapIso (eqToIso (e c)) ≪≫
    (hoCat.map T).mapIso (U.app (hoCat.mk (show Y.Obj from σ.app (op ⦋0⦌) c))),
    fun δ c c' h₀ h₁ η hη => (key _ (e c) (e c') η _ hη).trans (congrArg _ ?_)⟩
  exact map_pathHom T _ _ _ ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans
      (intervalVertex_comp_family _ h₀)) ((congrArg (intervalVertex 1 ≫ ·)
        (Category.assoc _ _ _)).trans (intervalVertex_comp_family _ h₁))

end Inverse

section Read

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj}

/-- **A family of pinned edges read in a target**: its members are the objects of a family of
arrows mapped on, naturally in the paths of the parameters. -/
theorem exists_family_read {Z : NUpleSimplicialSpace.{0} (n + 1)} (T : X.homSpace x y ⟶ Z)
    {K : SSet.{0}} (Q : K ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (hQ : ∀ c, (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (Q.app (op ⦋0⦌) c) = ![objMark X x, objMark X y])
    (f : K _⦋0⦌ → (pt hX x ⟶ pt hX y)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c) :
    ∃ σ : K ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1))),
      σ ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌) = Q ∧
      ∃ e : ∀ c, ((arrFunctor hX x y).inv ⋙ hoCat.map T).obj (f c) ≅
          hoCat.mk (show Z.Obj from (σ ≫ T.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) c),
        ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (h₀ : intervalVertex 0 ≫ δ = SSet.const c)
          (h₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c'),
          HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
              (pathArrow (δ ≫ Q)).map (constMap _) →
            ((arrFunctor hX x y).inv ⋙ hoCat.map T).map η ≫ (e c').hom = (e c).hom ≫
              pathHom (δ ≫ σ ≫ T.app (op (zeroIndex (n + 1))))
                (intervalVertex_comp_family _ h₀) (intervalVertex_comp_family _ h₁) := by
  obtain ⟨σ, hσ, e, he⟩ := exists_family_arrFunctor hX Q hQ f hf
  obtain ⟨i, hi⟩ := exists_inv_map_iso (arrFunctor hX x y) T σ f e
  exact ⟨σ, hσ, i, fun δ c c' h₀ h₁ η hη => hi δ c c' h₀ h₁ η (he δ c c' h₀ h₁ η hη)⟩

end Read

end FusionFieldTheory.Handles
