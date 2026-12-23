import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ValueTransport
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.StableSections.Values

/-!
# Completing squares on the values of maps of coCartesian sections

Evaluations of coCartesian sections along a diagram at the ends of an arrow are joined by the
images of that arrow, naturally in the section.  So along an arrow the values of a map of sections
complete each other's squares.

## Main results

* `DerivedGeometry.SupportConditions.sectionMap_map_eval`: the squares of values of maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)

noncomputable section

namespace CategoryTheory

/-- A square between the images of arrows stays one when their ends are moved along equalities. -/
theorem Functor.map_eqToHom_conj_square {C C' E : Type*} [Category C] [Category C'] [Category E]
    (F : C ⥤ E) (F' : C' ⥤ E) {u v x y : C} {u' v' x' y' : C'} (a : u = x) (a' : v = y)
    (b : u' = x') (b' : v' = y') {m : u ⟶ v} {m' : u' ⟶ v'} {A : F.obj x ⟶ F'.obj x'}
    {A' : F.obj y ⟶ F'.obj y'}
    (h : F.map m ≫ eqToHom (congrArg F.obj a') ≫ A' ≫ eqToHom (congrArg F'.obj b'.symm) =
      (eqToHom (congrArg F.obj a) ≫ A ≫ eqToHom (congrArg F'.obj b.symm)) ≫ F'.map m') :
    F.map (eqToHom a.symm ≫ m ≫ eqToHom a') ≫ A' =
      A ≫ F'.map (eqToHom b.symm ≫ m' ≫ eqToHom b') := by
  subst a a' b b'
  simpa using h

end CategoryTheory

namespace InfinityCat

variable {S Z L : SSet.{u}} (q : Z ⟶ S) (c : L ⟶ S)

/-- A coCartesian section along a diagram lies over it. -/
theorem homVertexEquiv_symm_comp_eq
    (x : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv L Z).symm x.1.1 ≫ q = c := by
  refine (homVertexEquiv_symm_map_app q x.1.1).symm.trans ?_
  refine (congrArg (homVertexEquiv L S).symm x.2.1).trans ?_
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (MonoidalClosed.curry (fst L (Δ[0] : SSet.{u}) ≫ c)) x.1.2).trans ?_
  rw [MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The value of a coCartesian section along a diagram is the section at the vertex. -/
theorem coCartesianSectionsEval_app_eq (k : L _⦋0⦌)
    (x : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}) _⦋0⦌) :
    (coCartesianSectionsEval q (fst L (Δ[0] : SSet.{u}) ≫ c) k).app _ x =
      ((homVertexEquiv L Z).symm x.1.1).app _ k := by
  refine Eq.trans ?_ (congrArg (fun ψ : L ⟶ Z => ψ.app (op ⦋0⦌) k)
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c)).ι ≫ fst _ _) x)).symm
  exact congrArg ((MonoidalClosed.uncurry
    ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c)).ι ≫ fst _ _)).app (op ⦋0⦌))
      (Prod.ext (InfinityCat.const_app_vertex k x) (InfinityCat.const_app_vertex x k).symm)

/-- The values at the ends of an edge, joined by its images. -/
def evalEdgeHomotopy {v w : L _⦋0⦌} (e : SSet.Edge v w) :
    (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}) ⊗ Δ[1] ⟶ Z :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫
    MonoidalClosed.uncurry ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c)).ι ≫ fst _ _)

/-- It lies over the edge. -/
theorem evalEdgeHomotopy_comp {v w : L _⦋0⦌} (e : SSet.Edge v w) :
    evalEdgeHomotopy q c e ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge ≫ c := by
  have h := uncurry_coCartesianSections_comp (q := q) (g := fst L (Δ[0] : SSet.{u}) ≫ c)
    (𝟙 (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}))
  rw [Category.id_comp, whiskerLeft_fst_assoc] at h
  rw [evalEdgeHomotopy, Category.assoc, h, lift_fst_assoc, Category.assoc]

/-- It starts at the evaluation at the source of the edge. -/
theorem ι₀_evalEdgeHomotopy {v w : L _⦋0⦌} (e : SSet.Edge v w) :
    ι₀ ≫ evalEdgeHomotopy q c e = coCartesianSectionsEval q (fst L Δ[0] ≫ c) v := by
  rw [evalEdgeHomotopy, coCartesianSectionsEval, ← Category.assoc, comp_lift, ι₀_fst,
    ι₀_snd_assoc, const_comp]
  refine congrArg (fun k => lift (SSet.const k) _ ≫ _) (Eq.trans ?_ e.src_eq)
  refine congrArg (L.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- It ends at the evaluation at the target of the edge. -/
theorem ι₁_evalEdgeHomotopy {v w : L _⦋0⦌} (e : SSet.Edge v w) :
    ι₁ ≫ evalEdgeHomotopy q c e = coCartesianSectionsEval q (fst L Δ[0] ≫ c) w := by
  rw [evalEdgeHomotopy, coCartesianSectionsEval, ← Category.assoc, comp_lift, ι₁_fst,
    ι₁_snd_assoc, const_comp]
  refine congrArg (fun k => lift (SSet.const k) _ ≫ _) (Eq.trans ?_ e.tgt_eq)
  refine congrArg (L.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- At a section it is the image of the edge. -/
theorem yonedaEquiv_evalEdgeHomotopy {v w : L _⦋0⦌} (e : SSet.Edge v w)
    (x : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ evalEdgeHomotopy q c e) =
      ((homVertexEquiv L Z).symm x.1.1).app _ e.edge := by
  have h : lift (SSet.const x) (𝟙 Δ[1]) ≫ evalEdgeHomotopy q c e =
      SSet.yonedaEquiv.symm e.edge ≫ lift (𝟙 L) (SSet.const x) ≫
        MonoidalClosed.uncurry
          ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c)).ι ≫ fst _ _) := by
    rw [evalEdgeHomotopy, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_fst,
      lift_snd_assoc, Category.id_comp, Category.comp_id, comp_const]
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg (fun f : L ⟶ Z => f.app (op ⦋1⦌) e.edge)
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c)).ι ≫ fst _ _) x).symm

end InfinityCat

namespace DerivedGeometry.SupportConditions

open InfinityCat

variable {D : Type (u + 1)} [Category.{u + 1} D] {S Z L : SSet.{u + 1}} {q : Z ⟶ S}
  [InnerFibration q] (a : nerve D ⟶ L) (c : L ⟶ S)

/-- **The values of a map of sections complete each other's squares.** -/
theorem sectionMap_map_eval {d d' : D} (l : d ⟶ d')
    (ev : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) ⟶
      (fibre q ((a ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1}))
    (hev : ev ≫ (fibre q _).ι =
      coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm d)))
    (ev' : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) ⟶
      (fibre q ((a ≫ c).app _ (nerveEquiv.symm d')) : SSet.{u + 1}))
    (hev' : ev' ≫ (fibre q _).ι =
      coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm d')))
    {x y : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) _⦋0⦌}
    {σx σy : nerve D ⟶ Z} (hx' : σx = a ≫ (homVertexEquiv L Z).symm x.1.1)
    (hy' : σy = a ≫ (homVertexEquiv L Z).symm y.1.1)
    (hσx : σx ≫ q = a ≫ c) (hσy : σy ≫ q = a ≫ c)
    (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
    (h₀x : ev.app _ x = nerveSectionVertex σx hσx d)
    (h₀y : ev.app _ y = nerveSectionVertex σy hσy d)
    (h₁x : ev'.app _ x = nerveSectionVertex σx hσx d')
    (h₁y : ev'.app _ y = nerveSectionVertex σy hσy d')
    (g : hoObj x ⟶ hoObj y) :
    sectionMap hσx hσy hxc l
        (eqToHom (congrArg HomotopyCategory.mk h₀x.symm) ≫ (mapHo ev).map g ≫
          eqToHom (congrArg HomotopyCategory.mk h₀y)) =
      eqToHom (congrArg HomotopyCategory.mk h₁x.symm) ≫ (mapHo ev').map g ≫
        eqToHom (congrArg HomotopyCategory.mk h₁y) := by
  subst hx' hy'
  have := isStronglyCocartesian_nerveSectionArrow _ hσx l (hxc l)
  have := isHomLift_nerveSectionArrow _ hσy l
  have := innerFibration_pullback_snd q (a ≫ c)
  have := quasicategory_of_innerFibration (pullback.snd q (a ≫ c))
  let H : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      pullback q (a ≫ c) :=
    pullback.lift (evalEdgeHomotopy q c ((nerve.edgeMk l).map a))
      (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk l).edge)
      ((evalEdgeHomotopy_comp q c _).trans ((congrArg (snd _ _ ≫ ·)
        ((congrArg (· ≫ c) (SSet.yonedaEquiv_symm_comp (nerve.edgeMk l).edge a).symm).trans
          (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm))
  have hι : ∀ {e : D} (ev : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
      SSet.{u + 1}) ⟶ (fibre q ((a ≫ c).app _ (nerveEquiv.symm e)) : SSet.{u + 1})),
      (ev ≫ fibreTo q (a ≫ c) e) ≫ pullback.fst q (a ≫ c) = ev ≫ (fibre q _).ι ∧
        (ev ≫ fibreTo q (a ≫ c) e) ≫ pullback.snd q (a ≫ c) =
          SSet.const (nerveEquiv.symm e) := fun ev =>
    ⟨(Category.assoc _ _ _).trans (congrArg (ev ≫ ·) (pullback.lift_fst _ _ _)),
      ((Category.assoc _ _ _).trans (congrArg (ev ≫ ·) (pullback.lift_snd _ _ _))).trans
        (SSet.comp_const _ _)⟩
  have H₀ : ι₀ ≫ H = ev ≫ fibreTo q (a ≫ c) d := by
    refine pullback.hom_ext ?_ ?_
    · rw [(hι ev).1, hev, Category.assoc, pullback.lift_fst]
      exact ι₀_evalEdgeHomotopy q c _
    · rw [(hι ev).2, Category.assoc, pullback.lift_snd, ι₀_snd_assoc, const_comp]
      refine congrArg SSet.const (Eq.trans ?_ (nerve.edgeMk l).src_eq)
      refine congrArg ((nerve D).map · (nerve.edgeMk l).edge) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))))
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      rfl
  have H₁ : ι₁ ≫ H = ev' ≫ fibreTo q (a ≫ c) d' := by
    refine pullback.hom_ext ?_ ?_
    · rw [(hι ev').1, hev', Category.assoc, pullback.lift_fst]
      exact ι₁_evalEdgeHomotopy q c _
    · rw [(hι ev').2, Category.assoc, pullback.lift_snd, ι₁_snd_assoc, const_comp]
      refine congrArg SSet.const (Eq.trans ?_ (nerve.edgeMk l).tgt_eq)
      refine congrArg ((nerve D).map · (nerve.edgeMk l).edge) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))))
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      rfl
  let α := homotopyHo H H₀ H₁
  have hcomp : ∀ (z : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
      SSet.{u + 1}) _⦋0⦌)
      (hσ : (a ≫ (homVertexEquiv L Z).symm z.1.1) ≫ q = a ≫ c)
      (h₀ : ev.app _ z = nerveSectionVertex _ hσ d)
      (h₁ : ev'.app _ z = nerveSectionVertex _ hσ d'),
      α.app (HomotopyCategory.mk z) =
        eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj (pullback q (a ≫ c))))
            (congrArg ((fibreTo q (a ≫ c) d).app _) h₀)) ≫
          nerveSectionArrow _ hσ l ≫
        eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj (pullback q (a ≫ c))))
            (congrArg ((fibreTo q (a ≫ c) d').app _) h₁.symm)) := by
    intro z hσ h₀ h₁
    refine homMk_eq_eqToHom_conj (congrArg ((fibreTo q (a ≫ c) d).app _) h₀)
      (congrArg ((fibreTo q (a ≫ c) d').app _) h₁) (MapEdge.component H H₀ H₁ z)
      (liftEdge ((nerve.edgeMk l).map (a ≫ (homVertexEquiv L Z).symm z.1.1))
        (app_section _ hσ _)) ?_
    refine app_ext_of_isPullback (IsPullback.of_hasPullback q (a ≫ c)) ?_ ?_
    · refine Eq.trans ?_ (fst_liftEdge _ _).symm
      refine ((SSet.yonedaEquiv_comp _ (pullback.fst q (a ≫ c))).symm.trans
        (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))).trans ?_
      exact yonedaEquiv_evalEdgeHomotopy q c _ z
    · refine Eq.trans ?_ (snd_liftEdge _ _).symm
      refine ((SSet.yonedaEquiv_comp _ (pullback.snd q (a ≫ c))).symm.trans
        (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (lift_snd_assoc _ _ _))))).trans ?_
      rw [Category.id_comp, Equiv.apply_symm_apply]
      rfl
  refine (isFibreModel_fibreTo q (a ≫ c) d).squareMap_eq_of_square
    (isFibreModel_fibreTo q (a ≫ c) d') (nerveSectionArrow _ hσx l) (nerveSectionArrow _ hσy l)
    l ?_
  have hn := α.naturality g
  rw [hcomp x hσx h₀x h₁x, hcomp y hσy h₀y h₁y] at hn
  have hd : (mapHo (ev ≫ fibreTo q (a ≫ c) d)).map g =
      (mapHo (fibreTo q (a ≫ c) d)).map ((mapHo ev).map g) :=
    (Functor.congr_hom (mapHo_comp ev (fibreTo q (a ≫ c) d)) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hd' : (mapHo (ev' ≫ fibreTo q (a ≫ c) d')).map g =
      (mapHo (fibreTo q (a ≫ c) d')).map ((mapHo ev').map g) :=
    (Functor.congr_hom (mapHo_comp ev' (fibreTo q (a ≫ c) d')) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [hd, hd'] at hn
  refine Functor.map_eqToHom_conj_square _ _ (congrArg HomotopyCategory.mk h₀x)
    (congrArg HomotopyCategory.mk h₀y) (congrArg HomotopyCategory.mk h₁x)
    (congrArg HomotopyCategory.mk h₁y) (m := (mapHo ev).map g) (m' := (mapHo ev').map g) ?_
  exact hn

end DerivedGeometry.SupportConditions
