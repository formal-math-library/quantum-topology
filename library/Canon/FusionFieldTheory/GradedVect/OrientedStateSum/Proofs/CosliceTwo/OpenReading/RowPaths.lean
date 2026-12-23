/-
Paths of points of the pinned space of steps given by paths of families with constant vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPoints

/-!
# Paths of points over the rectangles of a triangle

A path of families of points at the rectangles of a triangle which is constant at every vertex
gives paths of pinned points at every rectangle, natural in the rectangle, between the points of
the families at its ends; at the last vertex of the interval they are constant.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.RectanglePath`: paths of families, with `RectanglePath.at_`.
* `FusionFieldTheory.CosliceTwo.SquareValues.rowPath`: **the path of points.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- A path of families of points at the rectangles of a triangle. -/
structure RectanglePath (n : SimplexCategory) where
  /-- The path at a rectangle. -/
  path : ∀ {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n), IsBelow f g →
    (Δ[1] ⟶ F.obj (op (pairIndex a b)))
  map_path : ∀ {a b a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (s : a' ⟶ a) (t : b' ⟶ b),
    path f g h ≫ F.map (pairHom s t).op = path (s ≫ f) (t ≫ g) (h.precomp s t)

variable {F} {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {n a b : SimplexCategory}

namespace RectanglePath

variable (P : RectanglePath F n)

/-- The paths of a family do not depend on how the rectangle is written. -/
theorem path_congr {f f' : a ⟶ n} {g g' : b ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : P.path f g h = P.path f' g' h' := by
  subst hf hg
  rfl

/-- The family at an end of a path of families. -/
def at_ (j : Fin 2) : RectangleData F n where
  point f g h := pathEnd (P.path f g h) j
  map_point f g h s t := (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (P.map_path f g h s t))))

/-- An end of the path at a rectangle. -/
theorem intervalVertex_comp_path (j : Fin 2) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    intervalVertex j ≫ P.path f g h = SSet.const ((P.at_ j).point f g h) :=
  eq_const_yonedaEquiv _

/-- A path of families which is constant at every vertex. -/
def IsFixed : Prop :=
  ∀ (i : ⦋0⦌ ⟶ n), P.path i i (isBelow_self i) =
    SSet.const ((P.at_ 0).point i i (isBelow_self i))

end RectanglePath

namespace SquareValues

variable (V : SquareValues F Y) (P : RectanglePath F n)

/-- The values at one chain. -/
def valueMap {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : q.unop 1 ⟶ ⦋1⦌) : F.obj q ⟶ Y.obj q :=
  lift (SSet.const (X := F.obj q) (Y := chainsInto.obj q) c) (𝟙 _) ≫ V.value.app q

/-- The values at one chain, at a point. -/
theorem valueMap_app {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : q.unop 1 ⟶ ⦋1⦌)
    (x : (F.obj q) _⦋0⦌) : (V.valueMap c).app (op ⦋0⦌) x = V.valueAt c x := by
  refine congrArg ((V.value.app q).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  exact const_app_vertex (K := F.obj q) (Z := chainsInto.obj q) c x

/-- The values at one chain are natural. -/
theorem valueMap_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (c : q.unop 1 ⟶ ⦋1⦌) (u : q ⟶ q') :
    V.valueMap c ≫ Y.map u = F.map u ≫ V.valueMap (u.unop 1 ≫ c) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.value.naturality u).symm).trans
    ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.tensorHom_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans
          ((SSet.const_comp _ _).trans ?_))))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _))).symm
    exact (SSet.comp_const _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.tensorHom_snd _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_snd _ _)).trans
          ((Category.id_comp _).trans ?_))))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm

/-- The path of values at a rectangle along a chain. -/
abbrev valuePath (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    Δ[1] ⟶ Y.obj (op (pairIndex a b)) :=
  P.path f g h ≫ V.valueMap (q := op (pairIndex a b)) c

/-- An end of a path of values. -/
theorem intervalVertex_comp_valuePath (j : Fin 2) (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    intervalVertex j ≫ V.valuePath P c f g h = SSet.const (V.rectValue (P.at_ j) c f g h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (P.intervalVertex_comp_path j f g h)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (V.valueMap_app _ _))))

/-- The paths of values are natural. -/
theorem valuePath_map {a' b' : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (s : a' ⟶ a) (t : b' ⟶ b) :
    V.valuePath P c f g h ≫ Y.map (pairHom s t).op =
      V.valuePath P (t ≫ c) (s ≫ f) (t ≫ g) (h.precomp s t) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (V.valueMap_map (q := op (pairIndex a b)) c (pairHom s t).op)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (P.map_path f g h s t))

/-- The paths of values do not depend on how they are written. -/
theorem valuePath_congr {c c' : b ⟶ ⦋1⦌} {f f' : a ⟶ n} {g g' : b ⟶ n} (hc : c = c')
    (hf : f = f') (hg : g = g') (h : IsBelow f g) (h' : IsBelow f' g') :
    V.valuePath P c f g h = V.valuePath P c' f' g' h' := by
  subst hc hf hg
  rfl

/-- The values at a vertex of a fixed path are constant. -/
theorem valuePath_self (hP : P.IsFixed) (k : ⦋0⦌ ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ n) :
    V.valuePath P k i i (isBelow_self i) = SSet.const (V.vertexMark (P.at_ 0) k i) := by
  exact (congrArg (· ≫ _) (hP i)).trans ((SSet.const_comp _ _).trans
    (congrArg SSet.const (V.valueMap_app _ _)))

/-- A vertex of a fixed path has one mark. -/
theorem vertexMark_eq (hP : P.IsFixed) (k : ⦋0⦌ ⟶ ⦋1⦌) (i : ⦋0⦌ ⟶ n) :
    V.vertexMark (P.at_ 1) k i = V.vertexMark (P.at_ 0) k i := by
  have e := V.intervalVertex_comp_valuePath P 1 k i i (isBelow_self i)
  exact (eq_of_const_eq ((SSet.comp_const _ _).symm.trans
    ((congrArg (intervalVertex 1 ≫ ·) (V.valuePath_self P hP k i).symm).trans e))).symm

/-- The family of paths from a vertex to the degenerate mark. -/
def headPaths (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op a) :=
  lift (snd Δ[1] Δ[1] ≫ V.valuePath P k (consVertex i f h) i (isBelow_consVertex i f h))
    (fst Δ[1] Δ[1]) ≫ V.head.app (op a)

/-- An end of the families of paths is the path of that end. -/
theorem whiskerLeft_comp_headPaths (j : Fin 2) (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n)
    (h : IsBelow f i) :
    Δ[1] ◁ intervalVertex j ≫ V.headPaths P k f i h =
      fst Δ[1] Δ[0] ≫ V.headPath (P.at_ j) k f i h := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    refine (congrArg (_ ≫ ·) (V.intervalVertex_comp_valuePath P j _ _ _ _)).trans
      ((SSet.comp_const _ _).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))).symm
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_fst]
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm

/-- The families of paths start at the paths of values. -/
theorem incl_zero_headPaths (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl Δ[1] 0 ≫ V.headPaths P k f i h = V.valuePath P k f i h := by
  let m := V.valuePath P k (consVertex i f h) i (isBelow_consVertex i f h)
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pathSpace.incl Δ[1] 0 ≫ lift (snd Δ[1] Δ[1] ≫ m) (fst Δ[1] Δ[1]) =
      m ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, SSet.comp_const]
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (V.head_start (op a))).trans ?_))
  refine (V.valuePath_map P k _ i (isBelow_consVertex i f h) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).trans
    (V.valuePath_congr P (Category.id_comp _) ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

variable {P} (hP : P.IsFixed)

omit hP in
/-- The families of paths end at the path of values at the vertex, made degenerate. -/
theorem incl_one_headPaths_eq (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl Δ[1] 1 ≫ V.headPaths P k f i h = V.valuePath P k i i (isBelow_self i) ≫
      ((stepSpace Y) _⦋0⦌).map (SimplexCategory.const a ⦋0⦌ 0).op := by
  let m := V.valuePath P k (consVertex i f h) i (isBelow_consVertex i f h)
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pathSpace.incl Δ[1] 1 ≫ lift (snd Δ[1] Δ[1] ≫ m) (fst Δ[1] Δ[1]) =
      m ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [pathSpace.incl, SSet.comp_const]
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (V.head_end (op a))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (?_ : _ = V.valuePath P k i i (isBelow_self i))))))
  refine (V.valuePath_map P k _ i (isBelow_consVertex i f h)
    (SimplexCategory.const ⦋0⦌ (shiftUp.obj a) 0) (𝟙 ⦋0⦌)).trans
      (V.valuePath_congr P (Category.id_comp _) ?_ (Category.id_comp _) _ _)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    congrArg i.toOrderHom (Subsingleton.elim (α := Fin 1) 0 x)))

omit hP in
/-- The families of paths end at the mark where the values at the vertex are constant. -/
theorem incl_one_headPaths_of_eq {k : ⦋0⦌ ⟶ ⦋1⦌} (f : a ⟶ n) {i : ⦋0⦌ ⟶ n} (h : IsBelow f i)
    {w : levelPoint (stepSpace Y) 0} (hw : V.valuePath P k i i (isBelow_self i) = SSet.const w) :
    pathSpace.incl Δ[1] 1 ≫ V.headPaths P k f i h =
      SSet.const (degeneratePoint (op a) w) :=
  (V.incl_one_headPaths_eq k f i h).trans
    ((congrArg (· ≫ _) hw).trans (SSet.const_comp _ _))

include hP in
/-- The families of paths end at the mark. -/
theorem incl_one_headPaths (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    pathSpace.incl Δ[1] 1 ≫ V.headPaths P k f i h =
      SSet.const (degeneratePoint (op a) (V.vertexMark (P.at_ 0) k i)) :=
  V.incl_one_headPaths_of_eq f h (V.valuePath_self P hP k i)

/-- The families of paths are natural along the maps of the first entry. -/
theorem headPaths_map {a' : SimplexCategory} (s : a' ⟶ a) (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n)
    (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    V.headPaths P k f i h ≫ ((stepSpace Y) _⦋0⦌).map s.op =
      V.headPaths P k (s ≫ f) i ((Category.id_comp i) ▸ h.precomp s (𝟙 ⦋0⦌)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.head.naturality s.op).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (CartesianMonoidalCategory.lift_fst _ _).symm)
    refine (V.valuePath_map P k _ i (isBelow_consVertex i f h) (shiftUp.map s) (𝟙 ⦋0⦌)).trans
      (V.valuePath_congr P (Category.id_comp _) ?_ (Category.id_comp _) _ _)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    induction x using Fin.cases <;> rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- The families of paths do not depend on how their rectangle is written. -/
theorem headPaths_congr {k k' : ⦋0⦌ ⟶ ⦋1⦌} {f f' : a ⟶ n} {i i' : ⦋0⦌ ⟶ n} (hk : k = k')
    (hf : f = f') (hi : i = i') (h : IsBelow f i) (h' : IsBelow f' i') :
    V.headPaths P k f i h = V.headPaths P k' f' i' h' := by
  subst hk hf hi
  rfl

/-- The marks and families of paths of a rectangle. -/
def vertexPathFamily (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    VertexPathFamily (Y := stepSpace Y) (N := op b) (a := op a) (V.valuePath P c f g h) where
  mark v := V.vertexMark (P.at_ 0) (SimplexCategory.const ⦋0⦌ b v ≫ c)
    (SimplexCategory.const ⦋0⦌ b v ≫ g)
  path v := V.headPaths P (SimplexCategory.const ⦋0⦌ b v ≫ c) f
    (SimplexCategory.const ⦋0⦌ b v ≫ g) (isBelow_vertex h v)
  path_start v := (V.incl_zero_headPaths P _ f _ _).trans
    ((V.valuePath_congr P rfl (Category.id_comp f).symm rfl _ _).trans
      (V.valuePath_map P c f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ b v)).symm)
  path_end _ := V.incl_one_headPaths hP _ f _ _

/-- **The path of points of the pinned space of steps at a rectangle along a chain.** -/
def rowPath (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op b)).obj (op a) :=
  pinFamily (V.vertexPathFamily hP c f g h)

/-- The paths of points do not depend on how the rectangle is written. -/
theorem rowPath_congr {c c' : b ⟶ ⦋1⦌} {f f' : a ⟶ n} {g g' : b ⟶ n} (hc : c = c')
    (hf : f = f') (hg : g = g') (h : IsBelow f g) (h' : IsBelow f' g') :
    V.rowPath hP c f g h = V.rowPath hP c' f' g' h' := by
  subst hc hf hg
  rfl

/-- **The path joins the points of the families at its ends.** -/
theorem intervalVertex_comp_rowPath (j : Fin 2) (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    intervalVertex j ≫ V.rowPath hP c f g h = SSet.const (V.rowPoint (P.at_ j) c f g h) := by
  refine const_comp_pinFamily _ _ (V.vertexPaths (P.at_ j) c f g h)
    (V.intervalVertex_comp_valuePath P j c f g h) ?_ fun v ↦ V.whiskerLeft_comp_headPaths P j _ f _ _
  funext v
  revert j
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  exact (V.vertexMark_eq P hP _ _).symm

/-- The operators of the first direction act on the chain and the second map. -/
theorem rowPath_levelMap {b' : SimplexCategory} (θ : b' ⟶ b) (c : b ⟶ ⦋1⦌) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    V.rowPath hP c f g h ≫ ((pinned (stepSpace Y)).map θ.op).app (op a) =
      V.rowPath hP (θ ≫ c) f (θ ≫ g) ((Category.id_comp f) ▸ h.precomp (𝟙 a) θ) := by
  have hv : ∀ v, SimplexCategory.const ⦋0⦌ b (θ.toOrderHom v) =
      SimplexCategory.const ⦋0⦌ b' v ≫ θ := fun v ↦
    (SimplexCategory.const_comp _ _ _).symm
  refine pinFamily_levelMap θ.op _ _ ((V.valuePath_map P c f g h (𝟙 a) θ).trans
    (V.valuePath_congr P rfl (Category.id_comp f) rfl _ _)) (fun v ↦ ?_) fun v ↦ ?_
  · exact V.rectValue_congr _ ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _
  · exact V.headPaths_congr ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _)) rfl
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _

/-- The operators of the second direction act on the first map. -/
theorem rowPath_rowMap {a' : SimplexCategory} (s : a' ⟶ a) (c : b ⟶ ⦋1⦌) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    V.rowPath hP c f g h ≫ ((pinned (stepSpace Y)).obj (op b)).map s.op =
      V.rowPath hP c (s ≫ f) g ((Category.id_comp g) ▸ h.precomp s (𝟙 b)) :=
  pinFamily_rowMap s.op _ _ ((V.valuePath_map P c f g h s (𝟙 b)).trans
    (V.valuePath_congr P (Category.id_comp c) rfl (Category.id_comp g) _ _)) rfl
    fun _ ↦ V.headPaths_map s _ f _ _

end SquareValues

end FusionFieldTheory.CosliceTwo
