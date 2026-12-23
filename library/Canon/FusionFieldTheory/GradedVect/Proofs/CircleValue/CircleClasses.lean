/-
The classes of the halves of a cut circle in theories of curves.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice
import Canon.FusionFieldTheory.Proofs.Boundary.ListCircle
import Canon.FusionFieldTheory.Proofs.Boundary.PathConjugation

/-!
# The two halves of a cut circle in a theory of curves

A theory of curves with values in a symmetric monoidal Segal space gives an object to each curve
over one level and an arrow to each curve over two levels.  For every exact pairing at the value
of the point one isomorphism of the middle takes the lower half of a cut circle to the
coevaluation and the upper half to the braiding followed by the evaluation; so the circle itself
is their composite.

## Main definitions

* `FusionFieldTheory.CircleValue.valueClass`, `valueArrow`: the classes of values of curves.

## Main results

* `FusionFieldTheory.CircleValue.exists_valueArrow_conj`: homotopic theories have conjugate
  arrows.
* `FusionFieldTheory.CircleValue.valueArrow_comp`: curves over three levels compose.
* `FusionFieldTheory.CircleValue.exists_circle_halves`: the halves of a circle and the circle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (Index Diagram levelsOf levelEdge vertex_levelEdge endArrow
  arrowLevel)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {D T : Diagram}

/-- The class of the value of a map at an object. -/
abbrev valueClass (f : D ⟶ T) (x : (D.obj (Index.mk 1 0)) _⦋0⦌) :
    hoCat ((levelsOf T).obj (1 : ℕ)) :=
  hoCat.mk (X := (levelsOf T).obj (1 : ℕ)) ((f.app (Index.mk 1 0)).app (op ⦋0⦌) x)

/-- The edge of the value at an arrow runs between the values at its ends. -/
theorem vertex_levelEdge_app (f : D ⟶ T) {e : (D.obj (Index.mk 1 1)) _⦋0⦌}
    {x : (D.obj (Index.mk 1 0)) _⦋0⦌} {i j : Fin 2} (hij : j = i.succAbove 0)
    (hx : (D.map (endArrow i)).app (op ⦋0⦌) e = x) :
    (((levelsOf T).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        (levelEdge ((f.app (Index.mk 1 1)).app (op ⦋0⦌) e)) =
      ((levelsOf T).obj (1 : ℕ)).objZero ((f.app (Index.mk 1 0)).app (op ⦋0⦌) x) :=
  (vertex_levelEdge _ i j hij).trans (congrArg _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (endArrow i)) (op ⦋0⦌))
      e).symm.trans (congrArg ((f.app _).app (op ⦋0⦌)) hx)))

/-- The class of the value of a map at an arrow. -/
def valueArrow (f : D ⟶ T) (e : (D.obj (Index.mk 1 1)) _⦋0⦌)
    {x y : (D.obj (Index.mk 1 0)) _⦋0⦌} (hx : (D.map (endArrow 1)).app (op ⦋0⦌) e = x)
    (hy : (D.map (endArrow 0)).app (op ⦋0⦌) e = y) : valueClass f x ⟶ valueClass f y :=
  hoCat.homOfEdge (X := (levelsOf T).obj (1 : ℕ)) (levelEdge ((f.app _).app (op ⦋0⦌) e))
    (vertex_levelEdge_app f rfl hx) (vertex_levelEdge_app f rfl hy)

/-- **Homotopic maps give conjugate values to arrows.** -/
theorem exists_valueArrow_conj (hT : Canon.IsInjectivelyFibrant T)
    (hG : IsSymmetricMonoidal (levelsOf T)) {f f' : D ⟶ T}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom f')) :
    ∃ P : ∀ x, valueClass f x ≅ valueClass f' x,
      ∀ e {x y} (hx : (D.map (endArrow 1)).app (op ⦋0⦌) e = x)
        (hy : (D.map (endArrow 0)).app (op ⦋0⦌) e = y),
        valueArrow f e hx hy ≫ (P y).hom = (P x).hom ≫ valueArrow f' e hx hy := by
  obtain ⟨P, hP⟩ := Boundary.exists_conj_of_π₀_eq hT hG (1 : ℕ) h
  refine ⟨P, fun e x y hx hy ↦ ?_⟩
  have hx₀ : edgeSource ((levelsOf D).obj (1 : ℕ)).zeroSlice (levelEdge e) =
      ((levelsOf D).obj (1 : ℕ)).objZero x :=
    (vertex_levelEdge e 1 0 rfl).trans (congrArg _ hx)
  have hy₀ : edgeTarget ((levelsOf D).obj (1 : ℕ)).zeroSlice (levelEdge e) =
      ((levelsOf D).obj (1 : ℕ)).objZero y :=
    (vertex_levelEdge e 0 1 rfl).trans (congrArg _ hy)
  have key : ∀ g : D ⟶ T,
      ((Bridge.zeroSliceMap ((Functor.curry.map g).app ((1 : ℕ) : SegalGamma))).app
          (op ⦋1⦌)).app (op ⦋0⦌) (levelEdge e) = levelEdge ((g.app _).app (op ⦋0⦌) e) := fun g ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality arrowLevel) (op ⦋0⦌)) e
  have h' := hP (levelEdge e) hx₀ hy₀ (hs := (key f).symm ▸ vertex_levelEdge_app f rfl hx)
    (ht := (key f).symm ▸ vertex_levelEdge_app f rfl hy)
    (hs' := (key f').symm ▸ vertex_levelEdge_app f' rfl hx)
    (ht' := (key f').symm ▸ vertex_levelEdge_app f' rfl hy)
  rw [hoCat.homOfEdge_congr _ (key f) _ _ (vertex_levelEdge_app f rfl hx)
      (vertex_levelEdge_app f rfl hy),
    hoCat.homOfEdge_congr _ (key f') _ _ (vertex_levelEdge_app f' rfl hx)
      (vertex_levelEdge_app f' rfl hy)] at h'
  exact h'

/-- Curves over three levels, read in the slice at zero. -/
def triangleLevel : Index.mk 1 2 ⟶
    (((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ Fin.cases
    (motive := fun i ↦ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) i ⟶ ⦋2⦌) (𝟙 _)
    (fun i ↦ i.elim0) i)

/-- The sides of the triangle of a curve over three levels. -/
theorem δ_triangleLevel (c : (T.obj (Index.mk 1 2)) _⦋0⦌) (j : Fin 3) :
    (((levelsOf T).obj (1 : ℕ)).zeroSlice.δ j).app (op ⦋0⦌)
        ((T.map triangleLevel).app (op ⦋0⦌) c) =
      levelEdge ((T.map ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ j) :
        Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌) c) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp _ _) (op ⦋0⦌)) c).symm.trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp _ _) (op ⦋0⦌)) c))
  refine congrArg (fun u ↦ (T.map u).app (op ⦋0⦌) c) ?_
  refine Prod.ext ((Category.id_comp _).trans rfl) (Quiver.Hom.unop_inj (funext fun k ↦ ?_))
  refine Fin.cases ?_ (fun k ↦ k.elim0) k
  exact SimplexCategory.Hom.ext _ _ rfl

/-- **Curves over three levels compose.** -/
theorem valueArrow_comp (f : D ⟶ T) (σ : (D.obj (Index.mk 1 2)) _⦋0⦌)
    {e e' e'' : (D.obj (Index.mk 1 1)) _⦋0⦌}
    (h₂ : (D.map ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ (2 : Fin 3)) :
      Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌) σ = e)
    (h₀ : (D.map ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ (0 : Fin 3)) :
      Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌) σ = e')
    (h₁ : (D.map ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ (1 : Fin 3)) :
      Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌) σ = e'')
    {x y w : (D.obj (Index.mk 1 0)) _⦋0⦌}
    (hx : (D.map (endArrow 1)).app (op ⦋0⦌) e = x) (hy : (D.map (endArrow 0)).app (op ⦋0⦌) e = y)
    (hy' : (D.map (endArrow 1)).app (op ⦋0⦌) e' = y)
    (hw : (D.map (endArrow 0)).app (op ⦋0⦌) e' = w)
    (hx' : (D.map (endArrow 1)).app (op ⦋0⦌) e'' = x)
    (hw' : (D.map (endArrow 0)).app (op ⦋0⦌) e'' = w) :
    valueArrow f e hx hy ≫ valueArrow f e' hy' hw = valueArrow f e'' hx' hw' := by
  let X := ((levelsOf T).obj (1 : ℕ)).zeroSlice
  let t := (T.map triangleLevel).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌) σ)
  have d : ∀ (j : Fin 3) (e₀ : (D.obj (Index.mk 1 1)) _⦋0⦌),
      (D.map ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ j) :
        Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌) σ = e₀ →
      (X.δ j).app (op ⦋0⦌) t = levelEdge ((f.app _).app (op ⦋0⦌) e₀) := fun j e₀ he ↦
    (δ_triangleLevel _ j).trans (congrArg levelEdge
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) (op ⦋0⦌)) σ).symm.trans
        (congrArg ((f.app _).app (op ⦋0⦌)) he)))
  have v₀ : triangleVertex X t 0 = _ := ((edgeSource_δ X t 2).symm.trans
    (congrArg (edgeSource X) (d 2 e h₂))).trans (vertex_levelEdge_app f (i := 1) rfl hx)
  have v₁ : triangleVertex X t 1 = _ := ((edgeTarget_δ X t 2).symm.trans
    (congrArg (edgeTarget X) (d 2 e h₂))).trans (vertex_levelEdge_app f (i := 0) rfl hy)
  have v₂ : triangleVertex X t 2 = _ := ((edgeTarget_δ X t 0).symm.trans
    (congrArg (edgeTarget X) (d 0 e' h₀))).trans (vertex_levelEdge_app f (i := 0) rfl hw)
  have h := hoCat.homOfEdge_comp_of_triangle ((levelsOf T).obj (1 : ℕ)) t v₀ v₁ v₂
  rw [hoCat.homOfEdge_congr _ (d 2 e h₂) _ _ (vertex_levelEdge_app f rfl hx)
      (vertex_levelEdge_app f rfl hy),
    hoCat.homOfEdge_congr _ (d 0 e' h₀) _ _ (vertex_levelEdge_app f rfl hy')
      (vertex_levelEdge_app f rfl hw),
    hoCat.homOfEdge_congr _ (d 1 e'' h₁) _ _ (vertex_levelEdge_app f rfl hx')
      (vertex_levelEdge_app f rfl hw')] at h
  exact h

/-- Maps commute with taking ends. -/
theorem map_endArrow_app {D' : Diagram} (a : D ⟶ D') (e : (D.obj (Index.mk 1 1)) _⦋0⦌) (i : Fin 2) :
    (D'.map (endArrow i)).app (op ⦋0⦌) ((a.app _).app (op ⦋0⦌) e) =
      (a.app _).app (op ⦋0⦌) ((D.map (endArrow i)).app (op ⦋0⦌) e) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality (endArrow i)) (op ⦋0⦌)) e).symm

/-- Equal arrows have equal values, between equal ends. -/
theorem valueArrow_congr (f : D ⟶ T) {e e' : (D.obj (Index.mk 1 1)) _⦋0⦌} (he : e = e')
    {x y x' y' : (D.obj (Index.mk 1 0)) _⦋0⦌} (ex : x = x') (ey : y = y')
    (hx : (D.map (endArrow 1)).app (op ⦋0⦌) e = x) (hy : (D.map (endArrow 0)).app (op ⦋0⦌) e = y)
    (hx' : (D.map (endArrow 1)).app (op ⦋0⦌) e' = x')
    (hy' : (D.map (endArrow 0)).app (op ⦋0⦌) e' = y') :
    valueArrow f e hx hy = eqToHom (congrArg (valueClass f) ex) ≫ valueArrow f e' hx' hy' ≫
      eqToHom (congrArg (valueClass f) ey.symm) := by
  subst he ex ey
  simp

open CobordismLow.DimensionOne.Lists in
/-- On lists the values are the classes of families. -/
theorem valueArrow_familyVertex (z : listsDiagram ⟶ T) (F : Family 1 1) {u v : Family 1 0}
    (hu : F.pull some (faceLevels 0 1) = u) (hv : F.pull some (faceLevels 0 0) = v)
    (hx : (listsDiagram.map (endArrow 1)).app (op ⦋0⦌) (familyVertex F) = familyVertex u)
    (hy : (listsDiagram.map (endArrow 0)).app (op ⦋0⦌) (familyVertex F) = familyVertex v) :
    valueArrow z (familyVertex F) hx hy = arrowClass (Functor.curry.map z) F hu hv := by
  have h : levelEdge ((z.app _).app (op ⦋0⦌) (familyVertex F)) =
      familyCell (Functor.curry.map z) F := by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (z.naturality arrowLevel) (op ⦋0⦌)) _).symm.trans
        (congrArg ((z.app _).app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_))
    exact (congrArg (fun φ ↦ F.pull φ _) (labelMap_id _)).trans Family.pull_id
  exact hoCat.homOfEdge_congr _ h _ _ (edgeSource_familyCell _ hu) (edgeTarget_familyCell _ hv)

open CobordismLow.DimensionOne.Lists in
/-- The ends of the vertex of a family are the vertices of its faces. -/
theorem map_endArrow_familyVertex (F : Family 1 1) (i : Fin 2) :
    (listsDiagram.map (endArrow i)).app (op ⦋0⦌) (familyVertex F) =
      familyVertex (F.pull some (faceLevels 0 i)) :=
  (map_familyVertex (endArrow i) F).trans
    (congrArg familyVertex (congrArg (fun φ ↦ F.pull φ _) (labelMap_id _)))

/-- A side of a curve over three levels. -/
abbrev side (j : Fin 3) : Index.mk 1 2 ⟶ Index.mk 1 1 :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.δ j)

/-- A corner of a curve over three levels. -/
abbrev corner (k : Fin 3) : Index.mk 1 2 ⟶ Index.mk 1 0 :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.const ⦋0⦌ ⦋2⦌ k)

/-- The ends of the sides are the corners. -/
theorem map_endArrow_side (σ : (D.obj (Index.mk 1 2)) _⦋0⦌) (j : Fin 3) (i : Fin 2) {k : Fin 3}
    (hk : j.succAbove (i.succAbove 0) = k) :
    (D.map (endArrow i)).app (op ⦋0⦌) ((D.map (side j)).app (op ⦋0⦌) σ) =
      (D.map (corner k)).app (op ⦋0⦌) σ := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_comp _ _) (op ⦋0⦌)) σ).symm.trans
    (congrArg (fun u ↦ (D.map u).app (op ⦋0⦌) σ) ?_)
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦ ?_))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c ↦ ?_))
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
  exact hk

section Circle

open CobordismLow.DimensionOne (openBord openBordι framesFieldIso openPoint toListBord
  toListBord_openPoint nonempty_pointClass_iso)
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionTwo.DualPart (cupFamily)
open CobordismLow.Slices
open CobordismGeneral.Assembly (framesPoint)
open Extension (forgetColour)

variable {Y : Type} [TopologicalSpace Y]

/-- Open framed curves as framed curves. -/
abbrev openCurves : openBord ⟶ curves := openBordι ≫ framesFieldIso.hom

/-- Forgetting the colours of a recoloured open curve leaves the open curve. -/
theorem forgetColour_recolour_open {d : Index} (h : C(ℝ, Y))
    (c : ((CobordismLow.DimensionOne.openFieldBord (colouredFrameType ℝ)).obj d) _⦋0⦌) :
    ((forgetColour Y).app d).app (op ⦋0⦌) (((recolour h).app d).app (op ⦋0⦌) c.1) =
      (openCurves.app d).app (op ⦋0⦌) (((forgetOpen ℝ).app d).app (op ⦋0⦌) c) := by
  have e : forgetOpen ℝ ≫ openCurves =
      CobordismLow.DimensionOne.openFieldι (colouredFrameType ℝ) ≫ recolour h ≫
        forgetColour Y := by
    have hι : forgetOpen ℝ ≫ openBordι =
        CobordismLow.DimensionOne.openFieldι (colouredFrameType ℝ) ≫
          CobordismLow.Opens.fieldBordMap (E := Canon.Bordism.frameType 1 1)
            ⟨Prod.fst, continuous_fst⟩ (fun _ _ h ↦ h.1) ≫ framesFieldIso.inv := by
      unfold forgetOpen
      refine CobordismLow.Local.Sub.lift_ι _ CobordismLow.DimensionOne.openBordSub ?_
      exact fun {_ _} y ↦ (congrArg CobordismLow.DimensionOne.HasNoCompactPiece
        (CobordismLow.DimensionOne.fst_framesFieldIso_inv _)).mpr y.2
    rw [reassoc_of% hι]
    simp only [Iso.inv_hom_id, Category.comp_id]
    rfl
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e d) (op ⦋0⦌)) c).symm

/-- Open framed curves are determined by their curves. -/
theorem openCurves_injective {d : Index} :
    Function.Injective ((openCurves.app d).app (op ⦋0⦌)) := fun x y hxy ↦ by
  have key : ∀ v, (framesFieldIso.inv.app d).app (op ⦋0⦌)
      ((framesFieldIso.hom.app d).app (op ⦋0⦌) v) = v := fun v ↦ ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app framesFieldIso.hom_inv_id d) (op ⦋0⦌)) v
  have h := congrArg ((framesFieldIso.inv.app d).app (op ⦋0⦌)) hxy
  exact Subtype.ext ((key x.1).symm.trans (h.trans (key y.1)))

/-- The class at an open point, read at its lists. -/
private def listIso (f : curves ⟶ T) (z : listsDiagram ⟶ T)
    (P : ∀ x, valueClass (openCurves ≫ f) x ≅ valueClass (toListBord ≫ z) x)
    (x₀ : (openBord.obj (Index.mk 1 0)) _⦋0⦌) {x : (curves.obj (Index.mk 1 0)) _⦋0⦌}
    {u : Family 1 0} (ex : (openCurves.app _).app (op ⦋0⦌) x₀ = x)
    (eu : (toListBord.app _).app (op ⦋0⦌) x₀ = familyVertex u) :
    valueClass f x ≅ pointClass (Functor.curry.map z) u :=
  eqToIso (congrArg (valueClass f) ex.symm) ≪≫ P x₀ ≪≫ eqToIso (congrArg (valueClass z) eu)

/-- A conjugate read through equalities of the ends. -/
private theorem conj_eq {C : Type*} [Category C] {A A' B B' U U' : C} (p : A ≅ B) (q : A' ≅ B')
    (i : B = U) (j : B' = U') (t : U ⟶ U') :
    p.hom ≫ (eqToHom i ≫ t ≫ eqToHom j.symm) ≫ q.inv =
      (eqToIso rfl ≪≫ p ≪≫ eqToIso i).hom ≫ t ≫ (eqToIso rfl ≪≫ q ≪≫ eqToIso j).inv := by
  subst i j
  simp

/-- An open arrow read as a family of lists. -/
private theorem valueArrow_eq_arrowClass {f : curves ⟶ T} {z : listsDiagram ⟶ T}
    {P : ∀ x, valueClass (openCurves ≫ f) x ≅ valueClass (toListBord ≫ z) x}
    (hP : ∀ e {x y} (hx : (openBord.map (endArrow 1)).app (op ⦋0⦌) e = x)
      (hy : (openBord.map (endArrow 0)).app (op ⦋0⦌) e = y),
      valueArrow (openCurves ≫ f) e hx hy ≫ (P y).hom =
        (P x).hom ≫ valueArrow (toListBord ≫ z) e hx hy)
    {e : (curves.obj (Index.mk 1 1)) _⦋0⦌} {x y : (curves.obj (Index.mk 1 0)) _⦋0⦌}
    (hx : (curves.map (endArrow 1)).app (op ⦋0⦌) e = x)
    (hy : (curves.map (endArrow 0)).app (op ⦋0⦌) e = y)
    (c : (openBord.obj (Index.mk 1 1)) _⦋0⦌) {x₀ y₀ : (openBord.obj (Index.mk 1 0)) _⦋0⦌}
    (hx₀ : (openBord.map (endArrow 1)).app (op ⦋0⦌) c = x₀)
    (hy₀ : (openBord.map (endArrow 0)).app (op ⦋0⦌) c = y₀)
    (hc : (openCurves.app _).app (op ⦋0⦌) c = e) (F : Family 1 1) {u v : Family 1 0}
    (hu : F.pull some (faceLevels 0 1) = u) (hv : F.pull some (faceLevels 0 0) = v)
    (hF : (toListBord.app _).app (op ⦋0⦌) c = familyVertex F)
    (ex : (openCurves.app _).app (op ⦋0⦌) x₀ = x)
    (eu : (toListBord.app _).app (op ⦋0⦌) x₀ = familyVertex u)
    (ey : (openCurves.app _).app (op ⦋0⦌) y₀ = y)
    (ev : (toListBord.app _).app (op ⦋0⦌) y₀ = familyVertex v) :
    valueArrow f e hx hy = (listIso f z P x₀ ex eu).hom ≫
      arrowClass (Functor.curry.map z) F hu hv ≫ (listIso f z P y₀ ey ev).inv := by
  subst ex ey hc
  have k := ((Iso.eq_comp_inv _).2 (hP c hx₀ hy₀)).trans (Category.assoc _ _ _)
  have hu' := (map_endArrow_familyVertex F 1).trans (congrArg familyVertex hu)
  have hv' := (map_endArrow_familyVertex F 0).trans (congrArg familyVertex hv)
  have k' : valueArrow (toListBord ≫ z) c hx₀ hy₀ = eqToHom (congrArg (valueClass z) eu) ≫
      arrowClass (Functor.curry.map z) F hu hv ≫ eqToHom (congrArg (valueClass z) ev.symm) :=
    (valueArrow_congr z hF eu ev
      ((map_endArrow_app toListBord c 1).trans
        (congrArg ((toListBord.app _).app (op ⦋0⦌)) hx₀))
      ((map_endArrow_app toListBord c 0).trans
        (congrArg ((toListBord.app _).app (op ⦋0⦌)) hy₀)) hu' hv').trans
      (congrArg (fun t ↦ eqToHom (congrArg (valueClass z) eu) ≫ t ≫
        eqToHom (congrArg (valueClass z) ev.symm)) (valueArrow_familyVertex z F hu hv hu' hv'))
  refine k.trans ?_
  rw [k']
  exact conj_eq (P x₀) (P y₀) (congrArg (valueClass z) eu) (congrArg (valueClass z) ev) _

/-- Theories of curves are theories of lists on open curves. -/
private theorem exists_listReading (hT : Canon.IsInjectivelyFibrant T)
    (hG : IsSymmetricMonoidal (levelsOf T)) (f : curves ⟶ T) :
    ∃ (z : listsDiagram ⟶ T)
      (P : ∀ x, valueClass (openCurves ≫ f) x ≅ valueClass (toListBord ≫ z) x),
      ∀ e {x y} (hx : (openBord.map (endArrow 1)).app (op ⦋0⦌) e = x)
        (hy : (openBord.map (endArrow 0)).app (op ⦋0⦌) e = y),
        valueArrow (openCurves ≫ f) e hx hy ≫ (P y).hom =
          (P x).hom ≫ valueArrow (toListBord ≫ z) e hx hy := by
  have hw := mapSpace.isWeakEquivalence_precomp_of_levelwise (f := toListBord)
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
      (CobordismLow.DimensionOne.isWeakEquivalence_toListBord_app d)) hT
  obtain ⟨z₀, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (openCurves ≫ f)))
  obtain ⟨z₀, rfl⟩ := SSet.π₀.mk_surjective z₀
  obtain ⟨z, rfl⟩ := mapSpace.ofHom_surjective z₀
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hz
  exact ⟨z, exists_valueArrow_conj hT hG hz.symm⟩

/-- The ends of an open arrow over a side are over the corners. -/
private theorem openCurves_endArrow {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    {c : (openBord.obj (Index.mk 1 1)) _⦋0⦌} {j : Fin 3}
    (hc : (openCurves.app _).app (op ⦋0⦌) c = (curves.map (side j)).app (op ⦋0⦌) σ) (i : Fin 2)
    {k : Fin 3} (hk : j.succAbove (i.succAbove 0) = k) :
    (openCurves.app _).app (op ⦋0⦌) ((openBord.map (endArrow i)).app (op ⦋0⦌) c) =
      (curves.map (corner k)).app (op ⦋0⦌) σ :=
  (map_endArrow_app openCurves c i).symm.trans
      ((congrArg ((curves.map (endArrow i)).app (op ⦋0⦌)) hc).trans (map_endArrow_side σ j i hk))

/-- The ends of an open arrow have the faces of its lists. -/
private theorem toListBord_endArrow {c : (openBord.obj (Index.mk 1 1)) _⦋0⦌} {F : Family 1 1}
    (hc : (toListBord.app _).app (op ⦋0⦌) c = familyVertex F) (i : Fin 2) {u : Family 1 0}
    (hu : F.pull some (faceLevels 0 i) = u) :
    (toListBord.app _).app (op ⦋0⦌) ((openBord.map (endArrow i)).app (op ⦋0⦌) c) =
      familyVertex u :=
  (map_endArrow_app toListBord c i).symm.trans
      ((congrArg ((listsDiagram.map (endArrow i)).app (op ⦋0⦌)) hc).trans
        ((map_endArrow_familyVertex F i).trans (congrArg familyVertex hu)))

/-- The halves of a cut circle are open elbows. -/
private theorem exists_openHalves (g : C(UnitCircle, Y)) {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ)
    (hab : sideName true ≠ sideName false) :
    ∃ c₀ c₁ : (openBord.obj (Index.mk 1 1)) _⦋0⦌,
      ((openCurves.app _).app (op ⦋0⦌) c₀ = (curves.map (side 2)).app (op ⦋0⦌) σ ∧
        (toListBord.app _).app (op ⦋0⦌) c₀ = familyVertex (cupFamily hab.symm)) ∧
      (openCurves.app _).app (op ⦋0⦌) c₁ = (curves.map (side 0)).app (op ⦋0⦌) σ ∧
        (toListBord.app _).app (op ⦋0⦌) c₁ = familyVertex (capFamily hab) := by
  have hside : ∀ (j : Fin 3) (q : Fin 2),
      SimplexCategory.δ j = SimplexCategory.Hom.mk (shortEdge q) →
      (curves.map (side j)).app (op ⦋0⦌) σ = ((forgetColour Y).app _).app (op ⦋0⦌)
        (((CobordismLow.Opens.fieldBord (colouredFrameType Y)).map
          (((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge q)) :
            Index.mk 1 2 ⟶ Index.mk 1 1))).app (op ⦋0⦌) (circleVertex g)) := fun j q e ↦ by
    rw [← e, ← hσ]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((forgetColour Y).naturality (side j)) (op ⦋0⦌)) _).symm
  exact ⟨_, _,
    ⟨(forgetColour_recolour_open _ openLowerVertex).symm.trans
        ((congrArg _ (map_circleVertex_lower g).symm).trans (hside 2 0 (by decide)).symm),
      toListBord_openLowerVertex (cupFamily hab.symm) rfl⟩,
    (forgetColour_recolour_open _ openArrowVertex).symm.trans
      ((congrArg _ (map_circleVertex_upper g).symm).trans (hside 0 1 (by decide)).symm),
    toListBord_openArrowVertex⟩

/-- Halves read through isomorphisms of their ends. -/
private theorem exists_halves_of_conj {C : Type*} [Category C] {X Y W X' Y' W' U M M' : C}
    (ix : X ≅ X') (iy : Y ≅ Y') (iw : W ≅ W') (u₀ : U ≅ X') (u₁ : U ≅ W') {a : X' ⟶ Y'}
    {b : Y' ⟶ W'} (θ : Y' ≅ M) {c : U ⟶ M} {d : M ⟶ M'} {d' : M' ⟶ U}
    (h₀ : a ≫ θ.hom = u₀.inv ≫ c) (h₁ : b = θ.hom ≫ d ≫ d' ≫ u₁.hom) {A : X ⟶ Y} {B : Y ⟶ W}
    {L : X ⟶ W} (hA : A = ix.hom ≫ a ≫ iy.inv) (hB : B = iy.hom ≫ b ≫ iw.inv) (hL : A ≫ B = L) :
    (∃ θ' : Y ≅ M, A ≫ θ'.hom = (u₀ ≪≫ ix.symm).inv ≫ c ∧
        B = θ'.hom ≫ d ≫ d' ≫ (u₁ ≪≫ iw.symm).hom) ∧
      L = (u₀ ≪≫ ix.symm).inv ≫ (c ≫ d ≫ d') ≫ (u₁ ≪≫ iw.symm).hom := by
  subst hA hB hL
  refine ⟨⟨iy ≪≫ θ, by simp [h₀], by simp [h₁]⟩, ?_⟩
  simp [h₁, reassoc_of% h₀]

variable [MonoidalCategory (hoCat ((levelsOf T).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((levelsOf T).obj (1 : ℕ)))]

/-- **The halves of a cut circle and the circle, for every exact pairing at the point**: one
isomorphism of the middle takes the lower half to the coevaluation and the upper half to the
braiding followed by the evaluation, and the circle is their composite. -/
theorem exists_circle_halves (hT : Canon.IsInjectivelyFibrant T)
    (h : InducedComparisons (n := 0) (levelsOf T)) (f : curves ⟶ T) (g : C(UnitCircle, Y))
    {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ) :
    ∃ (υ₀ : 𝟙_ _ ≅ valueClass f ((curves.map (corner 0)).app (op ⦋0⦌) σ))
      (υ₁ : 𝟙_ _ ≅ valueClass f ((curves.map (corner 2)).app (op ⦋0⦌) σ)),
      ∀ {A B : hoCat ((levelsOf T).obj (1 : ℕ))} (p : ExactPairing A B)
        (_ : valueClass f (framesPoint 1) ≅ A),
        (∃ θ : valueClass f ((curves.map (corner 1)).app (op ⦋0⦌) σ) ≅ A ⊗ B,
          valueArrow f ((curves.map (side 2)).app (op ⦋0⦌) σ) (map_endArrow_side σ 2 1 (k := 0) rfl)
              (map_endArrow_side σ 2 0 (k := 1) rfl) ≫ θ.hom = υ₀.inv ≫ p.coevaluation' ∧
            valueArrow f ((curves.map (side 0)).app (op ⦋0⦌) σ)
              (map_endArrow_side σ 0 1 (k := 1) rfl)
              (map_endArrow_side σ 0 0 (k := 2) rfl) =
              θ.hom ≫ (β_ A B).hom ≫ p.evaluation' ≫ υ₁.hom) ∧
          valueArrow f ((curves.map (side 1)).app (op ⦋0⦌) σ) (map_endArrow_side σ 1 1 (k := 0) rfl)
              (map_endArrow_side σ 1 0 (k := 2) rfl) =
            υ₀.inv ≫ (p.coevaluation' ≫ (β_ A B).hom ≫ p.evaluation') ≫ υ₁.hom := by
  have hab : sideName true ≠ sideName false := sideName_injective.ne (by decide)
  obtain ⟨z, P, hP⟩ := exists_listReading hT h.isSymmetricMonoidal f
  obtain ⟨c₀, c₁, ⟨hc₀, hl₀⟩, hc₁, hl₁⟩ := exists_openHalves g hσ hab
  let z' := Functor.curry.map z
  let w := (cupFamily hab.symm).pull some (faceLevels 0 0)
  have hy₁ : (openBord.map (endArrow 1)).app (op ⦋0⦌) c₁ =
      (openBord.map (endArrow 0)).app (op ⦋0⦌) c₀ :=
    openCurves_injective
      ((openCurves_endArrow hc₁ 1 rfl).trans (openCurves_endArrow hc₀ 0 rfl).symm)
  have hw : (capFamily hab).pull some (faceLevels 0 1) = w := by
    refine Eq.trans ?_ (Boundary.cupPoints_fold hab)
    rw [capFamily_face_one, Boundary.cupPoints, Family.pull_pull]
    exact congrArg ((capPoints hab).pull · _) (funext (by decide))
  let ix := listIso f z P _ (openCurves_endArrow hc₀ 1 (k := 0) rfl)
    (toListBord_endArrow hl₀ 1 (Boundary.cup_face_one hab.symm))
  let iy := listIso f z P _ (openCurves_endArrow hc₀ 0 (k := 1) rfl)
    (toListBord_endArrow hl₀ 0 (u := w) rfl)
  let iw := listIso f z P _ (openCurves_endArrow hc₁ 0 (k := 2) rfl)
    (toListBord_endArrow hl₁ 0 capFamily_face_zero)
  have lower : valueArrow f ((curves.map (side 2)).app (op ⦋0⦌) σ)
      (map_endArrow_side σ 2 1 (k := 0) rfl)
      (map_endArrow_side σ 2 0 (k := 1) rfl) = ix.hom ≫ arrowClass z' (cupFamily hab.symm)
        (Boundary.cup_face_one hab.symm) rfl ≫ iy.inv :=
    valueArrow_eq_arrowClass hP _ _ c₀ rfl rfl hc₀ _ _ _ hl₀ _ _ _ _
  have upper : valueArrow f ((curves.map (side 0)).app (op ⦋0⦌) σ)
      (map_endArrow_side σ 0 1 (k := 1) rfl)
      (map_endArrow_side σ 0 0 (k := 2) rfl) =
        iy.hom ≫ arrowClass z' (capFamily hab) hw capFamily_face_zero ≫ iw.inv :=
    valueArrow_eq_arrowClass hP _ _ c₁ hy₁ rfl hc₁ _ _ _ hl₁ _ _ _ _
  refine ⟨Boundary.emptyClassIso z' h ≪≫ ix.symm, Boundary.emptyClassIso z' h ≪≫ iw.symm,
    fun {A B} p e ↦ ?_⟩
  obtain ⟨r⟩ := nonempty_pointClass_iso z' h.isSymmetricMonoidal true (sideName true) posName
  obtain ⟨θ, h₁, h₂⟩ := Boundary.exists_middle_iso z' h hab (w := w) rfl hw p
    (r ≪≫ (listIso f z P openPoint rfl toListBord_openPoint).symm ≪≫ e)
    (Boundary.emptyClassIso z' h)
  exact exists_halves_of_conj ix iy iw (Boundary.emptyClassIso z' h) (Boundary.emptyClassIso z' h)
    θ h₁ h₂ lower upper (valueArrow_comp f σ rfl rfl rfl _ _ _ _ _ _)

/-- **The value at a downward point.** For every exact pairing at the value of the point, the
value at a curve whose list is a single downward point is the second object of the pairing. -/
theorem nonempty_valueClass_iso_of_downward (hT : Canon.IsInjectivelyFibrant T)
    (h : InducedComparisons (n := 0) (levelsOf T)) (f : curves ⟶ T) {n : Name}
    {c : (openBord.obj (Index.mk 1 0)) _⦋0⦌}
    (hc : (toListBord.app _).app (op ⦋0⦌) c = familyVertex (singlePoint false n))
    {A B : hoCat ((levelsOf T).obj (1 : ℕ))} (p : ExactPairing A B)
    (e : valueClass f (framesPoint 1) ≅ A) :
    Nonempty (valueClass f ((openCurves.app _).app (op ⦋0⦌) c) ≅ B) := by
  have hab : sideName true ≠ sideName false := sideName_injective.ne (by decide)
  obtain ⟨z, P, -⟩ := exists_listReading hT h.isSymmetricMonoidal f
  let z' := Functor.curry.map z
  obtain ⟨q, -, -⟩ := Boundary.exists_exactPairing_cupPairing z' h hab
  let _ : ExactPairing (pointClass z' (singlePoint false (sideName false)))
    (pointClass z' (singlePoint true (sideName true))) := q
  obtain ⟨r⟩ := nonempty_pointClass_iso z' h.isSymmetricMonoidal true (sideName true) posName
  obtain ⟨d⟩ := nonempty_pointClass_iso z' h.isSymmetricMonoidal false n (sideName false)
  obtain ⟨φ, -, -⟩ := Boundary.exists_iso_of_exactPairing p
    (BraidedCategory.exactPairing_swap (pointClass z' (singlePoint false (sideName false)))
      (pointClass z' (singlePoint true (sideName true))))
    (r ≪≫ (listIso f z P openPoint rfl toListBord_openPoint).symm ≪≫ e).symm
  exact ⟨listIso f z P c rfl hc ≪≫ d ≪≫ φ⟩

end Circle

end FusionFieldTheory.CircleValue
