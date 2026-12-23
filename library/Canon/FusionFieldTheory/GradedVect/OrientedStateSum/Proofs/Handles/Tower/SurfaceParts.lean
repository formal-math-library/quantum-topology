/-
The vectors and the parts of cut surfaces moved to one row, as a step asks for them.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesJoins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ColouredRows
import Canon.Lemmas.Bicategory.CalabiYauImageUnique

/-!
# The parts of cut surfaces

Surfaces over four vertices which depend on three parameters, the first seen only before the
second vertex and the other two only between the second and the third, are moved along natural
values to one surface.  When their first and last circles are one invertible circle, their cells
are that circle followed by cells of long sides, and cut at the row of the common surface these
are the first part, the middle part and the last part.  The middle part is any endomorphism of the
middle circle which carries one middle part to it, followed by this one.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.circleObj_eq_of_fixed`: fixed values keep objects.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_fixedHomAt_face`: **a part sees one
  face.**
* `FusionFieldTheory.CosliceTwo.SquareValues.circle_eq_point`, `circles_of_parts`: the objects
  and circles.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_surfaceParts`: **the vectors and the parts.**
* `FusionFieldTheory.CosliceTwo.SquareValues.circle_eq_point_of_closed`: at the ends of a closed
  cell these are those of the point.
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

/-- Values with constant vertices move a family to one with the same objects. -/
theorem circleObj_eq_of_fixed {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
    {hW : IsMarked (pinnedMark (stepSpace Y))} {N : ℕ} {R : RectangleMaps Y Δ[1] ⦋N⦌}
    {μ : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)
    {D D' : RectangleData F ⦋N⦌}
    (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R.map f g h =
        SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R.map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (i : Fin (N + 1)) : (V.circleObj D' i : MarkedBicat hW) = V.circleObj D i := by
  let v := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
  have e : ∀ j : Fin 2, intervalVertex j ≫ R.map v v (isBelow_self v) = SSet.const (μ v) :=
    fun j => (congrArg (intervalVertex j ≫ ·) (hR v)).trans (SSet.comp_const _ _)
  exact congrArg MarkedBicat.mk ((eq_of_const_eq ((e 1).symm.trans (h₁ v v _))).symm.trans
    (eq_of_const_eq ((e 0).symm.trans (h₀ v v _))))

variable {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))}
  {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {G : A ⟶ surfaces Z n z}
  {w : A ⟶ Canon.pathDiagram (values Y)}

omit V in
/-- Members with one face have one surface on it. -/
theorem comap_surfaceData_face {N M : SimplexCategory} (φ : M ⟶ N) {ξ ξ' : (A.obj (op N)) _⦋0⦌}
    (h : (A.map φ.op).app (op ⦋0⦌) ξ = (A.map φ.op).app (op ⦋0⦌) ξ') :
    (surfaceData ((G.app (op N)).app (op ⦋0⦌) ξ)).comap φ =
      (surfaceData ((G.app (op N)).app (op ⦋0⦌) ξ')).comap φ := by
  have e : ∀ t, (surfaceData ((G.app (op N)).app (op ⦋0⦌) t)).comap φ =
      surfaceData ((G.app (op M)).app (op ⦋0⦌) ((A.map φ.op).app (op ⦋0⦌) t)) := fun t =>
    (surfaceData_map φ _).symm.trans (congrArg surfaceData
      (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality φ.op) (op ⦋0⦌)) t).symm)
  rw [e, e, h]

variable {N : ℕ} {μ : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0}
  {D' : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋N⦌}

/-- **The moved part of a member on an edge sees only its face there.** -/
theorem surfaceHomAt_fixedHomAt_face {ξ ξ' : (A.obj (op ⦋N⦌)) _⦋0⦌}
    (hR : (pathMaps w ξ).HasVertices μ) (hR' : (pathMaps w ξ').HasVertices μ)
    (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w ξ).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w ξ).map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w ξ').map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w ξ').map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {i j : Fin (N + 1)} (hij : i ≤ j)
    (hξ : (A.map (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) ξ =
      (A.map (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) ξ')
    {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}
    (ha : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i = a)
    (hb : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) j = b)
    (ha₁ : V.circleObj D' i = a) (hb₁ : V.circleObj D' j = b)
    (ho : V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) = o)
    (hi : fi.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i i
      le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) j j
      le_rfl).edge)
    (hc : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i = a)
    (hd : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) j = b)
    (ho' : V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i i
      le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) j j
      le_rfl).edge) :
    V.surfaceHomAt (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i j hij ha hb ho hi hj ≫
        V.fixedHomAt hR h₀ h₁ i j hij ha hb ha₁ hb₁ ▷ fj =
      V.surfaceHomAt (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i j hij hc hd ho' hi' hj' ≫
        V.fixedHomAt hR' k₀ k₁ i j hij hc hd ha₁ hb₁ ▷ fj :=
  V.surfaceHomAt_fixedHomAt_congr hR hR' h₀ h₁ k₀ k₁ hij (comap_surfaceData_face _ hξ)
    (fun f g h => ((pathMaps_face w _ ξ f g h).trans
      (congrArg (fun t => (pathMaps w t).map f g h) hξ)).trans (pathMaps_face w _ ξ' f g h).symm)
    (fun _ => rfl) ha hb ha₁ hb₁ ho hi hj hc hd ho' hi' hj'

/-- Members with one vertex have one object and one circle there. -/
theorem circle_congr_face {i : Fin (N + 1)} {ξ ξ' : (A.obj (op ⦋N⦌)) _⦋0⦌}
    (h : (A.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌) ξ =
      (A.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌) ξ') :
    (V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i : MarkedBicat hW) =
        V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i ∧
      (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i i le_rfl).edge =
        (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i i le_rfl).edge ∧
      (V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) : MarkedBicat hW) =
        V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) := by
  have e : ∀ t, (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) t)).point
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _) =
      ((surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) t)).comap
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) := fun t =>
    (surfaceData _).point_congr (Category.id_comp _).symm (Category.id_comp _).symm _ _
  have hp := ((e ξ).trans (congrArg (fun r => r.point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
    (comap_surfaceData_face (G := G) _ h))).trans (e ξ').symm
  exact ⟨V.circleObj_congr _ _ hp, V.edge_circleArr_congr _ _ hp, V.lastObj_congr _ _⟩

omit G in
/-- **A surface with a vertex at a point** has the object and the circle of the point there. -/
theorem circle_eq_point {i : Fin (N + 1)} (t : ((surfaces Z n z).obj (op ⦋N⦌)) _⦋0⦌)
    {q : ((surfaces Z n z).obj (op ⦋0⦌)) _⦋0⦌}
    (h : ((surfaces Z n z).map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌) t = q) :
    (V.circleObj (surfaceData t) i : MarkedBicat hW) = V.pointObj q ∧
      (V.pointCircle (hW := hW) q).edge =
        (V.circleArr (hW := hW) (surfaceData t) i i le_rfl).edge ∧
      (V.lastObj (surfaceData t) : MarkedBicat hW) = V.pointEnd q := by
  have hp : (surfaceData t).point (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _) =
      (surfaceData q).point (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        (isBelow_self _) := by
    let u := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
    let o₀ := SimplexCategory.const ⦋0⦌ ⦋0⦌ 0
    have hu : o₀ ≫ u = u := SimplexCategory.const_comp _ u 0
    refine Eq.trans ?_ (congrArg (fun r => (surfaceData r).point o₀ o₀ (isBelow_self _)) h)
    refine Eq.trans ?_
      (surfaceData_map_point (Z := Z) (m := n) (z := z) u t o₀ o₀ (isBelow_self o₀)).symm
    exact RectangleData.point_congr _ hu.symm hu.symm _ _
  exact ⟨V.circleObj_congr _ _ hp, (V.edge_circleArr_congr _ _ hp).symm, V.lastObj_congr _ _⟩

/-- **A member whose face on an edge is the line of a closed cell** has the object and the circle
of the point at both ends of the edge. -/
theorem circle_eq_point_of_closed {W : SSet.{0}} {j : W ⟶ (surfaces Z n z).obj (op ⦋1⦌)}
    {q : ((surfaces Z n z).obj (op ⦋0⦌)) _⦋0⦌}
    (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z n z).map i.op = SSet.const q) {d : W _⦋0⦌}
    {y : (A.obj (op ⦋1⦌)) _⦋0⦌} (hy : j.app (op ⦋0⦌) d = (G.app (op ⦋1⦌)).app (op ⦋0⦌) y)
    {ξ : (A.obj (op ⦋N⦌)) _⦋0⦌} {a b : Fin (N + 1)} (hab : a ≤ b)
    (hξ : (A.map (SimplexCategory.mkOfLe a b hab).op).app (op ⦋0⦌) ξ = y) (v : Fin 2) :
    let D := surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)
    let u := (SimplexCategory.mkOfLe a b hab).toOrderHom v
    (V.circleObj D u : MarkedBicat hW) = V.pointObj q ∧
      (V.pointCircle (hW := hW) q).edge = (V.circleArr (hW := hW) D u u le_rfl).edge ∧
      (V.lastObj D : MarkedBicat hW) = V.pointEnd q := by
  refine V.circle_eq_point (hW := hW) _ ?_
  let S := surfaces Z n z
  let φ := SimplexCategory.mkOfLe a b hab
  have h₁ : (S.map φ.op).app (op ⦋0⦌) ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ) = j.app (op ⦋0⦌) d :=
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality φ.op) (op ⦋0⦌)) ξ).symm.trans
      (congrArg ((G.app (op ⦋1⦌)).app (op ⦋0⦌)) hξ)).trans hy.symm
  have h₂ : (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) (j.app (op ⦋0⦌) d) = q :=
    (congrArg (fun t => t.app (op ⦋0⦌) d) (hj (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))).trans
      (by simp [SSet.const])
  refine Eq.trans ?_ h₂
  rw [← h₁]
  exact congrArg (fun t => t.app (op ⦋0⦌) ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ))
    (S.map_comp φ.op (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)

variable {ι κ : Type*} {ξ : ι → κ → κ → (A.obj (op ⦋3⦌)) _⦋0⦌}
  {μ₃ : (⦋0⦌ ⟶ ⦋3⦌) → levelPoint (stepSpace Y) 0}
  {C : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋3⦌}

/-- **The vectors and the parts of cut surfaces.**  See the module's doc.  The middle parts are
taken at the first parameter `L₀`, of which they do not depend. -/
theorem exists_surfaceParts
    (hparts : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : ι) (p p' m m' : κ),
      (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
        2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
      (A.map d.op).app (op ⦋0⦌) (ξ L p m) = (A.map d.op).app (op ⦋0⦌) (ξ L' p' m'))
    (hR : ∀ L p m, (pathMaps w (ξ L p m)).HasVertices μ₃)
    (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w (ξ L p m)).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
          (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w (ξ L p m)).map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
      2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [∀ L p m, IsIso (V.moveSide (hW := hW) (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
      1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
    [IsIso (V.moveSide (hW := hW) C 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
    [IsIso (V.moveSide (hW := hW) C 1 (Fin.last 3) 0 1 (Fin.le_last _) (Fin.zero_le _) le_rfl)]
    {a x₁ x₂ o : MarkedBicat hW} {c : a ⟶ o} {f₁ : x₁ ⟶ o} {f₂ : x₂ ⟶ o}
    (hc : CobordismLow.DimensionTwo.DualPart.IsInvertible c)
    (e₀ : ∀ L p m, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 0 = a)
    (e₁ : ∀ L p m, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 1 = x₁)
    (e₂ : ∀ L p m, V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 2 = x₂)
    (e₃ : ∀ L p m,
      V.circleObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) (Fin.last 3) = a)
    (ho : ∀ L p m, V.lastObj (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) = o)
    (k₀ : ∀ L p m, c.edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 0 0 le_rfl).edge)
    (k₁ : ∀ L p m, f₁.edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 1 1 le_rfl).edge)
    (k₂ : ∀ L p m, f₂.edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 2 2 le_rfl).edge)
    (k₃ : ∀ L p m, c.edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) (Fin.last 3) (Fin.last 3)
        le_rfl).edge)
    (d₀ : V.circleObj C 0 = a) (d₁ : V.circleObj C 1 = x₁) (d₂ : V.circleObj C 2 = x₂)
    (d₃ : V.circleObj C (Fin.last 3) = a) (L₀ : ι) (p₀ m₀ : κ) (ls : κ → κ → (f₁ ⟶ f₁))
    (hls : ∀ p m,
      V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L₀ p m))) 1 2 (by decide)
          (e₁ L₀ p m) (e₂ L₀ p m) (ho L₀ p m) (k₁ L₀ p m) (k₂ L₀ p m) ≫
          V.fixedHomAt (hR L₀ p m) (h₀ L₀ p m) (h₁ L₀ p m) 1 2 (by decide) (e₁ L₀ p m)
            (e₂ L₀ p m) d₁ d₂ ▷ f₂ =
        ls p m ≫
          (V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L₀ p₀ m₀))) 1 2
              (by decide) (e₁ L₀ p₀ m₀) (e₂ L₀ p₀ m₀) (ho L₀ p₀ m₀) (k₁ L₀ p₀ m₀)
              (k₂ L₀ p₀ m₀) ≫
            V.fixedHomAt (hR L₀ p₀ m₀) (h₀ L₀ p₀ m₀) (h₁ L₀ p₀ m₀) 1 2 (by decide)
              (e₁ L₀ p₀ m₀) (e₂ L₀ p₀ m₀) d₁ d₂ ▷ f₂)) :
    ∃ η : ι → κ → κ → (𝟙 a ⟶ V.sideHomAt C 0 (Fin.last 3) (Fin.le_last _) d₀ d₃),
      (∀ L p m, (λ_ c).symm.hom ≫ η L p m ▷ c =
        V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 0 (Fin.last 3)
            (Fin.le_last _) (e₀ L p m) (e₃ L p m) (ho L p m) (k₀ L p m) (k₃ L p m) ≫
          V.fixedHomAt (hR L p m) (h₀ L p m) (h₁ L p m) 0 (Fin.last 3) (Fin.le_last _)
            (e₀ L p m) (e₃ L p m) d₀ d₃ ▷ c) ∧
      ∀ L p m, ((λ_ c).symm.hom ≫ η L p m ▷ c) ≫
          ((SimplexFamily.ofPoint (V.lastRow C)).cutEndIso c (Fin.zero_le (1 : Fin 4))
            (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
            (V.rowLastIso C 0 d₀ d₃) (V.rowEdgeIso C 0 1 (Fin.zero_le _) d₀ d₁)
            (V.rowEdgeIso C 1 2 _ d₁ d₂) (V.rowLastIso C 2 d₂ d₃)).hom =
        (V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p₀ m₀))) 0 1
              (Fin.zero_le _) (e₀ L p₀ m₀) (e₁ L p₀ m₀) (ho L p₀ m₀) (k₀ L p₀ m₀)
              (k₁ L p₀ m₀) ≫
            V.fixedHomAt (hR L p₀ m₀) (h₀ L p₀ m₀) (h₁ L p₀ m₀) 0 1 (Fin.zero_le _)
              (e₀ L p₀ m₀) (e₁ L p₀ m₀) d₀ d₁ ▷ f₁) ≫
          V.sideHomAt C 0 1 (Fin.zero_le _) d₀ d₁ ◁
            ((ls p m ≫
              (V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L₀ p₀ m₀))) 1 2
                  (by decide) (e₁ L₀ p₀ m₀) (e₂ L₀ p₀ m₀) (ho L₀ p₀ m₀) (k₁ L₀ p₀ m₀)
                  (k₂ L₀ p₀ m₀) ≫
                V.fixedHomAt (hR L₀ p₀ m₀) (h₀ L₀ p₀ m₀) (h₁ L₀ p₀ m₀) 1 2 (by decide)
                  (e₁ L₀ p₀ m₀) (e₂ L₀ p₀ m₀) d₁ d₂ ▷ f₂)) ≫
              V.sideHomAt C 1 2 (by decide) d₁ d₂ ◁
                (V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p₀ m₀))) 2
                    (Fin.last 3) (Fin.le_last _) (e₂ L p₀ m₀) (e₃ L p₀ m₀) (ho L p₀ m₀)
                    (k₂ L p₀ m₀) (k₃ L p₀ m₀) ≫
                  V.fixedHomAt (hR L p₀ m₀) (h₀ L p₀ m₀) (h₁ L p₀ m₀) 2 (Fin.last 3)
                    (Fin.le_last _) (e₂ L p₀ m₀) (e₃ L p₀ m₀) d₂ d₃ ▷ c)) := by
  choose η hη using fun L p m => CategoryTheory.Bicategory.exists_whiskerRight_eq hc
    ((λ_ c).hom ≫
      V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 0 (Fin.last 3)
        (Fin.le_last _) (e₀ L p m) (e₃ L p m) (ho L p m) (k₀ L p m) (k₃ L p m) ≫
      V.fixedHomAt (hR L p m) (h₀ L p m) (h₁ L p m) 0 (Fin.last 3) (Fin.le_last _)
        (e₀ L p m) (e₃ L p m) d₀ d₃ ▷ c)
  have hη' : ∀ L p m, (λ_ c).symm.hom ≫ η L p m ▷ c =
      V.surfaceHomAt (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))) 0 (Fin.last 3)
        (Fin.le_last _) (e₀ L p m) (e₃ L p m) (ho L p m) (k₀ L p m) (k₃ L p m) ≫
      V.fixedHomAt (hR L p m) (h₀ L p m) (h₁ L p m) 0 (Fin.last 3) (Fin.le_last _)
        (e₀ L p m) (e₃ L p m) d₀ d₃ ▷ c := fun L p m => by
    rw [hη, Iso.symm_hom, Iso.inv_hom_id_assoc]
  refine ⟨η, hη', fun L p m => ?_⟩
  rw [hη' L p m]
  refine (V.surfaceHomAt_fixedHomAt (hR L p m) (h₀ L p m) (h₁ L p m) 0 1 2 (Fin.zero_le _)
    _ (e₀ L p m) (e₁ L p m) (e₂ L p m) (e₃ L p m) d₀ d₁ d₂ d₃ (ho L p m) (k₀ L p m)
    (k₁ L p m) (k₂ L p m) (k₃ L p m)).trans ?_
  have hfirst := V.surfaceHomAt_fixedHomAt_face (hR L p m) (hR L p₀ m₀) (h₀ L p m) (h₁ L p m)
    (h₀ L p₀ m₀) (h₁ L p₀ m₀) (i := 0) (j := 1) (Fin.zero_le _)
    (hparts _ L L p p₀ m m₀ (Or.inl ⟨le_refl (1 : Fin 4), rfl⟩))
    (e₀ L p m) (e₁ L p m) d₀ d₁ (ho L p m) (k₀ L p m) (k₁ L p m)
    (e₀ L p₀ m₀) (e₁ L p₀ m₀) (ho L p₀ m₀) (k₀ L p₀ m₀) (k₁ L p₀ m₀)
  have hmid := V.surfaceHomAt_fixedHomAt_face (hR L p m) (hR L₀ p m) (h₀ L p m) (h₁ L p m)
    (h₀ L₀ p m) (h₁ L₀ p m) (i := 1) (j := 2) (by decide)
    (hparts _ L L₀ p p m m (Or.inr (Or.inl ⟨le_refl (1 : Fin 4), rfl, rfl⟩)))
    (e₁ L p m) (e₂ L p m) d₁ d₂ (ho L p m) (k₁ L p m) (k₂ L p m)
    (e₁ L₀ p m) (e₂ L₀ p m) (ho L₀ p m) (k₁ L₀ p m) (k₂ L₀ p m)
  have hlast := V.surfaceHomAt_fixedHomAt_face (hR L p m) (hR L p₀ m₀) (h₀ L p m) (h₁ L p m)
    (h₀ L p₀ m₀) (h₁ L p₀ m₀) (i := 2) (j := Fin.last 3) (Fin.le_last _)
    (hparts _ L L p p₀ m m₀ (Or.inr (Or.inr (Or.inl (le_refl (2 : Fin 4))))))
    (e₂ L p m) (e₃ L p m) d₂ d₃ (ho L p m) (k₂ L p m) (k₃ L p m)
    (e₂ L p₀ m₀) (e₃ L p₀ m₀) (ho L p₀ m₀) (k₂ L p₀ m₀) (k₃ L p₀ m₀)
  rw [hfirst, hmid, hls p m, hlast]

/-- **The objects and circles of all members** are those of one, and those of the common
surface are those objects. -/
theorem circles_of_parts
    (hparts : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : ι) (p p' m m' : κ),
      (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
        2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
      (A.map d.op).app (op ⦋0⦌) (ξ L p m) = (A.map d.op).app (op ⦋0⦌) (ξ L' p' m'))
    (hR : ∀ L p m, (pathMaps w (ξ L p m)).HasVertices μ₃)
    (h₀ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w (ξ L p m)).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m)))
          (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ L p m {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w (ξ L p m)).map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (L₀ : ι) (p₀ m₀ : κ) (i : Fin 4) (L : ι) (p m : κ) :
    let D := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m))
    let D₀ := surfaceData ((G.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L₀ p₀ m₀))
    (V.circleObj D i : MarkedBicat hW) = V.circleObj D₀ i ∧
      (V.circleArr (hW := hW) D i i le_rfl).edge = (V.circleArr (hW := hW) D₀ i i le_rfl).edge ∧
      (V.lastObj D : MarkedBicat hW) = V.lastObj D₀ ∧
      (V.circleObj C i : MarkedBicat hW) = V.circleObj D₀ i := by
  obtain ⟨e, k, l⟩ := V.circle_congr_face (hW := hW) (G := G) (i := i)
    (hparts _ L L₀ p p₀ m m₀ (Or.inr (Or.inr (Or.inr fun _ => rfl))))
  exact ⟨e, k, l, V.circleObj_eq_of_fixed (hR L₀ p₀ m₀) (h₀ L₀ p₀ m₀) (h₁ L₀ p₀ m₀) i⟩

end FusionFieldTheory.CosliceTwo.SquareValues
