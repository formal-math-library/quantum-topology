/-
The moved outer parts of surfaces cut with the same outer parts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SurfaceParts

/-!
# Shared parts

The part of a surface on an edge, moved along its values to a family, sees only the face of the
surface and that of the family on the edge.  So two surfaces, moved to two families, have one
part on every edge where both pairs of faces agree.  This is the case before and after the slab
for the colours on two cut surfaces with the same outer parts.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_surfaceHomAt_fixedHomAt_eq`: **one part.**
* `FusionFieldTheory.Handles.Tower.map_lineCell_colour_eq`: **one face.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite Bundle HigherCat HigherCat.Bridge
  HigherBord HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))}
  {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {G : A ⟶ surfaces Z n z}
  {w : A ⟶ Canon.pathDiagram (values Y)}

/-- **One part.**  Members with one face at an edge, moved to families with one restriction
there, have one part on it. -/
theorem exists_surfaceHomAt_fixedHomAt_eq {N : ℕ} {ξ ξ' : (A.obj (op ⦋N⦌)) _⦋0⦌}
    {μ μ' : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0}
    (hR : (pathMaps w ξ).HasVertices μ) (hR' : (pathMaps w ξ').HasVertices μ')
    {C C' : RectangleData (endsDomain Z n (totalPoint Z n z)) ⦋N⦌}
    (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w ξ).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w ξ).map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps w ξ').map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps w ξ').map f g h =
        SSet.const (V.rectValue C' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {i j : Fin (N + 1)} (hij : i ≤ j)
    (hξ : (A.map (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) ξ =
      (A.map (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) ξ')
    (hC : C.comap (SimplexCategory.mkOfLe i j hij) = C'.comap (SimplexCategory.mkOfLe i j hij))
    {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}
    (ha : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i = a)
    (hb : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) j = b)
    (ha₁ : V.circleObj C i = a) (hb₁ : V.circleObj C j = b)
    (ho : V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) = o)
    (hi : fi.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i i
      le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) j j
      le_rfl).edge)
    (hc : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i = a)
    (hd : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) j = b)
    (hc₁ : V.circleObj C' i = a) (hd₁ : V.circleObj C' j = b)
    (ho' : V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i i
      le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) j j
      le_rfl).edge) :
    ∃ h : V.sideHomAt C i j hij ha₁ hb₁ = V.sideHomAt C' i j hij hc₁ hd₁,
      (V.surfaceHomAt (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) i j hij ha hb ho hi hj ≫
          V.fixedHomAt hR h₀ h₁ i j hij ha hb ha₁ hb₁ ▷ fj) ≫
          eqToHom (congrArg (· ≫ fj) h) =
        V.surfaceHomAt (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')) i j hij hc hd ho' hi' hj' ≫
          V.fixedHomAt hR' k₀ k₁ i j hij hc hd hc₁ hd₁ ▷ fj := by
  let φ := SimplexCategory.mkOfLe i j hij
  let D := surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)
  let D₁ := D.comap φ
  have hD : (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ')).comap φ = D₁ :=
    comap_surfaceData_face φ hξ.symm
  have e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      (pathMaps w ξ').map (f ≫ φ) (g ≫ φ) (h.postcomp φ) =
        ((pathMaps w ξ).comap φ).map f g h := fun f g h =>
    ((pathMaps_face w φ ξ' f g h).trans (congrArg (fun t => (pathMaps w t).map f g h)
      hξ.symm)).trans (pathMaps_face w φ ξ f g h).symm
  have hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ' (l ≫ φ) = μ (l ≫ φ) := fun l =>
    eq_of_const_eq ((SSet.comp_const (intervalVertex 0) _).symm.trans
      ((congrArg (intervalVertex 0 ≫ ·) ((hR' (l ≫ φ)).symm.trans
        ((e l l (CosliceTwo.isBelow_self l)).trans (hR (l ≫ φ))))).trans (SSet.comp_const _ _)))
  obtain ⟨h, hcell⟩ := V.surfaceHomAt_fixedHomAt_comap hR (hR.comap φ) h₀ h₁
    (R₁ := (pathMaps w ξ).comap φ) (D₁ := D₁) (D₁' := C.comap φ)
    (fun f g h => h₀ _ _ (h.postcomp φ)) (fun f g h => h₁ _ _ (h.postcomp φ)) hij rfl rfl
    (fun _ _ _ => rfl) (fun _ => rfl) ha hb ha₁ hb₁ ho hi hj
    ((V.circleObj_comap D φ 0).trans ha) ((V.circleObj_comap D φ 1).trans hb)
    ((V.circleObj_comap C φ 0).trans ha₁) ((V.circleObj_comap C φ 1).trans hb₁)
    ((V.lastObj_comap D φ).trans ho) (hi.trans (V.edge_circleArr_comap D φ 0 0 le_rfl).symm)
    (hj.trans (V.edge_circleArr_comap D φ 1 1 le_rfl).symm)
  obtain ⟨h', hcell'⟩ := V.surfaceHomAt_fixedHomAt_comap hR' (hR.comap φ) k₀ k₁
    (R₁ := (pathMaps w ξ).comap φ) (D₁ := D₁) (D₁' := C.comap φ)
    (fun f g h => h₀ _ _ (h.postcomp φ)) (fun f g h => h₁ _ _ (h.postcomp φ)) hij hD hC.symm
    e hμ hc hd hc₁ hd₁ ho' hi' hj'
    ((V.circleObj_comap D φ 0).trans ha) ((V.circleObj_comap D φ 1).trans hb)
    ((V.circleObj_comap C φ 0).trans ha₁) ((V.circleObj_comap C φ 1).trans hb₁)
    ((V.lastObj_comap D φ).trans ho) (hi.trans (V.edge_circleArr_comap D φ 0 0 le_rfl).symm)
    (hj.trans (V.edge_circleArr_comap D φ 1 1 le_rfl).symm)
  refine ⟨h.symm.trans h', ?_⟩
  rw [← hcell, ← hcell']
  simp

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo Stabilise

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- **One face.**  A colour on cut surfaces with one part gives lines with one face there. -/
theorem map_lineCell_colour_eq (α : colouredPlanar E B ⟶ A)
    {q q' : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} {e : SimplexCategory} (d : e ⟶ ⦋3⦌)
    (h : (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q =
      (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q')
    (C : TotalInf 2 0 → B)
    (hc : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β)))
    (hc' : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q'.1.2 β)))
    (hu : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋3⦌)
      (((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
        (StableStrTuple.colour q C hc)))
    (hu' : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋3⦌)
      (((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
        (StableStrTuple.colour q' C hc'))) :
    ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (lineCell A _ hu) =
      ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (lineCell A _ hu') := by
  have key : ∀ (x y : (lengthCells A e) _⦋0⦌) hx hy, x = y →
      lineCell A x hx = lineCell A y hy := by
    rintro x y hx hy rfl
    rfl
  refine (map_lineCell d _ _ (hu.map_loopIndexMap _)).trans
    ((key _ _ _ _ ?_).trans (map_lineCell d _ _ (hu'.map_loopIndexMap _)).symm)
  have hmap : ∀ (r : (lengthCells (planar E) ⦋3⦌) _⦋0⦌) hr,
      ((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌)
        (((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
          (StableStrTuple.colour r C hr)) =
      ((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌)
        ((StableStrTuple.reindex (fun k => (loopIndexMap 1 (n := 1) (lineHom d) k).toOrderHom)
          r).colour C (r.continuousOn_support_reindex hr _)) := fun r hr =>
    (congrArg (fun t => t.app (op ⦋0⦌) (StableStrTuple.colour r C hr))
      ((α.app (1 : ℕ)).naturality (loopIndexMap 1 (n := 1) (lineHom d)).op)).symm.trans
        (congrArg (((α.app (1 : ℕ)).app
          (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌))
            (StableStrTuple.reindex_colour _ r C hr))
  rw [hmap, hmap]
  have hcol : ∀ {r r' : (lengthCells (planar E) e) _⦋0⦌} (_ : r = r')
      (hr : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (r.1.2 β)))
      (hr' : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (r'.1.2 β))),
      StableStrTuple.colour r C hr = StableStrTuple.colour r' C hr' := by
    rintro r r' rfl hr hr'
    rfl
  exact congrArg _ (hcol h _ _)

end FusionFieldTheory.Handles.Tower
