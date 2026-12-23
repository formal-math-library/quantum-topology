import Canon.CobordismGeneral.Values.Proofs.CounitLink.CounitPaths
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SliceCounit
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SliceValues
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeReading
import Canon.CobordismGeneral.Values.Proofs.StepPath.SaddleModel

/-!
# Values of saddle models at the levels over an edge

On a cell of the last two directions a saddle model over the cube times a part is, at a parameter,
the planar model with the same function whose intervals are those at the vertices of the cell with
the cube in front.  So the values of two planar models, on a square and on a triangle, carry a
counit as soon as the saddle model is joined to the mirrored configuration in the shifted
placement.

## Main results

* `CobordismGeneral.Values.IsSaddleModel.sliceIso_planarValue_eq_cellValue`: the values.
* `CobordismGeneral.Values.IsSaddleModel.isCounitSquare_planarValue`: **the counit.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart (pairFace cellValue diagramCells imageAt
  isSegalSpace_cells_row isSegalSpace_cells_column)
open CobordismGeneral.Generation
open CobordismGeneral.Exchange (levelVector levelLens levelSliceIndex_eq planarMembers planarValue
  parameterPoint HasPlanarCriticalPoints isProfileModel_planar)
open CobordismLow.Local (insertParam pairIndex)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {s : LowerSet (Local.Face 1 pairIndex)}
  {E : MovingGrid P fun r ↦ (cubePairIndex (j + 1) r).len} {q : Coord 2 × P → ℝ}
  {w : C(P, Coord 2)} {B : C(P, FramingSpace (c + 2) (j + 3))}

namespace IsSaddleModel

variable (h : IsSaddleModel (cubeFaces (j + 1) s) E q w B)
  (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
  (htag : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag x ⟨l, hl⟩ =
    Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l)
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) {t : S _⦋0⦌} {p : P}
  (ht : ∀ x, Rd.read t x = p) {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
  (hs : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))
    (pairFace α β) ∈ s)
  {P' : Type} [TopologicalSpace P'] [T2Space P']
  {D' : MovingGrid P' (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌)} {q' : Coord 2 × P' → ℝ}
  {B' : C(P', FramingSpace (c + 2) (j + 3))}
  {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
  (hQ' : HasPlanarCriticalPoints h' tag' (CriticalData.IsInFiltration (c + 2))) (p' : P')

/-- The face of a cell with the cube in front, among the faces over the part. -/
abbrev cubeCell : ((Local.part (cubeFaces (j + 1) s)).toDiagram.obj
      ((lastTwo (j + 1)).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)))) _⦋0⦌ :=
  ((toLastTwo (j + 1) (cubeAll s (j + 1))).app _).app (op ⦋0⦌) ⟨pairFace α β, hs⟩

include ht in
/-- **At a cell the saddle model is a planar model**: the one with its function, framing and
label, and its intervals at the vertices of the cell with the cube in front. -/
theorem map_app_cubeCell
    (hE : ∀ r (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)), IsFaceVertex j α β r i v →
        D'.lo r i p' = E.lo r v p ∧ D'.hi r i p' = E.hi r v p)
    (hq : ∀ z, q' (z, p') = q (z, p)) (hBp : B' p' = B p)
    (htag' : ∀ u, tag' (u, p') = tag (u, p)) :
    ((insertParam _ t ≫ h.map tag htag hB Rd).app
        (Local.Index.mk 1 (levelVector j ⦋1⦌ ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌)
        (((Local.part (cubeFaces (j + 1) s)).toDiagram.map
          (eqToHom (lastTwo_cellIndex j a b))).app (op ⦋0⦌) (cubeCell α β hs)) =
      (planarMembers (k := levelVector j ⦋1⦌ ⦋a⦌ ⦋b⦌) h' tag' hQ').app (op ⦋0⦌)
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of P')).symm p') := by
  let z := ((Local.part (cubeFaces (j + 1) s)).toDiagram.map
    (eqToHom (lastTwo_cellIndex j a b))).app (op ⦋0⦌) (cubeCell α β hs)
  have hval : z.1 = prefixHom (j + 1) (pairFace α β) ≫ eqToHom (lastTwo_cellIndex j a b) :=
    congrArg (· ≫ eqToHom (lastTwo_cellIndex j a b)) (cubeUnit_cubeAll_val s (j + 1) _ _ _)
  have hg : ∀ x, Rd.read (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t) x = p := fun x ↦
    (congrArg (fun f : C(_, P) ↦ f x) (Rd.read_map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t)).trans
      (ht _)
  have hg' : ∀ x, (Sites.singReading P').read
      ((TopCat.toSSetObj₀Equiv (X := TopCat.of P')).symm p') x = p' := fun _ ↦ rfl
  refine Subtype.ext ((h.map_app tag htag hB Rd
    ((z, S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t))).trans ?_)
  refine IsProfileModel.family_congr (h.isProfileModel z.1 z.2) tag.continuous.continuousOn _
    (isProfileModel_planar h') tag'.continuous.continuousOn _
    ((congrArg (colour (k := cubePairIndex (j + 1))) hval).trans (colour_prefixHom α β))
    (funext fun r ↦ ?_) (fun u x ↦ ?_) fun u x _ ↦ ?_
  · have hv : ∀ i, D'.lo r i p' = E.lo r (Local.vertexMap z.1 r i) p ∧
        D'.hi r i p' = E.hi r (Local.vertexMap z.1 r i) p := fun i ↦ by
      rw [hval]
      exact hE r i _ (isFaceVertex_prefixHom α β r i)
    refine IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · exact (congrArg _ (hg x)).trans ((hv i).1.symm.trans (congrArg _ (hg' x)).symm)
    · exact (congrArg _ (hg x)).trans ((hv i).2.symm.trans (congrArg _ (hg' x)).symm)
  · rw [hg, hg']
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [planeProfile, hBp, hq]
    | cast r => simp [hBp]
  · rw [hg, hg']
    exact ⟨rfl, htag' u⟩

variable {Z : Local.Diagram (j + 3)} (y : (filtration (j + 2) (c + 2)).toDiagram ⟶ Z)

include ht in
/-- **The value of the planar model is the value of the saddle model at the cell**, read in the
edge of the last three directions. -/
theorem sliceIso_planarValue_eq_cellValue
    (hE : ∀ r (i : Fin (levelLens j ⦋1⦌ ⦋a⦌ ⦋b⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)), IsFaceVertex j α β r i v →
        D'.lo r i p' = E.lo r v p ∧ D'.hi r i p' = E.hi r v p)
    (hq : ∀ z, q' (z, p') = q (z, p)) (hBp : B' p' = B p)
    (htag' : ∀ u, tag' (u, p') = tag (u, p)) :
    imageAt (Exchange.sliceIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p' ≫ planarValue y h' hQ')) =
      cellValue ((mapSpace.precomp
          (toEdge j (cubeAll s (j + 1) ≫ insertParam _ t ≫ h.map tag htag hB Rd))
          (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) y)))) α β hs := by
  refine Exchange.sliceIso_planarValue_eq_cellValue y h' hQ' p'
    (cubeAll s (j + 1) ≫ insertParam _ t ≫ h.map tag htag hB Rd) α β hs ?_
  rw [parameterPoint, Equiv.apply_symm_apply,
    ← map_app_cubeCell h tag htag hB Rd ht α β hs hQ' p' hE hq hBp htag', app_map_app]
  have key : ∀ {Y : Local.Diagram (j + 3)} {I J K : Local.Index (j + 3)} (e₁ : I = J) (e₂ : J = K)
      (e₃ : I = K) (x : (Y.obj I) _⦋0⦌), (Y.map (eqToHom e₂)).app (op ⦋0⦌)
        ((Y.map (eqToHom e₁)).app (op ⦋0⦌) x) = (Y.map (eqToHom e₃)).app (op ⦋0⦌) x := by
    rintro Y I J K rfl rfl e₃ x
    simp
  refine Eq.trans ?_ (key (Y := (filtration (j + 2) (c + 2)).toDiagram) (lastTwo_cellIndex j a b)
    (levelSliceIndex_eq a b) (Functor.congr_obj (fixIndex_comp_lastThree j).symm _) _).symm
  exact congrArg (fun f ↦ f.app (op ⦋0⦌)
      (((insertParam _ t ≫ h.map tag htag hB Rd).app _).app (op ⦋0⦌) (cubeCell α β hs)))
    (eqToHom_comp_app (fixIndex_comp_lastThree j).symm (filtration (j + 2) (c + 2)).toDiagram _)

end IsSaddleModel

section Counit

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C)
  (hA : HasAdjoints (C.obj (1 : ℕ))) (f : (filtration (j + 2) (c + 2)).toDiagram ⟶ Local.model C)
  (h : IsSaddleModel (cubeFaces (j + 1) s) E q w B)
  (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
  (htag : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag x ⟨l, hl⟩ =
    Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l)
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) {t : S _⦋0⦌} {p : P}
  (ht : ∀ x, Rd.read t x = p)
  {P₀ : Type} [TopologicalSpace P₀] [T2Space P₀] (V : C(P₀, FramingSpace (c + 2) (j + 3)))
  (hc : c ≤ j + 1) (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0)
  {S₀ : SSet.{0}} (Rd₀ : DimensionOne.SimplexReading S₀ P₀) (t₀ : S₀ _⦋0⦌)
  {P₁ : Type} [TopologicalSpace P₁] [T2Space P₁] {D₁ : MovingGrid P₁ (levelLens j ⦋1⦌ ⦋1⦌ ⦋1⦌)}
  {q₁ : Coord 2 × P₁ → ℝ} {B₁ : C(P₁, FramingSpace (c + 2) (j + 3))}
  {tag₁ : C(Coord (j + 3) × P₁, Fin (j + 3) → Coord (j + 3))} {h₁ : IsPlanarModel D₁ q₁ B₁}
  (hQ₁ : HasPlanarCriticalPoints h₁ tag₁ (CriticalData.IsInFiltration (c + 2))) (p₁ : P₁)
  {P₂ : Type} [TopologicalSpace P₂] [T2Space P₂] {D₂ : MovingGrid P₂ (levelLens j ⦋1⦌ ⦋2⦌ ⦋0⦌)}
  {q₂ : Coord 2 × P₂ → ℝ} {B₂ : C(P₂, FramingSpace (c + 2) (j + 3))}
  {tag₂ : C(Coord (j + 3) × P₂, Fin (j + 3) → Coord (j + 3))} {h₂ : IsPlanarModel D₂ q₂ B₂}
  (hQ₂ : HasPlanarCriticalPoints h₂ tag₂ (CriticalData.IsInFiltration (c + 2))) (p₂ : P₂)

include hA ht in
/-- **Planar models on the square and the triangle of the upper right box carry a counit** in
every theory with adjoints, when they are the cells of a saddle model joined to the mirrored
configuration in the shifted placement. -/
theorem IsSaddleModel.isCounitSquare_planarValue (hle : s ≤ mirrorRegion)
    (e : SSet.π₀.mk (mapSpace.ofHom
        (toLastTwo (j + 1) (cubeAll s (j + 1) ≫ insertParam _ t ≫ h.map tag htag hB Rd))) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono hle) ≫ mirroredReading
        (shiftedReversed (Generation.flipLast V) hc
          (Generation.flipLast_orthonormal V hV) Rd₀ t₀))))
    (hbox : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))) ∈ s)
    (htop : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0)) (pairFace
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ s)
    (hE₁ : ∀ r (i : Fin (levelLens j ⦋1⦌ ⦋1⦌ ⦋1⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)),
        IsFaceVertex j (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3)) r i v →
        D₁.lo r i p₁ = E.lo r v p ∧ D₁.hi r i p₁ = E.hi r v p)
    (hq₁ : ∀ z, q₁ (z, p₁) = q (z, p)) (hB₁ : B₁ p₁ = B p)
    (htag₁ : ∀ u, tag₁ (u, p₁) = tag (u, p))
    (hE₂ : ∀ r (i : Fin (levelLens j ⦋1⦌ ⦋2⦌ ⦋0⦌ r + 1))
      (v : Fin ((cubePairIndex (j + 1) r).len + 1)),
        IsFaceVertex j (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) r i v →
        D₂.lo r i p₂ = E.lo r v p ∧ D₂.hi r i p₂ = E.hi r v p)
    (hq₂ : ∀ z, q₂ (z, p₂) = q (z, p)) (hB₂ : B₂ p₂ = B p)
    (htag₂ : ∀ u, tag₂ (u, p₂) = tag (u, p)) :
    IsCounitSquare (isSegalSpace_cells_row (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_edge_model hC) (1 : ℕ))
      (imageAt (Exchange.sliceIso (lastThree j ⋙ Local.model C)).hom
        (SSet.yonedaEquiv (parameterPoint p₁ ≫ planarValue f h₁ hQ₁)))
      (mapPoint (Exchange.sliceIso (lastThree j ⋙ Local.model C)).hom
        (SSet.yonedaEquiv (parameterPoint p₂ ≫ planarValue f h₂ hQ₂))) := by
  change IsCounitSquare _ _ _ (imageAt (Exchange.sliceIso (lastThree j ⋙ Local.model C)).hom
    (SSet.yonedaEquiv (parameterPoint p₂ ≫ planarValue f h₂ hQ₂)))
  rw [h.sliceIso_planarValue_eq_cellValue tag htag hB Rd ht _ _ hbox hQ₁ p₁ f hE₁ hq₁ hB₁ htag₁,
    h.sliceIso_planarValue_eq_cellValue tag htag hB Rd ht _ _ htop hQ₂ p₂ f hE₂ hq₂ hB₂ htag₂]
  exact isCounitSquare_precomp_toEdge _ f
    (isCounitSquare_of_π₀_eq_shiftedMirror V hc hV Rd₀ t₀ hC hA f hle _ e hbox htop)

end Counit

end CobordismGeneral.Values
