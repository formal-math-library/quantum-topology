/-
The vector of a cut sphere at a reading of its point, its middle circle and its end.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CyclicHalf
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereNonzero

/-!
# The vector of a sphere read at its cut

A surface of length two over a closed surface is read at the point, the middle circle and the end.
If the value of the closed surface is the unit, the composite of the readings of the two sides is
the identity.  So the vector is not zero when the sides have only scalar transformations, cells
which span those of the circle move the first half only on its side or the first half is
invertible, and neither half is null.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_ne_zero_of_reading`: **the vector of a
  sphere read at its cut.**
* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_ne_zero_of_isIso`: the same with an
  invertible first half in place of cells of the middle circle.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Handles (IsNullHom HomReading)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {k : Type} [Field k] [PerfectField k] {n : ℕ} {D : NUpleSimplicialSpace.{0} (n + 1)}
  (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
  {R : (V.pointObj (hW := hW) p ⟶ V.pointEnd p) ⥤ (regular (vect k) ⟶ regular (vect k))}
  [R.IsEquivalence]
  {E : (V.pointObj (hW := hW) p ⟶ V.pointObj p) ⥤ (regular (vect k) ⟶ regular (vect k))}
  (ν : postcomp (V.pointObj (hW := hW) p) (V.pointCircle p) ⋙ R ⟶ E) [IsIso ν]
  (u : 𝟙 (regular (vect k)) ⟶ R.obj (V.pointCircle (hW := hW) p)) [IsIso u]
  {W : SSet.{0}} {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  (f : W ⟶ D.obj (op (zeroIndex (n + 1))))
  (θ : ∀ c, E.obj (V.closedSide (hW := hW) hj c) ⟶ Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
  (c : W _⦋0⦌) [IsIso (θ c)]

omit [PerfectField k] in
/-- The vector of a sphere read at its cut is not zero when the readings of the halves, with the
composite of the sides read as the identity, paste to a cell which is not null. -/
theorem closedVector_ne_zero_of_pasting (φ : ((surfaces Z m z).obj (op ⦋2⦌)) _⦋0⦌)
    (hφ : ((surfaces Z m z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ =
      j.app (op ⦋0⦌) c)
    (hmove : IsIso (V.moveSide (hW := hW) (surfaceData φ) 1 2 0 1 (by decide) (by decide) le_rfl))
    (hobj : Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))))
    {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
    (P : HomReading ![V.pointObj (hW := hW) p, V.circleObj (surfaceData φ) 1, V.pointEnd p]
      ![regular (vect k), Q, regular (vect k)])
    [(P.hom 0 2).IsEquivalence] [(P.hom 1 2).IsEquivalence]
    (u₀ : (P.hom 0 2).obj (V.pointCircle p) ≅ 𝟙 (regular (vect k)))
    (ha : V.circleObj (hW := hW) (surfaceData φ) 0 = V.pointObj p)
    (he : V.circleObj (hW := hW) (surfaceData φ) 2 = V.pointObj p)
    (ho : V.lastObj (hW := hW) (surfaceData φ) = V.pointEnd p)
    (hi : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
    (hl : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
    (b : V.circleObj (hW := hW) (surfaceData φ) 1 ⟶ V.pointEnd p)
    (hb : b.edge = (V.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge)
    (hpaste : Nonempty
        ((P.hom 0 1).obj (V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) ≫
          (P.hom 1 0).obj (V.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he) ≅
            𝟙 (regular (vect k))) →
      ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb ≫
        V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl ◁
          V.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl)) :
    V.closedVector Λ ν u hj f θ c ≠ 0 := by
  have : HasZeroObject (regular (vect k) ⟶ regular (vect k)) := Handles.hasZeroObject_hom (𝟙 _)
  refine V.closedVector_ne_zero Λ ν u hj f θ c fun h => ?_
  obtain ⟨ha', he', ho', hi', hl', τ, fb, hfb, hτ⟩ := V.exists_closedHom_triangle hj c φ hφ hmove
  obtain rfl : fb = b := MarkedArr.ext' (hfb.trans hb.symm)
  let s := V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl
  let t := V.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he
  -- the value of the closed surface is the unit
  obtain ⟨i⟩ := hobj
  let j₀ : V.closedSide (hW := hW) hj c ≫ V.pointCircle p ≅ V.pointCircle p :=
    R.preimageIso ((asIso ν).app (V.closedSide hj c) ≪≫ asIso (θ c) ≪≫ i ≪≫ asIso u)
  have hpq : Nonempty ((P.hom 0 1).obj s ≫ (P.hom 1 0).obj t ≅ 𝟙 (regular (vect k))) := by
    let j₁ : (P.hom 0 2).obj (s ≫ t ≫ V.pointCircle p) ≅ 𝟙 (regular (vect k)) :=
      (P.hom 0 2).mapIso (τ.symm ≪≫ j₀) ≪≫ u₀
    exact ⟨whiskerLeftIso _ ((ρ_ ((P.hom 1 0).obj t)).symm ≪≫ whiskerLeftIso _ u₀.symm ≪≫
      P.compIso (i := 1) (j := 0) (l := 2) t (V.pointCircle p)) ≪≫
      P.compIso (i := 0) (j := 1) (l := 2) s (t ≫ V.pointCircle p) ≪≫ j₁⟩
  exact hpaste hpq (hτ ▸ h.comp τ.hom)

/-- **The vector of a sphere read at its cut.** -/
theorem closedVector_ne_zero_of_reading (φ : ((surfaces Z m z).obj (op ⦋2⦌)) _⦋0⦌)
    (hφ : ((surfaces Z m z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ =
      j.app (op ⦋0⦌) c)
    (hmove : IsIso (V.moveSide (hW := hW) (surfaceData φ) 1 2 0 1 (by decide) (by decide) le_rfl))
    (hobj : Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))))
    {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
    (P : HomReading ![V.pointObj (hW := hW) p, V.circleObj (surfaceData φ) 1, V.pointEnd p]
      ![regular (vect k), Q, regular (vect k)])
    [(P.hom 0 2).IsEquivalence] [(P.hom 1 2).IsEquivalence]
    (u₀ : (P.hom 0 2).obj (V.pointCircle p) ≅ 𝟙 (regular (vect k)))
    (ha : V.circleObj (hW := hW) (surfaceData φ) 0 = V.pointObj p)
    (he : V.circleObj (hW := hW) (surfaceData φ) 2 = V.pointObj p)
    (ho : V.lastObj (hW := hW) (surfaceData φ) = V.pointEnd p)
    (hi : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
    (hl : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
    (b : V.circleObj (hW := hW) (surfaceData φ) 1 ⟶ V.pointEnd p)
    (hb : b.edge = (V.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge)
    (hend : ∀ s : (P.hom 0 1).obj (V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) ⟶ _,
      ∃ a : k, s = a • 𝟙 _)
    (hend' : ∀ s : (P.hom 1 0).obj (V.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he) ⟶ _,
      ∃ a : k, s = a • 𝟙 _)
    {J : Type*} [Fintype J] (A : J → (b ⟶ b))
    (hspan : ∀ ψ : (P.hom 1 2).obj b ⟶ (P.hom 1 2).obj b,
      ∃ a : J → k, ψ = ∑ g, a g • (P.hom 1 2).map (A g))
    (hmoved : ∀ g, ∃ σ : V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl ⟶
        V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl,
      V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb ≫
          V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl ◁ A g =
        V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb ≫ σ ▷ b)
    (hδ : ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb))
    (hγ : ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl)) :
    V.closedVector Λ ν u hj f θ c ≠ 0 :=
  V.closedVector_ne_zero_of_pasting Λ ν u hj f θ c φ hφ hmove hobj P u₀ ha he ho hi hl b hb
    fun hpq => Handles.not_isNullHom_pasting P u₀ u₀ hend hend' hpq A hspan hmoved hδ hγ

/-- **The vector of a sphere read at its cut**, when the cell of the first half is invertible, as
it is where the first vertex stays still (`isIso_surfaceHomAt_of_still`). -/
theorem closedVector_ne_zero_of_isIso (φ : ((surfaces Z m z).obj (op ⦋2⦌)) _⦋0⦌)
    (hφ : ((surfaces Z m z).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ =
      j.app (op ⦋0⦌) c)
    (hmove : IsIso (V.moveSide (hW := hW) (surfaceData φ) 1 2 0 1 (by decide) (by decide) le_rfl))
    (hobj : Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))))
    {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
    (P : HomReading ![V.pointObj (hW := hW) p, V.circleObj (surfaceData φ) 1, V.pointEnd p]
      ![regular (vect k), Q, regular (vect k)])
    [(P.hom 0 2).IsEquivalence] [(P.hom 1 2).IsEquivalence]
    (u₀ : (P.hom 0 2).obj (V.pointCircle p) ≅ 𝟙 (regular (vect k)))
    (ha : V.circleObj (hW := hW) (surfaceData φ) 0 = V.pointObj p)
    (he : V.circleObj (hW := hW) (surfaceData φ) 2 = V.pointObj p)
    (ho : V.lastObj (hW := hW) (surfaceData φ) = V.pointEnd p)
    (hi : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
    (hl : (V.pointCircle (hW := hW) p).edge =
      (V.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
    (b : V.circleObj (hW := hW) (surfaceData φ) 1 ⟶ V.pointEnd p)
    (hb : b.edge = (V.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge)
    (hend : ∀ s : (P.hom 0 1).obj (V.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) ⟶ _,
      ∃ a : k, s = a • 𝟙 _)
    (hend' : ∀ s : (P.hom 1 0).obj (V.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he) ⟶ _,
      ∃ a : k, s = a • 𝟙 _)
    (hiso : IsIso (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb))
    (hδ : ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb))
    (hγ : ¬IsNullHom (V.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl)) :
    V.closedVector Λ ν u hj f θ c ≠ 0 :=
  V.closedVector_ne_zero_of_pasting Λ ν u hj f θ c φ hφ hmove hobj P u₀ ha he ho hi hl b hb
    fun hpq => @Handles.not_isNullHom_pasting_of_isIso _ _ _ _ _ _ _ _ P _ _ _ _ u₀ u₀ _ _ _ _ hiso _
      hend hend' hpq hδ hγ

end FusionFieldTheory.CosliceTwo.SquareValues
