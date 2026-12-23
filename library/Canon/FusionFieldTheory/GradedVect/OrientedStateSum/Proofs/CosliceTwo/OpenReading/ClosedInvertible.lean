/-
The moves of the first sides in the closed cells are invertible.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares

/-!
# Invertible cells of the closed cells

An arrow of a homotopy fibre product of complete Segal spaces whose two parts are invertible is
invertible.  The rows of the closed cells are such products, so a cell of the first side of a
square, whose part with one step in the first direction moves with the grid, is invertible, and
with it every move of the edge between two vertices of an open surface.

## Main results

* `HigherCat.isInvertible_hoPullbackFunctor`: **invertibility of a pair.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isIso_moveSide`: **moves of first sides.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels IsBelow)

noncomputable section

namespace HigherCat

universe u

variable {A C D : SimplicialObject SSet.{u}}

/-- The path of a family of points of a homotopy fibre product of spaces of arrows lies among
the invertible arrows when its two ends do. -/
theorem exists_invSpace_path {K X Y : SSet.{u}} {f : X ⟶ C _⦋1⦌} {g : Y ⟶ C _⦋1⦌}
    (c : K ⟶ hoPullback f g)
    (h₀ : ∀ k, IsInvertible C ((c ≫ hoPullback.fst f g ≫ f).app (op ⦋0⦌) k))
    (h₁ : ∀ k, IsInvertible C ((c ≫ hoPullback.snd f g ≫ g).app (op ⦋0⦌) k)) :
    ∃ p : K ⟶ pathSpace (invSpace C : SSet.{u}),
      p ≫ (ihom Δ[1]).map (invSpace C).ι = c ≫ hoPullback.path f g :=
  exists_comp_map_invSpace_ι_eq (X := C) _ fun i k ↦ by
    fin_cases i
    · rw [hoPullback.condition₀] at h₀
      exact h₀ k
    · rw [hoPullback.condition₁] at h₁
      exact h₁ k

/-- In a homotopy fibre product of complete Segal spaces an arrow with invertible parts is
invertible. -/
theorem isInvertible_hoPullbackFunctor (f : A ⟶ C) (g : D ⟶ C) (hA : IsCompleteSegalSpace A)
    (hC : IsCompleteSegalSpace C) (hD : IsCompleteSegalSpace D)
    (q : ((hoPullbackFunctor f g) _⦋1⦌) _⦋0⦌)
    (h₀ : IsInvertible A ((hoPullback.fst (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))).app (op ⦋0⦌) q))
    (h₁ : IsInvertible D ((hoPullback.snd (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))).app (op ⦋0⦌) q)) :
    IsInvertible (hoPullbackFunctor f g) q := by
  obtain ⟨φA, hφA, wA⟩ := hA.exists_comp_ι
  obtain ⟨φC, hφC, wC⟩ := hC.exists_comp_ι
  obtain ⟨φD, hφD, wD⟩ := hD.exists_comp_ι
  have := hA.1.1 0; have := hC.1.1 0; have := hD.1.1 0
  have := kanComplex_invSpace hA.1.1
  have := kanComplex_invSpace hC.1.1
  have := kanComplex_invSpace hD.1.1
  let f₁ := SSet.Subcomplex.lift ((invSpace A).ι ≫ f.app (op ⦋1⦌))
    (range_le_invSpace _ fun t ↦ (isInvertible_of_mem_invSpace t.2).map f)
  let g₁ := SSet.Subcomplex.lift ((invSpace D).ι ≫ g.app (op ⦋1⦌))
    (range_le_invSpace _ fun t ↦ (isInvertible_of_mem_invSpace t.2).map g)
  have hf : f₁ ≫ (invSpace C).ι = (invSpace A).ι ≫ f.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hg : g₁ ≫ (invSpace C).ι = (invSpace D).ι ≫ g.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hθ : ∀ {X : SimplicialObject SSet.{u}} (k : X ⟶ C)
      {φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u})}
      {k₁ : (invSpace X : SSet.{u}) ⟶ (invSpace C : SSet.{u})},
      φ ≫ (invSpace X).ι = X.σ 0 → k₁ ≫ (invSpace C).ι = (invSpace X).ι ≫ k.app (op ⦋1⦌) →
        k.app (op ⦋0⦌) ≫ φC = φ ≫ k₁ := fun k _ _ hφ hk ↦ by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, hφC, hk,
      reassoc_of% hφ]
    exact (k.naturality (SimplexCategory.σ 0).op).symm
  have wθ : IsWeakEquivalence (hoPullback.map φA φD φC (hθ f hφA hf) (hθ g hφD hg)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence wA wD wC _ _
  let c : Δ[0] ⟶ hoPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)) := SSet.const q
  have hv : ∀ {Y : SSet.{u}} (π : hoPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)) ⟶ Y)
      (t : (Δ[0] : SSet.{u}) _⦋0⦌), (c ≫ π).app (op ⦋0⦌) t = π.app (op ⦋0⦌) q :=
    fun π t ↦ congrArg (π.app (op ⦋0⦌)) (const_app_vertex q t)
  have hc : ∀ {X : SimplicialObject SSet.{u}} (π : hoPullback (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌)) ⟶
      X _⦋1⦌), IsInvertible X (π.app (op ⦋0⦌) q) →
      SSet.Subcomplex.range (c ≫ π) ≤ invSpace X := fun π hπ ↦
    range_le_invSpace _ fun t ↦ by
      rwa [hv]
  let a := SSet.Subcomplex.lift _ (hc (hoPullback.fst _ _) h₀)
  let b := SSet.Subcomplex.lift _ (hc (hoPullback.snd _ _) h₁)
  obtain ⟨p, hp⟩ := exists_invSpace_path c
    (fun t ↦ by rw [hv]; exact h₀.map f) (fun t ↦ by rw [hv]; exact h₁.map g)
  have ha : a ≫ (invSpace A).ι = c ≫ hoPullback.fst _ _ := SSet.Subcomplex.lift_ι _ _
  have hb : b ≫ (invSpace D).ι = c ≫ hoPullback.snd _ _ := SSet.Subcomplex.lift_ι _ _
  let r := hoPullback.mk a b p (f := f₁) (g := g₁)
    (by
      rw [← cancel_mono (invSpace C).ι, Category.assoc, hf, reassoc_of% ha, Category.assoc,
        ← pathSpace.map_ev, reassoc_of% hp, hoPullback.condition₀])
    (by
      rw [← cancel_mono (invSpace C).ι, Category.assoc, hg, reassoc_of% hb, Category.assoc,
        ← pathSpace.map_ev, reassoc_of% hp, hoPullback.condition₁])
  have hr : r ≫ hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf hg = c :=
    hoPullback.hom_ext (by simp [r, ha]) (by simp [r, hb]) (by simp [r, hp])
  let t₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨w, hw⟩ := wθ.bijective_mapπ₀.2 (SSet.π₀.mk (r.app (op ⦋0⦌) t₀))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  have h := congrArg
    (SSet.mapπ₀ (hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf hg)) hw
  have hq := (congrArg (fun k ↦ k.app (op ⦋0⦌) t₀) hr).trans (const_app_vertex q t₀)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  replace h := h.trans (congrArg SSet.π₀.mk hq)
  have sW := isSegalSpace_hoPullbackFunctor f g hA.1 hC.1 hD.1
  refine (isInvertible_congr_of_π₀_mk_eq sW.1 h).1 ?_
  have e := congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) w)
    ((hoPullback.map_comp φA φD φC (hθ f hφA hf) (hθ g hφD hg) _ _ _ hf hg).trans
      (hoPullback.map_congr _ _ hφA hφD hφC :
        _ = SimplicialObject.σ (hoPullbackFunctor f g) 0))
  simp only [NatTrans.comp_app] at e
  exact (congrArg (IsInvertible (hoPullbackFunctor f g)) e).mpr
    (isInvertible_degenerate (hoPullbackFunctor f g) w)

end HigherCat

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)

include hZ

/-- The rows of the cells with fixed steps in the first direction are complete. -/
theorem isCompleteSegalSpace_row_stepCells (n s : SimplexCategory) :
    IsCompleteSegalSpace ((rowLine s).op ⋙ stepCells Z m n) := by
  have e : rowLine s ⋙ stepPlace n ≅ sliceFunctor 2 ((stepPlace n).obj (pairIndex ⦋0⦌ s)) :=
    NatIso.ofComponents (fun a ↦ Pi.isoMk fun j ↦ match j with
      | 0 => Iso.refl _
      | 1 => Iso.refl _
      | 2 => Iso.refl _) fun u ↦ by funext j; fin_cases j <;> rfl
  exact (Bridge.isCompleteSegalSpace_of_canon ((hZ.isComplete m).isComplete 2
    ((stepPlace n).obj (pairIndex ⦋0⦌ s)) fun j hj ↦ absurd hj (by revert j; decide))).of_iso
    (Functor.isoWhiskerRight (NatIso.op e) _)

variable {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The step along the grid which fixes the first column. -/
abbrev sideStep : op (pairIndex ⦋0⦌ ⦋1⦌) ⟶ op (pairIndex ⦋1⦌ ⦋1⦌) :=
  (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)).op

omit hZ in
instance isIso_sideStep : IsIso (colLevels.map sideStep.unop) :=
  (isIso_pi_iff _).2 fun j ↦ by fin_cases j <;> exact inferInstanceAs (IsIso (𝟙 _))

/-- An arrow of a row of the closed cells is invertible when its cell moves along the grid. -/
theorem isInvertible_closedRow {z : ((closedSteps (Z := Z) m o).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    (h : ∃ w, SSet.π₀.mk (((hoPullbackFunctor.fst (stepEnds Z m)
        (pointMapOf _ (endsPoint m o))).app (op (pairIndex ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((stepCells Z m ⦋1⦌).map sideStep).app (op ⦋0⦌) w)) :
    IsInvertible ((stepSpace (closedSteps m o)).obj (op ⦋1⦌)) z := by
  let L := (rowLine ⦋1⦌).op
  have hk : SSet.KanComplex (𝟙_ SSet.{0}) :=
    isInjectivelyFibrant_tensorUnit.kanComplex_obj (op (zeroIndex 2))
  have hP : IsCompleteSegalSpace (L ⋙ 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})) :=
    ((isCompleteSegalSpace_const_iff (𝟙_ SSet.{0})).2 hk).of_iso (Iso.refl _)
  refine isInvertible_hoPullbackFunctor (Functor.whiskerLeft L (stepEnds Z m))
    (Functor.whiskerLeft L (pointMapOf _ (endsPoint m o)))
    (isCompleteSegalSpace_row_stepCells hZ ⦋1⦌ ⦋1⦌)
    ((isCompleteSegalSpace_tensor (isCompleteSegalSpace_row_stepCells hZ ⦋0⦌ ⦋1⦌)
      (isCompleteSegalSpace_row_stepCells hZ ⦋0⦌ ⦋1⦌)).of_iso (Iso.refl _)) hP z ?_ ?_
  · obtain ⟨w, hw⟩ := h
    refine (isInvertible_congr_of_π₀_mk_eq
      (isCompleteSegalSpace_row_stepCells hZ ⦋1⦌ ⦋1⦌).1.1 ?_).2 (isInvertible_degenerate _ w)
    exact hw
  · exact isInvertible_const _ _

namespace SquareValues

variable (V : SquareValues F (closedSteps (Z := Z) m o)) (hV : MovesAtStart V)
  {n : SimplexCategory} (D : RectangleData F n)
  (hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) m o))))

include hV

/-- **A cell at the first side of a square is invertible.** -/
theorem isIso_rowCell_start {f₀ f₁ : ⦋0⦌ ⟶ n} (f g : ⦋1⦌ ⟶ n) (h : IsBelow f g)
    (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀) (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁)
    (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g) :
    IsIso (V.rowCell D hW (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) f g h e₀ e₁ h₀ h₁) := by
  obtain ⟨hrows, hcols⟩ := isSegalSpace_stepSpace_closedSteps m o hZ
  refine isIso_of_isIso_image hrows hcols (e := V.rowPoint D _ f₀ g h₀)
    (e' := V.rowPoint D _ f₁ g h₁) _ ?_
  rw [pinnedImage]
  refine (congrArg (fun t ↦ HoArrow.IsIso (HoArrow.map _ t)) (HoPoint.arrow_edgeHom _ _ _)).mpr ?_
  rw [HoArrow.map_ofEdge]
  refine (HoArrow.isIso_ofEdge_iff _).2 ?_
  refine (congrArg (IsInvertible ((stepSpace (closedSteps m o)).obj (op ⦋1⦌)))
    (pinnedι_pinPoint (V.vertexPaths D (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) f g h))).mpr ?_
  exact isInvertible_closedRow hZ (hV _ (D.point f g h))

variable {N : ℕ} (D' : RectangleData F ⦋N⦌)

/-- **The moves of the edge between two vertices are invertible.** -/
theorem isIso_moveSide (f f' i j : Fin (N + 1)) (hf : f ≤ f') (hij : i ≤ j) (hj : j ≤ f) :
    IsIso (V.moveSide (hW := hW) D' f f' i j hf hij hj) :=
  V.isIso_rowCell_start hZ hV D' hW _ _ _ _ _ _ _

end SquareValues

end FusionFieldTheory.CosliceTwo
