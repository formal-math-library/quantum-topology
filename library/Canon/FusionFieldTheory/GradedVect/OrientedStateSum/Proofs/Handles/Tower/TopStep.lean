/-
The morphism of a reversed step whose slab holds its critical points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Reversed
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab

/-!
# A reversed step as a whiskered transformation

When all critical points of the height in the band of a step lie in the slab round a hole, the
step of the reversed chain is the long face of a vertex whose two outer parts are regular.  So,
read in the bimodule functors of vector spaces, the morphism of this step in the chain is a
transformation of the slab whiskered by the two outer parts.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_reversedStepSquare`: **a reversed step, whiskered.**
-/

open Bundle Module Set CategoryTheory CategoryTheory.Bicategory Opposite Simplicial HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace Surface.StandardModel TensorCat MonoidalCategory
  CartesianMonoidalCategory
open scoped ContDiff Topology Gradient CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {K : Type} [Field K] [PerfectField K] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A.obj (0 : ℕ)).Obj} (P : TCPresentation K A) (hP : P.IsStrictAtUnit e₀)

/-- **A reversed step, whiskered.** When all critical points of the band of the step lie in the
slab round the hole, the morphism of the step in the reversed chain is, read in the bimodule
functors of vector spaces, a transformation whiskered by two outer parts. -/
theorem exists_reversedStepSquare
    (L : (FinBimodCat.regular (FinTensorCat.vect K) ⟶ FinBimodCat.regular (FinTensorCat.vect K)) ⥤
      hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A :)))
    [L.IsEquivalence] (hL : L = loopedTarget P hP)
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A)
    {g : ℕ} {lam : Fin g → ℝ} (hlam : ∀ j, 0 ≤ lam j) {c : Fin (g + 1) → ℝ} (hc : Monotone c)
    (hlast : c (Fin.last g) = 0) {η r : ℝ}
    (hreg : ∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hslice : ∀ (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)), |(|q 0 - centre g j|) - halfWidth g| ≤
        η →
      height g lam q ∈ Icc (c 0 - η) η →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) (i k : Fin g)
    (hout : ∀ q, height g lam q ∈ Icc (c k.castSucc - η) (c k.succ + η) →
      halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0)
    {ts : Fin (g + 2) → ℝ} (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1)
    (hsucc : ∀ l, ts l.succ = c l)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - r < -height g lam q ∧
      -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + r}, OrthonormalFrameB 3 E))
    {t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr)
    (htG : t.1.2 0 = heightGraph (fun q => -height g lam q) e)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
    {x : Fin (g + 2) →
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    {a : ∀ j l, j ≤ l → (hoCat.mk (x j) ⟶ hoCat.mk (x l))}
    (ha : ∀ j l (hjl : j ≤ l), ∃ hs ht, a j l hjl =
      loopedHom (chainFace (SimplexCategory.mkOfLe j l hjl) t) (h.map_loopIndexMap _) hs ht)
    (hk : k.succ.succ.rev ≤ k.castSucc.succ.rev) :
    ∃ (Q₁ Q₂ : FinBimodCat K (FinTensorCat.vect K) (FinTensorCat.vect K))
      (f₁ : FinBimodCat.regular (FinTensorCat.vect K) ⟶ Q₁) (d d' : Q₁ ⟶ Q₂)
      (f₂ : Q₂ ⟶ FinBimodCat.regular (FinTensorCat.vect K)) (θ : d ⟶ d')
      (u : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk (x k.succ.succ.rev))) ≅ f₁ ≫ d ≫ f₂)
      (u' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk (x k.castSucc.succ.rev))) ≅ f₁ ≫ d' ≫ f₂),
      L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map (a _ _ hk)) ≫ u'.hom =
        u.hom ≫ f₁ ◁ θ ▷ f₂ := by
  have hks : Monotone ![-ts k.succ.succ, -ts k.castSucc.succ] := by
    refine Fin.monotone_iff_le_succ.2 fun j => ?_
    fin_cases j
    exact neg_le_neg (hts (Fin.succ_le_succ_iff.2 k.castSucc_le_succ))
  obtain ⟨e', s, hsI, hsG, -, -, hface⟩ := exists_reversedStepVertex hlam hlast hreg hslice
    hregion hts hr hrη hr1 hsucc e htI htG k i (monotone_slabValues i) hks
  obtain ⟨hK, hreg', hends, hout'⟩ :=
    reversedSlab_conditions hlam hc hlast hrη hslice hregion i k hout
  rw [← hsucc, ← hsucc] at hK hreg' hends hout'
  obtain ⟨hs, ht, hak⟩ := ha _ _ hk
  rw [hak]
  suffices key : ∀ p (_ : p = (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
      stepFace.op).app (op ⦋0⦌) s)
      (hu : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        bandIndex p) hs ht,
      ∃ (Q₁ Q₂ : FinBimodCat K (FinTensorCat.vect K) (FinTensorCat.vect K))
        (f₁ : FinBimodCat.regular (FinTensorCat.vect K) ⟶ Q₁) (d d' : Q₁ ⟶ Q₂)
        (f₂ : Q₂ ⟶ FinBimodCat.regular (FinTensorCat.vect K)) (θ : d ⟶ d')
        (u : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
          (hoCat.mk (x k.succ.succ.rev))) ≅ f₁ ≫ d ≫ f₂)
        (u' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
          (hoCat.mk (x k.castSucc.succ.rev))) ≅ f₁ ≫ d' ≫ f₂),
        L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map (loopedHom p hu hs ht)) ≫ u'.hom =
          u.hom ≫ f₁ ◁ θ ▷ f₂ from key _ hface.symm _ hs ht
  rintro _ rfl hu hs ht
  exact exists_stepSquare P hP L hL α (T := fun q => -height g lam q) (contDiff_height hlam).neg
    hr hr1 hks hK hreg' hends hout' (monotone_slabValues i) e' hsI hsG hu hs ht

end FusionFieldTheory.Handles.Tower
