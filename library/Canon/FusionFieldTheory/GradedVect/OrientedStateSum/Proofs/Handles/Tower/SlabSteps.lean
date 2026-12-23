/-
The morphism of a step whose slab holds its critical points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab

/-!
# A step as a whiskered transformation

When all critical points of the height in the band of a step lie in the slab round a hole, the
step of the chain is the long face of a vertex with two regular outer parts, so its morphism is
read as a transformation of the slab whiskered by them; this is the twin of a reversed step.

## Main results

* `FusionFieldTheory.Handles.Tower.slab_conditions`: the conditions on a step.
* `FusionFieldTheory.Handles.Tower.exists_slabStepSquare`: **a step, whiskered.**
-/

open Bundle Module Set CategoryTheory CategoryTheory.Bicategory Opposite Simplicial HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace Surface.StandardModel TensorCat MonoidalCategory
  CartesianMonoidalCategory
open scoped ContDiff Topology Gradient CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- **The conditions on a step.** Between the levels of a step whose slab holds all the critical
points of its band, the height fulfils the conditions under which the value of the step is a
whiskered transformation of the slab. -/
theorem slab_conditions {g : ℕ} {lam : Fin g → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {c : Fin (g + 1) → ℝ} (hc : Monotone c) (hlast : c (Fin.last g) = 0) {η r : ℝ} (hrη : r ≤ η)
    (hslice : ∀ (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)), |(|q 0 - centre g j|) - halfWidth g| ≤
        η → height g lam q ∈ Icc (c 0 - η) η →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) (i k : Fin g)
    (hout : ∀ q, height g lam q ∈ Icc (c k.castSucc - η) (c k.succ + η) →
      halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0) :
    IsCompact {q | height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r)} ∧
      (∀ q, height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r) → |q 0| < 2 ∧ |q 1| < 2) ∧
      (∀ q, height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r) →
        |q 0 - (centre g i - halfWidth g)| ≤ r ∨ |q 0 - (centre g i + halfWidth g)| ≤ r →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      ∀ q, height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r) →
        q 0 ≤ centre g i - halfWidth g + r ∨ centre g i + halfWidth g - r ≤ q 0 →
        fderiv ℝ (height g lam) q ≠ 0 := by
  obtain ⟨hK, hreg, hends, hout'⟩ :=
    reversedSlab_conditions hlam hc hlast hrη hslice hregion i k hout
  have hneg : ∀ q, height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r) ↔
      -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r) := fun q => by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨?_, fun q hq => hreg q ((hneg q).1 hq), fun q hq hx => ?_, fun q hq hx => ?_⟩
  · simp only [hneg]
    exact hK
  · simpa using hends q ((hneg q).1 hq) hx
  · simpa [fderiv_fun_neg] using hout' q ((hneg q).1 hq) hx

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {K : Type} [Field K] [PerfectField K] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A.obj (0 : ℕ)).Obj} (P : TCPresentation K A) (hP : P.IsStrictAtUnit e₀)

/-- **A step, whiskered.** When all critical points of the band of the step lie in the
slab round the hole, the morphism of the step in the chain is, read in the bimodule
functors of vector spaces, a transformation whiskered by two outer parts. -/
theorem exists_slabStepSquare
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
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < height g lam q ∧
      height g lam q < ts (Fin.last (g + 1)) + r}, OrthonormalFrameB 3 E))
    {t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr)
    (htG : t.1.2 0 = heightGraph (height g lam) e)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
    {x : Fin (g + 2) →
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    {a : ∀ j l, j ≤ l → (hoCat.mk (x j) ⟶ hoCat.mk (x l))}
    (ha : ∀ j l (hjl : j ≤ l), ∃ hs ht, a j l hjl =
      loopedHom (chainFace (SimplexCategory.mkOfLe j l hjl) t) (h.map_loopIndexMap _) hs ht)
    (hk : k.castSucc.succ ≤ k.succ.succ) :
    ∃ (Q₁ Q₂ : FinBimodCat K (FinTensorCat.vect K) (FinTensorCat.vect K))
      (f₁ : FinBimodCat.regular (FinTensorCat.vect K) ⟶ Q₁) (d d' : Q₁ ⟶ Q₂)
      (f₂ : Q₂ ⟶ FinBimodCat.regular (FinTensorCat.vect K)) (θ : d ⟶ d')
      (u : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk (x k.castSucc.succ))) ≅ f₁ ≫ d ≫ f₂)
      (u' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk (x k.succ.succ))) ≅ f₁ ≫ d' ≫ f₂),
      L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map (a _ _ hk)) ≫ u'.hom =
        u.hom ≫ f₁ ◁ θ ▷ f₂ := by
  have hks : Monotone ![ts k.castSucc.succ, ts k.succ.succ] := by
    refine Fin.monotone_iff_le_succ.2 fun j => ?_
    fin_cases j
    exact hts (Fin.succ_le_succ_iff.2 k.castSucc_le_succ)
  obtain ⟨e', s, hsI, hsG, -, -, hface⟩ := exists_stepVertex hlam hlast hreg hslice
    hregion hts hr hrη hr1 hsucc e htI htG k i (monotone_slabValues i) hks
  obtain ⟨hK, hreg', hends, hout'⟩ :=
    slab_conditions hlam hc hlast hrη hslice hregion i k hout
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
          (hoCat.mk (x k.castSucc.succ))) ≅ f₁ ≫ d ≫ f₂)
        (u' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
          (hoCat.mk (x k.succ.succ))) ≅ f₁ ≫ d' ≫ f₂),
        L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map (loopedHom p hu hs ht)) ≫ u'.hom =
          u.hom ≫ f₁ ◁ θ ▷ f₂ from key _ hface.symm _ hs ht
  rintro _ rfl hu hs ht
  exact exists_stepSquare P hP L hL α (T := height g lam) (contDiff_height hlam)
    hr hr1 hks hK hreg' hends hout' (monotone_slabValues i) e' hsI hsG hu hs ht

end FusionFieldTheory.Handles.Tower
