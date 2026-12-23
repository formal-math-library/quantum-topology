/-
Composites of paths of edges over an object from composites of their cells.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainCells
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PinnedFibre

/-!
# Composites of paths of edges over an object

Two paths which meet have a composite. So paths of edges over an object whose cells compose
compose up to homotopy relative to their ends.

## Main results

* `FusionFieldTheory.exists_isComposite_pathArrow`: composites of paths.
* `FusionFieldTheory.Codiagonal.isComposite_pathArrow_edgesOver`: paths with composite cells.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart CobordismLow
open FusionFieldTheory.Boundary (IsPathCell exists_isPathCell)

noncomputable section

namespace FusionFieldTheory

/-- Two paths which meet have a composite path. -/
theorem exists_isComposite_pathArrow {K : SSet.{0}} [SSet.KanComplex K] {x y z : K _⦋0⦌}
    (P Q : Δ[1] ⟶ K) (hP₀ : intervalVertex 0 ≫ P = SSet.const x)
    (hP₁ : intervalVertex 1 ≫ P = SSet.const y) (hQ₀ : intervalVertex 0 ≫ Q = SSet.const y)
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const z) :
    ∃ R : Δ[1] ⟶ K, intervalVertex 0 ≫ R = SSet.const x ∧ intervalVertex 1 ≫ R = SSet.const z ∧
      HoArrow.IsComposite (pathArrow P) (pathArrow Q) (pathArrow R) := by
  let hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const K
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow P) (p := ⟨x⟩) (q := ⟨y⟩)
    ((congrArg SSet.yonedaEquiv hP₀).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv hP₁).trans (SSet.yonedaEquiv_const _))
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow Q) (p := ⟨y⟩) (q := ⟨z⟩)
    ((congrArg SSet.yonedaEquiv hQ₀).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv hQ₁).trans (SSet.yonedaEquiv_const _))
  obtain ⟨R, hR₀, hR₁, hR⟩ := exists_pathArrow_eq (HoPoint.arrow (u ≫ v))
  refine ⟨R, hR₀, hR₁, ?_⟩
  rw [hR, ← hu, ← hv]
  exact (HoPoint.isComposite_arrow_iff u v _).2 rfl

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {z : ((cellsAt C rowLevels).obj pointLevel) _⦋0⦌}
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}

variable {hC : IsSymmetricMonoidalComplete C} {a b : LabelBicat hC ((1 : ℕ) : SegalGamma)}
  {f g h : a ⟶ b} {p q r : (edgesOver C z e) _⦋0⦌}

/-- **Paths with composite cells compose.** -/
theorem isComposite_pathArrow_edgesOver (hp : (edgePins C z e).app (op ⦋0⦌) p = f.edge)
    (hr : (edgePins C z e).app (op ⦋0⦌) r = h.edge) {η : f ⟶ g} {θ : g ⟶ h} {ω : f ⟶ h}
    {P Q R : Δ[1] ⟶ edgesOver C z e} (hP₀ : intervalVertex 0 ≫ P = SSet.const p)
    (hP₁ : intervalVertex 1 ≫ P = SSet.const q) (hQ₀ : intervalVertex 0 ≫ Q = SSet.const q)
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const r) (hR₀ : intervalVertex 0 ≫ R = SSet.const p)
    (hR₁ : intervalVertex 1 ≫ R = SSet.const r) (hP : IsPathCell η (P ≫ edgePins C z e))
    (hQ : IsPathCell θ (Q ≫ edgePins C z e)) (hR : IsPathCell ω (R ≫ edgePins C z e))
    (hη : η ≫ θ = ω) : HoArrow.IsComposite (pathArrow P) (pathArrow Q) (pathArrow R) := by
  have : SSet.KanComplex (((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  have := (isComponentInclusion_edgePins C z e).kanComplex
  obtain ⟨R', h₀, h₁, hc⟩ := exists_isComposite_pathArrow P Q hP₀ hP₁ hQ₀ hQ₁
  have hend : ∀ (i : Fin 2) (x : (edgesOver C z e) _⦋0⦌), intervalVertex i ≫ R' = SSet.const x →
      pathEnd (R' ≫ edgePins C z e) i = (edgePins C z e).app (op ⦋0⦌) x := fun i x hx ↦ by
    rw [pathEnd, ← Category.assoc, hx, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨ω', -, hω⟩ := exists_isPathCell (hC := hC) (f := f) (f' := h) (R' ≫ edgePins C z e)
    ((hend 0 p h₀).trans hp) ((hend 1 r h₁).trans hr)
  obtain rfl : ω' = ω := (comp_eq_of_isComposite_edgePins hc hP hQ hω).symm.trans hη
  rwa [pathArrow_eq_of_isPathCell_edgePins (h₀.trans hR₀.symm) (h₁.trans hR₁.symm) hω hR] at hc

end Codiagonal

end FusionFieldTheory
