/-
Cylinders of C[k] have the values of the product below internal degree k.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Fission
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FiltrationValues
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.FissionStep

/-!
# The Y-filtration of homology cylinders and the values

A surgery of degree `k` splits into `k` Y-graphs whose proper subfamilies change nothing, so it
moves a class in the `k`-th step of the Y-filtration; hence the cylinders of `C[k]` have the
values of the product below internal degree `k`.

## Main results

* `FiniteTypeFoundations.Cobordism.IsYkSurgery.single_sub_single_mem_yFiltration`
* `FiniteTypeFoundations.CylinderLie.sub_mem_iFilter_of_calculus`
-/

noncomputable section

namespace FiniteTypeFoundations

/-- **A surgery of degree `k` moves a class in step `k`** of the Y-filtration. -/
theorem Cobordism.IsYkSurgery.single_sub_single_mem_yFiltration {g f k : ℕ}
    {M₀ : LagrangianClass g f} (a b : yGraphClass M₀) {M N : Cobordism g f}
    (hM : Quot.mk _ M = a.1.1) (hN : Quot.mk _ N = b.1.1) (h : M.IsYkSurgery k N) :
    Finsupp.single b 1 - Finsupp.single a 1 ∈ yFiltration M₀ k := by
  obtain ⟨P, G, U, κ, hG, hd, hall, hproper⟩ := h.exists_fission
  exact single_sub_single_mem_yFiltration_of_pieces hM hN P G U κ hG hd hall hproper

namespace CylinderLie

/-- **Cylinders of `C[k]` have the values of the product below internal degree `k`.** -/
theorem sub_mem_iFilter_of_calculus {g : ℕ} {E₀ Y₀ : LagrangianClass 3 0} (hL : LinkingCalculus)
    (hfac : SurgeriesFactor E₀ Y₀)
    {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    (k : ℕ+) (x : Cylinder g) (u v : TsA ℚ g g) (hx : YEquivalent k x 1)
    (hu : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u)
    (hv : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (1 : Cylinder g).1 v) :
    u.1 - v.1 ∈ JacobiSeries.iFilter ℚ _ k :=
  sub_mem_iFilter_of_step hL hfac hex huniq hid hcomp hlin
    (fun a b _ _ hM hN h => h.single_sub_single_mem_yFiltration a b hM hN) hx hu hv

end CylinderLie

end FiniteTypeFoundations

end
