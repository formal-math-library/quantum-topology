import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Balanced

/-!
# Traces of the Muller algebra over rings in any universe

The quantum trace of slid links embeds the Muller algebra in the balanced algebra of every
triangulation, with unit multiples of monomials on the edges, over every commutative ring, of any
universe.

The traces factor through the homomorphism that slides the ends of the links off the marked points,
so this is injective as well.

## Main results

* `Canon.MarkedSurface.BoundaryMarked.exists_balancedTrace`;
* `Canon.MarkedSurface.BoundaryMarked.hasBalancedTraces_any`.
-/

noncomputable section

open MulOpposite
open scoped TensorProduct Manifold

namespace Canon.MarkedSurface

open Skein BasedQuantumTorus IdealTriangulation

variable {S : MarkedSurface} {k : Type*} [CommRing k]

/-- The shift map does not depend on how the parameter is written. -/
theorem exists_shiftHom_of_eq (B : ShiftBoxes S) (v : kˣ) {u : kˣ} (hu : v = u) :
    ∃ Ψ : MullerAlgebra S k v →ₐ[k] ReducedStatedSkeinAlgebra S u,
      (Function.Injective Ψ → Function.Injective (B.shiftHom v)) ∧
      ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
        (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
        ∃ z : ℤ, Ψ (MullerAlgebra.mk k v hD.flatLink) = ((v ^ z : kˣ) : k) •
          ReducedStatedSkeinAlgebra.mk S u (B.shiftTangle hD.flatLink h H.toIsLinkHeight) := by
  subst hu
  exact ⟨B.shiftHom v, id, fun D hD h H =>
    ⟨_, (B.shiftHom_mk v _).trans (B.shiftValue_eq_smul_mk_of_order v H)⟩⟩

/-- A triangulated surface with all marked points on the boundary has a trace of its Muller algebra
over every commutative ring, with its values on the edges, and the slide of the ends is
injective. -/
theorem BoundaryMarked.exists_balancedTrace (hb : S.BoundaryMarked) (v : kˣ)
    (T : IdealTriangulation S) :
    (∃ B : ShiftBoxes S, Function.Injective (B.shiftHom v)) ∧
      ∃ μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
        Function.Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
        ∀ i, ∃ c : kˣ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
          op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)) := by
  obtain ⟨B⟩ := exists_shiftBoxes hb
  obtain ⟨Ψ, hΨi, hΨ⟩ := exists_shiftHom_of_eq B v (inv_inv v).symm
  obtain ⟨f, hf⟩ := QuantumTrace.exists_isQuantumTrace (ω := v⁻¹) T
  obtain ⟨f', hf'⟩ := ReducedStatedSkeinAlgebra.exists_comp_quotientMap_eq
    (f := f) fun α hα => hf.apply_badArc_eq_zero hα
  obtain ⟨G, Tp, π, g, htri, hG, hcorner, hsum⟩ := hf
  let incl : (T.gluing.balancedAlgebra v⁻¹)ᵐᵒᵖ →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ :=
    AlgHom.op (T.gluing.balancedAlgebra v⁻¹).val
  let μ := incl.comp (f'.comp Ψ)
  let φ : StatedSkeinAlgebra S.puncturedOrientation (v⁻¹)⁻¹ →ₗ[k]
      T.gluing.ChekhovFockAlgebra v⁻¹ :=
    (opLinearEquiv k).symm.toLinearMap ∘ₗ (incl.comp f).toLinearMap
  let F : StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra v⁻¹ := fun α =>
    φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α)
  have hiso : ∀ α α', α.IsIsotopic α' → F α = F α' := fun α α' h => by
    simp only [F, StatedSkeinAlgebra.mk_eq_of_isIsotopic h]
  have hval : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
      (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
      ∃ c : k, IsUnit c ∧ unop (μ (MullerAlgebra.mk k v hD.flatLink)) = c • F
        (B.shiftTangle hD.flatLink h H.toIsLinkHeight) := fun D hD h H => by
    obtain ⟨z, e⟩ := hΨ D hD h H
    refine ⟨_, Units.isUnit (v ^ z), ?_⟩
    show unop (incl (f' (Ψ (MullerAlgebra.mk k v hD.flatLink)))) = _
    rw [e, map_smul, map_smul, unop_smul, ReducedStatedSkeinAlgebra.mk, ← AlgHom.comp_apply f',
      hf']
    rfl
  have hμ : Function.Injective μ := (MullerAlgebra.injective_of_shiftValue B T G Tp htri hG μ F hiso
    hval fun α β hα hn => hn.hasUnitLead_of_hasCornerValues (g := g) htri hG hcorner
      (fun j γ => exists_value_eq_smul_monomial_endEdge (htri j) (Tp j) (g j) (hcorner j) γ) hα
      (hsum _ β hn.isPreimage)).1
  exact ⟨⟨B, hΨi (.of_comp (f := incl.comp f') hμ)⟩, μ, hμ, fun x => (unop (f' (Ψ x))).2,
    MullerAlgebra.exists_value_of_isEdgeLink B htri hG μ F hiso hval fun α β hp hn hloop j hj τ
        hτ =>
      hn.exists_isUnit_eq_smul_monomial_of_turnsTwice (φ := φ) htri hG hcorner hsum hp hloop hj hτ⟩

/-- A surface with all marked points on the boundary has traces of its Muller algebra over every
commutative ring, with their values on the edges. -/
theorem BoundaryMarked.hasBalancedTraces_any (hb : S.BoundaryMarked) (v : kˣ) :
    HasBalancedTraces S k v :=
  fun T => (hb.exists_balancedTrace v T).2

end Canon.MarkedSurface

end
