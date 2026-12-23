/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopStates
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColour

/-!
# The trace of the algebra of links at parameter one

At parameter one the trace of the algebra of links of a triangulation sends the links of each edge
to the monomial of the shifted edge, with coefficient one, and the coefficient of a diagram of
closed curves with a colouring at an exponent is the number of signs at the spots of the colouring
with that exponent.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_classicalColourTrace`
-/

noncomputable section

open MulOpposite
open scoped TensorProduct Manifold

namespace Canon.MarkedSurface.ShiftBoxes

open Skein TriangleGluing BasedQuantumTorus IdealTriangulation

variable {S : MarkedSurface}

open scoped Classical in
/-- **The trace at parameter one.** An injective trace that sends the links of each edge to the
monomial of the shifted edge and whose coefficients at diagrams of closed curves count the states
of their colourings. -/
theorem exists_classicalColourTrace (B : ShiftBoxes S) (T : IdealTriangulation S) :
    ∃ μ : MullerAlgebra S ℤ 1 →ₐ[ℤ] (T.gluing.ChekhovFockAlgebra (1 : ℤˣ)⁻¹)ᵐᵒᵖ,
      Function.Injective μ ∧
      (∀ i L, T.IsEdgeLink i L → μ (MullerAlgebra.mk ℤ 1 L) =
        op (monomial (1 : ℤˣ)⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) ∧
      ∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c (hc : B.HasNormalColour T D c),
        (∀ i, D.isArc i = false) → ∀ a,
          (basis (1 : ℤˣ)⁻¹ T.gluing.skewAdjacency).repr
            (unop (μ (MullerAlgebra.mk ℤ 1 hD.flatLink))) a =
          ((Finset.univ.filter fun s : Spot c → ℤˣ =>
            IsSpotState hc.isCornerData s ∧ spotExponent T.gluing s = a).card : ℤ) := by
  obtain ⟨f, hf⟩ := QuantumTrace.exists_isQuantumTrace (ω := (1 : ℤˣ)⁻¹) T
  obtain ⟨G, Tp, π, g, φ, μ, htri, hG, hcorner, hsum, hinj, -, hval⟩ :=
    MullerAlgebra.exists_balancedTrace B T (B.shiftHom (1 : ℤˣ))
      (fun D hD h H => ⟨_,
        (B.shiftHom_mk (1 : ℤˣ) _).trans (B.shiftValue_eq_smul_mk_of_order (1 : ℤˣ) H)⟩)
      hf (fun α hα => hf.apply_badArc_eq_zero hα)
      fun P hP T' g hg γ => exists_value_eq_smul_monomial_endEdge hP T' g hg γ
  have hone : ∀ z : ℤ, (((1 : ℤˣ) ^ z : ℤˣ) : ℤ) = 1 := fun z => by rw [one_zpow, Units.val_one]
  have hω : Units.map (RingHom.id ℤ : ℤ →* ℤ) (1 : ℤˣ)⁻¹ = 1 := by simp
  refine ⟨μ, hinj, fun i => ?_, fun D hD c hc harc a => ?_⟩
  · obtain ⟨u, hu⟩ := MullerAlgebra.exists_value_of_isEdgeLink B htri hG μ
      (fun α => φ (StatedSkeinAlgebra.mk S.puncturedOrientation ((1 : ℤˣ)⁻¹)⁻¹ α))
      (fun α α' h => by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic h])
      (fun D hD h H => let ⟨z, e⟩ := hval D hD h H; ⟨_, Units.isUnit ((1 : ℤˣ) ^ z), e⟩)
      (fun α β hp hn hloop j hj τ hτ =>
        hn.exists_isUnit_eq_smul_monomial_of_turnsTwice htri hG hcorner hsum hp hloop hj hτ) i
    intro L hL
    obtain ⟨D, hD, hmk, hN, -⟩ :=
      B.exists_normal_of_isEdgeLink (k := ℤ) (v := 1) htri hG hL
    obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
    obtain ⟨α, β, hi, -, hn, -⟩ := hN _
      (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
      (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    obtain ⟨z, hz⟩ := hval D hD _ hK.isShiftHeight
    rw [hone, StatedSkeinAlgebra.mk_eq_of_isIsotopic hi] at hz
    replace hz := hz.trans (one_smul ℤ _)
    obtain ⟨m, hm⟩ := hn.exists_map_repr_eq_natCast (g := g) (RingHom.id ℤ) hω htri hG hcorner
      (hsum α β hn.isPreimage) (T.gluing.edgeVector i)
    rw [← hz, ← hmk, hu L hL, unop_op, RingHom.id_apply, map_smul, basis_repr_monomial,
      Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [hu L hL, Units.val_one]
      exact congrArg op (one_smul ℤ _)
    · simp only [Units.val_neg, Units.val_one] at hm
      omega
  · obtain ⟨hD', h, H, α, hi, -, hc'⟩ := id hc
    obtain ⟨G', Tp', π', β', htri', hG', hn'⟩ := hc'.exists_isNormal
    obtain ⟨β, hn⟩ := hn'.exists_isNormal_of_isCompatible htri' hG' htri hG
    obtain ⟨z, hz⟩ := hval D hD h H
    have harc' : α.numArcs = 0 := by
      rw [← numArcs_eq hi]
      show Fintype.card (ArcIndex hD'.flatLink) = 0
      refine Fintype.card_eq_zero_iff.2 ⟨?_⟩
      rintro ⟨i, hi'⟩
      exact Bool.false_ne_true ((harc i).symm.trans hi')
    rw [hone, StatedSkeinAlgebra.mk_eq_of_isIsotopic hi] at hz
    rw [hz.trans (one_smul ℤ _)]
    exact hn.map_repr_eq_card_spotStates (g := g) (RingHom.id ℤ) hω htri hG hcorner harc' hc'
      (hsum α β hn.isPreimage) a

end Canon.MarkedSurface.ShiftBoxes

end
