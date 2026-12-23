/-
From a monic Alexander polynomial to the hypotheses of Stallings' theorem.
-/
import Canon.Knot.CrowellMurasugi.Proofs.InducedBundle
import Canon.Knot.CrowellMurasugi.Proofs.KernelFG
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Irreducible
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.PositiveTube

/-!
# Murasugi's criterion: the exterior of a link with monic Alexander polynomial

For an alternating link with connected diagram and monic `det (V - t Vᵀ)` the exterior of a tube
of positive frame in the 3-sphere satisfies the hypotheses of Stallings' fibration theorem for
the total linking number (`Knot.CrowellMurasugi.exists_exterior_class_of_isMonic`).
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric Set

noncomputable section

namespace Knot.CrowellMurasugi

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PD}
  {o : D.Orientation} {V : Matrix (Fin r) (Fin r) ℤ}

/-- **The class of a monic alternating link.**  Some tube with positive frames has irreducible
exterior in the 3-sphere, whose group maps onto the integers with finitely generated kernel, not
of order two, each meridian going to `1`. -/
theorem exists_exterior_class_of_isMonic (hn : 0 < n) (hD : D.IsDiagramOf o L)
    (halt : D.IsAlternating) (hconn : D.IsConnected) (hV : IsSeifertMatrix L V)
    (hmon : LaurentPolynomial.IsMonic V.seifertAlexander) :
    ∃ T : Tube L, (∀ i, 0 < T.coreFrameDet i) ∧
      Manifold3.IsIrreducible ↥T.toSphere.exterior ∧
      ∃ (x : ↥T.toSphere.exterior)
        (φ : FundamentalGroup ↥T.toSphere.exterior x →* Multiplicative ℤ),
        Function.Surjective φ ∧ φ.ker.FG ∧ ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2)) ∧
        ∀ (i : Fin n) (y : ↥T.toSphere.exterior) (γ : Path y y),
          (∀ s : unitInterval, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            T.toSphere i (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) →
          ∀ δ : Path y x, φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
              Multiplicative.ofAdd 1 := by
  obtain ⟨u, hfg⟩ := exists_fg_ker_linking_of_isMonic hn hD halt hconn hV hmon
  obtain ⟨T, hT⟩ := Tube.exists_forall_coreFrameDet_pos L
  obtain ⟨hirr, x, φ, hsurj, hkfg, hk2, hmer⟩ := T.exists_exteriorHom hn u hfg
  refine ⟨T, hT, hirr, x, φ, hsurj, hkfg, hk2, fun i y γ hγ δ => ?_⟩
  have h := hmer i y γ hγ δ
  rw [Real.sign_of_pos (hT i)] at h
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  exact_mod_cast h

end Knot.CrowellMurasugi
