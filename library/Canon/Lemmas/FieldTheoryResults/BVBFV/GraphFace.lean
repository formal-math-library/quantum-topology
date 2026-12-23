/-
The integrals over the faces in the bulk as terms of Stokes' formula.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Fibre

/-!
# The faces in the bulk in Stokes' formula

The integral of the form of a Feynman graph over a face in the bulk of its configuration space is
the term of that face in Stokes' formula for the graph, up to a sign that does not depend on the
graph.

## Main results

* `FieldTheoryResults.BVBFV.faceIntegral_eq_stratumFace`: the integral of a product over a face.
* `FieldTheoryResults.BVBFV.ResidualSpace.faceIntegral_graphForm`: **the integral of the form of a graph.**
-/

open Finset
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV _root_.BVBFV.FeynmanGraph Supplements

variable {n k : ℕ} {P : PolarisedManifold n}

/-- **The integral of a product over a face in the bulk** is the face in Stokes' formula. -/
theorem faceIntegral_eq_stratumFace {m : ℕ} {G : GaugeData n P.M P.N}
    {S : List (PointFactor n k m P.M P.N)} (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ f ∈ S, f.IsRegular)
    {θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m)} {c : ℝ}
    (hθ : ∀ x y {D : ℕ} (w : Fin D → ConfigurationVector n k m),
      formValue (θ x y) w = c * wedgeValue (valueList G S x y) w)
    {s : Finset (Fin k)} (hs : 2 ≤ s.card) :
    faceIntegral θ s = c * stratumFace G S (Sum.inr ⟨s, hs⟩) fun _ => 1 := by
  rw [faceIntegral, dif_pos hs, stratumFace, ← configurationIntegral_mul_left,
    ← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun x y hx hy hxi w => ?_).2
  have h := fibreValue_eq (σ := InteriorStratum.points ⟨s, hs⟩) hθ hincl heta hS hx hy hxi w
  have hsq : ∀ N : ℕ, ((-1) ^ N * (-1) ^ N : ℝ) = 1 := fun N => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← faceSign_eq hs, mul_assoc, ← mul_assoc (((-1) ^ _ : ℝ)), hsq, one_mul] at h
  rw [Complex.ofReal_one, one_mul, ← Complex.ofReal_mul, ← h]
  push_cast
  rfl

namespace ResidualSpace

variable (W : ResidualSpace P) {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {l : List (W.fields ι).Point} {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)

/-- The value of the form of a graph on any number of vectors. -/
theorem formValue_graphForm_eq (x : Fin k → P.M) (y : Fin (boundaryVertices l).length → P.N)
    {D : ℕ} (w : Fin D → ConfigurationVector n k (boundaryVertices l).length) :
    formValue (W.graphForm Γ δ x y) w =
      signValue (graphSign (V := V.toInteraction) (G := W.gaugeData) δ.next) *
        wedgeValue (valueList W.gaugeData
          (graphPointFactors (V := V.toInteraction) (G := W.gaugeData) δ.next) x y) w := by
  obtain ⟨f, hf, hs⟩ := W.exists_sign_eq δ
  rw [W.parts_eq_slotBlock δ] at hf
  have h := graphIntegrand_eq_signedProduct (V := V.toInteraction) (G := W.gaugeData)
    (W.isGraph_next δ) W.deg_le f (W.places_perm δ) hf x y w
      (k * (n + 1) + (boundaryVertices l).length * n)
  have hform : formValue (W.graphForm Γ δ x y) w = signValue Γ.sign *
      signedProduct (W.graphFactors δ x y) (k * (n + 1) + (boundaryVertices l).length * n) w := by
    unfold formValue signedProduct wedgeValue ResidualSpace.graphForm
    dsimp only
    split_ifs with h
    · rw [Units.smul_def, ← mul_assoc, ← signValue_mul]
      exact zsmul_eq_mul _ _
    · rw [mul_zero, mul_zero]
  refine (hform.trans (congrArg₂ (fun s L => signValue s * signedProduct L _ w) hs
    (W.map_slotFactor_places δ x y).symm)).trans (h.symm.trans ?_)
  refine (graphSign_mul_wedgeValue_slots (V := V.toInteraction) (G := W.gaugeData)
    (W.isGraph_next δ) x y w).symm.trans (congrArg (signValue _ * wedgeValue · w) ?_)
  exact (map_value_graphPointFactors (V := V.toInteraction) (G := W.gaugeData) δ.next x y).symm

/-- **The integral of the form of a graph over a face in the bulk** is the term of that face in
Stokes' formula for the graph, up to a sign that depends only on the numbers of points and the
fields. -/
theorem faceIntegral_graphForm {s : Finset (Fin k)} (hs : 2 ≤ s.card) :
    faceIntegral (W.graphForm Γ δ) s =
      ((((configurationDimension n k (boundaryVertices l).length : ℤ) +
        (W.fields ι).listDegree l).negOnePow : ℤˣ) : ℤ) *
          graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr ⟨s, hs⟩) := by
  have hG := QuantisationTheory.BVBFV.isStokesGaugeData W
  have hsign : ∀ (s t : ℤˣ) (a : ℂ), ((t : ℤ) : ℂ) * ((((s * t : ℤˣ) : ℤ) : ℂ) * a) =
      (signValue s : ℂ) * a := fun s t a => by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, mul_left_comm, Int.units_mul_self, mul_one,
      signValue, Complex.ofReal_intCast]
  exact (faceIntegral_eq_stratumFace hG.incl_eq hG.smooth_eta
    (isRegular_graphPointFactors hG (W.isGraph_next δ))
    (fun x y {D} w => W.formValue_graphForm_eq δ x y w) hs).trans (hsign _ _ _).symm

end ResidualSpace

end FieldTheoryResults.BVBFV
