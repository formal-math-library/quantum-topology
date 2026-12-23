/-
The formula for diagonal linking of the root lattice colour from the values of traces.
-/
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Bridge.Proofs.WRT.PerturbativePSU.HumpClosure
import Canon.Bridge.Proofs.WRT.PerturbativePSU.LevelValue
import Canon.Bridge.Proofs.WRT.PerturbativePSU.TraceClosure
import Canon.Lemmas.LieSuper.SlTensor
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander

/-!
# The formula for algebraically split links of the root lattice colour

Links with diagonal linking, and the unknots framed `1` and `-1`, are closures of string links
and of labelled braids, so their box series come from the values of the traces of `σ Ž`.

## Main results

* `WRT.HasTraceValues`
* `WRT.isDiagonalPSUWeightFormula_of_hasTraceValues`
-/

noncomputable section

open Finset Matrix Canon CartanDatum LusztigSpecialisation OhtsukiGauss Jacobi SlTrace
open scoped Manifold

namespace WRT

/-- The traces of `σ Ž` of string links in the colours of `sl_(m+1)`, times the Weyl
denominator, are at `q = exp ħ` the products of quantum dimensions and coloured numbers of the
labelled braids closing to the same framed link, up to the value at the Weyl vector. -/
def HasTraceValues (m : ℕ) : Prop :=
  ∀ {k r N : ℕ} (T : TangleB r 0) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r),
    T.IsMorse → T.ClosesTo L.toLink →
    ∀ (fr : Fin r → ℝ → EuclideanSpace ℝ (Fin 3))
      (hfr : ∀ i, IsFraming (L.toLink.toPeriodOne.curve i) (fr i)),
    (∀ i, (⟨L.toLink.toPeriodOne, fr, hfr⟩ : SpatialFramedLink).framingNumber i = L.framing i) →
    ∀ (β : BraidGroup k) (lab : Fin k → Fin r),
      β.IsLabelledClosure ⟨L.toLink.toPeriodOne, fr, hfr⟩ lab →
    ∀ (b : Module.Basis (Fin N) ℂ (LieAlgebra.SpecialLinear.sl (Fin (m + 1)) ℂ))
      (hb : ∀ i j, slWeightSeries.form ℂ (m + 1) (b i) (b j) = if i = j then 1 else 0),
    ∀ w : Fin r → Fin m → ℕ, (∀ x, (fun i => (w x i : ℤ)) ∈
        LinearMap.range (typeA m).weightLattice.rootHom) →
      ∀ t : Colour r × Fin (m + 1 - 1) → ℂ,
        (∀ (x : Colour r) (i : Fin m), (∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.castSucc j) -
            ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.succ j = (w x i.rev : ℂ) + 1) →
        ∃ (ζ s : (LaurentSeries ℂ)ˣ) (y : LaurentSeries ℂ),
          s ^ (typeA m).weightDenominator = ζ ∧
          (ζ : LaurentSeries ℂ) ^ 2 = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.exp ℂ) ∧
          IsColouredInvariant (typeA m) ζ s (fun j => WeylModule (typeA m) ζ (w j)) β lab y ∧
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (MvPolynomial.eval t)
              (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
                traceColours (fun a => (b a).1) (Colour r) (tensorPolynomial ℂ r
                  (isStructureTensor_slStructure b hb)
                  (GradedCompletion.component _ d
                    (Aarhus.symmetrizedIntegral T L.framing))))) =
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C ((rhoProduct (m + 1) : ℂ) ^ r)) *
              ((∏ x, (typeA m).weylQuantumDimension ζ (w x)) * y)

variable {m : ℕ} [NeZero m]

/-- **The formula for diagonal linking from the values of the traces.**

Route: a Morse string link closing to the link and a labelled braid closure of it give the box
series of the link; for the unknots these are the straight strand and the curls. -/
theorem isDiagonalPSUWeightFormula_of_hasTraceValues (hTV : HasTraceValues m) :
    IsDiagonalPSUWeightFormula (m + 1) fun p F v => F.IsKirbyColourValue (typeA m)
      ((typeA m).kirbyLevelRoot p) (psuColour m p) v := by
  classical
  obtain ⟨N, b, hb⟩ := exists_orthonormal_basis_slTrace (n := m + 1) (Nat.succ_ne_zero m)
  refine isDiagonalPSUWeightFormula_of_hasBoxSeries
    ⟨m + 1, fun p _ hlt F v hv => ⟨psuColour m p, fun w => psuColour_apply hlt w, hv⟩⟩
    (constantCoeff_boxUnit_ne_zero m) (fun ε => ?_) fun F g hg hgd S hS hSL => ?_
  · obtain ⟨fr, hfr, hn, hl⟩ := Kontsevich.Invariance.exists_isLabelledClosure_hump ε
    set L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨_root_.Kontsevich.hump, fun _ => (ε : ℤ)⟩
    have hm : Aarhus.matrixOf L = Matrix.diagonal fun _ : Colour 1 => ((ε : ℤ) : ℂ) := by
      ext i j
      simp [Aarhus.matrixOf, Subsingleton.elim i j, L, Knot.Link.linkingMatrix]
    have h := hasBoxSeries_of_closesTo (m := m) finOneEquiv.symm (T := Aarhus.straightStrand)
      (L := L) Aarhus.straightStrand_isMorse Aarhus.straightStrand_closesTo
      (g := fun _ => (ε : ℤ)) (fun _ => ε.ne_zero) hm
      (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) b hb fun w hw t ht =>
        hTV Aarhus.straightStrand L Aarhus.straightStrand_isMorse Aarhus.straightStrand_closesTo
          fr hfr hn _ _ hl b hb w hw t ht
    have hunknot : Aarhus.preIntegral Aarhus.straightStrand L = Aarhus.unknotIntegral (ε : ℤ) := by
      rw [Aarhus.preIntegral, Aarhus.unknotIntegral, hm]
      congr 1
      ext i j
      simp [Subsingleton.elim i j]
    rwa [hunknot] at h
  · set L := Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)
    have hc : ∀ i, L.toLink.toPeriodOne.curve i = F.curve i := fun i => funext fun t => by
      change F.curve i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = F.curve i t
      rw [inv_mul_cancel_left₀ (by positivity)]
    have hv : ∀ i, IsFraming (L.toLink.toPeriodOne.curve i) (F.framing i) := fun i => by
      rw [hc i]
      exact F.isFraming i
    have hF : (⟨L.toLink.toPeriodOne, F.framing, hv⟩ : SpatialFramedLink) = F := by
      have h : ∀ (K : Canon.Link) (hK : K = F.toLink) (v : _)
          (hv : ∀ i, IsFraming (K.curve i) (v i)),
          HEq v F.framing → (⟨K, v, hv⟩ : SpatialFramedLink) = F := by
        rintro K rfl v hv h
        obtain ⟨K, v', hv'⟩ := F
        cases eq_of_heq h
        rfl
      exact h _ (Knot.Link.toPeriodOne_ofPeriodOne _) _ hv HEq.rfl
    have hf : ∀ i, (⟨L.toLink.toPeriodOne, F.framing, hv⟩ : SpatialFramedLink).framingNumber i =
        L.framing i := fun i => by
      refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ i ?_
      change HasPushOffLinking (L.toLink.toPeriodOne.curve i) (F.framing i) (F.framingNumber i)
      rw [hc i]
      exact SpatialFramedLink.hasPushOffLinking_framingNumber F i
    have hm : Aarhus.matrixOf L = Matrix.diagonal fun x => (g x : ℂ) := by
      rw [Aarhus.matrixOf, Knot.IntFramedLink.linkingMatrix_eq_submatrix (F := F)
        (e := Equiv.refl _) rfl fun _ => rfl, hgd, Equiv.coe_refl, Matrix.submatrix_id_id,
        Matrix.diagonal_map (by simp)]
    obtain ⟨k, β, lab, hl⟩ := BraidGroup.exists_isLabelledClosure
      (⟨L.toLink.toPeriodOne, F.framing, hv⟩ : SpatialFramedLink)
    have key : ∀ (A : SpatialFramedLink) (hA : A = F) (l : Fin k → Fin A.numComponents),
        β.IsLabelledClosure A l → β.IsLabelledClosure F fun q => Fin.cast (by rw [hA]) (l q) := by
      rintro A rfl l h
      exact h
    exact ⟨k, β, lab, key _ hF lab hl, hasBoxSeries_of_closesTo (Equiv.refl _) hS hSL hg hm β lab
      b hb fun w hw t ht => hTV S L hS hSL F.framing hv hf β lab hl b hb w hw t ht⟩

end WRT

end
