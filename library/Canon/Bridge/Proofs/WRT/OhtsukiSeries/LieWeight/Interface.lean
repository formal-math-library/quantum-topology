/-
The diagonal formula from the trace series.
-/
import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Diagonal
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.RSide
import Canon.WRT.PerturbativeInvariant.Proofs.LieWeight

/-!
# The formula for algebraically split links

The coloured brackets of a diagram of an algebraically split link are the traces of its
symmetrised integral, and from this the formal Gaussian moments give the formula.

## Main results

* `OhtsukiGauss.isDiagonalLieWeightFormula`
-/

noncomputable section

open Finset LaurentPolynomial Canon Canon.KnotPolynomial Canon.Skein.SpaceBracket
open Jacobi SlTwoTrace
open scoped Manifold

namespace OhtsukiGauss

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The traces of the straight strand framed `ε` are the bracket of the unknot framed `ε`. -/
theorem map_rescale_exp_mul_hbarSeries_sq (ε : ℤ) {N : ℕ} (hN : Even N) :
    PowerSeries.map (algebraMap ℚ ℂ)
        (PowerSeries.rescale ((ε : ℚ) * (N * (N + 2)) / 4) (PowerSeries.exp ℚ) *
          hbarSeries (qNat (isUnit_T (R := ℤ) 1).unit (N + 1)) ^ 2) =
      PowerSeries.C ((N + 1 : ℕ) : ℂ) * PowerSeries.mk fun d => (-2 : ℂ) ^ d *
        spinTrace (fun _ => N + 1) (so3Polynomial ℂ 1 (GradedCompletion.component _ d
          (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε))) := by
  classical
  set L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨_root_.Kontsevich.hump, fun _ => ε⟩ with hL
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    _root_.Kontsevich.hump.toPeriodOne fun _ => ε
  obtain ⟨v₀, hv₀, hf₀⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    _root_.Kontsevich.hump.toPeriodOne 0
  obtain ⟨D, hD⟩ := (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).exists_representsFramed
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have h := map_coloredBracket_eq_mk_spinTrace (L := L) Aarhus.straightStrand_isMorse
    Aarhus.straightStrand_closesTo hv hf κ hκ (fun _ => N) fun _ => hN
  have h0 := (threadValue_chebyshev_unknot _root_.Kontsevich.Invariance.unknot_isotopic_hump hv₀
      (fun i => by rw [hf₀ i]; rfl) sixteenthUnit rfl hN).symm.trans
    (threadValue_chebyshev_even hv₀ hv κ hκ sixteenthUnit rfl (fun _ => N) fun _ => hN)
  have h4 := congrArg (PowerSeries.rescale (4 : ℂ)) h0
  simp only [map_mul, PowerSeries.rescale_rescale, hf₀, hf] at h4
  norm_num at h4
  simp only [Fin.prod_univ_one, PowerSeries.smul_eq_C_mul] at h
  rw [← h, map_mul, map_mul, map_pow, h4, ← PowerSeries.rescale_map, PowerSeries.map_exp]
  rw [sq, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← mul_assoc, PowerSeries.rescale_rescale, PowerSeries.exp_mul_exp_eq_exp_add]
  rw [show ((algebraMap ℚ ℂ) ((ε : ℚ) * (N * (N + 2)) / 4)) +
      -((ε : ℂ) * (N * (N + 2))) / 16 * 4 = 0 by simp; ring]
  simp [mul_comm]

/-- The formula for algebraically split links, with nonzero framings. -/
theorem isDiagonalLieWeightFormula :
    WRT.IsDiagonalLieWeightFormula := by
  intro F g hg0 hg S hS hSL D hD κ c hlk hdiv hexp
  set L := Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _) with hLdef
  have hK : L.toLink.toPeriodOne = F.toLink := Knot.Link.toPeriodOne_ofPeriodOne F.toLink
  have hc : ∀ i, L.toLink.toPeriodOne.curve i = F.curve i := fun i => funext fun t => by
    change F.curve i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = F.curve i t
    rw [inv_mul_cancel_left₀ (by positivity)]
  have hv : ∀ i, IsFraming (L.toLink.toPeriodOne.curve i) (F.framing i) := fun i => by
    rw [hc i]
    exact F.isFraming i
  set F' : SpatialFramedLink := ⟨L.toLink.toPeriodOne, F.framing, hv⟩ with hF'
  have hF : F' = F := by
    obtain ⟨K, v, hv'⟩ := F
    simp only [hF']
    congr 1
    exact proof_irrel_heq _ _
  have hf : ∀ i, F'.framingNumber i = L.framing i := fun i => by
    refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ i ?_
    change HasPushOffLinking (L.toLink.toPeriodOne.curve i) (F.framing i) (F.framingNumber i)
    rw [hc i]
    exact SpatialFramedLink.hasPushOffLinking_framingNumber F i
  have hm : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g := by
    rw [Knot.IntFramedLink.linkingMatrix_eq_submatrix (F := F) (e := Equiv.refl _) rfl
      fun _ => rfl, hg]
    rfl
  have hm' : F'.linkingMatrix = Matrix.diagonal g := by
    have h := Knot.IntFramedLink.linkingMatrix_eq_submatrix (L := L) (F := F') (e := Equiv.refl _)
      (Knot.Link.ofPeriodOne_toPeriodOne _).symm fun i => (hf i).symm
    exact (h.symm.trans hm :)
  have hD' : D.RepresentsFramed F' := hF.symm ▸ hD
  obtain ⟨e, hlke, he⟩ := hD'.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have hge : ∀ x, g (e x) = g (κ x) := fun x => by
    have h := congrFun (congrFun hlk x) x
    rw [hlke x x, hm', Matrix.diagonal_apply_eq] at h
    have h' : Matrix.diagonal g (e x) (e x) = g (e x) := Matrix.diagonal_apply_eq g (e x)
    exact mul_left_cancel₀ (two_ne_zero (α := ℤ)) ((congrArg (2 * ·) h').symm.trans h)
  rw [show g ∘ κ = g ∘ e from funext fun x => (hge x).symm]
  have hU : ∀ ε : ℤ, IsGaussian (Matrix.of fun _ _ => (ε : ℂ))
      (Aarhus.symmetrizedIntegral Aarhus.straightStrand fun _ => ε) := fun ε => by
    have h := Aarhus.isGaussian_of_closesTo Aarhus.isReducedClosure_of_closesTo
      (L := ⟨_root_.Kontsevich.hump, fun _ => ε⟩) Aarhus.straightStrand_isMorse
      Aarhus.straightStrand_closesTo
    refine Eq.mp (congrArg (IsGaussian · _) ?_) h
    ext i j
    simp [Aarhus.matrixOf, Subsingleton.elim i j]
  rw [PowerSeries.smul_eq_C_mul]
  exact map_toHbar_expansionLimit_eq_slWeightSeries hg0 hm
    (Aarhus.isGaussian_of_closesTo Aarhus.isReducedClosure_of_closesTo hS hSL)
    (fun ε _ => hU ε) (fun ε _ N hN => map_rescale_exp_mul_hbarSeries_sq ε hN) e hdiv
    (fun N n h1 h2 => by
      obtain ⟨H, hH, hb⟩ := hexp N n h1 h2
      simp only [← hge] at hb
      exact ⟨H, hH, hb⟩)
    fun N hN => by
      rw [map_coloredBracket_eq_mk_spinTrace hS hSL hv hf e he N hN,
        PowerSeries.smul_eq_C_mul]

end OhtsukiGauss

end
