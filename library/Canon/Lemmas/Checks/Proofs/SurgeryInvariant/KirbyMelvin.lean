/-
The quantum `SU(2)` invariant of a surgery on a knot with positive framing.
-/
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.ColouredJones

/-!
# The quantum `SU(2)` invariant of surgery on a framed knot

For a closed oriented 3-manifold obtained by surgery along a framed knot `K` with positive framing
ohtsuki-problems-invariants p. 99 prints the value

`τ_r(M) = (∑_{n=1}^{r-1} [n] Q_n(U₊))⁻¹ ∑_{n=1}^{r-1} [n] Q_n(K)` at `q = exp (2πi / r)`,

where `U₊` is the unknot with framing `1`.  It is the only value `WRT.IsKirbyMelvinValue` of the
manifold.

## Main results

* `Checks.SurgeryInvariant.isKirbyMelvinValue_iff`
-/

noncomputable section

open LaurentPolynomial Metric
open scoped Manifold ContDiff

namespace Checks.SurgeryInvariant

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- The sum of a framed knot over the dimensions of the colours. -/
theorem isLinkSum_knot_iff (hL : L.toLink.IsotopicB K.toLink.toSphere)
    (hf : (K.component 0).IsSelfLinkingNumber (L.framing 0)) {r : ℕ} (hr : 2 ≤ r) (a : ℂˣ) {s : ℂ} :
    WRT.IsLinkSum r (-a) L s ↔ s = eval₂ (Int.castRingHom ℂ) a⁻¹ (∑ m ∈ Finset.Ico 1 r,
      QuantumGroup.qInt ColoredJones.v (m : ℤ) * ColoredJones.linkFunction K fun _ => m) := by
  rw [isLinkSum_iff_eq_sum hL (fun i => by rwa [Subsingleton.elim i 0]) hr,
    Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun m =>
      QuantumGroup.qInt ColoredJones.v ((1 + m : ℕ) : ℤ) *
        ColoredJones.linkFunction K fun _ => 1 + m)]
  refine Eq.congr_right (congrArg _ (Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun c => ?_))
  rw [Fin.prod_univ_one, Equiv.funUnique_apply, add_comm 1]
  exact congrArg _ (congrArg _ (funext fun i => by rw [Subsingleton.elim i default]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}

/-- **The formula of ohtsuki-problems-invariants p. 99** for surgery on a framed knot `K` with
positive framing: with `U` the unknot of framing `1` and `q^{1/4} = exp (πi / (2r))` the manifold
has the value `τ_r(M) = (∑_{n=1}^{r-1} [n] Q_n(U))⁻¹ ∑_{n=1}^{r-1} [n] Q_n(K)` and no other. -/
theorem isKirbyMelvinValue_iff (hM : Kirby.IsSurgery L M o)
    (hL : L.toLink.IsotopicB K.toLink.toSphere)
    (hf : (K.component 0).IsSelfLinkingNumber (L.framing 0)) (hpos : 0 < L.framing 0)
    {U : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hU : U.toLink.toSphere.IsotopicB (Knot.unlink 1).toSphere)
    (hU1 : (U.component 0).IsSelfLinkingNumber 1) {r : ℕ} (hr : 3 ≤ r) {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * r))) {t : ℂ} :
    WRT.IsKirbyMelvinValue r M o t ↔
      t = (eval₂ (Int.castRingHom ℂ) a⁻¹ (∑ m ∈ Finset.Ico 1 r,
          QuantumGroup.qInt ColoredJones.v (m : ℤ) * ColoredJones.linkFunction U fun _ => m))⁻¹ *
        eval₂ (Int.castRingHom ℂ) a⁻¹ (∑ m ∈ Finset.Ico 1 r,
          QuantumGroup.qInt ColoredJones.v (m : ℤ) * ColoredJones.linkFunction K fun _ => m) := by
  have hroot : WRT.wittenRoot r = -a := Units.ext (by rw [Units.val_neg, ha]; rfl)
  obtain ⟨P, q, f, hP⟩ := WRT.exists_isFramedDiagramOfSphere L
  obtain ⟨-, -, -, -, e, -, -, -, -, hfe⟩ := id hP
  have hc : Fintype.card P.Component = 1 := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hfp (c) : 0 < f c := by rwa [hfe c, Subsingleton.elim (e c) 0]
  have hs := (isLinkSum_knot_iff hL hf (by omega : 2 ≤ r) a).2 rfl
  have hu := (isLinkSum_knot_iff (L := ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩) (K := U) hU.symm hU1
    (by omega : 2 ≤ r) a).2 rfl
  have h : WRT.IsKirbyMelvinValue r M o _ := ⟨hr, P, q, f, ⟨1, L, hP, hM⟩, rfl⟩
  rw [WRT.IsKirbyMelvinValue.diagramValue, hc,
    WRT.rank_framedLinkingMatrix_knot P q f hc fun c => (hfp c).ne', Nat.sub_self, pow_zero,
    one_mul, WRT.diagramInvariant_knot_of_pos _ r P q f hc hfp (by omega), hroot,
    (WRT.isLinkSum_of_isFramedDiagramOfSphere hP (by omega)).eq hs,
    colouredStabilizer_eq (Knot.Link.IsotopicB.refl _) rfl hu, div_eq_inv_mul] at h
  exact ⟨fun ht => ht.unique h, fun ht => ht ▸ h⟩

end Checks.SurgeryInvariant
