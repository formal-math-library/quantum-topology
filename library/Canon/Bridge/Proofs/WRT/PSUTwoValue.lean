/-
The values of the `PSU(2)` invariant and the `SO(3)` values of surgery presentations.
-/
import Canon.Bridge.Proofs.QuantumLie.PSUTwoModular
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Bridge.Proofs.WRT.PresentationDeterminant
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance

/-!
# The `PSU(2)` invariant and the `SO(3)` invariant

At an odd `r` a value `s` of the `PSU(2)` invariant of a manifold gives a framed link presenting
every bundled copy of it with the value `⟨·⟩'_r = η ^ (1 + ν) s`, `ν` the nullity of the linking
matrix, at every primitive `2 r`-th root `a` with `a ^ 4 = exp (2 π i / r)`. Every closed
connected oriented manifold has a value, and a rational homology sphere has one, which is the same
for orientation preservingly diffeomorphic ones.

## Main results

* `WRT.IsPSUValue.exists_isSO3RTValue`
* `WRT.exists_isPSUValue_two`
* `WRT.IsPSUValue.eq_of_diffeomorphic`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant

namespace WRT

open Canon.CartanDatum (suLevelRoot)

namespace IsPSUValue

/-- The fourth power of the root of the level is `exp (2 π i / r)`. -/
theorem suLevelRoot_two_pow_four (k : ℕ) :
    ((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (k + 2 : ℕ)) := by
  rw [Canon.CartanDatum.coe_suLevelRoot_two, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- The root of the level is a primitive root of order `4 r`. -/
theorem isPrimitiveRoot_suLevelRoot_two (k : ℕ) :
    IsPrimitiveRoot ((suLevelRoot 2 k : ℂˣ) : ℂ) (4 * (k + 2)) := by
  rw [Canon.CartanDatum.coe_suLevelRoot_two]
  convert Complex.isPrimitiveRoot_exp (4 * (k + 2)) (by omega) using 2
  push_cast
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : ℂ} {p : ℕ}

/-- **A value of the `PSU(2)` invariant** gives a presentation of every copy of the manifold with
the value `⟨·⟩'_r = η ^ (1 + ν) s`. -/
theorem exists_isSO3RTValue (h : IsPSUValue 2 p M o s) (hp : Odd p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ha4 : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p))
    {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ F : Canon.SpatialFramedLink, T.IsPresentedBy F ∧
      F.IsSO3RTValue p a (Canon.LinkDiagram.so3Eta p a ^
        (1 + (F.numComponents : ℤ) - F.sigmaPos - F.sigmaNeg) * s) := by
  obtain ⟨-, hlt, -, hk0, -, N, ρ, col, w₀, n, w, hmod, -, ⟨m, L, e, hcl, hsur⟩, rfl⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have hk : Odd k := by simpa [parity_simps] using hp
  simp only [Nat.add_sub_cancel] at hmod hk0 ⊢
  obtain ⟨F, b, hLF, hval⟩ := exists_linkValue_eq_bracketEval hmod hk hcl
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  refine ⟨F, hsur.isPresentedBy_other hT hLF rfl fun i => rfl, D, hD, ?_⟩
  have hz : a ^ 4 = suLevelRoot 2 k ^ 4 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ha4,
      suLevelRoot_two_pow_four])
  have hbr : ∀ E : Canon.LinkDiagram,
      Canon.bracketEval (suLevelRoot 2 k) (E.evenKirbyBracket (k + 2)) =
        Canon.bracketEval a (E.evenKirbyBracket (k + 2)) := fun E =>
    Canon.LinkDiagram.bracketEval_evenKirbyBracket_congr E _ hz.symm
  obtain ⟨hp', hn'⟩ := hD.indices_eq_inertia
  rw [Lie.IsLevelValue.formula, hval D hD, linkValue_kink hmod hk true,
    linkValue_kink hmod hk false, hcl.posInertia_linkingMatrix, hcl.negInertia_linkingMatrix,
    ← hLF.posInertia_linkingMatrix_eq, ← hLF.negInertia_linkingMatrix_eq,
    Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne, Canon.LinkDiagram.so3RTValue,
    show D.positiveIndex = F.sigmaPos from hp', show D.negativeIndex = F.sigmaNeg from hn',
    hD.represents.numComponents_eq, cond_true, cond_false, hbr, hbr, hbr]
  have hinv := Canon.LinkDiagram.so3Eta_sq_mul_curls (r := k + 2) (by omega) hp ha
  set η := Canon.LinkDiagram.so3Eta (k + 2) a
  set P := Canon.bracketEval a (Canon.LinkDiagram.curl.evenKirbyBracket (k + 2))
  set Q := Canon.bracketEval a (Canon.LinkDiagram.curl.mirror.evenKirbyBracket (k + 2))
  have hηP : η * P ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hη : η ≠ 0 := left_ne_zero_of_mul hηP
  have hQ : η * Q = (η * P)⁻¹ := eq_inv_of_mul_eq_one_right hinv
  have hQ' : Q = η⁻¹ * (η * P)⁻¹ := by rw [← hQ, inv_mul_cancel_left₀ hη]
  set σp := F.sigmaPos
  set σn := F.sigmaNeg
  rw [hQ', show (1 : ℤ) + (F.numComponents : ℤ) - σp - σn =
      ((1 + F.numComponents : ℕ) : ℤ) - σp - σn by push_cast; ring,
    show -((σp : ℤ) - σn) = (σn : ℤ) - σp by ring, zpow_sub₀ hη, zpow_sub₀ hη, zpow_sub₀ hηP]
  simp only [zpow_natCast]
  field_simp
  have hP : P ≠ 0 := right_ne_zero_of_mul hηP
  simp only [one_div, inv_pow, mul_pow, ← pow_mul]
  field_simp
  ring

/-- A value on a rational homology sphere is the invariant `⟨·⟩'_r` over `η`. -/
theorem isSO3RTInvariant (h : IsPSUValue 2 p M o s) (hp : Odd p) (h3 : 3 ≤ p)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ha4 : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / p))
    {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    T.IsSO3RTInvariant p a (Canon.LinkDiagram.so3Eta p a * s) := by
  obtain ⟨F, hF, hv⟩ := h.exists_isSO3RTValue hp ha ha4 hT
  obtain ⟨Φ, -⟩ := id hT
  have hn := hM.sigmaPos_add_sigmaNeg Φ.toHomeomorph hF
  rw [show (1 : ℤ) + (F.numComponents : ℤ) - F.sigmaPos - F.sigmaNeg = 1 by omega,
    zpow_one] at hv
  exact ⟨⟨h3, hp, ha⟩, F, hF, hv⟩

/-- Orientation preservingly diffeomorphic rational homology spheres have one value between
them. -/
theorem eq_of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {s' : ℂ} (h : IsPSUValue 2 p M o s)
    (h' : IsPSUValue 2 p M' o' s') (hp : Odd p) (h3 : 3 ≤ p)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hM' : Manifold3.IsRationalHomologySphere (𝓡 3) M') (hd : o.Diffeomorphic o') : s = s' := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  obtain ⟨a, ha, ha4⟩ := Canon.LinkDiagram.exists_primitiveRoot_two_mul hp
    (isPrimitiveRoot_suLevelRoot_two k)
  have ha4' : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (k + 2 : ℕ)) := by
    rw [← suLevelRoot_two_pow_four, ← Units.val_pow_eq_pow_val, ha4, Units.val_pow_eq_pow_val]
  obtain ⟨-, ht2, hc, hb, -, -⟩ := id hM'
  obtain ⟨T, Ψ, hΨ⟩ := o'.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  obtain ⟨f, hf⟩ := hd
  have e := h.isSO3RTInvariant hp h3 hM ha ha4' (T := T) ⟨f.trans Ψ, hf.diffeomorph_trans hΨ⟩
  have e' := h'.isSO3RTInvariant hp h3 hM' ha ha4' (T := T) ⟨Ψ, hΨ⟩
  exact mul_left_cancel₀ (Canon.LinkDiagram.eta_ne_zero ha h3) (e.eq e')

end IsPSUValue

/-- At an odd `r ≥ 3` every closed connected oriented manifold has a value of the `PSU(2)`
invariant. -/
theorem exists_isPSUValue_two {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : ∃ s : ℂ, IsPSUValue 2 p M o s := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have hk : Odd k := by simpa [parity_simps] using hp
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery o
  have hC : (CartanDatum.typeA 1).IsSimple := QuantumInvariant.isSimple_typeA_one
  obtain ⟨w₀, hw₀⟩ := hC.1.exists_isLongestWord
  have hfin := (CartanDatum.typeA 1).finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum (CartanDatum.typeA 1) Lie.ratParam hC.1
    (fun m hm => QuantumInvariant.pow_index_pow_ne_one (CartanDatum.typeA 1) Lie.ratParam hC.1
      QuantumInvariant.not_isOfFinOrder_ratFuncX m hm)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  have hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA 1) k ρ col w₀ :=
    ⟨hρ, hw₀, fun μ hμ => (hcol μ).1 (hfin.mem_toFinset.2 hμ)⟩
  refine ⟨_, le_rfl, by omega, hC, by obtain ⟨m, rfl⟩ := hk; omega, fun i => ?_,
    N, ρ, col, w₀, n, w, ?_, Or.inr ?_, hw, rfl⟩
  · exact AddSubgroup.subset_closure ⟨i, rfl⟩
  · simpa using hmod
  · simpa using IsPSUValue.isModular_two hk hmod

end WRT

end
