/-
The signs of the monopoles on the spinor bundle of a spin-c structure.
-/
import Canon.Lemmas.Checks.SeibergWitten.SpinorMonopole

/-!
# The Seiberg-Witten count on the spinor bundle

Let `(s, A)` be a monopole on the spinor bundle of a spin-c structure of a closed three-manifold.
The operators `T_(t s, A)`, `0 ≤ t ≤ 1`, on smooth sections have a spectral flow, and its parity is
the sign of the monopole.  The sign is that of the frame model, so the count of a suitable
perturbation is the sum of the signs of the points of the moduli space of the spinor bundle.

## Main definitions and results

* `Checks.SeibergWitten.SpinorMonopole.sign`: the sign.
* `Checks.SeibergWitten.SpinorMonopole.exists_isSpectralFlow`: it is the parity of a flow.
* `Checks.SeibergWitten.SpinorMonopole.isMonopoleCount_iff`: the count.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

namespace SpinorMonopole

variable [BoundarylessManifold I M]

open Classical in
/-- The sign of a monopole `(s, A)`: it is `1` when the operators `T_(t s, A)`, `0 ≤ t ≤ 1`, have an
even spectral flow, and `-1` otherwise. -/
def sign (he : IsLocalFrameOn I E ∞ e univ) (p : SpinorMonopole F lc e c η) : ℤ :=
  if ∃ m : ℤ, SpectralFlow.IsSpectralFlow
    (fun t => linearizedPMap he c p.connection (t • p.spinor)) 0 1 m ∧ Even m then 1 else -1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

/-- The sign of a monopole is that of its configuration in the frame model. -/
theorem monopoleSign_configuration (p : SpinorMonopole F lc e c η)
    (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ p.connection a) :
    monopoleSign he u (configuration h p.contMDiff_spinor ha.contMDiff) = p.sign he := by
  have h1 {m : ℤ} := isSpectralFlow_linearizationPath_iff h ha p.contMDiff_spinor (α := 0) (β := 1)
    (m := m)
  classical
  exact if_congr ⟨fun ⟨_, _, m, hm, h'⟩ => ⟨m, h1.1 hm, h'⟩, fun ⟨m, hm, h'⟩ => ⟨inferInstance,
    ⟨h.contMDiff_field, h.field_ne_zero⟩, m, h1.2 hm, h'⟩⟩ rfl rfl

/-- The operators `T_(t s, A)`, `0 ≤ t ≤ 1`, of a monopole have a spectral flow, and the sign of the
monopole is its parity. -/
theorem exists_isSpectralFlow (hE : finrank ℝ E = 3) (p : SpinorMonopole F lc e c η)
    (hlc : IsLeviCivita g lc) (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (h : IsFrameModel F he c u Φ) :
    ∃ m : ℤ, SpectralFlow.IsSpectralFlow
      (fun t => linearizedPMap he c p.connection (t • p.spinor)) 0 1 m ∧
        p.sign he = m.negOnePow := by
  obtain ⟨a, ha⟩ := p.exists_isGaugeField hlc ho h
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_linearizationPath hE he
    ⟨h.contMDiff_field, h.field_ne_zero⟩ (configuration h p.contMDiff_spinor ha.contMDiff)
  replace hm := (isSpectralFlow_linearizationPath_iff h ha p.contMDiff_spinor).1 hm
  refine ⟨m, hm, ?_⟩
  rcases m.even_or_odd with h1 | h1
  · rw [sign, if_pos ⟨m, hm, h1⟩, Int.negOnePow_even m h1, Units.val_one]
  · rw [sign, if_neg, Int.negOnePow_odd m h1, Units.val_neg, Units.val_one]
    rintro ⟨m', hm', h2⟩
    exact Int.not_even_iff_odd.2 h1 (hm.unique hm' ▸ h2)

/-- Gauge equivalent monopoles have the same sign. -/
theorem IsGaugeEquivalent.sign_eq (hE : finrank ℝ E = 3) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (h : IsFrameModel F he c u Φ) {p q : SpinorMonopole F lc e c η}
    (hpq : p.IsGaugeEquivalent q) : p.sign he = q.sign he := by
  obtain ⟨a, ha⟩ := p.exists_isGaugeField hlc ho h
  obtain ⟨b, hb⟩ := q.exists_isGaugeField hlc ho h
  rw [← p.monopoleSign_configuration h ha, ← q.monopoleSign_configuration h hb]
  exact (((isGaugeEquivalent_iff hE h ha hb).1 hpq).monopoleSign_eq hE).symm

variable [I.Boundaryless] [FiniteDimensional ℂ F]

/-- **The count on the spinor bundle.**  The count of a suitable perturbation is the sum of the
signs of the points of the moduli space of the spinor bundle. -/
theorem isMonopoleCount_iff (hE : finrank ℝ E = 3)
    (h : @IsFrameModel E _ _ H _ I M _ _ F _ _ _ S _ _ _ _ e he c u Φ)
    (hlc : IsLeviCivita g lc) (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {k : ℕ}
    (hs : IsSuitable he u k η) {n : ℤ} : IsMonopoleCount he u η n ↔
      n = ∑ᶠ q : Quot fun p q : SpinorMonopole F lc e c η => p.IsGaugeEquivalent q,
        q.out.sign he := by
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_moduliSpace (lc := lc) hE h hlc ho hη
  rw [SeibergWittenValues.isMonopoleCount_iff hE hs, ← finsum_comp_equiv Ψ]
  refine Eq.congr_right (finsum_congr fun q => ?_)
  obtain ⟨a, ha⟩ := q.out.exists_isGaugeField hlc ho h
  have h1 := hΨ _ a ha
  rw [Quot.out_eq] at h1
  rw [h1, ← q.out.monopoleSign_configuration h ha]
  rfl

end SpinorMonopole

end Checks.SeibergWitten
