/-
The symmetries of a band: the two sides exchanged, the direction reversed.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Turn

/-!
# Symmetries of bands

A band read in `1 / conj z` has its sides exchanged, read in `conj z` its direction reversed; the
core is the same and so is transversality to other bands.

## Main definitions

* `WaldhausenSphere.Band.flip`, `WaldhausenSphere.Band.reverse`.

## Main results

* `WaldhausenSphere.Band.isTransverse_iff_strip`: transversality read in the strips.
* `WaldhausenSphere.Band.IsTransverse.flip_right`,
  `WaldhausenSphere.Band.IsTransverse.reverse_right`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- A band read in an involution of its annulus. -/
private def precomp (a : Band h) (e : ℂ → ℂ)
    (hmaps : MapsTo e {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2})
    (hs : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ e z) (hinv : ∀ z, e (e z) = z) : Band h where
  toFun z := a.toFun (e z)
  contMDiffOn := a.contMDiffOn.comp (fun z hz =>
    (hs z (fun h0 => by
      have h := hz.1
      rw [h0, norm_zero] at h
      linarith)).contMDiffAt.contMDiffWithinAt) hmaps
  injOn z hz w hw hzw := by
    rw [← hinv z, a.injOn (hmaps hz) (hmaps hw) hzw, hinv]
  exists_leftInverse z hz := by
    obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse (e z) (hmaps hz)
    have hne : e z ≠ 0 := fun h0 => by
      have := (hmaps hz).1
      rw [h0, norm_zero] at this
      linarith
    have hne' : z ≠ 0 := fun h0 => by
      have h := hz.1
      rw [h0, norm_zero] at h
      linarith
    refine ⟨e ∘ P, ?_, ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (P (a.toFun (e z))) := by
        rw [show P (a.toFun (e z)) = e z from hPa.self_of_nhds]
        exact (hs _ hne).contMDiffAt
      exact h1.comp _ hP
    · filter_upwards [(hs z hne').continuousAt.eventually hPa] with v hv
      rw [comp_apply, hv, hinv]
  map_eq_zero z hz := a.map_eq_zero _ (hmaps hz)

/-- The band with its two sides exchanged. -/
def flip (a : Band h) : Band h :=
  precomp a (fun z => (conj z)⁻¹)
    (fun z hz => by
      show ‖(conj z)⁻¹‖ ∈ Ioo (1 / 2 : ℝ) 2
      rw [norm_inv, RCLike.norm_conj]
      have hz' : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := hz
      have hpos : 0 < ‖z‖ := by linarith [hz'.1]
      refine ⟨?_, ?_⟩
      · rw [one_div]
        exact (inv_lt_inv₀ two_pos hpos).2 hz'.2
      · rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ hpos (by norm_num)).2 hz'.1)
    (fun z hz => Complex.conjCLE.contDiff.contDiffAt.inv (by simpa using hz))
    fun z => by simp

/-- The band run in the other direction. -/
def reverse (a : Band h) : Band h :=
  precomp a (fun z => conj z) (fun z hz => by simpa using hz)
    (fun _ _ => Complex.conjCLE.contDiff.contDiffAt) fun z => by simp

theorem strip_flip (a : Band h) (p : ℝ × ℝ) : a.flip.strip p = a.strip (-p.1, p.2) := by
  show a.toFun ((conj (Complex.exp (stripCoord p)))⁻¹) = a.toFun _
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 2
  apply Complex.ext <;> simp

theorem strip_reverse (a : Band h) (p : ℝ × ℝ) : a.reverse.strip p = a.strip (p.1, -p.2) := by
  show a.toFun (conj (Complex.exp (stripCoord p))) = a.toFun _
  rw [← Complex.exp_conj]
  congr 2
  apply Complex.ext <;> simp

theorem core_flip (a : Band h) : a.flip.core = a.core := by
  simp only [← range_strip_zero, strip_flip, neg_zero]

theorem core_reverse (a : Band h) : a.reverse.core = a.core := by
  simp only [← range_strip_zero, strip_reverse]
  exact (neg_surjective).range_comp (fun y : ℝ => a.strip (0, y))

/-- Every point of the unit circle is a point of the middle of the strip. -/
theorem exists_strip_eq (a : Band h) {z : ℂ} (hz : ‖z‖ = 1) : ∃ y : ℝ,
    Complex.exp (2 * π * Complex.I * y) = z ∧ a.strip (0, y) = a.toFun z := by
  obtain ⟨y, rfl⟩ := exists_turn_eq hz
  refine ⟨y, rfl, ?_⟩
  rw [strip_zero, Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- Transversality read in the strips. -/
theorem isTransverse_iff_strip {a b : Band h} : a.IsTransverse b ↔
    ∀ y v : ℝ, a.strip (0, y) = b.strip (0, v) → LinearIndependent ℝ
      ![curveVelocity (fun u : ℝ => a.strip (0, u)) y,
        curveVelocity (fun u : ℝ => b.strip (0, u)) v] := by
  refine ⟨fun hab y v heq => hab.strip heq, fun hab z w hz hw heq => ?_⟩
  obtain ⟨y, rfl, hy⟩ := a.exists_strip_eq hz
  obtain ⟨v, rfl, hv⟩ := b.exists_strip_eq hw
  have hli := hab y v (by rw [hy, hv, heq])
  rw [a.curveVelocity_strip_zero, b.curveVelocity_strip_zero, LinearIndependent.pair_iff] at hli
  rw [LinearIndependent.pair_iff]
  intro s t hst
  refine hli s t ?_
  rw [smul_comm s, smul_comm t, ← smul_add, hst, smul_zero]

/-- Exchanging the sides keeps transversality. -/
theorem IsTransverse.flip_right {a b : Band h} (hab : a.IsTransverse b) :
    a.IsTransverse b.flip := by
  rw [isTransverse_iff_strip] at hab ⊢
  intro y v heq
  have he : (fun u : ℝ => b.flip.strip (0, u)) = fun u : ℝ => b.strip (0, u) :=
    funext fun u => by rw [strip_flip, neg_zero]
  rw [he]
  exact hab y v (by rwa [strip_flip, neg_zero] at heq)

/-- Reversing the direction keeps transversality. -/
theorem IsTransverse.reverse_right {a b : Band h} (hab : a.IsTransverse b) :
    a.IsTransverse b.reverse := by
  rw [isTransverse_iff_strip] at hab ⊢
  intro y v heq
  have hl : |((0 : ℝ), -v).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => b.strip (0, u)) (-v) :=
    ((b.contMDiffAt_strip hl).comp (-v)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) v := (hasDerivAt_id v).neg
  have hcomp : curveVelocity (fun u : ℝ => b.reverse.strip (0, u)) v =
      -curveVelocity (fun u : ℝ => b.strip (0, u)) (-v) := by
    have he : (fun u : ℝ => b.reverse.strip (0, u)) = (fun u : ℝ => b.strip (0, u)) ∘ fun u => -u :=
      funext fun u => b.strip_reverse (0, u)
    rw [curveVelocity, he, (hd.hasMFDerivAt.comp v hneg.hasFDerivAt.hasMFDerivAt).mfderiv]
    show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => b.strip (0, u)) (-v))
      (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact map_neg _ _
  have hli := hab y (-v) (by rwa [strip_reverse] at heq)
  rw [hcomp]
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro s t hst
  obtain ⟨h1, h2⟩ := hli s (-t) (by rwa [neg_smul, ← smul_neg])
  exact ⟨h1, neg_eq_zero.1 h2⟩

end Band

end WaldhausenSphere
