/-
The sign of a change of frame along a path of changes that are constant at late times.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ConstantFrames

/-!
# Paths of changes

Where a change of frame is joined, through changes that are real on the edges and agree at late
times, to one with constant values on the edges, two normalised systems of signs agree through it.

## Main definitions

* `FarFloer.Signs.IsChangePath`: a path of changes that starts at one and is one at late times.

## Main results

* `FarFloer.Signs.IsChangePath.hasChangeSign`: the path keeps the sign of a change.
* `FarFloer.Signs.hasChangeSign_one_of_path`: two normalised systems agree through a change that
  is joined to one with constant values on the edges.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b a' b' : Fin d → ℝ} {L : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {T σ : ℝ} {E S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l r : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A smooth path of invertible complex linear fields that keep the real vectors on the edges, one
at the start and after the time `T`. -/
structure IsChangePath (L : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ L (Icc (0 : ℝ) 1 ×ˢ strip)
  isUnit : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (L (σ, p))
  commute : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, Commute (L (σ, p)) (Gauge.mulI d)
  mem_realVectors : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
    ∀ v ∈ realVectors d, L (σ, p) v ∈ realVectors d
  late : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T < |p.2| → L (σ, p) = 1
  start : ∀ p ∈ strip, L (0, p) = 1

namespace IsChangePath

variable (hL : IsChangePath L T)
include hL

/-- A member is a change with the limit one at the ends. -/
theorem isRealChange (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsRealChange (fun p => L (σ, p)) (fun _ => 1) fun _ => 1 := by
  have h : ∀ ε : ℤˣ, EndLimit (fun p => L (σ, p)) (fun _ => 1) ε := fun ε => by
    refine (EndLimit.const 1 ε).congr (T₀ := T + 1) fun p hp hT => hL.late σ hσ p hp ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hT
      linarith [le_abs_self p.2]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      linarith [neg_le_abs p.2]
  exact ⟨hL.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨hσ, hp⟩,
    hL.isUnit σ hσ, hL.commute σ hσ, hL.mem_realVectors σ hσ, h _, h _, fun _ _ => isUnit_one,
    fun _ _ => isUnit_one⟩

/-- A member after a change. -/
theorem isRealChange_mul (hE : IsRealChange E l r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsRealChange (fun p => E p * L (σ, p)) l r := by
  have h := hL.isRealChange hσ
  exact ⟨hE.contDiffOn.mul h.contDiffOn, fun p hp => (hE.isUnit p hp).mul (h.isUnit p hp),
    fun p hp => (hE.commute p hp).mul_left (h.commute p hp),
    fun p hp he v hv => hE.mem_realVectors p hp he _ (h.mem_realVectors p hp he v hv),
    (hE.left.mul h.left).congr_limit fun _ _ => (mul_one _).symm,
    (hE.right.mul h.right).congr_limit fun _ _ => (mul_one _).symm, hE.isUnit_left,
    hE.isUnit_right⟩

/-- The members are bounded. -/
theorem exists_bound (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ C, ∀ p ∈ strip, ‖L (σ, p)‖ ≤ C :=
  ((hL.isRealChange hσ).hasBoundedDeriv.2 0).imp fun C hC p hp => by simpa using hC p hp

/-- The inverses of the members are bounded. -/
theorem exists_bound_inverse (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ C, ∀ p ∈ strip, ‖Ring.inverse (L (σ, p))‖ ≤ C :=
  ((hL.isRealChange hσ).hasBoundedDeriv_inverse.2 0).imp fun C hC p hp => by simpa using hC p hp

/-- The path is uniformly continuous. -/
theorem isSupContinuous : IsSupContinuous (fun σ p => L (σ, p)) (Icc 0 1) :=
  isSupContinuous_of_static hL.contDiffOn.continuousOn hL.late

/-- The inverses are uniformly continuous. -/
theorem isSupContinuous_inverse :
    IsSupContinuous (fun σ p => Ring.inverse (L (σ, p))) (Icc 0 1) :=
  hL.isSupContinuous.inverse hL.isUnit fun _ hσ => hL.exists_bound_inverse hσ

/-- The potentials after the members, continuous along the path. -/
theorem exists_potentials (hS : IsPotential a b S) :
    ∃ P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ σ ∈ Icc (0 : ℝ) 1, IsPotential a b (P σ) ∧ Intertwines (P σ) S fun p => L (σ, p)) ∧
      EqOn (P 0) S strip ∧ IsSupContinuous P (Icc 0 1) := by
  set D : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun σ => dbarField fun p => L (σ, p)
  have hD : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T < |p.2| → D σ p = 0 := fun σ hσ p hp hT => by
    have hev : (fun q => L (σ, q)) =ᶠ[𝓝[strip] p] fun _ => 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_const
        (continuous_abs.comp continuous_snd)).mem_nhds hT)] with q hq hqT
      exact hL.late σ hσ q hq hqT
    simp [D, dbarField, hev.fderivWithin_eq (hev.eq_of_nhdsWithin hp)]
  refine ⟨fun σ p => Ring.inverse (L (σ, p)) * (D σ p + S p * L (σ, p)), fun σ hσ => ?_,
    fun p hp => ?_, ?_⟩
  · have h := hL.isRealChange hσ
    have hlate : ∀ p ∈ strip, T < |p.2| →
        Ring.inverse (L (σ, p)) * (D σ p + S p * L (σ, p)) = S p := fun p hp hT => by
      rw [hL.late σ hσ p hp hT, hD σ hσ p hp hT, Ring.inverse_one, one_mul, mul_one, zero_add]
    refine ⟨isPotential_of_endLimits (h.contDiffOn_inverse.mul ((contDiffOn_dbarField
      h.contDiffOn).add (hS.contDiffOn.mul h.contDiffOn))) ?_ ?_, h.contDiffOn, h.commute,
      fun p hp => ?_⟩
    · refine hS.endLimit_left.congr (T₀ := T + 1) fun p hp hT => hlate p hp ?_
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      linarith [neg_le_abs p.2]
    · refine hS.endLimit_right.congr (T₀ := T + 1) fun p hp hT => hlate p hp ?_
      simp only [Units.val_one, Int.cast_one, one_mul] at hT
      linarith [le_abs_self p.2]
    · rw [← mul_assoc, Ring.mul_inverse_cancel _ (h.isUnit p hp), one_mul]
  · have h1 : EqOn (fun x => L (0, x)) (fun _ => 1) strip := hL.start
    have h0 : D 0 p = 0 := by simp [D, dbarField, fderivWithin_congr h1 (h1 hp)]
    beta_reduce
    rw [hL.start p hp, h0, Ring.inverse_one, one_mul, mul_one, zero_add]
  · have hd := isSupContinuous_fderivWithin_of_static hL.contDiffOn hL.late
    have hbd : ∀ v : ℝ × ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip,
        ‖fderivWithin ℝ (fun q => L (σ, q)) strip p v‖ ≤ C := fun v σ hσ => by
      obtain ⟨C, hC⟩ := (hL.isRealChange hσ).hasBoundedDeriv.2 1
      refine ⟨C * ‖v‖, fun p hp => ((fderivWithin ℝ (fun q => L (σ, q)) strip p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
      have := hC p hp
      rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this
    refine hL.isSupContinuous_inverse.mul (((hd (1, 0)).add ((isSupContinuous_const
      fun _ => Gauge.mulI d).mul (hd (0, 1)) (fun _ _ => ⟨_, fun _ _ => le_rfl⟩) (hbd _))).add
      ((isSupContinuous_const S).mul hL.isSupContinuous (fun _ _ => hS.exists_bound)
        fun _ hσ => hL.exists_bound hσ)) (fun _ hσ => hL.exists_bound_inverse hσ) fun σ hσ => ?_
    obtain ⟨C, hC⟩ := hL.exists_bound hσ
    obtain ⟨C', hC'⟩ := hS.exists_bound
    obtain ⟨C₁, hC₁⟩ := hbd (1, 0) σ hσ
    obtain ⟨C₂, hC₂⟩ := hbd (0, 1) σ hσ
    refine ⟨C₁ + ‖Gauge.mulI d‖ * C₂ + |C'| * C, fun p hp => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hC₁ p hp)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC₂ p hp) (norm_nonneg _)))))
      ((norm_mul_le _ _).trans (mul_le_mul ((hC' p hp).trans (le_abs_self _)) (hC p hp)
        (norm_nonneg _) (abs_nonneg _))))

variable {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The path keeps the sign of a change.** -/
theorem hasChangeSign (hE : IsRealChange E l r) (ha : IsGeneric a) (hb : IsGeneric b)
    (ha' : IsGeneric a') (hb' : IsGeneric b') (hS : IsPotential a b S) (hS' : IsPotential a' b' S')
    (hi : Intertwines S' S E) (hs : IsModelSign a b sgn) (hs' : IsModelSign a' b' sgn') {η : ℤ}
    (h : HasChangeSign a b a' b' (fun p => E p * L (1, p)) sgn sgn' η) :
    HasChangeSign a b a' b' E sgn sgn' η := by
  obtain ⟨P, hP, hP0, hPc⟩ := hL.exists_potentials hS'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨f, hf⟩ := (realisation d).exists_framing ((stripModel d).realises _ _ _ ha hb hS)
    ((stripModel d).isFredholm _ _ _ ha hb hS)
  replace hf : IsModelFraming f S := hf
  have hg := hE.isModelFraming ha hb hS hi hf
  refine hE.hasChangeSign_of_eq ha hb hS ha' hb' hS' hi hs hs' hf ?_
  rw [← h S (P 1) f hS (hP 1 h11).1 ((hP 1 h11).2.comp hi) hf]
  set g := changeBorder E (fun p => Ring.inverse (E p)) f with hg'
  have key := hs'.fieldMul_eq ha' hb' (fun σ hσ => (hP σ hσ).1) hPc hL.isSupContinuous
    hL.isSupContinuous_inverse g hg.1 hg.2.1 fun σ hσ =>
      (hL.isRealChange hσ).isModelFraming ha' hb' hS' (hP σ hσ).2 hg
  have e0 : changeBorder (fun p => L (0, p)) (fun p => Ring.inverse (L (0, p))) g = g := by
    rw [changeBorder_congr (G := fun _ => 1) (H := fun _ => 1) hg.1 hg.2.1 hL.start fun p hp => by
      rw [hL.start p hp, Ring.inverse_one]]
    exact transport_id g
  have e1 : changeBorder (fun p => L (1, p)) (fun p => Ring.inverse (L (1, p))) g =
      changeBorder (fun p => E p * L (1, p)) (fun p => Ring.inverse (E p * L (1, p))) f := by
    rw [hg', changeBorder, transport_transport]
    refine (changeBorder_congr (G := fun p => E p * L (1, p))
      (H := fun p => Ring.inverse (L (1, p)) * Ring.inverse (E p)) hf.1 hf.2.1 (fun _ _ => rfl)
      fun p hp => ?_).symm
    obtain ⟨u, hu⟩ := hE.isUnit p hp
    obtain ⟨v, hv⟩ := hL.isUnit 1 h11 p hp
    beta_reduce
    rw [← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  rw [← e1]
  exact ((hs'.congr ha' hb' hS' hP0 hg).symm.trans (congrArg (sgn' (P 0)) e0.symm)).trans key.symm

end IsChangePath

/-- **Joined to constant frames.**  Two normalised systems of signs agree through a change that a
path joins to one with the values of the change at a crossing on the edges. -/
theorem hasChangeSign_one_of_path [NeZero d] {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {k : ℤ}
    {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsSignSystem sgn)
    (hn : IsNormalised sgn) (hs' : IsSignSystem sgn') (hn' : IsNormalised sgn') (ha : IsGeneric a)
    (ha' : IsGeneric a') (hC : IsUnit C) (hI : Commute C (Gauge.mulI d))
    (hE : IsRealChange E (turnedChange a a' C) (turnedChange (shiftEnd k a) (shiftEnd k a') C))
    (hL : IsChangePath L T)
    (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → E q * L (1, q) = turnedChange a a' C q.1)
    (hS : IsPotential a (shiftEnd k a) S) (hS' : IsPotential a' (shiftEnd k a') S')
    (hi : Intertwines S' S E) :
    HasChangeSign a (shiftEnd k a) a' (shiftEnd k a') E (sgn a (shiftEnd k a))
      (sgn' a' (shiftEnd k a')) 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb := isGeneric_shiftEnd k ha
  have hb' := isGeneric_shiftEnd k ha'
  obtain ⟨P, hP, -⟩ := hL.exists_potentials hS'
  have hE₁ := hL.isRealChange_mul hE h1
  refine hL.hasChangeSign hE ha hb ha' hb' hS hS' hi (hs.isModelSign a _ ha hb)
    (hs'.isModelSign a' _ ha' hb') ?_
  refine hasChangeSign_one_of_const hs hs' ha ha' hC hI (fun s hse v hv => ?_) hn hn' hE₁ he hS
    (hP 1 h1).1 ((hP 1 h1).2.comp hi)
  have hq : ((s, 0) : ℝ × ℝ) ∈ strip := by
    rcases hse with rfl | rfl
    · exact ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    · exact ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  rw [← he (s, 0) hq hse]
  exact hE₁.mem_realVectors (s, 0) hq hse v hv

end FarFloer.Signs

end
