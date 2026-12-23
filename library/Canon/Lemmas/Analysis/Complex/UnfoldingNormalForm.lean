/-
The normal form of a holomorphic function on a disc near a power.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The versal unfolding of a power

A function holomorphic on a disc and uniformly near `z ^ m` there is `φ ^ m + ∑ b j * φ ^ j`,
`j ≤ m - 2`, for exactly one small `b` and one `φ` near the identity.  This is the inverse
function theorem in the algebra of the functions continuous on the closed disc and holomorphic
inside: the derivative at the identity is invertible by Taylor's formula.

## Main definitions

* `DiscAlgebra`: the algebra.

## Main results

* `DiscAlgebra.exists_taylor`: Taylor's formula in the algebra.
* `DiscAlgebra.exists_normalForm`: the normal form and its uniqueness.
-/

open Set Metric Filter Topology

noncomputable section

/-- The functions continuous on the closed disc of radius `r` and holomorphic inside. -/
def DiscAlgebra (r : ℝ) : Subalgebra ℂ C(closedBall (0 : ℂ) r, ℂ) where
  carrier := {g | ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 r) ∧
    ∀ z : closedBall (0 : ℂ) r, G z = g z}
  mul_mem' := fun {f g} ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ =>
    ⟨fun z => F z * G z, hF.mul hG, fun z => by simp [hf, hg]⟩
  add_mem' := fun {f g} ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ =>
    ⟨fun z => F z + G z, hF.add hG, fun z => by simp [hf, hg]⟩
  algebraMap_mem' c := ⟨fun _ => c, differentiableOn_const c, fun z => rfl⟩

namespace DiscAlgebra

variable {r : ℝ}

instance : CompleteSpace (DiscAlgebra r) := by
  refine IsClosed.completeSpace_coe (hs := IsSeqClosed.isClosed fun g l hg hl => ?_)
  choose G hG hGg using hg
  obtain ⟨L, hL⟩ : ∃ L : ℂ → ℂ, ∀ z : closedBall (0 : ℂ) r, L z = l z := by
    classical
    exact ⟨fun z => if h : z ∈ closedBall (0 : ℂ) r then l ⟨z, h⟩ else 0, fun z => dif_pos z.2⟩
  refine ⟨L, ?_, hL⟩
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.1 hl
  have hloc : TendstoLocallyUniformlyOn G L atTop (ball 0 r) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hu ε hε] with n hn z hz
    have hz' : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    rw [hL ⟨z, hz'⟩, hGg n ⟨z, hz'⟩]
    exact hn ⟨z, hz'⟩
  exact hloc.differentiableOn (.of_forall hG) isOpen_ball

variable (r) in
/-- The identity function. -/
def coordinate : DiscAlgebra r :=
  ⟨⟨fun z => z, continuous_subtype_val⟩, id, differentiableOn_id, fun _ => rfl⟩

/-- The value of the identity. -/
@[simp] theorem coordinate_apply (z : closedBall (0 : ℂ) r) :
    (coordinate r : C(closedBall (0 : ℂ) r, ℂ)) z = z := rfl

/-- Dividing a function that vanishes at the centre by the coordinate stays in the algebra. -/
theorem exists_eq_add_coordinate_mul (hr : 0 < r) (g : DiscAlgebra r) :
    ∃ (c : ℂ) (h : DiscAlgebra r), g = algebraMap ℂ _ c + coordinate r * h := by
  obtain ⟨G, hG, hGg⟩ := g.2
  have h0 : DifferentiableAt ℂ G 0 :=
    hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hd : DifferentiableOn ℂ (dslope G 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).2 hG
  have hGc : ContinuousOn G (closedBall 0 r) := by
    rw [continuousOn_iff_continuous_domRestrict, show (closedBall (0 : ℂ) r).domRestrict G =
      (g : C(closedBall (0 : ℂ) r, ℂ)) from funext hGg]
    exact map_continuous _
  have hc : ContinuousOn (dslope G 0) (closedBall 0 r) :=
    (continuousOn_dslope (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr))
      ball_subset_closedBall)).2 ⟨hGc, h0⟩
  refine ⟨G 0, ⟨⟨_, hc.domRestrict⟩, dslope G 0, hd, fun z => rfl⟩,
    Subtype.ext <| ContinuousMap.ext fun z => ?_⟩
  have h := sub_smul_dslope G 0 (z : ℂ)
  simp only [sub_zero, smul_eq_mul] at h
  simp [Algebra.algebraMap_eq_smul_one, ← hGg, h]

/-- Only zero is killed by the coordinate. -/
theorem eq_zero_of_coordinate_mul (hr : 0 < r) {h : DiscAlgebra r} (h0 : coordinate r * h = 0) :
    h = 0 := by
  have hz : ∀ z : closedBall (0 : ℂ) r, (z : ℂ) ≠ 0 →
      (h : C(closedBall (0 : ℂ) r, ℂ)) z = 0 := fun z hz => by
    have := congrArg (fun g : DiscAlgebra r => (g : C(closedBall (0 : ℂ) r, ℂ)) z) h0
    simpa [hz] using this
  refine Subtype.ext <| ContinuousMap.ext fun z => ?_
  by_cases hz0 : (z : ℂ) = 0
  · obtain ⟨H, hH, hHh⟩ := h.2
    have hc : ContinuousAt H 0 :=
      (hH.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w = 0 := by
      filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds 0 hr), self_mem_nhdsWithin]
        with w hw hw0
      rw [hHh ⟨w, hw⟩]
      exact hz ⟨w, hw⟩ hw0
    rw [← hHh z, hz0]
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm))
  · exact hz z hz0

variable (r) in
/-- The derivative at the identity of the unfolding: a polynomial of degree less than `n` plus a
multiple of the `n`th power. -/
def taylorMap (n : ℕ) : DiscAlgebra r × (Fin n → ℂ) →L[ℂ] DiscAlgebra r :=
  (ContinuousLinearMap.mul ℂ (DiscAlgebra r) (coordinate r ^ n)).comp
      (ContinuousLinearMap.fst ℂ _ _) +
    ∑ j : Fin n, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
      (coordinate r ^ (j : ℕ))).comp (ContinuousLinearMap.snd ℂ _ _)

/-- The value of the map. -/
theorem taylorMap_apply (n : ℕ) (p : DiscAlgebra r × (Fin n → ℂ)) :
    taylorMap r n p = coordinate r ^ n * p.1 + ∑ j, p.2 j • coordinate r ^ (j : ℕ) := by
  simp [taylorMap]

/-- One more coefficient. -/
theorem taylorMap_succ (n : ℕ) (p : DiscAlgebra r × (Fin (n + 1) → ℂ)) :
    taylorMap r (n + 1) p = algebraMap ℂ _ (p.2 0) +
      coordinate r * taylorMap r n (p.1, fun j => p.2 j.succ) := by
  simp only [taylorMap_apply, Fin.sum_univ_succ, mul_add, Finset.mul_sum, mul_smul_comm,
    Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Algebra.algebraMap_eq_smul_one, mul_assoc]
  abel

/-- **Taylor's formula**: the map is bijective. -/
theorem exists_taylor (hr : 0 < r) (n : ℕ) : Function.Bijective (taylorMap r n) := by
  induction n with
  | zero =>
    refine ⟨fun p q h => ?_, fun g => ⟨(g, 0), by simp [taylorMap_apply]⟩⟩
    simp only [taylorMap_apply, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at h
    exact Prod.ext h (Subsingleton.elim _ _)
  | succ n ih =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun g => ?_⟩
    · rw [taylorMap_succ] at hp
      have hc : p.2 0 = 0 := by
        have := congrArg (fun g : DiscAlgebra r =>
          (g : C(closedBall (0 : ℂ) r, ℂ)) ⟨0, mem_closedBall_self hr.le⟩) hp
        simpa [Algebra.algebraMap_eq_smul_one] using this
      rw [hc, map_zero, zero_add] at hp
      have h := (injective_iff_map_eq_zero _).1 ih.1 _ (eq_zero_of_coordinate_mul hr hp)
      simp only [Prod.mk_eq_zero] at h
      exact Prod.ext h.1 (funext fun j => Fin.cases hc (fun i => congrFun h.2 i) j)
    · obtain ⟨c, h, rfl⟩ := exists_eq_add_coordinate_mul hr g
      obtain ⟨q, rfl⟩ := ih.2 h
      refine ⟨(q.1, Fin.cons c q.2), ?_⟩
      simp [taylorMap_succ]

/-- **The normal form.** A function of the algebra near the `m`th power is the unfolding by a
small parameter at an element near the identity, in one way only. -/
theorem exists_normalForm {m : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ∃ δ > 0, (∀ φ φ' : DiscAlgebra r, ∀ b b' : Fin (m - 1) → ℂ,
        ‖φ - coordinate r‖ < δ → ‖b‖ < δ → ‖φ' - coordinate r‖ < δ → ‖b'‖ < δ →
        φ ^ m + ∑ j, b j • φ ^ (j : ℕ) = φ' ^ m + ∑ j, b' j • φ' ^ (j : ℕ) → φ = φ' ∧ b = b') ∧
      ∀ ε > 0, ∃ η > 0, ∀ F : DiscAlgebra r, ‖F - coordinate r ^ m‖ < η →
        ∃ φ : DiscAlgebra r, ∃ b : Fin (m - 1) → ℂ, ‖φ - coordinate r‖ < ε ∧ ‖b‖ < ε ∧
          F = φ ^ m + ∑ j, b j • φ ^ (j : ℕ) := by
  set n := m - 1
  set f : DiscAlgebra r × (Fin n → ℂ) → DiscAlgebra r :=
    fun p => p.1 ^ m + ∑ j, p.2 j • p.1 ^ (j : ℕ) with hf
  set a : DiscAlgebra r × (Fin n → ℂ) := (coordinate r, 0)
  set L : DiscAlgebra r × (Fin n → ℂ) →L[ℂ] DiscAlgebra r :=
    (taylorMap r n).comp (((m : ℂ) • ContinuousLinearMap.id ℂ (DiscAlgebra r)).prodMap
      (ContinuousLinearMap.id ℂ (Fin n → ℂ)))
  have hfst := (ContinuousLinearMap.fst ℂ (DiscAlgebra r) (Fin n → ℂ)).hasStrictFDerivAt (x := a)
  have hsnd : ∀ j, HasStrictFDerivAt (fun p : DiscAlgebra r × (Fin n → ℂ) => p.2 j)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.snd ℂ _ _)) a := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
      (ContinuousLinearMap.snd ℂ (DiscAlgebra r) (Fin n → ℂ))).hasStrictFDerivAt
  have hd : HasStrictFDerivAt f L a := by
    refine ((hfst.pow m).add (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hsnd j).smul (hfst.pow (j : ℕ)))).congr_fderiv ?_
    ext p
    · simp [L, a, taylorMap_apply, n, Nat.cast_smul_eq_nsmul, mul_comm]
      ring
    · simp [L, a, taylorMap_apply]
  have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hbij : Function.Bijective L := (exists_taylor hr n).comp
    ⟨fun p q h => Prod.ext (smul_right_injective (DiscAlgebra r) hne (congrArg Prod.fst h))
      (congrArg Prod.snd h :),
    fun q => ⟨((m : ℂ)⁻¹ • q.1, q.2), Prod.ext (smul_inv_smul₀ hne q.1) rfl⟩⟩
  set e : (DiscAlgebra r × (Fin n → ℂ)) ≃L[ℂ] DiscAlgebra r := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hd' : HasStrictFDerivAt f (e : _ →L[ℂ] DiscAlgebra r) a :=
    hd.congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
  set Θ := hd'.toOpenPartialHomeomorph f
  have hΘ : (Θ : _ → DiscAlgebra r) = f := hd'.toOpenPartialHomeomorph_coe
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Θ.open_source.mem_nhds hd'.mem_toOpenPartialHomeomorph_source)
  refine ⟨δ, hδ, fun φ φ' b b' h1 h2 h3 h4 h => ?_, fun ε hε => ?_⟩
  · have hmem : ∀ {φ : DiscAlgebra r} {b : Fin n → ℂ}, ‖φ - coordinate r‖ < δ → ‖b‖ < δ →
        (φ, b) ∈ Θ.source := fun {φ b} hφ hb => hball (by
      rw [mem_ball_iff_norm]
      exact max_lt hφ ((congrArg (‖·‖) (sub_zero b)).trans_lt hb))
    have h' : Θ (φ, b) = Θ (φ', b') := by
      rw [hΘ]
      exact h
    exact Prod.mk.inj (Θ.injOn (hmem h1 h2) (hmem h3 h4) h')
  · have hnhds : f '' ball a ε ∈ 𝓝 (coordinate r ^ m) := by
      have hfa : f a = coordinate r ^ m := by simp [hf, a]
      rw [← hfa, ← hd'.map_nhds_eq_of_equiv]
      exact image_mem_map (ball_mem_nhds a hε)
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hnhds
    refine ⟨η, hη, fun F hF => ?_⟩
    obtain ⟨⟨φ, b⟩, hp, rfl⟩ := hηsub (mem_ball_iff_norm.2 hF)
    rw [mem_ball_iff_norm] at hp
    have hp' := max_lt_iff.1 hp
    exact ⟨φ, b, hp'.1, (congrArg (‖·‖) (sub_zero b)).symm.trans_lt hp'.2, rfl⟩

end DiscAlgebra
