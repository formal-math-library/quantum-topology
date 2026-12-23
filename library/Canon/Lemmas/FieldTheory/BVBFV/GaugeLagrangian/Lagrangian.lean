/-
The Lagrangian of a gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Extension
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.FixedForms
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Opposite
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.PairingImage
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.SmallBalls
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.AcyclicPair

/-!
# The Lagrangian of a gauge fixing

Let `K` be the operator on forms whose kernel is the propagator of a gauge fixing.  Among the fields
orthogonal to the representatives, the forms fixed by `K d` and those fixed by `K* d` are each
other's orthogonal complements: together they are a Lagrangian.

A form orthogonal to those fixed by `K d` is orthogonal to `K d a` for every form `a` with small
support in the interior, as `K d a` is smooth and fixed by `K d`.  The homotopy of the propagator
then shows that it is fixed by `K* d`.

## Main results

* `BVBFV.GaugeFixing.exists_fixedA_of_support`: forms fixed by `K d` from forms of small support.
* `BVBFV.GaugeFixing.mem_fixedB`, `BVBFV.GaugeFixing.mem_fixedA`: **the Lagrangian.**
* `BVBFV.GaugeFixing.mem_fixedA_opposite`, `BVBFV.GaugeFixing.mem_fixedB_opposite`: the opposite
  gauge fixing exchanges the two kinds of forms.
-/

open Metric Set Filter Module Manifold
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.AcyclicPair (wedgeIntegral_extDeriv)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

namespace GaugeFixing

variable {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P} {p q : ℕ} {b : P.PointForm q}
  {a : P.PointForm p}

/-- Two forms vanishing on `∂₁M` which pair alike with the derivatives of the forms vanishing on
`∂₂M` have the same derivative at the interior points. -/
theorem extDeriv_apply_eq {a' : P.PointForm p}
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (ha' : a' ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (h : ∀ i, i + p = n → ∀ β ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i,
      P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β) a =
        P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β) a')
    {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    Manifold.extDeriv (𝓡∂ (n + 1)) a x = Manifold.extDeriv (𝓡∂ (n + 1)) a' x := by
  by_cases hp : p ≤ n
  · have hi : n - p + p = n := by omega
    have h0 := apply_eq_zero_of_forall_wedgeIntegral (by omega : n - p + (p + 1) = n + 1)
      (ha.1.extDeriv.add (ha'.1.extDeriv.const_smul (-1))) P.bPart (fun κ hκ => ?_) hx
    · exact add_neg_eq_zero.1 ((congrArg _ (neg_one_smul ℝ _).symm).trans h0)
    · have h1 := wedgeIntegral_extDeriv hi ⟨κ, hκ⟩ ⟨a, ha⟩
      have h2 := wedgeIntegral_extDeriv hi ⟨κ, hκ⟩ ⟨a', ha'⟩
      have h3 := h _ hi κ hκ
      have h4 : P.wedgeIntegral κ ((-1 : ℝ) • Manifold.extDeriv (𝓡∂ (n + 1)) a') =
          -1 * P.wedgeIntegral κ (Manifold.extDeriv (𝓡∂ (n + 1)) a') :=
        integral_wedgeForms_smul_right P.orientation _ _ _
      rw [P.wedgeIntegral_add_right hκ.1 ha.1.extDeriv (ha'.1.extDeriv.const_smul (-1)), h4]
      have h5 : (-1 : ℝ) ^ (n - p) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h6 := mul_left_cancel₀ h5 (neg_injective (h1.symm.trans (h3.trans h2)))
      linarith
  · have h0 := fun a : P.PointForm (p + 1) => congrFun (eq_zero_of_finrank_lt
      (I := 𝓡∂ (n + 1)) (by rw [finrank_euclideanSpace_fin]; omega) a) x
    exact (h0 _).trans (h0 _).symm

/-- **Forms of small support.**  Every interior point has a neighbourhood such that for a smooth
form `a` which vanishes off it, `K d a` is a form fixed by `K d`. -/
theorem exists_fixedA_of_support {c : P.M} (hc : (𝓡∂ (n + 1)).IsInteriorPoint c) (p : ℕ) :
    ∃ U ∈ 𝓝 c, ∀ a : P.PointForm p, IsSmoothForm (𝓡∂ (n + 1)) a → (∀ y ∉ U, a y = 0) →
      a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p ∧ ∃ a' ∈ g.fixedA p,
        ∀ q, p + q = n + 1 → ∀ b : P.PointForm q, IsSmoothForm (𝓡∂ (n + 1)) b →
          (P.wedgeIntegral b a' : ℂ) = (-1) ^ ((n + 1) * p) *
            kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) := by
  obtain ⟨δ, hδ, hball, hs⟩ := exists_chartBall P hc
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set s := frameSignAt P c (φ c)
  have hsub : closedBall (φ c) δ ⊆ ball (φ c) (13 * δ) := closedBall_subset_ball (by linarith)
  have hUc : IsClosed (φ.symm '' closedBall (φ c) δ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm c).mono
      fun v hv => (hball v (hsub hv)).1)).isClosed
  refine ⟨φ.symm '' closedBall (φ c) δ, ?_, fun a ha ha0 => ?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) c,
      (continuousAt_extChartAt (I := 𝓡∂ (n + 1)) c).preimage_mem_nhds
        (closedBall_mem_nhds _ hδ)] with y hy hy2
    exact ⟨φ y, hy2, φ.left_inv hy⟩
  have hd0 : ∀ y ∉ φ.symm '' closedBall (φ c) δ, Manifold.extDeriv (𝓡∂ (n + 1)) a y = 0 :=
    fun y hy => (extDeriv_congr_of_eqOn (η' := 0) hUc.isOpen_compl ha0 hy).trans
      (congrFun (extDerivLinear (𝓡∂ (n + 1)) P.M p).map_zero y)
  have hsupp : ∀ v ∈ ball (φ c) (13 * δ), v ∉ closedBall (φ c) δ →
      formInChartB (𝓡∂ (n + 1)) c (Manifold.extDeriv (𝓡∂ (n + 1)) a) v = 0 := fun v hv hv' => by
    have h0 := hd0 (φ.symm v) fun ⟨v', h, h'⟩ => hv' (by
      rwa [← φ.symm.injOn (hball v' (hsub h)).1 (hball v hv).1 h'])
    exact (congrArg (fun β : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p + 1)]→L[ℝ] ℝ =>
      β.compContinuousLinearMap _) h0).trans (ContinuousAlternatingMap.ext fun _ => rfl)
  set κ : P.PointForm p :=
    kernelImage g.propagator p (Manifold.extDeriv (𝓡∂ (n + 1)) a) c δ with hκ
  have hκs : IsSmoothForm (𝓡∂ (n + 1)) κ :=
    isSmoothForm_kernelImage g.isPropagator.1 ha.extDeriv hδ hball hsupp p
  have hκb : ∀ z ∈ P.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl κ z = 0 := fun z hz =>
    pullback_kernelImage_eq_zero (g.isPropagator.2.1 z hz) fun v hv => hball v (hsub hv)
  have hK : ∀ q, p + q = n + 1 → ∀ b : P.PointForm q, IsSmoothForm (𝓡∂ (n + 1)) b →
      kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
        ((s * P.wedgeIntegral b κ : ℝ) : ℂ) := fun q hpq b hb =>
    kernelPairing_eq_wedgeIntegral (by omega) g.isPropagator.1 hb ha.extDeriv hδ hball hd0 hs
  have ha' : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p := by
    refine ⟨ha, fun z _ => ?_⟩
    have h0 := ha0 (P.incl z) fun ⟨v, hv, h⟩ =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (isInteriorPoint_symm_of_pos (hball v (hsub hv)).1 (hball v (hsub hv)).2)
        (P.isBoundary.2.2.1.le ⟨z, h.symm⟩)
    exact (congrArg (fun β : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ =>
      β.compContinuousLinearMap _) h0).trans (ContinuousAlternatingMap.ext fun _ => rfl)
  set t : ℝ := (-1) ^ ((n + 1) * p) * s with ht
  have hmem : t • κ ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p :=
    Submodule.smul_mem _ _ ⟨hκs, hκb⟩
  have hB : ∀ q, p + q = n + 1 → ∀ b : P.PointForm q, IsSmoothForm (𝓡∂ (n + 1)) b →
      (P.wedgeIntegral b (t • κ) : ℂ) = (-1) ^ ((n + 1) * p) *
        kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) := fun q hpq b hb => by
    rw [hK q hpq b hb, show P.wedgeIntegral b (t • κ) = t * P.wedgeIntegral b κ from
      integral_wedgeForms_smul_right P.orientation t b κ, ht]
    push_cast
    ring
  refine ⟨ha', t • κ, ⟨hmem, fun q hpq b hb => ?_⟩, hB⟩
  rw [hB q hpq b hb.1, kernelPairing_congr _ (fun _ _ => rfl) fun x hx =>
    extDeriv_apply_eq hmem ha' (fun i hi β hβ => ?_) hx]
  have hβ' := QuantisationTheory.BVBFV.AcyclicPair.extDeriv_mem_relativeForms
    P.isClopen_aPart.compl ⟨β, hβ⟩
  have hi' : p + (i + 1) = n + 1 := by omega
  have hW := homotopy_of_orthogonal (g := g) hi' hβ' ha' fun x y => by
    have h1 := wedgeIntegral_extDeriv hi ⟨β, hβ⟩ (g.repA p x).1
    rw [P.extDeriv_eq_zero (g.repA p x), P.wedgeIntegral_eq_zero_right _ rfl, mul_zero,
      neg_zero] at h1
    exact (congrArg (· * _) h1).trans (zero_mul _)
  rw [extDeriv_extDeriv hβ.1, kernelPairing_zero_left, zero_add] at hW
  have h1 := hB _ hi' _ hβ'.1
  have key : ∀ {Y B B' r s u : ℂ}, r * Y = -u * B → B' = s * Y → r * s = -u →
      u * u = 1 → r * r = 1 → B' = B := fun {Y B B' r s u} hW h1 hs hu hr => by
    linear_combination h1 - u * hW + B * hu + Y * r * hs - Y * s * hr
  exact_mod_cast key hW h1 (homotopy_sign hi') (pow_mul_pow_eq_one _ (by norm_num))
    (pow_mul_pow_eq_one _ (by norm_num))

/-- **The forms fixed by `K* d` are all those orthogonal to the representatives and to the forms
fixed by `K d`.** -/
theorem mem_fixedB (hpq : p + q = n + 1)
    (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (h1 : ∀ x, P.wedgeIntegral b (g.repA p x).1.1 = 0)
    (h2 : ∀ a ∈ g.fixedA p, P.wedgeIntegral b a = 0) : b ∈ g.fixedB q := by
  refine ⟨hb, fun p' hp' a ha => ?_⟩
  obtain rfl : p' = p := by omega
  have hu : (-1 : ℂ) ^ (n * p') * (-1) ^ (n * p') = 1 := pow_mul_pow_eq_one _ (by norm_num)
  rw [kernelPairing_eq_of_local g.isPropagator.1 (by omega) hb.1.extDeriv hb.1 (-(-1) ^ (n * p'))
    (fun c hc => ?_) ha.1]
  · linear_combination (P.wedgeIntegral b a : ℂ) * hu
  · obtain ⟨U, hU, h⟩ := exists_fixedA_of_support (g := g) hc p'
    refine ⟨U, hU, fun a ha ha0 => ?_⟩
    obtain ⟨ha', a', hfix, hB⟩ := h a ha ha0
    have hW := homotopy_of_orthogonal (g := g) hpq hb ha' fun x y => by rw [h1, zero_mul]
    have h3 := hB q hpq b hb.1
    rw [h2 a' hfix, Complex.ofReal_zero] at h3
    rwa [(mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ (by norm_num)), mul_zero,
      add_zero] at hW

/-- The signs that occur when the two kinds of forms are exchanged. -/
theorem opposite_sign (hpq : p + q = n + 1) :
    (-1 : ℂ) ^ ((n + 1) * q) * (-1) ^ (p * n + p * (q + 1) + n * (q + 1)) =
      -(-1) ^ (n * p) * (-1) ^ (p * q) := by
  rw [← pow_add, show (n + 1) * q + (p * n + p * (q + 1) + n * (q + 1)) =
      2 * (n * q) + n + (p + q) + (n * p + p * q) by ring, hpq,
    show 2 * (n * q) + n + (n + 1) + (n * p + p * q) =
      2 * (n * q + n) + 1 + (n * p + p * q) by ring, pow_add, Odd.neg_one_pow ⟨_, rfl⟩, pow_add]
  ring

/-- The forms fixed by `K* d` are those fixed by `K d` for the opposite gauge fixing. -/
theorem mem_fixedA_opposite : b ∈ g.opposite.fixedA q ↔ b ∈ g.fixedB q := by
  have key : ∀ {p : ℕ} (_ : p + q = n + 1) (a : P.PointForm p),
      (-1) ^ ((n + 1) * q) * kernelPairing P.opposite g.opposite.propagator a
        (Manifold.extDeriv (𝓡∂ (n + 1)) b) = P.opposite.wedgeIntegral a b ↔
      -(-1) ^ (n * p) * kernelPairing P g.propagator (Manifold.extDeriv (𝓡∂ (n + 1)) b) a =
        P.wedgeIntegral b a := by
    intro p hpq a
    rw [show kernelPairing P.opposite g.opposite.propagator a (Manifold.extDeriv (𝓡∂ (n + 1)) b) = _
      from kernelPairing_opposite P g.propagator (Manifold.extDeriv (𝓡∂ (n + 1)) b) a,
      show P.opposite.wedgeIntegral a b = _ from P.wedgeIntegral_comm hpq a b, ← mul_assoc,
      opposite_sign hpq]
    push_cast
    exact ⟨fun h => mul_left_cancel₀ (pow_ne_zero (p * q) (by norm_num : (-1 : ℂ) ≠ 0))
      (by linear_combination h), fun h => by linear_combination (-1) ^ (p * q) * h⟩
  have hpart : P.opposite.bPart = P.aPart := compl_compl P.aPart
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [hpart, add_comm q p]
  exact forall_congr' fun hpq => forall₂_congr fun a _ => key hpq a

/-- The signs for the other kind of forms. -/
theorem opposite_sign' (hpq : p + q = n + 1) :
    -(-1 : ℂ) ^ (n * q) * (-1) ^ ((p + 1) * n + (p + 1) * q + n * q) =
      (-1) ^ ((n + 1) * p) * (-1) ^ (p * q) := by
  rw [neg_mul, ← pow_add, ← pow_add, ← mul_neg_one, ← pow_succ,
    show n * q + ((p + 1) * n + (p + 1) * q + n * q) + 1 =
      2 * (n * q) + n * p + p * q + q + (n + 1) by ring, ← hpq,
    show 2 * (n * q) + n * p + p * q + q + (p + q) =
      2 * (n * q + q) + ((n + 1) * p + p * q) by ring, pow_add, Even.neg_one_pow ⟨_, two_mul _⟩,
    one_mul, hpq]

/-- The forms fixed by `K d` are those fixed by `K* d` for the opposite gauge fixing. -/
theorem mem_fixedB_opposite : a ∈ g.opposite.fixedB p ↔ a ∈ g.fixedA p := by
  have key : ∀ {q : ℕ} (_ : p + q = n + 1) (b : P.PointForm q),
      -(-1) ^ (n * q) * kernelPairing P.opposite g.opposite.propagator
        (Manifold.extDeriv (𝓡∂ (n + 1)) a) b = P.opposite.wedgeIntegral a b ↔
      (-1) ^ ((n + 1) * p) * kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
        P.wedgeIntegral b a := by
    intro q hpq b
    rw [show kernelPairing P.opposite g.opposite.propagator (Manifold.extDeriv (𝓡∂ (n + 1)) a) b = _
      from kernelPairing_opposite P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a),
      show P.opposite.wedgeIntegral a b = _ from P.wedgeIntegral_comm hpq a b, ← mul_assoc,
      opposite_sign' hpq]
    push_cast
    exact ⟨fun h => mul_left_cancel₀ (pow_ne_zero (p * q) (by norm_num : (-1 : ℂ) ≠ 0))
      (by linear_combination h), fun h => by linear_combination (-1) ^ (p * q) * h⟩
  have hpart : P.opposite.bPart = P.aPart := compl_compl P.aPart
  refine and_congr (by rw [hpart]) (forall_congr' fun q => ?_)
  rw [add_comm q p]
  exact forall_congr' fun hpq => forall₂_congr fun b _ => key hpq b

/-- **The forms fixed by `K* d` are orthogonal to the representatives.** -/
theorem wedgeIntegral_fixedB_repA (hpq : p + q = n + 1) (hb : b ∈ g.fixedB q)
    (x : P.cohomologyA p) : P.wedgeIntegral b (g.repA p x).1.1 = 0 := by
  have h := wedgeIntegral_repB_fixedA (g := g.opposite) (by omega : q + p = n + 1)
    (mem_fixedA_opposite.2 hb) (classOfEq P.aPart_eq_opposite_bPart p x)
  rw [P.wedgeIntegral_comm (by omega : q + p = n + 1),
    ← repOfEq_classOfEq P.aPart_eq_opposite_bPart g.repA p x]
  exact (congrArg _ h).trans (mul_zero _)

/-- **The forms fixed by `K d` are all those orthogonal to the representatives and to the forms
fixed by `K* d`.** -/
theorem mem_fixedA (hpq : p + q = n + 1)
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (h1 : ∀ y, P.wedgeIntegral (g.repB q y).1.1 a = 0)
    (h2 : ∀ b ∈ g.fixedB q, P.wedgeIntegral b a = 0) : a ∈ g.fixedA p := by
  have hpart : P.opposite.bPart = P.aPart := compl_compl P.aPart
  have hcomm : ∀ b : P.PointForm q, P.wedgeIntegral b a = 0 → P.opposite.wedgeIntegral a b = 0 :=
    fun b h => (P.wedgeIntegral_comm hpq a b).trans ((congrArg _ h).trans (mul_zero _))
  exact mem_fixedB_opposite.1 (mem_fixedB (g := g.opposite) (by omega : q + p = n + 1)
    (by rw [hpart]; exact ha) (fun y => hcomm _ (h1 y)) fun b hb =>
      hcomm b (h2 b (mem_fixedA_opposite.1 hb)))

end GaugeFixing

end BVBFV
