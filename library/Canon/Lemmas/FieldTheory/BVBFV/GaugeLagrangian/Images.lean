/-
The gauge-fixing Lagrangian as the image of a contraction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Lagrangian

/-!
# The Lagrangian of a gauge fixing is the image of its contraction

The propagator of a gauge fixing is the kernel of an operator `K` on forms, a contraction onto the
representatives `χ`.  Its Lagrangian consists of the forms fixed by `K d` and of those fixed by
`K* d`.  If `K ∘ K = 0` and `K χ = 0`, these are the images of `K` and of its adjoint `K*`.

Indeed let `a = K c`.  The homotopy of `K` says that `K d c = c - π c - d a`, where `π` is the
projection on the representatives.  This form is smooth, so that `K` sends it to zero, and
`K d a = K c = a`.

## Main definitions

* `BVBFV.GaugeFixing.IsImage g c a`, `BVBFV.GaugeFixing.IsAdjointImage g c b`: `a = K c`,
  `b = K* c`.
* `BVBFV.GaugeFixing.HasSideConditions g`: `K ∘ K = 0` and `K χ = 0`.

## Main results

* `BVBFV.GaugeFixing.mem_fixedA_iff_exists_isImage`,
  `BVBFV.GaugeFixing.mem_fixedB_iff_exists_isAdjointImage`: **the Lagrangian is `im K ⊕ im K*`.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Manifold
open scoped Manifold ContDiff
open QuantisationTheory.BVBFV.AcyclicPair (wedgeIntegral_extDeriv extDeriv_mem_relativeForms)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p q : ℕ}

/-- The pairing through a kernel is linear in the second form. -/
theorem kernelPairing_add_smul {η : P.PairForm n} (hη : IsSmoothOnTwoPoints P η)
    {b : P.PointForm q} {a a' : P.PointForm p} (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (ha' : IsSmoothForm (𝓡∂ (n + 1)) a') (r : ℝ) :
    kernelPairing P η b (a + r • a') = kernelPairing P η b a + r * kernelPairing P η b a' := by
  have hF : ∀ {c : P.PointForm p}, IsSmoothForm (𝓡∂ (n + 1)) c → ∀ s : ℂ,
      IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
        s * (wedgeValue (valueList (kernelData P η) (kernelFactors P b c) x y) w : ℂ) :=
    fun hc s => isConfigurationIntegrable_regular (G := kernelData P η) rfl hη _
      (isRegular_kernelFactors hb hc) s
  have h1 := configurationIntegral_add (hF ha 1) (hF ha' r)
  simp only [one_mul] at h1
  refine Eq.trans ?_ (h1.trans (congrArg _ (configurationIntegral_mul_left _ _ _ _)))
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  let D := configurationPointDeriv (n := n) (k := 2) P.incl y (Sum.inl 1)
  let A : ∀ c : P.PointForm p, _ := fun c =>
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from c (x 1)).compContinuousLinearMap D
  refine congrArg Complex.ofReal ((wedgeValue_add [_, _] [] (A a) (r • A a') w).trans ?_)
  exact congrArg _ (wedgeValue_smul [_, _] [] r (A a') w)

namespace GaugeFixing

variable (g : GaugeFixing P)

/-- The form `a` is the image `K c` of `c`, for the operator `K` whose kernel is the propagator: the
integrals `∫ b ∧ a` are those of `b ∧ K c`, for the forms `b` that vanish on `∂₂M`. -/
def IsImage (c : P.PointForm (p + 1)) (a : P.PointForm p) : Prop :=
  ∀ q, p + q = n + 1 → ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
    (-1) ^ ((n + 1) * p) * kernelPairing P g.propagator b c = P.wedgeIntegral b a

/-- The form `b` is the image `K* c` of `c`, for the adjoint of the operator `K` whose kernel is the
propagator. -/
def IsAdjointImage (c : P.PointForm (q + 1)) (b : P.PointForm q) : Prop :=
  ∀ p, p + q = n + 1 → ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
    -(-1) ^ (n * p) * kernelPairing P g.propagator c a = P.wedgeIntegral b a

/-- The operator `K` whose kernel is the propagator satisfies `K ∘ K = 0`, and vanishes on the
representatives. -/
structure HasSideConditions : Prop where
  /-- `K (K c) = 0`. -/
  isImage_zero : ∀ {p : ℕ} {c : P.PointForm (p + 2)} {a : P.PointForm (p + 1)},
    c ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 2) →
    a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1) →
      g.IsImage c a → g.IsImage a (0 : P.PointForm p)
  /-- `K χ = 0`. -/
  isImage_rep : ∀ {p : ℕ} (x : P.cohomologyA (p + 1)),
    g.IsImage (g.repA (p + 1) x).1.1 (0 : P.PointForm p)

variable {g}

/-- The integral of a form against the representative of a combination of classes. -/
theorem wedgeIntegral_repA_sum {b : P.PointForm q} (hb : IsSmoothForm (𝓡∂ (n + 1)) b) {ι : Type*}
    (s : Finset ι) (r : ι → ℝ) (e : ι → P.cohomologyA p) :
    P.wedgeIntegral b (g.repA p (∑ j ∈ s, r j • e j)).1.1 =
      ∑ j ∈ s, P.wedgeIntegral b (g.repA p (e j)).1.1 * r j := by
  let L : P.cohomologyA p →ₗ[ℝ] ℝ :=
    { toFun := fun x => P.wedgeIntegral b (g.repA p x).1.1
      map_add' := fun x y => (congrArg (fun α : P.closedA p => P.wedgeIntegral b α.1.1)
        (map_add (g.repA p) x y)).trans
          (P.wedgeIntegral_add_right hb (g.repA p x).1.2.1 (g.repA p y).1.2.1)
      map_smul' := fun c x => (congrArg (fun α : P.closedA p => P.wedgeIntegral b α.1.1)
        (map_smul (g.repA p) c x)).trans (integral_wedgeForms_smul_right P.orientation c b _) }
  exact (map_sum L _ _).trans
    (Finset.sum_congr rfl fun j _ => (map_smul L _ _).trans (mul_comm _ _))

/-- An image `K c` is fixed by `K d`. -/
theorem mem_fixedA_of_isImage (hs : g.HasSideConditions) {c : P.PointForm (p + 1)}
    {a : P.PointForm p} (hc : c ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1))
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) (h : g.IsImage c a) :
    a ∈ g.fixedA p := by
  refine ⟨ha, fun q hpq b hb => ?_⟩
  rw [← h q hpq b hb]
  refine congrArg _ ?_
  by_cases hp : p ≤ n
  swap
  · have h0 := fun c : P.PointForm (p + 1) => eq_zero_of_finrank_lt (I := 𝓡∂ (n + 1))
      (by rw [finrank_euclideanSpace_fin]; omega) c
    rw [h0 c, h0 (Manifold.extDeriv (𝓡∂ (n + 1)) a)]
  have hi : n - p + p = n := by omega
  set i := n - p
  obtain ⟨k, e, f, hef⟩ := g.exists_dualBases (p := p + 1) (q := i) (by omega)
  let x : P.cohomologyA (p + 1) := ∑ j, P.wedgeIntegral (g.repB i (f j)).1.1 c • e j
  have hda := extDeriv_mem_relativeForms P.isClopen_aPart ⟨a, ha⟩
  have hdc := extDeriv_mem_relativeForms P.isClopen_aPart ⟨c, hc⟩
  set χ := (g.repA (p + 1) x).1
  let ε : P.PointForm (p + 1) :=
    c + (-1 : ℝ) • χ.1 + (-1 : ℝ) • Manifold.extDeriv (𝓡∂ (n + 1)) a
  have hcχ : c + (-1 : ℝ) • χ.1 ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1) :=
    Submodule.add_mem _ hc (Submodule.smul_mem _ _ χ.2)
  have hε : ε ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1) :=
    Submodule.add_mem _ hcχ (Submodule.smul_mem _ _ hda)
  have hsm : ∀ {m : ℕ} (β : P.PointForm m) (r : ℝ) (α : P.PointForm (p + 1)),
      P.wedgeIntegral β (r • α) = r * P.wedgeIntegral β α := fun β r α =>
    integral_wedgeForms_smul_right P.orientation r β α
  have hI : g.IsImage (Manifold.extDeriv (𝓡∂ (n + 1)) c) ε := fun i' hi' β hβ => by
    obtain rfl : i = i' := by omega
    have hdβ := extDeriv_mem_relativeForms P.isClopen_aPart.compl ⟨β, hβ⟩
    have W := kernelPairing_homotopy g.isPropagator (g.classA_repA (p + 1)) (g.classB_repB i) hβ hc
      hi' hef
    have S := h (i + 1) (by omega) _ hdβ
    have T := wedgeIntegral_extDeriv hi ⟨β, hβ⟩ ⟨a, ha⟩
    have L := wedgeIntegral_repA_sum (g := g) hβ.1 Finset.univ
      (fun j => P.wedgeIntegral (g.repB i (f j)).1.1 c) e
    have E : P.wedgeIntegral β ε = P.wedgeIntegral β c + -1 * P.wedgeIntegral β χ.1 +
        -1 * P.wedgeIntegral β (Manifold.extDeriv (𝓡∂ (n + 1)) a) := by
      rw [← hsm, ← hsm, P.wedgeIntegral_add_right hβ.1 hcχ.1 (hda.1.const_smul (-1)),
        P.wedgeIntegral_add_right hβ.1 hc.1 (χ.2.1.const_smul (-1))]
    rw [← L] at W
    rw [T] at S
    rw [E]
    have key : ∀ {X Y B C D r s u v w : ℂ}, X + r * Y = -u * (B - C) → v * X = -(w * D) →
        r * s = -u → u * v * w = 1 → u * u = 1 → v * v = 1 → r * r = 1 →
          s * Y = B + -1 * C + -1 * D := fun {X Y B C D r s u v w} hW hS hrs huvw hu hv hr => by
      linear_combination s * r * hW - s * Y * hr - X * hrs - (B - C) * u * hrs + (B - C) * hu +
        u * v * hS - u * X * hv - D * huvw
    push_cast at W S ⊢
    refine key W S (homotopy_sign hi') ?_ (pow_mul_pow_eq_one _ (by norm_num))
      (pow_mul_pow_eq_one _ (by norm_num)) (pow_mul_pow_eq_one _ (by norm_num))
    rw [← pow_add, ← pow_add]
    refine Even.neg_one_pow ⟨n * p + n, ?_⟩
    linear_combination hi
  have hz : ∀ {α : P.PointForm (p + 1)}, g.IsImage α (0 : P.PointForm p) →
      kernelPairing P g.propagator b α = 0 := fun {α} hα => by
    have h0 := hα q hpq b hb
    rw [P.wedgeIntegral_eq_zero_right _ rfl, Complex.ofReal_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
  have h0 := hz (hs.isImage_zero hdc hε hI)
  rw [kernelPairing_add_smul g.isPropagator.1 hb.1 hcχ.1 hda.1,
    kernelPairing_add_smul g.isPropagator.1 hb.1 hc.1 χ.2.1, hz (hs.isImage_rep x)] at h0
  push_cast at h0
  linear_combination -h0

/-- An image `K* c` is fixed by `K* d`. -/
theorem mem_fixedB_of_isAdjointImage (hs : g.HasSideConditions) {c : P.PointForm (q + 1)}
    {b : P.PointForm q} (hc : c ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q + 1))
    (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q) (h : g.IsAdjointImage c b) :
    b ∈ g.fixedB q := by
  refine ⟨hb, fun p hpq => (?_ : b ∈ g.fixedB q).2 p hpq⟩
  -- `c` pairs with zero with each form that `K` sends to zero
  have key : ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
      (∀ p' (h : p = p' + 1), g.IsImage (h ▸ a) (0 : P.PointForm p')) →
        P.wedgeIntegral b a = 0 := by
    intro a ha h0
    have h1 := h p hpq a ha
    have h2 : kernelPairing P g.propagator c a = 0 := by
      cases p with
      | zero =>
        rw [eq_zero_of_finrank_lt (I := 𝓡∂ (n + 1)) (by rw [finrank_euclideanSpace_fin]; omega) c,
          kernelPairing_zero_left]
      | succ p' =>
        have h3 := h0 p' rfl (q + 1) (by omega) c hc
        rw [P.wedgeIntegral_eq_zero_right _ rfl, Complex.ofReal_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (by norm_num))
    rw [h2, mul_zero] at h1
    exact_mod_cast h1.symm
  refine mem_fixedB hpq hb (fun x => key _ (g.repA p x).1.2 ?_) fun a ha => key a ha.1 ?_
  · rintro p' rfl
    exact hs.isImage_rep x
  · rintro p' rfl
    exact hs.isImage_zero (extDeriv_mem_relativeForms P.isClopen_aPart ⟨a, ha.1⟩) ha.1 ha.2

/-- **The Lagrangian of a contraction.**  If `K ∘ K = 0` and `K` vanishes on the representatives,
the forms fixed by `K d` are the images of `K`. -/
theorem mem_fixedA_iff_exists_isImage (hs : g.HasSideConditions) {a : P.PointForm p} :
    a ∈ g.fixedA p ↔ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p ∧
      ∃ c ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1), g.IsImage c a :=
  ⟨fun ha => ⟨ha.1, _, extDeriv_mem_relativeForms P.isClopen_aPart ⟨a, ha.1⟩, ha.2⟩,
    fun ⟨ha, _, hc, h⟩ => mem_fixedA_of_isImage hs hc ha h⟩

/-- **The Lagrangian of a contraction.**  If `K ∘ K = 0` and `K` vanishes on the representatives,
the forms fixed by `K* d` are the images of `K*`. -/
theorem mem_fixedB_iff_exists_isAdjointImage (hs : g.HasSideConditions) {b : P.PointForm q} :
    b ∈ g.fixedB q ↔ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q ∧
      ∃ c ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q + 1), g.IsAdjointImage c b :=
  ⟨fun hb => ⟨hb.1, _, extDeriv_mem_relativeForms P.isClopen_aPart.compl ⟨b, hb.1⟩, hb.2⟩,
    fun ⟨hb, _, hc, h⟩ => mem_fixedB_of_isAdjointImage hs hc hb h⟩

end GaugeFixing

end BVBFV
