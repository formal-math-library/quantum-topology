/-
The deformed crossing is flat over the parameter.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingIdeal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CrossingChart
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.StepCoord
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The deformed crossing is flat over the parameter

A function on a product of deformed opens whose product with the parameter lies in the ideal of the
deformed crossing vanishes on the crossing. Near a related pair over a local ring the member that
changes is the line of a unimodular `α v + δ v₂`; normalised it is a point of the affine line over
the first open, where the deformed equation `α (p a - p (a + 1)) + δ r` reduces to a nonzero
polynomial of a domain. So the hypersurface is flat over the parameter, and its local rings carry
deformed chains related to the pair.

## Main results

* `CautisKamnitzer.Chain.IsUniversalFor.not_map_shift_member_le`: `r` is not zero.
* `CautisKamnitzer.mem_sup_span_of_eps_mul_mem`: what the parameter kills on the deformed crossing
  is a multiple of it.
-/

noncomputable section

open DualNumber TrivSqZeroExt
open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain Algebra.TensorProduct

variable {N n a : ℕ}

/-- The universal chain over charts containing a stack chart is not in the locus of a cap. -/
theorem Chain.IsUniversalFor.not_map_shift_member_le {R : Type} [CommRing R] [Algebra ℂ R]
    [IsDomain R] {S : Finset (Frame N n)} {W : Chain R N n} (hW : W.IsUniversalFor S)
    {w : ℕ → Fin 2} {hn : n ≤ N} (hw : stackFrame w hn ∈ S) (ha : a + 2 ≤ n) :
    ¬(W.member (a + 2)).map (shift R N) ≤ W.member a := fun h => by
  obtain ⟨K, hK, hX⟩ := exists_isStackUniversal_coords (N := N) w hn
  obtain ⟨χ, hχ, -⟩ := hK.2 R W (hW.1 _ hw)
  obtain ⟨χ₁, hχ₁⟩ := exists_map_universalChain_eq hK.1
  obtain ⟨r, hr, -, -, hiff⟩ := exists_crossingChart w hn ha hK hX
  let := χ.toRingHom.toAlgebra
  have : IsLocalization.Away (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn) t)) R :=
    hK.isUniversalFor.isLocalizationAway hW (Finset.singleton_subset_iff.2 hw) hχ hχ₁
  have h0 : χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn) t) ≠ 0 := fun e => by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := R)
      (χ₁ (∏ t ∈ S, frameMinor (stackFrame w hn) t))
    rw [e, map_zero] at hu
    exact not_isUnit_zero hu
  refine hr (IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors h0) ?_)
  rw [map_zero]
  exact (hiff R χ).1.1 (hχ.symm ▸ h)

/-- Bases of the two steps between the members `a` and `a + 2` of a stack framed deformed chain. -/
theorem IsDeformedChain.exists_step_vectors {A : Type} [CommRing A] {p : ℕ → A}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : IsDeformedChain n p L) {w : ℕ → Fin 2}
    {hn : n ≤ N} (hL : IsStackFramed w hn L) (ha : a + 2 ≤ n) :
    ∃ (v v₂ : Fin 2 × Fin N → A) (r : A),
      v ∘ stack w (show a ≤ N by omega) = 0 ∧ v₂ ∘ stack w (show a ≤ N by omega) = 0 ∧
        v (top (isStack_stack w (show a < N by omega)) (w a)) = 1 ∧
        v₂ (top (isStack_stack w (show a < N by omega)) (w a)) = 0 ∧
        v₂ (top (isStack_stack w (show a + 1 < N by omega)) (w (a + 1))) = 1 ∧
        L (a + 1) = L a ⊔ span A {v} ∧ L (a + 2) = L (a + 1) ⊔ span A {v₂} ∧
        shift A N v₂ - p (a + 1) • v₂ - r • v ∈ L a := by
  have step (k : ℕ) (hk : k < n) : ∃ v : Fin 2 × Fin N → A,
      v ∘ stack w (hk.le.trans hn) = 0 ∧ v (top (isStack_stack w (hk.trans_le hn)) (w k)) = 1 ∧
        L (k + 1) = L k ⊔ span A {v} := by
    obtain ⟨t, ht⟩ := exists_hasStepCoords hL
    obtain ⟨v, hv, h0, h1, -⟩ := ht ⟨k, hk⟩
    obtain ⟨M, hM⟩ := hL k hk.le
    refine ⟨v, h0, h1, (IsFramed.eq_of_le ?_ (hL (k + 1) hk)
      (sup_le (h.2 k hk).1 ((span_singleton_le_iff_mem _ _).2 hv))).symm⟩
    rw [stack_succ w (hk.trans_le hn)]
    exact ⟨_, isFrameMatrix_extend hM h0 h1⟩
  obtain ⟨v, h0, h1, e₁⟩ := step a (by omega)
  obtain ⟨v₂, h02, h12, e₂⟩ := step (a + 1) (by omega)
  have hm := (h.2 (a + 1) (by omega)).2 v₂ (e₂ ▸ mem_sup_right (mem_span_singleton_self v₂))
  rw [e₁] at hm
  obtain ⟨l, hl, z, hz, hlz⟩ := mem_sup.1 hm
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
  rw [stack_succ w (show a < N by omega)] at h02
  refine ⟨v, v₂, r, h0, funext fun l => ?_, h1, ?_, h12, e₁, e₂, ?_⟩
  · have := congrFun h02 l.castSucc
    rwa [Function.comp_apply, Fin.snoc_castSucc] at this
  · have := congrFun h02 (Fin.last a)
    rwa [Function.comp_apply, Fin.snoc_last] at this
  · rwa [← hlz, add_sub_cancel_right]

/-- Two related chains over a local ring: the changed member in the bases of the first. -/
theorem CrossRel.exists_line {A : Type} [CommRing A] [IsLocalRing A] {K K' : Chain A N n}
    (hn : n ≤ N) (h : CrossRel a K K') (ha : a + 2 ≤ n) {w : ℕ → Fin 2}
    {v v₂ : Fin 2 × Fin N → A} {r : A} (hw : IsStackFramed w hn K.member)
    (hv : v ∘ stack w (show a ≤ N by omega) = 0) (hv₂ : v₂ ∘ stack w (show a ≤ N by omega) = 0)
    (hv1 : v (top (isStack_stack w (show a < N by omega)) (w a)) = 1)
    (e₁ : K.member (a + 1) = K.member a ⊔ span A {v})
    (e₂ : K.member (a + 2) = K.member (a + 1) ⊔ span A {v₂})
    (hr : shift A N v₂ - r • v ∈ K.member a) :
    ∃ α δ μ ν : A, μ * α + ν * δ = 1 ∧ δ * r = 0 ∧
      K'.member (a + 1) = K.member a ⊔ span A {α • v + δ • v₂} := by
  obtain ⟨u, hu⟩ := exists_word_of_isLocalRing hn K'
  obtain ⟨M, hM⟩ : ∃ M, (K'.member a).IsFrameMatrix (stack u (show a ≤ N by omega)) M := by
    rw [member_eq_space K' (show a < n + 1 by omega)]
    exact hu ⟨a, by omega⟩
  obtain ⟨M', hM'⟩ : ∃ M', (K'.member (a + 1)).IsFrameMatrix (stack u (show a + 1 ≤ N by omega)) M' := by
    rw [member_eq_space K' (show a + 1 < n + 1 by omega)]
    exact hu ⟨a + 1, by omega⟩
  have hb := isStepBasis_of_isFrameMatrix (f := stack u (show a + 1 ≤ N by omega)) hM hM'
  obtain ⟨M₀, hM₀⟩ := hw a (by omega)
  have ea : K.member a = K'.member a := h a (by omega) (by omega)
  set y := fun x => M' x (Fin.last a)
  set c := (Pi.single (stack u (show a + 1 ≤ N by omega) (Fin.last a)) 1 -
        ∑ i, M (stack u (show a + 1 ≤ N by omega) (Fin.last a)) i •
          Pi.single (stack u (show a + 1 ≤ N by omega) i.castSucc) 1 : Fin 2 × Fin N → A)
  set x := residual M₀ (stack w (show a ≤ N by omega)) y with hxdef
  have hxy : x - y ∈ K'.member a := by
    rw [hxdef, residual, sub_sub_cancel_left, ← ea]
    exact neg_mem (hM₀.mulVec_mem _)
  have hx0 : x ∘ stack w (show a ≤ N by omega) = 0 := residual_comp hM₀ y
  have e' : K'.member (a + 1) = K.member a ⊔ span A {x} := by
    rw [hb.member_succ, ea]
    refine le_antisymm (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_))
      (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_))
    · rw [← sub_sub_cancel x y]
      exact sub_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left hxy)
    · rw [← sub_add_cancel x y]
      exact add_mem (mem_sup_left hxy) (mem_sup_right (mem_span_singleton_self y))
  have hxm : x ∈ K'.member (a + 1) := e' ▸ mem_sup_right (mem_span_singleton_self x)
  have hx2 : x ∈ K.member (a + 2) :=
    (h (a + 2) ha (by omega)).symm ▸ K'.member_mono (Nat.le_succ _) hxm
  rw [e₂, e₁] at hx2
  obtain ⟨z, hz, z₂, hz₂, hzz⟩ := mem_sup.1 hx2
  obtain ⟨l, hl, z₁, hz₁, rfl⟩ := mem_sup.1 hz
  obtain ⟨α, rfl⟩ := mem_span_singleton.1 hz₁
  obtain ⟨δ, rfl⟩ := mem_span_singleton.1 hz₂
  have hl0 : l = 0 := hM₀.eq_zero_of_comp hl <| funext fun i => by
    have h1 := congrFun hx0 i
    have h2 := congrFun hv i
    have h3 := congrFun hv₂ i
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2 h3
    rw [← hzz] at h1
    simpa [h2, h3] using h1
  subst hl0
  rw [zero_add] at hzz
  refine ⟨α, δ, c ⬝ᵥ v, c ⬝ᵥ v₂, ?_, ?_, by rw [hzz]; exact e'⟩
  · have h1 : c ⬝ᵥ x = 1 := by
      rw [← sub_add_cancel x y, dotProduct_add, hb.2.2.1 _ hxy, hb.2.1, zero_add]
    rwa [← hzz, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      mul_comm α, mul_comm δ] at h1
  · have hz1 : shift A N x ∈ K.member a :=
      ea.symm ▸ K'.map_shift_member (show a < n by omega) ⟨x, hxm, rfl⟩
    have hv' : v ∈ K.member (a + 1) := e₁ ▸ mem_sup_right (mem_span_singleton_self v)
    have hl2 := (K.isDeformedChain_member).shift_sub_line (show a < n by omega) hv' (q := 0) (r := r)
      (by rwa [zero_smul, sub_zero]) α δ
    rw [hzz, zero_smul, sub_zero, sub_zero, mul_zero, zero_add] at hl2
    have hd : (δ * r) • v ∈ K.member a := by simpa using sub_mem hz1 hl2
    have := congrFun (hM₀.eq_zero_of_comp hd (funext fun i => by
      rw [Function.comp_apply, Pi.smul_apply, show v (stack w _ i) = 0 from congrFun hv i,
        smul_zero, Pi.zero_apply])) (top (isStack_stack w (show a < N by omega)) (w a))
    rwa [Pi.smul_apply, hv1, smul_eq_mul, mul_one] at this

/-- The directions of the other side of a crossing. -/
theorem deformationParam_swap {A : Type} [CommRing A] [Algebra ℂ A] {c c' : Fin n → ℂ}
    (ha : a + 2 ≤ n) (hc : c' = c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩) (e : A) :
    deformationParam c' e = fun k => deformationParam c e (Equiv.swap a (a + 1) k) := by
  funext k
  simp only [deformationParam, hc, Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff]
  rcases eq_or_ne k a with rfl | h1
  · simp [show k < n by omega, show k + 1 < n by omega]
  rcases eq_or_ne k (a + 1) with rfl | h2
  · simp [show a < n by omega, show a + 1 < n by omega]
  simp [h1, h2]

/-- **A flat hypersurface through a point.** Let `e` cut the domain `E` out of `D`, what it
annihilates being multiples of it, and let `F` not vanish over `E`. Near a zero `u` over a local
algebra the hypersurface `F` in the affine line over `D` has a local ring in which `e` kills only
functions vanishing at the point. -/
theorem exists_localHypersurface {D E A : Type} [CommRing D] [CommRing E] [IsDomain E]
    [CommRing A] [IsLocalRing A] [Algebra ℂ D] [Algebra ℂ E] [Algebra ℂ A] (π : D →ₐ[ℂ] E)
    (χ₀ : E →ₐ[ℂ] A) {e : D} (hπe : π e = 0) (hker : ∀ d, π d = 0 → ∃ d', d' * e = d)
    (hann : ∀ d, e * d = 0 → π d = 0) {F : Polynomial D} (hF : F.map π.toRingHom ≠ 0) {u : A}
    (hFu : Polynomial.aevalTower (χ₀.comp π) u F = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (j : D →ₐ[ℂ] B) (θ : B →ₐ[ℂ] A) (U : B),
      IsLocalHom θ.toRingHom ∧ θ.comp j = χ₀.comp π ∧ Polynomial.aevalTower j U F = 0 ∧
        (∀ P : Polynomial D,
          θ (Polynomial.aevalTower j U P) = Polynomial.aevalTower (χ₀.comp π) u P) ∧
        ∀ b : B, j e * b = 0 → θ b = 0 := by
  let θ' := Polynomial.aevalTower (χ₀.comp π) u
  let Q := Polynomial D ⧸ Ideal.span {F}
  let θ₁ : Q →ₐ[ℂ] A := Ideal.Quotient.liftₐ _ θ' fun y hy => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, hFu, mul_zero]
  let ι : D →ₐ[ℂ] Q := (Ideal.Quotient.mkₐ ℂ _).comp Polynomial.CAlgHom
  let q : Ideal Q := Ideal.comap θ₁.toRingHom (IsLocalRing.maximalIdeal A)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let B := Localization.AtPrime q
  let ℓ : Q →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ Q B
  have hunit : ∀ s : q.primeCompl, IsUnit (θ₁.toRingHom s) := fun s =>
    not_not.1 fun hs => s.2 ((IsLocalRing.mem_maximalIdeal _).2 hs)
  let θ : B →ₐ[ℂ] A :=
    { IsLocalization.lift (M := q.primeCompl) (S := B) hunit with
      commutes' := fun y => by
        show IsLocalization.lift (M := q.primeCompl) (S := B) hunit (algebraMap ℂ B y) = _
        rw [IsScalarTower.algebraMap_apply ℂ Q B]
        exact (IsLocalization.lift_eq hunit _).trans (θ₁.commutes y) }
  have hθℓ (b : Q) : θ (ℓ b) = θ₁ b := IsLocalization.lift_eq hunit b
  have heval (P : Polynomial D) :
      Polynomial.aevalTower (ℓ.comp ι) (ℓ (Ideal.Quotient.mk _ Polynomial.X)) P =
        ℓ (Ideal.Quotient.mk _ P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial k d =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_X,
        Polynomial.aevalTower_C, map_mul, map_mul, map_pow, map_pow]
      rfl
  refine ⟨B, inferInstance, inferInstance, ℓ.comp ι, θ, ℓ (Ideal.Quotient.mk _ Polynomial.X),
    ⟨fun y hy => ?_⟩, AlgHom.ext fun y => (hθℓ (ι y)).trans (Polynomial.aevalTower_C _ u y), ?_,
    fun P => by rw [heval, hθℓ]; rfl, fun b hb => ?_⟩
  · obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y
    refine (IsLocalization.AtPrime.isUnit_mk'_iff B q b s).2 fun hb => ?_
    have h1 : θ (IsLocalization.mk' B b s) * θ₁ s = θ₁ b := by
      rw [← hθℓ, ← map_mul, ← hθℓ b]
      exact congrArg θ (IsLocalization.mk'_spec B b s)
    exact (IsLocalRing.mem_maximalIdeal _).1 hb (h1 ▸ hy.mul (hunit s))
  · rw [heval, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self F), map_zero]
  · obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
    have h0 : algebraMap Q B (ι e * b) = 0 := by
      rw [map_mul, show algebraMap Q B b = IsLocalization.mk' B b s * algebraMap Q B s from
        (IsLocalization.mk'_spec B b s).symm, ← mul_assoc,
        show algebraMap Q B (ι e) = (ℓ.comp ι) e from rfl, hb, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl B _).1 h0
    obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective ((m : Q) * b)
    have hGF : Polynomial.C e * G ∈ Ideal.span {F} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hG,
        show Ideal.Quotient.mk (Ideal.span {F}) (Polynomial.C e) = ι e from rfl, mul_left_comm]
      exact hm
    obtain ⟨H, hH⟩ := Ideal.mem_span_singleton'.1 hGF
    have hdiv (K : Polynomial D) (hK : K.map π.toRingHom = 0) :
        ∃ K₁ : Polynomial D, K₁ * Polynomial.C e = K := by
      have hkerπ : RingHom.ker π.toRingHom = Ideal.span {e} :=
        le_antisymm (fun d hd => Ideal.mem_span_singleton'.2 (hker d hd))
          ((Ideal.span_singleton_le_iff_mem _).2 hπe)
      have hK' : K ∈ RingHom.ker (Polynomial.mapRingHom π.toRingHom) := hK
      rw [Polynomial.ker_mapRingHom, hkerπ, Ideal.map_span, Set.image_singleton] at hK'
      exact Ideal.mem_span_singleton'.1 hK'
    have hH0 : H.map π.toRingHom = 0 := by
      have := congrArg (Polynomial.map π.toRingHom) hH
      simp only [Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        hπe, map_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hF
    obtain ⟨H₁, rfl⟩ := hdiv H hH0
    have hG0 : (G - H₁ * F).map π.toRingHom = 0 := by
      refine Polynomial.ext fun i => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      refine hann _ ?_
      rw [← Polynomial.coeff_C_mul, mul_sub, ← hH,
        show H₁ * Polynomial.C e * F = Polynomial.C e * (H₁ * F) by ring, sub_self,
        Polynomial.coeff_zero]
    obtain ⟨G₁, hG₁⟩ := hdiv _ hG0
    have hGθ : θ' G = 0 := by
      rw [← sub_add_cancel G (H₁ * F), ← hG₁, map_add, map_mul, map_mul, hFu, mul_zero, add_zero,
        Polynomial.aevalTower_C, AlgHom.comp_apply, hπe, map_zero, mul_zero]
    have hb0 : θ₁ b = 0 := by
      have h2 : θ₁ ((m : Q) * b) = 0 := by
        rw [← hG]
        exact hGθ
      rw [map_mul] at h2
      exact (hunit m).mul_right_eq_zero.1 h2
    have h3 : θ (IsLocalization.mk' B b s) * θ₁ s = 0 := by
      rw [← hθℓ, ← map_mul, show ℓ s = algebraMap Q B s from rfl, IsLocalization.mk'_spec,
        show algebraMap Q B b = ℓ b from rfl, hθℓ, hb0]
    exact (hunit s).mul_left_eq_zero.1 h3

variable {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra ℂ R₁] [Algebra ℂ R₂]
  {S T : Finset (Frame N n)} {c c' : Fin n → ℂ} {W₁ : Chain R₁ N n} {W₂ : Chain R₂ N n}
  {L₁ : ℕ → Submodule R₁[ε] (Fin 2 × Fin N → R₁[ε])}
  {L₂ : ℕ → Submodule R₂[ε] (Fin 2 × Fin N → R₂[ε])}

/-- **Flatness near a point**: at a related pair over a local ring whose changed member is the line
of a polynomial family, what the parameter kills on the deformed crossing vanishes. -/
theorem apply_reduceBoth_eq_zero_of_line [IsDomain R₁] (hn : n ≤ N) (hL₁ : IsUniversalDeformed S c L₁)
    (hL₂ : IsUniversalDeformed T c' L₂) (ha : a + 2 ≤ n)
    (hc : c' = c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩)
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    (hT : ∀ t ∈ T, W₂.IsFramedBy t)
    {w : ℕ → Fin 2} (hw : stackFrame w hn ∈ S) {v v₂ : Fin 2 × Fin N → R₁[ε]} {r : R₁[ε]}
    (hv : v ∘ stack w (show a ≤ N by omega) = 0) (hv₂ : v₂ ∘ stack w (show a ≤ N by omega) = 0)
    (e₁ : L₁ (a + 1) = L₁ a ⊔ span R₁[ε] {v}) (e₂ : L₁ (a + 2) = L₁ (a + 1) ⊔ span R₁[ε] {v₂})
    (hr : shift R₁[ε] N v₂ - deformationParam c (ε : R₁[ε]) (a + 1) • v₂ - r • v ∈ L₁ a) (hr0 : r.fst ≠ 0)
    (αP δP : Polynomial R₁[ε]) (pt : Fin 2 × Fin N)
    (hpt : αP * Polynomial.C (v pt) + δP * Polynomial.C (v₂ pt) = 1)
    (hδ : δP.map (fstHom ℂ R₁ R₁).toRingHom ≠ 0)
    {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A] (φ₀ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A)
    (hrel : CrossRel a (W₁.map (φ₀.comp includeLeft).toRingHom)
      (W₂.map (φ₀.comp includeRight).toRingHom)) (u : A)
    (hline : (W₂.map (φ₀.comp includeRight).toRingHom).member (a + 1) =
      (W₁.map (φ₀.comp includeLeft).toRingHom).member a ⊔ span A
        {Polynomial.aevalTower ((φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)) u αP •
            (((φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)) ∘ v) +
          Polynomial.aevalTower ((φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)) u δP •
            (((φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)) ∘ v₂)})
    (hδr : Polynomial.aevalTower ((φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)) u δP *
      φ₀ (r.fst ⊗ₜ 1) = 0)
    {x : R₁[ε] ⊗[ℂ] R₂[ε]} (hx : epsLeft R₁ R₂ * x ∈ deformedLocusIdeal (deformedCrossingRelation N n a) L₁ L₂) :
    φ₀ (reduceBoth R₁ R₂ x) = 0 := by
  let χ : R₁[ε] →ₐ[ℂ] A := (φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)
  let F : Polynomial R₁[ε] := αP * Polynomial.C (deformationParam c ε a - deformationParam c ε (a + 1))
    + δP * Polynomial.C r
  have hχε : χ ε = 0 := (congrArg (φ₀.comp includeLeft) fst_eps).trans (map_zero _)
  have hχp (k : ℕ) : χ (deformationParam c ε k) = 0 := by
    rw [map_deformationParam, hχε, deformationParam_zero]
  have hfp (k : ℕ) : (fstHom ℂ R₁ R₁) (deformationParam c ε k) = 0 := by
    rw [map_deformationParam, show fstHom ℂ R₁ R₁ ε = 0 from fst_eps, deformationParam_zero]
  let θ' := Polynomial.aevalTower χ u
  have hθF : θ' F = 0 := by
    simp only [F, θ', map_add, map_mul, map_sub, Polynomial.aevalTower_C, hχp, sub_zero, mul_zero,
      zero_add]
    exact hδr
  have hF0 : F.map (fstHom ℂ R₁ R₁).toRingHom ≠ 0 := by
    have e : F.map (fstHom ℂ R₁ R₁).toRingHom =
        δP.map (fstHom ℂ R₁ R₁).toRingHom * Polynomial.C r.fst := by
      simp only [F, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, map_sub,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfp, sub_zero, map_zero, mul_zero, zero_add]
      rfl
    rw [e]
    exact mul_ne_zero hδ (Polynomial.C_ne_zero.2 hr0)
  obtain ⟨Bq, _, _, j, θq, U, hloc, hj, hFB, hθU, hker⟩ :=
    exists_localHypersurface (fstHom ℂ R₁ R₁) (φ₀.comp includeLeft) (e := (ε : R₁[ε])) fst_eps
      (fun y hy => ⟨inl y.snd, by
        conv_rhs => rw [← inl_fst_add_inl_snd_mul_eps y, show y.fst = 0 from hy, inl_zero, zero_add]⟩)
      (fun y hy => by simpa using congrArg TrivSqZeroExt.snd hy) hF0 hθF
  have hθv (z : Fin 2 × Fin N → R₁[ε]) : θq.toRingHom ∘ (j.toRingHom ∘ z) = χ ∘ z :=
    funext fun i => DFunLike.congr_fun hj (z i)
  set LB := fun k => coordMap j.toRingHom (L₁ k) with hLB
  have he : j ε * j ε = 0 := by rw [← map_mul, eps_mul_eps, map_zero]
  have hdB : IsDeformedChain n (deformationParam c (j ε)) LB := by
    have := hL₁.1.map j.toRingHom
    rwa [show (fun k => j.toRingHom (deformationParam c ε k)) = deformationParam c (j ε) from
      funext fun k => map_deformationParam j c ε k] at this
  let αB := Polynomial.aevalTower j U αP
  let δB := Polynomial.aevalTower j U δP
  have hμ : j (v pt) * αB + j (v₂ pt) * δB = 1 := by
    have h0 := congrArg (Polynomial.aevalTower j U) hpt
    simp only [map_add, map_mul, map_one, Polynomial.aevalTower_C] at h0
    rw [mul_comm _ αB, mul_comm _ δB]
    exact h0
  have hF : αB * (deformationParam c (j ε) a - deformationParam c (j ε) (a + 1)) + δB * j r = 0 := by
    rw [← map_deformationParam, ← map_deformationParam]
    have h0 := hFB
    simp only [F, map_add, map_mul, map_sub, Polynomial.aevalTower_C] at h0
    exact h0
  have hcomp (f : R₁[ε] →+* Bq) (y z : Fin 2 × Fin N → R₁[ε]) (s : R₁[ε]) :
      f ∘ (y - s • z) = f ∘ y - f s • (f ∘ z) := funext fun i => by simp
  have hrB : shift Bq N (j.toRingHom ∘ v₂) - deformationParam c (j ε) (a + 1) • (j.toRingHom ∘ v₂)
      - j r • (j.toRingHom ∘ v) ∈ LB a := by
    have := comp_mem_coordMap (f := j.toRingHom) hr
    rw [hcomp, hcomp, shift_comp] at this
    rwa [← map_deformationParam]
  have eB₁ : LB (a + 1) = LB a ⊔ span Bq {j.toRingHom ∘ v} := by
    simp only [hLB]; rw [e₁, coordMap_sup_span]
  have eB₂ : LB (a + 2) = LB (a + 1) ⊔ span Bq {j.toRingHom ∘ v₂} := by
    simp only [hLB]; rw [e₂, coordMap_sup_span]
  set xB := αB • (j.toRingHom ∘ v) + δB • (j.toRingHom ∘ v₂) with hxB
  set Ln := Function.update LB (a + 1) (LB a ⊔ span Bq {xB})
  have hdn : IsDeformedChain n (deformationParam c' (j ε)) Ln := by
    rw [deformationParam_swap ha hc]
    exact hdB.update ha eB₁ eB₂ hrB hμ hF
  have hK {k : ℕ} (hk : k ≤ n) :
      coordMap θq.toRingHom (LB k) = (W₁.map (φ₀.comp includeLeft).toRingHom).member k := by
    rw [coordMap_algHom_comp, hj, member_map, ← h₁ k hk, coordMap_algHom_comp]
  have hKn {k : ℕ} (hk : k ≤ n) :
      coordMap θq.toRingHom (Ln k) = (W₂.map (φ₀.comp includeRight).toRingHom).member k := by
    rcases eq_or_ne k (a + 1) with rfl | hka
    · simp only [Ln, Function.update_self]
      rw [coordMap_sup_span, hK (by omega), hline]
      congr 2
      rw [Set.singleton_eq_singleton_iff, hxB, comp_add, comp_smul, comp_smul, hθv, hθv]
      simp only [αB, δB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hθU]
      rfl
    · simp only [Ln, Function.update_of_ne hka, hK hk]
      exact hrel k hk hka
  have hfrn : IsDeformedFramed T Ln := fun t ht i => by
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
    have htK : (coordMap θq.toRingHom (Ln i)).IsFramed (t i) := by
      rw [hKn hi, member_eq_space _ i.2]
      exact (hT t ht).map _ i
    have hst : ∃ s : Fin i → Fin 2 × Fin N, (Ln i).IsFramed s := by
      obtain ⟨i, hi'⟩ := i
      dsimp only at hi ⊢
      rcases eq_or_ne i (a + 1) with rfl | hka
      · obtain ⟨M, hM⟩ := (hL₁.2.1.map j.toRingHom) _ hw ⟨a, by omega⟩
        refine ⟨Fin.snoc (stack w (show a ≤ N by omega)) pt, extendMatrix M pt xB, ?_⟩
        simp only [Ln, Function.update_self]
        refine isFrameMatrix_extend hM (funext fun l => ?_) ?_
        · simp only [hxB, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
          rw [show v (stackFrame w hn ⟨a, _⟩ l) = 0 from congrFun hv l,
            show v₂ (stackFrame w hn ⟨a, _⟩ l) = 0 from congrFun hv₂ l]
          simp
        · simp only [hxB, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact (by ring : αB * j (v pt) + δB * j (v₂ pt) = j (v pt) * αB + j (v₂ pt) * δB).trans hμ
      · exact ⟨_, by simp only [Ln, Function.update_of_ne hka]; exact (hL₁.2.1.map j.toRingHom) _ hw ⟨i, hi'⟩⟩
    obtain ⟨s, M, hM⟩ := hst
    exact hM.isFramed_of_isLocalHom θq.toRingHom htK
  obtain ⟨φ₂, ⟨hφ₂e, hφ₂⟩, -⟩ := hL₂.2.2 Bq (j ε) he Ln hdn hfrn
  let φ : R₁[ε] ⊗[ℂ] R₂[ε] →ₐ[ℂ] Bq := productMap j φ₂
  have hφe : φ (ε ⊗ₜ 1) = j ε := by simp [φ]
  have hpoint : IsRelatedAt (deformedCrossingRelation N n a) L₁ L₂ φ := by
    refine ⟨hφe.trans ?_, fun k hk hka => ?_⟩
    · simp [φ, hφ₂e]
    · show coordMap _ (L₁ k) = coordMap _ (L₂ k)
      rw [productMap_left, productMap_right, hφ₂ k hk]
      simp only [Ln, Function.update_of_ne hka]
      rfl
  have h0 := hx Bq φ hpoint
  rw [map_mul, hφe] at h0
  have heq : θq.comp φ = φ₀.comp (reduceBoth R₁ R₂) := by
    have hright : θq.comp φ₂ = (φ₀.comp includeRight).comp (fstHom ℂ R₂ R₂) := by
      have hd : IsDeformedChain n (deformationParam c' (0 : A))
          (W₂.map (φ₀.comp includeRight).toRingHom).member := by
        rw [funext fun k => deformationParam_zero (A := A) c' k]
        exact Chain.isDeformedChain_member _
      obtain ⟨ψ, -, huq⟩ := hL₂.2.2 A 0 (mul_zero 0) _ hd fun t ht i => by
        rw [member_eq_space _ i.2]
        exact (hT t ht).map _ i
      refine (huq _ ⟨?_, fun k hk => ?_⟩).trans (huq _ ⟨?_, fun k hk => ?_⟩).symm
      · rw [AlgHom.comp_apply, hφ₂e, show θq (j ε) = χ ε from DFunLike.congr_fun hj ε, hχε]
      · rw [← coordMap_algHom_comp, hφ₂ k hk, hKn hk]
      · exact (congrArg (φ₀.comp includeRight) fst_eps).trans (map_zero _)
      · rw [← coordMap_algHom_comp, h₂ k hk, member_map]
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, productMap_left, hj, AlgHom.comp_assoc φ₀ (reduceBoth R₁ R₂) includeLeft,
        reduceBoth, map_comp_includeLeft, AlgHom.comp_assoc]
    · show (θq.comp φ).comp includeRight = (φ₀.comp (reduceBoth R₁ R₂)).comp includeRight
      rw [AlgHom.comp_assoc, productMap_right, hright, AlgHom.comp_assoc, AlgHom.comp_assoc, reduceBoth,
        map_comp_includeRight]
  rw [← AlgHom.comp_apply, ← heq]
  exact hker (φ x) h0

/-- **Flatness of the deformed crossing**: what the parameter kills vanishes at all related
pairs. -/
theorem apply_reduceBoth_eq_zero [IsDomain R₁] (hn : n ≤ N) (hW₁ : W₁.IsUniversalFor S)
    (hW₂ : W₂.IsUniversalFor T) (hL₁ : IsUniversalDeformed S c L₁)
    (hL₂ : IsUniversalDeformed T c' L₂) (ha : a + 2 ≤ n)
    (hc : c' = c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩)
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    {w : ℕ → Fin 2} (hw : stackFrame w hn ∈ S)
    {x : R₁[ε] ⊗[ℂ] R₂[ε]} (hx : epsLeft R₁ R₂ * x ∈ deformedLocusIdeal (deformedCrossingRelation N n a) L₁ L₂)
    (A : Type) [CommRing A] [Algebra ℂ A] (φ : R₁ ⊗[ℂ] R₂ →ₐ[ℂ] A)
    (hrel : CrossRel a (W₁.map (φ.comp includeLeft).toRingHom)
      (W₂.map (φ.comp includeRight).toRingHom)) : φ (reduceBoth R₁ R₂ x) = 0 := by
  obtain ⟨v, v₂, r, hv, hv₂, hv1, hv21, hv22, e₁, e₂, hr⟩ :=
    hL₁.1.exists_step_vectors (hL₁.2.1.isStackFramed hw) ha
  have hm (k : ℕ) (hk : k ≤ n) {y : Fin 2 × Fin N → R₁[ε]} (hy : y ∈ L₁ k) :
      (fstHom ℂ R₁ R₁).toRingHom ∘ y ∈ W₁.member k := h₁ k hk ▸ comp_mem_coordMap hy
  have hcomp (f : R₁[ε] →+* R₁) (y z : Fin 2 × Fin N → R₁[ε]) (s : R₁[ε]) :
      f ∘ (y - s • z) = f ∘ y - f s • (f ∘ z) := funext fun i => by simp
  have hrW : shift R₁ N ((fstHom ℂ R₁ R₁).toRingHom ∘ v₂) -
      r.fst • ((fstHom ℂ R₁ R₁).toRingHom ∘ v) ∈ W₁.member a := by
    have := hm a (by omega) hr
    rw [hcomp, hcomp, shift_comp, show (fstHom ℂ R₁ R₁).toRingHom (deformationParam c ε (a + 1)) = 0
      from (map_deformationParam (fstHom ℂ R₁ R₁) c ε _).trans (by
        rw [show fstHom ℂ R₁ R₁ ε = 0 from fst_eps, deformationParam_zero]), zero_smul,
      sub_zero] at this
    exact this
  have eW₁ : W₁.member (a + 1) =
      W₁.member a ⊔ span R₁ {(fstHom ℂ R₁ R₁).toRingHom ∘ v} := by
    rw [← h₁ _ (by omega), ← h₁ _ (by omega), e₁, coordMap_sup_span]
  have eW₂ : W₁.member (a + 2) =
      W₁.member (a + 1) ⊔ span R₁ {(fstHom ℂ R₁ R₁).toRingHom ∘ v₂} := by
    rw [← h₁ _ (by omega), ← h₁ _ (by omega), e₂, coordMap_sup_span]
  have hr0 : r.fst ≠ 0 := fun h0 => by
    refine hW₁.not_map_shift_member_le hw ha (Submodule.map_le_iff_le_comap.2 ?_)
    rw [eW₂]
    refine sup_le (fun y hy => W₁.map_shift_member (show a < n by omega) ⟨y, hy, rfl⟩)
      ((span_singleton_le_iff_mem _ _).2 ?_)
    rw [h0, zero_smul, sub_zero] at hrW
    exact hrW
  refine eq_zero_of_localization _ fun m hm' => ?_
  let loc : A →ₐ[ℂ] Localization.AtPrime m := IsScalarTower.toAlgHom ℂ A _
  show (loc.comp φ) (reduceBoth R₁ R₂ x) = 0
  set φ₀ := loc.comp φ with hφ₀
  have hrel₀ : CrossRel a (W₁.map (φ₀.comp includeLeft).toRingHom)
      (W₂.map (φ₀.comp includeRight).toRingHom) := by
    have := hrel.map loc.toRingHom
    rwa [map_map, map_map] at this
  let χ : R₁[ε] →ₐ[ℂ] Localization.AtPrime m := (φ₀.comp includeLeft).comp (fstHom ℂ R₁ R₁)
  have hχ : (χ : R₁[ε] → Localization.AtPrime m) =
      (φ₀.comp includeLeft).toRingHom ∘ (fstHom ℂ R₁ R₁).toRingHom := rfl
  have hw₁ : IsStackFramed w hn (W₁.map (φ₀.comp includeLeft).toRingHom).member := fun k hk => by
    rw [member_eq_space _ (Nat.lt_succ_of_le hk)]
    exact (hW₁.1 _ hw).map _ _
  obtain ⟨α, δ, μ, ν, hμ, hδr, hline⟩ := CrossRel.exists_line hn hrel₀ ha (w := w)
    (v := χ ∘ v) (v₂ := χ ∘ v₂) (r := φ₀ (r.fst ⊗ₜ 1)) hw₁
    (funext fun l => (congrArg χ (congrFun hv l)).trans (map_zero χ))
    (funext fun l => (congrArg χ (congrFun hv₂ l)).trans (map_zero χ))
    ((congrArg χ hv1).trans (map_one χ))
    (by rw [member_map, member_map, eW₁, coordMap_sup_span]; rfl)
    (by rw [member_map, member_map, eW₂, coordMap_sup_span]; rfl)
    (by
      have := comp_mem_coordMap (f := (φ₀.comp includeLeft).toRingHom) hrW
      have hlin (f : R₁ →+* Localization.AtPrime m) (y z : Fin 2 × Fin N → R₁) :
          f ∘ (y - r.fst • z) = f ∘ y - f r.fst • (f ∘ z) := funext fun i => by simp
      rw [hlin, shift_comp] at this
      exact this)
  have hχfst : ∀ y : R₁[ε], χ y = φ₀ (y.fst ⊗ₜ 1) := fun _ => rfl
  by_cases hα : IsUnit α
  · obtain ⟨αu, rfl⟩ := hα
    refine apply_reduceBoth_eq_zero_of_line hn hL₁ hL₂ ha hc h₁ h₂ hW₂.1 hw hv hv₂ e₁ e₂ hr hr0 1
      Polynomial.X (top (isStack_stack w (show a < N by omega)) (w a)) (by simp [hv1, hv21])
      (by simp) φ₀ hrel₀ (↑αu⁻¹ * δ) ?_ ?_ hx
    · rw [hline, map_one, Polynomial.aevalTower_X, one_smul]
      congr 1
      rw [← span_singleton_smul_eq (r := (↑αu⁻¹ : Localization.AtPrime m)) αu⁻¹.isUnit, smul_add,
        smul_smul, smul_smul, Units.inv_mul, one_smul]
    · rw [Polynomial.aevalTower_X, mul_assoc, hδr, mul_zero]
  · have hδu : IsUnit δ := by
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hμ with h | h
      · exact absurd (isUnit_of_mul_isUnit_right h) hα
      · exact isUnit_of_mul_isUnit_right h
    set c₀ := v (top (isStack_stack w (show a + 1 < N by omega)) (w (a + 1)))
    have hsum : IsUnit (α * χ c₀ + δ) := by
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (show IsUnit ((α * χ c₀ + δ) + -(α * χ c₀)) by rwa [add_comm _ (-_), neg_add_cancel_left])
        with h | h
      · exact h
      · exact absurd (isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).1 h)) hα
    obtain ⟨σ, hσ⟩ := hsum
    refine apply_reduceBoth_eq_zero_of_line hn hL₁ hL₂ ha hc h₁ h₂ hW₂.1 hw hv hv₂ e₁ e₂ hr hr0
      Polynomial.X (1 - Polynomial.X * Polynomial.C c₀)
      (top (isStack_stack w (show a + 1 < N by omega)) (w (a + 1))) ?_ ?_ φ₀ hrel₀ (α * ↑σ⁻¹) ?_ ?_
      hx
    · rw [hv22, map_one, mul_one]
      ring
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 0) h
      simp at this
    · have hδ' : 1 - α * ↑σ⁻¹ * χ c₀ = δ * ↑σ⁻¹ := by
        linear_combination (↑σ⁻¹ : Localization.AtPrime m) * hσ - σ.inv_mul
      rw [hline, map_sub, map_one, map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C, hδ']
      congr 1
      rw [← span_singleton_smul_eq (r := (↑σ⁻¹ : Localization.AtPrime m)) σ⁻¹.isUnit, smul_add,
        smul_smul, smul_smul, mul_comm (↑σ⁻¹ : Localization.AtPrime m) α,
        mul_comm (↑σ⁻¹ : Localization.AtPrime m) δ]
    · have hδ' : 1 - α * ↑σ⁻¹ * χ c₀ = δ * ↑σ⁻¹ := by
        linear_combination (↑σ⁻¹ : Localization.AtPrime m) * hσ - σ.inv_mul
      rw [map_sub, map_one, map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C, hδ',
        mul_right_comm, hδr, zero_mul]

/-- **What the parameter kills on the deformed crossing is a multiple of it.** -/
theorem mem_sup_span_of_eps_mul_mem [IsDomain R₁] (hn : n ≤ N) (hW₁ : W₁.IsUniversalFor S)
    (hW₂ : W₂.IsUniversalFor T) (hTn : T.Nonempty) (hL₁ : IsUniversalDeformed S c L₁)
    (hL₂ : IsUniversalDeformed T c' L₂) (ha : a + 2 ≤ n)
    (hc : c' = c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩)
    (h₁ : ∀ k ≤ n, coordMap (fstHom ℂ R₁ R₁).toRingHom (L₁ k) = W₁.member k)
    (h₂ : ∀ k ≤ n, coordMap (fstHom ℂ R₂ R₂).toRingHom (L₂ k) = W₂.member k)
    {w : ℕ → Fin 2} (hw : stackFrame w hn ∈ S)
    {x : R₁[ε] ⊗[ℂ] R₂[ε]} (hx : epsLeft R₁ R₂ * x ∈ deformedLocusIdeal (deformedCrossingRelation N n a) L₁ L₂) :
    x ∈ deformedLocusIdeal (deformedCrossingRelation N n a) L₁ L₂ ⊔ Ideal.span {epsLeft R₁ R₂} := by
  obtain ⟨hE, I, hI⟩ := exists_deformedCrossing_specialFibre (a := a) hL₁.2.1 ⟨_, hw⟩ hL₂.2.1 hTn
  refine mem_sup_of_reduceBoth_mem hI hE (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  exact apply_reduceBoth_eq_zero hn hW₁ hW₂ hL₁ hL₂ ha hc h₁ h₂ hw hx _ (Ideal.Quotient.mkₐ ℂ I)
    ((isRelatedAt_comp_reduceBoth_iff_crossRel h₁ h₂ _).1
      ((hI _ _).1 fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 hy))

end CautisKamnitzer

end
