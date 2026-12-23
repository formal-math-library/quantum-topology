/-
Tests for the Clifford algebra of a collar.
-/
import Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleAlgebra
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordDensity
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordExample
import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderPairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitFamily
import Canon.Lemmas.FurtherNotions.StolzTeichner.CircleMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.ScaledCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing`

* The integral of spinors over the core of a collar over the point: it is a symmetric nondegenerate
  bilinear form on all spinors, has the expected values on circles of any length, satisfies Green's
  formula on cylinders, and changes its sign with the sides of the collar.
* The Clifford algebra of a collar: it exists and is unique up to isomorphism.  The algebraic
  Clifford algebra of the form `½ ∮ a a` is a dense subalgebra, and so is that of the form `∮ a a`.
  The Clifford algebra of an empty collar is the ground field, and that of the circle is not, but
  has the canonical anticommutation relations and is not zero.  Its generators are determined by
  those that belong to the spinors `exp (2πikx) θ`.
-/

noncomputable section

namespace FurtherTheory

namespace PairingSanity

open TopologicalSpace Set Topology CSManifold SuperCylinder
open FurtherNotions (exchange)
open scoped ContDiff

section Pairing

variable {S : CSManifold.{0}} {Y : Collar S}

/-- On every collar over the point the integral is a symmetric nondegenerate bilinear form on all
spinors on the core. -/
theorem exists_bilinForm (hS : S.IsPoint) :
    ∃ B : LinearMap.BilinForm ℂ (Y.core.oddFunctions ⊤), B.IsSymm ∧ B.Nondegenerate ∧
      ∀ a b w, Y.IsPairing a b w ↔ B a b = w :=
  Collar.exists_pairingForm hS

/-- Values: on the circle of length one the spinors `exp (2πikx) θ` and `exp (2πimx) θ` have the
integral one if `k + m = 0`, and zero otherwise. -/
theorem isPairing_mode_iff (k m : ℤ) (w : ℂ) :
    (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).IsPairing (mode ⊤ 0 k) (mode ⊤ 0 m) w ↔
      w = if k + m = 0 then 1 else 0 :=
  ⟨fun h => h.unique isPoint_superDomain (isPairing_mode k m), fun h => h ▸ isPairing_mode k m⟩

/-- The integral does not depend on the scale: it stays the same if `z` is multiplied by `r²` and
`θ` by `r`, and so all lengths by `r²`. -/
theorem isPairing_scale {r : ℝ} (hr : r ≠ 0) {a b : Y.core.oddFunctions ⊤} {w : ℂ}
    (h : Y.IsPairing a b w) : (Y.scale hr).IsPairing a b w := by
  obtain ⟨hS, k, ℓ, γ, F, hℓ, hb, hc, rfl⟩ := h
  have hr' : 0 < r ^ 2 := by positivity
  refine ⟨hS, k, fun i => r ^ 2 * ℓ i, fun i t => γ i (t / r ^ 2),
    fun i t => F i (t / r ^ 2) / r ^ 2, fun i => ⟨mul_pos hr' (hℓ i).1, fun t => ?_⟩, ?_,
    fun i t => Collar.exists_scale hr (hc i _), Finset.sum_congr rfl fun i _ => ?_⟩
  · dsimp only
    rw [add_div, mul_div_cancel_left₀ _ hr'.ne', (hℓ i).2]
  · refine hb.comp (f := fun p : Fin k × ℝ => (p.1, p.2 / r ^ 2))
      ⟨fun p hp => ⟨div_nonneg hp.1 hr'.le, (div_lt_iff₀' hr').2 hp.2⟩, fun p _ q _ h => ?_,
        fun p hp => ⟨(p.1, r ^ 2 * p.2), ⟨mul_nonneg hr'.le hp.1, mul_lt_mul_of_pos_left hp.2 hr'⟩,
          Prod.ext rfl (mul_div_cancel_left₀ _ hr'.ne')⟩⟩
    exact Prod.ext (Prod.ext_iff.1 h).1 ((div_left_inj' hr'.ne').1 (Prod.ext_iff.1 h).2)
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ hr'.ne', zero_div,
      mul_div_cancel_left₀ _ hr'.ne', Complex.real_smul, Complex.ofReal_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr))]

/-- Values: the spinors `exp (2πikx) θ` have the same integrals on a circle of any length. -/
theorem isPairing_scale_mode_iff {r : ℝ} (hr : r ≠ 0) (k m : ℤ) (w : ℂ) :
    ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).scale hr).IsPairing (mode ⊤ 0 k)
      (mode ⊤ 0 m) w ↔ w = if k + m = 0 then 1 else 0 :=
  have h := isPairing_scale hr (isPairing_mode k m)
  ⟨fun h' => h'.unique isPoint_superDomain h, fun h' => h' ▸ h⟩

/-- Green's formula: the product of two harmonic spinors near the core of a cylinder has the same
integral over both ends. -/
theorem green {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
    {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
    {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im}
    {U : Opens (cylinder 0 hτ h0).surface.total.space} (hU : (cylinder 0 hτ h0).core ⊆ U) {a b}
    (ha : a ∈ harmonicSpinors (cylinder 0 hτ h0).surface U)
    (hb : b ∈ harmonicSpinors (cylinder 0 hτ h0).surface U)
    {a₀ a₁ b₀ b₁ : (circle ⊤ 0).core.oddFunctions ⊤}
    (ha₀ : ((cylinder 0 hτ h0).incoming.comp (circle ⊤ 0).inclGerm).IsPullback a a₀.1)
    (ha₁ : ((cylinder 0 hτ h0).outgoing.comp (circle ⊤ 0).inclGerm).IsPullback a a₁.1)
    (hb₀ : ((cylinder 0 hτ h0).incoming.comp (circle ⊤ 0).inclGerm).IsPullback b b₀.1)
    (hb₁ : ((cylinder 0 hτ h0).outgoing.comp (circle ⊤ 0).inclGerm).IsPullback b b₁.1) {w₀ w₁ : ℂ}
    (h₀ : (circle ⊤ 0).IsPairing a₀ b₀ w₀) (h₁ : (circle ⊤ 0).IsPairing a₁ b₁ w₁) : w₀ = w₁ :=
  pairing_eq hU ha hb ha₀ ha₁ hb₀ hb₁ h₀ h₁

/-- The curves through the core run backwards if the sides are exchanged. -/
theorem curves_exchange {a b : Y.core.oddFunctions ⊤} {k : ℕ} {ℓ : Fin k → ℝ}
    {γ : Fin k → ℝ → Y.core.space} {F : Fin k → ℝ → ℂ} (h : Y.Curves a b k ℓ γ F) :
    (exchange Y).Curves a b k ℓ (fun i t => γ i (-t)) fun i t => -F i (-t) where
  pos := h.pos
  periodic i t := by
    have := h.periodic i (-(t + ℓ i))
    rwa [neg_add, neg_add_cancel_right, eq_comm, ← neg_add] at this
  bijOn := by
    refine ⟨fun _ _ => trivial, fun p hp p' hp' e => ?_, fun y _ => ?_⟩
    · obtain ⟨i, t⟩ := p
      obtain ⟨j, u⟩ := p'
      obtain ⟨rfl, n, hn⟩ := h.eq_of_eq e
      have h₁ : (-1 : ℝ) < n := by
        by_contra h'
        nlinarith [h.pos i, hp.1, hp.2, hp'.1, hp'.2]
      have h₂ : (n : ℝ) < 1 := by
        by_contra h'
        nlinarith [h.pos i, hp.1, hp.2, hp'.1, hp'.2]
      obtain rfl : n = 0 := by
        have h₁ : -1 < n := by exact_mod_cast h₁
        have h₂ : n < 1 := by exact_mod_cast h₂
        omega
      rw [Int.cast_zero, zero_mul, add_zero, neg_inj] at hn
      exact Prod.ext rfl hn.symm
    · obtain ⟨i, t, e⟩ := h.exists_eq y
      refine ⟨(i, toIcoMod (h.pos i) 0 (-t)), by simpa using toIcoMod_mem_Ico (h.pos i) 0 (-t), ?_⟩
      change γ i (-toIcoMod (h.pos i) 0 (-t)) = y
      rw [toIcoMod, neg_sub, sub_neg_eq_add, add_comm, zsmul_eq_mul, (h.periodic i).int_mul, e]
  exists_coord i t c hc hy := by
    obtain ⟨ε, v, hε, hz, hp, f, g, hf, hg, e⟩ := h.exists_coord i (-t) c hc hy
    refine ⟨-ε, v, ?_, ?_, ?_, f, g, hf, hg, ?_⟩
    · rcases hε with rfl | rfl <;> simp
    · filter_upwards [(continuous_neg.tendsto t).eventually hz] with r hr
      rwa [neg_mul_comm]
    · obtain ⟨σ, hσ, hs⟩ := Y.exists_sign ⟨_, rfl⟩ hc hy
      obtain rfl : σ = ε := by
        obtain ⟨y, hy, h₁, h₂⟩ := ((mem_closure_iff_frequently.1 (Y.core_subset_closure
          ⟨γ i (-t), rfl⟩).1).and_eventually (hp.and hs)).exists
        obtain ⟨z, hz, h₁⟩ := h₁ hy
        have h₂ := (h₂ z hz).1.1 hy
        rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> first | rfl | linarith
      filter_upwards [hs, c.domain.2.mem_nhds hy] with y h₁ h₂ h₃
      obtain ⟨z, hz⟩ := exists_hasValue h₂ c.coords.z
      exact ⟨z, hz, by linarith [(h₁ z hz).2.1 h₃]⟩
    · rw [e]
      push_cast
      ring

/-- The integral changes its sign with the sides of the collar, which orient the core. -/
theorem isPairing_exchange (a b : Y.core.oddFunctions ⊤) (w : ℂ) :
    (exchange Y).IsPairing a b w ↔ Y.IsPairing a b (-w) := by
  have key (Y : Collar S) (a b : Y.core.oddFunctions ⊤) (w : ℂ) (hw : Y.IsPairing a b w) :
      (exchange Y).IsPairing a b (-w) := by
    obtain ⟨hS, k, ℓ, γ, F, h, rfl⟩ := Collar.isPairing_iff.1 hw
    have hF (i : Fin k) : Function.Periodic (F i) (ℓ i) := fun t =>
      (h.eventually_eq hS h (h.periodic i t)).2
    refine Collar.isPairing_iff.2 ⟨hS, k, ℓ, _, _, curves_exchange h, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hF i).intervalIntegral_add_eq (-ℓ i) 0
    rw [neg_add_cancel, zero_add] at this
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero, this]
  exact ⟨fun h => key (exchange Y) a b w h, fun h => neg_neg w ▸ key Y a b _ h⟩

end Pairing

section CliffordAlgebra

open ModuleSheaf

variable {S : CSManifold.{0}} {Y : Collar S} {V W : ModuleSheaf S} {m : Bilinear V V V}
  {m' : Bilinear W W W} {e : V.sections ⊤} {e' : W.sections ⊤}
  {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤} {j' : Y.core.oddFunctions ⊤ →ₗ[ℂ] W.sections ⊤}

/-- The Clifford algebra of a collar is unique up to isomorphism. -/
theorem exists_iso (h : Y.IsCliffordAlgebra m e j) (h' : Y.IsCliffordAlgebra m' e' j') :
    ∃ (L : Hom (.id S) V W) (L' : Hom (.id S) W V), L'.comp L = .id V ∧ L.comp L' = .id W ∧
      L.app ⊤ e = e' ∧ (∀ x y, L.app ⊤ (m.app ⊤ x y) = m'.app ⊤ (L.app ⊤ x) (L.app ⊤ y)) ∧
        ∀ a, L.app ⊤ (j a) = j' a := by
  obtain ⟨L, ⟨h₁, h₂, h₃⟩, -⟩ := h.2.2 m' e' j' h'.2.1
  obtain ⟨L', ⟨h₁', h₂', h₃'⟩, -⟩ := h'.2.2 m e j h.2.1
  refine ⟨L, L', (h.2.2 m e j h.2.1).unique ⟨?_, fun x y => ?_, fun a => ?_⟩
      ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩, (h'.2.2 m' e' j' h'.2.1).unique
      ⟨?_, fun x y => ?_, fun a => ?_⟩ ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩, h₁, h₂, h₃⟩
  · exact (congrArg (L'.app ⊤) h₁).trans h₁'
  · exact (congrArg (L'.app ⊤) (h₂ x y)).trans (h₂' _ _)
  · exact (congrArg (L'.app ⊤) (h₃ a)).trans (h₃' a)
  · exact (congrArg (L.app ⊤) h₁').trans h₁
  · exact (congrArg (L.app ⊤) (h₂' x y)).trans (h₂ _ _)
  · exact (congrArg (L.app ⊤) (h₃' a)).trans (h₃ a)

/-- Every collar over the point has a Clifford algebra. -/
theorem exists_isCliffordAlgebra (hS : S.IsPoint) (Y : Collar S) :
    ∃ (V : ModuleSheaf S) (m : Bilinear V V V) (e : V.sections ⊤)
      (j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤), Y.IsCliffordAlgebra m e j :=
  Y.exists_isCliffordAlgebra hS

/-- The algebraic Clifford algebra of the quadratic form `½ ∮ a a` is a dense subalgebra of the
Clifford algebra of a collar. -/
theorem exists_injective_denseRange (h : Y.IsCliffordAlgebra m e j)
    {Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤)} (hQ : ∀ a, Y.IsPairing a a (2 * Q a)) :
    ∃ Φ : CliffordAlgebra Q →ₗ[ℂ] V.sections ⊤, Function.Injective Φ ∧ DenseRange Φ ∧ Φ 1 = e ∧
      (∀ x y, Φ (x * y) = m.app ⊤ (Φ x) (Φ y)) ∧ ∀ a, Φ (CliffordAlgebra.ι Q a) = j a :=
  h.exists_injective_denseRange hQ

/-- The factor in this form does not matter: the Clifford algebra of the form `∮ a a` is the same
subalgebra, with the generators `√2 j a`. -/
theorem exists_injective_denseRange_sqrt (h : Y.IsCliffordAlgebra m e j)
    {Q : QuadraticForm ℂ (Y.core.oddFunctions ⊤)} (hQ : ∀ a, Y.IsPairing a a (Q a)) :
    ∃ Φ : CliffordAlgebra Q →ₗ[ℂ] V.sections ⊤, Function.Injective Φ ∧ DenseRange Φ ∧ Φ 1 = e ∧
      (∀ x y, Φ (x * y) = m.app ⊤ (Φ x) (Φ y)) ∧
        ∀ a, Φ (CliffordAlgebra.ι Q a) = ((√2 : ℝ) : ℂ) • j a := by
  obtain ⟨Φ, hΦ, hΦ', h₁, hm, hj⟩ := h.exists_injective_denseRange (Q := (2⁻¹ : ℂ) • Q)
    fun a => (mul_inv_cancel_left₀ two_ne_zero (Q a)).symm ▸ hQ a
  have h₂ : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  let i : Q.IsometryEquiv ((2⁻¹ : ℂ) • Q) :=
    { LinearEquiv.smulOfNeZero ℂ _ ((√2 : ℝ) : ℂ) fun h => by simp [h] at h₂ with
      map_app' := fun a => (congrArg ((2⁻¹ : ℂ) • ·) ((QuadraticMap.map_smul Q _ a).trans
        (congrArg (· • Q a) h₂))).trans (inv_smul_smul₀ two_ne_zero (Q a)) }
  let F := CliffordAlgebra.equivOfIsometry i
  exact ⟨Φ ∘ₗ F.toLinearMap, hΦ.comp F.injective,
    (congrArg Dense (F.surjective.range_comp Φ)).mpr hΦ', (congrArg Φ (map_one F)).trans h₁,
    fun x y => (congrArg Φ (map_mul F x y)).trans (hm _ _),
    fun a => (congrArg Φ (CliffordAlgebra.map_apply_ι _ a)).trans ((hj _).trans (map_smul j _ a))⟩

/-- The Clifford algebra of an empty collar is the ground field. -/
theorem isCliffordAlgebra_of_isEmpty (hS : S.IsPoint) [IsEmpty Y.core.space] :
    Y.IsCliffordAlgebra (mulBilinear S) (1 : S.functions ⊤) 0 := by
  obtain ⟨B, -, -, hB⟩ := exists_bilinForm (Y := Y) hS
  have h0 (a : Y.core.oddFunctions ⊤) : a = 0 :=
    Subtype.ext (Y.core.ext_eval fun _ x _ _ => (IsEmpty.false x).elim)
  refine ⟨hS, ⟨mul_assoc (G := S.functions ⊤), fun x => ⟨one_mul (M := S.functions ⊤) x,
    mul_one (M := S.functions ⊤) x⟩, ?_, fun a => ?_, fun a b w hw => ?_⟩, fun {W} m' e' j' h => ?_⟩
  · exact @continuous_const _ _ ((Y.core.functionsTopology ⊤).induced Subtype.val) _ 0
  · exact (map_zero _).trans neg_zero.symm
  · obtain rfl : w = 0 := by rw [← (hB a b w).1 hw, h0 a, map_zero, LinearMap.zero_apply]
    exact (congrArg₂ (· + ·) (zero_mul (M₀ := S.functions ⊤) 0)
      (zero_mul (M₀ := S.functions ⊤) 0)).trans ((add_zero _).trans
        (zero_smul ℂ (A := (functionsSheaf S).sections ⊤) _).symm)
  · have he := Bilinear.parity_one h.2.1
    have h₁ := smulHom_one W e' he
    have hL (x : S.functions ⊤) : (smulHom W e' he).app ⊤ x = x • e' :=
      (hom_apply _ x).trans (congrArg (x • ·) ((W.restrict_refl ⊤ _).trans h₁))
    refine ⟨smulHom W e' he, ⟨h₁, fun x y => ?_, fun a => ?_⟩,
      fun L hL' => hom_ext (hL'.1.trans h₁.symm)⟩
    · exact (hL _).trans ((mul_smul (α := S.functions ⊤) x y e').trans
        ((congrArg₂ (m'.app ⊤ · ·) (hL x) (hL y)).trans ((m'.app_smul_left ⊤ x e' _).trans
          (congrArg _ (h.2.1 _).1))).symm)
    · rw [h0 a]
      exact (map_zero _).trans (map_zero j').symm

end CliffordAlgebra

section Circle

open ModuleSheaf

variable {V : ModuleSheaf (superDomain 0 0 ⊤)} {m : Bilinear V V V} {e : V.sections ⊤}
  {j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}

/-- Values: in the Clifford algebra of the circle of length one the elements that belong to the
spinors `exp (2πikx) θ` satisfy the canonical anticommutation relations, as the integral of two of
these spinors is one or zero. -/
theorem anticommute (h : (circle ⊤ 0).IsCliffordMap m e j) (k l : ℤ) :
    ∃ w : ℂ, (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).IsPairing (mode ⊤ 0 k) (mode ⊤ 0 l)
      w ∧ (w = if k + l = 0 then 1 else 0) ∧
      m.app ⊤ (j (mode ⊤ 0 k)) (j (mode ⊤ 0 l)) + m.app ⊤ (j (mode ⊤ 0 l)) (j (mode ⊤ 0 k)) =
        w • e :=
  ⟨_, isPairing_mode k l, rfl, h.2.2.2.2 _ _ _ (isPairing_mode k l)⟩

/-- The Clifford algebra of the circle is not zero. -/
theorem one_ne_zero (h : (circle ⊤ 0).IsCliffordAlgebra m e j) : e ≠ 0 :=
  h.one_ne_zero

/-- Values: in the Clifford algebra of the circle the square of the element that belongs to the
spinor `θ` is one half, not zero as in the exterior algebra. -/
theorem theta_mul_theta (h : (circle ⊤ 0).IsCliffordAlgebra m e j) :
    m.app ⊤ (j (mode ⊤ 0 0)) (j (mode ⊤ 0 0)) = (2⁻¹ : ℂ) • e ∧ (2⁻¹ : ℂ) • e ≠ 0 :=
  ⟨(eq_inv_smul_iff₀ two_ne_zero).2 ((two_smul ℂ _).trans (h.2.1.anticommute 0 0)),
    smul_ne_zero (inv_ne_zero two_ne_zero) (one_ne_zero h)⟩

/-- The ground field is not the Clifford algebra of the circle. -/
theorem not_isCliffordAlgebra_functions
    (j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] (functionsSheaf (superDomain 0 0 ⊤)).sections ⊤) :
    ¬ (circle ⊤ 0).IsCliffordAlgebra (mulBilinear (superDomain 0 0 ⊤))
      (1 : (superDomain 0 0 ⊤).functions ⊤) j := fun h =>
  one_ne_zero h (h.2.1.one_eq_zero fun x => by
    obtain ⟨c, rfl⟩ := isPoint_superDomain.exists_eq_algebraMap x
    exact ((superDomain 0 0 ⊤).functions ⊤).parity_algebraMap c)

/-- The spinors `exp (2πikx) θ` do not span all spinors on the circle. -/
theorem exists_notMem_span_mode :
    ∃ a, a ∉ Submodule.span ℂ (range (mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0)) := by
  let h : smoothFunctions punctured :=
    ⟨fun y => ((expNegInvGlue (splitPlane 0 y.1).2.re : ℝ) : ℂ), mem_smoothFunctions
      (F := fun y => ((expNegInvGlue (splitPlane 0 y).2.re : ℝ) : ℂ)) fun x hx =>
        (Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp
          (Complex.reCLM.contDiff.comp (splitPlane 0).contDiff.snd))).contDiffAt⟩
  have ho : circleSpinor h ∈
      (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤ := by
    have e : circleSpinor h = (circle ⊤ 0).incl.onGlobal (ofSmooth (0 + 1) h) * circleTheta :=
      map_mul (circle ⊤ 0).incl.onGlobal.toAlgHom _ _
    exact e ▸ mul_mem_oddFunctions rfl _ parity_circleTheta
  refine ⟨⟨circleSpinor h, ho⟩, fun hm => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
  obtain ⟨C, -, -, hC⟩ := exists_coefficients
  have key (t : ℝ) : c.sum (fun k z => z * wind (k * t)) = (expNegInvGlue (wind t).re : ℝ) := by
    let D := (ContinuousMap.evalCLM ℂ t).toLinearMap ∘ₗ C ∘ₗ
      ((circle ⊤ 0).core.oddFunctions ⊤).subtype
    have h₁ : D ⟨circleSpinor h, ho⟩ = _ :=
      hasCoefficient_circle_unique (hC ⟨_, ho⟩ t) (hasCoefficient_circleSpinor h t)
    have h₂ (k : ℤ) : D (mode ⊤ 0 k) = wind (k * t) :=
      hasCoefficient_circle_unique (hC _ t) (hasCoefficient_mode k t)
    rw [← hc, map_finsuppSum] at h₁
    simp only [map_smul, h₂, smul_eq_mul] at h₁
    refine h₁.trans ?_
    change ((expNegInvGlue (splitPlane 0 (circlePoint t).1.1).2.re : ℝ) : ℂ) = _
    rw [circlePoint, splitPlane_cover]
  have hw : Continuous fun t : ℝ => (wind t).re :=
    Complex.continuous_re.comp (contDiff_wind.continuous.comp Complex.continuous_ofReal)
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => c.sum fun k z => z * wind (k * t)) univ := fun t _ => by
    refine Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_const.mul
      (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)))
  have := hf.eq_of_eventuallyEq (g := 0) analyticOnNhd_const (z₀ := 1 / 2) (by
    have h₁ : (wind (1 / 2 : ℝ)).re < 0 := by
      have e : 2 * Real.pi * Complex.I * (1 / 2 : ℝ) = Real.pi * Complex.I := by push_cast; ring
      rw [wind, e, Complex.exp_pi_mul_I]
      norm_num
    filter_upwards [hw.continuousAt.eventually (gt_mem_nhds h₁)] with t ht
    rw [key, expNegInvGlue.zero_of_nonpos ht.le]
    rfl)
  have h0 := (congrFun this 0).symm.trans (key 0)
  have h₁ : (wind (0 : ℝ)).re = 1 := by simp [wind]
  rw [h₁] at h0
  exact (expNegInvGlue.pos_of_pos one_pos).ne (Complex.ofReal_injective h0)

/-- Linear maps that are continuous for the topology of a larger space and agree on some vectors
agree on the series in them. -/
theorem eq_of_tendsto_sum {H E : Type*} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {X : Submodule ℂ H} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E] {b : ℤ → X}
    {a : X} {c : ℤ → ℂ} {j j' : X →ₗ[ℂ] E}
    (ha : Filter.Tendsto (fun s : Finset ℤ => ∑ k ∈ s, c k • (b k).1) Filter.atTop (𝓝 a.1))
    (hj : Continuous j) (hj' : Continuous j') (h : ∀ k, j (b k) = j' (b k)) : j a = j' a := by
  have ha' : Filter.Tendsto (fun s : Finset ℤ => ∑ k ∈ s, c k • b k) Filter.atTop (𝓝 a) := by
    rw [nhds_induced, Filter.tendsto_comap_iff]
    exact ha.congr fun s => by simp
  refine tendsto_nhds_unique ((hj.tendsto a).comp ha')
    (((hj'.tendsto a).comp ha').congr fun s => ?_)
  simp [h]

/-- A Clifford map of the circle is continuous and so determined by the spinors `exp (2πikx) θ`,
although these do not span all spinors. -/
theorem eq_of_mode :
    (∃ a, a ∉ Submodule.span ℂ (range (mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0))) ∧
      (∃ (V : ModuleSheaf (superDomain 0 0 ⊤)) (m : Bilinear V V V) (e : V.sections ⊤)
        (j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤),
        (circle ⊤ 0).IsCliffordMap m e j ∧ e ≠ 0) ∧
      ∀ {V : ModuleSheaf (superDomain 0 0 ⊤)} {m : Bilinear V V V} {e : V.sections ⊤}
        {j j' : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤},
        (circle ⊤ 0).IsCliffordMap m e j → (circle ⊤ 0).IsCliffordMap m e j' →
          (∀ k, j (mode ⊤ 0 k) = j' (mode ⊤ 0 k)) → j = j' := by
  refine ⟨exists_notMem_span_mode, ?_, fun {V m e j j'} h h' hk => LinearMap.ext fun a => ?_⟩
  · obtain ⟨V, m, e, j, h⟩ := exists_isCliffordAlgebra isPoint_superDomain (circle ⊤ 0)
    exact ⟨V, m, e, j, h.2.1, one_ne_zero h⟩
  · obtain ⟨c, hc⟩ := exists_tendsto_sum_mode a
    let _ := (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤
    exact eq_of_tendsto_sum hc h.2.2.1 h'.2.2.1 hk

end Circle

end PairingSanity

end FurtherTheory

namespace Supplements.CollarClifford

open FurtherTheory CSManifold ModuleSheaf SuperCylinder TopologicalSpace

/-- **The circle has a Clifford algebra, not an exterior algebra**: the square of the element that
belongs to the spinor `θ` is not zero. -/
theorem exists_theta_mul_theta_ne_zero :
    ∃ (V : ModuleSheaf (superDomain 0 0 ⊤)) (m : Bilinear V V V) (e : V.sections ⊤)
      (j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤),
      (circle ⊤ 0).IsCliffordAlgebra m e j ∧
        m.app ⊤ (j (mode ⊤ 0 0)) (j (mode ⊤ 0 0)) ≠ 0 := by
  obtain ⟨V, m, e, j, h⟩ := (circle ⊤ 0).exists_isCliffordAlgebra isPoint_superDomain
  have h' := PairingSanity.theta_mul_theta h
  exact ⟨V, m, e, j, h, fun h0 => h'.2 (h'.1.symm.trans h0)⟩

end Supplements.CollarClifford

end
