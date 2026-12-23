/-
The second order term of the relator of a surface group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.FixedLetterIndex
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The index of the relator

Let `u` be a cocycle of a representation `ρ` and `Q` a function that is additive up to the pairing
`ω (u a) (ρ a (u b))` of an invariant alternating form `ω`, as is the second variation of a product
along a family of homomorphisms.  On a commutator `Q` is then the second order term of a handle,
so at the product of at least one commutator `Q` plus any quadratic function of the first order
term is negative on a plane of values of cocycles on the generators, whenever `ω ≠ 0`.

## Main results

* `Goldman.CompactErgodicity.secondOrder_commutator`: the value on a commutator.
* `Goldman.CompactErgodicity.exists_plane_relator_neg`: the negative plane.
* `Goldman.CompactErgodicity.exists_plane_relator_neg_of_form`: the same for a positive form.
-/

open scoped RealInnerProductSpace commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

section SecondOrder

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ρ : Representation ℝ Γ V} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {u : Γ → V} {Q : Γ → ℝ}
  (hu : ∀ a b, u (a * b) = u a + ρ a (u b))
  (hQ : ∀ a b, Q (a * b) = Q a + Q b + ω (u a) (ρ a (u b)))

include hu hQ in
/-- The second order term vanishes at the identity. -/
theorem secondOrder_one : Q 1 = 0 := by
  simpa [cocycle_one hu] using hQ 1 1

variable (halt : ∀ x, ω x x = 0)

include hu hQ halt in
/-- The second order term is odd. -/
theorem secondOrder_inv (a : Γ) : Q a⁻¹ = -Q a := by
  have h := hQ a a⁻¹
  rw [mul_inv_cancel, secondOrder_one hu hQ, cocycle_inv hu, map_neg, ← Module.End.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_neg, halt] at h
  linarith

include hu hQ halt in
/-- The second order term of a commutator is that of a handle. -/
theorem secondOrder_commutator (a b : Γ) :
    u ⁅a, b⁆ = (u a - ρ (a * b * a⁻¹) (u a)) +
        (ρ a (u b) - ρ (⁅a, b⁆ * a⁻¹) (ρ a (u b))) ∧
      Q ⁅a, b⁆ = ω (u a) (ρ a (u b)) + ω (u a) (-ρ (a * b * a⁻¹) (u a)) +
        ω (u a) (-ρ (⁅a, b⁆ * a⁻¹) (ρ a (u b))) + ω (ρ a (u b)) (-ρ (a * b * a⁻¹) (u a)) +
        ω (ρ a (u b)) (-ρ (⁅a, b⁆ * a⁻¹) (ρ a (u b))) +
        ω (ρ (a * b * a⁻¹) (u a)) (ρ (⁅a, b⁆ * a⁻¹) (ρ a (u b))) := by
  constructor
  · simp only [commutatorElement_def, hu, cocycle_inv hu, map_mul, Module.End.mul_apply, map_neg,
      Representation.inv_self_apply]
    abel
  · simp only [commutatorElement_def, hQ, hu, secondOrder_inv hu hQ halt, cocycle_inv hu, map_mul,
      Module.End.mul_apply, map_neg, Representation.inv_self_apply, map_add, LinearMap.add_apply,
      LinearMap.neg_apply]
    ring

end SecondOrder

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : Representation ℝ Γ V} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
/-- Both parts of the second order term of a handle are multiplied by `s ^ 2 - μ * t ^ 2` when the
moves are mapped by `s + t J`, for `J` skew with square `μ`. -/
theorem handleForm_rotate {J : V →ₗ[ℝ] V} {B E : V ≃ₗᵢ[ℝ] V} {μ : ℝ}
    (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hμ : ∀ x, J (J x) = μ • x)
    (hB : ∀ x, J (B x) = B (J x)) (hE : ∀ x, J (E x) = E (J x)) (s t : ℝ) (u v : V) :
    let K : V →ₗ[ℝ] V := s • LinearMap.id + t • J
    handleForm J B E (K u) (K v) = (s ^ 2 - μ * t ^ 2) * handleForm J B E u v ∧
      ‖handleVariation B E (K u) (K v)‖ ^ 2 =
        (s ^ 2 - μ * t ^ 2) * ‖handleVariation B E u v‖ ^ 2 := by
  intro K
  have hK : ∀ F : V ≃ₗᵢ[ℝ] V, (∀ x, J (F x) = F (J x)) → ∀ x, F (K x) = K (F x) :=
    fun F hF x => by simp [K, hF]
  have hmul : ∀ a b, ⟪J (K a), K b⟫ = (s ^ 2 - μ * t ^ 2) * ⟪J a, b⟫ := fun a b => by
    simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hμ, real_inner_smul_left, real_inner_smul_left, hJ a (J b), hμ, real_inner_smul_right,
      real_inner_comm (J b) a, inner_skew_swap hJ b a]
    ring
  refine ⟨?_, ?_⟩
  · simp only [handleForm, hK _ hB, hK _ hE, ← map_neg, hmul]
    ring
  · rw [show handleVariation B E (K u) (K v) = K (handleVariation B E u v) by
      simp only [handleVariation, hK _ hB, hK _ hE, map_add, map_sub]]
    set w := handleVariation B E u v
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 : ⟪w, J w⟫ = 0 := by rw [real_inner_comm]; exact inner_skew_self hJ w
    have h2 : ⟪J w, J w⟫ = -(μ * ⟪w, w⟫) := by rw [hJ, hμ, real_inner_smul_right]
    simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_skew_self hJ w, h1, h2]
    ring

/-- **The index of the relator.**  For an orthogonal representation, a non-zero invariant
alternating form and any bilinear form `H` some plane of values on the generators has negative
second order term plus `H` of the first order term, at the product of the commutators. -/
theorem exists_plane_relator_neg (hρ : ∀ γ x y, ⟪ρ γ x, ρ γ y⟫ = ⟪x, y⟫)
    (halt : ∀ x, ω x x = 0) (hinv : ∀ γ x y, ω (ρ γ x) (ρ γ y) = ω x y) (hω : ω ≠ 0)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {g : ℕ} (hg : 1 ≤ g) (a b : Fin g → Γ) :
    ∃ T : Submodule ℝ ((Fin g → V) × (Fin g → V)), 1 < Module.finrank ℝ T ∧
      ∀ ξ ∈ T, ξ ≠ 0 → ∀ (u : Γ → V) (Q : Γ → ℝ), (∀ a b, u (a * b) = u a + ρ a (u b)) →
        (∀ a b, Q (a * b) = Q a + Q b + ω (u a) (ρ a (u b))) → (u ∘ a, u ∘ b) = ξ →
          Q (commutatorPrefix a b g) +
            H (u (commutatorPrefix a b g)) (u (commutatorPrefix a b g)) < 0 := by
  have hswap : ∀ x y, ω x y = -ω y x := fun x y => by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linarith
  -- the skew map of the form
  let J : V →ₗ[ℝ] V :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (ω x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hJω : ∀ x y, ⟪J x, y⟫ = ω x y := fun x y => InnerProductSpace.toDual_symm_apply
  have hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫ := fun x y => by
    rw [hJω, hswap, ← hJω, real_inner_comm]
  have hJρ : ∀ γ x, J (ρ γ x) = ρ γ (J x) := fun γ x => ext_inner_right ℝ fun y => by
    rw [hJω, ← hρ γ⁻¹ (ρ γ (J x)) y, Representation.inv_self_apply, hJω,
      ← hinv γ⁻¹ (ρ γ x) y, Representation.inv_self_apply]
  -- an eigenspace of its square with non-zero eigenvalue
  have hS : (J ∘ₗ J).IsSymmetric := fun x y => by
    simp only [LinearMap.comp_apply]
    rw [hJ, hJ, neg_neg]
  obtain ⟨x₀, μ, hx₀, hμ₀, hμ⟩ :
      ∃ (x₀ : V) (μ : ℝ), J (J x₀) = μ • x₀ ∧ μ ≠ 0 ∧ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hω (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    have h0 : J ∘ₗ J = 0 := (hS.eigenvectorBasis rfl).toBasis.ext fun i => by
      have he := hS.apply_eigenvectorBasis rfl i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at he
      rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply, he]
      by_cases hev : hS.eigenvalues rfl i = 0
      · rw [hev, zero_smul]
      · rw [hcon _ _ he hev, smul_zero]
    have hJ0 : J x = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      rw [hJ, show J (J x) = 0 from LinearMap.congr_fun h0 x, inner_zero_right, neg_zero]
    rw [← hJω, hJ0]
    simp
  clear_value J
  let W : Submodule ℝ V := LinearMap.ker (J ∘ₗ J - μ • LinearMap.id)
  have hW : ∀ {x}, x ∈ W ↔ J (J x) = μ • x := fun {x} => by
    simp [W, sub_eq_zero]
  have hμW : μ < 0 := by
    have h1 : 0 < ⟪x₀, x₀⟫ := real_inner_self_pos.2 hμ
    have h2 : ⟪x₀, J (J x₀)⟫ = -⟪J x₀, J x₀⟫ := by
      rw [hJ x₀ (J x₀), neg_neg]
    rw [hx₀, real_inner_smul_right] at h2
    rcases lt_or_gt_of_ne hμ₀ with h | h
    · exact h
    · nlinarith [real_inner_self_nonneg (x := J x₀), mul_pos h h1]
  have hne : Nontrivial W := ⟨⟨x₀, hW.2 hx₀⟩, 0, fun h => hμ (congrArg Subtype.val h)⟩
  have hρW : ∀ γ, ∀ x ∈ W, ρ γ x ∈ W := fun γ x hx => by
    rw [hW] at hx ⊢
    rw [hJρ, hJρ, hx, map_smul]
  have hJW : ∀ x ∈ W, J x ∈ W := fun x hx => by
    rw [hW] at hx ⊢
    rw [hx, map_smul]
  let R : Γ → W ≃ₗᵢ[ℝ] W := fun γ =>
    (LinearEquiv.ofLinearMap ((ρ γ).restrict (hρW γ)) ((ρ γ⁻¹).restrict (hρW γ⁻¹))
      (LinearMap.ext fun x => Subtype.ext (Representation.self_inv_apply ρ γ x.1))
      (LinearMap.ext fun x => Subtype.ext (Representation.inv_self_apply ρ γ x.1))).isometryOfInner
        fun x y => hρ γ x.1 y.1
  let JW : W →ₗ[ℝ] W := J.restrict hJW
  have hcomm : ∀ γ x, JW (R γ x) = R γ (JW x) := fun γ x => Subtype.ext (hJρ γ x.1)
  have hJWskew : ∀ x y : W, ⟪JW x, y⟫ = -⟪x, JW y⟫ := fun x y => hJ x.1 y.1
  have hJWsq : ∀ x : W, JW (JW x) = μ • x := fun x => Subtype.ext (hW.1 x.2)
  have hJWinj : Function.Injective JW := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h := hJWsq x
    rw [hx, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hμ₀
  -- a bound for the form of the first order term
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, H x x ≤ C * ‖x‖ ^ 2 := by
    let H' : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ H)
    refine ⟨‖H'‖, fun x => (le_abs_self _).trans ?_⟩
    rw [pow_two, ← mul_assoc]
    exact H'.le_opNorm₂ x x
  -- the first handle
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  set i₀ : Fin (1 + m) := ⟨0, by omega⟩
  set β := a i₀ * b i₀ * (a i₀)⁻¹
  set ε := ⁅a i₀, b i₀⁆ * (a i₀)⁻¹
  obtain ⟨p, q, hneg⟩ := exists_handleForm_add_neg (B := R β) (E := R ε)
    (fun w => C * ‖w‖ ^ 2) hJWskew hJWinj (hcomm β) (hcomm ε)
  -- the plane
  let K : ℝ × ℝ → W →ₗ[ℝ] W := fun st => st.1 • LinearMap.id + st.2 • JW
  let Φ : ℝ × ℝ →ₗ[ℝ] (Fin (1 + m) → V) × (Fin (1 + m) → V) :=
    { toFun := fun st => (Pi.single i₀ (K st p : V), Pi.single i₀ (ρ (a i₀)⁻¹ (K st q : V)))
      map_add' := fun x y => by
        simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Submodule.coe_add, Submodule.coe_smul, Prod.fst_add, Prod.snd_add, map_add, map_smul,
          Prod.mk_add_mk, add_smul]
        refine Prod.ext ?_ ?_ <;> (simp only [Pi.single_add]; abel)
      map_smul' := fun r x => by
        simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Submodule.coe_add, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
          Prod.smul_mk, smul_add, mul_smul, smul_eq_mul, RingHom.id_apply, ← Pi.single_smul] }
  have hfac : ∀ st : ℝ × ℝ, st ≠ 0 → handleForm JW (R β) (R ε) (K st p) (K st q) +
      C * ‖handleVariation (R β) (R ε) (K st p) (K st q)‖ ^ 2 < 0 := fun st hst => by
    obtain ⟨h1, h2⟩ := handleForm_rotate hJWskew hJWsq (hcomm β) (hcomm ε) st.1 st.2 p q
    rw [h1, h2, mul_left_comm, ← mul_add]
    refine mul_neg_of_pos_of_neg ?_ hneg
    rcases eq_or_ne st.2 0 with h2 | h2
    · have h1 : st.1 ≠ 0 := fun h => hst (Prod.ext h h2)
      rw [h2]
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_nonneg st.1, sq_pos_of_ne_zero h2]
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun st hst => by
    by_contra hne
    have hp : K st p = 0 := Subtype.ext <| by
      simpa [Φ] using congrFun (congrArg Prod.fst hst) i₀
    have hq : K st q = 0 := Subtype.ext <| by
      simpa [Φ] using congrArg (ρ (a i₀)) (congrFun (congrArg Prod.snd hst) i₀)
    have := hfac st hne
    simp [hp, hq, handleForm, handleVariation] at this
  refine ⟨LinearMap.range Φ, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
    norm_num
  rintro _ ⟨st, rfl⟩ hne u Q hu hQ huξ
  have hua : ∀ i, u (a i) = (Φ st).1 i := fun i => congrFun (congrArg Prod.fst huξ) i
  have hub : ∀ i, u (b i) = (Φ st).2 i := fun i => congrFun (congrArg Prod.snd huξ) i
  have hrest : ∀ n, 1 ≤ n → n ≤ 1 + m →
      u (commutatorPrefix a b n) = u ⁅a i₀, b i₀⁆ ∧
        Q (commutatorPrefix a b n) = Q ⁅a i₀, b i₀⁆ := by
    intro n hn hnm
    induction n, hn using Nat.le_induction with
    | base =>
      have h1 : commutatorPrefix a b 1 = ⁅a i₀, b i₀⁆ := by
        simpa [i₀] using commutatorPrefix_succ a b i₀
      rw [h1]
      exact ⟨rfl, rfl⟩
    | succ n hn ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hnm)
      set i : Fin (1 + m) := ⟨n, hnm⟩
      have hi : i ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i, i₀] at this; omega
      have ha : u (a i) = 0 := by simp [hua, Φ, hi]
      have hb : u (b i) = 0 := by simp [hub, Φ, hi]
      obtain ⟨h1, h2⟩ := secondOrder_commutator hu hQ halt (a i) (b i)
      rw [commutatorPrefix_succ a b i, hu, hQ, ih1, ih2, h1, h2, ha, hb]
      simp
  obtain ⟨hu₁, hQ₁⟩ := secondOrder_commutator hu hQ halt (a i₀) (b i₀)
  have ha₁ : u (a i₀) = (K st p : V) := by simp [hua, Φ]
  have hb₁ : ρ (a i₀) (u (b i₀)) = (K st q : V) := by simp [hub, Φ]
  rw [ha₁, hb₁] at hu₁ hQ₁
  rw [(hrest _ hg le_rfl).1, (hrest _ hg le_rfl).2, hQ₁]
  have hsum : u ⁅a i₀, b i₀⁆ =
      ((handleVariation (R β) (R ε) (K st p) (K st q) : W) : V) := hu₁
  rw [hsum]
  have hlt := hfac st fun h => hne (by rw [h, map_zero])
  refine lt_of_le_of_lt (add_le_add (le_of_eq ?_) (hC _)) hlt
  simp only [← hJω]
  rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The index of the relator, for a representation that preserves a positive symmetric form. -/
theorem exists_plane_relator_neg_of_form [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {ρ : Representation ℝ Γ V} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, β x y = β y x) (hpos : ∀ x, x ≠ 0 → 0 < β x x)
    (hρ : ∀ γ x y, β (ρ γ x) (ρ γ y) = β x y)
    (halt : ∀ x, ω x x = 0) (hinv : ∀ γ x y, ω (ρ γ x) (ρ γ y) = ω x y) (hω : ω ≠ 0)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {g : ℕ} (hg : 1 ≤ g) (a b : Fin g → Γ) :
    ∃ T : Submodule ℝ ((Fin g → V) × (Fin g → V)), 1 < Module.finrank ℝ T ∧
      ∀ ξ ∈ T, ξ ≠ 0 → ∀ (u : Γ → V) (Q : Γ → ℝ), (∀ a b, u (a * b) = u a + ρ a (u b)) →
        (∀ a b, Q (a * b) = Q a + Q b + ω (u a) (ρ a (u b))) → (u ∘ a, u ∘ b) = ξ →
          Q (commutatorPrefix a b g) +
            H (u (commutatorPrefix a b g)) (u (commutatorPrefix a b g)) < 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => β x y
      conj_inner_symm := fun x y => by simpa using hsym y x
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by_contra fun hx' => (hpos x hx').ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  exact exists_plane_relator_neg hρ halt hinv hω H hg a b

end Goldman.CompactErgodicity
