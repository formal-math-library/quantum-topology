import Canon.CategoryTheory.Monoidal.Action.VecG
import Canon.RingTheory.GradedAlgebra.StronglyGraded
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

universe t u v w

open CategoryTheory

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- `ψˣ(x y₁ x⁻¹, x y₂ x⁻¹) = ψ(y₁, y₂)`: conjugation is by `x`, not `x⁻¹`.
Catalogue: rt-con-conjugate-subgroup-conjugate-cocycle. -/
theorem conjugateCocycle_conj {M : Type*} (H : Subgroup G) (x : G) (ψ : H × H → M) (y₁ y₂ : H) :
    H.conjugateCocycle x ψ (⟨x * y₁ * x⁻¹, ⟨y₁, y₁.2, rfl⟩⟩, ⟨x * y₂ * x⁻¹, ⟨y₂, y₂.2, rfl⟩⟩) =
      ψ (y₁, y₂) := by
  have h : ∀ y : H, (MulEquiv.subgroupMap (MulAut.conj x) H).symm
      ⟨x * y * x⁻¹, ⟨y, y.2, rfl⟩⟩ = y := fun y =>
    (MulEquiv.subgroupMap (MulAut.conj x) H).symm_apply_eq.2 (Subtype.ext rfl)
  simp only [conjugateCocycle, h]

/-- Degenerate case `x = 1`: conjugating by the identity does not change the cocycle.
Catalogue: rt-con-conjugate-subgroup-conjugate-cocycle. -/
theorem conjugateCocycle_one {M : Type*} (H : Subgroup G) (ψ : H × H → M) (y₁ y₂ : H)
    (m₁ : (y₁ : G) ∈ H.map (MulAut.conj (1 : G) : G →* G))
    (m₂ : (y₂ : G) ∈ H.map (MulAut.conj (1 : G) : G →* G)) :
    H.conjugateCocycle 1 ψ (⟨y₁, m₁⟩, ⟨y₂, m₂⟩) = ψ (y₁, y₂) := by
  have h : ∀ (y : H) (m : (y : G) ∈ H.map (MulAut.conj (1 : G) : G →* G)),
      (MulEquiv.subgroupMap (MulAut.conj (1 : G)) H).symm ⟨y, m⟩ = y := fun y _ =>
    (MulEquiv.subgroupMap (MulAut.conj (1 : G)) H).symm_apply_eq.2 (Subtype.ext (by simp))
  simp only [conjugateCocycle, h]

/-- The conjugate of a 2-cocycle (trivial coefficients) is a 2-cocycle.
Catalogue: rt-con-conjugate-subgroup-conjugate-cocycle. -/
theorem conjugateCocycle_isCocycle {M : Type*} [CommGroup M] (H : Subgroup G) (x : G)
    (ψ : H × H → M) (hψ : ∀ a b c : H, ψ (a * b, c) * ψ (a, b) = ψ (b, c) * ψ (a, b * c)) :
    ∀ a b c, H.conjugateCocycle x ψ (a * b, c) * H.conjugateCocycle x ψ (a, b) =
      H.conjugateCocycle x ψ (b, c) * H.conjugateCocycle x ψ (a, b * c) := by
  intro a b c
  simp only [conjugateCocycle, map_mul]
  exact hψ _ _ _

end Subgroup

namespace CategoryTheory.EquivariantGradedSpace

section Fibre

variable {k : Type u} [Field k] {A : Type v} {X : Type w}

/-- The functions `X → k` vanishing off the fibre `p⁻¹ {a}`. -/
def fibre (p : X → A) (a : A) : Submodule k (X → k) :=
  ⨅ (x : X) (_ : p x ≠ a), LinearMap.ker (LinearMap.proj x)

/-- Membership in `fibre p a`. -/
theorem mem_fibre (p : X → A) (a : A) (v : X → k) :
    v ∈ fibre p a ↔ ∀ x, p x ≠ a → v x = 0 := by
  simp [fibre]

/-- The fibres of `p` decompose `X → k` as an internal direct sum. -/
theorem isInternal_fibre [Fintype X] [DecidableEq X] [DecidableEq A] (p : X → A) :
    DirectSum.IsInternal (fibre (k := k) p) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro a
    rw [Submodule.disjoint_def]
    intro v hv hv'
    have hle : (⨆ (b : A) (_ : b ≠ a), fibre (k := k) p b) ≤
        ⨅ (x : X) (_ : p x = a), LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) x) := by
      refine iSup₂_le fun b hb w hw => ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
      intro x hx
      exact (mem_fibre p b w).1 hw x (hx ▸ hb.symm)
    have h' := hle hv'
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at h'
    funext x
    by_cases hx : p x = a
    · exact h' x hx
    · exact (mem_fibre p a v).1 hv x hx
  · rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem (p x) ?_
    refine (mem_fibre p (p x) _).2 fun y hy => ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hy rfl

/-- `fibre p a` is nonzero exactly when `a` is a value of `p`. -/
theorem fibre_ne_bot_iff [DecidableEq X] (p : X → A) (a : A) :
    fibre (k := k) p a ≠ ⊥ ↔ a ∈ Set.range p := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    by_contra hr
    exact hne (funext fun x => (mem_fibre p a v).1 hv x fun hx => hr ⟨x, hx⟩)
  · rintro ⟨x, rfl⟩
    refine ⟨Pi.single x 1, (mem_fibre p (p x) _).2 fun y hy => ?_, by simp⟩
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hy rfl

end Fibre

variable {k : Type u} [Field k] {A : Type v} [Group A] [DecidableEq A] {B : Type w} [Group B]
  {φ : B →* A} {ξ : B × B → kˣ}

/-- The twisted group algebra `k_ξ[B]` (a function `v : B → k` is `Σ_c v(c) e_c`), graded
through `φ` (`e_c` in degree `φ c`), with `act b` the right multiplication by `e_b`, where
`e_c e_b = ξ(c, b) e_{cb}`; it is an object of `N` when `ξ` is a 2-cocycle. -/
def twistedRegular [Fintype B] [DecidableEq B] (φ : B →* A) (ξ : B × B → kˣ)
    (hξ : ∀ a b c : B, ξ (a, b) * ξ (a * b, c) = ξ (b, c) * ξ (a, b * c)) :
    EquivariantGradedSpace.{max u w} k φ ξ where
  carrier := B → k
  grading := fibre φ
  isInternal := isInternal_fibre φ
  act b :=
    { toFun := fun v c => (ξ (c * b⁻¹, b) : k) * v (c * b⁻¹)
      invFun := fun v c => ((ξ (c, b))⁻¹ : kˣ) * v (c * b)
      map_add' := fun v w => funext fun c => by simp [mul_add]
      map_smul' := fun r v => funext fun c => by simp [mul_left_comm]
      left_inv := fun v => funext fun c => by simp
      right_inv := fun v => funext fun c => by simp }
  act_mem b a v hv := by
    refine (mem_fibre _ _ _).2 fun c hc => ?_
    have h : φ (c * b⁻¹) ≠ a := by
      intro h
      apply hc
      rw [← h, map_mul, map_inv, inv_mul_cancel_right]
    simp [(mem_fibre _ _ _).1 hv _ h]
  act_mul b₁ b₂ v := by
    funext c
    obtain ⟨d, rfl⟩ : ∃ d, c = d * (b₁ * b₂) := ⟨c * (b₁ * b₂)⁻¹, (inv_mul_cancel_right _ _).symm⟩
    have h := congrArg Units.val (hξ d b₁ b₂)
    push_cast at h
    change (ξ (d * (b₁ * b₂) * b₂⁻¹, b₂) : k) * ((ξ (d * (b₁ * b₂) * b₂⁻¹ * b₁⁻¹, b₁) : k) *
        v (d * (b₁ * b₂) * b₂⁻¹ * b₁⁻¹)) = (ξ (b₁, b₂) : k) *
          ((ξ (d * (b₁ * b₂) * (b₁ * b₂)⁻¹, b₁ * b₂) : k) * v (d * (b₁ * b₂) * (b₁ * b₂)⁻¹))
    rw [← mul_assoc d b₁ b₂, mul_inv_cancel_right, mul_inv_cancel_right, mul_assoc d b₁ b₂,
      mul_inv_cancel_right]
    rw [← mul_assoc, ← mul_assoc, mul_comm (ξ (d * b₁, b₂) : k), h]

/-- The regular object `k[B]`, graded through `φ`, with right multiplication. -/
abbrev regular (k : Type u) [Field k] [Fintype B] [DecidableEq B] (φ : B →* A) :
    EquivariantGradedSpace.{max u w} k φ 1 :=
  twistedRegular φ 1 fun _ _ _ => rfl

/-- Non-vacuity: for `ξ = 1` and `B` finite, `N` has an object with a nonzero vector (the regular
object `k[B]`).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem exists_ne_zero_of_xi_one (k : Type u) [Field k] [Fintype B] [DecidableEq B]
    (φ : B →* A) :
    ∃ V : EquivariantGradedSpace.{max u w} k φ 1, ∃ v : V.carrier, v ≠ 0 ∧ v ∈ V.grading 1 := by
  refine ⟨regular k φ, Pi.single 1 1, show (Pi.single 1 1 : B → k) ≠ 0 by simp, ?_⟩
  refine (mem_fibre _ _ _).2 fun c hc => ?_
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hc (map_one φ)

/-- Right equivariance: the regular object `k[B]` (basis `e_c`, `c : B`, with `e_c` in degree
`φ c`, and `act b` the right multiplication `e_c ↦ e_{cb}`) is an object of `N`; its grading axiom,
`act b : V_a → V_{a φ(b)}`, is proved here. In the left convention `act b : V_a → V_{φ(b) a}` the
right multiplication would have to move `e_c` to degree `φ b * φ c`, which fails for nonabelian
groups.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem exists_regular (k : Type u) [Field k] [Fintype B] [DecidableEq B] (φ : B →* A) :
    ∃ V : EquivariantGradedSpace.{max u w} k φ 1, ∃ e : B → V.carrier, ∀ b c : B,
      e c ≠ 0 ∧ e c ∈ V.grading (φ c) ∧ V.act b (e c) = e (c * b) := by
  refine ⟨{ carrier := B → k
            grading := fibre φ
            isInternal := isInternal_fibre φ
            act := (regular k φ).act
            act_mem := fun b a v hv => ?_
            act_mul := (regular k φ).act_mul }, fun c => Pi.single c 1, fun b c => ⟨?_, ?_, ?_⟩⟩
  · refine (mem_fibre _ _ _).2 fun c hc => ?_
    have h : φ (c * b⁻¹) ≠ a := by
      intro h
      apply hc
      rw [← h, map_mul, map_inv, inv_mul_cancel_right]
    change ((1 : kˣ) : k) * v (c * b⁻¹) = 0
    rw [(mem_fibre _ _ _).1 hv _ h, mul_zero]
  · show (Pi.single c 1 : B → k) ≠ 0
    simp
  · refine (mem_fibre _ _ _).2 fun x hx => ?_
    change Pi.single (M := fun _ => k) c 1 x = 0
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact hx rfl
  · funext x
    change ((1 : kˣ) : k) * Pi.single (M := fun _ => k) c 1 (x * b⁻¹) = _
    simp only [Units.val_one, one_mul, Pi.single_apply, mul_inv_eq_iff_eq_mul]

/-- The unit of `B` acts by the scalar `ξ(1, 1)` (the identity when `ξ` is normalised).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem act_one_apply (V : EquivariantGradedSpace.{t} k φ ξ) (v : V.carrier) :
    V.act 1 v = (ξ (1, 1) : k) • v := by
  have h := V.act_mul 1 1 ((V.act 1).symm v)
  rwa [LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.apply_symm_apply] at h

/-- A nonzero object exists only if `ξ` satisfies the 2-cocycle identity.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem cocycle_of_ne_zero (V : EquivariantGradedSpace.{t} k φ ξ) {v : V.carrier} (hv : v ≠ 0)
    (b₁ b₂ b₃ : B) :
    ξ (b₁, b₂) * ξ (b₁ * b₂, b₃) = ξ (b₂, b₃) * ξ (b₁, b₂ * b₃) := by
  have h₁ := V.act_mul b₂ b₃ (V.act b₁ v)
  rw [V.act_mul b₁ b₂, map_smul, V.act_mul (b₁ * b₂) b₃, V.act_mul b₁ (b₂ * b₃), smul_smul,
    smul_smul, ← mul_assoc b₁ b₂ b₃] at h₁
  have hw : V.act (b₁ * b₂ * b₃) v ≠ 0 := by
    simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using hv
  exact Units.ext (by push_cast; exact smul_left_injective k hw h₁)

/-- In `δ_g ⊗ V` a vector of `V_a` has degree `g a` (the action of `Vec_G` is on the left).
Catalogue: rt-con-module-category-m-vec-g. -/
theorem mem_shift_grading {G : Type v} [Group G] [DecidableEq G] {H : Subgroup G}
    {ψ : H × H → kˣ} (V : VecGModule.{t} k H ψ) (g a : G) {v : V.carrier} (h : v ∈ V.grading a) :
    v ∈ ((shift g).obj V).grading (g * a) := by
  change v ∈ V.grading (g⁻¹ * (g * a))
  rwa [inv_mul_cancel_left]

/-- `δ_{g'} ⊗ (δ_g ⊗ V)` and `δ_{g'g} ⊗ V` have the same grading: `shift` is a left action.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem shift_shift_grading {G : Type v} [Group G] [DecidableEq G] {H : Subgroup G}
    {ψ : H × H → kˣ} (V : VecGModule.{t} k H ψ) (g g' : G) :
    ((shift g').obj ((shift g).obj V)).grading = ((shift (g' * g)).obj V).grading := by
  funext a
  change V.grading (g⁻¹ * (g'⁻¹ * a)) = V.grading ((g' * g)⁻¹ * a)
  rw [mul_inv_rev, mul_assoc]

end CategoryTheory.EquivariantGradedSpace

namespace CategoryTheory.VecGModule

open MonoidalCategory MonoidalLeftAction EquivariantGradedSpace

variable {k : Type u} [Field k] {G : Type v} [Group G] [DecidableEq G] {H : Subgroup G}
  {ψ : H × H → kˣ}

/-- The module associativity constraint `(δ_g ⊗ δ_{g'}) ⊙ₗ V ≅ δ_g ⊙ₗ (δ_{g'} ⊙ₗ V)` of `M(H, ψ)`
is the identity on carriers, and `δ_g ⊙ₗ (δ_{g'} ⊙ₗ V)` is graded as `δ_{g g'} ⊙ₗ V`.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem actionAssocIso_hom_apply (g g' : G) (V : VecGModule.{t} k H ψ) (v : V.carrier) :
    (αₗ (Discrete.mk g) (Discrete.mk g') V).hom.toLinearMap v = v ∧
      (Discrete.mk g ⊙ₗ Discrete.mk g' ⊙ₗ V).grading =
        ((Discrete.mk g ⊗ Discrete.mk g') ⊙ₗ V).grading := by
  refine ⟨rfl, funext fun a => ?_⟩
  change V.grading (g'⁻¹ * (g⁻¹ * a)) = V.grading ((g * g')⁻¹ * a)
  rw [mul_inv_rev, mul_assoc]

/-- Degenerate case: the unit `δ_1` acts without moving degrees.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem unit_action_grading (V : VecGModule.{t} k H ψ) (a : G) :
    (𝟙_ (Discrete G) ⊙ₗ V).grading a = V.grading a := by
  change V.grading ((1 : G)⁻¹ * a) = V.grading a
  rw [inv_one, one_mul]

/-- If `ψ` fails the 2-cocycle identity, every object of `M(H, ψ)` is zero.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem eq_zero_of_not_cocycle
    (hψ : ¬ ∀ a b c : H, ψ (a, b) * ψ (a * b, c) = ψ (b, c) * ψ (a, b * c))
    (V : VecGModule.{t} k H ψ) (v : V.carrier) : v = 0 := by
  by_contra hv
  exact hψ (cocycle_of_ne_zero V hv)

/-- For `ψ = 1` and `H` finite, `M(H, 1)` has an object with a nonzero vector.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem exists_ne_zero_of_psi_one (k : Type u) [Field k] (H : Subgroup G) [Fintype H] :
    ∃ V : VecGModule.{max u v} k H 1, ∃ v : V.carrier, v ≠ 0 :=
  ⟨regular k H.subtype, Pi.single 1 1, show (Pi.single 1 1 : H → k) ≠ 0 by simp⟩

/-- The object `δ_H = k_ψ[H]` (the twisted group algebra, graded by the inclusion `H ≤ G`, with
right multiplication) lies in `M(H, ψ)` for a 2-cocycle `ψ`, and its support is `H`.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem deltaH_grading_ne_bot_iff [Fintype H]
    (hψ : ∀ a b c : H, ψ (a, b) * ψ (a * b, c) = ψ (b, c) * ψ (a, b * c)) (g : G) :
    (twistedRegular H.subtype ψ hψ : VecGModule.{max u v} k H ψ).grading g ≠ ⊥ ↔ g ∈ H := by
  change fibre H.subtype g ≠ ⊥ ↔ g ∈ H
  rw [fibre_ne_bot_iff, Subgroup.coe_subtype, Subtype.range_coe, SetLike.mem_coe]

/-- The shift `δ_x ⊗ δ_H` of `δ_H = k_ψ[H]` has support the coset `xH`.
Catalogue: rt-con-module-category-m-vec-g. -/
theorem shift_deltaH_grading_ne_bot_iff [Fintype H]
    (hψ : ∀ a b c : H, ψ (a, b) * ψ (a * b, c) = ψ (b, c) * ψ (a, b * c)) (x g : G) :
    ((shift x).obj (twistedRegular H.subtype ψ hψ : VecGModule.{max u v} k H ψ)).grading g ≠ ⊥ ↔
      g ∈ x • (H : Set G) := by
  change fibre H.subtype (x⁻¹ * g) ≠ ⊥ ↔ _
  rw [fibre_ne_bot_iff, Subgroup.coe_subtype, Subtype.range_coe, mem_leftCoset_iff]

end CategoryTheory.VecGModule

namespace CategoryTheory.ExtensionTransport

/-- The constant family with identity transports satisfies the laws (the trivial extension).
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
theorem nonempty_const (G : Type*) [Group G] (Z : Type*) [Group Z] :
    Nonempty (ExtensionTransport G (fun _ => Z)) :=
  ⟨⟨fun _ _ => MulEquiv.refl Z, fun _ _ => MulEquiv.refl Z, fun _ _ _ _ => HEq.rfl,
    fun _ _ _ _ => HEq.rfl, fun _ _ _ _ => HEq.rfl⟩⟩

/-- Inversion on `ℤ` is not a transport system: `i_{1,1} ∘ i_{1,1} ≠ i_{1,1}`.
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
theorem not_exists_inv :
    ¬ ∃ T : ExtensionTransport Unit (fun _ => Multiplicative ℤ),
      ∀ f g, T.i f g = MulEquiv.inv (Multiplicative ℤ) := by
  rintro ⟨T, hT⟩
  have h := eq_of_heq (T.i_mul () () () (Multiplicative.ofAdd 1))
  simp only [hT] at h
  have h' := congrArg Multiplicative.toAdd h
  simp only [MulEquiv.inv_apply, toAdd_inv, toAdd_ofAdd, Int.reduceNeg, inv_inv,
    reduceCtorEq] at h'

/-- The law `j_{fh,g} = j_{f,hg} ∘ j_{h,g}` excludes inversion on `ℤ` as `j`:
`j_{1,1} ∘ j_{1,1} ≠ j_{1,1}`.
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
theorem not_exists_j_inv :
    ¬ ∃ T : ExtensionTransport Unit (fun _ => Multiplicative ℤ),
      ∀ f g, T.j f g = MulEquiv.inv (Multiplicative ℤ) := by
  rintro ⟨T, hT⟩
  have h := eq_of_heq (T.j_mul () () () (Multiplicative.ofAdd 1))
  simp only [hT] at h
  have h' := congrArg Multiplicative.toAdd h
  simp only [MulEquiv.inv_apply, toAdd_inv, toAdd_ofAdd, Int.reduceNeg, inv_inv,
    reduceCtorEq] at h'

end CategoryTheory.ExtensionTransport

namespace CategoryTheory.VecGPrep

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The sign `(-1)^x` of `x : ℤ/2`, as a unit of `ℚ`. -/
def sgn (x : ZMod 2) : ℚˣ := if x = 1 then -1 else 1

/-- The sign is additive: `(-1)^{x + y} = (-1)^x (-1)^y`. -/
theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y <;> simp [sgn] <;> rfl

/-- The Heisenberg 2-cocycle `ξ(a, b) = (-1)^{a₂ b₁}` on the Klein four-group. -/
def heisenberg (p : Klein × Klein) : ℚˣ :=
  sgn ((Multiplicative.toAdd p.1).2 * (Multiplicative.toAdd p.2).1)

/-- The Heisenberg function satisfies the 2-cocycle identity. -/
theorem heisenberg_cocycle (a b c : Klein) :
    heisenberg (a, b) * heisenberg (a * b, c) = heisenberg (b, c) * heisenberg (a, b * c) := by
  simp only [heisenberg, ← sgn_add, toAdd_mul, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- The automorphism `(-1)^f` of `ℤ` (written multiplicatively) attached to `f : ℤ/2`. -/
def signAut (f : Multiplicative (ZMod 2)) : Multiplicative ℤ ≃* Multiplicative ℤ :=
  if Multiplicative.toAdd f = 1 then MulEquiv.inv (Multiplicative ℤ) else MulEquiv.refl _

/-- `signAut` is an action: `(-1)^{f + h} = (-1)^f ∘ (-1)^h`. -/
theorem signAut_mul (f h : Multiplicative (ZMod 2)) (b : Multiplicative ℤ) :
    signAut (f * h) b = signAut f (signAut h b) := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    exacts [Or.inl rfl, Or.inr rfl]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h01 : ((0 : ZMod 2) = 1) = False := eq_false zero_ne_one
  rcases two (Multiplicative.toAdd f) with hf | hf <;>
    rcases two (Multiplicative.toAdd h) with hh | hh <;>
    simp [signAut, toAdd_mul, hf, hh, h11, h01]

/-- Inhabitant of `EquivariantGradedSpace`: the twisted group algebra `ℚ_ξ[K]` of the Klein
four-group `K` with the Heisenberg 2-cocycle `ξ(a, b) = (-1)^{a₂ b₁}` (not a coboundary), basis
`e_c` in degree `c` (`φ = id`), with `act b` the right multiplication by `e_b`. It is
four-dimensional, every component is nonzero, and the action is genuinely projective.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
def heisenberg_prepWitness :
    EquivariantGradedSpace.{0} ℚ (MonoidHom.id Klein) heisenberg :=
  EquivariantGradedSpace.twistedRegular (MonoidHom.id Klein) heisenberg heisenberg_cocycle

/-- Every homogeneous component `ℚ e_c` of `ℚ_ξ[K]` is nonzero.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem heisenberg_prepWitness_grading_ne_bot (c : Klein) :
    heisenberg_prepWitness.grading c ≠ ⊥ := by
  change EquivariantGradedSpace.fibre (MonoidHom.id Klein) c ≠ ⊥
  rw [EquivariantGradedSpace.fibre_ne_bot_iff]
  exact ⟨c, rfl⟩

/-- The cocycle of `ℚ_ξ[K]` is not trivial: `e₂ · e₁ = -(e₂ e₁)`, i.e. `ξ(e₂, e₁) = -1`.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem heisenberg_prepWitness_act_mul_ne :
    heisenberg (Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)) ≠ 1 ∧
      ∀ b₁ b₂ v, heisenberg_prepWitness.act b₂ (heisenberg_prepWitness.act b₁ v) =
        (heisenberg (b₁, b₂) : ℚ) • heisenberg_prepWitness.act (b₁ * b₂) v :=
  ⟨by simp [heisenberg, sgn], heisenberg_prepWitness.act_mul⟩

/-- Inhabitant of `EquivariantGradedSpace.Hom`: the identity morphism of `ℚ_ξ[K]`, a nonzero
morphism between nonzero objects (the endomorphisms of this simple object are the scalars).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
def heisenbergId_prepWitness :
    EquivariantGradedSpace.Hom heisenberg_prepWitness heisenberg_prepWitness :=
  ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩

/-- The identity morphism of `ℚ_ξ[K]` is nonzero.
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
theorem heisenbergId_prepWitness_ne_zero : heisenbergId_prepWitness.toLinearMap ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun h (show heisenberg_prepWitness.carrier from Pi.single 1 1)
  exact (Pi.single_ne_zero_iff.2 one_ne_zero : (Pi.single 1 1 : Klein → ℚ) ≠ 0) h'

/-- Inhabitant of `ExtensionTransport`: the sign action of `ℤ/2` on the constant family
`Z_g = ℤ`, `i_{f,g} = j_{f,g} = (-1)^f`; the generator acts by inversion, so the transports are
not identities.
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
def signTransport_prepWitness :
    ExtensionTransport (Multiplicative (ZMod 2)) (fun _ => Multiplicative ℤ) where
  i f _ := signAut f
  j f _ := signAut f
  i_mul f h _ b := heq_of_eq (by rw [mul_comm f h, signAut_mul])
  j_mul f h _ b := heq_of_eq (signAut_mul f h b)
  i_comm_j f h _ b := heq_of_eq (by rw [← signAut_mul, ← signAut_mul, mul_comm])

/-- The generator's transport `i_{1,g}` of the sign system is inversion, not the identity.
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
theorem signTransport_prepWitness_i_ne_refl (g : Multiplicative (ZMod 2)) :
    signTransport_prepWitness.i (Multiplicative.ofAdd 1) g (Multiplicative.ofAdd 1) ≠
      Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := rfl
  simp only [signTransport_prepWitness, signAut, h, if_true, MulEquiv.inv_apply, ne_eq]
  intro h'
  have := congrArg Multiplicative.toAdd h'
  simp only [toAdd_inv, toAdd_ofAdd] at this
  omega

end CategoryTheory.VecGPrep

namespace GradedRing

/-- Agreement with the source: `IsStronglyGraded 𝒜` holds exactly when every multiplication map
`R_i ⊗ R_j → R_{i+j}` is surjective, i.e. every `r ∈ R_{i+j}` is the image `Σ a_k b_k` of some
`Σ a_k ⊗ b_k` with `a_k ∈ R_i`, `b_k ∈ R_j` (written as a list of pairs `(a_k, b_k)`).
Catalogue: rt-def-strongly-graded-ring. -/
theorem isStronglyGraded_iff_exists_list_sum {ι R σ : Type*} [DecidableEq ι] [AddMonoid ι]
    [Semiring R] [SetLike σ R] [AddSubmonoidClass σ R] (𝒜 : ι → σ) [GradedRing 𝒜] :
    IsStronglyGraded 𝒜 ↔ ∀ (i j : ι), ∀ r ∈ 𝒜 (i + j), ∃ l : List (R × R),
      (∀ p ∈ l, p.1 ∈ 𝒜 i ∧ p.2 ∈ 𝒜 j) ∧ (l.map fun p => p.1 * p.2).sum = r := by
  have key : ∀ (i j : ι) (r : R),
      r ∈ AddSubmonoid.closure ((𝒜 i : Set R) * (𝒜 j : Set R)) ↔ ∃ l : List (R × R),
        (∀ p ∈ l, p.1 ∈ 𝒜 i ∧ p.2 ∈ 𝒜 j) ∧ (l.map fun p => p.1 * p.2).sum = r := by
    intro i j r
    constructor
    · intro hr
      induction hr using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        refine ⟨[(a, b)], fun p hp => ?_, by simp⟩
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨ha, hb⟩
      | zero => exact ⟨[], fun p hp => absurd hp List.not_mem_nil, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨l₁, h₁, rfl⟩ := hx
        obtain ⟨l₂, h₂, rfl⟩ := hy
        refine ⟨l₁ ++ l₂, fun p hp => ?_, by rw [List.map_append, List.sum_append]⟩
        rcases List.mem_append.1 hp with hp | hp
        exacts [h₁ p hp, h₂ p hp]
    · rintro ⟨l, hl, rfl⟩
      induction l with
      | nil =>
        rw [List.map_nil, List.sum_nil]
        exact zero_mem _
      | cons p l ih =>
        rw [List.map_cons, List.sum_cons]
        exact add_mem (AddSubmonoid.subset_closure
          ⟨p.1, (hl p List.mem_cons_self).1, p.2, (hl p List.mem_cons_self).2, rfl⟩)
          (ih fun q hq => hl q (List.mem_cons_of_mem p hq))
  unfold IsStronglyGraded
  exact forall₂_congr fun i j => forall₂_congr fun r _ => key i j r

end GradedRing

