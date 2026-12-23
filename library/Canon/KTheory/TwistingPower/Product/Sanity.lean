/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct.Sanity
import Canon.KTheory.TwistingPower.Product
import Canon.Lemmas.KTheory.CircleProducts
import Canon.Lemmas.KTheory.ExchangedProducts
import Canon.Lemmas.KTheory.LineSections
import Canon.Lemmas.KTheory.PauliTwisting

/-!
# Tests for `Canon.KTheory.TwistingPower.Product`

For fibres of finite dimension a twisted class has a character at each element of the group and each
frame that the element fixes.  The character of `x₀ ⊠ ⋯ ⊠ x_{k-1}` at `(g₀, …, g_{k-1})` is the
product of those of the `x i` at `g i`; so the order of the factors matters.  For the twisting by
the Pauli matrices the exterior powers of the class of the unit section have rank `2^k`.

The product of `k + 1` classes is that of the first `k` with the last one, whose coordinates come
last.  A permutation of the factors multiplies the products of classes of degree `-d` by the power
`d` of its sign.  An example in odd degree is the unit of the circle group, the push-forward from
the identity element: no multiple of its exterior powers is zero, so odd permutations change them.
-/

noncomputable section

namespace KTheory.PowerProductSanity

open CompactOperatorBundle DegreeProductSanity Twisting UniformSpace
open scoped TensorProduct

/-! ### Characters -/

/-- The completion of a space of finite dimension has finite dimension. -/
theorem finiteDimensional_completion (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (Completion E) := by
  let i : E →ₗᵢ[ℂ] Completion E := Completion.toComplₗᵢ
  refine Module.Finite.of_surjective i.toLinearMap (LinearMap.range_eq_top.1 ?_)
  rw [← (Submodule.closed_of_finiteDimensional i.range).submodule_topologicalClosure_eq,
    ← Submodule.dense_iff_topologicalClosure_eq_top]
  exact Completion.denseRange_coe

section power

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (t : Twisting G X) {d : ℕ}

/-- The product of `k` frames. -/
def powerFrame : (k : ℕ) → (Fin k → SuspendedFrames t d) →
    SuspendedFrames (t.power k) (d * k)
  | 0, _ => ⟨((default, WithTrivialAction.mk 0), (default, Frame.one)), rfl⟩
  | k + 1, q => frameProduct (t.powerPairing k) (powerFrame k (Fin.init q)) (q (Fin.last k))

/-- The group acts on the factors of a product of frames. -/
theorem smul_powerFrame (k : ℕ) (g : Fin k → G) (q : Fin k → SuspendedFrames t d) :
    g • powerFrame t k q = powerFrame t k fun i => g i • q i := by
  induction k with
  | zero => exact Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      ((smul_trivialTwisting g _).trans (Prod.ext (Subsingleton.elim _ _) rfl)))
  | succ k ih =>
    exact (smul_frameProduct (t.powerPairing k) g _ _).trans (congrArg
      (fun r => frameProduct (t.powerPairing k) r (g (Fin.last k) • q (Fin.last k)))
      (ih (fun i => g i.castSucc) (Fin.init q)))

/-- The powers of a twisting with fibres of finite dimension have such fibres. -/
theorem finiteDimensional_power [FiniteDimensional ℂ t.Fibre] (k : ℕ) :
    FiniteDimensional ℂ (t.power k).Fibre := by
  induction k with
  | zero => exact inferInstanceAs (FiniteDimensional ℂ ℂ)
  | succ k ih =>
    exact finiteDimensional_completion ((t.power k).Fibre ⊗[ℂ] t.Fibre)

/-- The dimension of the fibres of the `k`-th power is the `k`-th power of the dimension. -/
theorem finrank_power [FiniteDimensional ℂ t.Fibre] (k : ℕ) :
    Module.finrank ℂ (t.power k).Fibre = Module.finrank ℂ t.Fibre ^ k := by
  induction k with
  | zero => exact Module.finrank_self ℂ
  | succ k ih =>
    have := finiteDimensional_power t k
    let i : ((t.power k).Fibre ⊗[ℂ] t.Fibre) →ₗᵢ[ℂ] (t.power (k + 1)).Fibre :=
      Completion.toComplₗᵢ
    have h : Function.Bijective i.toLinearMap := by
      refine ⟨i.injective, LinearMap.range_eq_top.1 ?_⟩
      rw [← (Submodule.closed_of_finiteDimensional i.range).submodule_topologicalClosure_eq,
        ← Submodule.dense_iff_topologicalClosure_eq_top]
      exact Completion.denseRange_coe
    refine (LinearEquiv.ofBijective i.toLinearMap h).finrank_eq.symm.trans ?_
    rw [Module.finrank_tensorProduct, ih, pow_succ]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Characters multiply**: the character of `x₀ ⊠ ⋯ ⊠ x_{k-1}` at `(g₀, …, g_{k-1})` is the
product of those of the `x i` at `g i`. -/
theorem character_powerProduct [FiniteDimensional ℂ t.Fibre] (k : ℕ) {g : Fin k → G}
    {q : Fin k → SuspendedFrames t d} (h : ∀ i, g i • q i = q i)
    (h' : g • powerFrame t k q = powerFrame t k q) (x : Fin k → t.bundle.TwistedKDegree d) :
    character (t.powerProduct d k x) h' = ∏ i, character (x i) (h i) := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have := finiteDimensional_power t 0
    exact (characterAt_oneClass _ _).trans (by
      rw [show Module.finrank ℂ (t.power 0).Fibre = 1 from Module.finrank_self ℂ, Nat.cast_one])
  | succ k ih =>
    have := finiteDimensional_power t k
    have hp : (fun i : Fin k => g i.castSucc) • powerFrame t k (Fin.init q) =
        powerFrame t k (Fin.init q) :=
      (smul_powerFrame t k _ _).trans (congrArg _ (funext fun i => h i.castSucc))
    rw [Fin.prod_univ_castSucc]
    exact (character_degreeProduct (t.powerPairing k) (isHomeomorph_snocMap k)
      (t.powerProduct d k (Fin.init x)) (x (Fin.last k)) hp (h (Fin.last k)) h').trans
        (congrArg (· * _) (ih (fun i => h i.castSucc) hp (Fin.init x)))

end power

/-! ### The order of the factors -/

section order

variable (G : Type) [Group G] [TopologicalSpace G]

/-- The frame of the untwisted bundle on a point. -/
def pointFrame : SuspendedFrames (point G) 0 :=
  ⟨((default, WithTrivialAction.mk 0), (default, Frame.one)), rfl⟩

variable {G}

/-- The group fixes the frame. -/
theorem smul_pointFrame (g : G) : g • pointFrame G = pointFrame G :=
  Subtype.ext (Prod.ext rfl (smul_trivialTwisting g _))

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Each continuous character of the group is the character of a class of the point. -/
theorem exists_pointClass (χ : G →* ℂ) (hχ : Continuous χ) :
    ∃ x : (point G).bundle.TwistedKDegree 0, ∀ g, character x (smul_pointFrame g) = χ g := by
  obtain ⟨x, hx, h⟩ := exists_characterAt_eq
    ((trivialTwisting G (WithTrivialAction G Unit) ℂ).suspension 0).isSection_one χ hχ
  exact ⟨⟨x, hx⟩, fun g => (h g _ (smul_pointFrame g)).trans (by
    rw [Module.finrank_self, Nat.cast_one, mul_one])⟩

/-- If `x ⊠ y = y ⊠ x` for two classes of a point, then their characters are proportional. -/
theorem character_mul_comm {x y : (point G).bundle.TwistedKDegree 0}
    (h : (point G).powerProduct 0 2 ![x, y] = (point G).powerProduct 0 2 ![y, x]) (g g' : G) :
    character x (smul_pointFrame g) * character y (smul_pointFrame g') =
      character y (smul_pointFrame g) * character x (smul_pointFrame g') := by
  have : FiniteDimensional ℂ (point G).Fibre := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have h₀ := fun i : Fin 2 => smul_pointFrame (![g, g'] i)
  have e := character_powerProduct (point G) 2 h₀
    ((smul_powerFrame _ 2 _ _).trans (congrArg _ (funext h₀)))
  exact (Fin.prod_univ_two _).symm.trans ((e ![x, y]).symm.trans
    ((congrArg (fun z => character z _) h).trans ((e ![y, x]).trans (Fin.prod_univ_two _))))

/-- **The order of the factors matters**: for the identity and the trivial character of the circle
group the two products differ. -/
theorem exists_powerProduct_ne : ∃ x y : (point Circle).bundle.TwistedKDegree 0,
    (point Circle).powerProduct 0 2 ![x, y] ≠ (point Circle).powerProduct 0 2 ![y, x] := by
  obtain ⟨x, hx⟩ := exists_pointClass Circle.coeHom (by fun_prop)
  obtain ⟨y, hy⟩ := exists_pointClass (1 : Circle →* ℂ) continuous_const
  refine ⟨x, y, fun h => ?_⟩
  have e := character_mul_comm h (-1) 1
  rw [hx, hx, hy, hy, map_one, map_one, mul_one, mul_one] at e
  have e' : ((-1 : Circle) : ℂ) = 1 := e
  norm_num at e'

end order

/-! ### A twisted example -/

section twisted

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X] (t : Twisting G X)
  [FiniteDimensional ℂ t.Fibre]

/-- The class of the unit section. -/
def unitClass : t.bundle.TwistedKDegree 0 :=
  ⟨_, augmentation_oneClass _ (t.bundle.suspension 0).isSection_one⟩

/-- The exterior powers of the class of the unit section have the power of its rank. -/
theorem character_powerProduct_unitClass (k : ℕ) (q : SuspendedFrames t 0) :
    character (t.powerProduct 0 k fun _ => unitClass t)
      (one_smul (Fin k → G) (powerFrame t k fun _ => q)) = (Module.finrank ℂ t.Fibre : ℂ) ^ k := by
  refine (character_powerProduct t k (fun _ => one_smul G q) _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact congrArg (· ^ k) (characterAt_oneClass _ _)

/-- The twisting of a point by the Pauli matrices. -/
def pauli : Twisting (ℤˣ × ℤˣ) (WithTrivialAction (ℤˣ × ℤˣ) Unit) :=
  ⟨_, _, pauliTwisting _⟩

/-- **For the twisting by the Pauli matrices** the exterior powers of the unit section have rank
`2^k`. -/
theorem exists_character_powerProduct_pauli : ∃ (x : pauli.bundle.TwistedKDegree 0)
    (q : SuspendedFrames pauli 0), ∀ k, character (pauli.powerProduct 0 k fun _ => x)
      (one_smul _ (powerFrame pauli k fun _ => q)) = 2 ^ k := by
  have : FiniteDimensional ℂ pauli.Fibre :=
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)))
  refine ⟨unitClass pauli, ⟨((default, WithTrivialAction.mk 0), (default, Frame.one)), rfl⟩,
    fun k => (character_powerProduct_unitClass pauli k _).trans ?_⟩
  rw [show Module.finrank ℂ pauli.Fibre = 2 from finrank_euclideanSpace_fin, Nat.cast_ofNat]

end twisted

/-! ### Permutations of the factors -/

section symmetric

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (t : Twisting G X) {k : ℕ}

variable (G X) in
/-- The permutation of the factors of `X^k`, as a map for the permuted action of `G^k`. -/
def permuteFactors (π : Equiv.Perm (Fin k)) (x : Fin k → X) : Along (powerHom G π) (Fin k → X) :=
  Along.mk _ (x ∘ π)

omit [MulAction G X] [ContinuousSMul G X] in
/-- The permutation of the factors is a proper map. -/
theorem isProperMap_permuteFactors (π : Equiv.Perm (Fin k)) :
    IsProperMap (permuteFactors G X π) :=
  Homeomorph.isProperMap
    { toFun := fun x => x ∘ π
      invFun := fun x => x ∘ π.symm
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp
      continuous_toFun := continuous_pi fun i => continuous_apply (π i)
      continuous_invFun := continuous_pi fun i => continuous_apply (π.symm i) }

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A permutation of the factors acts on products of classes by the power `d` of its sign. -/
def IsGradedSymmetric (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ (F : (t.power k).Frames → Along (powerHom G π) (t.power k).Frames)
    (hF : IsBundleMap (t.power k).bundle ((t.power k).bundle.along (powerHom G π))
      (permuteFactors G X π) F), ∀ d (x : Fin k → t.bundle.TwistedKDegree d),
        hF.classMap (isProperMap_permuteFactors π) (d * k) (t.powerProduct d k (x ∘ π)) =
          (Equiv.Perm.sign π : ℤ) ^ d • t.powerProduct d k x

/-- The identity. -/
theorem isGradedSymmetric_one : IsGradedSymmetric t (1 : Equiv.Perm (Fin k)) := by
  refine ⟨Along.mk _, ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun d x => ?_⟩
  rw [Equiv.Perm.sign_one, Units.val_one, one_pow, one_smul]
  exact FurtherNotions.TwistedDegree.classMap_id _ _ _

/-- Composites. -/
theorem IsGradedSymmetric.mul {π π' : Equiv.Perm (Fin k)} (h : IsGradedSymmetric t π)
    (h' : IsGradedSymmetric t π') : IsGradedSymmetric t (π' * π) := by
  obtain ⟨F, hF, hd⟩ := h
  obtain ⟨F', hF', hd'⟩ := h'
  refine ⟨_, FurtherNotions.TwistedDegree.isBundleMap_comp hF hF', fun d x => ?_⟩
  refine (FurtherNotions.TwistedDegree.classMap_classMap hF (isProperMap_permuteFactors π) hF'
    (isProperMap_permuteFactors π') _ _).symm.trans ?_
  refine (congrArg _ (hd d (x ∘ π'))).trans ?_
  rw [map_zsmul, hd', smul_smul, ← mul_pow, Equiv.Perm.sign_mul, Units.val_mul,
    mul_comm (Equiv.Perm.sign π : ℤ)]

/-- The exterior product of `k + 1` classes is that of the first `k` with the last one. -/
theorem powerProduct_succ (d : ℕ) (x : Fin (k + 1) → t.bundle.TwistedKDegree d) :
    t.powerProduct d (k + 1) x = (t.powerPairing k).degreeProduct (isHomeomorph_snocMap k) (d * k) d
      (t.powerProduct d k (Fin.init x)) (x (Fin.last k)) :=
  MultilinearMap.uncurryRight_apply _ _

/-- It is the only product of them over `X^(k + 1) × ℝ^(dk + d)`, where the coordinates of the last
class come last. -/
theorem powerProduct_succ_eq_iff (d : ℕ) (x : Fin (k + 1) → t.bundle.TwistedKDegree d)
    (z : (t.power (k + 1)).bundle.TwistedKDegree (d * k + d)) :
    (t.powerProduct d (k + 1) x = z ↔ IsProductOf (t.powerPairing k)
      (t.powerProduct d k (Fin.init x)) (x (Fin.last k)) z) ∧ ∀ q r,
        (((Twisting.snocMap G X k).suspended (d * k) d).1 (q, r)).2.out.ofLp =
          Fin.append q.2.out.ofLp r.2.out.ofLp := by
  rw [powerProduct_succ]
  exact degreeProduct_eq_iff (t.powerPairing k) (isHomeomorph_snocMap k) _ _ z

/-- Permutations of the first factors. -/
theorem IsGradedSymmetric.extend {π : Equiv.Perm (Fin k)} (h : IsGradedSymmetric t π)
    {π' : Equiv.Perm (Fin (k + 1))} (h₁ : ∀ i, π' (Fin.castSucc i) = (π i).castSucc)
    (h₂ : π' (Fin.last k) = Fin.last k) (hs : Equiv.Perm.sign π' = Equiv.Perm.sign π) :
    IsGradedSymmetric t π' := by
  obtain ⟨F, hF, hd⟩ := h
  obtain ⟨F', hF', hd'⟩ := exists_extend_degreeProduct (t.powerPairing k) (isHomeomorph_snocMap k)
    (ρ := powerHom G π) (σ := powerHom G π') (fun g => funext fun i => congrArg g (h₁ i))
    (fun g => congrArg g h₂) (isProperMap_permuteFactors π) hF (isProperMap_permuteFactors π')
    fun x y => funext fun i => by
      change (Fin.snoc x.out y.out : Fin (k + 1) → X) (π' i) =
        (Fin.snoc (x.out ∘ π) y.out : Fin (k + 1) → X) i
      induction i using Fin.lastCases <;> simp [h₁, h₂]
  · refine ⟨F', hF', fun d x => ?_⟩
    have e : Fin.init (x ∘ π') = Fin.init x ∘ π := funext fun i => congrArg x (h₁ i)
    have e' : (x ∘ π') (Fin.last k) = x (Fin.last k) := congrArg x h₂
    rw [powerProduct_succ, powerProduct_succ, e, e', hs]
    exact hd' _ _ _ _ _ _ (hd d (Fin.init x))

/-- The exchange of the last two factors. -/
theorem isGradedSymmetric_swap [T2Space X] (k : ℕ) :
    IsGradedSymmetric t (Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))) := by
  have h₀ : ∀ i : Fin k, Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) i.castSucc.castSucc =
      i.castSucc.castSucc := fun i => Equiv.swap_apply_of_ne_of_ne
    (fun h => i.castSucc_ne_last (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)
  obtain ⟨F, hF, hd⟩ := exists_exchange_degreeProduct (t.powerPairing k) (t.powerPairing (k + 1))
    (isHomeomorph_snocMap k) (isHomeomorph_snocMap (k + 1))
    (σ := powerHom G (Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))))
    (fun g => funext fun i => congrArg g (h₀ i).symm)
    (fun g => congrArg g (Equiv.swap_apply_left _ _).symm)
    (fun g => congrArg g (Equiv.swap_apply_right _ _).symm) (isProperMap_permuteFactors _)
    fun x₀ x₁ x₂ => funext fun i => by
      change (Fin.snoc (Fin.snoc x₀.out x₁.out : Fin (k + 1) → X) x₂.out : Fin (k + 2) → X)
        (Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) i) =
          (Fin.snoc (Fin.snoc x₀.out x₂.out : Fin (k + 1) → X) x₁.out : Fin (k + 2) → X) i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => induction i using Fin.lastCases <;> simp [h₀]
  refine ⟨F, hF, fun d x => ?_⟩
  have e₀ : Fin.init (Fin.init (x ∘ Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)))) =
      Fin.init (Fin.init x) := funext fun i => congrArg x (h₀ i)
  have e₁ : Fin.init (x ∘ Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))) (Fin.last k) =
      x (Fin.last (k + 1)) := congrArg x (Equiv.swap_apply_left _ _)
  have e₂ : (x ∘ Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1))) (Fin.last (k + 1)) =
      x (Fin.last k).castSucc := congrArg x (Equiv.swap_apply_right _ _)
  rw [powerProduct_succ, powerProduct_succ, e₀, e₁, e₂, powerProduct_succ t d x, powerProduct_succ,
    Equiv.Perm.sign_swap (Fin.castSucc_lt_last _).ne]
  exact hd _ _ _ _ _

/-- **The exterior product is graded symmetric**: a permutation of the factors multiplies products
of classes in degree `-d` by the power `d` of its sign. -/
theorem isGradedSymmetric [T2Space X] (π : Equiv.Perm (Fin k)) : IsGradedSymmetric t π := by
  cases k with
  | zero => exact Subsingleton.elim 1 π ▸ isGradedSymmetric_one t
  | succ n =>
    have h : ∀ i : Fin n, IsGradedSymmetric t (Equiv.swap i.castSucc i.succ) := by
      intro i
      induction n with
      | zero => exact i.elim0
      | succ n ih =>
        induction i using Fin.lastCases with
        | last => exact isGradedSymmetric_swap t n
        | cast i =>
          refine (ih 1 i).extend t
            (fun j => (Fin.castSucc_injective (n + 1)).swap_apply i.castSucc i.succ j)
            (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
              (Fin.castSucc_ne_last i.succ).symm) ?_
          rw [Equiv.Perm.sign_swap i.castSucc_lt_succ.ne, Equiv.Perm.sign_swap
            (Fin.castSucc_lt_succ (i := i.castSucc)).ne]
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top π
    induction hπ using Submonoid.closure_induction with
    | mem π h' =>
      obtain ⟨i, rfl⟩ := h'
      exact h i
    | one => exact isGradedSymmetric_one t
    | mul π π' _ _ h₁ h₂ => exact h₂.mul t h₁

end symmetric

/-! ### Odd degrees -/

section untwisted

variable (G Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- The untwisted bundle with fibre `ℂ`. -/
def untwisted : Twisting G Y :=
  ⟨ℂ, _, trivialTwisting G Y ℂ⟩

/-- The fibres of its powers are lines. -/
def fibreEquiv (k : ℕ) : ((untwisted G Y).power k).Fibre ≃L[ℂ] ℂ :=
  have : FiniteDimensional ℂ (untwisted G Y).Fibre := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have := finiteDimensional_power (untwisted G Y) k
  ContinuousLinearEquiv.ofFinrankEq ((finrank_power (untwisted G Y) k).trans
    ((congrArg (· ^ k) (Module.finrank_self ℂ)).trans
      ((one_pow k).trans (Module.finrank_self ℂ).symm)))

/-- The diagonal of the group. -/
def diagonal (k : ℕ) : G →ₜ* (Fin k → G) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_id

variable {Y} in
/-- The frames of the powers over the points. -/
def pointFrames : (k : ℕ) → (Fin k → Y) → ((untwisted G Y).power k).Frames
  | 0, _ => (default, Frame.one)
  | k + 1, y => ((untwisted G Y).powerPairing k).frame (Along.mk _ (pointFrames k (Fin.init y)))
      (Along.mk _ (y (Fin.last k), Frame.one))

variable {Y} in
/-- They lie over the points. -/
theorem proj_pointFrames (k : ℕ) (y : Fin k → Y) :
    ((untwisted G Y).power k).bundle.proj (pointFrames G k y) = y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    exact (((untwisted G Y).powerPairing k).proj_frame _ _).trans
      ((congrArg (fun z => (Fin.snoc z (y (Fin.last k)) : Fin (k + 1) → Y)) (ih _)).trans
        (Fin.snoc_init_self y))

/-- They are a family of frames for the diagonal of the group. -/
theorem isFrameFamily_pointFrames (k : ℕ) :
    ((untwisted G Y).power k).bundle.IsFrameFamily (diagonal G k) (pointFrames G k) where
  continuous_frame := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      exact ((untwisted G Y).powerPairing k).continuous_frame.comp
        ((ih.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
          ((continuous_apply (Fin.last k)).prodMk continuous_const))
  isProperMap := by
    simp only [proj_pointFrames]
    exact isProperMap_id
  map_smul g y := by
    induction k with
    | zero =>
      refine Eq.trans ?_ (smul_trivialTwisting (diagonal G 0 g) ((default, Frame.one) :
        (trivialProjectiveRep (Fin 0 → G) ℂ).Frames (Fin 0 → Y))).symm
      exact Prod.ext (Subsingleton.elim _ _) rfl
    | succ k ih =>
      refine Eq.trans ?_ (((untwisted G Y).powerPairing k).frame_smul (diagonal G (k + 1) g) _ _)
      exact congrArg₂ (((untwisted G Y).powerPairing k).frame) (ih _)
        (smul_trivialTwisting g ((y (Fin.last k), Frame.one) :
          (trivialProjectiveRep G ℂ).Frames Y)).symm

variable {G Y} in
/-- The points of `Y^(k+1)` as pairs, for the diagonal actions. -/
def snocPair (k : ℕ) :
    EquivariantMap G (Along (.id G) (Fin k → Y) × Along (.id G) Y) (Fin (k + 1) → Y) :=
  ⟨⟨fun q => Fin.snoc q.1.out q.2.out, Continuous.finSnoc continuous_fst continuous_snd⟩,
    fun g q => Twisting.snoc_smul (diagonal G (k + 1) g) q.1.out q.2.out⟩

/-- The product of the untwisted bundles. -/
def tuplePairing (k : ℕ) : Pairing ((trivialTwisting G (Fin k → Y) ℂ).along (.id G))
    ((trivialTwisting G Y ℂ).along (.id G)) (trivialTwisting G (Fin (k + 1) → Y) ℂ) (snocPair k) :=
  scalarPairingTo _ _ _

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The classes of the powers as untwisted classes, for the diagonal of the group. -/
def toTuples (k n : ℕ) : ((untwisted G Y).power k).bundle.TwistedKDegree n →+
    (trivialTwisting G (Fin k → Y) ℂ).TwistedKDegree n :=
  lineClass _ (fibreEquiv G Y k) (isFrameFamily_pointFrames G Y k) n

/-- The exterior products as products of untwisted classes. -/
theorem toTuples_powerProduct_succ (d k : ℕ)
    (x : Fin (k + 1) → (untwisted G Y).bundle.TwistedKDegree d) :
    toTuples G Y (k + 1) (d * (k + 1)) ((untwisted G Y).powerProduct d (k + 1) x) =
      (tuplePairing G Y k).degreeProduct (isHomeomorph_snocMap (G := G) k) (d * k) d
        (toTuples G Y k (d * k) ((untwisted G Y).powerProduct d k (Fin.init x)))
          (x (Fin.last k)) := by
  have h : (trivialTwisting G Y ℂ).IsFrameFamily (.id G) fun y => (y, Frame.one) :=
    ⟨continuous_id.prodMk continuous_const, isProperMap_id, fun g y =>
      (smul_trivialTwisting g ((y, Frame.one) : (trivialProjectiveRep G ℂ).Frames Y)).symm⟩
  exact (lineClass_degreeProduct ((untwisted G Y).powerPairing k) (tuplePairing G Y k)
    (isHomeomorph_snocMap k) (isHomeomorph_snocMap (G := G) k) (fibreEquiv G Y k) (.refl ℂ ℂ)
    (fibreEquiv G Y (k + 1)) (ψ₁ := diagonal G k) (ψ₂ := .id G) (ψ := diagonal G (k + 1)) rfl rfl
    (isFrameFamily_pointFrames G Y k) h (isFrameFamily_pointFrames G Y (k + 1)) (fun y z =>
      congrArg₂ (fun (u : Fin k → Y) (v : Y) => ((untwisted G Y).powerPairing k).frame
        (Along.mk _ (pointFrames G k u)) (Along.mk _ (v, Frame.one)))
        (Fin.init_snoc (α := fun _ => Y) _ _) (Fin.snoc_last (α := fun _ => Y) _ _))
    (d * k) d _ _).trans
      (congrArg _ (lineClass_self _ h (fun _ => rfl) d _))

end untwisted

section powers

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {d : ℕ}

/-- If the exterior product with a class is injective, then no multiple of its exterior powers is
zero. -/
theorem zsmul_powerProduct_ne_zero {x : (untwisted G Y).bundle.TwistedKDegree d}
    (hx : ∀ (k n : ℕ) (z : (trivialTwisting G (Fin k → Y) ℂ).TwistedKDegree n),
      (tuplePairing G Y k).degreeProduct (isHomeomorph_snocMap (G := G) k) n d z x = 0 → z = 0)
    (k : ℕ) {m : ℤ} (hm : m ≠ 0) : m • (untwisted G Y).powerProduct d k (fun _ => x) ≠ 0 := by
  have h : m • toTuples G Y k (d * k) ((untwisted G Y).powerProduct d k fun _ => x) ≠ 0 := by
    induction k with
    | zero =>
      have h₁ := ((trivialTwisting G (Fin 0 → Y) ℂ).suspension 0).isSection_one
      have e : (toTuples G Y 0 0 (untwisted G Y).powerOne).val =
          ((trivialTwisting G (Fin 0 → Y) ℂ).suspension 0).oneClass h₁ :=
        (restrictMap_of _ _ _).trans (equivariantK0.of_eq_of_rank_one rfl rfl (fun _ _ _ _ =>
          (sectionUnitMap_inr _ _).trans (congrArg _ (Subtype.ext (funext fun _ =>
            map_one (fibreEquiv G Y 0).conjContinuousAlgEquiv)))) rfl rfl)
      refine fun h => hm ?_
      have e' := (rankAt_oneClass_eq_one ((trivialTwisting G (Fin 0 → Y) ℂ).suspension 0)
        ⟨((default, WithTrivialAction.mk 0), (default, Frame.one)), rfl⟩ h₁).symm.trans
          (congrArg _ e.symm)
      have e'' : m • (1 : ℂ) = 0 := (congrArg (m • ·) e').trans ((map_zsmul _ m _).symm.trans
        ((congrArg _ (congrArg Subtype.val h)).trans (map_zero _)))
      rwa [zsmul_one, Int.cast_eq_zero] at e''
    | succ k ih =>
      rw [toTuples_powerProduct_succ]
      refine fun h => ih (hx k _ _ ?_)
      rw [map_zsmul]
      exact h
  exact fun h' => h ((map_zsmul _ _ _).symm.trans ((congrArg _ h').trans (map_zero _)))

end powers

section circle

open ConjugationTwisting

/-- The untwisted bundle over the circle group. -/
abbrev circle : Twisting CircleMatrices (Conjugation CircleMatrices) :=
  untwisted CircleMatrices (Conjugation CircleMatrices)

/-- **An example in odd degree**: no multiple of the exterior powers of the unit of the circle, the
push-forward of the trivial representation from the identity element, is zero. -/
theorem exists_unit_circle : ∃ x : circleTwisting.TwistedKDegree 1,
    IsPushforwardFromOne (FurtherNotions.MultiplicationIso.untwisted CircleMatrices) circleOrientation
      (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x ∧
    ∀ (k : ℕ) (m : ℤ), m ≠ 0 → m • circle.powerProduct 1 k (fun _ => x) ≠ 0 :=
  (exists_isPushforwardFromOne_circle _ _).imp fun _ hx => ⟨hx, fun k _ hm =>
    zsmul_powerProduct_ne_zero (fun _ _ _ => eq_zero_of_degreeProduct_circle _ hx) k hm⟩

end circle

end KTheory.PowerProductSanity

end
