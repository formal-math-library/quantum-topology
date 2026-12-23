/-
The orbits of the twists and pushes on the classes.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Identities
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.PrimitiveGraph

/-!
# The orbits of the stabiliser of the surface word on the classes

The stabiliser of the surface word moves every primitive class to the class of `a 0`, by the
Euclidean algorithm in one handle and between two handles. The elements behind the first handle,
`alpha 0` and the two pushes of the handle one fix `a 0`, and they reach every class of product
`1` with it, every orthogonal class forming a pair with it, and every orthogonal pair of classes
of product `0` or `±1` forming a triple with it.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.twistGroup`: the subgroup of the twists and exchanges.
* `FiniteTypeFoundations.JohnsonKernel.exists_map_primitive`: the primitive classes.
* `FiniteTypeFoundations.JohnsonKernel.exists_fixing_map_one`,
  `FiniteTypeFoundations.JohnsonKernel.exists_fixing_map_zero`: the neighbours of `a 0`.
* `FiniteTypeFoundations.JohnsonKernel.exists_fixing_map_isotropic`: the isotropic triangles at
  `a 0`.
-/

noncomputable section

open Matrix

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut Vec cl classMatrix omega)
open BasisComplex (IsPrimitive IsBasisPair IsBasisTriple)

variable {n g : ℕ}

variable (g) in
/-- The action of the stabiliser on the classes. -/
def homologyHom : wordStabilizer g →* (Vec g ≃ₗ[ℤ] Vec g) where
  toFun α := LinearEquiv.ofLinearMap (classMatrix (α : Aut g)).mulVecLin
    (classMatrix (α : Aut g)⁻¹).mulVecLin
    (LinearMap.ext fun v => by
      simp [Matrix.mulVec_mulVec, ← MoritaCore.classMatrix_mul])
    (LinearMap.ext fun v => by
      simp [Matrix.mulVec_mulVec, ← MoritaCore.classMatrix_mul])
  map_one' := LinearEquiv.ext fun v => by simp
  map_mul' α β := LinearEquiv.ext fun v => by
    simp [MoritaCore.classMatrix_mul, Matrix.mulVec_mulVec]

/-- The action is by the matrix of the classes. -/
theorem homologyHom_apply (α : wordStabilizer g) (v : Vec g) :
    homologyHom g α v = classMatrix (α : Aut g) *ᵥ v := rfl

/-- The action keeps the form. -/
theorem omega_homologyHom (α : wordStabilizer g) (u v : Vec g) :
    omega (homologyHom g α u) (homologyHom g α v) = omega u v :=
  MoritaCore.omega_mulVec α u v

/-- The product of two actions. -/
theorem homologyHom_mul_apply (α β : wordStabilizer g) (v : Vec g) :
    homologyHom g (α * β) v = homologyHom g α (homologyHom g β v) := by
  rw [map_mul, LinearEquiv.mul_apply]

/-- An inverse undoes the action. -/
theorem homologyHom_inv_eq {α : wordStabilizer g} {u v : Vec g} (h : homologyHom g α u = v) :
    homologyHom g α⁻¹ v = u := by
  rw [← h, ← homologyHom_mul_apply, inv_mul_cancel, map_one]; rfl

section Coordinates

/-- A class with the given coordinates on a new first handle. -/
def withHandle (p q : ℤ) (v : Vec n) : Vec (n + 1) :=
  Sum.elim (Fin.cases p (v ∘ .inl)) (Fin.cases q (v ∘ .inr))

/-- Every class has coordinates on the first handle. -/
theorem exists_withHandle (v : Vec (n + 1)) :
    ∃ p q w, v = withHandle p q w := by
  refine ⟨v (.inl 0), v (.inr 0), v ∘ Sum.map Fin.succ Fin.succ, funext fun a => ?_⟩
  rcases a with i | i <;> induction i using Fin.cases <;> rfl

/-- The coordinates determine the class. -/
theorem withHandle_inj {p q p' q' : ℤ} {v v' : Vec n}
    (h : withHandle p q v = withHandle p' q' v') : p = p' ∧ q = q' ∧ v = v' :=
  ⟨congrFun h (.inl 0), congrFun h (.inr 0), funext fun a => by
    rcases a with i | i
    exacts [congrFun h (.inl i.succ), congrFun h (.inr i.succ)]⟩

/-- Sums in coordinates. -/
theorem withHandle_add (p q p' q' : ℤ) (v v' : Vec n) :
    withHandle p q v + withHandle p' q' v' = withHandle (p + p') (q + q') (v + v') := by
  ext a; rcases a with i | i <;> induction i using Fin.cases <;> simp [withHandle]

/-- Multiples in coordinates. -/
theorem smul_withHandle (d p q : ℤ) (v : Vec n) :
    d • withHandle p q v = withHandle (d * p) (d * q) (d • v) := by
  ext a; rcases a with i | i <;> induction i using Fin.cases <;> simp [withHandle]

/-- The zero class in coordinates. -/
theorem withHandle_zero_zero : withHandle 0 0 (0 : Vec n) = 0 := by
  ext a; rcases a with i | i <;> induction i using Fin.cases <;> simp [withHandle]

/-- The form in coordinates. -/
theorem omega_withHandle (p q p' q' : ℤ) (v v' : Vec n) :
    omega (withHandle p q v) (withHandle p' q' v') = p * q' - q * p' + omega v v' := by
  simp [MoritaCore.omega_apply, Fin.sum_univ_succ, withHandle]
  ring

/-- Two classes with equal coordinates on the first two handles and behind are equal. -/
theorem ext_two {u w : Vec (n + 2)}
    (h0 : u (.inl 0) = w (.inl 0) ∧ u (.inr 0) = w (.inr 0))
    (h1 : u (.inl (Fin.succ 0)) = w (.inl (Fin.succ 0)) ∧
      u (.inr (Fin.succ 0)) = w (.inr (Fin.succ 0)))
    (h2 : ∀ k : Fin n, u (.inl k.succ.succ) = w (.inl k.succ.succ) ∧
      u (.inr k.succ.succ) = w (.inr k.succ.succ)) : u = w := by
  funext a
  rcases a with i | i <;> induction i using Fin.cases with
  | zero => first | exact h0.1 | exact h0.2
  | succ j => induction j using Fin.cases with
    | zero => first | exact h1.1 | exact h1.2
    | succ k => first | exact (h2 k).1 | exact (h2 k).2

/-- The classes behind the new handle. -/
def behindVec : Vec n →ₗ[ℤ] Vec (n + 1) where
  toFun w := withHandle 0 0 w
  map_add' u u' := by rw [withHandle_add, add_zero]
  map_smul' d u := by rw [RingHom.id_apply, smul_withHandle, mul_zero]

/-- A class of second coordinate `0` is a multiple of `a 0` and a class behind. -/
theorem withHandle_eq_add (c : ℤ) (z : Vec n) :
    withHandle c 0 z = c • withHandle 1 0 (0 : Vec n) + behindVec z := by
  rw [smul_withHandle, smul_zero, mul_one, mul_zero]
  show _ = withHandle c 0 0 + withHandle 0 0 z
  rw [withHandle_add, add_zero, add_zero, zero_add]

/-- The class of a word behind the new handle. -/
theorem cl_map_behind (x : FreeGroup (Fin n ⊕ Fin n)) :
    cl (FreeGroup.map (behind n) x) = withHandle 0 0 (cl x) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [withHandle_zero_zero]
  | of a =>
    ext b
    rcases a with j | j <;> rcases b with i | i <;> induction i using Fin.cases <;>
      simp [withHandle, behind, Pi.single_apply, Fin.succ_ne_zero]
  | inv_of a ih =>
    rw [map_inv, MoritaCore.cl_inv, MoritaCore.cl_inv, ih, ← neg_one_zsmul, smul_withHandle]
    simp
  | mul a b ha hb =>
    rw [map_mul, MoritaCore.cl_mul, MoritaCore.cl_mul, ha, hb, withHandle_add, add_zero]

/-- **The elements behind the first handle.** -/
theorem homologyHom_tail (α : wordStabilizer n) (p q : ℤ) (v : Vec n) :
    homologyHom (n + 1) (tail n α) (withHandle p q v) = withHandle p q (homologyHom n α v) := by
  ext a
  rcases a with i | i <;> induction i using Fin.cases
  all_goals simp [homologyHom_apply, withHandle, Matrix.mulVec, dotProduct, classMatrix,
    Fintype.sum_sum_type, Fin.sum_univ_succ, genA, genB, coe_tail, tailAut_of, tailImages,
    cl_map_behind, Fin.succ_ne_zero]

/-- The twists of the first handle. -/
theorem homologyHom_alpha_beta (p q : ℤ) (v : Vec n) :
    homologyHom (n + 1) (alpha 0) (withHandle p q v) = withHandle (p + q) q v ∧
      homologyHom (n + 1) (beta 0) (withHandle p q v) = withHandle p (q + p) v := by
  constructor <;> ext a <;> rcases a with i | i <;> induction i using Fin.cases
  all_goals simp [homologyHom_apply, withHandle, Matrix.mulVec, dotProduct, classMatrix,
    Fintype.sum_sum_type, Fin.sum_univ_succ, alpha, beta, Fin.succ_ne_zero, Pi.single_apply,
    genA, genB]
  all_goals ring

/-- The twist along the join of the first two handles. -/
theorem homologyHom_gamma (p q r s : ℤ) (v : Vec n) :
    homologyHom (n + 2) (gamma 0) (withHandle p q (withHandle r s v)) =
      withHandle (p - q + s) q (withHandle (r + q - s) s v) := by
  refine ext_two ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun k => ⟨?_, ?_⟩
  all_goals simp [homologyHom_apply, withHandle, Matrix.mulVec, dotProduct, classMatrix,
    Fintype.sum_sum_type, Fin.sum_univ_succ, gamma_gen, joinImages, joinWord, Fin.succ_ne_zero,
    Fin.succ_succ_ne_one, Pi.single_apply, ite_mul, genA, genB]
  all_goals try simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]
  all_goals ring

/-- The exchange of the first two handles. -/
theorem homologyHom_exchange (p q r s : ℤ) (v : Vec n) :
    homologyHom (n + 2) (exchange 0) (withHandle p q (withHandle r s v)) =
      withHandle r s (withHandle p q v) := by
  refine ext_two ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun k => ⟨?_, ?_⟩
  all_goals simp [homologyHom_apply, withHandle, Matrix.mulVec, dotProduct, classMatrix,
    Fintype.sum_sum_type, Fin.sum_univ_succ, exchange_gen, exchangeImages, Fin.succ_ne_zero,
    Fin.succ_succ_ne_one, Pi.single_apply, ite_mul, genA, genB]
  all_goals simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]

/-- The quarter turn of the first handle. -/
theorem homologyHom_turn (p q : ℤ) (v : Vec n) :
    homologyHom (n + 1) (beta 0 * (alpha 0)⁻¹ * beta 0) (withHandle p q v) =
      withHandle (-q) p v := by
  have hα : homologyHom (n + 1) (alpha 0)⁻¹ (withHandle p (q + p) v) =
      withHandle (-q) (q + p) v :=
    homologyHom_inv_eq (by rw [(homologyHom_alpha_beta _ _ v).1]; congr 1; ring)
  rw [homologyHom_mul_apply, homologyHom_mul_apply, (homologyHom_alpha_beta p q v).2, hα,
    (homologyHom_alpha_beta _ _ v).2]
  congr 1; ring

/-- The twists of the second handle. -/
theorem homologyHom_alpha_beta_one (p q r s : ℤ) (v : Vec n) :
    homologyHom (n + 2) (alpha 1) (withHandle p q (withHandle r s v)) =
        withHandle p q (withHandle (r + s) s v) ∧
      homologyHom (n + 2) (beta 1) (withHandle p q (withHandle r s v)) =
        withHandle p q (withHandle r (s + r) v) := by
  constructor <;> refine ext_two ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun k => ⟨?_, ?_⟩
  all_goals simp [homologyHom_apply, withHandle, Matrix.mulVec, dotProduct, classMatrix,
    Fintype.sum_sum_type, Fin.sum_univ_succ, alpha, beta, Fin.succ_ne_zero,
    Fin.succ_succ_ne_one, Pi.single_apply, genA, genB]
  all_goals try simp only [← Fin.succ_zero_eq_one, Fin.cases_succ, Fin.cases_zero]
  all_goals ring

/-- The first push of the handle one. -/
theorem homologyHom_handlePushA (p q r s : ℤ) (v : Vec n) :
    homologyHom (n + 2) (handlePushA n) (withHandle p q (withHandle r s v)) =
      withHandle (p - q + s) q (withHandle (r + q) s v) := by
  rw [handlePushA_eq, homologyHom_mul_apply, (homologyHom_alpha_beta_one p q r s v).1,
    homologyHom_gamma, show r + s + q - s = r + q by ring]

/-- The second push of the handle one. -/
theorem homologyHom_handlePushB (p q r s : ℤ) (v : Vec n) :
    homologyHom (n + 2) (handlePushB n) (withHandle p q (withHandle r s v)) =
      withHandle (p + q - r) q (withHandle r (s + q) v) := by
  have hA : homologyHom (n + 2) (handlePushA n)⁻¹ (withHandle p q (withHandle r s v)) =
      withHandle (p + q - s) q (withHandle (r - q) s v) :=
    homologyHom_inv_eq (by
      rw [homologyHom_handlePushA, show p + q - s - q + s = p by ring, sub_add_cancel])
  have hturn : ∀ p q r s : ℤ, homologyHom (n + 2) (beta 1 * (alpha 1)⁻¹ * beta 1)
      (withHandle p q (withHandle r s v)) = withHandle p q (withHandle (-s) r v) := by
    intro p q r s
    have hα : homologyHom (n + 2) (alpha 1)⁻¹ (withHandle p q (withHandle r (s + r) v)) =
        withHandle p q (withHandle (-s) (s + r) v) :=
      homologyHom_inv_eq (by
        rw [(homologyHom_alpha_beta_one _ _ _ _ v).1, show -s + (s + r) = r by ring])
    rw [homologyHom_mul_apply, homologyHom_mul_apply, (homologyHom_alpha_beta_one p q r s v).2,
      hα, (homologyHom_alpha_beta_one _ _ _ _ v).2, show s + r + -s = r by ring]
  rw [handlePushB_eq]
  generalize beta (1 : Fin (n + 2)) * (alpha 1)⁻¹ * beta 1 = R at hturn ⊢
  simp only [homologyHom_mul_apply, hA]
  rw [homologyHom_inv_eq (u := withHandle (p + q - s) q (withHandle s (-(r - q)) v))
    (by rw [hturn, neg_neg]), homologyHom_handlePushA, hturn, homologyHom_handlePushA]
  congr 1
  · ring
  · congr 1; ring

end Coordinates

/-- A family with an additive formula has it at integral powers. -/
theorem homologyHom_zpow {θ : wordStabilizer g} {f : ℤ → Vec g}
    (h : ∀ c, homologyHom g θ (f c) = f (c + 1)) (k c : ℤ) :
    homologyHom g (θ ^ k) (f c) = f (c + k) := by
  induction k using Int.induction_on generalizing c with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, homologyHom_mul_apply, h, ih, add_assoc, add_comm 1]
  | pred k ih =>
    rw [_root_.zpow_sub_one, homologyHom_mul_apply,
      homologyHom_inv_eq (u := f (c - 1)) (by rw [h, sub_add_cancel]), ih]
    congr 1; ring

section Twists

/-- The subgroup generated by the twists and exchanges of the handles, built from the last
handle. -/
def twistGroup : (n : ℕ) → Subgroup (wordStabilizer n)
  | 0 => ⊥
  | 1 => Subgroup.closure {alpha 0, beta 0}
  | n + 2 => (twistGroup (n + 1)).map (tail (n + 1)) ⊔
      Subgroup.closure {alpha 0, beta 0, gamma 0, exchange 0}

/-- The twists of the first handle are in the group. -/
theorem alpha_beta_mem_twistGroup : ∀ n : ℕ,
    alpha (0 : Fin (n + 1)) ∈ twistGroup (n + 1) ∧ beta (0 : Fin (n + 1)) ∈ twistGroup (n + 1)
  | 0 => ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
  | _ + 1 => ⟨Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)),
      Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))⟩

/-- The twist and the exchange of the first two handles are in the group. -/
theorem gamma_exchange_mem_twistGroup (n : ℕ) :
    gamma (0 : Fin (n + 1)) ∈ twistGroup (n + 2) ∧
      exchange (0 : Fin (n + 1)) ∈ twistGroup (n + 2) :=
  ⟨Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)),
    Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))⟩

/-- The group contains the twists behind the first handle. -/
theorem tail_mem_twistGroup {φ : wordStabilizer n} (h : φ ∈ twistGroup n) :
    tail n φ ∈ twistGroup (n + 1) := by
  cases n with
  | zero => rw [Subgroup.mem_bot.1 h, map_one]; exact one_mem _
  | succ n => exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ h)

/-- The first push is in the group. -/
theorem handlePushA_mem_twistGroup (n : ℕ) : handlePushA n ∈ twistGroup (n + 2) := by
  rw [handlePushA_eq, show alpha (1 : Fin (n + 2)) = tail (n + 1) (alpha 0) by
    rw [(tail_alpha_beta _).1, Fin.succ_zero_eq_one]]
  exact mul_mem (gamma_exchange_mem_twistGroup n).1
    (tail_mem_twistGroup (alpha_beta_mem_twistGroup n).1)

end Twists

section Orbit

/-- The class of `a 0`. -/
abbrev classA (n : ℕ) : Vec (n + 1) := withHandle 1 0 0

/-- One handle is reduced to its first letter. -/
theorem exists_reduce_handle (p q : ℤ) (v : Vec n) :
    ∃ θ ∈ twistGroup (n + 1), ∃ d, homologyHom (n + 1) θ (withHandle p q v) = withHandle d 0 v := by
  induction hN : q.natAbs using Nat.strong_induction_on generalizing p q with
  | _ N ih =>
    by_cases hq : q = 0
    · subst hq
      exact ⟨1, one_mem _, p, by rw [map_one]; rfl⟩
    have hα : homologyHom (n + 1) (alpha 0 ^ (-(p / q))) (withHandle p q v) =
        withHandle (p % q) q v := by
      have := homologyHom_zpow (f := fun c : ℤ => withHandle (p + c * q) q v) (θ := alpha 0)
        (fun c => by rw [(homologyHom_alpha_beta _ _ v).1]; congr 1; ring) (-(p / q)) 0
      simp only [zero_mul, add_zero, zero_add] at this
      rw [this, Int.emod_def]
      congr 1; ring
    have hlt : (p % q).natAbs < N := by
      have := Int.emod_nonneg p hq
      have h2 := Int.emod_lt_abs p hq
      rw [Int.abs_eq_natAbs] at h2
      omega
    obtain ⟨θ, hmem, d, hθ⟩ := ih _ hlt (-q) (p % q) rfl
    have hab := alpha_beta_mem_twistGroup n
    exact ⟨θ * (beta 0 * (alpha 0)⁻¹ * beta 0 * alpha 0 ^ (-(p / q))),
      mul_mem hmem (mul_mem (mul_mem (mul_mem hab.2 (inv_mem hab.1)) hab.2) (zpow_mem hab.1 _)),
      d, by
      rw [homologyHom_mul_apply, homologyHom_mul_apply, hα, homologyHom_turn, hθ]⟩

/-- Two handles are reduced to the first one. -/
theorem exists_reduce_pair (d e : ℤ) (v : Vec n) :
    ∃ θ ∈ twistGroup (n + 2), ∃ c, homologyHom (n + 2) θ (withHandle d 0 (withHandle e 0 v)) =
      withHandle c 0 (withHandle 0 0 v) := by
  induction hN : e.natAbs using Nat.strong_induction_on generalizing d e with
  | _ N ih =>
    by_cases he : e = 0
    · subst he
      exact ⟨1, one_mem _, d, by rw [map_one]; rfl⟩
    let τ : wordStabilizer (n + 2) := (beta 0 * (alpha 0)⁻¹ * beta 0) * (handlePushA n * alpha 0) *
      (beta 0 * (alpha 0)⁻¹ * beta 0)⁻¹
    have hτ : ∀ p r : ℤ, homologyHom (n + 2) τ (withHandle p 0 (withHandle r 0 v)) =
        withHandle p 0 (withHandle (r - p) 0 v) := fun p r => by
      have hturn := homologyHom_turn (n := n + 1)
      simp only [τ]
      generalize beta (0 : Fin (n + 2)) * (alpha 0)⁻¹ * beta 0 = R at hturn ⊢
      simp only [homologyHom_mul_apply]
      rw [homologyHom_inv_eq (u := withHandle 0 (-p) (withHandle r 0 v))
        (by rw [hturn, neg_neg]), (homologyHom_alpha_beta _ _ _).1,
        homologyHom_handlePushA, hturn]
      simp [sub_eq_add_neg]
    have hk : homologyHom (n + 2) (τ ^ (d / e) * exchange 0)
        (withHandle d 0 (withHandle e 0 v)) = withHandle e 0 (withHandle (d % e) 0 v) := by
      rw [homologyHom_mul_apply, homologyHom_exchange]
      have := homologyHom_zpow (θ := τ)
        (f := fun c : ℤ => withHandle e 0 (withHandle (d - c * e) 0 v))
        (fun c => by rw [hτ]; congr 2; ring) (d / e) 0
      simp only [zero_mul, sub_zero, zero_add] at this
      rw [this, Int.emod_def, mul_comm]
    have hlt : (d % e).natAbs < N := by
      have := Int.emod_nonneg d he
      have h2 := Int.emod_lt_abs d he
      rw [Int.abs_eq_natAbs] at h2
      omega
    obtain ⟨θ, hmem, c, hθ⟩ := ih _ hlt e (d % e) rfl
    have hab := alpha_beta_mem_twistGroup (n + 1)
    have hR := mul_mem (mul_mem hab.2 (inv_mem hab.1)) hab.2
    exact ⟨θ * (τ ^ (d / e) * exchange 0), mul_mem hmem (mul_mem (zpow_mem (mul_mem (mul_mem hR
      (mul_mem (handlePushA_mem_twistGroup n) hab.1)) (inv_mem hR)) _)
      (gamma_exchange_mem_twistGroup n).2), c, by rw [homologyHom_mul_apply, hk, hθ]⟩

/-- Every class is carried to a multiple of the class of `a 0`. -/
theorem exists_reduce (v : Vec (n + 1)) :
    ∃ θ ∈ twistGroup (n + 1), ∃ d, homologyHom (n + 1) θ v = withHandle d 0 0 := by
  induction n with
  | zero =>
    obtain ⟨p, q, w, rfl⟩ := exists_withHandle v
    obtain rfl : w = 0 := Subsingleton.elim _ _
    exact exists_reduce_handle p q 0
  | succ n ih =>
    obtain ⟨p, q, w, rfl⟩ := exists_withHandle v
    obtain ⟨φ, hφm, e, hφ⟩ := ih w
    obtain ⟨θ, hθm, d, hθ⟩ := exists_reduce_handle p q (withHandle e 0 (0 : Vec n))
    obtain ⟨ψ, hψm, c, hψ⟩ := exists_reduce_pair d e (0 : Vec n)
    exact ⟨ψ * θ * tail (n + 1) φ, mul_mem (mul_mem hψm hθm) (tail_mem_twistGroup hφm), c, by
      rw [homologyHom_mul_apply, homologyHom_mul_apply, homologyHom_tail, hφ, hθ, hψ,
        withHandle_zero_zero]⟩

/-- **The stabiliser is transitive on the primitive classes**, up to sign. -/
theorem exists_map_primitive {v : Vec (n + 1)} (hv : IsPrimitive v) :
    ∃ θ ∈ twistGroup (n + 1), homologyHom (n + 1) θ (classA n) = v := by
  obtain ⟨θ, hmem, d, hθ⟩ := exists_reduce v
  have hd : IsUnit d := by
    obtain ⟨f, hf⟩ := hv
    refine .of_mul_eq_one (f (homologyHom (n + 1) θ⁻¹ (classA n))) ?_
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_withHandle, mul_one, mul_zero, smul_zero,
      homologyHom_inv_eq hθ, hf]
  rcases Int.isUnit_iff.mp hd with rfl | rfl
  · exact ⟨θ⁻¹, inv_mem hmem, homologyHom_inv_eq hθ⟩
  · have hab := alpha_beta_mem_twistGroup n
    have hR := mul_mem (mul_mem hab.2 (inv_mem hab.1)) hab.2
    refine ⟨θ⁻¹ * ((beta 0 * (alpha 0)⁻¹ * beta 0) * (beta 0 * (alpha 0)⁻¹ * beta 0)),
      mul_mem (inv_mem hmem) (mul_mem hR hR), ?_⟩
    rw [homologyHom_mul_apply, homologyHom_mul_apply, homologyHom_turn, homologyHom_turn,
      neg_zero]
    exact homologyHom_inv_eq hθ

/-- The twists behind the first handle, `alpha 0` and the pushes of the handle one. -/
def fixingGroup (n : ℕ) : Subgroup (wordStabilizer (n + 2)) :=
  (twistGroup (n + 1)).map (tail (n + 1)) ⊔ Subgroup.closure {alpha 0, handlePushA n, handlePushB n}

/-- An element behind the first handle is in the group. -/
theorem tail_mem_fixingGroup {φ : wordStabilizer (n + 1)} (h : φ ∈ twistGroup (n + 1)) :
    tail (n + 1) φ ∈ fixingGroup n :=
  Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ h)

/-- The named elements are in the group. -/
theorem mem_fixingGroup : alpha 0 ∈ fixingGroup n ∧ handlePushA n ∈ fixingGroup n ∧
    handlePushB n ∈ fixingGroup n := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))

/-- These elements are products of twists. -/
theorem fixingGroup_le_twistGroup (n : ℕ) : fixingGroup n ≤ twistGroup (n + 2) := by
  have hA := handlePushA_mem_twistGroup n
  have h1 := alpha_beta_mem_twistGroup n
  refine sup_le (Subgroup.map_le_iff_le_comap.2 fun φ hφ => tail_mem_twistGroup hφ)
    ((Subgroup.closure_le _).2 ?_)
  rintro _ (rfl | rfl | rfl)
  · exact (alpha_beta_mem_twistGroup (n + 1)).1
  · exact hA
  · rw [SetLike.mem_coe, handlePushB_eq, ← Fin.succ_zero_eq_one, ← (tail_alpha_beta _).1,
      ← (tail_alpha_beta _).2]
    have hR := mul_mem (mul_mem (tail_mem_twistGroup h1.2) (inv_mem (tail_mem_twistGroup h1.1)))
      (tail_mem_twistGroup h1.2)
    exact mul_mem (mul_mem hA (mul_mem (mul_mem hR hA) (inv_mem hR))) (inv_mem hA)

/-- These elements fix the class of `a 0`. -/
theorem homologyHom_fixingGroup {θ : wordStabilizer (n + 2)} (hθ : θ ∈ fixingGroup n) :
    homologyHom (n + 2) θ (classA (n + 1)) = classA (n + 1) := by
  let S : Subgroup (wordStabilizer (n + 2)) :=
    { carrier := {θ | homologyHom (n + 2) θ (classA (n + 1)) = classA (n + 1)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [homologyHom_mul_apply, hb, ha]
      inv_mem' := fun {a} ha => homologyHom_inv_eq ha }
  refine (sup_le ?_ ((Subgroup.closure_le _).2 ?_) : fixingGroup n ≤ S) hθ
  · rintro _ ⟨φ, -, rfl⟩
    exact (homologyHom_tail φ 1 0 0).trans (by rw [map_zero])
  · rintro _ (rfl | rfl | rfl) <;> show homologyHom (n + 2) _ (classA (n + 1)) = classA (n + 1)
    all_goals rw [classA, ← withHandle_zero_zero (n := n)]
    · rw [(homologyHom_alpha_beta _ _ _).1, add_zero]
    · rw [homologyHom_handlePushA]; simp
    · rw [homologyHom_handlePushB]; simp

/-- **The classes of product `1` with `a 0`.** -/
theorem exists_fixing_map_one {w : Vec (n + 2)} (h : omega (classA (n + 1)) w = 1) :
    ∃ θ ∈ fixingGroup n, homologyHom (n + 2) θ (withHandle 0 1 0) = w := by
  obtain ⟨c, q, z, rfl⟩ := exists_withHandle w
  obtain rfl : q = 1 := by simpa [omega_withHandle] using h
  obtain ⟨φ, hφm, d, hφ⟩ := exists_reduce z
  have hpow : ∀ k : ℤ, homologyHom (n + 2) ((handlePushA n * alpha 0) ^ k)
      (withHandle 0 1 0) = withHandle 0 1 (withHandle k 0 0) := fun k => by
    have := homologyHom_zpow (θ := handlePushA n * alpha 0)
      (f := fun c : ℤ => withHandle 0 1 (withHandle c 0 (0 : Vec n)))
      (fun c => by rw [homologyHom_mul_apply, (homologyHom_alpha_beta _ _ _).1,
        homologyHom_handlePushA]; simp) k 0
    simpa [withHandle_zero_zero] using this
  have hx : ∀ k : ℤ, homologyHom (n + 2) (alpha 0 ^ k) (withHandle 0 1 z) = withHandle k 1 z :=
    fun k => by
      have := homologyHom_zpow (θ := alpha 0) (f := fun c : ℤ => withHandle c 1 z)
        (fun c => (homologyHom_alpha_beta _ _ _).1) k 0
      simpa using this
  refine ⟨alpha 0 ^ c * tail (n + 1) φ⁻¹ * (handlePushA n * alpha 0) ^ d,
    mul_mem (mul_mem (zpow_mem mem_fixingGroup.1 _) (tail_mem_fixingGroup (inv_mem hφm)))
      (zpow_mem (mul_mem mem_fixingGroup.2.1 mem_fixingGroup.1) _), ?_⟩
  rw [homologyHom_mul_apply, homologyHom_mul_apply, hpow, homologyHom_tail,
    homologyHom_inv_eq hφ, hx]

/-- The second push changes the first coordinate of `a 1` alone. -/
theorem homologyHom_handlePushB_zpow (k c : ℤ) (v : Vec n) :
    homologyHom (n + 2) (handlePushB n ^ k) (withHandle c 0 (withHandle 1 0 v)) =
      withHandle (c - k) 0 (withHandle 1 0 v) := by
  have := homologyHom_zpow (θ := handlePushB n)
    (f := fun c : ℤ => withHandle (-c) 0 (withHandle 1 0 v))
    (fun c => by rw [homologyHom_handlePushB]; simp [sub_eq_add_neg]; ring_nf) k (-c)
  simpa [sub_eq_add_neg, add_comm] using this

/-- A class forming a pair with `a 0` and orthogonal to it has a primitive part behind. -/
theorem isPrimitive_of_pair {c : ℤ} {z : Vec n}
    (h : IsBasisPair (classA n) (withHandle c 0 z)) : IsPrimitive z := by
  obtain ⟨f, g, -, hg, hg'⟩ := h
  rw [withHandle_eq_add, map_add, map_smul, hg, smul_zero, zero_add] at hg'
  exact ⟨g ∘ₗ behindVec, hg'⟩

/-- **The neighbours of product `0` of `a 0`.** -/
theorem exists_fixing_map_zero {w : Vec (n + 2)} (h : IsBasisPair (classA (n + 1)) w)
    (h0 : omega (classA (n + 1)) w = 0) :
    ∃ θ ∈ fixingGroup n, homologyHom (n + 2) θ (withHandle 0 0 (classA n)) = w := by
  obtain ⟨c, q, z, rfl⟩ := exists_withHandle w
  obtain rfl : q = 0 := by simpa [omega_withHandle] using h0
  obtain ⟨φ, hφm, hφ⟩ := exists_map_primitive (isPrimitive_of_pair h)
  refine ⟨tail (n + 1) φ * handlePushB n ^ (-c),
    mul_mem (tail_mem_fixingGroup hφm) (zpow_mem mem_fixingGroup.2.2 _), ?_⟩
  rw [homologyHom_mul_apply, classA, homologyHom_handlePushB_zpow, homologyHom_tail, hφ,
    zero_sub, neg_neg]

/-- A triple at `a 0` behind the first handle. -/
theorem isBasisPair_of_triple {c : ℤ} {v z : Vec n}
    (h : IsBasisTriple (classA n) (withHandle 0 0 v) (withHandle c 0 z)) : IsBasisPair v z := by
  obtain ⟨f, g, k, -, ⟨g1, g2, g3⟩, k1, k2, k3⟩ := h
  rw [withHandle_eq_add, map_add, map_smul, g1, smul_zero, zero_add] at g3
  rw [withHandle_eq_add, map_add, map_smul, k1, smul_zero, zero_add] at k3
  exact ⟨g ∘ₗ behindVec, k ∘ₗ behindVec, ⟨g2, g3⟩, k2, k3⟩

end Orbit

section Triangles

/-- An action keeps triples. -/
theorem isBasisTriple_homologyHom {u v w : Vec g} (h : IsBasisTriple u v w)
    (θ : wordStabilizer g) :
    IsBasisTriple (homologyHom g θ u) (homologyHom g θ v) (homologyHom g θ w) := by
  obtain ⟨f, k, l, hf, hk, hl⟩ := h
  exact ⟨f ∘ₗ (homologyHom g θ).symm.toLinearMap, k ∘ₗ (homologyHom g θ).symm.toLinearMap,
    l ∘ₗ (homologyHom g θ).symm.toLinearMap, by simpa using hf, by simpa using hk,
    by simpa using hl⟩

/-- **The triangles at `a 0` of three orthogonal classes** come from `a 0`, `a 1`, `a 2`. -/
theorem exists_fixing_map_isotropic {v w : Vec (n + 3)}
    (h : IsBasisTriple (classA (n + 2)) v w) (hv : omega (classA (n + 2)) v = 0)
    (hw : omega (classA (n + 2)) w = 0) (hvw : omega v w = 0) :
    ∃ θ ∈ fixingGroup (n + 1),
      homologyHom (n + 3) θ (withHandle 0 0 (classA (n + 1))) = v ∧
      homologyHom (n + 3) θ (withHandle 0 0 (withHandle 0 0 (classA n))) = w := by
  obtain ⟨θ, hθ, hθv⟩ := exists_fixing_map_zero h.pair_left hv
  obtain ⟨c, q, z, hz⟩ := exists_withHandle (homologyHom (n + 3) θ⁻¹ w)
  have hinv : homologyHom (n + 3) θ⁻¹ v = withHandle 0 0 (classA (n + 1)) :=
    homologyHom_inv_eq hθv
  have hfix : homologyHom (n + 3) θ⁻¹ (classA (n + 2)) = classA (n + 2) :=
    homologyHom_fixingGroup (inv_mem hθ)
  have ht := isBasisTriple_homologyHom h θ⁻¹
  have h0 : omega (classA (n + 2)) (withHandle c q z) = 0 := by
    rw [← hfix, ← hz, omega_homologyHom, hw]
  have h1 : omega (withHandle 0 0 (classA (n + 1))) (withHandle c q z) = 0 := by
    rw [← hinv, ← hz, omega_homologyHom, hvw]
  obtain rfl : q = 0 := by simpa [omega_withHandle] using h0
  rw [hz, hinv, hfix] at ht
  have hz0 : omega (classA (n + 1)) z = 0 := by simpa [omega_withHandle] using h1
  obtain ⟨φ, hφ, hφz⟩ := exists_fixing_map_zero (isBasisPair_of_triple ht) hz0
  have hback : homologyHom (n + 3) θ (withHandle c 0 z) = w := by
    rw [← hz, ← homologyHom_mul_apply, mul_inv_cancel, map_one]; rfl
  let u : wordStabilizer (n + 3) :=
    tail (n + 2) (exchange 0) * handlePushB (n + 1) * (tail (n + 2) (exchange 0))⁻¹
  have hu : ∀ c : ℤ, homologyHom (n + 3) (u ^ (-c))
      (withHandle 0 0 (withHandle 0 0 (classA n))) =
        withHandle c 0 (withHandle 0 0 (classA n)) := by
    intro c
    rw [conj_zpow, homologyHom_mul_apply, homologyHom_mul_apply,
      homologyHom_inv_eq (u := withHandle 0 0 (withHandle 1 0 (withHandle 0 0 (0 : Vec n))))
        (by rw [homologyHom_tail, homologyHom_exchange]),
      homologyHom_handlePushB_zpow, homologyHom_tail, homologyHom_exchange, zero_sub, neg_neg]
  have hu' : ∀ c : ℤ, homologyHom (n + 3) (u ^ c) (withHandle 0 0 (classA (n + 1))) =
      withHandle 0 0 (classA (n + 1)) := fun c => by
    have h : homologyHom (n + 3) u (withHandle 0 0 (classA (n + 1))) =
        withHandle 0 0 (classA (n + 1)) := by
      simp only [u, homologyHom_mul_apply, classA, ← withHandle_zero_zero (n := n)]
      rw [homologyHom_inv_eq (u := withHandle 0 0 (withHandle 0 0 (withHandle 1 0 (0 : Vec n))))
          (by rw [homologyHom_tail, homologyHom_exchange]), homologyHom_handlePushB,
        homologyHom_tail]
      simp only [sub_zero, add_zero]
      rw [homologyHom_exchange]
    simpa using homologyHom_zpow (f := fun _ : ℤ => withHandle 0 0 (classA (n + 1)))
      (fun _ => h) c 0
  have hE := tail_mem_fixingGroup (gamma_exchange_mem_twistGroup n).2
  refine ⟨θ * tail (n + 2) φ * u ^ (-c),
    mul_mem (mul_mem hθ (tail_mem_fixingGroup (fixingGroup_le_twistGroup n hφ)))
      (zpow_mem (mul_mem (mul_mem hE mem_fixingGroup.2.2) (inv_mem hE)) _), ?_, ?_⟩
  · rw [homologyHom_mul_apply, homologyHom_mul_apply, hu', homologyHom_tail,
      homologyHom_fixingGroup hφ, hθv]
  · rw [homologyHom_mul_apply, homologyHom_mul_apply, hu, homologyHom_tail, hφz, hback]

end Triangles

end FiniteTypeFoundations.JohnsonKernel

end
