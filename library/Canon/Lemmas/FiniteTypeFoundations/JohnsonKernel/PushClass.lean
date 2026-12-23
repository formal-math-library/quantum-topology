/-
The classes of the pushes and their brackets.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.EdgeMoves
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.FixingGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticStabiliser

/-!
# The classes of the pushes

An element of the group of the pushes along the first handle fixes the class of `a 0` and moves
each class behind by a multiple of it, the product with one class behind, its `pushVec`, the
image of `b 0` behind.  This is additive, so the commutator of two pushes acts as a power of
`alpha 0`; the bracket is the commutator times the opposite power, and acts trivially.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.homologyHom_pushGroup`: the action of the pushes.
* `FiniteTypeFoundations.JohnsonKernel.pushVec_pushGen`: the classes of the generators.
* `FiniteTypeFoundations.JohnsonKernel.eq_prod_pushVec`: homomorphisms to commutative groups.
* `FiniteTypeFoundations.JohnsonKernel.pushBracket`: the bracket, and
  `FiniteTypeFoundations.JohnsonKernel.homologyHom_pushBracket`: it acts trivially.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Vec omega)
open BasisComplex (IsBasisPair)

variable {m n : ℕ}

/-- The class behind the first handle of the image of `b 0`. -/
def pushVec (θ : wordStabilizer (n + 2)) : Vec (n + 1) :=
  fun a => homologyHom (n + 2) θ (classB (n + 1)) (behind (n + 1) a)

/-- The class behind in coordinates. -/
theorem pushVec_eq {θ : wordStabilizer (n + 2)} {p q : ℤ} {v : Vec (n + 1)}
    (h : homologyHom (n + 2) θ (classB (n + 1)) = withHandle p q v) : pushVec θ = v := by
  funext a
  rw [pushVec, h]
  rcases a with i | i <;> rfl

/-- The exchange of two handles on the first of their classes. -/
theorem homologyHom_exchange_single (k : Fin m) :
    homologyHom (m + 1) (exchange k) (Pi.single (.inl k.castSucc) 1) =
        Pi.single (.inl k.succ) 1 ∧
      homologyHom (m + 1) (exchange k) (Pi.single (.inr k.castSucc) 1) =
        Pi.single (.inr k.succ) 1 := by
  constructor <;> funext p <;>
    simp [homologyHom_apply, MoritaCore.classMatrix, exchange_gen,
      exchangeImages, genA, genB, Pi.single_apply]

/-- The extension carries an exchange to that one handle further. -/
theorem tail_exchange (k : Fin m) : tail (m + 1) (exchange k) = exchange k.succ := by
  rw [tail_eq_window, window_exchange]
  exact congrArg _ (Fin.ext (by simp [Nat.add_comm]))

/-- The moves at `a 0` of the pushes: a multiple of `a 0` is added to each class behind. -/
def pushShape (n : ℕ) : Subgroup (wordStabilizer (n + 2)) where
  carrier := {θ | homologyHom (n + 2) θ (classA (n + 1)) = classA (n + 1) ∧
    ∀ v, ∃ k, homologyHom (n + 2) θ (behindVec v) = withHandle k 0 v}
  one_mem' := ⟨by rw [map_one]; rfl, fun v => ⟨0, by rw [map_one]; rfl⟩⟩
  mul_mem' := fun {θ η} hθ hη => ⟨by rw [homologyHom_mul_apply, hη.1, hθ.1], fun v => by
    obtain ⟨k, hk⟩ := hη.2 v
    obtain ⟨l, hl⟩ := hθ.2 v
    refine ⟨k + l, ?_⟩
    rw [homologyHom_mul_apply, hk, withHandle_eq_add, map_add, map_smul, hθ.1, hl]
    show k • withHandle 1 0 0 + withHandle l 0 v = _
    rw [smul_withHandle, withHandle_add]
    simp⟩
  inv_mem' := fun {θ} hθ => ⟨homologyHom_inv_eq hθ.1, fun v => by
    obtain ⟨k, hk⟩ := hθ.2 v
    refine ⟨-k, homologyHom_inv_eq ?_⟩
    rw [withHandle_eq_add, map_add, map_smul, hθ.1, hk]
    show -k • withHandle 1 0 0 + withHandle k 0 v = withHandle 0 0 v
    rw [smul_withHandle, withHandle_add]
    simp⟩

/-- The conjugates by the elements behind keep the shape. -/
theorem conj_tail_mem_pushShape {θ : wordStabilizer (n + 2)} (h : θ ∈ pushShape n)
    (φ : wordStabilizer (n + 1)) :
    tail (n + 1) φ * θ * (tail (n + 1) φ)⁻¹ ∈ pushShape n := by
  have hA : ∀ ψ : wordStabilizer (n + 1),
      homologyHom (n + 2) (tail (n + 1) ψ) (classA (n + 1)) = classA (n + 1) := fun ψ => by
    rw [homologyHom_tail, map_zero]
  refine ⟨?_, fun v => ?_⟩
  · rw [← map_inv, homologyHom_mul_apply, homologyHom_mul_apply, hA, h.1, hA]
  · obtain ⟨k, hk⟩ := h.2 (homologyHom (n + 1) φ⁻¹ v)
    refine ⟨k, ?_⟩
    rw [← map_inv, homologyHom_mul_apply, homologyHom_mul_apply,
      show homologyHom (n + 2) (tail (n + 1) φ⁻¹) (behindVec v) =
        behindVec (homologyHom (n + 1) φ⁻¹ v) from homologyHom_tail _ _ _ _,
      hk, homologyHom_tail, ← homologyHom_mul_apply, mul_inv_cancel, map_one]
    rfl

/-- The generators of the pushes by their classes. -/
def pushGen : Fin (n + 1) ⊕ Fin (n + 1) → wordStabilizer (n + 2) := Sum.elim pushA pushB

/-- They are pushes. -/
theorem pushGen_mem (a : Fin (n + 1) ⊕ Fin (n + 1)) : pushGen a ∈ pushGroup n := by
  refine Subgroup.subset_closure (Or.inr ?_)
  rcases a with k | k
  exacts [Or.inl ⟨k, rfl⟩, Or.inr ⟨k, rfl⟩]

/-- The pushes have the shape. -/
theorem pushGroup_le_pushShape : pushGroup n ≤ pushShape n := by
  refine (Subgroup.closure_le _).2 ?_
  have h0 : ∀ θ, (∀ p q r s v, ∃ k, homologyHom (n + 2) θ (withHandle p q (withHandle r s v)) =
      withHandle (p + k) q (withHandle (r + q) s v) ∧ (q = 0 → r = 0 → s = 0 → k = 0)) →
      θ ∈ pushShape n := fun θ h => by
    refine ⟨?_, fun v => ?_⟩
    · obtain ⟨k, hk, hk0⟩ := h 1 0 0 0 0
      simp only [withHandle_zero_zero] at hk
      rw [classA, hk, hk0 rfl rfl rfl]
      simp [withHandle_zero_zero]
    · obtain ⟨r, s, v, rfl⟩ := exists_withHandle v
      obtain ⟨k, hk, -⟩ := h 0 0 r s v
      exact ⟨k, by simpa [behindVec] using hk⟩
  have hB : handlePushB n ∈ pushShape n := by
    refine ⟨?_, fun v => ?_⟩
    · rw [classA, ← withHandle_zero_zero (n := n), homologyHom_handlePushB]; simp
    · obtain ⟨r, s, v, rfl⟩ := exists_withHandle v
      exact ⟨-r, by simp [behindVec, homologyHom_handlePushB]⟩
  have hA : handlePushA n ∈ pushShape n := h0 _ fun p q r s v =>
    ⟨-q + s, by rw [homologyHom_handlePushA]; ring_nf, fun hq _ hs => by simp [hq, hs]⟩
  have hsucc : ∀ {u : Fin (n + 1) → wordStabilizer (n + 2)}, u 0 ∈ pushShape n →
      (∀ k : Fin n, u k.succ = exchange k.succ * u k.castSucc * (exchange k.succ)⁻¹) →
      ∀ k, u k ∈ pushShape n := fun {u} hu hs k => by
    induction k using Fin.induction with
    | zero => exact hu
    | succ k ih =>
      rw [hs, ← tail_exchange k]
      exact conj_tail_mem_pushShape ih _
  rintro _ (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
  · refine ⟨?_, fun v => ⟨0, ?_⟩⟩
    · rw [classA, (homologyHom_alpha_beta _ _ _).1, add_zero]
    · exact ((homologyHom_alpha_beta _ _ _).1).trans (by simp)
  · exact hsucc (u := pushA) hA pushA_succ k
  · exact hsucc (u := pushB) hB pushB_succ k

/-- **The action of the pushes.** -/
theorem homologyHom_pushGroup {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    homologyHom (n + 2) u (classA (n + 1)) = classA (n + 1) ∧
      (∃ c, homologyHom (n + 2) u (classB (n + 1)) = withHandle c 1 (pushVec u)) ∧
      ∀ v, homologyHom (n + 2) u (behindVec v) = withHandle (omega (pushVec u) v) 0 v := by
  obtain ⟨hA, hv⟩ := pushGroup_le_pushShape hu
  obtain ⟨c, q, w, hB⟩ := exists_withHandle (homologyHom (n + 2) u (classB (n + 1)))
  obtain rfl : pushVec u = w := pushVec_eq hB
  have h1 := omega_homologyHom u (classA (n + 1)) (classB (n + 1))
  rw [hA, hB, omega_withHandle, omega_withHandle] at h1
  obtain rfl : q = 1 := by simpa using h1
  refine ⟨hA, ⟨c, hB⟩, fun v => ?_⟩
  obtain ⟨k, hk⟩ := hv v
  have h2 := omega_homologyHom u (classB (n + 1)) (behindVec v)
  rw [hk, hB, show behindVec v = withHandle 0 0 v from rfl, omega_withHandle,
    omega_withHandle] at h2
  have : k = omega (pushVec u) v := by simp at h2; linarith
  rw [hk, this]

/-- The image of a class with second coordinate one. -/
theorem homologyHom_pushGroup_withHandle {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    {c : ℤ} (h : homologyHom (n + 2) u (classB (n + 1)) = withHandle c 1 (pushVec u))
    (p : ℤ) (v : Vec (n + 1)) :
    homologyHom (n + 2) u (withHandle p 1 v) =
      withHandle (p + c + omega (pushVec u) v) 1 (pushVec u + v) := by
  obtain ⟨hA, -, hv⟩ := homologyHom_pushGroup hu
  rw [withHandle_eq_sum, map_add, map_add, map_smul, map_smul, hA, h, hv]
  simp only [smul_withHandle, withHandle_add, smul_zero, classA]
  congr 1 <;> simp

/-- The class is additive. -/
theorem pushVec_mul {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) (hv : v ∈ pushGroup n) :
    pushVec (u * v) = pushVec u + pushVec v := by
  obtain ⟨-, ⟨c, hc⟩, -⟩ := homologyHom_pushGroup hu
  obtain ⟨-, ⟨d, hd⟩, -⟩ := homologyHom_pushGroup hv
  exact pushVec_eq (by rw [homologyHom_mul_apply, hd, homologyHom_pushGroup_withHandle hu hc])

variable (n) in
/-- The class as a homomorphism. -/
def pushVecHom : pushGroup n →* Multiplicative (Vec (n + 1)) where
  toFun u := Multiplicative.ofAdd (pushVec u.1)
  map_one' := by
    rw [← ofAdd_zero]
    exact congrArg _ (pushVec_eq (p := 0) (q := 1) (by simp))
  map_mul' u v := by rw [← ofAdd_add, ← pushVec_mul u.2 v.2]; rfl

/-- The class of the conjugate by an element behind. -/
theorem pushVec_conj_tail (φ : wordStabilizer (n + 1)) {u : wordStabilizer (n + 2)}
    (hu : u ∈ pushGroup n) :
    pushVec (tail (n + 1) φ * u * (tail (n + 1) φ)⁻¹) = homologyHom (n + 1) φ (pushVec u) := by
  obtain ⟨-, ⟨c, hc⟩, -⟩ := homologyHom_pushGroup hu
  refine pushVec_eq (p := c) (q := 1) ?_
  rw [← map_inv, homologyHom_mul_apply, homologyHom_mul_apply, homologyHom_tail, map_zero, hc,
    homologyHom_tail]

/-- The twist of the first handle has class zero. -/
theorem pushVec_alpha : pushVec (alpha (0 : Fin (n + 2))) = 0 :=
  pushVec_eq ((homologyHom_alpha_beta _ _ _).1)

/-- **The classes of the generators.** -/
theorem pushVec_pushGen (a : Fin (n + 1) ⊕ Fin (n + 1)) :
    pushVec (pushGen a) = Pi.single a 1 := by
  have e : ∀ r s : ℤ, withHandle r s (0 : Vec n) =
      r • Pi.single (.inl 0) 1 + s • Pi.single (.inr 0) 1 := fun r s => by
    ext a; rcases a with i | i <;> induction i using Fin.cases <;>
      simp [withHandle, Fin.succ_ne_zero]
  have hA : pushVec (pushA (0 : Fin (n + 1))) = Pi.single (.inl 0) 1 := by
    refine (pushVec_eq (p := -1) (q := 1) ?_).trans ((e 1 0).trans (by simp))
    rw [pushA_zero, classB, ← withHandle_zero_zero (n := n), homologyHom_handlePushA]
    simp
  have hB : pushVec (pushB (0 : Fin (n + 1))) = Pi.single (.inr 0) 1 := by
    refine (pushVec_eq (p := 1) (q := 1) ?_).trans ((e 0 1).trans (by simp))
    rw [pushB_zero, classB, ← withHandle_zero_zero (n := n), homologyHom_handlePushB]
    simp
  rcases a with k | k <;> induction k using Fin.induction with
  | zero => first | exact hA | exact hB
  | succ k ih =>
    simp only [pushGen, Sum.elim_inl, Sum.elim_inr, pushA_succ, pushB_succ] at ih ⊢
    rw [← tail_exchange k, pushVec_conj_tail _ (Subgroup.subset_closure (Or.inr (by simp))), ih]
    first | exact (homologyHom_exchange_single k).1 | exact (homologyHom_exchange_single k).2

/-- **A homomorphism to a commutative group is read on the classes**, if it kills `alpha 0`. -/
theorem eq_prod_pushVec {C : Type*} [CommGroup C] (ψ : pushGroup n →* C)
    (hx : ψ ⟨alpha 0, alpha_push_mem_pushGroup.1⟩ = 1) (u : pushGroup n) :
    ψ u = ∏ a, ψ ⟨pushGen a, pushGen_mem a⟩ ^ pushVec u.1 a := by
  let χ : pushGroup n →* C :=
    { toFun := fun u => ∏ a, ψ ⟨pushGen a, pushGen_mem a⟩ ^ pushVec u.1 a
      map_one' := by
        have h : pushVec (1 : wordStabilizer (n + 2)) = 0 := pushVec_eq (p := 0) (q := 1) (by simp)
        simp [h]
      map_mul' := fun u v => by
        simp [pushVec_mul u.2 v.2, zpow_add, Finset.prod_mul_distrib] }
  suffices h : ψ = χ from DFunLike.congr_fun h u
  refine MonoidHom.ext fun v => ?_
  obtain ⟨v, hv⟩ := v
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    rcases hv with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [χ, pushVec_alpha] using hx
    · simp [χ, show pushA k = pushGen (.inl k) from rfl, pushVec_pushGen, Pi.single_apply,
        Finset.prod_ite_eq']
    · simp [χ, show pushB k = pushGen (.inr k) from rfl, pushVec_pushGen, Pi.single_apply,
        Finset.prod_ite_eq']
  | one => exact (map_one ψ).trans (map_one χ).symm
  | mul v w hv hw h h' =>
    rw [show (⟨v * w, _⟩ : pushGroup n) = ⟨v, hv⟩ * ⟨w, hw⟩ from rfl, map_mul, map_mul, h, h']
  | inv v hv h =>
    rw [show (⟨v⁻¹, _⟩ : pushGroup n) = (⟨v, hv⟩ : pushGroup n)⁻¹ from rfl, map_inv, map_inv, h]

/-- The powers of the twist of the first handle on `b 0`. -/
theorem homologyHom_alpha_zpow (k p : ℤ) (v : Vec (n + 1)) :
    homologyHom (n + 2) (alpha 0 ^ k) (withHandle p 1 v) = withHandle (p + k) 1 v := by
  have h := homologyHom_zpow (θ := alpha (0 : Fin (n + 2))) (f := fun c : ℤ => withHandle c 1 v)
    (fun c => (homologyHom_alpha_beta _ _ _).1) k p
  simpa [add_comm] using h

/-- An element of the pushes of class zero acts as a power of `alpha 0`, found on `b 0`. -/
theorem homologyHom_eq_one_of_pushVec {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (h : pushVec u = 0) (hb : homologyHom (n + 2) u (classB (n + 1)) = classB (n + 1)) :
    homologyHom (n + 2) u = 1 := by
  obtain ⟨hA, -, hv⟩ := homologyHom_pushGroup hu
  refine LinearEquiv.ext fun w => ?_
  obtain ⟨p, q, v, rfl⟩ := exists_withHandle w
  rw [withHandle_eq_sum, map_add, map_add, map_smul, map_smul, hA, hb, hv, h]
  simp only [map_zero, LinearMap.zero_apply]
  exact (withHandle_eq_sum p q v).symm.trans (by simp [withHandle_eq_sum p q v, behindVec])

/-- **The bracket**: the commutator with the power of `alpha 0` that makes it act trivially. -/
def pushBracket (u v : wordStabilizer (n + 2)) : wordStabilizer (n + 2) :=
  ⁅u, v⁆ * alpha 0 ^ (-2 * omega (pushVec u) (pushVec v))

/-- The bracket is in the group of the pushes. -/
theorem pushBracket_mem {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) : pushBracket u v ∈ pushGroup n :=
  mul_mem (mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv))
    (Subgroup.zpow_mem _ alpha_push_mem_pushGroup.1 _)

/-- **The bracket acts trivially.** -/
theorem homologyHom_pushBracket {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) : homologyHom (n + 2) (pushBracket u v) = 1 := by
  have hx := alpha_push_mem_pushGroup (n := n).1
  have hc : ⁅u, v⁆ ∈ pushGroup n := mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)
  obtain ⟨-, ⟨c, hcb⟩, -⟩ := homologyHom_pushGroup hu
  obtain ⟨-, ⟨d, hdb⟩, -⟩ := homologyHom_pushGroup hv
  obtain ⟨-, ⟨e, heb⟩, -⟩ := homologyHom_pushGroup hc
  have hz : pushVec ⁅u, v⁆ = 0 := by
    have := pushVec_mul hc (mul_mem hv hu)
    rw [show ⁅u, v⁆ * (v * u) = u * v by group, pushVec_mul hu hv, pushVec_mul hv hu,
      add_comm (pushVec v)] at this
    simpa using this.symm
  have h1 : homologyHom (n + 2) (⁅u, v⁆ * (v * u)) (classB (n + 1)) =
      homologyHom (n + 2) (u * v) (classB (n + 1)) := by rw [show ⁅u, v⁆ * (v * u) = u * v by group]
  rw [homologyHom_mul_apply, homologyHom_mul_apply, homologyHom_mul_apply, hcb, hdb,
    homologyHom_pushGroup_withHandle hv hdb, homologyHom_pushGroup_withHandle hc heb,
    homologyHom_pushGroup_withHandle hu hcb] at h1
  have he : e = 2 * omega (pushVec u) (pushVec v) := by
    have := (withHandle_inj h1).1
    have hs := MoritaCore.omega_swap (pushVec v) (pushVec u)
    simp [hz] at this
    linarith
  refine homologyHom_eq_one_of_pushVec (pushBracket_mem hu hv) ?_ ?_
  · rw [pushBracket, pushVec_mul hc (Subgroup.zpow_mem _ hx _), hz, zero_add]
    exact pushVec_eq (homologyHom_alpha_zpow _ 0 0)
  · rw [pushBracket, homologyHom_mul_apply, classB, homologyHom_alpha_zpow,
      homologyHom_pushGroup_withHandle hc heb, hz, he]
    simp

/-- The bracket is carried by the elements behind. -/
theorem conj_tail_pushBracket (φ : wordStabilizer (n + 1)) {u v : wordStabilizer (n + 2)}
    (hu : u ∈ pushGroup n) (hv : v ∈ pushGroup n) :
    tail (n + 1) φ * pushBracket u v * (tail (n + 1) φ)⁻¹ =
      pushBracket (tail (n + 1) φ * u * (tail (n + 1) φ)⁻¹)
        (tail (n + 1) φ * v * (tail (n + 1) φ)⁻¹) := by
  have hc : MulAut.conj (tail (n + 1) φ) (alpha 0) = alpha 0 := by
    rw [MulAut.conj_apply, (commute_tail φ).1.eq, mul_inv_cancel_right]
  have h : MulAut.conj (tail (n + 1) φ) (pushBracket u v) =
      pushBracket (MulAut.conj (tail (n + 1) φ) u) (MulAut.conj (tail (n + 1) φ) v) := by
    rw [pushBracket, pushBracket, map_mul, map_zpow, map_commutatorElement, hc,
      MulAut.conj_apply, MulAut.conj_apply, pushVec_conj_tail φ hu, pushVec_conj_tail φ hv,
      omega_homologyHom]
  simpa only [MulAut.conj_apply] using h

/-- Two different standard classes behind are the images of those of two fixed pairs. -/
theorem exists_twist_map_pair {a b : Fin (m + 1) ⊕ Fin (m + 1)} (hab : a ≠ b)
    (h : 0 ≤ omega (Pi.single a (1 : ℤ)) (Pi.single b 1)) :
    ∃ φ ∈ twistGroup (m + 1), homologyHom (m + 1) φ (classA m) = Pi.single a 1 ∧
      (homologyHom (m + 1) φ (classB m) = Pi.single b 1 ∨
        ∃ (j : ℕ) (_ : m = j + 1), homologyHom (m + 1) φ (Pi.single (.inl 1) 1) =
          Pi.single b 1) := by
  obtain ⟨φ, hφ, hφa⟩ := exists_map_primitive (v := (Pi.single a 1 : Vec (m + 1)))
    ⟨LinearMap.proj a, by simp⟩
  set w := homologyHom (m + 1) φ⁻¹ (Pi.single b 1)
  have hw : omega (classA m) w = omega (Pi.single a (1 : ℤ)) (Pi.single b 1) := by
    rw [← omega_homologyHom φ, hφa, ← homologyHom_mul_apply, mul_inv_cancel, map_one]; rfl
  have hb : homologyHom (m + 1) φ w = Pi.single b 1 := by
    rw [← homologyHom_mul_apply, mul_inv_cancel, map_one]; rfl
  have h01 : omega (Pi.single a (1 : ℤ)) (Pi.single b 1) = 1 ∨
      omega (Pi.single a (1 : ℤ)) (Pi.single b 1) = 0 := by
    revert h
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [MoritaCore.omega_single_inl, MoritaCore.omega_single_inr, Pi.single_apply] <;>
      split_ifs <;> simp
  rcases h01 with h1 | h0
  · obtain ⟨θ, hθ, hθa, hθb⟩ := exists_stabGroup_map_one (hw.trans h1)
    refine ⟨φ * θ, mul_mem hφ (stabGroup_le_twistGroup m hθ), ?_, Or.inl ?_⟩
    · rw [homologyHom_mul_apply, hθa, hφa]
    · rw [homologyHom_mul_apply, hθb, hb]
  · have hp : IsBasisPair (classA m) w := by
      refine ⟨(LinearMap.proj a).comp (homologyHom (m + 1) φ).toLinearMap,
        (LinearMap.proj b).comp (homologyHom (m + 1) φ).toLinearMap, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [hφa, hb, hab, Ne.symm hab]
    cases m with
    | zero =>
      exfalso
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp_all
    | succ j =>
      obtain ⟨θ, hθ, hθw⟩ := exists_fixing_map_zero hp (hw.trans h0)
      refine ⟨φ * θ, mul_mem hφ (fixingGroup_le_twistGroup j hθ), ?_, Or.inr ⟨j, rfl, ?_⟩⟩
      · rw [homologyHom_mul_apply, homologyHom_fixingGroup hθ, hφa]
      · have e : (Pi.single (.inl (Fin.succ 0)) 1 : Vec (j + 2)) = withHandle 0 0 (classA j) := by
          ext a
          rcases a with i | i <;> induction i using Fin.cases with
          | zero => simp [withHandle]
          | succ k => induction k using Fin.cases <;>
              simp only [withHandle, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero,
                Fin.cases_succ, Function.comp_apply, Fin.succ_inj, Sum.inl.injEq,
                Fin.succ_ne_zero, reduceCtorEq, if_false, if_true, Pi.zero_apply]
        rw [Fin.succ_zero_eq_one] at e
        rw [homologyHom_mul_apply, e, hθw, hb]

end FiniteTypeFoundations.JohnsonKernel

end
