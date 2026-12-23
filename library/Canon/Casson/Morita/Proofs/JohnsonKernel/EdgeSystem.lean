/-
A quotient of the stabiliser in which the Torelli part of the fixing group dies kills the whole
Torelli part.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.EdgeMoves
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.StabiliserCover
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticStabiliser

/-!
# The edge system of the stabiliser of the surface word

Let `π` be a map of the stabiliser of the surface word of genus `n + 2` that kills the twists of
blocks and the elements of the fixing group acting trivially on the classes, and loses nothing of
the action. If moreover the flip of the first handle normalises the image of the fixing group, and
the conjugates by the exchange of the twist along the join and of the second push are as at an
edge and a degenerate triangle, then the images of the fixing group and the flip form the
stabiliser of an edge system over the classes. So `π` kills everything acting trivially on the
classes.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.IsEdgeQuotient.map_eq_one`
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec omega blockTwist)
open BasisComplex (IsPrimitive IsBasisPair IsBasisTriple)
open StabiliserCover (Closes Over Edge IsEdgeSystem)

variable {n : ℕ} {G : Type*} [Group G]

/-- Twice the quarter turn of the first handle. -/
abbrev flip (n : ℕ) : wordStabilizer (n + 1) := turn 0 * turn 0

/-- The image of the fixing group. -/
abbrev fixingImage (π : wordStabilizer (n + 2) →* G) : Subgroup G := (fixingGroup n).map π

/-- The image of the fixing group with the flip. -/
abbrev baseStabiliser (π : wordStabilizer (n + 2) →* G) : Subgroup G :=
  fixingImage π ⊔ Subgroup.zpowers (π (flip (n + 1)))

/-- The hypotheses on the quotient. -/
structure IsEdgeQuotient (π : wordStabilizer (n + 2) →* G) : Prop where
  surjective : Function.Surjective π
  ker_le : π.ker ≤ (homologyHom (n + 2)).ker
  block : ∀ p h hp, π (blockTwist p h hp) = 1
  fixing : ∀ θ ∈ fixingGroup n, homologyHom (n + 2) θ = 1 → π θ = 1
  flip_conj : π (flip (n + 1) * handlePushA n * (flip (n + 1))⁻¹) ∈ fixingImage π
  edge : π ((exchange 0)⁻¹ * gamma 0 * exchange 0) ∈ fixingImage π
  triangle : ∃ q ∈ baseStabiliser π, ∃ r ∈ baseStabiliser π,
    π ((exchange 0)⁻¹ * handlePushB n * exchange 0) = q * π (handlePushB n * exchange 0) * r

/-- The twists of the second handle are behind the first. -/
theorem alpha_turn_one (n : ℕ) :
    alpha (1 : Fin (n + 2)) = tail (n + 1) (alpha 0) ∧
      turn (1 : Fin (n + 2)) = tail (n + 1) (turn 0) := by
  rw [← Fin.succ_zero_eq_one]
  refine ⟨((tail_alpha_beta _).1).symm, ?_⟩
  rw [turn, turn, map_mul, map_mul, map_inv, (tail_alpha_beta _).1, (tail_alpha_beta _).2]

/-- The push of the handle two from the one behind the exchange. -/
theorem tail_handlePushA_eq (m : ℕ) :
    tail (m + 2) (handlePushA m) = exchange 0 *
      (tail (m + 2) (exchange 0) * handlePushA (m + 1) * (tail (m + 2) (exchange 0))⁻¹) *
        (exchange 0)⁻¹ := by
  have h : 0 + (2 + 1) ≤ m + 2 + 1 := by omega
  have e : ∀ (i : Fin 2) (j : Fin (m + 2)), (i : ℕ) = (j : ℕ) →
      window h (exchange i) = exchange j ∧ window h (gamma i) = gamma j := fun i j hij => by
    rw [window_exchange, window_gamma]
    exact ⟨congrArg _ (Fin.ext (by simpa using hij)), congrArg _ (Fin.ext (by simpa using hij))⟩
  have hg := congrArg (window h) exchange_conj_gamma
  simp only [map_mul, map_inv, (e 0 0 rfl).1, (e 0 0 rfl).2, (e 1 1 (by simp)).1,
    (e 1 1 (by simp)).2] at hg
  have hE : tail (m + 2) (exchange 0) = exchange (1 : Fin (m + 2)) :=
    (tail_exchange_blockTwist.1 0).trans (by rw [Fin.succ_zero_eq_one])
  have hα : exchange (0 : Fin (m + 2)) * tail (m + 2) (exchange 0) * alpha 1 *
      (exchange 0 * tail (m + 2) (exchange 0))⁻¹ = tail (m + 2) (alpha 1) := by
    have h1 := congrArg (tail (m + 2)) (exchange_mul_first m).1
    rw [map_mul, map_mul, ← (alpha_turn_one (m + 1)).1] at h1
    have h2 := (commute_exchange_tail (n := m + 1) (alpha 0)).eq
    rw [← (alpha_turn_one m).1] at h2
    rw [mul_assoc (exchange 0) (tail (m + 2) (exchange 0)), h1, ← mul_assoc, h2]
    group
  rw [handlePushA_eq, handlePushA_eq, map_mul, tail_gamma, Fin.succ_zero_eq_one, ← hg, ← hα, hE]
  group

/-- A partial basis from two coordinates. -/
theorem isBasisPair_single {a b : Fin n ⊕ Fin n} {u v : Vec n} (hua : u a = 1)
    (hub : u b = 0) (hva : v a = 0) (hvb : v b = 1) : IsBasisPair u v :=
  ⟨LinearMap.proj a, LinearMap.proj b, ⟨hua, hva⟩, hub, hvb⟩

/-- The form is unimodular. -/
theorem exists_omega_eq (φ : Vec n →ₗ[ℤ] ℤ) : ∃ z, ∀ x, omega x z = φ x := by
  refine ⟨-MoritaCore.dualVec fun a => φ (Pi.single a 1), fun x => ?_⟩
  rw [map_neg, ← MoritaCore.omega_swap]
  refine LinearMap.congr_fun (g := φ) (f := omega (MoritaCore.dualVec fun a => φ (Pi.single a 1)))
    (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_) x
  simp

/-- The values on the standard classes. -/
theorem homologyHom_moves (n : ℕ) :
    homologyHom (n + 2) (exchange 0) (classA (n + 1)) = withHandle 0 0 (classA n) ∧
      homologyHom (n + 2) (turn 0) (classA (n + 1)) = classB (n + 1) := by
  constructor
  · rw [classA, ← withHandle_zero_zero (n := n), homologyHom_exchange]
  · rw [turn, homologyHom_turn]; simp

/-- Negation in coordinates. -/
theorem neg_withHandle (p q : ℤ) (v : Vec n) :
    -withHandle p q v = withHandle (-p) (-q) (-v) := by
  ext a; rcases a with i | i <;> induction i using Fin.cases <;> simp [withHandle]

/-- The flip reverses the first handle. -/
theorem homologyHom_flip (p q : ℤ) (v : Vec n) :
    homologyHom (n + 1) (flip n) (withHandle p q v) = withHandle (-p) (-q) v := by
  rw [homologyHom_mul_apply, turn, homologyHom_turn, homologyHom_turn]

namespace IsEdgeQuotient

variable {π : wordStabilizer (n + 2) →* G} (hπ : IsEdgeQuotient π)
include hπ

/-- The squares of the exchange and of the flip die. -/
theorem map_squares :
    π (exchange 0) * π (exchange 0) = 1 ∧ π (flip (n + 1)) * π (flip (n + 1)) = 1 := by
  constructor
  · have h : 0 + (1 + 1) ≤ n + 1 + 1 := by omega
    have e : window h (exchange (0 : Fin 1)) = exchange 0 := by
      rw [window_exchange]; exact congrArg _ (Fin.ext rfl)
    have := congrArg (fun x => π (window h x)) exchange_sq
    simp only [map_mul, map_inv, e, window_blockTwist, hπ.block] at this
    simpa using this
  · rw [← map_mul, turn_pow_four, hπ.block]

/-- Conjugation by the flip keeps the image of the fixing group. -/
theorem flip_conj_mem {x : G} (hx : x ∈ fixingImage π) :
    π (flip (n + 1)) * x * (π (flip (n + 1)))⁻¹ ∈ fixingImage π := by
  let K : Subgroup (wordStabilizer (n + 2)) :=
    (fixingImage π).comap (π.comp (MulAut.conj (flip (n + 1))).toMonoidHom)
  have hK : ∀ θ, θ ∈ K ↔ π (flip (n + 1) * θ * (flip (n + 1))⁻¹) ∈ fixingImage π :=
    fun θ => Iff.rfl
  suffices h : fixingGroup n ≤ K by
    obtain ⟨θ, hθ, rfl⟩ := hx
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (hK θ).1 (h hθ)
  have htail : ∀ φ ∈ twistGroup (n + 1), tail (n + 1) φ ∈ K := fun φ hφ => by
    have hc : Commute (tail (n + 1) φ) (flip (n + 1)) :=
      (commute_tail_turn φ).mul_right (commute_tail_turn φ)
    rw [hK, ← hc.eq, mul_inv_cancel_right]
    exact Subgroup.mem_map_of_mem π (tail_mem_fixingGroup hφ)
  have hA : handlePushA n ∈ K := (hK _).2 hπ.flip_conj
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    exact htail φ hφ
  · rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, hK, (commute_turn_sq_alpha (n + 1)).eq, mul_inv_cancel_right]
      exact Subgroup.mem_map_of_mem π (mem_fixingGroup (n := n)).1
    · exact hA
    · have hR : turn (1 : Fin (n + 2)) ∈ K := (alpha_turn_one n).2 ▸ htail _
        (mul_mem (mul_mem (alpha_beta_mem_twistGroup n).2 (inv_mem (alpha_beta_mem_twistGroup n).1))
          (alpha_beta_mem_twistGroup n).2)
      rw [SetLike.mem_coe, handlePushB_eq]
      exact mul_mem (mul_mem hA (mul_mem (mul_mem hR hA) (inv_mem hR))) (inv_mem hA)

/-- An element of the stabiliser of the base is an image of the fixing group, or one times the
flip. -/
theorem exists_eq_of_mem {x : G} (hx : x ∈ baseStabiliser π) :
    ∃ φ ∈ fixingGroup n, x = π φ ∨ x = π φ * π (flip (n + 1)) := by
  set j := π (flip (n + 1)) with hj
  have hjj : j * j = 1 := hπ.map_squares.2
  have hc : ∀ φ ∈ fixingGroup n, ∃ ψ ∈ fixingGroup n, j * π φ = π ψ * j := fun φ hφ => by
    obtain ⟨ψ, hψ, e⟩ := hπ.flip_conj_mem (Subgroup.mem_map_of_mem π hφ)
    exact ⟨ψ, hψ, by rw [e, inv_mul_cancel_right]⟩
  let P : Subgroup G :=
    { carrier := {x | ∃ φ ∈ fixingGroup n, x = π φ ∨ x = π φ * j}
      one_mem' := ⟨1, one_mem _, Or.inl (map_one π).symm⟩
      mul_mem' := by
        rintro _ _ ⟨φ, hφ, rfl | rfl⟩ ⟨ψ, hψ, rfl | rfl⟩
        · exact ⟨φ * ψ, mul_mem hφ hψ, Or.inl (map_mul π φ ψ).symm⟩
        · exact ⟨φ * ψ, mul_mem hφ hψ, Or.inr (by rw [map_mul, mul_assoc])⟩
        · obtain ⟨χ, hχ, e⟩ := hc ψ hψ
          exact ⟨φ * χ, mul_mem hφ hχ, Or.inr (by rw [map_mul, mul_assoc, e, mul_assoc])⟩
        · obtain ⟨χ, hχ, e⟩ := hc ψ hψ
          exact ⟨φ * χ, mul_mem hφ hχ, Or.inl (by
            rw [map_mul, mul_assoc (π φ) j, ← mul_assoc j, e, mul_assoc (π χ), hjj, mul_one])⟩
      inv_mem' := by
        rintro _ ⟨φ, hφ, rfl | rfl⟩
        · exact ⟨φ⁻¹, inv_mem hφ, Or.inl (map_inv π φ).symm⟩
        · obtain ⟨χ, hχ, e⟩ := hc φ⁻¹ (inv_mem hφ)
          exact ⟨χ, hχ, Or.inr (by
            rw [← e, map_inv, mul_inv_rev, inv_eq_of_mul_eq_one_right hjj])⟩ }
  refine (sup_le ?_ (Subgroup.zpowers_le.2 ⟨1, one_mem _, Or.inr (by simp [hj])⟩) :
    baseStabiliser π ≤ P) hx
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ, Or.inl rfl⟩

omit hπ in
/-- The images of the fixing group and the flip are in the stabiliser of the base. -/
theorem mem_baseStabiliser {φ : wordStabilizer (n + 2)} (hφ : φ ∈ fixingGroup n) :
    π φ ∈ baseStabiliser π ∧ π (flip (n + 1)) ∈ baseStabiliser π :=
  ⟨Subgroup.mem_sup_left (Subgroup.mem_map_of_mem π hφ),
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩

/-- The elements of the fixing group that fix `a 1` are moved into the stabiliser of the base by
the exchange. -/
theorem exchange_conj_mem {φ : wordStabilizer (n + 2)} (hφ : φ ∈ fixingGroup n)
    (h1 : homologyHom (n + 2) φ (withHandle 0 0 (classA n)) = withHandle 0 0 (classA n)) :
    π ((exchange 0)⁻¹ * φ * exchange 0) ∈ baseStabiliser π := by
  let K : Subgroup (wordStabilizer (n + 2)) :=
    (baseStabiliser π).comap (π.comp (MulAut.conj (exchange 0)⁻¹).toMonoidHom)
  have hK : ∀ θ, θ ∈ K ↔ π ((exchange 0)⁻¹ * θ * exchange 0) ∈ baseStabiliser π := fun θ => by
    show π ((exchange 0)⁻¹ * θ * (exchange 0)⁻¹⁻¹) ∈ baseStabiliser π ↔ _
    rw [inv_inv]
  let T : Subgroup (wordStabilizer (n + 2)) := fixingGroup n ⊓ K
  have hFG : ∀ θ, θ ∈ fixingGroup n → π θ ∈ baseStabiliser π :=
    fun θ hθ => (mem_baseStabiliser hθ).1
  have hα0 : alpha 0 ∈ T := by
    refine ⟨mem_fixingGroup.1, (hK _).2 ?_⟩
    rw [mul_assoc, ← (exchange_mul_first n).2.1, ← mul_assoc, inv_mul_cancel, one_mul,
      (alpha_turn_one n).1]
    exact hFG _ (tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1)
  have hα1 : alpha 1 ∈ T := by
    refine ⟨(alpha_turn_one n).1 ▸ tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1,
      (hK _).2 ?_⟩
    rw [mul_assoc, ← (exchange_mul_first n).1, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hFG _ mem_fixingGroup.1
  have hu : handlePushA n ∈ T := by
    refine ⟨mem_fixingGroup.2.1, (hK _).2 ?_⟩
    have e : (exchange 0)⁻¹ * handlePushA n * exchange 0 =
        (exchange 0)⁻¹ * gamma 0 * exchange 0 * alpha 0 := by
      rw [handlePushA_eq, mul_assoc ((exchange 0)⁻¹ * gamma 0), (exchange_mul_first n).1]
      group
    rw [e, map_mul]
    exact mul_mem (Subgroup.mem_sup_left hπ.edge) (hFG _ mem_fixingGroup.1)
  have hbehind : ∀ χ ∈ twistGroup n, tail (n + 1) (tail n χ) ∈ T := fun χ hχ => by
    refine ⟨tail_mem_fixingGroup (tail_mem_twistGroup hχ), (hK _).2 ?_⟩
    rw [mul_assoc, ← (commute_exchange_tail χ).eq, inv_mul_cancel_left]
    exact hFG _ (tail_mem_fixingGroup (tail_mem_twistGroup hχ))
  have hu2 : ∀ m, n = m + 1 → ∀ χ, (∃ e : n = m + 1, χ = e ▸ (tail (m + 2) (exchange 0) *
      handlePushA (m + 1) * (tail (m + 2) (exchange 0))⁻¹)) → χ ∈ T := by
    rintro m rfl _ ⟨_, rfl⟩
    have hE := tail_mem_fixingGroup (gamma_exchange_mem_twistGroup m).2
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hE mem_fixingGroup.2.1) (inv_mem hE), (hK _).2 ?_⟩
    have ht := hFG _ (tail_mem_fixingGroup (handlePushA_mem_twistGroup m))
    rw [tail_handlePushA_eq, map_mul, map_mul, map_inv] at ht
    rw [map_mul, map_mul, map_inv]
    rwa [inv_eq_of_mul_eq_one_right hπ.map_squares.1] at ht ⊢
  have hvec : ∀ z : Vec n, ∀ c r : ℤ, ∃ ψ ∈ T,
      homologyHom (n + 2) ψ (withHandle 0 0 (classA n)) = withHandle 0 0 (classA n) ∧
      homologyHom (n + 2) ψ (classB (n + 1)) = withHandle c 1 (withHandle r 0 z) := by
    intro z c r
    have hfix : ∀ (θ : wordStabilizer (n + 2)) (v : Vec (n + 2)) (k : ℤ),
        homologyHom (n + 2) θ v = v → homologyHom (n + 2) (θ ^ k) v = v := fun θ v k h => by
      simpa using homologyHom_zpow (f := fun _ : ℤ => v) (fun _ => h) k 0
    have hstep : ∀ z : Vec n, ∃ ψ ∈ T,
        homologyHom (n + 2) ψ (withHandle 0 0 (classA n)) = withHandle 0 0 (classA n) ∧
        homologyHom (n + 2) ψ (classB (n + 1)) = withHandle 0 1 (withHandle 0 0 z) := by
      intro z
      rcases n with _ | m
      · obtain rfl : z = 0 := Subsingleton.elim _ _
        exact ⟨1, one_mem _, by simp, by simp [withHandle_zero_zero]⟩
      obtain ⟨χ, hχ, d, hχd⟩ := exists_reduce z
      let u : wordStabilizer (m + 3) := tail (m + 2) (exchange 0) * handlePushA (m + 1) *
        (tail (m + 2) (exchange 0))⁻¹ * alpha 0
      have huT : u ∈ T := mul_mem (hu2 m rfl _ ⟨rfl, rfl⟩) hα0
      have hcomm : u = tail (m + 2) (exchange 0) * (handlePushA (m + 1) * alpha 0) *
          (tail (m + 2) (exchange 0))⁻¹ := by
        have hc := (commute_tail (exchange (0 : Fin (m + 1)))).1.inv_left
        simp only [u, mul_assoc, hc.eq]
      have huv : ∀ p q k : ℤ, homologyHom (m + 3) u
          (withHandle p q (withHandle 0 0 (withHandle k 0 0))) =
            withHandle p q (withHandle 0 0 (withHandle (k + q) 0 0)) := fun p q k => by
        rw [hcomm, homologyHom_mul_apply, homologyHom_mul_apply,
          homologyHom_inv_eq (u := withHandle p q (withHandle k 0 (withHandle 0 0 0)))
            (by rw [homologyHom_tail, homologyHom_exchange]), homologyHom_mul_apply,
          (homologyHom_alpha_beta _ _ _).1, homologyHom_handlePushA, homologyHom_tail,
          homologyHom_exchange]
        congr 1
        · simp
      refine ⟨tail (m + 2) (tail (m + 1) χ⁻¹) * u ^ d,
        mul_mem (hbehind _ (inv_mem hχ)) (zpow_mem huT _), ?_, ?_⟩
      · have h0 : homologyHom (m + 3) u (withHandle 0 0 (classA (m + 1))) =
            withHandle 0 0 (classA (m + 1)) := by
          rw [hcomm, homologyHom_mul_apply, homologyHom_mul_apply, classA,
            ← withHandle_zero_zero (n := m),
            homologyHom_inv_eq (u := withHandle 0 0 (withHandle 0 0 (withHandle 1 0 0)))
              (by rw [homologyHom_tail, homologyHom_exchange]), homologyHom_mul_apply,
            (homologyHom_alpha_beta _ _ _).1, homologyHom_handlePushA]
          simp [homologyHom_tail, homologyHom_exchange]
        rw [homologyHom_mul_apply, hfix _ _ _ h0, homologyHom_tail, classA, homologyHom_tail,
          map_zero]
      · have := homologyHom_zpow (θ := u)
          (f := fun k : ℤ => withHandle 0 1 (withHandle 0 0 (withHandle k 0 (0 : Vec m))))
          (fun k => huv 0 1 k) d 0
        simp only [withHandle_zero_zero, zero_add] at this
        rw [homologyHom_mul_apply, this, homologyHom_tail, homologyHom_tail,
          homologyHom_inv_eq hχd]
    obtain ⟨ψ, hψ, hψa, hψb⟩ := hstep z
    refine ⟨alpha 0 ^ c * (handlePushA n * alpha 0) ^ r * ψ,
      mul_mem (mul_mem (zpow_mem hα0 _) (zpow_mem (mul_mem hu hα0) _)) hψ, ?_, ?_⟩
    · rw [homologyHom_mul_apply, homologyHom_mul_apply, hψa, hfix (handlePushA n * alpha 0) _ _
        (by rw [homologyHom_mul_apply, (homologyHom_alpha_beta _ _ _).1, classA,
              homologyHom_handlePushA]; simp),
        hfix _ _ _ ((homologyHom_alpha_beta _ _ _).1.trans (by simp))]
    · rw [homologyHom_mul_apply, homologyHom_mul_apply, hψb,
        homologyHom_zpow (θ := handlePushA n * alpha 0)
          (f := fun k : ℤ => withHandle 0 1 (withHandle k 0 z))
          (fun k => by rw [homologyHom_mul_apply, (homologyHom_alpha_beta _ _ _).1,
            homologyHom_handlePushA]; simp) r 0,
        homologyHom_zpow (θ := alpha 0) (f := fun k : ℤ => withHandle k 1 (withHandle (0 + r) 0 z))
          (fun k => (homologyHom_alpha_beta _ _ _).1) c 0]
      simp
  obtain ⟨c, q, w, hw⟩ := exists_withHandle (homologyHom (n + 2) φ (classB (n + 1)))
  obtain ⟨r, s, z, rfl⟩ := exists_withHandle w
  have ha := homologyHom_fixingGroup hφ
  have hq := omega_homologyHom φ (classA (n + 1)) (classB (n + 1))
  have hs := omega_homologyHom φ (withHandle 0 0 (classA n)) (classB (n + 1))
  rw [ha, hw] at hq
  rw [h1, hw] at hs
  obtain rfl : q = 1 := by simpa [omega_withHandle] using hq
  obtain rfl : s = 0 := by simpa [omega_withHandle] using hs
  obtain ⟨ψ, hψ, hψ1, hψb⟩ := hvec z c r
  obtain ⟨L, hL, hLf⟩ := exists_behind (f := (homologyHom (n + 2) (ψ⁻¹ * φ)).toLinearMap)
    (omega_homologyHom _) (homologyHom_fixingGroup (mul_mem (inv_mem hψ.1) hφ))
    ((homologyHom_mul_apply _ _ _).trans (by rw [hw]; exact homologyHom_inv_eq hψb))
  have hLa : L (classA n) = classA n := by
    have h := hLf 0 0 (classA n)
    rw [LinearEquiv.coe_coe, homologyHom_mul_apply, h1, homologyHom_inv_eq hψ1] at h
    exact ((withHandle_inj h).2.2).symm
  obtain ⟨φ', hφ', hφL⟩ := exists_stabGroup_eq hL hLa
  have hφT : tail (n + 1) φ' ∈ T := by
    have ha0 : tail (n + 1) (alpha 0) ∈ T := (alpha_turn_one n).1 ▸ hα1
    rcases n with _ | m
    · obtain ⟨k, rfl⟩ := hφ'
      simpa using zpow_mem ha0 k
    · have hA : handlePushA m ∈ T.comap (tail (m + 2)) := by
        refine ⟨tail_mem_fixingGroup (handlePushA_mem_twistGroup m), (hK _).2 ?_⟩
        rw [tail_handlePushA_eq, show ∀ x y : wordStabilizer (m + 3),
          x⁻¹ * (x * y * x⁻¹) * x = y from fun x y => by group]
        exact hFG _ (hu2 m rfl _ ⟨rfl, rfl⟩).1
      refine (sup_le ?_ ((Subgroup.closure_le _).2 ?_) :
        fixingGroup m ≤ T.comap (tail (m + 2))) hφ'
      · rintro _ ⟨χ, hχ, rfl⟩
        exact hbehind χ hχ
      · rintro _ (rfl | rfl | rfl)
        · exact ha0
        · exact hA
        · have hR : tail (m + 1) (turn 0) ∈ T.comap (tail (m + 2)) := hbehind _
            (mul_mem (mul_mem (alpha_beta_mem_twistGroup m).2
              (inv_mem (alpha_beta_mem_twistGroup m).1)) (alpha_beta_mem_twistGroup m).2)
          rw [← (alpha_turn_one m).2] at hR
          rw [SetLike.mem_coe, handlePushB_eq]
          exact mul_mem (mul_mem hA (mul_mem (mul_mem hR hA) (inv_mem hR))) (inv_mem hA)
  have heq : ∀ v, homologyHom (n + 2) (ψ⁻¹ * φ) v = homologyHom (n + 2) (tail (n + 1) φ') v := by
    intro v
    obtain ⟨p, q, u, rfl⟩ := exists_withHandle v
    rw [homologyHom_tail, hφL]
    exact hLf p q u
  have hy : π ((ψ * tail (n + 1) φ')⁻¹ * φ) = 1 := by
    refine hπ.fixing _ (mul_mem (inv_mem (mul_mem hψ.1 hφT.1)) hφ) (LinearEquiv.ext fun v => ?_)
    rw [mul_inv_rev, mul_assoc, homologyHom_mul_apply, heq]
    exact homologyHom_inv_eq rfl
  have hπφ : π φ = π (ψ * tail (n + 1) φ') := by
    rw [map_mul, map_inv, inv_mul_eq_one] at hy
    exact hy.symm
  rw [map_mul, map_mul, hπφ, ← map_mul, ← map_mul]
  exact (hK _).1 (mul_mem hψ hφT).2

/-- An element of the base stabiliser that keeps `a 1` up to sign stays one under the exchange. -/
theorem exchange_stab {ρ : G →* (Vec (n + 2) ≃ₗ[ℤ] Vec (n + 2))}
    (hρ : ∀ θ, ρ (π θ) = homologyHom (n + 2) θ) {x : G} (hx : x ∈ baseStabiliser π)
    (h : ρ x (withHandle 0 0 (classA n)) = withHandle 0 0 (classA n) ∨
      ρ x (withHandle 0 0 (classA n)) = -withHandle 0 0 (classA n)) :
    (π (exchange 0))⁻¹ * x * π (exchange 0) ∈ baseStabiliser π := by
  have hJ : homologyHom (n + 2) (flip (n + 1)) (withHandle 0 0 (classA n)) =
      withHandle 0 0 (classA n) := by rw [homologyHom_flip, neg_zero]
  have hflip : (π (exchange 0))⁻¹ * π (flip (n + 1)) * π (exchange 0) ∈ baseStabiliser π := by
    have e : (exchange 0)⁻¹ * flip (n + 1) * exchange 0 =
        tail (n + 1) (turn 0) * tail (n + 1) (turn 0) := by
      rw [← (alpha_turn_one n).2, mul_assoc, mul_assoc (turn 0) (turn 0),
        ← (exchange_mul_first n).2.2.2, ← mul_assoc (turn 0) (exchange 0),
        ← (exchange_mul_first n).2.2.2]
      group
    rw [← map_inv, ← map_mul, ← map_mul, e]
    refine (mem_baseStabiliser (mul_mem ?_ ?_)).1 <;>
      exact tail_mem_fixingGroup (mul_mem (mul_mem (alpha_beta_mem_twistGroup n).2
        (inv_mem (alpha_beta_mem_twistGroup n).1)) (alpha_beta_mem_twistGroup n).2)
  have hmain : ∀ φ ∈ fixingGroup n,
      (homologyHom (n + 2) φ (withHandle 0 0 (classA n)) = withHandle 0 0 (classA n) ∨
        homologyHom (n + 2) φ (withHandle 0 0 (classA n)) = -withHandle 0 0 (classA n)) →
      (π (exchange 0))⁻¹ * π φ * π (exchange 0) ∈ baseStabiliser π := by
    intro φ hφ h
    rcases h with h | h
    · simpa using hπ.exchange_conj_mem hφ h
    have ht : tail (n + 1) (flip n) ∈ fixingGroup n := tail_mem_fixingGroup
      (mul_mem (mul_mem (mul_mem (alpha_beta_mem_twistGroup n).2
        (inv_mem (alpha_beta_mem_twistGroup n).1)) (alpha_beta_mem_twistGroup n).2)
        (mul_mem (mul_mem (alpha_beta_mem_twistGroup n).2
        (inv_mem (alpha_beta_mem_twistGroup n).1)) (alpha_beta_mem_twistGroup n).2))
    have h' := hπ.exchange_conj_mem (mul_mem hφ ht) (by
      rw [homologyHom_mul_apply, homologyHom_tail, classA, homologyHom_flip, neg_zero,
        show withHandle 0 0 (withHandle (-1) 0 (0 : Vec n)) =
          -withHandle 0 0 (withHandle 1 0 0) by simp [neg_withHandle]]
      rw [map_neg, show homologyHom (n + 2) φ (withHandle 0 0 (withHandle 1 0 0)) =
        -withHandle 0 0 (classA n) from h, neg_neg])
    have e : (exchange 0)⁻¹ * tail (n + 1) (flip n) * exchange 0 = flip (n + 1) := by
      rw [map_mul, ← (alpha_turn_one n).2, mul_assoc, mul_assoc (turn 1) (turn 1),
        ← (exchange_mul_first n).2.2.1, ← mul_assoc (turn 1) (exchange 0),
        ← (exchange_mul_first n).2.2.1]
      group
    rw [show (exchange 0)⁻¹ * (φ * tail (n + 1) (flip n)) * exchange 0 =
      (exchange 0)⁻¹ * φ * exchange 0 * ((exchange 0)⁻¹ * tail (n + 1) (flip n) * exchange 0) by
      group, e, map_mul] at h'
    simpa using (Subgroup.mul_mem_cancel_right _ (mem_baseStabiliser (one_mem _)).2).1 h'
  obtain ⟨φ, hφ, rfl | rfl⟩ := hπ.exists_eq_of_mem hx
  · exact hmain φ hφ (by rwa [hρ] at h)
  · rw [map_mul, LinearEquiv.mul_apply, hρ, hρ, hJ] at h
    have := mul_mem (hmain φ hφ h) hflip
    simpa [mul_assoc] using this

/-- An element of the base stabiliser that keeps `b 0` up to sign commutes with the turn into
it. -/
theorem turn_stab {ρ : G →* (Vec (n + 2) ≃ₗ[ℤ] Vec (n + 2))}
    (hρ : ∀ θ, ρ (π θ) = homologyHom (n + 2) θ) {x : G} (hx : x ∈ baseStabiliser π)
    (h : ρ x (classB (n + 1)) = classB (n + 1) ∨ ρ x (classB (n + 1)) = -classB (n + 1)) :
    (π (turn 0))⁻¹ * x * π (turn 0) ∈ baseStabiliser π := by
  have hJ : (π (turn 0))⁻¹ * π (flip (n + 1)) * π (turn 0) = π (flip (n + 1)) := by
    rw [map_mul]; group
  have hmain : ∀ φ ∈ fixingGroup n,
      (homologyHom (n + 2) φ (classB (n + 1)) = classB (n + 1) ∨
        homologyHom (n + 2) φ (classB (n + 1)) = -classB (n + 1)) →
      (π (turn 0))⁻¹ * π φ * π (turn 0) ∈ baseStabiliser π := by
    intro φ hφ h
    have ha := homologyHom_fixingGroup hφ
    have hb : homologyHom (n + 2) φ (classB (n + 1)) = classB (n + 1) := by
      refine h.resolve_right fun hn => ?_
      have := omega_homologyHom φ (classA (n + 1)) (classB (n + 1))
      rw [ha, hn] at this
      simp [omega_withHandle] at this
    obtain ⟨L, hL, hLf⟩ := exists_behind (f := (homologyHom (n + 2) φ).toLinearMap)
      (omega_homologyHom φ) ha hb
    obtain ⟨χ, hχ, hχL⟩ := exists_homologyHom_eq L hL
    have hy : π ((tail (n + 1) χ)⁻¹ * φ) = 1 := by
      refine hπ.fixing _ (mul_mem (inv_mem (tail_mem_fixingGroup hχ)) hφ)
        (LinearEquiv.ext fun v => ?_)
      rw [homologyHom_mul_apply]
      refine homologyHom_inv_eq ?_
      obtain ⟨p, q, u, rfl⟩ := exists_withHandle v
      rw [LinearEquiv.coe_one, id, homologyHom_tail, hχL]
      exact (hLf p q u).symm
    rw [map_mul, map_inv, inv_mul_eq_one] at hy
    rw [← hy, ← map_inv, ← map_mul, ← map_mul, mul_assoc, (commute_tail_turn χ).eq,
      inv_mul_cancel_left]
    exact (mem_baseStabiliser (tail_mem_fixingGroup hχ)).1
  obtain ⟨φ, hφ, rfl | rfl⟩ := hπ.exists_eq_of_mem hx
  · exact hmain φ hφ (by rwa [hρ] at h)
  · have hb : homologyHom (n + 2) (flip (n + 1)) (classB (n + 1)) = -classB (n + 1) := by
      rw [homologyHom_flip]; simp [neg_withHandle]
    rw [map_mul, LinearEquiv.mul_apply, hρ, hρ, hb, map_neg] at h
    have h' := h.symm.imp neg_inj.1 neg_eq_iff_eq_neg.1
    have := mul_mem (hmain φ hφ h') (hJ.symm ▸ (mem_baseStabiliser (one_mem _)).2)
    simpa [mul_assoc] using this

/-- **The edge system.** -/
theorem isEdgeSystem {ρ : G →* (Vec (n + 2) ≃ₗ[ℤ] Vec (n + 2))}
    (hρ : ∀ θ, ρ (π θ) = homologyHom (n + 2) θ) :
    IsEdgeSystem omega ρ (baseStabiliser π) (π (exchange 0)) (π (turn 0)) (classA (n + 1)) := by
  set a := classA (n + 1)
  set A := baseStabiliser π
  set e := π (exchange 0) with he
  set s := π (turn 0) with hs
  have hF : ∀ {φ}, φ ∈ fixingGroup n → π φ ∈ A := fun h => (mem_baseStabiliser h).1
  have hee : e * e = 1 := hπ.map_squares.1
  have hea : ρ e a = withHandle 0 0 (classA n) := by rw [he, hρ, (homologyHom_moves n).1]
  have hsa : ρ s a = classB (n + 1) := by rw [hs, hρ, (homologyHom_moves n).2]
  have happ : ∀ x y v, ρ (x * y) v = ρ x (ρ y v) := fun x y v => by
    rw [map_mul, LinearEquiv.mul_apply]
  have hone : ∀ θ v, ρ (π θ) v = homologyHom (n + 2) θ v := fun θ v => by rw [hρ]
  have hover : ∀ k v, v = ρ k a → Over ρ A a (k : G ⧸ A) v := fun k v h => ⟨k, rfl, Or.inl h⟩
  have hedge : ∀ k ∈ A, ∀ f, (f = e ∨ f = s) →
      Edge A e s ((1 : G) : G ⧸ A) ((k * f : G) : G ⧸ A) := fun k hk f hf => by
    refine ⟨k, ?_, hf.imp (fun h => by rw [h]) fun h => by rw [h]⟩
    rw [QuotientGroup.eq]; simpa using inv_mem hk
  have h1A : (1 : G) ∈ A := one_mem _
  have hR : tail (n + 1) (turn 0) ∈ fixingGroup n := tail_mem_fixingGroup
    (mul_mem (mul_mem (alpha_beta_mem_twistGroup n).2 (inv_mem (alpha_beta_mem_twistGroup n).1))
      (alpha_beta_mem_twistGroup n).2)
  have hstd : Closes ρ A e s a ((1 : G) : G ⧸ A) (withHandle 0 0 (classA n))
      (withHandle 0 0 (classB n)) := by
    refine ⟨_, _, hover (1 * e) _ (by rw [one_mul, hea]),
      hover (π (tail (n + 1) (turn 0)) * e) _ ?_, hedge 1 h1A e (Or.inl rfl),
      hedge _ (hF hR) e (Or.inl rfl), ⟨e, by rw [one_mul], Or.inr ?_⟩⟩
    · rw [happ, hea, hone, homologyHom_tail, turn, classA, homologyHom_turn]
      simp
    · rw [he, hs, ← map_mul, ← map_mul, (exchange_mul_first n).2.2.1, (alpha_turn_one n).2]
  refine
    { preserves := fun k u v => ?_
      fixes := fun x hx => ?_
      pair := ?_
      orth := ?_
      one := ?_
      orbit_zero := fun w h h0 => ?_
      orbit_one := fun w h => ?_
      stab_zero := fun x hx h => ?_
      stab_one := fun x hx h => ?_
      symm_zero := ⟨1, one_mem _, by rw [mul_one, hee]; exact one_mem _⟩
      symm_one := ⟨1, one_mem _, by
        rw [mul_one, hs, ← map_mul]; exact (mem_baseStabiliser (one_mem _)).2⟩
      closes_isotropic := fun v w ht hv hw hvw => ?_
      closes_mixed := fun v w ht hv hw hvw => ?_
      closes_add := fun v h h0 => ?_ }
  · obtain ⟨θ, rfl⟩ := hπ.surjective k
    rw [hρ, omega_homologyHom]
  · obtain ⟨φ, hφ, rfl | rfl⟩ := hπ.exists_eq_of_mem hx
    · exact Or.inl (by rw [hone, homologyHom_fixingGroup hφ])
    · refine Or.inr ?_
      rw [happ, hone, hone, homologyHom_flip, neg_zero,
        show withHandle (-1) 0 (0 : Vec (n + 1)) = -classA (n + 1) by simp [neg_withHandle],
        map_neg, homologyHom_fixingGroup hφ, neg_neg]
  · rw [hea]
    exact isBasisPair_single (a := .inl 0) (b := .inl (Fin.succ 0)) rfl rfl rfl rfl
  · rw [hea]; simp [a, omega_withHandle]
  · rw [hsa]; simp [a, omega_withHandle]
  · obtain ⟨φ, hφ, hφw⟩ := exists_fixing_map_zero h h0
    exact ⟨π φ, hF hφ, Or.inl (by rw [happ, hea, hone, hφw])⟩
  · rcases (abs_eq zero_le_one).1 h with h | h
    · obtain ⟨φ, hφ, hφw⟩ := exists_fixing_map_one h
      exact ⟨π φ, hF hφ, Or.inl (by rw [happ, hsa, hone, hφw])⟩
    · obtain ⟨φ, hφ, hφw⟩ := exists_fixing_map_one (w := -w) (by rw [map_neg, h]; rfl)
      exact ⟨π φ, hF hφ, Or.inr (by rw [happ, hsa, hone, hφw, neg_neg])⟩
  · rw [happ, hea] at h
    exact hπ.exchange_stab hρ hx h
  · rw [happ, hsa] at h
    exact hπ.turn_stab hρ hx h
  · rcases n with _ | m
    · exfalso
      obtain ⟨φ, hφ, hφv⟩ := exists_fixing_map_zero ht.pair_left hv
      obtain ⟨c, q, u, hu⟩ := exists_withHandle (homologyHom 2 φ⁻¹ w)
      obtain ⟨r, t, z, rfl⟩ := exists_withHandle u
      have hv' := homologyHom_inv_eq hφv
      have ha' : homologyHom 2 φ⁻¹ a = a := homologyHom_fixingGroup (inv_mem hφ)
      have h1 := omega_homologyHom φ⁻¹ a w
      have h2 := omega_homologyHom φ⁻¹ v w
      rw [ha', hu, hw] at h1
      rw [hv', hu, hvw] at h2
      obtain rfl : q = 0 := by simpa [a, omega_withHandle] using h1
      obtain rfl : t = 0 := by simpa [omega_withHandle] using h2
      obtain rfl : z = 0 := Subsingleton.elim _ _
      obtain ⟨f, k, l, -, -, hl1, hl2, hl3⟩ := isBasisTriple_homologyHom ht φ⁻¹
      rw [ha'] at hl1
      rw [hv'] at hl2
      rw [hu, show withHandle c 0 (withHandle r 0 (0 : Vec 0)) =
        c • a + r • withHandle 0 0 (classA 0) by
          simp only [a, smul_withHandle, withHandle_add, smul_zero, mul_zero, add_zero, mul_one,
            zero_add], map_add, map_smul, map_smul, hl1, hl2] at hl3
      simp at hl3
    · obtain ⟨φ, hφ, hφv, hφw⟩ := exists_fixing_map_isotropic ht hv hw hvw
      have hE := tail_mem_fixingGroup (gamma_exchange_mem_twistGroup m).2
      have h : Closes ρ A e s a ((1 : G) : G ⧸ A) (withHandle 0 0 (classA (m + 1)))
          (withHandle 0 0 (withHandle 0 0 (classA m))) := by
        refine ⟨_, _, hover (1 * e) _ (by rw [one_mul, hea]),
          hover (π (tail (m + 2) (exchange 0)) * e) _ ?_, hedge 1 h1A e (Or.inl rfl),
          hedge _ (hF hE) e (Or.inl rfl),
          ⟨e * π (tail (m + 2) (exchange 0)), ?_, Or.inl ?_⟩⟩
        · rw [happ, hea, hone, homologyHom_tail]
          simp only [classA]
          rw [← withHandle_zero_zero (n := m), homologyHom_exchange]
        · rw [one_mul, QuotientGroup.eq]
          simpa [mul_assoc] using inv_mem (hF hE)
        · rw [QuotientGroup.eq]
          have h3 : 0 + (2 + 1) ≤ m + 2 + 1 := by omega
          have e3 : ∀ (i : Fin 2) (j : Fin (m + 2)), (i : ℕ) = (j : ℕ) →
              window h3 (exchange i) = exchange j := fun i j hij => by
            rw [window_exchange]; exact congrArg _ (Fin.ext (by simpa using hij))
          have hb := congrArg (fun x => π (window h3 x)) exchange_braid
          simp only [map_mul, e3 0 0 rfl, e3 1 1 (by simp)] at hb
          rw [he, tail_exchange_blockTwist.1, Fin.succ_zero_eq_one, hb]
          simpa [mul_assoc, tail_exchange_blockTwist.1] using inv_mem (hF hE)
      simpa [hone, hφv, hφw] using h.map (hF hφ)
  · rcases (abs_eq zero_le_one).1 hvw with h | h
    · obtain ⟨φ, hφ, hφv, hφw⟩ := exists_fixing_map_mixed ht.pair_left hv hw h
      simpa [hone, hφv, hφw] using hstd.map (hF hφ)
    · obtain ⟨φ, hφ, hφv, hφw⟩ := exists_fixing_map_mixed (w := -w) ht.pair_left hv
        (by rw [map_neg, hw, neg_zero]) (by rw [map_neg, h]; rfl)
      obtain ⟨y, z, hy, hz, h'⟩ := hstd.map (hF hφ)
      rw [hone, hφv] at hy
      rw [hone, hφw] at hz
      exact ⟨y, z, hy, by simpa using hz.neg, h'⟩
  · obtain ⟨φ, hφ, hφv⟩ := exists_fixing_map_zero h h0
    obtain ⟨q, hq, r, hr, htri⟩ := hπ.triangle
    rw [map_mul, map_mul, map_inv, map_mul, ← he] at htri
    set u := π (handlePushB n) with hu
    have huA : u ∈ A := hF mem_fixingGroup.2.2
    have hsum : Closes ρ A e s a ((1 : G) : G ⧸ A) (withHandle 0 0 (classA n))
        (withHandle (-1) 0 (classA n)) := by
      refine ⟨_, _, hover (1 * e) _ (by rw [one_mul, hea]), hover (u * e) _ ?_,
        hedge 1 h1A e (Or.inl rfl), hedge _ huA e (Or.inl rfl),
        ⟨e * (q * u), ?_, Or.inl ?_⟩⟩
      · rw [happ, hea, hone, classA, homologyHom_handlePushB]; simp
      · rw [one_mul, QuotientGroup.eq]
        simpa [mul_assoc] using inv_mem (mul_mem hq huA)
      · rw [QuotientGroup.eq]
        have e1 : u * e = e * (q * u) * e * r := by
          calc u * e = e * (e⁻¹ * u * e) := by group
            _ = _ := by rw [htri]; simp only [mul_assoc]
        rw [e1, inv_mul_cancel_left]
        exact hr
    have hJ := hsum.map (mem_baseStabiliser (φ := (1 : wordStabilizer (n + 2))) (one_mem _)).2
    rw [hone, hone, homologyHom_flip, homologyHom_flip, neg_zero, neg_neg] at hJ
    have := hJ.map (hF hφ)
    rw [hone, hone, hφv, withHandle_eq_add, map_add, map_smul, one_smul,
      homologyHom_fixingGroup hφ, show behindVec (classA n) = withHandle 0 0 (classA n) from rfl,
      hφv] at this
    exact this

/-- **Everything acting trivially on the classes dies.** -/
theorem map_eq_one {θ : wordStabilizer (n + 2)} (hθ : homologyHom (n + 2) θ = 1) : π θ = 1 := by
  let ρ : G →* (Vec (n + 2) ≃ₗ[ℤ] Vec (n + 2)) :=
    π.liftOfSurjective hπ.surjective ⟨homologyHom (n + 2), hπ.ker_le⟩
  have hρ : ∀ φ, ρ (π φ) = homologyHom (n + 2) φ :=
    π.liftOfRightInverse_comp_apply _ _ ⟨homologyHom (n + 2), hπ.ker_le⟩
  let A := baseStabiliser π
  let W : Subgroup G := A ⊔ Subgroup.closure {π (exchange 0), π (turn 0)}
  have hes : ∀ f, (f = exchange 0 ∨ f = turn (0 : Fin (n + 2))) → π f ∈ W := fun f hf =>
    Subgroup.mem_sup_right (Subgroup.subset_closure (by rcases hf with rfl | rfl <;> simp))
  have hmem : ∀ f ∈ fixingGroup n, f ∈ W.comap π := fun f hf =>
    Subgroup.mem_sup_left (mem_baseStabiliser hf).1
  have hW : W.comap π = ⊤ := by
    obtain ⟨hA, hG⟩ := twists_mem_twistGroup n
    refine eq_top_of_twists _ (fun i => ?_) (fun k => ?_) fun p h hp => ?_
    · induction i using Fin.cases with
      | zero =>
        refine ⟨hmem _ mem_fixingGroup.1, ?_⟩
        rw [beta_zero_eq (n + 1)]
        exact mul_mem (mul_mem (hmem _ mem_fixingGroup.1) (hes _ (Or.inr rfl)))
          (hmem _ mem_fixingGroup.1)
      | succ i =>
        rw [← (tail_alpha_beta i).1, ← (tail_alpha_beta i).2]
        exact ⟨hmem _ (tail_mem_fixingGroup (hA i).1), hmem _ (tail_mem_fixingGroup (hA i).2)⟩
    · induction k using Fin.cases with
      | zero =>
        refine ⟨?_, hes _ (Or.inl rfl)⟩
        have := mul_mem (hmem _ (mem_fixingGroup (n := n)).2.1)
          (inv_mem (hmem _ (tail_mem_fixingGroup (alpha_beta_mem_twistGroup n).1)))
        rwa [handlePushA_eq, ← (alpha_turn_one n).1, mul_inv_cancel_right] at this
      | succ k =>
        obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
        rw [← tail_gamma k, ← tail_exchange_blockTwist.1 k]
        exact ⟨hmem _ (tail_mem_fixingGroup (hG k).1), hmem _ (tail_mem_fixingGroup (hG k).2)⟩
    · rw [Subgroup.mem_comap, hπ.block]; exact one_mem _
  have hθW : π θ ∈ W := (show θ ∈ W.comap π by rw [hW]; trivial)
  have hθA : π θ ∈ A := (hπ.isEdgeSystem hρ).mem_of_apply_eq (fun v => MoritaCore.omega_self v)
    (by rw [Module.finrank_pi]; simp; omega) exists_omega_eq hθW
    (Or.inl (by rw [hρ, hθ]; rfl))
  obtain ⟨φ, hφ, h | h⟩ := hπ.exists_eq_of_mem hθA
  · rw [h]
    exact hπ.fixing φ hφ (by rw [← hρ, ← h, hρ, hθ])
  · exfalso
    have h' := congrArg (fun x => ρ x (classA (n + 1))) h
    simp only [map_mul ρ, hρ, hθ] at h'
    rw [LinearEquiv.mul_apply, homologyHom_flip, neg_zero] at h'
    rw [show withHandle (-1) 0 (0 : Vec (n + 1)) = -classA (n + 1) by simp [neg_withHandle],
      map_neg, homologyHom_fixingGroup hφ] at h'
    have := congrFun h' (.inl 0)
    simp [withHandle] at this

end IsEdgeQuotient

end FiniteTypeFoundations.JohnsonKernel

end
