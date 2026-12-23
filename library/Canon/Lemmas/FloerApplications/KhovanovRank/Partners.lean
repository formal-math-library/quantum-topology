/-
Lemmas only: partners of combinations of pair operators and their common kernel.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CliffordKoszul
import Canon.Lemmas.FloerApplications.KhovanovRank.PairModel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NoncommRing

/-!
# Operators with partners

Combinations of pair operators whose coefficient vectors are isotropic and dual to others have
partners (`FarFloer.KhovanovRank.PairSystem.hasPartners`).  Over a field operators with partners
cut the dimension in half one after the other (`FarFloer.KhovanovRank.finrank_common_kernel`),
and in a ring a perturbation of them by central square-zero elements is undone by a conjugation
(`FarFloer.KhovanovRank.exists_conjugation`).
-/

open Finset Matrix Module

namespace FarFloer.KhovanovRank

/-- Independent vectors have dual ones. -/
theorem exists_dual_family {K : Type*} [Field K] {E J : Type*} [Fintype E] [DecidableEq E]
    [Fintype J] (M : E → J → K)
    (h : ∀ lam : E → K, (∀ j, ∑ e, lam e * M e j = 0) → lam = 0) :
    ∃ N : E → J → K, ∀ e f, ∑ j, M e j * N f j = if e = f then 1 else 0 := by
  classical
  obtain ⟨G, hG⟩ := (Matrix.vecMulLinear (Matrix.of M)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun lam hlam => h lam fun j => congrFun hlam j)
  refine ⟨fun f j => G (Pi.single j 1) f, fun e f => ?_⟩
  have hM : (fun j => M e j) = ∑ j, M e j • (Pi.single j 1 : J → K) := by
    funext j
    simp [Pi.single_apply]
  have := congrFun (LinearMap.congr_fun hG (Pi.single e (1 : K))) f
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul,
    show (Matrix.of M).row e = fun j => M e j from rfl, hM, map_sum] at this
  simpa [Pi.single_apply, eq_comm, map_smul] using this

namespace PairSystem

variable {K : Type*} [CommRing K] [CharP K 2] {ι B : Type*} [Fintype ι] [Fintype B]
  [DecidableEq B] (S : PairSystem ι B K)

/-- Combinations with zero bilinear form commute. -/
theorem element_comm {a b a' b' : ι → K} (h : ∑ i, (a i * b' i + b i * a' i) = 0) :
    S.element a b * S.element a' b' = S.element a' b' * S.element a b := by
  have h' := S.element_mul_add a b a' b'
  rw [h, zero_smul] at h'
  rw [eq_neg_of_add_eq_zero_left h', neg_eq_of_add_eq_zero_left (add_self _)]

/-- **Isotropic combinations with dual ones have partners.** -/
theorem hasPartners {r : ℕ} (t : Fin r → K) (a b a' b' : Fin r → ι → K)
    (hq : ∀ e, t e * t e + ∑ i, a e i * b e i = 0)
    (hB : ∀ e f, e ≠ f → ∑ i, (a e i * b f i + b e i * a f i) = 0)
    (hw : ∀ e f, ∑ i, (a e i * b' f i + b e i * a' f i) = if e = f then 1 else 0) :
    HasPartners (fun e => Matrix.mulVecLin (t e • (1 : Matrix B B K) + S.element (a e) (b e)))
      fun e => Matrix.mulVecLin (S.element (a' e) (b' e)) := by
  have hc : ∀ e f, (t e • (1 : Matrix B B K) + S.element (a e) (b e)) *
      (t f • 1 + S.element (a f) (b f)) = (t f • (1 : Matrix B B K) + S.element (a f) (b f)) *
      (t e • 1 + S.element (a e) (b e)) := by
    intro e f
    rcases eq_or_ne e f with rfl | hef
    · rfl
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      S.element_comm (hB e f hef), smul_smul, smul_add, mul_comm (t e)]
    abel
  refine ⟨fun e v => ?_, fun e f v => ?_, fun e v => ?_, fun e f hef v => ?_⟩
  · simp only [mulVecLin_apply, mulVec_mulVec]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul]
    rw [element_mul_self, add_assoc, ← add_assoc (t e • S.element (a e) (b e)), add_self,
      zero_add, ← add_smul, hq, zero_smul, zero_mulVec]
  · simp only [mulVecLin_apply, mulVec_mulVec, hc e f]
  · simp only [mulVecLin_apply, mulVec_mulVec, ← add_mulVec]
    rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, add_add_add_comm,
      add_self, zero_add, element_mul_add, hw, if_pos rfl, one_smul, one_mulVec]
  · simp only [mulVecLin_apply, mulVec_mulVec]
    rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      S.element_comm (by rw [hw, if_neg hef])]

end PairSystem

/-- **A conjugation moving operators by central square-zero elements.** -/
theorem exists_conjugation {A E : Type*} [Ring A] [DecidableEq E] (h2 : ∀ a : A, a + a = 0)
    (x w N : E → A) (hxw : ∀ e, x e * w e + w e * x e = 1)
    (hxw' : ∀ e f, e ≠ f → Commute (x e) (w f)) (hxN : ∀ e f, Commute (x e) (N f))
    (hwN : ∀ e f, Commute (w e) (N f)) (hNN : ∀ e f, Commute (N e) (N f))
    (hN : ∀ e, N e * N e = 0) (s : Finset E) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      (∀ z, (∀ e ∈ s, Commute z (w e) ∧ Commute z (N e)) → Commute U z) ∧
      ∀ e ∈ s, U * x e * V = x e + N e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_mul 1, one_mul 1, fun z _ => Commute.one_left z, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, V, hUV, hVU, hz, hx⟩ := ih
    have hww : (N a * w a) * (N a * w a) = 0 := by
      rw [mul_assoc, ← mul_assoc (w a), (hwN a a).eq, mul_assoc, ← mul_assoc, hN, zero_mul]
    have hP : (1 + N a * w a) * (1 + N a * w a) = 1 := by
      rw [mul_add, add_mul, one_mul, mul_one, add_mul, one_mul, hww, add_zero, add_assoc, h2,
        add_zero]
    refine ⟨(1 + N a * w a) * U, V * (1 + N a * w a), ?_, ?_, fun z hz' => ?_, fun e he => ?_⟩
    · rw [mul_assoc, ← mul_assoc U, hUV, one_mul, hP]
    · rw [mul_assoc, ← mul_assoc (1 + N a * w a), hP, one_mul, hVU]
    · refine ((Commute.one_left z).add_left ?_).mul_left
        (hz z fun e he => hz' e (mem_insert_of_mem he))
      exact ((hz' a (mem_insert_self a s)).2.mul_right (hz' a (mem_insert_self a s)).1).symm
    rw [mul_assoc (1 + N a * w a), mul_assoc (1 + N a * w a), ← mul_assoc (U * x e)]
    rcases mem_insert.1 he with rfl | hes
    · have hU : U * x e * V = x e := by
        rw [(hz (x e) fun f hf => ⟨hxw' e f fun hef => ha (hef ▸ hf), hxN e f⟩).eq, mul_assoc,
          hUV, mul_one]
      have h1 : w e * (x e * (N e * w e)) = N e * (w e * x e * w e) := by
        rw [← mul_assoc (x e), (hxN e e).eq, mul_assoc (N e), ← mul_assoc (w e), (hwN e e).eq,
          mul_assoc, mul_assoc]
      rw [hU]
      calc (1 + N e * w e) * (x e * (1 + N e * w e))
          = x e + (N e * (w e * x e) + x e * (N e * w e)) +
              N e * (w e * (x e * (N e * w e))) := by noncomm_ring
        _ = x e + N e * (x e * w e + w e * x e) + N e * N e * (w e * x e * w e) := by
            rw [h1, ← mul_assoc (N e) (N e), ← mul_assoc (x e), (hxN e e).eq, mul_assoc (N e),
              ← mul_add, add_comm (w e * x e)]
        _ = x e + N e := by rw [hxw, mul_one, hN, zero_mul, add_zero]
    · have hea : e ≠ a := fun h => ha (h ▸ hes)
      have hc : Commute (1 + N a * w a) (x e + N e) := (Commute.one_left _).add_left <| .mul_left
        ((hxN e a).symm.add_right (hNN a e)) ((hxw' e a hea).symm.add_right (hwN a e))
      rw [hx e hes, ← mul_assoc, hc.eq, mul_assoc, hP, mul_one]

/-- **Operators with partners halve the dimension.** -/
theorem finrank_common_kernel {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] : ∀ {r : ℕ} {A w : Fin r → M →ₗ[K] M}, HasPartners A w →
      ∀ N : Submodule K M, (∀ e, ∀ v ∈ N, A e v ∈ N) → (∀ e, ∀ v ∈ N, w e v ∈ N) →
      finrank K ↥(N ⊓ ⨅ e, LinearMap.ker (A e)) * 2 ^ r = finrank K ↥N
  | 0, A, w, _, N, _, _ => by rw [iInf_of_empty, inf_top_eq, pow_zero, mul_one]
  | r + 1, A, w, h, N, hNA, hNw => by
    have hlt : ∀ e : Fin r, e.castSucc ≠ Fin.last r := fun e => (Fin.castSucc_lt_last e).ne
    set a := A (Fin.last r)
    set b := w (Fin.last r)
    set N' := N ⊓ LinearMap.ker a
    have ha : ∀ v, a v = 0 → a (b v) = v := fun v hv => by
      simpa [a, b, hv] using h.partner (Fin.last r) v
    have hker : ∀ v, a (a v) = 0 := h.sq _
    have e : ↥N ≃ₗ[K] ↥N' × ↥N' :=
      { toFun := fun v => (⟨a (b v), hNA _ _ (hNw _ _ v.2), hker _⟩,
          ⟨a v, hNA _ _ v.2, hker _⟩)
        map_add' := fun u v => by ext <;> simp
        map_smul' := fun c v => by ext <;> simp
        invFun := fun p => ⟨(p.1 : M) + b p.2, add_mem p.1.2.1 (hNw _ _ p.2.2.1)⟩
        left_inv := fun v => Subtype.ext (h.partner _ _)
        right_inv := fun p => by
          have h1 : a p.1 = 0 := p.1.2.2
          have h2 : a p.2 = 0 := p.2.2.2
          have h3 : a (b (b p.2)) = 0 := by
            have hp := h.partner (Fin.last r) (b p.2)
            change a (b (b p.2)) + b (a (b p.2)) = b p.2 at hp
            rwa [ha _ h2, add_eq_right] at hp
          ext
          · simp [map_add, ha _ h1, h3]
          · simp [h1, ha _ h2] }
    have hset : N ⊓ ⨅ e, LinearMap.ker (A e) = N' ⊓ ⨅ e : Fin r, LinearMap.ker (A e.castSucc) := by
      ext v
      simp only [N', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]
      exact and_congr_right fun _ => Fin.forall_fin_succ'.trans and_comm
    have ih := finrank_common_kernel (A := A ∘ Fin.castSucc) (w := w ∘ Fin.castSucc)
      ⟨fun i => h.sq _, fun i j => h.comm _ _, fun i => h.partner _,
        fun i j hij => h.comm_partner _ _ (by simpa using hij)⟩ N'
      (fun i v hv => ⟨hNA _ v hv.1, show a (A i.castSucc v) = 0 by
        rw [h.comm, show A (Fin.last r) v = 0 from hv.2, map_zero]⟩)
      (fun i v hv => ⟨hNw _ v hv.1, show a (w i.castSucc v) = 0 by
        rw [h.comm_partner _ _ (hlt i).symm, show A (Fin.last r) v = 0 from hv.2, map_zero]⟩)
    rw [e.finrank_eq, Module.finrank_prod, ← ih, hset, pow_succ]
    simp only [Function.comp_apply]
    ring

end FarFloer.KhovanovRank
