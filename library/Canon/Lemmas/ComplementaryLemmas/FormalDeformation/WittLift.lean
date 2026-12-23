import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.WittLift
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Maps from the Witt vectors of a perfect ring to a complete ring

Let `k` be a perfect ring of characteristic `p` and `A` a ring complete for an ideal `I`. Every ring
homomorphism `k → A / I` lifts to exactly one ring homomorphism from the Witt vectors of `k` to `A`.
-/

open ComplementaryLemmas.EllipticDeformation

namespace ComplementaryLemmas.FormalDeformation

variable {p : ℕ} [Fact p.Prime] {k A S : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing A] [CommRing S]

/-- Let `r : A → S` be surjective with a nilpotent kernel. Every homomorphism `k → S` lifts to
exactly one homomorphism from the Witt vectors of `k` to `A`. -/
theorem existsUnique_wittLift_comp {r : A →+* S} (hr : Function.Surjective r)
    (hm : IsNilpotent (RingHom.ker r)) (j : k →+* S) :
    ∃! φ : WittVector p k →+* A, r.comp φ = j.comp WittVector.constantCoeff := by
  let P := RingHom.eqLocus (r.comp (RingHom.fst A k)) (j.comp (RingHom.snd A k))
  let f : P →+* A := (RingHom.fst A k).comp P.subtype
  let q : P →+* k := (RingHom.snd A k).comp P.subtype
  have hfq (x : P) : r (f x) = j (q x) := x.2
  have hq : Function.Surjective q := fun a ↦
    let ⟨b, hb⟩ := hr (j a)
    ⟨⟨(b, a), hb⟩, rfl⟩
  have hker : IsNilpotent (RingHom.ker q) := by
    obtain ⟨n, hn⟩ := hm
    refine ⟨n + 1, eq_bot_iff.2 fun x hx ↦ ?_⟩
    have h1 : q x = 0 := Ideal.pow_le_self n.succ_ne_zero hx
    have h2 : (RingHom.ker q).map f ≤ RingHom.ker r := Ideal.map_le_iff_le_comap.2 fun y hy ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, hfq, (RingHom.mem_ker).1 hy, map_zero]
    have h3 := Ideal.pow_right_mono h2 (n + 1) (Ideal.map_pow f (RingHom.ker q) (n + 1) ▸
      Ideal.mem_map_of_mem f hx)
    rw [pow_succ, hn, Ideal.zero_eq_bot, Ideal.bot_mul, Ideal.mem_bot] at h3
    exact Subtype.ext (Prod.ext h3 h1)
  obtain ⟨ψ, hψ, h⟩ := existsUnique_wittLift (p := p) hq hker
  refine ⟨f.comp ψ, RingHom.ext fun x ↦ ?_, fun φ hφ ↦ ?_⟩
  · exact (hfq (ψ x)).trans (congrArg j (RingHom.congr_fun hψ x))
  · have h1 (x : WittVector p k) : (φ.prod WittVector.constantCoeff) x ∈ P :=
      RingHom.congr_fun hφ x
    rw [← h ((φ.prod WittVector.constantCoeff).codRestrict P h1) (RingHom.ext fun _ ↦ rfl)]
    rfl

/-- **Witt vectors lift uniquely to complete rings.** -/
theorem existsUnique_wittLift_of_isAdicComplete (I : Ideal A) [IsAdicComplete I A]
    (j : k →+* A ⧸ I) : ∃! φ : WittVector p k →+* A,
      (Ideal.Quotient.mk I).comp φ = j.comp WittVector.constantCoeff := by
  let r (n : ℕ) : A ⧸ I ^ (n + 1) →+* A ⧸ I :=
    Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero)
  have hr (n : ℕ) : Function.Surjective (r n) := Ideal.Quotient.factor_surjective _
  have hm (n : ℕ) : IsNilpotent (RingHom.ker (r n)) := by
    refine ⟨n + 1, ?_⟩
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
  choose f hf h using fun n ↦ existsUnique_wittLift_comp (p := p) (hr n) (hm n) j
  have hcomp (n : ℕ) : (Ideal.Quotient.factorPowSucc I (n + 1)).comp (f (n + 1)) = f n :=
    h n _ (RingHom.ext fun x ↦ (Ideal.Quotient.factor_comp_apply
      (Ideal.pow_le_pow_right (n + 1).le_succ) (Ideal.pow_le_self n.succ_ne_zero) _).trans
        (RingHom.congr_fun (hf (n + 1)) x))
  have ha : StrictMono fun n : ℕ ↦ n + 1 := fun _ _ ↦ Nat.succ_lt_succ
  refine ⟨IsAdicComplete.StrictMono.liftRingHom I ha f fun {m} ↦ hcomp m, RingHom.ext fun x ↦
    (congrArg (r 0) (IsAdicComplete.StrictMono.mk_liftRingHom I ha f (fun {m} ↦ hcomp m)
      (n := 0) x)).trans (RingHom.congr_fun (hf 0) x), fun φ hφ ↦
        IsAdicComplete.StrictMono.eq_liftRingHom I ha f (fun {m} ↦ hcomp m) fun n ↦ h n _ hφ⟩

end ComplementaryLemmas.FormalDeformation
