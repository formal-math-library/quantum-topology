import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxModule
import Canon.Lemmas.KhovanovStudies.WebsterCapScalar.AsymmetricParameters
import Canon.Lemmas.FurtherNotions.WebsterBox.Faithful
import Canon.Lemmas.RootSystem.LongestWords

/-!
# The scalar of a loop under a cap

Webster's Lemma 7.16 says that in `K̃` a black strand which passes under a cap and back is a scalar
times the straight strand. This holds for `FoamCat.Webster.capScalar` and for no other scalar. In
the printed one, as we read it, the two indices of the coefficients of the parameters are exchanged,
and the lemma formalised in this way fails in Lean when these coefficients are not symmetric.

## Main definitions

* `FoamCat.Webster.Stendhal.capLoop`: the strand that passes under the cap and back.

## Main results

* `FoamCat.Webster.Stendhal.capTensor_one_notMem`: no cap is zero in `K̃`.
* `FoamCat.Webster.Stendhal.capTensor_capLoop_sub_mem_iff`: the scalar of a loop is unique.
* `FoamCat.Webster.Stendhal.exists_capTensor_capLoop_sub_printed_notMem`: the printed scalar
  fails, as we read it, for `𝔰𝔩₃`.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FoamCat.Webster.Stendhal

open FurtherTheory.Webster FloerLinks.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {ν : Multiset I}

variable (C Q w) in
/-- The black strand on the right of the maximum at `p` passes under the cap to its left, where the
maximum is at `q`, and back. -/
def capLoop (p q : CapPlace lamPlus j ν) :
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  redAt Q lamPlus j.succ *
      ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
        fun i => crossAt Q lamPlus (p.pos + i)).prod *
      redAt Q lamPlus j.castSucc * capIdem C Q w q *
    (redAt Q lamPlus j.castSucc *
      ((List.range (Multiset.card (capContent C w lamPlus j))).map
        fun i => crossAt Q lamPlus (p.pos + i)).prod *
      redAt Q lamPlus j.succ * capIdem C Q w p)

variable [Fact (IsParameterPolynomials C Q)]

/-- No cap is zero in `K̃`. -/
theorem capTensor_one_notMem (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) (x : CapPlace lamPlus j ν) :
    capTensor C Q w 1 x 1 ∉ stendhalCapIdeal C Q D w lamPlus j ν := by
  intro h
  have h1 := (FurtherNotions.Webster.capTensor_insertDiagram_mem_iff (D := D) hw hdual x 1).1
    (by rwa [map_one])
  rw [boxElement_eq_zero_iff, map_one, map_one, TensorProductAlgebra.flip_one] at h1
  have key : ∀ mu, mu = dualWeight C w (lamPlus j.castSucc) →
      (1 : Block C Q w (lamPlus j.castSucc) mu) ∉
        Submodule.span (Block C Q w (lamPlus j.castSucc) mu)
          (killed C Q D w (lamPlus j.castSucc) mu : Set (Block C Q w (lamPlus j.castSucc) mu)) := by
    rintro _ rfl h2
    refine boxElt_notMem_killedSpan C Q D w (lamPlus j.castSucc)
      (CartanDatum.IsLongestWord.isFiniteType C hw) hw ?_
    have h3 := Ideal.mul_mem_left (killedSpan C Q D w (lamPlus j.castSucc))
      (boxElt C Q w (lamPlus j.castSucc)) h2
    rwa [mul_one] at h3
  exact key _ hdual h1

/-- **The scalar of a loop under a cap** (Webster, Lemma 7.16): in `K̃` a strand that passes under
the cap and back is `t` times the straight strand exactly for `t = capScalar`. -/
theorem capTensor_capLoop_sub_mem_iff (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) {p q : CapPlace lamPlus j ν}
    (hpq : p.triple = q.triple) {b : Fin (Multiset.card ν)} (hp : p.Passes q b) {t : k} :
    capTensor C Q w 1 p (capLoop C Q w p q) - t • capTensor C Q w 1 p 1 ∈
      stendhalCapIdeal C Q D w lamPlus j ν ↔ t = capScalar C Q w lamPlus j (p.triple.seq b) := by
  set s := capScalar C Q w lamPlus j (p.triple.seq b)
  have hs : capTensor C Q w 1 p (capLoop C Q w p q) - s • capTensor C Q w 1 p 1 ∈
      stendhalCapIdeal C Q D w lamPlus j ν := by
    obtain ⟨R, L, hRL, hR, hL⟩ : ∃ R L, capLoop C Q w p q = R * L ∧
        capTensor C Q w 1 p R - capTensor C Q w 1 q 1 ∈ stendhalCapIdeal C Q D w lamPlus j ν ∧
        capTensor C Q w 1 q L - s • capTensor C Q w 1 p 1 ∈
          stendhalCapIdeal C Q D w lamPlus j ν := by
      refine ⟨_, _, rfl, Ideal.subset_span ?_, Ideal.subset_span ?_⟩
      · have h := IsStendhalCapRelation.fromRight (C := C) (Q := Q) (D := D) (w := w) p q b
          hpq.symm hp 1
        rwa [map_one, map_one, one_mul] at h
      · have h := IsStendhalCapRelation.fromLeft (C := C) (Q := Q) (D := D) (w := w) q p b hpq hp 1
        rwa [map_one, map_one, one_mul, ← hpq] at h
    have h := add_mem (capTensor_sub_mem_mul hR 1 L) hL
    rwa [mul_one, one_mul, sub_add_sub_cancel, ← hRL] at h
  refine ⟨fun h => ?_, fun h => h ▸ hs⟩
  by_contra hne
  have h1 := Submodule.smul_of_tower_mem (stendhalCapIdeal C Q D w lamPlus j ν) (s - t)⁻¹
    (sub_mem h hs)
  rw [sub_sub_sub_cancel_left, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hne)),
    one_smul] at h1
  exact capTensor_one_notMem hw hdual p h1

open KhovanovStudies.WebsterCapScalar in
/-- **Lemma 7.16, as we read and formalise it, fails in Lean**: for `𝔰𝔩₃`, the parameters `u + b v` with `b ≠ 0, 1` and a
strand of label `0` at the cap of `ω₁`, a loop is not the straight strand times the printed
`(-1) ^ g₀ t₁₀ ^ g₁ = -t₁₀`. -/
theorem exists_capTensor_capLoop_sub_printed_notMem {b : k} (h1 : b ≠ 1)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 2) (asymmetricDatum b))] :
    ∃ p q : CapPlace (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℕ) 0 ({0} : Multiset (Fin 2)),
      p.triple = q.triple ∧ p.Passes q 0 ∧
        capTensor (CartanDatum.typeA 2) (asymmetricDatum b) [0, 1, 0] 1 p
              (capLoop (CartanDatum.typeA 2) (asymmetricDatum b) [0, 1, 0] p q) -
            (-(asymmetricDatum b 1 0).coeff (Finsupp.single 0 1)) •
              capTensor (CartanDatum.typeA 2) (asymmetricDatum b) [0, 1, 0] 1 p 1 ∉
          stendhalCapIdeal (CartanDatum.typeA 2) (asymmetricDatum b) D [0, 1, 0]
            ![![1, 0], ![0, 1]] 0 ({0} : Multiset (Fin 2)) := by
  let Q := asymmetricDatum b
  let C := CartanDatum.typeA 2
  let w : List (Fin 2) := [0, 1, 0]
  let lamPlus : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  let s : StendhalTriple (lamPlus ∘ gapSkip 0) ({0} : Multiset (Fin 2)) :=
    ⟨seqOfList [0] rfl, ⟨Fin.elim0, fun i => i.elim0⟩⟩
  have hplace : ∀ n ≤ 1, ∃ x : CapPlace lamPlus 0 ({0} : Multiset (Fin 2)),
      x.triple = s ∧ x.pos = n := fun n hn =>
    exists_capPlace s (by simpa using hn) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨p, hps, hp⟩ := hplace 0 zero_le_one
  obtain ⟨q, hqs, hq⟩ := hplace 1 le_rfl
  refine ⟨p, q, hps.trans hqs.symm, ⟨hp, hq⟩, fun h => ?_⟩
  have h2 := (capTensor_capLoop_sub_mem_iff CartanDatum.isLongestWord_typeA_two (by decide)
    (hps.trans hqs.symm) (b := ⟨0, by simp⟩) ⟨hp, hq⟩).1 h
  have hb : p.triple.seq.1 ⟨0, by simp⟩ = 0 := by rw [hps]; rfl
  have e : capContent C w lamPlus 0 = ({0, 1} : Multiset (Fin 2)) := by decide
  rw [hb, capScalar, e] at h2
  exact h1 (by simpa [Q, C, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
    (coeff_asymmetricDatum b).1, (coeff_asymmetricDatum b).2] using h2)

end FoamCat.Webster.Stendhal

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
