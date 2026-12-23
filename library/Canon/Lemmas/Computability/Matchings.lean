/-
Refutations of an equivalence from refutations on the parts of searchable decompositions.
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# Refutations through decompositions

Suppose the objects of a class have searchable decompositions, and two objects are equivalent
exactly when one of finitely many computed matchings of the parts of two decompositions consists
of equivalent pairs.  If inequivalence of parts has certificates, then so has inequivalence of
the objects: two decompositions and a finite list of certificates for parts, such that every
matching holds a pair that one of them refutes.

## Main results

* `Computability.exists_refutation_of_matchings`.
-/

namespace Computability

variable {ι π κ δ : Type*}

/-- Every matching holds a pair that one of the certificates refutes. -/
def refutesAll (refute : π → κ → Bool) (ms : List (List π)) (l : List κ) : Bool :=
  decide (∀ m ∈ ms, ∃ p ∈ m, ∃ a ∈ l, refute p a = true)

/-- Matchings without a good pair are refuted by finitely many certificates. -/
theorem exists_refutesAll {refute : π → κ → Bool} (ms : List (List π))
    (h : ∀ m ∈ ms, ∃ p ∈ m, ∃ a, refute p a = true) :
    ∃ l, refutesAll refute ms l = true := by
  choose p hp a ha using h
  refine ⟨ms.attach.map fun m => a m.1 m.2, decide_eq_true fun m hm => ⟨p m hm, hp m hm, _, ?_,
    ha m hm⟩⟩
  exact List.mem_map.2 ⟨⟨m, hm⟩, List.mem_attach _ _, rfl⟩

variable [Primcodable ι] [Primcodable π] [Primcodable κ] [Primcodable δ]

/-- The test of a list of certificates against all matchings is primitive recursive. -/
theorem primrec₂_refutesAll {refute : π → κ → Bool} (h : Primrec₂ refute) :
    Primrec₂ (refutesAll refute) := by
  have h1 : PrimrecRel fun (l : List κ) (p : π) => ∃ a ∈ l, refute p a = true :=
    PrimrecRel.exists_mem_list (R := fun (a : κ) (p : π) => refute p a = true)
      (Primrec.eq.comp₂ (h.comp₂ Primrec₂.right Primrec₂.left) (Primrec₂.const true))
  have h2 : PrimrecRel fun (m : List π) (l : List κ) => ∃ p ∈ m, ∃ a ∈ l, refute p a = true :=
    PrimrecRel.exists_mem_list (R := fun (p : π) (l : List κ) => ∃ a ∈ l, refute p a = true)
      (h1.comp₂ Primrec₂.right Primrec₂.left)
  exact (PrimrecRel.forall_mem_list h2).decide

/-- **Refutation through decompositions.**  If the objects of a class have searchable
decompositions, if two objects are equivalent exactly when one of the computed matchings of two
decompositions consists of equivalent pairs, and if inequivalence of pairs has certificates, then
so has inequivalence of the objects. -/
theorem exists_refutation_of_matchings {H : ι → Prop} {R : ι → ι → Prop} {HP : π → Prop}
    {P : π → Prop} {isDec : ι → δ → Bool} {matchings : δ → δ → List (List π)}
    {refute : π → κ → Bool} (hdec : Primrec₂ isDec) (hmatch : Primrec₂ matchings)
    (href : Primrec₂ refute) (hexists : ∀ c, H c → ∃ D, isDec c D = true)
    (hparts : ∀ c d D E, H c → H d → isDec c D = true → isDec d E = true →
      ∀ m ∈ matchings D E, ∀ p ∈ m, HP p)
    (hiff : ∀ c d D E, H c → H d → isDec c D = true → isDec d E = true →
      (R c d ↔ ∃ m ∈ matchings D E, ∀ p ∈ m, P p))
    (hsound : ∀ p a, HP p → refute p a = true → ¬ P p)
    (hcomplete : ∀ p, HP p → ¬ P p → ∃ a, refute p a = true) :
    ∃ no : ι × ι → δ × δ × List κ → Bool, Primrec₂ no ∧
      (∀ c d a, H c → H d → no (c, d) a = true → ¬ R c d) ∧
      ∀ c d, H c → H d → ¬ R c d → ∃ a, no (c, d) a = true := by
  refine ⟨fun q x => isDec q.1 x.1 && (isDec q.2 x.2.1 &&
    refutesAll refute (matchings x.1 x.2.1) x.2.2), ?_, ?_, ?_⟩
  · exact Primrec.and.comp (hdec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.and.comp
        (hdec.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        ((primrec₂_refutesAll href).comp
          (hmatch.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · rintro c d ⟨D, E, l⟩ hc hd ha hR
    simp only [Bool.and_eq_true, refutesAll, decide_eq_true_eq] at ha
    obtain ⟨m, hm, hall⟩ := (hiff c d D E hc hd ha.1 ha.2.1).1 hR
    obtain ⟨p, hp, a, -, hpa⟩ := ha.2.2 m hm
    exact hsound p a (hparts c d D E hc hd ha.1 ha.2.1 m hm p hp) hpa (hall p hp)
  · intro c d hc hd hR
    obtain ⟨D, hD⟩ := hexists c hc
    obtain ⟨E, hE⟩ := hexists d hd
    have hbad : ∀ m ∈ matchings D E, ∃ p ∈ m, ∃ a, refute p a = true := by
      intro m hm
      by_contra! hall
      refine hR ((hiff c d D E hc hd hD hE).2 ⟨m, hm, fun p hp => ?_⟩)
      by_contra hP
      obtain ⟨a, ha⟩ := hcomplete p (hparts c d D E hc hd hD hE m hm p hp) hP
      exact hall p hp a ha
    obtain ⟨l, hl⟩ := exists_refutesAll _ hbad
    exact ⟨(D, E, l), by simp [hD, hE, hl]⟩

end Computability
