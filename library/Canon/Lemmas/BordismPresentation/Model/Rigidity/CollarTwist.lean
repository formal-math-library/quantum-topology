/-
A homeomorphism of the square spread over a collar.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Spreading a homeomorphism of the square over a collar

Let `e : [0, 1] × K → S` be a collar in a compact space, open below the height one.  A
homeomorphism of the square, with coordinates `(t, τ)`, which fixes the edge `τ = 1` acts on
`[0, 1] × S` line by line inside the collar and fixes the other points.

## Main results

* `BordismPresentation.Rigidity.exists_homeomorph_collarTwist`: the homeomorphism.
* `BordismPresentation.Rigidity.exists_homeomorph_collarTwist₂`: two of them in disjoint collars.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Rigidity

variable {S K K' : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [TopologicalSpace K]
  [CompactSpace K] [TopologicalSpace K'] [CompactSpace K']

/-- The part of a collar below the height one. -/
def lowPart (e : I × K → S) : Set S := e '' {p | p.1 ≠ 1}

omit [TopologicalSpace S] [CompactSpace S] [T2Space S] [TopologicalSpace K] [CompactSpace K] in
/-- A point of a collar lies in the lower part exactly below the height one. -/
theorem mem_lowPart_iff {e : I × K → S} (he : Injective e) (p : I × K) :
    e p ∈ lowPart e ↔ p.1 ≠ 1 :=
  he.mem_set_image

/-- A continuous map of the square fixed on the edge `τ = 1`, spread over a collar. -/
theorem exists_map_collarTwist {e : I × K → S} (hec : Continuous e) (he : Injective e)
    (ho : IsOpen (lowPart e)) {g : I × I → I × I} (hg : Continuous g)
    (hg1 : ∀ t, g (t, 1) = (t, 1)) :
    ∃ H : I × S → I × S, Continuous H ∧
      (∀ t τ x, H (t, e (τ, x)) = ((g (t, τ)).1, e ((g (t, τ)).2, x))) ∧
      ∀ t p, p ∉ lowPart e → H (t, p) = (t, p) := by
  have : CompactSpace ↥((lowPart e)ᶜ) := isCompact_iff_compactSpace.1 ho.isClosed_compl.isCompact
  let P : (I × K) ⊕ ↥((lowPart e)ᶜ) → S := Sum.elim e Subtype.val
  have hPc : Continuous P := hec.sumElim continuous_subtype_val
  have hPs : Surjective P := fun p => by
    by_cases hp : p ∈ lowPart e
    · obtain ⟨q, -, rfl⟩ := hp
      exact ⟨.inl q, rfl⟩
    · exact ⟨.inr ⟨p, hp⟩, rfl⟩
  let h : I × ((I × K) ⊕ ↥((lowPart e)ᶜ)) → I × S := fun q =>
    Sum.elim (fun c => ((g (q.1, c.1)).1, e ((g (q.1, c.1)).2, c.2))) (fun c => (q.1, c.1)) q.2
  have hh : Continuous h := by
    have e' : h = Sum.elim (fun c : I × (I × K) =>
        ((g (c.1, c.2.1)).1, e ((g (c.1, c.2.1)).2, c.2.2)))
        (fun c : I × ↥((lowPart e)ᶜ) => (c.1, (c.2 : S))) ∘ Homeomorph.prodSumDistrib := by
      funext q
      rcases q with ⟨t, c | c⟩ <;> rfl
    rw [e']
    refine (Continuous.sumElim ?_ (by fun_prop)).comp (Homeomorph.continuous _)
    have hgc : Continuous fun c : I × (I × K) => g (c.1, c.2.1) :=
      hg.comp (continuous_fst.prodMk continuous_snd.fst)
    exact hgc.fst.prodMk (hec.comp (hgc.snd.prodMk continuous_snd.snd))
  have hfac : FactorsThrough h (Prod.map id P) := by
    rintro ⟨t, c⟩ ⟨t', c'⟩ hcc
    obtain ⟨rfl, hP⟩ : t = t' ∧ P c = P c' := Prod.ext_iff.1 hcc
    have key : ∀ (d : I × K) (z : ↥((lowPart e)ᶜ)), e d = z →
        h (t, .inl d) = h (t, .inr z) := fun d z hdz => by
      have h1 : d.1 = 1 := by
        by_contra hd
        exact z.2 (hdz ▸ (mem_lowPart_iff he d).2 hd)
      show ((g (t, d.1)).1, e ((g (t, d.1)).2, d.2)) = (t, (z : S))
      rw [h1, hg1]
      show (t, e (1, d.2)) = _
      rw [← hdz, ← h1]
    rcases c with c | c <;> rcases c' with c' | c' <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr] at hP
    · rw [he hP]
    · exact key c c' hP
    · exact (key c' c hP.symm).symm
    · rw [Subtype.ext hP]
  have hq : IsQuotientMap (Prod.map id P : I × ((I × K) ⊕ ↥((lowPart e)ᶜ)) → _) :=
    IsQuotientMap.of_compact_t2 (continuous_id.prodMap hPc) (surjective_id.prodMap hPs)
  have hv : ∀ c, extend (Prod.map id P) h id (Prod.map id P c) = h c := hfac.extend_apply id
  exact ⟨extend (Prod.map id P) h id, hq.continuous_iff.2 (hh.congr fun c => (hv c).symm),
    fun t τ x => hv (t, .inl (τ, x)), fun t p hp => hv (t, .inr ⟨p, hp⟩)⟩

/-- **A homeomorphism of the square spread over a collar.** -/
theorem exists_homeomorph_collarTwist {e : I × K → S} (hec : Continuous e) (he : Injective e)
    (ho : IsOpen (lowPart e)) (G : I × I ≃ₜ I × I) (hG : ∀ t, G (t, 1) = (t, 1)) :
    ∃ H : I × S ≃ₜ I × S,
      (∀ t τ x, H (t, e (τ, x)) = ((G (t, τ)).1, e ((G (t, τ)).2, x))) ∧
      ∀ t p, p ∉ lowPart e → H (t, p) = (t, p) := by
  have hG' : ∀ t, G.symm (t, 1) = (t, 1) := fun t => G.injective (by simp [hG])
  obtain ⟨H, hH, hHe, hHo⟩ := exists_map_collarTwist hec he ho G.continuous hG
  obtain ⟨K', hK, hKe, hKo⟩ := exists_map_collarTwist hec he ho G.symm.continuous hG'
  have key : ∀ {A B : I × S → I × S} {a b : I × I → I × I}, (∀ p, b (a p) = p) →
      (∀ t τ x, A (t, e (τ, x)) = ((a (t, τ)).1, e ((a (t, τ)).2, x))) →
      (∀ t p, p ∉ lowPart e → A (t, p) = (t, p)) →
      (∀ t τ x, B (t, e (τ, x)) = ((b (t, τ)).1, e ((b (t, τ)).2, x))) →
      (∀ t p, p ∉ lowPart e → B (t, p) = (t, p)) → ∀ z, B (A z) = z := by
    rintro A B a b hab hA hA' hB hB' ⟨t, p⟩
    by_cases hp : p ∈ lowPart e
    · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hp
      rw [hA, hB, Prod.mk.eta, hab]
    · rw [hA' t p hp, hB' t p hp]
  exact ⟨⟨⟨H, K', key G.symm_apply_apply hHe hHo hKe hKo,
    key G.apply_symm_apply hKe hKo hHe hHo⟩, hH, hK⟩, hHe, hHo⟩

/-- **Two homeomorphisms of the square spread over disjoint collars.** -/
theorem exists_homeomorph_collarTwist₂ {e : I × K → S} {e' : I × K' → S} (hec : Continuous e)
    (hec' : Continuous e') (he : Injective e) (he' : Injective e') (ho : IsOpen (lowPart e))
    (ho' : IsOpen (lowPart e')) (hd : ∀ p q, e p ≠ e' q) (G G' : I × I ≃ₜ I × I)
    (hG : ∀ t, G (t, 1) = (t, 1)) (hG' : ∀ t, G' (t, 1) = (t, 1)) :
    ∃ H : I × S ≃ₜ I × S,
      (∀ t τ x, H (t, e (τ, x)) = ((G (t, τ)).1, e ((G (t, τ)).2, x))) ∧
      (∀ t τ x, H (t, e' (τ, x)) = ((G' (t, τ)).1, e' ((G' (t, τ)).2, x))) ∧
      ∀ t p, p ∉ lowPart e → p ∉ lowPart e' → H (t, p) = (t, p) := by
  obtain ⟨A, hA, hA'⟩ := exists_homeomorph_collarTwist hec he ho G hG
  obtain ⟨B, hB, hB'⟩ := exists_homeomorph_collarTwist hec' he' ho' G' hG'
  have h₁ : ∀ q, e' q ∉ lowPart e := fun q ⟨p, _, hp⟩ => hd p q hp
  have h₂ : ∀ p, e p ∉ lowPart e' := fun p ⟨q, _, hq⟩ => hd p q hq.symm
  refine ⟨A.trans B, fun t τ x => ?_, fun t τ x => ?_, fun t p hp hp' => ?_⟩
  · show B (A _) = _
    rw [hA, hB' _ _ (h₂ _)]
  · show B (A _) = _
    rw [hA' t _ (h₁ _), hB]
  · show B (A _) = _
    rw [hA' t p hp, hB' t p hp']

end BordismPresentation.Rigidity
