/-
A least bad pattern and its translates are equal or disjoint.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Chords
import Canon.Bridge.Proofs.EquivariantSphere.Colouring
import Canon.Bridge.Proofs.EquivariantSphere.Corner
import Canon.Bridge.Proofs.EquivariantSphere.LeastModDeck

/-!
# The touching lemma modulo translations

Of two least members of a class with exchange one is pushed off the other along a coorientation,
which exists as the complex is colourable. The push costs a square of the distance and a crossing
would gain a linear amount, so none is left, and the two straight traces are equal or disjoint. In
particular this holds for a least member and each of its translates.

## Main results

* `EquivariantSphere.IsLeastMod.chordSet_eq_or_disjoint`: two least patterns of one complex.
* `EquivariantSphere.IsLeastMod.translate_chordSet`: a least pattern and its translates.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {T : Set (Finset V)}
  {C : ∀ K : TetraComplex V, K.Pattern → Prop} {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ}

/-- **The pushed pattern does not cross.** -/
theorem IsLeastMod.eventually_not_crosses (hX : HasExchange C) (hP : IsLeastMod C P t)
    (hQ : IsLeastMod C Q s) (hR : HasNoReturn P) (hR' : HasNoReturn Q)
    {ψ : Finset V × ℤ → ZMod 2} (hψ : ∀ F x, P.IsIncidence F x →
      ψ x + ψ (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ F x z q,
      ¬ Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q := by
  have hw : P.weight = Q.weight :=
    le_antisymm (hP.weight_le K Q hQ.mem) (hQ.weight_le K P hP.mem)
  have hm : energy Q s = energy P t := le_antisymm (hQ.energy_le K P t hP.mem hP.placing hw)
    (hP.energy_le K Q s hQ.mem hQ.placing hw.symm)
  obtain ⟨B, hB⟩ := energy_add_le hR' hQ.placing.weak (push P t s ψ)
  obtain ⟨d₁, hd₁, hd₁', hsep₁⟩ := exists_isSeparated hR hP.placing fun _ => 0
  obtain ⟨d₂, hd₂, -, hsep₂⟩ := exists_isSeparated hR' hQ.placing (push P t s ψ)
  have hd : 0 < min d₁ d₂ := lt_min hd₁ hd₂
  filter_upwards [hQ.placing.eventually_add (push P t s ψ),
    eventually_noCommonPlace (Q := Q) (s := s) hP.placing ψ,
    nhdsWithin_le_nhds hB,
    eventually_lt_saving hR hR' hP.placing hQ.placing hψ ((max B 0 + 1) / min d₁ d₂),
    nhdsWithin_le_nhds hsep₁, nhdsWithin_le_nhds hsep₂,
    self_mem_nhdsWithin] with η hpl hno hen hsave hs₁ hs₂ (hη : 0 < η) F x z q hq
  have hg : 0 < η ^ 2 * (max B 0 + 1) := by positivity
  have hbound : IsGainBound P t Q (fun w => s w + η * push P t s ψ w)
      (η ^ 2 * (max B 0 + 1)) :=
    isGainBound_of_saving hP.placing hpl
      (fun F x z hx hz h h' a ha b hb => (min_le_left d₁ d₂).trans
        (by simpa using hs₁ F x z hx hz h h' a ha b hb))
      (fun F x z hx hz h h' a ha b hb => (min_le_right _ _).trans
        (hs₂ F x z hx hz h h' a ha b hb))
      hd ((min_le_left _ _).trans hd₁') hg fun F x z p hp => by
        have := mul_le_mul_of_nonneg_left (hsave F x z p hp).le hd.le
        rwa [mul_div_assoc', mul_div_cancel₀ _ hd.ne'] at this
  have hgen : ∀ x ∈ P.pts, ∀ z ∈ Q.pts,
      place t x ≠ place (fun w => s w + η * push P t s ψ w) z := fun x hx z hz e =>
    let ⟨he, hts⟩ := (place_eq_iff hP.placing hpl hx hz).1 e
    hno x hx z hz he hts
  obtain ⟨M, R, r, hRC, hr, h⟩ := hX K K P t Q _ hP.mem hQ.mem hP.placing hpl hR hR' hgen
    ⟨F, x, z, q, hq⟩ _ hbound
  rw [← hw, max_self] at h
  rcases h with h | ⟨hwle, hle⟩
  · exact h.not_ge (hP.weight_le M R hRC)
  have hzero : ∑ p ∈ Q.pts, push P t s ψ p * gradient Q s p = 0 := Finset.sum_eq_zero fun p hp =>
    mul_eq_zero_of_right _ (hQ.gradient_eq_zero hR' hp)
  rw [hzero, mul_zero, add_zero, hm] at hen
  have hmax : max (energy P t) (energy Q fun w => s w + η * push P t s ψ w) ≤
      energy P t + η ^ 2 * max B 0 := max_le (le_add_of_nonneg_right (by positivity))
    (hen.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg η)) _))
  have hlow := hP.energy_le M R r hRC hr (le_antisymm hwle (hP.weight_le M R hRC))
  nlinarith [pow_pos hη 2]

/-- **Two least patterns of one complex** have equal or disjoint straight traces. -/
theorem IsLeastMod.chordSet_eq_or_disjoint (hcol : IsColourable T) (hX : HasExchange C)
    (hP : IsLeastMod C P t) (hQ : IsLeastMod C Q s) (hfull : IsFull T P) (hR : HasNoReturn P)
    (hc : P.IsConnected) (hR' : HasNoReturn Q) (hc' : Q.IsConnected) :
    chordSet P t = chordSet Q s ∨ Disjoint (chordSet P t) (chordSet Q s) := by
  obtain ⟨ψ, hψ⟩ := hfull.exists_coorientation hcol
  rcases same_or_disjoint_of_not_crosses hP.placing hQ.placing hR hc hR' hc'
      (fun _ hw => hP.gradient_eq_zero hR hw) (fun _ hw => hQ.gradient_eq_zero hR' hw)
      (hP.eventually_not_crosses hX hQ hR hR' hψ) with h | ⟨hno, hcr⟩
  · exact Or.inl (chordSet_eq_of_isSamePlaced h)
  · exact Or.inr (disjoint_chordSet hP.placing hQ.placing hR hR' hno hcr)

/-- **A least pattern and its translates**: in a colourable complex the straight trace of a least
member of a translation invariant class with exchange is equal to or disjoint from each of its
translates. -/
theorem IsLeastMod.translate_chordSet (hT : ∀ s ∈ T, s.card = 4)
    (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite) (hcol : IsColourable T) (hX : HasExchange C)
    (hfull : ∀ K P, C K P → IsFull T P)
    (hinv : ∀ (K L : TetraComplex V) (P : K.Pattern) (f : V ≃ V) (hfit : Fits P L f),
      IsTranslation T f → IsFull T (EquivariantSphere.carry hfit) → C K P →
        C L (EquivariantSphere.carry hfit))
    (h : IsLeastMod C P t) (hR : HasNoReturn P) (hc : P.IsConnected) {f : V ≃ V}
    (hf : IsTranslation T f) :
    translate f '' chordSet P t = chordSet P t ∨
      Disjoint (chordSet P t) (translate f '' chordSet P t) := by
  classical
  -- a region with all edges of the pattern and of its translate
  let W : Finset V := P.pts.biUnion fun x => x.1 ∪ f.finsetCongr x.1
  have hid : IsTranslation T (Equiv.refl V) :=
    ⟨fun s => by simp, fun _ _ => strictMono_id.strictMonoOn _⟩
  have hmeet : ∀ g : V ≃ V, g = Equiv.refl V ∨ g = f →
      ∀ x ∈ P.pts, ∃ v ∈ W, v ∈ g.finsetCongr x.1 := by
    intro g hg x hx
    obtain ⟨v, hv⟩ := Finset.card_pos.1 ((P.card_fst hx).symm ▸ Nat.two_pos : 0 < x.1.card)
    refine ⟨g v, Finset.mem_biUnion.2 ⟨x, hx, ?_⟩, (apply_mem_finsetCongr g).2 hv⟩
    rcases hg with rfl | rfl
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ ((apply_mem_finsetCongr g).2 hv)
  have hP := hfull K P h.mem
  have h₁ := fits_starComplex hT hfin hid hP (hmeet _ (Or.inl rfl))
  have h₂ := fits_starComplex hT hfin hf hP (hmeet _ (Or.inr rfl))
  have f₁ := isFull_carry_starComplex hT hfin h₁ (hmeet _ (Or.inl rfl))
  have f₂ := isFull_carry_starComplex hT hfin h₂ (hmeet _ (Or.inr rfl))
  have key := (h.carry h₁ (hinv _ _ P _ h₁ hid f₁ h.mem)).chordSet_eq_or_disjoint hcol hX
    (h.carry h₂ (hinv _ _ P _ h₂ hf f₂ h.mem)) f₁ (hasNoReturn_carry hR h₁)
    (h₁.isConnected_carry hc) (hasNoReturn_carry hR h₂) (h₂.isConnected_carry hc)
  rw [chordSet_carry h₁, chordSet_carry h₂,
    show translate (Equiv.refl V) '' chordSet P t = chordSet P t by
      show translate (1 : Equiv.Perm V) '' _ = _
      simp [translate_one]] at key
  exact key.imp Eq.symm id

end EquivariantSphere

end
