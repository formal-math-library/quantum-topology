import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Braid.ConfLoop.Destabilise
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Perm.RemoveNone
import Canon.Lemmas.Braid.Stabilisation

/-!
# Stabilisation does not change the closure of a braid

A braid on `n` strands and its stabilisations, the braid read on `n + 1` strands and multiplied
by the last generator or its inverse, have the same closures.  Together with the invariance
under conjugation this shows that Markov equivalent braids have equivalent closures, the easy
direction of Markov's theorem.

## Main results

* `Braid.IsClosedBraidFrom.exists_kinkRelated_stabilised`: the closed braids of a word and of the
  stabilised word are joined through braided links to two links that differ by a kink.
* `Braid.IsClosedBraid.exists_isotopic_stabilised`: a closed braid of a word is isotopic to a
  closed braid of the stabilised word.
* `Braid.isClosure_stabilisation_iff`: a link is a closure of a stabilisation of a braid if and
  only if it is a closure of the braid.
* `Braid.MarkovEquiv.isClosure_iff`, `Braid.MarkovEquiv.exists_equivalent`: Markov equivalent
  braids have the same closures, and any two of their closures are equivalent oriented links.

Route: the closed braid of the stabilised word is a loop of configurations with a new innermost
strand that reads the word followed by a crossing of the two last slots; by
`Braid.exists_destabilised` it is homotopic to a loop with a kink in normal form, whose link is
isotopic to the link of a loop on the old strands that reads the word, and two loops that read the
same word close up to isotopic links (`Braid.ReadsOn.confHomotopic`).
-/

open scoped ContDiff Manifold

namespace Braid

open ClosedBraid

variable {n : ℕ}

/-- The word on `n + 1` strands with the same letters as a word on `n` strands represents the
image of the braid of that word under the inclusion `B_n → B_{n+1}`. -/
theorem BraidGroup.mk_map_liftLetter (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (n + 1) (FreeGroup.mk (w.map liftLetter)) =
      BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) := by
  induction w with
  | nil =>
    have h1 : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    have h2 : (FreeGroup.mk (([] : List (Fin (n - 1) × Bool)).map liftLetter) :
        FreeGroup (Fin (n + 1 - 1))) = 1 := rfl
    rw [h1, h2, map_one, map_one, map_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h1 : (FreeGroup.mk ((i, b) :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [(i, b)] * FreeGroup.mk w := rfl
    have h2 : (FreeGroup.mk (((i, b) :: w).map liftLetter) : FreeGroup (Fin (n + 1 - 1))) =
        FreeGroup.mk [liftLetter (i, b)] * FreeGroup.mk (w.map liftLetter) := rfl
    rw [h1, h2, map_mul, map_mul, map_mul, ih]
    congr 1
    cases b
    · have h3 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
      have h4 : (FreeGroup.mk [liftLetter (i, false)] : FreeGroup (Fin (n + 1 - 1))) =
          (FreeGroup.of ⟨i.val, by omega⟩)⁻¹ := rfl
      rw [h3, h4, map_inv, map_inv, map_inv, BraidGroup.mk_of, BraidGroup.mk_of,
        BraidGroup.inclSucc_σ]
    · have h3 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i := rfl
      have h4 : (FreeGroup.mk [liftLetter (i, true)] : FreeGroup (Fin (n + 1 - 1))) =
          FreeGroup.of ⟨i.val, by omega⟩ := rfl
      rw [h3, h4, BraidGroup.mk_of, BraidGroup.mk_of, BraidGroup.inclSucc_σ]

/-- **Stabilisation is a kink.** The closed braid of a word whose components start in the slots
`f c`, and the closed braid of a stabilisation of the word, the word on one more strand with the
same letters followed by one crossing of the two last strands, whose components start in the same
slots, are joined through braided links to two links of which the second is the first with a kink,
whose height increases exactly if the crossing is positive. -/
theorem IsClosedBraidFrom.exists_kinkRelated_stabilised {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool) :
    ∃ L' L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom (w.map liftLetter ++ [(i, b)]) (fun c => Fin.castSucc (f c)) L' ∧
        Knot.Link.JoinedThrough IsBraided L L₁ ∧ KinkRelated (if b then 1 else -1) L₁ L₂ ∧
        Knot.Link.JoinedThrough IsBraided L' L₂ := by
  classical
  obtain ⟨hf, hL⟩ := h
  obtain ⟨w', hw'⟩ : ∃ w' : List (Fin (n + 1 - 1) × Bool), w' = w.map liftLetter ++ [(i, b)] :=
    ⟨_, rfl⟩
  rw [← hw']
  obtain ⟨E, hE⟩ : ∃ E : Fin (n + 1) ≃ Option (Fin n), E = finSuccEquivLast := ⟨_, rfl⟩
  have hEc : ∀ a : Fin n, E (Fin.castSucc a) = some a := fun a => by
    rw [hE, finSuccEquivLast_castSucc]
  have hEs : ∀ a : Fin n, E.symm (some a) = Fin.castSucc a := fun a => by
    rw [hE, finSuccEquivLast_symm_some]
  have hEn : E.symm none = Fin.last n := by rw [hE, finSuccEquivLast_symm_none]
  have hc' := (isConfLoop_strandPos w').relabel E
  have hread' : ReadsOn (fun x θ => (strandPos w' (E.symm x) θ).1)
      (fun x θ => (strandPos w' (E.symm x) θ).2) (w.map liftLetter ++ [(i, b)])
      (E.symm.trans (Equiv.refl (Fin (n + 1)))) 0 (2 * Real.pi) := by
    rw [← hw']
    exact (readsOn_strandPos w').relabel E
  obtain ⟨a₀, r'', z'', r, z, ha₀, hhom, hloop, hreads, hiso⟩ :=
    exists_destabilised (e := Equiv.refl (Fin n)) (l := (i, b)) hc'
      (fun a => by
        show ((E.symm (some a) : Fin (n + 1)) : ℕ) = a
        rw [hEs]
        rfl)
      (by
        show ((E.symm none : Fin (n + 1)) : ℕ) = n
        rw [hEn]
        rfl) hi hread'
  -- the monodromy of the loop without the kink
  have hρ : Equiv.removeNone ((E.symm.trans (strandPerm w')).trans E) = strandPerm w := by
    ext a
    have h1 := ReadsOn.monodromy_eq hloop hreads a
    have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
    exact congrArg Fin.val (h1.trans h2.symm)
  rw [hρ] at hloop hiso
  -- the closed braid of the word is isotopic to the link of the loop without the kink
  obtain ⟨Φ, hΦ, hΦs, H⟩ := ReadsOn.confHomotopic (isConfLoop_strandPos w) hloop
    (readsOn_strandPos w) hreads
  have H₁ := H.trans (ConfHomotopic.comp_reparam hloop hΦ hΦs).symm
  let L₁ := strandLink (strandPerm w) (fun k θ => (r k θ, z k θ)) f hf
    (fun k => (hloop.contDiff_r k).prodMk (hloop.contDiff_z k))
    (fun k θ => Prod.ext (hloop.shift_r k θ) (hloop.shift_z k θ))
    (fun θ k l hkl => hloop.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
    (fun k θ => hloop.pos k θ)
  have hiso₁ : Knot.Link.JoinedThrough IsBraided L L₁ :=
    joinedThrough_braided_of_confHomotopic H₁ f hf L L₁ hL (fun c t => rfl)
  -- the base slots of the stabilised word
  have hf' : ∀ k : Fin (n + 1), ∃! c, (strandPerm w').SameCycle (Fin.castSucc (f c)) k := by
    intro k
    have h1 := Equiv.Perm.existsUnique_sameCycle_some ha₀ (g := f) (by rw [hρ]; exact hf) (E k)
    have h2 : ∀ c, Equiv.Perm.SameCycle ((E.symm.trans (strandPerm w')).trans E) (some (f c))
        (E k) ↔ (strandPerm w').SameCycle (Fin.castSucc (f c)) k := by
      intro c
      have h3 := sameCycle_conj_iff E (strandPerm w') (Fin.castSucc (f c)) (E k)
      rw [Equiv.symm_apply_apply, hEc] at h3
      exact h3
    simpa only [h2] using h1
  have hper : ∀ a : Fin n, Function.minimalPeriod ((E.symm.trans (strandPerm w')).trans E)
      (some a) = Function.minimalPeriod (strandPerm w') (Fin.castSucc a) := by
    intro a
    have h1 := minimalPeriod_conj E (strandPerm w') (Fin.castSucc a)
    rwa [hEc] at h1
  -- the loop with the kink in normal form, on the strands of the stabilised word
  have hσ : (E.symm.symm.trans ((E.symm.trans (strandPerm w')).trans E)).trans E.symm =
      strandPerm w' := by
    ext k
    simp
  have H₂ := hhom.relabel E.symm
  rw [hσ] at H₂
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at H₂
  have hloop₂ := H₂.isConfLoop_right
  let L₂ := strandLink (strandPerm w') (fun k θ => (r'' (E k) θ, z'' (E k) θ))
    (fun c => Fin.castSucc (f c)) hf'
    (fun k => (hloop₂.contDiff_r k).prodMk (hloop₂.contDiff_z k))
    (fun k θ => Prod.ext (hloop₂.shift_r k θ) (hloop₂.shift_z k θ))
    (fun θ k l hkl => hloop₂.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
    (fun k θ => hloop₂.pos k θ)
  have hiso₂ : KinkRelated (if b then 1 else -1) L₁ L₂ := by
    refine hiso L₁ L₂ f hf (fun c t => rfl) (fun c t => ?_)
    rw [hper, ← hEc]
    rfl
  have hiso₃ : Knot.Link.JoinedThrough IsBraided
      (closedBraid w' (fun c => Fin.castSucc (f c)) hf') L₂ :=
    joinedThrough_braided_of_confHomotopic H₂ _ hf' _ L₂ (fun c t => rfl) (fun c t => rfl)
  exact ⟨_, L₁, L₂, isClosedBraidFrom_closedBraid w' _ hf', hiso₁, hiso₂, hiso₃⟩

/-- **Stabilisation with the base slots kept.** The closed braid of a word whose components
start in the slots `f c` is isotopic to the closed braid of a stabilisation of the word, the word
on one more strand with the same letters, followed by one crossing, of either sign, of the two
last strands, whose components start in the same slots. -/
theorem IsClosedBraidFrom.exists_isotopic_stabilised {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom (w.map liftLetter ++ [(i, b)]) (fun c => Fin.castSucc (f c)) L' ∧
        L.IsotopicB L' := by
  obtain ⟨L', L₁, L₂, hL', h₁, h₂, h₃⟩ := h.exists_kinkRelated_stabilised i hi b
  exact ⟨L', hL', h₁.isotopic.trans (h₂.isotopic.trans h₃.isotopic.symm)⟩

/-- **A closed braid of a word is isotopic to a closed braid of a stabilisation of the word**:
the word on one more strand with the same letters, followed by one crossing, of either sign, of
the two last strands. -/
theorem IsClosedBraid.exists_isotopic_stabilised {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraid (w.map liftLetter ++ [(i, b)]) L' ∧ L.IsotopicB L' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨L', hL', hiso⟩ := hf.exists_isotopic_stabilised i hi b
  exact ⟨L', ⟨_, hL'⟩, hiso⟩

/-- The word of a stabilisation: the word on `n + 1` strands with the same letters as a word on
`n` strands, followed by a letter `(i, b)`, represents the image of the braid of the word under
the inclusion `B_n → B_{n+1}` times the generator `σ i` or its inverse. -/
theorem BraidGroup.mk_map_liftLetter_append (w : List (Fin (n - 1) × Bool))
    (i : Fin (n + 1 - 1)) (b : Bool) :
    BraidGroup.mk (n + 1) (FreeGroup.mk (w.map liftLetter ++ [(i, b)])) =
      BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) *
        (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) := by
  have h1 : (FreeGroup.mk (w.map liftLetter ++ [(i, b)]) : FreeGroup (Fin (n + 1 - 1))) =
      FreeGroup.mk (w.map liftLetter) * FreeGroup.mk [(i, b)] := FreeGroup.mul_mk.symm
  rw [h1, map_mul, BraidGroup.mk_map_liftLetter]
  congr 1
  cases b
  · have h3 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n + 1 - 1))) = (FreeGroup.of i)⁻¹ :=
      rfl
    rw [h3, map_inv, BraidGroup.mk_of]
    rfl
  · have h3 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n + 1 - 1))) = FreeGroup.of i := rfl
    rw [h3, BraidGroup.mk_of]
    rfl

/-- A closure of a braid is a closure of its stabilisations: the braid on one more strand,
multiplied by the last generator or by its inverse. -/
theorem IsClosure.stabilise {β : BraidGroup n} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool) :
    IsClosure (BraidGroup.inclSucc n β * (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹))
      L := by
  obtain ⟨w, L₀, rfl, hL₀, hiso⟩ := h
  obtain ⟨L', hL', hiso'⟩ := hL₀.exists_isotopic_stabilised i hi b
  exact ⟨_, L', BraidGroup.mk_map_liftLetter_append w i b, hL', hiso'.symm.trans hiso⟩

/-- A closure of a stabilisation of a braid is a closure of the braid. -/
theorem IsClosure.destabilise {β : BraidGroup n} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool)
    (h : IsClosure (BraidGroup.inclSucc n β *
      (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)) L) : IsClosure β L := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨L₀, hL₀⟩ := exists_isClosedBraid w
  have h₀ : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L₀ := isClosure_of_isClosedBraid hL₀
  have h₁ := h₀.stabilise i hi b
  have hm : numCycles (strandPerm w) = m := h₁.card_eq.symm.trans h.card_eq
  subst hm
  exact h₀.of_equivalent (h₁.equivalent h)

/-- **A stabilisation does not change the closure**: a link is a closure of a stabilisation of a
braid if and only if it is a closure of the braid. -/
theorem isClosure_stabilisation_iff {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure y.2 L ↔ IsClosure x.2 L := by
  obtain ⟨n, β⟩ := x
  obtain ⟨i, hi, rfl | rfl⟩ := h
  · exact ⟨fun h' => IsClosure.destabilise (n := n) i hi true h',
      fun h' => h'.stabilise (n := n) i hi true⟩
  · exact ⟨fun h' => IsClosure.destabilise (n := n) i hi false h',
      fun h' => h'.stabilise (n := n) i hi false⟩

/-- A Markov move does not change the closure. -/
theorem MarkovMove.isClosure_iff {x y : Σ n, BraidGroup n} (h : MarkovMove x y) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure x.2 L ↔ IsClosure y.2 L := by
  rcases h with ⟨α, rfl⟩ | h | h
  · have h1 := isClosure_conj_iff (β := x.2) α⁻¹ (L := L)
    rw [inv_inv] at h1
    exact h1.symm
  · exact (isClosure_stabilisation_iff h).symm
  · exact isClosure_stabilisation_iff h

/-- **Markov equivalent braids have the same closures.** -/
theorem MarkovEquiv.isClosure_iff {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure x.2 L ↔ IsClosure y.2 L := by
  induction h with
  | rel x y h => exact h.isClosure_iff
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- **The closures of Markov equivalent braids are equivalent oriented links**: they have the
same number of components and are isotopic after a renumbering of the components. -/
theorem MarkovEquiv.exists_equivalent {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y)
    {k k' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k'}
    (hL : IsClosure x.2 L) (hL' : IsClosure y.2 L') : ∃ h : k = k', (h ▸ L).Equivalent L' := by
  have hL₁ := h.isClosure_iff.1 hL
  have hk : k = k' := hL₁.card_eq.symm.trans hL'.card_eq
  subst hk
  exact ⟨rfl, hL₁.equivalent hL'⟩

end Braid
