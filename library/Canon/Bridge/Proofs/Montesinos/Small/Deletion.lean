/-
The bracket of a code with some coloured strands deleted.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Bridge.Proofs.Montesinos.Triangle
import Canon.Other.Proofs.Lemmas.Knot.BlockBigon

/-!
# Deleting the strands of marked colours

For a colouring of a code and a conjugation invariant property of colours, erase the crossings
that touch a colour with the property.  The property is constant along each component, so this
takes some components away from the others.  Each move of Reidemeister becomes on the erased
codes either the same move or an isomorphism, so the bracket of the erased code changes only by
a power of `-A³`.

## Main definitions

* `Canon.UnorientedDiagram.Colouring.erased`: the crossings that touch a marked colour.

## Main results

* `Canon.UnorientedDiagram.ReidemeisterEquiv.exists_erasure_bracket`
-/

noncomputable section

open LaurentPolynomial

namespace Canon.UnorientedDiagram

variable {D D' E E' : UnorientedDiagram}

/-! ### Brackets up to powers of `-A³` -/

/-- The brackets of two codes differ by a power of `-A³`. -/
def BracketRelated (D D' : UnorientedDiagram) : Prop :=
  ∃ k : ℤ, D'.kauffmanBracket = ((kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * D.kauffmanBracket

theorem BracketRelated.of_eq (h : D.kauffmanBracket = D'.kauffmanBracket) : D.BracketRelated D' :=
  ⟨0, by simp [h]⟩

theorem BracketRelated.symm (h : D.BracketRelated D') : D'.BracketRelated D := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [hk, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_mul]

theorem BracketRelated.trans {D'' : UnorientedDiagram} (h : D.BracketRelated D')
    (h' : D'.BracketRelated D'') : D.BracketRelated D'' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k' + k, ?_⟩
  rw [hk', hk, zpow_add, Units.val_mul, mul_assoc]

theorem IsKink.bracketRelated {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsKink c s)
    (he : D.IsErasure {c} D' e) : D.BracketRelated D' := by
  refine BracketRelated.symm ⟨if (s : ℕ) % 2 = 0 then 1 else -1, ?_⟩
  rw [hk.kauffmanBracket_eq he]
  split_ifs
  · simp [coe_kinkUnit]
  · simp [coe_kinkUnit_inv]

/-! ### Comparing two erasures -/

section Compare

variable {S : Finset (Fin D.numCrossings)} {S' : Finset (Fin D'.numCrossings)}
  {e : Fin E.numCrossings → Fin D.numCrossings} {e' : Fin E'.numCrossings → Fin D'.numCrossings}

theorem numFreeCircles_eq_of_slotEquiv (g : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool) (hedge : ∀ x, slotEquiv g r (D.edge x) =
      D'.edge (slotEquiv g r x)) (hc : D.numComponents = D'.numComponents) :
    D.numFreeCircles = D'.numFreeCircles := by
  have := numClassesUnder_congr (f := D.edge) (g := D.opposite) (f' := D'.edge)
    (g' := D'.opposite) (slotEquiv g r) hedge fun x => slotEquiv_add g r x.1 x.2 2
  rw [numComponents, numComponents, this] at hc
  omega

/-- A renumbering that respects the erased crossings renumbers those that stay. -/
theorem IsErasure.exists_crossingEquiv (h : D.IsErasure S E e) (h' : D'.IsErasure S' E' e')
    (m : Fin D.numCrossings ≃ Fin D'.numCrossings) (hS : ∀ c, m c ∈ S' ↔ c ∈ S) :
    ∃ g : Fin E.numCrossings ≃ Fin E'.numCrossings, ∀ c, e' (g c) = m (e c) := by
  have hr : Set.range (m ∘ e) = Set.range e' := Set.ext fun c => by
    obtain ⟨d, rfl⟩ := m.surjective c
    rw [h'.mem_range, hS, ← h.mem_range]
    simp
  refine ⟨((Equiv.ofInjective _ (m.injective.comp h.injective)).trans (Equiv.setCongr hr)).trans
    (Equiv.ofInjective e' h'.injective).symm, fun c => ?_⟩
  simp [Equiv.apply_ofInjective_symm h'.injective]

/-- Two erasures are isomorphic when a map of slots carries the paths through the erased
crossings into such paths and renumbers the crossings that stay. -/
theorem IsErasure.isIso_of_map (h : D.IsErasure S E e) (h' : D'.IsErasure S' E' e')
    (hc : D.numComponents = D'.numComponents) (m : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hS : ∀ c, m c ∈ S' ↔ c ∈ S) (r : Fin D.numCrossings → Bool)
    (f : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
    (hf : ∀ z, z.1 ∉ S → f z = slotEquiv m r z)
    (hedge : ∀ z, D'.throughSetoid S' (f z) (f (D.edge z)))
    (hopp : ∀ z, z.1 ∈ S → D'.throughSetoid S' (f z) (f (D.opposite z))) : E.IsIso E' := by
  obtain ⟨g, hg⟩ := h.exists_crossingEquiv h' m hS
  have key : ∀ x, Prod.map e' id (slotEquiv g (r ∘ e) x) = f (Prod.map e id x) := fun x => by
    rw [hf _ (h.apply_not_mem x.1)]
    exact Prod.ext (hg x.1) rfl
  have hrel : ∀ x, slotEquiv g (r ∘ e) (E.edge x) = E'.edge (slotEquiv g (r ∘ e) x) := fun x => by
    refine (h'.edge_eq (fun hh => E.edge_ne x ((slotEquiv g (r ∘ e)).injective hh)) ?_).symm
    rw [key, key]
    refine generatedSetoid_map f hedge (fun z => ?_) (h.rel x)
    by_cases hz : z.1 ∈ S
    · rw [passThrough, if_pos hz]
      exact hopp z hz
    · rw [passThrough, if_neg hz]
  exact isIso_iff.2 ⟨numFreeCircles_eq_of_slotEquiv g _ hrel
    (h.numComponents_eq.trans (hc.trans h'.numComponents_eq.symm)), g, _, hrel⟩

/-- Erasures of isomorphic codes at the same crossings are isomorphic. -/
theorem IsErasure.isIso_of_slotEquiv (h : D.IsErasure S E e) (h' : D'.IsErasure S' E' e')
    (hc : D.numComponents = D'.numComponents) (m : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool) (hS : ∀ c, m c ∈ S' ↔ c ∈ S)
    (hedge : ∀ x, slotEquiv m r (D.edge x) = D'.edge (slotEquiv m r x)) : E.IsIso E' := by
  refine h.isIso_of_map h' hc m hS r (slotEquiv m r) (fun _ _ => rfl)
    (fun z => .rel _ _ (Or.inl (hedge z).symm)) fun z hz => .rel _ _ (Or.inr ?_)
  rw [passThrough, if_pos (show (slotEquiv m r z).1 ∈ S' from (hS z.1).2 hz)]
  exact (slotEquiv_add m r z.1 z.2 2).symm

/-- When the crossings of an erasure are all marked or all unmarked, the marked erasures of its
two sides are isomorphic or differ by the same erasure. -/
theorem IsErasure.bracketRelated {U : Finset (Fin D.numCrossings)}
    {i : Fin D'.numCrossings → Fin D.numCrossings} (hi : D.IsErasure U D' i)
    (h : D.IsErasure S E e) (h' : D'.IsErasure S' E' e') (hS : ∀ c, c ∈ S' ↔ i c ∈ S)
    (hU : (∀ c ∈ U, c ∈ S) ∨ ∀ c ∈ U, c ∉ S)
    (hmove : (∀ c ∈ U, c ∉ S) → ∀ (U₀ : Finset (Fin E.numCrossings)) (E₁ : UnorientedDiagram) e₁,
      (∀ c, c ∈ U₀ ↔ e c ∈ U) → E.IsErasure U₀ E₁ e₁ → E.BracketRelated E₁) :
    E.BracketRelated E' := by
  classical
  rcases hU with hU | hU
  · refine .of_eq (h.isIso (hi.trans h' fun c => ⟨fun hc => ?_, ?_⟩)).kauffmanBracket_eq
    · by_cases hcU : c ∈ U
      · exact .inl hcU
      · obtain ⟨d, rfl⟩ := (hi.mem_range c).2 hcU
        exact .inr ⟨d, (hS d).2 hc, rfl⟩
    · rintro (hc | ⟨d, hd, rfl⟩)
      exacts [hU c hc, (hS d).1 hd]
  · obtain ⟨E₁, e₁, h₁⟩ := exists_isErasure E (Finset.univ.filter fun c => e c ∈ U)
    refine (hmove hU _ E₁ e₁ (fun c => by simp) h₁).trans ?_
    have k₁ : D.IsErasure (S ∪ U) E₁ (e ∘ e₁) := h.trans h₁ fun c => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine or_congr_right ⟨fun hc => ?_, fun ⟨d, hd, hdc⟩ => hdc ▸ hd⟩
      obtain ⟨d, rfl⟩ := (h.mem_range c).2 (hU c hc)
      exact ⟨d, hc, rfl⟩
    refine .of_eq (k₁.isIso (hi.trans h' fun c => ?_)).kauffmanBracket_eq
    rw [Finset.mem_union]
    constructor
    · rintro (hc | hc)
      · obtain ⟨d, rfl⟩ := (hi.mem_range c).2 fun hcU => hU c hcU hc
        exact .inr ⟨d, (hS d).2 hc, rfl⟩
      · exact .inl hc
    · rintro (hc | ⟨d, hd, rfl⟩)
      exacts [.inr hc, .inl ((hS d).1 hd)]

end Compare

/-! ### The third move and erasures -/

section Slide

variable {a b c : Fin D.numCrossings} {s t u : Fin 4}
  {m : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {S : Finset (Fin D.numCrossings)} {S' : Finset (Fin D'.numCrossings)}
  {e : Fin E.numCrossings → Fin D.numCrossings} {e' : Fin E'.numCrossings → Fin D'.numCrossings}

/-- A triangle that keeps its corners is slid in the erasures. -/
theorem IsSlideOf.isReidemeisterThree_erasure (h : D.IsSlideOf a b c s t u D' m)
    (hfree : D'.numFreeCircles = D.numFreeCircles) (hE : D.IsErasure S E e)
    (hE' : D'.IsErasure S' E' e') (hS : ∀ j, m j ∈ S' ↔ j ∈ S) (ha : a ∉ S) (hb : b ∉ S)
    (hc : c ∉ S) : E.IsReidemeisterThree E' := by
  obtain ⟨ht, hm⟩ := id h
  obtain ⟨hab, hbc, hca, e₁, e₂, e₃, hs, htp⟩ := id ht
  obtain ⟨a₀, rfl⟩ := (hE.mem_range a).2 ha
  obtain ⟨b₀, rfl⟩ := (hE.mem_range b).2 hb
  obtain ⟨c₀, rfl⟩ := (hE.mem_range c).2 hc
  obtain ⟨g, hg⟩ := hE.exists_crossingEquiv hE' m hS
  set τ := D.triangleSlide (e a₀) (e b₀) (e c₀) s t u with hτdef
  have hτ : ∀ x, Prod.map e id (E.triangleSlide a₀ b₀ c₀ s t u x) = τ (Prod.map e id x) :=
    fun x => by
      simp only [hτdef, triangleSlide, Equiv.Perm.mul_apply, hE.map_injective.map_swap,
        Prod.map_apply, id_eq]
  have hkey : ∀ x, Prod.map e' id (Prod.map g id (E.triangleSlide a₀ b₀ c₀ s t u x)) =
      Prod.map m id (τ (Prod.map e id x)) := fun x => by
    rw [← hτ]
    exact Prod.ext (hg _) rfl
  have hrel : ∀ x, Prod.map g id (E.triangleSlide a₀ b₀ c₀ s t u (E.edge x)) =
      E'.edge (Prod.map g id (E.triangleSlide a₀ b₀ c₀ s t u x)) := fun x => by
    refine (hE'.edge_eq (fun hh => E.edge_ne x ((E.triangleSlide a₀ b₀ c₀ s t u).injective
      ((g.injective.prodMap Function.injective_id) hh))) ?_).symm
    rw [hkey, hkey]
    refine generatedSetoid_map (fun z => Prod.map m id (τ z))
      (fun z => .rel _ _ (Or.inl (hm z).symm)) (fun z => ?_) (hE.rel x)
    by_cases hz : z.1 ∈ S
    · have hfix : ∀ w, w.1 = z.1 → τ w = w := fun w hw => IsTriangle.slide_apply_of_ne
        (fun q => ha (by rwa [← q, hw])) (fun q => hb (by rwa [← q, hw]))
        fun q => hc (by rwa [← q, hw])
      rw [passThrough, if_pos hz, hfix z rfl, hfix (D.opposite z) rfl]
      refine .rel _ _ (Or.inr ?_)
      rw [passThrough, if_pos (show (Prod.map m id z).1 ∈ S' from (hS _).2 hz)]
      rfl
    · rw [passThrough, if_neg hz]
  have htri : E.IsTriangle a₀ b₀ c₀ s t u :=
    ⟨fun q => hab (congrArg e q), fun q => hbc (congrArg e q), fun q => hca (congrArg e q),
      hE.edge_eq_of_edge e₁, hE.edge_eq_of_edge e₂, hE.edge_eq_of_edge e₃, hs, htp⟩
  let E'' : UnorientedDiagram := { E' with numFreeCircles := E.numFreeCircles }
  have h₃ : E.IsReidemeisterThree E'' := ⟨rfl, a₀, b₀, c₀, s, t, u, g, htri, hrel⟩
  have hn : E''.numComponents = E.numComponents := h₃.numComponents_eq
  have hcD : D'.numComponents = D.numComponents :=
    IsReidemeisterThree.numComponents_eq ⟨hfree, _, _, _, _, _, _, m, ht, hm⟩
  rw [hE.numComponents_eq, ← hcD, ← hE'.numComponents_eq] at hn
  have hfree' : E'.numFreeCircles = E.numFreeCircles := by
    have : numClassesUnder E'.edge E'.opposite + E.numFreeCircles =
        numClassesUnder E'.edge E'.opposite + E'.numFreeCircles := hn
    omega
  exact ⟨hfree', a₀, b₀, c₀, s, t, u, g, htri, hrel⟩

/-- A triangle with an erased corner on each side disappears from the erasures. -/
theorem IsSlideOf.isIso_erasure (h : D.IsSlideOf a b c s t u D' m)
    (hfree : D'.numFreeCircles = D.numFreeCircles) (hE : D.IsErasure S E e)
    (hE' : D'.IsErasure S' E' e') (hS : ∀ j, m j ∈ S' ↔ j ∈ S) (hSab : a ∈ S ∨ b ∈ S)
    (hSbc : b ∈ S ∨ c ∈ S) (hSca : c ∈ S ∨ a ∈ S) : E.IsIso E' := by
  classical
  obtain ⟨ht, hm⟩ := id h
  obtain ⟨hab, hbc, hca, e₁, e₂, e₃, hs, htp⟩ := id ht
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := ht.slide_apply
  set τ := D.triangleSlide a b c s t u
  let I : Finset (Fin D.numCrossings × Fin 4) :=
    {(a, s), (a, s + 3), (b, t), (b, t + 1), (c, u), (c, u + 1)}
  have e₁' : D.edge (b, t) = (a, s) := by rw [← e₁, D.edge_edge]
  have e₂' : D.edge (c, u) = (b, t + 1) := by rw [← e₂, D.edge_edge]
  have e₃' : D.edge (a, s + 3) = (c, u + 1) := by rw [← e₃, D.edge_edge]
  have r : ∀ x : Fin 4, x + 3 + 2 = x + 1 ∧ x + 1 + 2 = x + 3 ∧ x + 2 + 2 = x := by decide
  -- the inner edges
  have hI : ∀ w ∈ I, D.edge w ∈ I ∧ τ (D.edge w) = D.opposite w ∧
      (w.1 ∈ S ∨ (D.edge w).1 ∈ S) := fun w hw => by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e₁, p2]; exact ⟨by simp [I], rfl, hSab⟩
    · rw [e₃', p11]; exact ⟨by simp [I], Prod.ext rfl (r s).1.symm, hSca.symm⟩
    · rw [e₁', p3]; exact ⟨by simp [I], rfl, hSab.symm⟩
    · rw [e₂, p6]; exact ⟨by simp [I], Prod.ext rfl (r t).2.1.symm, hSbc⟩
    · rw [e₂', p7]; exact ⟨by simp [I], rfl, hSbc.symm⟩
    · rw [e₃, p10]; exact ⟨by simp [I], Prod.ext rfl (r u).2.1.symm, hSca⟩
  -- the other slots
  have hout : ∀ z, z ∉ I → (τ z = z ∧ D.opposite z ∉ I) ∨ D.opposite z ∈ I := by
    rintro ⟨j, k⟩ hz
    by_cases hj : j = a ∨ j = b ∨ j = c
    · refine .inr ?_
      simp only [I, opposite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hz ⊢
      rcases hj with rfl | rfl | rfl
      · simp only [hab, hca.symm, false_and, or_false, true_and] at hz ⊢
        revert hz; clear * -; revert s k; decide
      · simp only [hab.symm, hbc, false_and, or_false, false_or, true_and] at hz ⊢
        revert hz; clear * -; revert t k; decide
      · simp only [hca, hbc.symm, false_and, false_or, true_and] at hz ⊢
        revert hz; clear * -; revert u k; decide
    · simp only [not_or] at hj
      exact .inl ⟨IsTriangle.slide_apply_of_ne hj.1 hj.2.1 hj.2.2,
        by simp [I, opposite, hj.1, hj.2.1, hj.2.2]⟩
  have hττ : ∀ z, τ (τ z) = z := ht.slide_slide
  let ι : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := Prod.map m id
  have hop : ∀ w, w.1 ∈ S → D'.throughSetoid S' (ι w) (ι (D.opposite w)) := fun w hw => by
    refine .rel _ _ (Or.inr ?_)
    rw [passThrough, if_pos (show (ι w).1 ∈ S' from (hS _).2 hw)]
    rfl
  have hed : ∀ w, D'.throughSetoid S' (ι (τ w)) (ι (τ (D.edge w))) := fun w =>
    .rel _ _ (Or.inl (hm w).symm)
  let f : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := fun z =>
    if z.1 ∉ S then ι z else if z ∈ I then ι (D.edge z) else ι (τ z)
  -- outside the triangle `f` follows the slide
  have houter : ∀ z, z ∉ I → D'.throughSetoid S' (f z) (ι (τ z)) := fun z hz => by
    by_cases hzS : z.1 ∈ S
    · simp only [f, hzS, not_true, if_false, hz]
      exact Setoid.refl' _ _
    · simp only [f, hzS, not_false_eq_true, if_true]
      rcases hout z hz with ⟨hfix, -⟩ | hw
      · rw [hfix]
      obtain ⟨hw', hw₁, hw₂⟩ := hI _ hw
      rw [D.opposite_involutive z] at hw₁
      obtain ⟨-, hw₃, -⟩ := hI _ hw'
      rw [D.edge_edge] at hw₃
      have hedge' : τ z = D.edge (D.opposite z) := (congrArg τ hw₁.symm).trans (hττ _)
      have hS' : (D.edge (D.opposite z)).1 ∈ S := hw₂.resolve_left hzS
      have := hed (D.opposite z)
      rw [hw₃, hw₁] at this
      exact Setoid.symm' _ (hedge' ▸ Setoid.trans' _ (hop _ hS') this)
  have hcD : D'.numComponents = D.numComponents :=
    IsReidemeisterThree.numComponents_eq ⟨hfree, _, _, _, _, _, _, m, ht, hm⟩
  refine hE.isIso_of_map hE' hcD.symm m hS (fun _ => false) f (fun z hz => ?_) (fun z => ?_)
    fun z hz => ?_
  · simp only [f, hz, not_false_eq_true, if_true]
    exact Prod.ext rfl (by simp [slotEquiv, ι])
  · by_cases hzI : z ∈ I
    · obtain ⟨hI', h₁, h₂⟩ := hI z hzI
      by_cases hz : z.1 ∈ S <;> by_cases hz' : (D.edge z).1 ∈ S
      · simp only [f, hz, hz', not_true, if_false, hzI, hI', if_true, D.edge_edge]
        obtain ⟨-, h₃, -⟩ := hI _ hI'
        rw [D.edge_edge] at h₃
        have := hed z
        rw [h₃, h₁] at this
        exact Setoid.trans' _ (hop _ hz') (Setoid.trans' _ this (Setoid.symm' _ (hop z hz)))
      · simp only [f, hz, hz', not_true, not_false_eq_true, if_false, if_true, hzI]
        exact Setoid.refl' _ _
      · simp only [f, hz, hz', not_true, not_false_eq_true, if_false, if_true, hI', D.edge_edge]
        exact Setoid.refl' _ _
      · exact absurd h₂ (not_or.2 ⟨hz, hz'⟩)
    · have hz' : D.edge z ∉ I := fun h' => hzI (D.edge_edge z ▸ (hI _ h').1)
      exact Setoid.trans' _ (houter z hzI)
        (Setoid.trans' _ (hed z) (Setoid.symm' _ (houter _ hz')))
  · have hz' : (D.opposite z).1 ∈ S := hz
    have key : ∀ w, w.1 ∈ S → w ∈ I → D.opposite w ∉ I →
        f (D.opposite w) = f w := fun w hw hwI hwI' => by
      simp only [f, show (D.opposite w).1 ∈ S from hw, hw, not_true, if_false, hwI, hwI', if_true]
      rw [← (hI w hwI).2.1, hττ]
    have hnot : ∀ w, w ∈ I → D.opposite w ∉ I := by
      rintro ⟨j, k⟩ hw
      simp only [I, opposite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw ⊢
      rcases hw with hw | hw | hw | hw | hw | hw <;> obtain ⟨rfl, rfl⟩ := hw <;>
        simp only [hab, hab.symm, hbc, hbc.symm, hca, hca.symm, false_and, or_false, false_or,
          true_and] <;> clear * - <;> decide +revert
    by_cases hzI : z ∈ I
    · rw [key z hz hzI (hnot z hzI)]
    by_cases hzI' : D.opposite z ∈ I
    · have := key _ hz' hzI' (by rwa [D.opposite_involutive z])
      rw [D.opposite_involutive z] at this
      rw [this]
    obtain ⟨hfix, -⟩ := (hout z hzI).resolve_right hzI'
    obtain ⟨hfix', -⟩ := (hout _ hzI').resolve_right (by rwa [D.opposite_involutive z])
    simp only [f, hz, hz', not_true, if_false, hzI, hzI', hfix, hfix']
    exact hop z hz

end Slide

/-! ### Marked colourings -/

variable {G : Type} [Group G] {M : InvolutionClass G} {P : G → Prop}

open Classical in
/-- The crossings at which a colour has the property `P`. -/
def Colouring.erased (C : D.Colouring M) (P : G → Prop) : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => P (C.slot (c, 0)) ∨ P (C.slot (c, 1))

theorem pred_conj (hP : ∀ g x, P (g * x * g⁻¹) ↔ P x) {x y : G} (hy : y ∈ M.carrier) :
    P (y * x * y) ↔ P x := by
  simpa [M.inv_eq hy] using hP y x

namespace Colouring

variable (C : D.Colouring M) (hP : ∀ g x, P (g * x * g⁻¹) ↔ P x)
include hP

theorem pred_opposite (j : Fin D.numCrossings) (k : Fin 4) :
    P (C.slot (j, k + 2)) ↔ P (C.slot (j, k)) := by
  rw [C.slot_opposite_eq]
  split_ifs
  · exact pred_conj hP (C.slot_mem _)
  · rfl

/-- A crossing is erased when one of two neighbouring slots is marked. -/
theorem mem_erased (j : Fin D.numCrossings) (k : Fin 4) :
    j ∈ C.erased P ↔ P (C.slot (j, k)) ∨ P (C.slot (j, k + 1)) := by
  have h₂ := C.pred_opposite hP j 0
  have h₃ := C.pred_opposite hP j 1
  rw [show (0 : Fin 4) + 2 = 2 from rfl] at h₂
  rw [show (1 : Fin 4) + 2 = 3 from rfl] at h₃
  fin_cases k <;>
    · simp only [erased, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [h₂, h₃]
      try exact or_comm

end Colouring

/-- Two colourings with one subgroup of colours whose marked erasures have brackets that differ
by powers of `-A³`. -/
def ErasuresRelated (C : D.Colouring M) (C' : D'.Colouring M) (P : G → Prop) : Prop :=
  Subgroup.closure C'.colours = Subgroup.closure C.colours ∧
    ∀ ⦃E E' : UnorientedDiagram⦄ ⦃e : Fin E.numCrossings → Fin D.numCrossings⦄
      ⦃e' : Fin E'.numCrossings → Fin D'.numCrossings⦄,
      D.IsErasure (C.erased P) E e → D'.IsErasure (C'.erased P) E' e' → E.BracketRelated E'

namespace ErasuresRelated

variable {D'' : UnorientedDiagram} {C : D.Colouring M} {C' : D'.Colouring M}
  {C'' : D''.Colouring M}

protected theorem refl (C : D.Colouring M) : ErasuresRelated C C P :=
  ⟨rfl, fun _ _ _ _ h h' => .of_eq (h.isIso h').kauffmanBracket_eq⟩

theorem symm (h : ErasuresRelated C C' P) : ErasuresRelated C' C P :=
  ⟨h.1.symm, fun _ _ _ _ k k' => (h.2 k' k).symm⟩

theorem trans (h : ErasuresRelated C C' P) (h' : ErasuresRelated C' C'' P) :
    ErasuresRelated C C'' P := by
  refine ⟨h'.1.trans h.1, fun E E'' e e'' k k'' => ?_⟩
  obtain ⟨E', e', k'⟩ := exists_isErasure D' (C'.erased P)
  exact (h.2 k k').trans (h'.2 k' k'')

end ErasuresRelated

/-- Every colouring of either code has a partner on the other one. -/
def HasPartners (D D' : UnorientedDiagram) (M : InvolutionClass G) (P : G → Prop) : Prop :=
  (∀ C : D.Colouring M, ∃ C' : D'.Colouring M, ErasuresRelated C C' P) ∧
    ∀ C' : D'.Colouring M, ∃ C : D.Colouring M, ErasuresRelated C C' P

theorem HasPartners.symm (h : HasPartners D D' M P) : HasPartners D' D M P :=
  ⟨fun C => (h.2 C).imp fun _ k => k.symm, fun C => (h.1 C).imp fun _ k => k.symm⟩

theorem HasPartners.trans {D'' : UnorientedDiagram} (h : HasPartners D D' M P)
    (h' : HasPartners D' D'' M P) : HasPartners D D'' M P := by
  refine ⟨fun C => ?_, fun C'' => ?_⟩
  · obtain ⟨C', k⟩ := h.1 C
    exact (h'.1 C').imp fun _ k' => k.trans k'
  · obtain ⟨C', k'⟩ := h'.2 C''
    exact (h.2 C').imp fun _ k => k.trans k'

section Moves

variable (hP : ∀ g x, P (g * x * g⁻¹) ↔ P x)
include hP

theorem IsIso.hasPartners (h : D.IsIso D') : HasPartners D D' M P := by
  obtain ⟨m, r, T, hedge, hslot⟩ := h.exists_colouringTransfer
  have key : ∀ C : D.Colouring M, ErasuresRelated C (T.equiv M C) P := by
    refine fun C => ⟨T.closure_colours C, fun E E' e e' k k' => .of_eq
      (IsIso.kauffmanBracket_eq (k.isIso_of_slotEquiv k' h.numComponents_eq m r (fun j => ?_)
        hedge))⟩
    have h₀ : slotEquiv m r (j, 0) = (m j, if r j then 2 else 0) := by simp [slotEquiv]
    have h₁ : slotEquiv m r (j, 1) = (m j, (if r j then 2 else 0) + 1) := by
      simp [slotEquiv, add_comm]
    rw [(T.equiv M C).mem_erased hP (m j) (if r j then 2 else 0), C.mem_erased hP j 0, ← h₀, ← h₁,
      hslot, hslot]
    rfl
  exact ⟨fun C => ⟨_, key C⟩, fun C' => ⟨(T.equiv M).symm C', by simpa using key ((T.equiv M).symm C')⟩⟩

/-- An erasure that straightens gives partners. -/
theorem IsErasure.hasPartners {U : Finset (Fin D.numCrossings)}
    {I : Finset (Fin D.numCrossings × Fin 4)} {i : Fin D'.numCrossings → Fin D.numCrossings}
    (hi : D.IsErasure U D' i) (hD : D.IsPlanar) (hI : IsStraightening D U I)
    (hU : ∀ C : D.Colouring M, ∀ x ∈ U, ∀ y ∈ U, x ∈ C.erased P → y ∈ C.erased P)
    (hmove : ∀ (E : UnorientedDiagram) (S : Finset (Fin D.numCrossings))
      (e : Fin E.numCrossings → Fin D.numCrossings), D.IsErasure S E e → (∀ c ∈ U, c ∉ S) →
        ∀ (U₀ : Finset (Fin E.numCrossings)) (E₁ : UnorientedDiagram) e₁,
          (∀ c, c ∈ U₀ ↔ e c ∈ U) → E.IsErasure U₀ E₁ e₁ → E.BracketRelated E₁) :
    HasPartners D D' M P := by
  obtain ⟨T, hslot⟩ := hi.exists_colouringTransfer hD hI
  have key : ∀ C : D.Colouring M, ErasuresRelated C (T.equiv M C) P := by
    refine fun C => ⟨T.closure_colours C, fun E E' e e' k k' =>
      hi.bracketRelated k k' (fun j => ?_) ?_ (hmove E _ e k)⟩
    · rw [(T.equiv M C).mem_erased hP j 0, C.mem_erased hP (i j) 0, hslot, hslot]
      rfl
    · by_cases hx : ∃ x ∈ U, x ∈ C.erased P
      · obtain ⟨x, hx, hxS⟩ := hx
        exact .inl fun y hy => hU C x hx y hy hxS
      · exact .inr fun y hy hyS => hx ⟨y, hy, hyS⟩
  exact ⟨fun C => ⟨_, key C⟩, fun C' => ⟨(T.equiv M).symm C', by simpa using key ((T.equiv M).symm C')⟩⟩

theorem IsReidemeisterOne.hasPartners (h : D.IsReidemeisterOne D') (hD : D.IsPlanar) :
    HasPartners D D' M P := by
  obtain ⟨c, s, i, hk, hi⟩ := h
  refine hi.hasPartners hP hD hk.isStraightening (fun C x hx y hy => ?_)
    fun E S e hE hcS U₀ E₁ e₁ hU₀ h₁ => ?_
  · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact id
  · obtain ⟨c₀, rfl⟩ := (hE.mem_range c).2 (hcS c (Finset.mem_singleton_self c))
    have hU : U₀ = {c₀} := Finset.ext fun j => by simp [hU₀, hE.injective.eq_iff]
    exact IsKink.bracketRelated (c := c₀) (s := s) (hE.edge_eq_of_edge hk) (hU ▸ h₁)

theorem IsReidemeisterTwo.hasPartners (h : D.IsReidemeisterTwo D') (hD : D.IsPlanar) :
    HasPartners D D' M P := by
  obtain ⟨c, d, s, t, i, hb, hi⟩ := h
  obtain ⟨hcd, e₁, e₂, hpar⟩ := id hb
  refine hi.hasPartners hP hD hb.isStraightening (fun C => ?_)
    fun E S e hE hS U₀ E₁ j₁ hU₀ h₁ => ?_
  · -- the two corners carry the same two strands
    have hdc : d ∈ C.erased P ↔ c ∈ C.erased P := by
      rw [C.mem_erased hP d t, C.mem_erased hP c (s + 3),
        show s + 3 + 1 = s by clear * -; decide +revert, ← e₁, ← e₂, C.slot_edge, C.slot_edge,
        or_comm]
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [id, hdc.2, hdc.1, id]
  · obtain ⟨c₀, rfl⟩ := (hE.mem_range c).2 (hS c (by simp))
    obtain ⟨d₀, rfl⟩ := (hE.mem_range d).2 (hS d (by simp))
    have hU : U₀ = {c₀, d₀} := Finset.ext fun j => by simp [hU₀, hE.injective.eq_iff]
    exact .of_eq (IsReidemeisterTwo.kauffmanBracket_eq ⟨c₀, d₀, s, t, j₁,
      ⟨fun q => hcd (congrArg e q), hE.edge_eq_of_edge e₁, hE.edge_eq_of_edge e₂, hpar⟩,
      hU ▸ h₁⟩)

/-- A slid colouring is a partner. -/
theorem IsSlideOf.erasuresRelated_slide {a b c : Fin D.numCrossings} {s t u : Fin 4}
    {m : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : D.IsSlideOf a b c s t u D' m)
    (hfree : D'.numFreeCircles = D.numFreeCircles) (C : D.Colouring M) :
    ErasuresRelated C (h.slide hfree C) P := by
  obtain ⟨ht, hm⟩ := id h
  obtain ⟨⟨fa, fa1, -, -⟩, ⟨fb, -, -, fb3⟩, fc⟩ := ht.slideColour_apply C
  obtain ⟨ya, -, yb, -⟩ := ht.upper_colour C
  obtain ⟨hab, hbc, hca, -, e₂, e₃, -, -⟩ := id ht
  have hy := C.slot_mem (a, 1)
  have r : ∀ x : Fin 4, x + 3 + 1 = x ∧ x + 1 + 2 = x + 3 := by decide
  -- the three strands
  have hY : P (C.slot (a, s + 3)) ↔ P (C.slot (c, u + 3)) := by
    rw [← e₃, C.slot_edge, ← C.pred_opposite hP c (u + 1), (r u).2]
  have hZ : P (C.slot (b, t + 1)) ↔ P (C.slot (c, u + 2)) := by
    rw [← C.slot_edge (b, t + 1), e₂, C.pred_opposite hP]
  have hY' : P (C.slot (c, u + 1)) ↔ P (C.slot (c, u + 3)) := by
    rw [← C.pred_opposite hP c (u + 1), (r u).2]
  have hZ' := C.pred_opposite hP c u
  have ha : a ∈ C.erased P ↔ P (C.slot (a, 1)) ∨ P (C.slot (c, u + 3)) := by
    rw [C.mem_erased hP a (s + 3), (r s).1, ya, hY, or_comm]
  have hb : b ∈ C.erased P ↔ P (C.slot (a, 1)) ∨ P (C.slot (c, u + 2)) := by
    rw [C.mem_erased hP b t, yb, hZ]
  have hc : c ∈ C.erased P ↔ P (C.slot (c, u + 2)) ∨ P (C.slot (c, u + 3)) := by
    rw [C.mem_erased hP c u, hY', ← hZ']
  refine ⟨h.closure_colours_slide hfree C, fun E E' e e' k k' => ?_⟩
  have hS : ∀ j, m j ∈ (h.slide hfree C).erased P ↔ j ∈ C.erased P := by
    intro j
    have hval : ∀ x, (h.slide hfree C).slot (m j, x) = D.slideColour a b c s t u C.slot (j, x) :=
      fun x => by simp [slide, Prod.map]
    by_cases hja : j = a
    · subst hja
      rw [(h.slide hfree C).mem_erased hP (m j) s, hval, hval, fa, fa1,
        pred_conj hP hy, ha]
    by_cases hjb : j = b
    · subst hjb
      rw [(h.slide hfree C).mem_erased hP (m j) (t + 3), (r t).1, hval, hval, fb, fb3,
        pred_conj hP hy, hb, or_comm]
    by_cases hjc : j = c
    · subst hjc
      rw [(h.slide hfree C).mem_erased hP (m j) u, hval, hval, fc, fc, pred_conj hP hy,
        pred_conj hP hy, C.mem_erased hP j u]
    have hsame : ∀ x, D.slideColour a b c s t u C.slot (j, x) = C.slot (j, x) := fun x => by
      simp [slideColour, hja, hjb, hjc,
        IsTriangle.slide_apply_of_ne (x := (j, x)) hja hjb hjc]
    rw [(h.slide hfree C).mem_erased hP (m j) 0, hval, hval, hsame, hsame, C.mem_erased hP j 0]
  by_cases hnone : a ∉ C.erased P ∧ b ∉ C.erased P ∧ c ∉ C.erased P
  · exact .of_eq (IsReidemeisterThree.kauffmanBracket_eq
      (h.isReidemeisterThree_erasure hfree k k' hS hnone.1 hnone.2.1 hnone.2.2))
  · have key : ∀ p q r : Prop, ¬(¬(p ∨ r) ∧ ¬(p ∨ q) ∧ ¬(q ∨ r)) →
        ((p ∨ r) ∨ p ∨ q) ∧ ((p ∨ q) ∨ q ∨ r) ∧ ((q ∨ r) ∨ p ∨ r) := fun p q r h => by
      by_cases p <;> by_cases q <;> simp_all
    rw [ha, hb, hc] at hnone
    obtain ⟨qab, qbc, qca⟩ := key _ _ _ hnone
    exact .of_eq (IsIso.kauffmanBracket_eq (h.isIso_erasure hfree k k' hS
      (by rwa [ha, hb]) (by rwa [hb, hc]) (by rwa [hc, ha])))

theorem IsReidemeisterThree.hasPartners (h : D.IsReidemeisterThree D') :
    HasPartners D D' M P := by
  obtain ⟨hfree, a, b, c, s, t, u, m, ht, hm⟩ := h
  have h : D.IsSlideOf a b c s t u D' m := ⟨ht, hm⟩
  exact ⟨fun C => ⟨_, h.erasuresRelated_slide hP hfree C⟩,
    fun C' => ⟨_, (h.reverse.erasuresRelated_slide hP hfree.symm C').symm⟩⟩

theorem ReidemeisterStep.hasPartners (h : D.ReidemeisterStep D') : HasPartners D D' M P := by
  obtain ⟨D₁, D₂, h₁, h₂, p₁, p₂, hstep⟩ := h
  have key : ∀ {X Y : UnorientedDiagram}, X.IsPlanar →
      (X.IsReidemeisterOne Y ∨ X.IsReidemeisterTwo Y ∨ X.IsReidemeisterThree Y) →
      HasPartners X Y M P := by
    intro X Y hX h
    rcases h with h | h | h
    exacts [h.hasPartners hP hX, h.hasPartners hP hX, h.hasPartners hP]
  have hmid : HasPartners D₁ D₂ M P := by
    rcases hstep with h | h
    exacts [key p₁ h, (key p₂ h).symm]
  exact ((h₁.hasPartners hP).trans hmid).trans (h₂.hasPartners hP).symm

theorem ReidemeisterEquiv.hasPartners (h : D.ReidemeisterEquiv D') : HasPartners D D' M P := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    exacts [h.hasPartners hP, h.hasPartners hP]
  | refl a => exact ⟨fun C => ⟨C, .refl C⟩, fun C => ⟨C, .refl C⟩⟩
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Reidemeister equivalent codes: every colouring has one with the same subgroup of colours on
the other code such that, after the crossings with a marked colour are erased from both, the
brackets differ by a power of `-A³`. -/
theorem ReidemeisterEquiv.exists_erasure_bracket (h : D.ReidemeisterEquiv D')
    (C : D.Colouring M) :
    ∃ C' : D'.Colouring M, Subgroup.closure C'.colours = Subgroup.closure C.colours ∧
      ∀ (E E' : UnorientedDiagram) (e : Fin E.numCrossings → Fin D.numCrossings)
        (e' : Fin E'.numCrossings → Fin D'.numCrossings), D.IsErasure (C.erased P) E e →
        D'.IsErasure (C'.erased P) E' e' → ∃ k : ℤ, E'.kauffmanBracket =
          ((kinkUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * E.kauffmanBracket := by
  obtain ⟨C', hclosure, hrel⟩ := (h.hasPartners hP).1 C
  exact ⟨C', hclosure, fun E E' e e' k k' => hrel k k'⟩

end Moves

end Canon.UnorientedDiagram
