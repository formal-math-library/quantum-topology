/-
Connectedness of a union of faces of a glued code and of its halves.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Halves

/-!
# Connectedness

The search for the corners of a disc reaches a union of faces of a glued code from any of its
corners exactly when it does so in each half and, if both halves are there, some square joins
them.  For one direction the labels at the extra point must be one run.

## Main definitions

* `BorderedFloer.CodeGluing.IsLinked`: every corner is reached from every other.

## Main statements

* `BorderedFloer.CodeGluing.isEmbeddedDisc_iff`: discs by the Euler count and linkedness.
* `BorderedFloer.CodeGluing.IsGluedCode.isLinked_leftHalf`: halves of linked sets are linked.
* `BorderedFloer.CodeGluing.IsGluedCode.isLinked_of_halves`: the converse.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {S : Finset (Fin n × ZMod 4)}
  {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}

/-- A property of one corner of `S` that passes along steps inside `S` holds on all of `S`. -/
def IsLinked (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (S : Finset (Fin n × ZMod 4)) : Prop :=
  ∀ Q : Fin n × ZMod 4 → Prop, (∀ a ∈ S, ∀ b ∈ S, IsStep edge a b → Q a → Q b) →
    ∀ d ∈ S, Q d → ∀ a ∈ S, Q a

/-- A property that passes along steps passes back to the previous corner of a circuit. -/
theorem of_faceNext (hedge : ∀ d, edge (edge d) = d) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    {Q : Fin n × ZMod 4 → Prop} (hQ : ∀ a ∈ S, ∀ b ∈ S, IsStep edge a b → Q a → Q b)
    {d : Fin n × ZMod 4} (hd : d ∈ S) (h : Q (faceNext edge d)) : Q d := by
  have hper := (faceNext_injective hedge).mem_periodicPts d
  have hit : ∀ i, Q ((faceNext edge)^[i + 1] d) := fun i => by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [iterate_succ_apply']
      exact hQ _ ((iterate_mem_iff hS _ _).2 hd) _ ((hS _).2 ((iterate_mem_iff hS _ _).2 hd))
        (Or.inr (Or.inr rfl)) ih
  have := hit (minimalPeriod (faceNext edge) d - 1)
  rwa [Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hper),
    isPeriodicPt_minimalPeriod _ d] at this

/-- **An embedded disc is a linked set with the right Euler count.** -/
theorem isEmbeddedDisc_iff (hedge : ∀ d, edge (edge d) = d)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) :
    IsEmbeddedDisc edge S ↔
      2 * (S.image Prod.fst).card + 2 * (S.image (faceOf edge)).card =
        2 + (Finset.univ.filter fun d : Fin n × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card ∧
      (∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) ∧
      S.Nonempty ∧ IsLinked edge S := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨d₀, hd₀, hgrow⟩
    refine ⟨⟨d₀, hd₀⟩, fun Q hQ d hd hQd a ha => ?_⟩
    have hall := (iterate_grow_eq_iff_forall hd₀).1 hgrow
    -- the property holds at the first corner, as one can step backwards
    have hback : Q d₀ := hall (fun c => Q c → Q d₀) id (fun x hx y hy hxy hx' hQy => hx' ?_) d hd
      hQd
    · exact hall Q hback hQ a ha
    · rcases hxy with e | e | e
      · exact hQ y hy x hx (Or.inr (Or.inl (Prod.ext (congrArg Prod.fst e).symm
          (by rw [e]; exact (add_sub_cancel_right _ _).symm)))) hQy
      · exact hQ y hy x hx (Or.inl (Prod.ext (congrArg Prod.fst e).symm
          (by rw [e]; exact (sub_add_cancel _ _).symm))) hQy
      · exact of_faceNext hedge hS hQ hx (e ▸ hQy)
  · rintro ⟨⟨d, hd⟩, h⟩
    exact ⟨d, hd, (iterate_grow_eq_iff_forall hd).2 fun Q hQ hstep => h Q hstep d hd hQ⟩

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hS : IsFaceUnion edge P S)

include H h₁ h₂ hS in
/-- The next corner of one of `S` in the first piece stays there or crosses at a label. -/
theorem faceNext_left_cases (p : {p // p ≠ p₁}) (k : ZMod 4) (hd : (e (Sum.inl p), k) ∈ S) :
    (∃ (p' : {p // p ≠ p₁}) (k' : ZMod 4), faceNext edge₁ (p.1, k) = (p'.1, k') ∧
        faceNext edge (e (Sum.inl p), k) = (e (Sum.inl p'), k')) ∨
      ∃ (j : ZMod 4) (q : {q // q ≠ p₂}) (i : ZMod 4), faceNext edge₁ (p.1, k) = (p₁, j) ∧
        (p₁, j) ∈ leftHalf edge₁ e S ∧
        faceNext edge (e (Sum.inl p), k) = (e (Sum.inr q), i) := by
  obtain ⟨⟨r, k'⟩, hc⟩ : ∃ c, faceNext edge₁ (p.1, k) = c := ⟨_, rfl⟩
  by_cases hr : r = p₁
  · subst hr
    have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
    have hmem : (r, k') ∈ leftHalf edge₁ e S := hc ▸ (hL.1 _).2 ((mem_leftHalf p k).2 hd)
    have hR : (p₂, -k') ∈ rightHalf edge₂ e S :=
      (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rwa [neg_neg])
    have hne := h₂.faceNext_fst_ne ((H.symm.isFaceUnion_leftHalf h₂ h₁ hS).2 _ hR)
    exact Or.inr ⟨k', ⟨_, hne⟩, _, hc, hmem,
      H.faceNext_left_right p ⟨_, hne⟩ (k' := (faceNext edge₂ (p₂, -k')).2) hc rfl⟩
  · exact Or.inl ⟨⟨r, hr⟩, k', hc, H.faceNext_left p ⟨r, hr⟩ hc⟩

include H h₁ h₂ hS in
/-- **The first half of a linked union of faces is linked**, when its labels form one run. -/
theorem isLinked_leftHalf (hlink : IsLinked edge S)
    (hrun : (p₁, 1) ∈ leftHalf edge₁ e S → (p₁, 3) ∈ leftHalf edge₁ e S →
      (p₁, 2) ∈ leftHalf edge₁ e S) :
    IsLinked edge₁ (leftHalf edge₁ e S) := by
  intro Q hQ d hd hQd c hc
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  set L := leftHalf edge₁ e S with hLdef
  have hnext : ∀ x ∈ L, Q x → Q (faceNext edge₁ x) := fun x hx hQx =>
    hQ x hx _ ((hL.1 x).2 hx) (Or.inr (Or.inr rfl)) hQx
  -- the labels hold the property together
  have hlabels : (∃ j, (p₁, j) ∈ L ∧ Q (p₁, j)) → ∀ j, (p₁, j) ∈ L → Q (p₁, j) := by
    rintro ⟨i, hi, hQi⟩ j hj
    have h0 : (p₁, (0 : ZMod 4)) ∉ L := fun h => hL.2 _ h h₁.base_mem
    have up : ∀ i, (p₁, i) ∈ L → (p₁, i + 1) ∈ L → Q (p₁, i) → Q (p₁, i + 1) := fun i ha hb =>
      hQ _ ha _ hb (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm)))
    have down : ∀ i, (p₁, i) ∈ L → (p₁, i + 1) ∈ L → Q (p₁, i + 1) → Q (p₁, i) := fun i ha hb =>
      hQ _ hb _ ha (Or.inl rfl)
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl <;> rcases key j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd ‹(p₁, (0 : ZMod 4)) ∈ L› h0
      | exact hQi
      | exact up _ hi hj hQi
      | exact down _ hj hi hQi
      | exact up 2 (hrun hi hj) hj (up 1 hi (hrun hi hj) hQi)
      | exact down 1 hj (hrun hj hi) (down 2 (hrun hj hi) hi hQi)
  let Q' : Fin n × ZMod 4 → Prop := fun r =>
    Sum.elim (fun p => Q (p.1, r.2)) (fun _ => ∃ j, (p₁, j) ∈ L ∧ Q (p₁, j)) (e.symm r.1)
  have hQ' : ∀ x ∈ S, ∀ y ∈ S, IsStep edge x y → Q' x → Q' y := by
    rintro ⟨r, k⟩ hx ⟨r', k'⟩ hy hxy hQx
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl] at hQx
      have hxL : (p.1, k) ∈ L := (mem_leftHalf p k).2 hx
      rcases hxy with e' | e' | e'
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e'
        obtain rfl : e (Sum.inl p) = r' := e₁
        simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl]
        exact hQ _ hxL _ ((mem_leftHalf p k').2 hy) (Or.inl rfl) hQx
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e'
        obtain rfl : e (Sum.inl p) = r' := e₁
        simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl]
        exact hQ _ hxL _ ((mem_leftHalf p k').2 hy) (Or.inr (Or.inl rfl)) hQx
      · rcases H.faceNext_left_cases h₁ h₂ hS p k hx with
          ⟨p', l, h, h'⟩ | ⟨j, q, l, h, hj, h'⟩ <;> rw [h'] at e' <;> rw [← e'] <;>
          simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        · exact h ▸ hnext _ hxL hQx
        · exact ⟨j, hj, h ▸ hnext _ hxL hQx⟩
    · simp only [Q', Equiv.symm_apply_apply, Sum.elim_inr] at hQx
      rcases hxy with e' | e' | e'
      · obtain rfl : e (Sum.inr q) = r' := congrArg Prod.fst e'
        simpa [Q'] using hQx
      · obtain rfl : e (Sum.inr q) = r' := congrArg Prod.fst e'
        simpa [Q'] using hQx
      · rcases H.symm.faceNext_left_cases h₂ h₁ hS q k hx with
          ⟨q', l, -, h'⟩ | ⟨j, p, l, h, hj, h'⟩ <;>
          simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr] at h' <;>
          rw [h'] at e' <;> rw [← e'] <;>
          simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        · exact hQx
        · -- the crossing enters the first piece just after a label
          have hj' : (p₁, -j) ∈ L := (H.mem_rightHalf_iff h₁ h₂ hS j).1 hj
          have hne := h₁.faceNext_fst_ne (hL.2 _ hj')
          have h'' := H.symm.faceNext_left_right q ⟨_, hne⟩
            (k' := (faceNext edge₁ (p₁, -j)).2) h rfl
          simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr] at h''
          rw [h'] at h''
          obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 h''
          obtain rfl : p = ⟨_, hne⟩ := Sum.inl_injective (e.injective e₁)
          exact hnext _ hj' (hlabels hQx _ hj')
  -- start in `S`
  have hall : ∀ x ∈ S, Q' x := by
    obtain ⟨r, k⟩ := d
    by_cases hr : r = p₁
    · subst hr
      obtain ⟨hne, hmem⟩ := (mem_leftHalf_point k).1 hd
      exact hlink Q' hQ' _ hmem (by simpa [Q'] using hnext _ hd hQd)
    · exact hlink Q' hQ' _ ((mem_leftHalf ⟨r, hr⟩ k).1 hd) (by simpa [Q'] using hQd)
  obtain ⟨r, k⟩ := c
  by_cases hr : r = p₁
  · subst hr
    obtain ⟨hne, hmem⟩ := (mem_leftHalf_point k).1 hc
    have := hall _ hmem
    simp only [Q', Equiv.symm_apply_apply, Sum.elim_inl] at this
    exact of_faceNext h₁.edge_edge hL.1 hQ hc this
  · simpa [Q'] using hall _ ((mem_leftHalf ⟨r, hr⟩ k).1 hc)

include H h₁ h₂ hS in
/-- A property that passes along steps spreads over a linked first half. -/
theorem forall_left (hlink : IsLinked edge₁ (leftHalf edge₁ e S)) {Q : Fin n × ZMod 4 → Prop}
    (hQ : ∀ x ∈ S, ∀ y ∈ S, IsStep edge x y → Q x → Q y) {p : {p // p ≠ p₁}} {k : ZMod 4}
    (hd : (e (Sum.inl p), k) ∈ S) (hQd : Q (e (Sum.inl p), k)) (p' : {p // p ≠ p₁}) (k' : ZMod 4)
    (hd' : (e (Sum.inl p'), k') ∈ S) : Q (e (Sum.inl p'), k') := by
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  set L := leftHalf edge₁ e S with hLdef
  let lift : Fin m₁ × ZMod 4 → Prop := fun c => ∀ h : c.1 ≠ p₁, Q (e (Sum.inl ⟨c.1, h⟩), c.2)
  let Q₁ : Fin m₁ × ZMod 4 → Prop := fun c =>
    if c.1 = p₁ then lift (faceNext edge₁ c) else lift c
  -- the two corners beside a label
  have hsides : ∀ j, (p₁, j) ∈ L → ∃ (r r' : {p // p ≠ p₁}) (i i' : ZMod 4),
      faceNext edge₁ (p₁, j) = (r.1, i) ∧ faceNext edge₁ (r'.1, i') = (p₁, j) ∧
      (e (Sum.inl r), i) ∈ S ∧ (e (Sum.inl r'), i') ∈ S ∧
      faceNext edge (e (Sum.inl r), i) = (e (Sum.inl r'), i') := fun j hj => by
    obtain ⟨ha, ha', t, -⟩ := h₁.triangle (hL.2 _ hj)
    exact ⟨⟨_, ha⟩, ⟨_, ha'⟩, _, _, rfl, t, (mem_leftHalf _ _).1 ((hL.1 _).2 hj),
      (mem_leftHalf _ _).1 ((hL.1 _).2 ((hL.1 _).2 hj)), H.faceNext_left ⟨_, ha⟩ ⟨_, ha'⟩ rfl⟩
  -- neighbouring labels have neighbouring sides
  have hnb : ∀ i, (p₁, i) ∈ L → (p₁, i + 1) ∈ L →
      (lift (faceNext edge₁ (p₁, i)) ↔ lift (faceNext edge₁ (p₁, i + 1))) := fun i hi hi' => by
    obtain ⟨r, r', u, u', hA, hA', hrS, hr'S, hnext⟩ := hsides i hi
    obtain ⟨s, -, v, -, hB, -, hsS, -, -⟩ := hsides (i + 1) hi'
    have he := edge_eq_of_faceNext_eq hA'
    have he' := edge_eq_of_faceNext_eq hB
    rw [← he, h₁.edge_edge] at he'
    obtain ⟨hrs, rfl⟩ := Prod.ext_iff.1 he'
    obtain rfl : r' = s := Subtype.ext hrs
    rw [hA, hB]
    constructor
    · intro h _
      exact hQ _ hr'S _ hsS (Or.inl rfl) (hQ _ hrS _ hr'S (Or.inr (Or.inr hnext)) (h r.2))
    · intro h _
      refine of_faceNext H.edge_edge hS.1 hQ hrS (hnext ▸ ?_)
      exact hQ _ hsS _ hr'S (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm)))
        (h r'.2)
  have hQ₁ : ∀ x ∈ L, ∀ y ∈ L, IsStep edge₁ x y → Q₁ x → Q₁ y := by
    rintro ⟨r, i⟩ hx ⟨r', i'⟩ hy hxy hQx
    by_cases hr : r = p₁
    · subst hr
      simp only [Q₁, if_true] at hQx
      rcases hxy with e' | e' | e'
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
        obtain rfl : r = r' := e₁
        obtain rfl : i = i' + 1 := e₂
        simp only [Q₁, if_true]
        exact (hnb i' hy hx).2 hQx
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
        obtain rfl : r = r' := e₁
        obtain rfl : i = i' - 1 := e₂
        simp only [Q₁, if_true]
        have := (hnb (i' - 1) hx (by rwa [sub_add_cancel])).1 hQx
        rwa [sub_add_cancel] at this
      · have hne : r' ≠ r := fun h => h₁.faceNext_fst_ne (hL.2 _ hx) (by rw [e']; exact h)
        simp only [Q₁, hne, if_false]
        exact e' ▸ hQx
    · simp only [Q₁, hr, if_false] at hQx
      have hxS : (e (Sum.inl ⟨r, hr⟩), i) ∈ S := (mem_leftHalf ⟨r, hr⟩ i).1 hx
      rcases hxy with e' | e' | e'
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
        obtain rfl : r = r' := e₁
        obtain rfl : i = i' + 1 := e₂
        simp only [Q₁, hr, if_false]
        exact fun _ => hQ _ hxS _ ((mem_leftHalf ⟨r, hr⟩ i').1 hy) (Or.inl rfl) (hQx hr)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
        obtain rfl : r = r' := e₁
        obtain rfl : i = i' - 1 := e₂
        simp only [Q₁, hr, if_false]
        exact fun _ => hQ _ hxS _ ((mem_leftHalf ⟨r, hr⟩ i').1 hy) (Or.inr (Or.inl rfl)) (hQx hr)
      · by_cases hr' : r' = p₁
        · subst hr'
          obtain ⟨u, u', v, v', hA, hA', huS, -, hnext⟩ := hsides i' hy
          simp only [Q₁, if_true, hA]
          obtain ⟨hru, rfl⟩ := Prod.ext_iff.1 (faceNext_injective h₁.edge_edge (e'.trans hA'.symm))
          obtain rfl : (⟨r, hr⟩ : {p // p ≠ r'}) = u' := Subtype.ext hru
          exact fun _ => of_faceNext H.edge_edge hS.1 hQ huS (hnext ▸ hQx hr)
        · simp only [Q₁, hr', if_false]
          exact fun _ => hQ _ hxS _ ((mem_leftHalf ⟨r', hr'⟩ i').1 hy)
            (Or.inr (Or.inr (H.faceNext_left ⟨r, hr⟩ ⟨r', hr'⟩ e'))) (hQx hr)
  have := hlink Q₁ hQ₁ (p.1, k) ((mem_leftHalf p k).2 hd)
    (by simp only [Q₁, p.2, if_false]; exact fun _ => hQd) (p'.1, k') ((mem_leftHalf p' k').2 hd')
  simp only [Q₁, p'.2, if_false] at this
  exact this p'.2

include H h₁ h₂ hS in
/-- A property of the first half passes into the second across a label. -/
theorem exists_right_of_label {j : ZMod 4} (hj : (p₁, j) ∈ leftHalf edge₁ e S)
    {Q : Fin n × ZMod 4 → Prop} (hQ : ∀ x ∈ S, ∀ y ∈ S, IsStep edge x y → Q x → Q y)
    (hall : ∀ p k, (e (Sum.inl p), k) ∈ S → Q (e (Sum.inl p), k)) :
    ∃ (q : {q // q ≠ p₂}) (k : ZMod 4), (e (Sum.inr q), k) ∈ S ∧ Q (e (Sum.inr q), k) := by
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  obtain ⟨-, ha', t, -⟩ := h₁.triangle (hL.2 _ hj)
  have hdS : (e (Sum.inl ⟨_, ha'⟩), (faceNext edge₁ (faceNext edge₁ (p₁, j))).2) ∈ S :=
    (mem_leftHalf _ _).1 ((hL.1 _).2 ((hL.1 _).2 hj))
  rcases H.faceNext_left_cases h₁ h₂ hS ⟨_, ha'⟩ _ hdS with
    ⟨p', l, h, -⟩ | ⟨i, q, l, -, -, h'⟩
  · exact absurd (congrArg Prod.fst (h.symm.trans t)) p'.2
  · exact ⟨q, l, h' ▸ (hS.1 _).2 hdS,
      h' ▸ hQ _ hdS _ ((hS.1 _).2 hdS) (Or.inr (Or.inr rfl)) (hall _ _ hdS)⟩

include H h₁ h₂ hS in
/-- **A union of faces with linked halves is linked**, when it lies in one piece or has a
label. -/
theorem isLinked_of_halves (hl : IsLinked edge₁ (leftHalf edge₁ e S))
    (hr : IsLinked edge₂ (rightHalf edge₂ e S))
    (hmeet : (∀ q k, (e (Sum.inr q), k) ∉ S) ∨ (∀ p k, (e (Sum.inl p), k) ∉ S) ∨
      ∃ j, (p₁, j) ∈ leftHalf edge₁ e S) :
    IsLinked edge S := by
  intro Q hQ d hd hQd
  obtain ⟨r, k⟩ := d
  have hR : ∀ j, (p₁, j) ∈ leftHalf edge₁ e S → (p₂, -j) ∈ rightHalf edge₂ e S := fun j hj =>
    (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rwa [neg_neg])
  have hleft : ∀ p i, (e (Sum.inl p), i) ∈ S → Q (e (Sum.inl p), i) →
      ∀ p' i', (e (Sum.inl p'), i') ∈ S → Q (e (Sum.inl p'), i') := fun p i h h' =>
    H.forall_left h₁ h₂ hS hl hQ h h'
  have hright : ∀ q i, (e (Sum.inr q), i) ∈ S → Q (e (Sum.inr q), i) →
      ∀ q' i', (e (Sum.inr q'), i') ∈ S → Q (e (Sum.inr q'), i') := fun q i h h' =>
    H.symm.forall_left h₂ h₁ hS hr hQ h h'
  rintro ⟨r', k'⟩ hd'
  obtain ⟨p | q, rfl⟩ := e.surjective r <;> obtain ⟨p' | q', rfl⟩ := e.surjective r'
  · exact hleft p k hd hQd p' k' hd'
  · rcases hmeet with h | h | ⟨j, hj⟩
    · exact absurd hd' (h q' k')
    · exact absurd hd (h p k)
    · obtain ⟨q, i, h, h'⟩ := H.exists_right_of_label h₁ h₂ hS hj hQ (hleft p k hd hQd)
      exact hright q i h h' q' k' hd'
  · rcases hmeet with h | h | ⟨j, hj⟩
    · exact absurd hd (h q k)
    · exact absurd hd' (h p' k')
    · obtain ⟨p, i, h, h'⟩ := H.symm.exists_right_of_label h₂ h₁ hS (hR j hj) hQ
        (hright q k hd hQd)
      exact hleft p i h h' p' k' hd'
  · exact hright q k hd hQd q' k' hd'

end IsGluedCode

end BorderedFloer.CodeGluing
