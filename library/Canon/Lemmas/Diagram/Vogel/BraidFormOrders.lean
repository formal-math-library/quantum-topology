/-
The faces between two neighbouring Seifert circles of a code without defects.
-/
import Canon.Lemmas.Diagram.Vogel.BraidFormCircles
import Canon.Lemmas.Diagram.Pieces

/-!
# The faces between neighbouring Seifert circles

For an oriented code without defects, every face is either the face in the bottom middle corner of
a crossing, or runs along a circle without left neighbour, or along a circle without right
neighbour.  Euler's formula shows that no two crossings have the same bottom middle face.  So the
crossings between two neighbouring circles follow each other in the same cyclic order along both.

## Main results

* `Diagram.PD.eq_of_sameCycle_facePerm_bottom`: a face is the bottom middle face of at most one
  crossing.
* `Diagram.PD.exists_firstReturn_left`: a first return along the right circle is a first return
  along the left circle.
-/

namespace Diagram

namespace PD

variable {D : PD} {o : D.Orientation}

/-- Every circle is joined to a circle without left neighbour by crossings, left to right. -/
theorem exists_leftmostCircle (q : D.Circle (D.seifertResolution o))
    (hq : ∃ d, D.dartCircle (D.seifertResolution o) d = q) :
    ∃ z, ((∃ d, D.dartCircle (D.seifertResolution o) d = z) ∧ ∀ c, D.rightCircle o c ≠ z) ∧
      Relation.ReflTransGen (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b) z q := by
  obtain ⟨h, hh⟩ := D.exists_circle_numbering o
  have : IsTrans _ (fun a b : D.Circle (D.seifertResolution o) =>
    h a < h b) := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl (fun a b : D.Circle (D.seifertResolution o) =>
    h a < h b) := ⟨fun a => lt_irrefl (h a)⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl
    (fun a b : D.Circle (D.seifertResolution o) => h a < h b)
  induction q using wf.induction with
  | _ q ih =>
    by_cases hex : ∃ c, D.rightCircle o c = q
    · obtain ⟨c, rfl⟩ := hex
      obtain ⟨z, hz, hzc⟩ := ih (D.leftCircle o c) (by rw [hh]; linarith) ⟨_, rfl⟩
      exact ⟨z, hz, hzc.tail ⟨c, rfl, rfl⟩⟩
    · exact ⟨q, ⟨hq, fun c hc => hex ⟨c, hc⟩⟩, Relation.ReflTransGen.refl⟩

/-- Without defects only one circle without left neighbour is joined to a circle. -/
theorem leftmostCircle_unique (hD : ¬ D.HasDefect o)
    {z z' q : D.Circle (D.seifertResolution o)}
    (hz : ∀ c, D.rightCircle o c ≠ z) (hz' : ∀ c, D.rightCircle o c ≠ z')
    (h : Relation.ReflTransGen (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b) z q)
    (h' : Relation.ReflTransGen (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
      z' q) : z = z' := by
  induction h with
  | refl =>
    rcases h'.cases_tail with he | ⟨b, -, c, -, hc⟩
    · exact he
    · exact absurd hc (hz c)
  | tail _ hbc ih =>
    obtain ⟨c, rfl, rfl⟩ := hbc
    rcases h'.cases_tail with he | ⟨b, hb, c', rfl, hc'⟩
    · exact absurd he (hz' c)
    · rw [leftCircle_eq_of_rightCircle_eq hD hc'] at hb
      exact ih hb

/-- Without defects there are at most as many circles without left neighbour as pieces. -/
theorem natCard_leftmostCircles_le (hD : ¬ D.HasDefect o) :
    Nat.card {q : D.Circle (D.seifertResolution o) //
      (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} ≤ D.numPieces
          := by
  classical
  choose f hf using fun z : {q : D.Circle (D.seifertResolution o) //
    (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} => z.2.1
  -- crossings of one piece are joined to one circle without left neighbour
  have hrho : ∀ c c', D.Adj c c' → ∀ z, (∀ x, D.rightCircle o x ≠ z) →
      Relation.ReflTransGen (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
        z (D.leftCircle o c) →
      Relation.ReflTransGen (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
        z (D.leftCircle o c') := by
    rintro c c' ⟨i, rfl⟩ z hz h
    obtain ⟨z', ⟨-, hz'⟩, h'⟩ := exists_leftmostCircle (D.leftCircle o (D.edge (c, i)).1) ⟨_, rfl⟩
    have hr : Relation.ReflTransGen
        (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
        z (D.dartCircle (D.seifertResolution o) (c, i)) := by
      rcases D.dartCircle_eq_left_or_right o (c, i) with e | e <;> rw [e]
      exacts [h, h.tail ⟨c, rfl, rfl⟩]
    have hr' : Relation.ReflTransGen
        (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
        z' (D.dartCircle (D.seifertResolution o) (D.edge (c, i))) := by
      rcases D.dartCircle_eq_left_or_right o (D.edge (c, i)) with e | e <;> rw [e]
      exacts [h', h'.tail ⟨_, rfl, rfl⟩]
    rw [D.dartCircle_edge] at hr'
    rw [leftmostCircle_unique hD hz hz' hr hr']
    exact h'
  have hinj : Function.Injective fun z : {q : D.Circle (D.seifertResolution o) // (∃ d,
      D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} =>
      D.ball (f z).1 D.numCrossings := by
    intro z z' heq
    have hchain := (D.ball_eq_ball_iff (f z).1 (f z').1).1 heq
    have hleft : ∀ w : {q : D.Circle (D.seifertResolution o) //
        (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q},
        D.leftCircle o (f w).1 = w.1 := by
      intro w
      rcases D.dartCircle_eq_left_or_right o (f w) with e | e <;> rw [hf w] at e
      · exact e.symm
      · exact absurd e.symm (w.2.2 _)
    have hreach : ∀ x, Relation.ReflTransGen D.Adj (f z).1 x → Relation.ReflTransGen
        (fun a b => ∃ c, D.leftCircle o c = a ∧ D.rightCircle o c = b)
        z.1 (D.leftCircle o x) := by
      intro x hx
      induction hx with
      | refl => rw [hleft]
      | tail _ hab ih => exact hrho _ _ hab _ z.2.2 ih
    have hall := hreach _ hchain
    rw [hleft] at hall
    exact Subtype.ext (leftmostCircle_unique hD z.2.2 z'.2.2 hall Relation.ReflTransGen.refl)
  unfold numPieces
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card fun s hs => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Without defects there are as many circles without right neighbour as without left one. -/
theorem natCard_rightmostCircles_eq (hD : ¬ D.HasDefect o) :
    Nat.card {q : D.Circle (D.seifertResolution o) //
        (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.leftCircle o c ≠ q} =
      Nat.card {q : D.Circle (D.seifertResolution o) //
        (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} := by
  classical
  let S := Finset.univ.image (D.dartCircle (D.seifertResolution o))
  let P := Finset.univ.image fun c => (D.leftCircle o c, D.rightCircle o c)
  let L := Finset.univ.image (D.leftCircle o)
  let R := Finset.univ.image (D.rightCircle o)
  have hcard : ∀ (T : Finset (D.Circle (D.seifertResolution o)))
      (p : D.Crossing → D.Circle (D.seifertResolution o)),
      T = Finset.univ.image p →
      Nat.card {q // (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, p c ≠ q} = (S \
          T).card := by
    intro T p hT
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_of_subtype _ fun q => ?_
    simp [S, hT]
  rw [hcard L (D.leftCircle o) rfl, hcard R (D.rightCircle o) rfl]
  have hL : L.card = P.card := by
    have hi : Set.InjOn Prod.fst (SetLike.coe P) := by
      intro a ha b hb hab
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨⟨c, rfl⟩, ⟨c', rfl⟩⟩ := And.intro ha hb
      exact Prod.ext hab (rightCircle_eq_of_leftCircle_eq hD hab)
    rw [← Finset.card_image_of_injOn hi, Finset.image_image]
    rfl
  have hR : R.card = P.card := by
    have hi : Set.InjOn Prod.snd (SetLike.coe P) := by
      intro a ha b hb hab
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨⟨c, rfl⟩, ⟨c', rfl⟩⟩ := And.intro ha hb
      exact Prod.ext (leftCircle_eq_of_rightCircle_eq hD hab) hab
    rw [← Finset.card_image_of_injOn hi, Finset.image_image]
    rfl
  have hsubL : L ⊆ S := fun q hq => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsubR : R ⊆ S := fun q hq => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.card_sdiff_of_subset hsubL, Finset.card_sdiff_of_subset hsubR, hL, hR]

/-- A face with a dart at which a strand arrives followed later by one at which a strand leaves is
the bottom middle face of a crossing. -/
theorem exists_bottom_of_sameCycle {a b : D.Dart} (h : D.facePerm.SameCycle a b)
    (ha : o.out a = false) (hb : o.out b = true) :
    ∃ c, D.facePerm.SameCycle a (c, D.outLeft o c + 1) := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  obtain ⟨j, hj, hj'⟩ : ∃ j, o.out ((D.facePerm ^ j) a) = false ∧
      o.out ((D.facePerm ^ (j + 1)) a) = true := by
    by_contra hno
    have hall : ∀ j, o.out ((D.facePerm ^ j) a) = false := by
      intro j
      induction j with
      | zero => exact ha
      | succ j ih => exact Bool.eq_false_iff.2 fun ht => hno ⟨j, ih, ht⟩
    have := hall i
    rw [hi, hb] at this
    cases this
  rw [pow_succ', Equiv.Perm.mul_apply] at hj'
  refine ⟨(D.edge ((D.facePerm ^ j) a)).1, ⟨(j + 1 : ℕ), ?_⟩⟩
  rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
  rcases D.eq_of_out o (d := D.edge ((D.facePerm ^ j) a)) (by rw [o.out_edge, hj]; rfl) with e | e
  · exact (D.steps_of_edge_eq_outLeft o e).2
  · rw [(D.steps_of_edge_eq_outRight o e).2, out_outLeft_add_two] at hj'
    cases hj'

/-- **Without defects a face is the bottom middle face of at most one crossing.** -/
theorem eq_of_sameCycle_facePerm_bottom (hD : ¬ D.HasDefect o) {c c' : D.Crossing}
    (h : D.facePerm.SameCycle (c, D.outLeft o c + 1) (c', D.outLeft o c' + 1)) : c = c' := by
  classical
  choose rep hrep hrepc using fun d => D.exists_out_dartCircle_eq o d
  choose droot hdroot using fun q : {q : D.Circle (D.seifertResolution o) //
    (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} => q.2.1
  choose dtip hdtip using fun q : {q : D.Circle (D.seifertResolution o) //
    (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.leftCircle o c ≠ q} => q.2.1
  let Φ : D.Crossing ⊕
      ({q : D.Circle (D.seifertResolution o) //
          (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} ⊕
        {q : D.Circle (D.seifertResolution o) //
          (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.leftCircle o c ≠ q}) →
      Quotient (Equiv.Perm.SameCycle.setoid D.facePerm) :=
    Sum.elim (fun c => Quotient.mk _ (c, D.outLeft o c + 1))
      (Sum.elim (fun q => Quotient.mk _ (rep (droot q)))
        fun q => Quotient.mk _ (D.smooth (D.seifertResolution o) (rep (dtip q))))
  have hsurj : Function.Surjective Φ := by
    intro F
    induction F using Quotient.inductionOn with
    | h d =>
      by_cases hmix : ∃ e, D.facePerm.SameCycle d e ∧ o.out e ≠ o.out d
      · obtain ⟨e, he, hne⟩ := hmix
        obtain ⟨x, hx⟩ : ∃ c, D.facePerm.SameCycle d (c, D.outLeft o c + 1) := by
          cases hd : o.out d with
          | false => exact exists_bottom_of_sameCycle he hd (by simpa [hd] using hne)
          | true =>
            obtain ⟨x, hx⟩ := exists_bottom_of_sameCycle he.symm (by simpa [hd] using hne) hd
            exact ⟨x, he.trans hx⟩
        exact ⟨Sum.inl x, Quotient.sound (s := Equiv.Perm.SameCycle.setoid D.facePerm) hx.symm⟩
      -- otherwise the face runs along one circle
      have hconst : ∀ e, D.facePerm.SameCycle d e → o.out e = o.out d := fun e he =>
        not_not.1 fun hne => hmix ⟨e, he, hne⟩
      have hsame : ∀ e, D.facePerm.SameCycle d e → D.seifertPerm o e = D.facePerm e := by
        intro e he
        have h1 := hconst e he
        have h2 := hconst (D.facePerm e) (Equiv.Perm.sameCycle_apply_right.2 he)
        cases hd : o.out d with
        | true =>
          rw [hd] at h1 h2
          rcases D.eq_of_not_out o (d := D.edge e) (by rw [o.out_edge, h1]; rfl) with he' | he'
          · rw [(D.steps_of_edge_eq_right o he').2, out_outLeft_add_three] at h2
            cases h2
          · rw [(D.steps_of_edge_eq_left o he').1, (D.steps_of_edge_eq_left o he').2]
        | false =>
          rw [hd] at h1 h2
          rcases D.eq_of_out o (d := D.edge e) (by rw [o.out_edge, h1]; rfl) with he' | he'
          · rw [(D.steps_of_edge_eq_outLeft o he').2, out_outLeft_add_one] at h2
            cases h2
          · rw [(D.steps_of_edge_eq_outRight o he').1, (D.steps_of_edge_eq_outRight o he').2]
      have hall : ∀ e, (D.seifertPerm o).SameCycle d e → D.facePerm.SameCycle d e := by
        intro e he
        obtain ⟨i, hi⟩ := he.exists_nat_pow_eq
        rw [← hi]
        clear hi he e
        induction i with
        | zero => exact .refl _ _
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hsame _ ih]
          exact Equiv.Perm.sameCycle_apply_right.2 ih
      cases hd : o.out d with
      | true =>
        have hroot : ∀ x, D.rightCircle o x ≠ D.dartCircle (D.seifertResolution o) d := by
          intro x hx
          have h1 : D.facePerm.SameCycle d (x, D.outLeft o x + 1) :=
            hall _ (D.sameCycle_of_dartCircle_eq o (by rw [hd, out_outLeft_add_one]) hx.symm)
          have h2 := hconst (D.edge (x, D.outLeft o x)) (h1.trans
            (Equiv.Perm.SameCycle.symm ⟨1, by
              rw [zpow_one, (D.steps_of_edge_eq_outLeft o (D.edge_edge _)).2]⟩))
          rw [o.out_edge, out_outLeft, hd] at h2
          cases h2
        exact ⟨Sum.inr (Sum.inl ⟨D.dartCircle (D.seifertResolution o) d, ⟨d, rfl⟩, hroot⟩),
          Quotient.sound (s := Equiv.Perm.SameCycle.setoid D.facePerm)
            (hall _ (D.sameCycle_of_dartCircle_eq o (by rw [hd, hrep])
              (by rw [hrepc, hdroot]))).symm⟩
      | false =>
        have htip : ∀ x, D.leftCircle o x ≠ D.dartCircle (D.seifertResolution o) d := by
          intro x hx
          have h1 : D.facePerm.SameCycle d (x, D.outLeft o x + 3) :=
            hall _ (D.sameCycle_of_dartCircle_eq o (by rw [hd, out_outLeft_add_three])
              ((D.dartCircle_above o x).2.trans hx).symm)
          have h2 := hconst (D.edge (x, D.outLeft o x + 2)) (h1.trans
            (Equiv.Perm.SameCycle.symm ⟨1, by
              rw [zpow_one, (D.steps_of_edge_eq_right o (D.edge_edge _)).2]⟩))
          rw [o.out_edge, out_outLeft_add_two, hd] at h2
          cases h2
        refine ⟨Sum.inr (Sum.inr ⟨D.dartCircle (D.seifertResolution o) d, ⟨d, rfl⟩, htip⟩),
          Quotient.sound (s := Equiv.Perm.SameCycle.setoid D.facePerm) (hall _ ?_).symm⟩
        exact D.sameCycle_of_dartCircle_eq o (by rw [out_smooth_seifert, hrep, hd]; rfl)
          (by rw [dartCircle_smooth, hrepc, hdtip])
  have hle : Nat.card (D.Crossing ⊕
      ({q : D.Circle (D.seifertResolution o) //
          (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.rightCircle o c ≠ q} ⊕
        {q : D.Circle (D.seifertResolution o) //
          (∃ d, D.dartCircle (D.seifertResolution o) d = q) ∧ ∀ c, D.leftCircle o c ≠ q})) ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.facePerm)) := by
    rw [Nat.card_sum, Nat.card_sum, natCard_rightmostCircles_eq hD, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← numCycles_eq_card_quotient]
    have h1 := natCard_leftmostCircles_le hD
    have h2 : numCycles D.facePerm = D.numCrossings + 2 * D.numPieces := D.numFaces_eq
    omega
  exact Sum.inl_injective ((hsurj.bijective_of_nat_card_le hle).1
    (show Φ (Sum.inl c) = Φ (Sum.inl c') from
      Quotient.sound (s := Equiv.Perm.SameCycle.setoid D.facePerm) h))

/-- **The cyclic orders of the crossings between neighbouring circles agree.**  Let the circle
that leaves `c` below on the right pass `m` steps, meeting only crossings with it on their left,
until it next leaves a crossing `c'` below on the right.  Then the circle that leaves `c` below on
the left next leaves a crossing below on the left at `c'`. -/
theorem exists_firstReturn_left (hD : ¬ D.HasDefect o) {c c' : D.Crossing} {m : ℕ} (hm : 0 < m)
    (hend : (D.seifertPerm o ^ m) (c, D.outLeft o c + 1) = (c', D.outLeft o c' + 1))
    (hmid : ∀ i, 0 < i → i < m → ∃ x,
      (D.seifertPerm o ^ i) (c, D.outLeft o c + 1) = (x, D.outLeft o x)) :
    ∃ m', 0 < m' ∧ (D.seifertPerm o ^ m') (c, D.outLeft o c) = (c', D.outLeft o c') ∧
      ∀ i, 0 < i → i < m' → ∃ x,
        (D.seifertPerm o ^ i) (c, D.outLeft o c) = (x, D.outLeft o x + 1) := by
  have hne : ∀ k : ZMod 4, k ≠ k + 1 ∧ k + 2 ≠ k + 3 := by decide
  have hinj : ∀ {x y : D.Crossing}, (x, D.outLeft o x) ≠ (y, D.outLeft o y + 1) := by
    intro x y hxy
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hxy
    exact (hne _).1 hk
  -- down the right circle along the face
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hdown : ∀ i ≤ l, (D.facePerm ^ i) (c, D.outLeft o c + 1) =
      (D.seifertPerm o ^ i) (c, D.outLeft o c + 1) ∧
        o.out ((D.seifertPerm o ^ i) (c, D.outLeft o c + 1)) = true := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl, D.out_outLeft_add_one o c⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := hmid (i + 1) (by omega) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply] at hx
      rw [pow_succ' D.facePerm, pow_succ' (D.seifertPerm o), Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, h1, D.out_seifertPerm o]
      refine ⟨?_, h2⟩
      rcases D.eq_of_not_out o (d := D.edge ((D.seifertPerm o ^ i) (c, D.outLeft o c + 1)))
        (by rw [o.out_edge, h2]; rfl) with e | e
      · rw [(D.steps_of_edge_eq_right o e).1] at hx
        exact absurd hx.symm hinj
      · rw [(D.steps_of_edge_eq_left o e).1, (D.steps_of_edge_eq_left o e).2]
  -- the turn at the top of the crossing reached
  have hturn : D.facePerm.SameCycle (c, D.outLeft o c + 1) (c', D.outLeft o c' + 3) := by
    obtain ⟨h1, h2⟩ := hdown l le_rfl
    refine ⟨(l + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, h1]
    rw [pow_succ', Equiv.Perm.mul_apply] at hend
    rcases D.eq_of_not_out o (d := D.edge ((D.seifertPerm o ^ l) (c, D.outLeft o c + 1)))
      (by rw [o.out_edge, h2]; rfl) with e | e
    · rw [(D.steps_of_edge_eq_right o e).1] at hend
      obtain ⟨hc, -⟩ := Prod.mk.inj hend
      rw [(D.steps_of_edge_eq_right o e).2, hc]
    · rw [(D.steps_of_edge_eq_left o e).1] at hend
      exact absurd hend hinj
  -- back along the left circle
  set u := ((c', D.outLeft o c' + 3) : D.Dart) with hu
  have hex : ∃ i, 0 < i ∧ ∃ x, (D.seifertPerm o ^ i) u = (x, D.outLeft o x + 3) := by
    refine ⟨orderOf (D.seifertPerm o), orderOf_pos _, c', ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  obtain ⟨m', ⟨hpos, x, hx⟩, hmin⟩ : ∃ m', (0 < m' ∧ ∃ x,
      (D.seifertPerm o ^ m') u = (x, D.outLeft o x + 3)) ∧
      ∀ i < m', ¬ (0 < i ∧ ∃ x, (D.seifertPerm o ^ i) u = (x, D.outLeft o x + 3)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hin : ∀ i, o.out ((D.seifertPerm o ^ i) u) = false := by
    intro i
    induction i with
    | zero => exact D.out_outLeft_add_three o c'
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, D.out_seifertPerm o, ih]
  obtain ⟨l', rfl⟩ : ∃ l', m' = l' + 1 := ⟨m' - 1, by omega⟩
  have hback : ∀ i ≤ l', (D.facePerm ^ i) u = (D.seifertPerm o ^ i) u := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [pow_succ' D.facePerm, pow_succ' (D.seifertPerm o), Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih (by omega)]
      rcases D.eq_of_out o (d := D.edge ((D.seifertPerm o ^ i) u))
        (by rw [o.out_edge, hin]; rfl) with e | e
      · refine absurd ⟨by omega, (D.edge ((D.seifertPerm o ^ i) u)).1, ?_⟩
          (hmin (i + 1) (by omega))
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (D.steps_of_edge_eq_outLeft o e).1
      · rw [(D.steps_of_edge_eq_outRight o e).1, (D.steps_of_edge_eq_outRight o e).2]
  have hxc : x = c := by
    refine (eq_of_sameCycle_facePerm_bottom hD (hturn.trans ?_)).symm
    refine ⟨(l' + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hback l' le_rfl]
    rw [pow_succ', Equiv.Perm.mul_apply] at hx
    rcases D.eq_of_out o (d := D.edge ((D.seifertPerm o ^ l') u))
      (by rw [o.out_edge, hin]; rfl) with e | e
    · rw [(D.steps_of_edge_eq_outLeft o e).1] at hx
      obtain ⟨hxe, -⟩ := Prod.mk.inj hx
      rw [(D.steps_of_edge_eq_outLeft o e).2, hxe]
    · rw [(D.steps_of_edge_eq_outRight o e).1] at hx
      obtain ⟨rfl, hk⟩ := Prod.mk.inj hx
      exact absurd hk (hne _).2
  rw [hxc] at hx
  -- turn the way back round
  have hrev : ∀ i j, (D.seifertPerm o ^ i)
      (D.smooth (D.seifertResolution o) ((D.seifertPerm o ^ (i + j)) u)) =
        D.smooth (D.seifertResolution o) ((D.seifertPerm o ^ j) u) := by
    intro i
    induction i with
    | zero => exact fun j => by rw [zero_add]; rfl
    | succ i ih =>
      intro j
      rw [show i + 1 + j = (i + j) + 1 by omega, pow_succ (D.seifertPerm o) i,
        pow_succ' (D.seifertPerm o) (i + j), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        seifertPerm_smooth_seifertPerm, ih]
  have hstart : D.smooth (D.seifertResolution o) ((D.seifertPerm o ^ (l' + 1)) u) =
      (c, D.outLeft o c) := by
    rw [hx, (D.smooth_outLeft o c).2.2.2]
  refine ⟨l' + 1, hpos, ?_, fun i hi0 him => ?_⟩
  · have h := hrev (l' + 1) 0
    rw [add_zero, hstart] at h
    rw [h, pow_zero, Equiv.Perm.one_apply, hu, (D.smooth_outLeft o c').2.2.2]
  · obtain ⟨j, hj⟩ : ∃ j, l' + 1 = i + j := ⟨l' + 1 - i, by omega⟩
    have h := hrev i j
    rw [← hj, hstart] at h
    rw [h]
    rcases D.eq_of_not_out o (hin j) with e | e
    · exact ⟨_, by rw [e, (D.smooth_outLeft o _).2.2.1]⟩
    · exact absurd ⟨by omega, _, e⟩ (hmin j (by omega))

end PD

end Diagram
