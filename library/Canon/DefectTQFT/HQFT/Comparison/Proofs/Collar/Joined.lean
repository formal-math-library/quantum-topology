/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Cells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.GluedSystem

/-!
# Equal points of the collar are joined by its gluing

Over a point of a triangle the weights on the new vertices up to that at the first vertex are
taken in the tetrahedron there, the others in the one at the second vertex, and the two meet in a
glued face.  A step across an edge lifts to the tetrahedron of a corner on that edge.

## Main results

* `FieldTheoryResults.PinchCollar.Pattern.eqvGen_of_cell_eq`: equal points are joined.
* `FieldTheoryResults.PinchCollar.Pattern.exists_cell_eq`: the tetrahedra cover the collar.
-/

open Set Function DefectTQFT
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (FaceStep liftPosition eq_of_collapse exists_collapse)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Pattern

variable {X : Type} [TopologicalSpace X] (P : Pattern X) (after : Bool → Bool)

/-- Two points of tetrahedra joined by glued faces. -/
def Joined (a b : P.Corner × stdSimplex ℝ (Fin 4)) : Prop :=
  EqvGen (FaceStep (P.collarMate after)) (P.cornerIndex a.1, a.2) (P.cornerIndex b.1, b.2)

/-- A glued pair joins its points. -/
theorem joined_of_mateCorner {a b : P.Corner × Fin 4} (h : P.mateCorner after a = some b)
    (q : stdSimplex ℝ (Fin 3)) :
    P.Joined after (a.1, stdSimplex.map a.2.succAbove q) (b.1, stdSimplex.map b.2.succAbove q) :=
  EqvGen.rel _ _ ⟨a.2, b.2, q, by simp [collarMate, h], rfl, rfl⟩

/-- The point of a triangle and the weight under a point of a tetrahedron. -/
def Lies (a : P.Corner × stdSimplex ℝ (Fin 4)) (z : Fin P.card × stdSimplex ℝ (Fin 3))
    (e : ℝ) : Prop :=
  a.1.1.2.1 = z.1 ∧ stdSimplex.map a.1.1.2.2.predAbove a.2 = z.2 ∧ P.height after a.1 a.2 = e

/-- Points of one corner under the same place and weight are one. -/
theorem eq_of_lies {a b : P.Corner × stdSimplex ℝ (Fin 4)}
    {z : Fin P.card × stdSimplex ℝ (Fin 3)} {e : ℝ} (hv : a.1.1.1 = b.1.1.1)
    (ha : P.Lies after a z e) (hb : P.Lies after b z e) : a = b := by
  obtain ⟨c, y⟩ := a
  obtain ⟨d, y'⟩ := b
  obtain ⟨hi, hy, he⟩ := ha
  obtain ⟨hi', hy', he'⟩ := hb
  obtain rfl : c = d := P.corner_ext hv (hi.trans hi'.symm)
  refine Prod.ext rfl (eq_of_collapse (after := after c.1.1) (hy.trans hy'.symm) ?_)
  have h := he.trans he'.symm
  simp only [height] at h
  rw [hy, hy'] at h
  exact add_left_cancel h

/-- Points of the two tetrahedra of a triangle under the same place and weight are joined. -/
theorem joined_twin {a b : P.Corner × stdSimplex ℝ (Fin 4)}
    {z : Fin P.card × stdSimplex ℝ (Fin 3)} {e : ℝ} (hva : a.1.1.1 = false)
    (hvb : b.1.1.1 = true) (ha : P.Lies after a z e) (hb : P.Lies after b z e) :
    P.Joined after a b := by
  obtain ⟨c, y⟩ := a
  obtain ⟨d, y'⟩ := b
  obtain ⟨hi, hy, he⟩ := ha
  obtain ⟨hi', hy', he'⟩ := hb
  dsimp only at hva hvb hi hi' hy hy' he he'
  have ht : P.HasTwin c := by
    show (P.corner (!c.1.1) c.1.2.1).isSome = true
    rw [hva, show c.1.2.1 = d.1.2.1 from hi.trans hi'.symm]
    have hd := d.2
    rw [hvb] at hd
    show (P.corner true d.1.2.1).isSome = true
    rw [hd]
    rfl
  obtain rfl : P.twin c ht = d := P.corner_ext (by
    show (!c.1.1) = d.1.1
    rw [hva, hvb]
    rfl) (hi.trans hi'.symm)
  have hzero : y (P.old after c) = 0 := by
    have e₁ := P.cornerValue_collapse after c y
    have h₀ := stdSimplex.zero_le y (P.old after c)
    have h₁ := stdSimplex.zero_le y' (P.fresh after (P.twin c ht))
    rw [hva] at e₁
    simp only [height, base, hva, cond_false, zero_add] at he
    simp only [height, base, hvb, cond_true] at he'
    rw [hi, hy] at e₁
    rw [hi', hy'] at he'
    linarith
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq (P.old after c) y hzero
  have hm := P.mateCorner_old after c hva ht
  have hq : q = z.2 := (P.collapse_face after c q).2.symm.trans hy
  have hlie : P.Lies after
      (P.twin c ht, stdSimplex.map (P.fresh after (P.twin c ht)).succAbove q) z e := by
    refine ⟨hi', by rw [(P.collapse_face after _ q).1, hq], ?_⟩
    show P.height after (P.twin c ht) _ = e
    rw [P.height_fresh]
    rw [P.height_old] at he
    simp only [base, hva, cond_false, zero_add] at he
    simp only [base, hvb, cond_true]
    exact he
  have e' := P.eq_of_lies after
    (a := (P.twin c ht, stdSimplex.map (P.fresh after (P.twin c ht)).succAbove q))
    (b := (P.twin c ht, y')) rfl hlie ⟨hi', hy', he'⟩
  rw [← e']
  exact P.joined_of_mateCorner after hm q

/-- **Points under the same place and weight are joined.** -/
theorem joined_of_lies {a b : P.Corner × stdSimplex ℝ (Fin 4)}
    {z : Fin P.card × stdSimplex ℝ (Fin 3)} {e : ℝ} (ha : P.Lies after a z e)
    (hb : P.Lies after b z e) : P.Joined after a b := by
  cases hva : a.1.1.1 <;> cases hvb : b.1.1.1
  · rw [P.eq_of_lies after (hva.trans hvb.symm) ha hb]
    exact EqvGen.refl _
  · exact P.joined_twin after hva hvb ha hb
  · exact (P.joined_twin after hvb hva hb ha).symm
  · rw [P.eq_of_lies after (hva.trans hvb.symm) ha hb]
    exact EqvGen.refl _

/-- **Every weight up to the moved one lies in a tetrahedron**, at a corner in any set of corners
that meets both marked vertices' weights. -/
theorem exists_lies {z : Fin P.card × stdSimplex ℝ (Fin 3)} {e : ℝ} (h₀ : 0 ≤ e)
    (he : e ≤ P.cornerValue false z + P.cornerValue true z) (Q : Fin 3 → Prop)
    (hQ : ∀ l, ¬ Q l → z.2 l = 0) (hex : ∃ v k, P.corner v z.1 = some k ∧ Q k) :
    ∃ a, P.Lies after a z e ∧ Q a.1.1.2.2 := by
  obtain ⟨i, x⟩ := z
  have make : ∀ (v : Bool) (k : Fin 3) (hk : P.corner v i = some k) (b : ℝ), 0 ≤ b → b ≤ x k →
      cond v (P.cornerValue false (i, x)) 0 + b = e → Q k →
      ∃ a, P.Lies after a (i, x) e ∧ Q a.1.1.2.2 := by
    intro v k hk b hb hbk hbe hQk
    obtain ⟨y, hy, hf⟩ := exists_collapse (after v) k x hb hbk
    refine ⟨(⟨(v, i, k), hk⟩, y), ⟨rfl, hy, ?_⟩, hQk⟩
    show cond v (P.cornerValue false (i, stdSimplex.map k.predAbove y)) 0 + _ = e
    rw [hy, ← hbe]
    exact congrArg (_ + ·) hf
  have vanish : ∀ v, (∀ k, P.corner v i = some k → ¬ Q k) → P.cornerValue v (i, x) = 0 :=
    fun v h => P.cornerValue_eq_zero fun k hk => hQ k (h k hk)
  by_cases hA : ∃ k, P.corner false i = some k ∧ Q k
  · obtain ⟨k, hk, hQk⟩ := hA
    have hw := P.cornerValue_of_corner hk x
    rcases le_or_gt e (x k) with hle | hlt
    · exact make false k hk e h₀ hle (zero_add e) hQk
    · by_cases hB : ∃ k, P.corner true i = some k ∧ Q k
      · obtain ⟨l, hl, hQl⟩ := hB
        have hw' := P.cornerValue_of_corner hl x
        exact make true l hl (e - P.cornerValue false (i, x)) (by linarith) (by linarith)
          (add_sub_cancel _ _) hQl
      · push Not at hB
        linarith [vanish true hB]
  · push Not at hA
    have hw := vanish false hA
    obtain ⟨v, k, hk, hQk⟩ := hex
    cases v with
    | false => exact absurd hQk (hA k hk)
    | true =>
      exact make true k hk (e - P.cornerValue false (i, x)) (by linarith)
        (by linarith [P.cornerValue_of_corner hk x]) (add_sub_cancel _ _) hQk

/-- **Places joined in the surface are joined at every weight.** -/
theorem joined_of_eqvGen {z z' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : EqvGen P.Step z z') :
    ∀ (e : ℝ) a b, P.Lies after a z e → P.Lies after b z' e → P.Joined after a b := by
  induction h with
  | refl z => exact fun e a b ha hb => P.joined_of_lies after ha hb
  | symm z z' _ ih => exact fun e a b ha hb => (ih e b a hb ha).symm
  | trans z w z' hzw _ ih₁ ih₂ =>
    intro e a b ha hb
    obtain ⟨⟨hi, hy, he⟩, hb'⟩ := And.intro ha hb
    have hmem := P.height_mem after a.1 a.2
    rw [he, hy, hi, P.cornerValue_eq_of_eqvGen hzw, P.cornerValue_eq_of_eqvGen hzw] at hmem
    obtain ⟨v, hv⟩ := P.exists_corner w.1
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨m, hm, -⟩ := P.exists_lies after hmem.1 hmem.2 (fun _ => True)
      (fun l hl => absurd trivial hl) ⟨v, k, hk, trivial⟩
    exact (ih₁ e a m ha hm).trans _ _ _ (ih₂ e m b hm hb)
  | rel z z' hzz' =>
    intro e a b ha hb
    obtain ⟨i, x⟩ := z
    obtain ⟨i', x'⟩ := z'
    have hs := hzz'
    obtain ⟨p, p', q, hmate, hx, hx'⟩ := hs
    dsimp only at hmate hx hx'
    have hmem := P.height_mem after a.1 a.2
    rw [ha.2.2, ha.2.1, ha.1] at hmem
    obtain ⟨m, hm, hmp⟩ := P.exists_lies after hmem.1 hmem.2 (fun l => l ≠ p)
      (fun l hl => by
        obtain rfl : l = p := not_not.1 hl
        rw [hx]
        exact stdSimplex.map_succAbove_apply_self _ q)
      ((P.isSome_mate_iff i p).1 (by rw [hmate]; rfl))
    obtain ⟨c, y⟩ := m
    obtain ⟨hci, hcy, hce⟩ := hm
    dsimp only at hci hcy hce hmp
    subst hci
    have hy0 : y (liftPosition c.1.2.2 p) = 0 := by
      rw [← P.collapse_lift_apply c hmp, hcy, hx]
      exact stdSimplex.map_succAbove_apply_self _ q
    obtain ⟨r, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ y hy0
    have hn : P.neighbour c p hmp = (i', p') :=
      Option.some.inj ((P.mate_eq_neighbour c hmp).symm.trans hmate)
    obtain ⟨hbase, hfresh⟩ := P.collapse_across after c hmp r
    rw [hcy] at hbase
    have hplace : stdSimplex.map (FieldTheoryResults.Orbifold.edgeTransfer p (P.neighbour c p hmp).2) x =
        x' := by
      rw [hn, hx, hx', stdSimplex.map_comp_apply]
      exact congrArg (fun f => stdSimplex.map f q)
        (funext fun l => FieldTheoryResults.Orbifold.edgeTransfer_succAbove _ _ l)
    have hnext : P.Lies after (P.across c p hmp, stdSimplex.map (liftPosition
        (P.across c p hmp).1.2.2 (P.neighbour c p hmp).2).succAbove r) (i', x') e := by
      refine ⟨show (P.neighbour c p hmp).1 = i' by rw [hn], hbase.symm.trans hplace, ?_⟩
      rw [← hce]
      unfold height
      rw [← hfresh, ← hbase, hplace, hcy]
      congr 1
      show cond c.1.1 _ _ = cond c.1.1 _ _
      have hni : (P.across c p hmp).1.2.1 = i' := by
        show (P.neighbour c p hmp).1 = i'
        rw [hn]
      rw [hni, P.cornerValue_eq_of_step hzz']
    have hfirst : P.Lies after
        (c, stdSimplex.map (liftPosition c.1.2.2 p).succAbove r) (c.1.2.1, x) e :=
      ⟨rfl, hcy, hce⟩
    have h₁ := P.joined_of_lies after ha hfirst
    have h₂ := P.joined_of_mateCorner after (P.mateCorner_lift after c hmp) r
    have h₃ := P.joined_of_lies after hnext hb
    exact h₁.trans _ _ _ (h₂.trans _ _ _ h₃)

variable [T2Space X]

/-- **Equal points of the collar are joined.** -/
theorem eqvGen_of_cell_eq (a b : Fin (Fintype.card P.Corner) × stdSimplex ℝ (Fin 4))
    (h : P.cell after a.1 a.2 = P.cell after b.1 b.2) :
    EqvGen (FaceStep (P.collarMate after)) a b := by
  obtain ⟨t, y⟩ := a
  obtain ⟨t', y'⟩ := b
  obtain ⟨c, rfl⟩ := P.cornerIndex.surjective t
  obtain ⟨d, rfl⟩ := P.cornerIndex.surjective t'
  simp only [cell, Equiv.symm_apply_apply] at h
  have h' := congrArg Subtype.val h
  rw [P.cellPoint_coe, P.cellPoint_coe] at h'
  obtain ⟨hx, he⟩ := Prod.mk.inj h'
  exact P.joined_of_eqvGen after (P.glued (c.1.2.1, _) (d.1.2.1, _) hx) _ (c, y) (d, y')
    ⟨rfl, rfl, he⟩ ⟨rfl, rfl, rfl⟩

/-- **The tetrahedra cover the collar.** -/
theorem exists_cell_eq (w : P.Space) : ∃ t y, P.cell after t y = w := by
  obtain ⟨⟨x, e⟩, he⟩ := w
  obtain ⟨i, q, rfl⟩ := P.surjective x
  have he' := he
  simp only [P.moved_tri] at he'
  obtain ⟨v, hv⟩ := P.exists_corner i
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨⟨c, y⟩, ⟨hi, hy, hh⟩, -⟩ := P.exists_lies after (z := (i, q)) he'.1 he'.2
    (fun _ => True) (fun l hl => absurd trivial hl) ⟨v, k, hk, trivial⟩
  refine ⟨P.cornerIndex c, y, Subtype.ext ?_⟩
  simp only [cell, Equiv.symm_apply_apply, cellPoint_coe]
  dsimp only at hi hy hh
  rw [hy, hi, hh]

end Pattern

end FieldTheoryResults.PinchCollar

end
