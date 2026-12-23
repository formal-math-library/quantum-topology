import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Coordinates

/-!
# Graphs map coordinates to coordinates

The localization matrix of a layer of a Soergel graph maps coordinates of elements of Bott–Samelson
bimodules to such coordinates as soon as its generator does so without strands on its left. Dots,
trivalent vertices and boxes do.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The matrix of a layer with one more strand `s` on the left. -/
theorem layer_entry_cons (s : B) (l r : List B) (g : P.Generator) (b c : Bool)
    (e f : List Bool) :
    Layer.entry (P := P) cs ⟨s :: l, g, r⟩ (b :: e) (c :: f) =
      if b = c then P.fractionAction cs (bif b then cs.simple s else 1)
        (Layer.entry (P := P) cs ⟨l, g, r⟩ e f) else 0 := by
  have h0 : ((b :: e).take (s :: l).length = (c :: f).take (s :: l).length ∧
      (b :: e).drop ((s :: l).length + g.bottom.length) =
        (c :: f).drop ((s :: l).length + g.top.length)) ↔
      b = c ∧ e.take l.length = f.take l.length ∧
        e.drop (l.length + g.bottom.length) = f.drop (l.length + g.top.length) := by
    simp only [List.length_cons, List.take_succ_cons, List.cons.injEq, Nat.add_right_comm _ 1,
      List.drop_succ_cons, and_assoc]
  by_cases hbc : b = c
  · rw [if_pos hbc]
    by_cases h1 : e.take l.length = f.take l.length ∧
        e.drop (l.length + g.bottom.length) = f.drop (l.length + g.top.length)
    · have h2 : Layer.entry (P := P) cs ⟨l, g, r⟩ e f =
          P.fractionAction cs (subexpression cs l (e.take l.length))
            (g.entry cs ((e.drop l.length).take g.bottom.length)
              ((f.drop l.length).take g.top.length)) := if_pos h1
      rw [h2, ← RingHom.comp_apply, ← fractionAction_mul]
      exact if_pos (h0.2 ⟨hbc, h1⟩)
    · have h2 : Layer.entry (P := P) cs ⟨l, g, r⟩ e f = 0 := if_neg h1
      rw [h2, map_zero]
      exact if_neg fun h3 => h1 (h0.1 h3).2
  · rw [if_neg hbc]
    exact if_neg fun h3 => hbc (h0.1 h3).1

/-- A generator maps coordinates to coordinates if it does so with any strands on its right. -/
def PreservesCoordinates (g : P.Generator) : Prop :=
  ∀ (r : List B) (n : ℤ) (v : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))),
    IsCoordinate P cs (g.bottom ++ r) n v →
      IsCoordinate P cs (g.top ++ r) (n + g.degree + g.top.length - g.bottom.length)
        fun f => ∑ e ∈ bitLists g.bottom.length,
          v (e ++ f.drop g.top.length) * g.entry cs e (f.take g.top.length)

variable {cs}

/-- The matrix of a layer maps coordinates to coordinates if its generator does. -/
theorem IsCoordinate.layer {g : P.Generator} (hg : PreservesCoordinates cs g) (l r : List B)
    {n : ℤ} {v : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs (l ++ (g.bottom ++ r)) n v) :
    IsCoordinate P cs (l ++ (g.top ++ r)) (n + g.degree + g.top.length - g.bottom.length)
      fun f => ∑ e ∈ bitLists (l ++ (g.bottom ++ r)).length,
        v e * Layer.entry (P := P) cs ⟨l, g, r⟩ e f := by
  induction l generalizing n v with
  | nil =>
    refine (hg r n v hv).congr fun f hf => ?_
    rw [List.length_append] at hf
    have key : ∀ e er : List Bool, e.length = g.bottom.length →
        Layer.entry (P := P) cs ⟨[], g, r⟩ (e ++ er) f =
          if er = f.drop g.top.length then g.entry cs e (f.take g.top.length) else 0 := by
      intro e er he
      have h1 := Layer.entry_append (P := P) (cs := cs) [] r g (el := []) (eg := e) (er := er)
        (fl := []) (fg := f.take g.top.length) (fr := f.drop g.top.length) rfl rfl he
        (by simp; omega)
      simpa [subexpression, fractionAction_one] using h1
    rw [List.nil_append, List.length_append, sum_bitLists_append (a := 0) (b := r.length)
      (m := g.bottom.length) (n := g.bottom.length + r.length) (el := [])
      (er := f.drop g.top.length) rfl (by simp; omega) (by omega)]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [List.nil_append, key e _ (mem_bitLists.1 he), if_pos rfl]
    · intro gl e er hgl he _ hne
      obtain rfl := List.length_eq_zero_iff.1 hgl
      rw [List.nil_append, key e er he, if_neg (by simpa using hne), mul_zero]
  | cons s l ih =>
    obtain ⟨p, u, hp, hu, hv⟩ := hv
    have h2 := ih hu
    rw [show n - 2 + g.degree + g.top.length - g.bottom.length =
      n + g.degree + g.top.length - g.bottom.length - 2 by ring] at h2
    refine ⟨_, _, ih hp, h2, fun f hf => ⟨?_, ?_⟩⟩
    · simp only [List.cons_append, List.length_cons, sum_bitLists_succ, layer_entry_cons, if_true,
        cond_false, fractionAction_one, RingHom.id_apply, reduceCtorEq, if_false, mul_zero,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(hv e (mem_bitLists.1 he)).1]
    · simp only [List.cons_append, List.length_cons, sum_bitLists_succ, layer_entry_cons, if_true,
        cond_true, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(hv e (mem_bitLists.1 he)).2, ← map_mul]
      congr 1
      ring

end ComplementaryLemmas.DiagrammaticUnit
