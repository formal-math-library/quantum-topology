/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Exponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSlots

/-!
# The factors of a net along the starring of an edge

## Main results

* `DefectTQFT.GraphChoices.triangleAt_eq`: the factor of a triangle by a positive listing;
* `DefectTQFT.edgeAt_pair`, `DefectTQFT.edgeAt_end`: the factors of edges of surfaces.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

/-- A product over the pairs of a set, each once, does not see the order that picks them. -/
theorem prod_pairs_eq {ι M : Type*} [DecidableEq ι] [CommMonoid M] {S : Finset ι} {g : ι → ι → M}
    (hg : ∀ a ∈ S, ∀ b ∈ S, g a b = g b a) {f f' : ι → ℕ} (hf : Set.InjOn f S)
    (hf' : Set.InjOn f' S) :
    ∏ x ∈ (S ×ˢ S).filter (fun x => f x.1 < f x.2), g x.1 x.2 =
      ∏ x ∈ (S ×ˢ S).filter (fun x => f' x.1 < f' x.2), g x.1 x.2 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hS : (S : Set ι) ⊆ (insert a S : Finset ι) := coe_subset.2 (subset_insert _ _)
    have ih' := ih (fun x hx y hy => hg x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (hf.mono hS) (hf'.mono hS)
    have key : ∀ l : ι → ℕ, Set.InjOn l (insert a S : Finset ι) →
        ∏ x ∈ (insert a S ×ˢ insert a S).filter (fun x => l x.1 < l x.2), g x.1 x.2 =
          (∏ b ∈ S, g a b) * ∏ x ∈ (S ×ˢ S).filter (fun x => l x.1 < l x.2), g x.1 x.2 := by
      intro l hl
      simp only [prod_filter, prod_product, prod_insert ha, lt_irrefl, if_false, one_mul,
        prod_mul_distrib]
      rw [← mul_assoc, ← prod_mul_distrib]
      refine congrArg (· * _) (prod_congr rfl fun b hb => ?_)
      have hne : l a ≠ l b := fun h => ha (hl (mem_coe.2 (mem_insert_self a S))
        (mem_coe.2 (mem_insert_of_mem hb)) h ▸ hb)
      rw [hg b (mem_insert_of_mem hb) a (mem_insert_self _ _)]
      rcases hne.lt_or_gt with h | h <;> simp [h, not_lt.2 h.le]
    rw [key f hf, key f' hf', ih']

/-- A simplex containing an edge and having one more vertex is told by that vertex. -/
theorem injOn_sum_sdiff {S : Finset (Finset ℕ)} {e : Finset ℕ} {n : ℕ} (hn : e.card + 1 = n)
    (hS : ∀ s ∈ S, e ⊆ s ∧ s.card = n) :
    Set.InjOn (fun s => (s \ e).sum id) (S : Set (Finset ℕ)) := by
  intro s hs t ht h
  obtain ⟨h1, h2⟩ := hS s hs
  obtain ⟨h3, h4⟩ := hS t ht
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (s \ e).card = 1 by
    rw [card_sdiff_of_subset h1]; omega)
  obtain ⟨b, hb⟩ := card_eq_one.1 (show (t \ e).card = 1 by
    rw [card_sdiff_of_subset h3]; omega)
  simp only [ha, hb, sum_singleton, id] at h
  rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h3, ha, hb, h]

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

theorem surfaceAt_of_label {s : Finset ℕ} {σ : SurfaceLabel k} (h : K.label s = some ⟨2, σ⟩)
    (f : SurfaceLabel k → k) : surfaceAt K s f = f σ := by
  rw [surfaceAt, h]
  rfl

theorem surfaceAt_of_ne {s : Finset ℕ} (h : ∀ σ, K.label s ≠ some ⟨2, σ⟩)
    (f : SurfaceLabel k → k) : surfaceAt K s f = 1 := by
  unfold surfaceAt
  split
  · exact absurd ‹_› (h _)
  · rfl

/-- The factor of an edge between two triangles. -/
theorem edgeAt_pair (E : NetEnds k) (α : Slot → ℕ) {e s t : Finset ℕ} {σ : SurfaceLabel k}
    (he : e.card = 2) (hσ : K.label e = some ⟨2, σ⟩) (hE : e ∉ E.faces)
    (hT : edgeTriangles K e = {s, t}) (hst : s ≠ t) :
    edgeAt K E α e = σ.coord (α (.inl (t, e)))
      (GraphChoices.eulerPow σ (-2) * σ.copairingVec (α (.inl (s, e)))) := by
  classical
  have hmem : ∀ x ∈ ({s, t} : Finset (Finset ℕ)), e ⊆ x ∧ x.card = 3 := fun x hx => by
    obtain ⟨h1, h2, -⟩ := mem_edgeTriangles.1 (hT.symm ▸ hx)
    exact ⟨h1, h2⟩
  have hinj := injOn_sum_sdiff (e := e) (n := 3) (by omega) hmem
  have hsum : ∑ x ∈ s \ e, x ≠ ∑ x ∈ t \ e, x := fun h =>
    hst (hinj (by simp) (by simp) h)
  rw [edgeAt, if_pos he, surfaceAt_of_label hσ, if_neg hE, _root_.mul_one, hT,
    show E.weight e = 2 from if_neg hE]
  rw [prod_filter, prod_product, prod_pair hst, prod_pair hst, prod_pair hst]
  simp only [id_eq, lt_irrefl, if_false, _root_.one_mul, _root_.mul_one]
  rcases hsum.lt_or_gt with h | h
  · simp [h, not_lt.2 h.le]
  · simp only [h, not_lt.2 h.le, if_true, if_false, _root_.one_mul]
    exact σ.toSurfaceAlgebra.coord_mul_copairingVec_comm (SameStrata.eulerPow_comm σ _) _ _

/-- The factor of an edge at an end. -/
theorem edgeAt_end (E : NetEnds k) (α : Slot → ℕ) {e s : Finset ℕ} {σ : SurfaceLabel k}
    (he : e.card = 2) (hσ : K.label e = some ⟨2, σ⟩) (hE : e ∈ E.faces)
    (hT : edgeTriangles K e = {s}) :
    edgeAt K E α e =
      σ.coord (α (.inl (s, e))) (GraphChoices.eulerPow σ (-1) * E.letter σ e) := by
  rw [edgeAt, if_pos he, surfaceAt_of_label hσ, if_pos hE, hT, prod_filter, prod_product]
  simp

namespace GraphChoices

variable (c : GraphChoices K) (E : NetEnds k) (α : Slot → ℕ)

/-- The factor of a triangle, read from a negative listing of its vertices. -/
theorem triangleAt_eq {s : Finset ℕ} {σ : SurfaceLabel k} (hσ : K.label s = some ⟨2, σ⟩)
    {a b d : ℕ} (hs : s = {a, b, d}) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hneg : natSign K.orient [a, b, d] = -1) :
    c.triangleAt E α s = σ.frobenius.counit (eulerPow σ (c.netExponent E s) *
      (σ.vec (α (.inl (s, {a, b}))) * σ.vec (α (.inl (s, {d, a}))) *
        σ.vec (α (.inl (s, {b, d}))))) := by
  set z := eulerPow σ (c.netExponent E s)
  have hcyc : ∀ x y w, σ.frobenius.counit (z * (x * y * w)) =
      σ.frobenius.counit (z * (y * w * x)) := fun x y w => by
    rw [mul_assoc x y w, ← mul_assoc z x, SameStrata.eulerPow_comm σ _ x, mul_assoc x z,
      σ.frobenius.counit_mul_comm, mul_assoc z (y * w) x]
  set v : ℕ → ℕ → σ.carrier := fun x y => σ.vec (α (.inl (s, {x, y}))) with hv
  set W : ℕ → ℕ → ℕ → k := fun a b d => if natSign K.orient [a, b, d] = 1
    then σ.frobenius.counit (z * (v a b * v b d * v d a))
    else σ.frobenius.counit (z * (v a b * v d a * v b d))
  suffices H : c.triangleAt E α s = W a b d by
    rw [H]
    exact if_neg (by rw [hneg]; decide)
  clear hneg
  have hsymm : ∀ x y, v x y = v y x := fun x y => by simp only [hv, pair_comm x y]
  have swap₁ : ∀ {a b d}, a ≠ b → a ≠ d → b ≠ d → W b a d = W a b d := by
    intro a b d hab had hbd
    have h := natSign_map_swap K.orient (l := [a, b, d]) (by simp [hab, had, hbd]) (a := a)
      (b := b) (by simp) (by simp) hab
    simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
    simp only [W, h]
    rcases Int.units_eq_one_or (natSign K.orient [a, b, d]) with h' | h' <;>
      simp [h', hsymm b a, hsymm d a, hsymm d b]
  have swap₂ : ∀ {a b d}, a ≠ b → a ≠ d → b ≠ d → W a d b = W a b d := by
    intro a b d hab had hbd
    have h := natSign_map_swap K.orient (l := [a, b, d]) (by simp [hab, had, hbd]) (a := b)
      (b := d) (by simp) (by simp) hbd
    simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab had] at h
    simp only [W, h]
    rcases Int.units_eq_one_or (natSign K.orient [a, b, d]) with h' | h' <;>
      simp [h', hsymm a d, hsymm b a, hsymm d b]
    · exact hcyc _ _ _
    · exact (hcyc _ _ _).trans (hcyc _ _ _)
  have base : ∀ a b d, a < b → b < d → s = {a, b, d} → c.triangleAt E α s = W a b d := by
    intro a b d hab hbd hs
    have hc : s.card = 3 := by rw [hs, card_eq_three]; exact ⟨a, b, d, hab.ne, (hab.trans hbd).ne,
      hbd.ne, rfl⟩
    have hemb : ∀ i : Fin 3, s.orderEmbOfFin hc i = (![a, b, d] : Fin 3 → ℕ) i := fun i =>
      (congrFun (orderEmbOfFin_unique hc (f := ![a, b, d]) (fun j => by fin_cases j <;> simp [hs])
        (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j <;> simp [hab, hbd])) i).symm
    have hsign : natSign K.orient [a, b, d] = K.orient s := by
      rw [natSign, inversions_eq_zero (by simp [hab.le, hbd.le, (hab.trans hbd).le]), pow_zero,
        _root_.mul_one, hs]
      simp
    have e0 : s.erase a = {b, d} := by
      rw [hs, erase_insert (by simp [hab.ne, (hab.trans hbd).ne])]
    have e1 : s.erase b = {d, a} := by
      ext x
      simp only [hs, mem_erase, mem_insert, mem_singleton]
      omega
    have e2 : s.erase d = {a, b} := by
      ext x
      simp only [hs, mem_erase, mem_insert, mem_singleton]
      omega
    rw [triangleAt, dif_pos hc, surfaceAt_of_label hσ]
    simp only [hemb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0, e1, e2, W,
      hsign]
    split_ifs
    · exact (hcyc _ _ _).trans (hcyc _ _ _)
    · exact hcyc _ _ _
  rcases hab.lt_or_gt with h1 | h1 <;> rcases had.lt_or_gt with h2 | h2 <;>
    rcases hbd.lt_or_gt with h3 | h3 <;> try omega
  · exact base a b d h1 h3 hs
  · rw [← swap₂ hab had hbd]
    exact base a d b h2 h3 (by rw [hs, pair_comm b d])
  · rw [← swap₂ hab had hbd, ← swap₁ had hab hbd.symm]
    exact base d a b h2 h1 (by rw [hs]; ext; simp; tauto)
  · rw [← swap₁ hab had hbd]
    exact base b a d h1 h2 (by rw [hs]; ext; simp; tauto)
  · rw [← swap₁ hab had hbd, ← swap₂ hab.symm hbd had]
    exact base b d a h3 h2 (by rw [hs]; ext; simp; tauto)
  · rw [← swap₁ hab had hbd, ← swap₂ hab.symm hbd had, ← swap₁ hbd hab.symm had.symm]
    exact base d b a h3 h1 (by rw [hs]; ext; simp; tauto)

end GraphChoices

end DefectTQFT
