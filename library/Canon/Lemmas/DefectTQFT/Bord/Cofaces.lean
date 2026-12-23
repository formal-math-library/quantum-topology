/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets
import Canon.Lemmas.DefectTQFT.Bord.SphereCone

/-!
# The cofaces of a simplex in its stratum

Two simplices, possibly in different complexes, may have the same cofaces in their strata up to
one sign; then one has one coface, or two with opposite signs, exactly when the other has.  A
simplex and its trace in the link of one of its vertices have the same cofaces.

## Main results

* `DefectTQFT.StratifiedComplex.SameCofaces`: the same cofaces up to a sign;
* `DefectTQFT.StratifiedComplex.sameCofaces_link`: the trace in a link.
-/

open Finset

noncomputable section

namespace DefectTQFT

/-- The sign of moving an element past a set with one more element. -/
theorem shuffleSign_insert_left {s t : Finset ℕ} {a : ℕ} (h : a ∉ s) :
    shuffleSign (insert a s) t = shuffleSign s t * shuffleSign {a} t := by
  rw [insert_eq, union_comm, shuffleSign_union_left (disjoint_singleton_right.2 h)]

namespace StratifiedComplex

universe u

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}
  {K : StratifiedComplex L c} {K' : StratifiedComplex L c'} {f f' : Finset ℕ} {v : ℕ}

/-- The sign of the listing of `f` followed by `a` through the sign of the simplex. -/
theorem cofaceSign_eq (a : ℕ) :
    K.cofaceSign f a = K.orient (insert a f) * shuffleSign f {a} := by
  have hs : (f.sort (· ≤ ·) ++ [a]).toFinset = insert a f := by ext x; simp
  rw [cofaceSign, natSign, hs, inversions_append (sort_nodup _ _) (List.nodup_singleton a),
    inversions_eq_zero (pairwise_sort _ _), inversions_eq_zero (List.pairwise_singleton _ a),
    shuffleSign]
  simp

/-- The simplex `f` has one coface in its stratum. -/
def HasOneCoface (K : StratifiedComplex L c) (f : Finset ℕ) : Prop :=
  ∃ a, ∀ b, K.IsCoface f b ↔ b = a

/-- The simplex `f` has two cofaces in its stratum, with opposite signs. -/
def HasTwoCofaces (K : StratifiedComplex L c) (f : Finset ℕ) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ d, K.IsCoface f d ↔ d = a ∨ d = b) ∧
    K.cofaceSign f b = -K.cofaceSign f a

/-- The cofaces of `f` correspond to those of `f'`, their signs up to one sign. -/
def SameCofaces (K : StratifiedComplex L c) (f : Finset ℕ) (K' : StratifiedComplex L c')
    (f' : Finset ℕ) : Prop :=
  ∃ (φ : ℕ → ℕ) (κ : ℤˣ), (∀ a, K.IsCoface f a → K'.IsCoface f' (φ a)) ∧
    (∀ a a', K.IsCoface f a → K.IsCoface f a' → φ a = φ a' → a = a') ∧
    (∀ b, K'.IsCoface f' b → ∃ a, K.IsCoface f a ∧ φ a = b) ∧
    ∀ a, K.IsCoface f a → K'.cofaceSign f' (φ a) = κ * K.cofaceSign f a

theorem SameCofaces.symm (h : SameCofaces K f K' f') : SameCofaces K' f' K f := by
  obtain ⟨φ, κ, hto, hinj, hsurj, hsign⟩ := h
  choose! ψ hψ hφψ using hsurj
  refine ⟨ψ, κ, hψ, fun b b' hb hb' e => by rw [← hφψ b hb, ← hφψ b' hb', e],
    fun a ha => ⟨φ a, hto a ha, hinj _ _ (hψ _ (hto a ha)) ha (hφψ _ (hto a ha))⟩,
    fun b hb => ?_⟩
  have e := hsign _ (hψ b hb)
  rw [hφψ b hb] at e
  rw [e, ← mul_assoc, Int.units_mul_self, one_mul]

theorem SameCofaces.trans {c'' : ℕ}
    {K'' : StratifiedComplex L c''} {f'' : Finset ℕ} (h : SameCofaces K f K' f')
    (h' : SameCofaces K' f' K'' f'') : SameCofaces K f K'' f'' := by
  obtain ⟨φ, κ, hto, hinj, hsurj, hsign⟩ := h
  obtain ⟨φ', κ', hto', hinj', hsurj', hsign'⟩ := h'
  refine ⟨φ' ∘ φ, κ' * κ, fun a ha => hto' _ (hto a ha),
    fun a a' ha ha' e => hinj a a' ha ha' (hinj' _ _ (hto a ha) (hto a' ha') e), fun b hb => ?_,
    fun a ha => ?_⟩
  · obtain ⟨a', ha', rfl⟩ := hsurj' b hb
    obtain ⟨a, ha, rfl⟩ := hsurj a' ha'
    exact ⟨a, ha, rfl⟩
  · rw [Function.comp_apply, hsign' _ (hto a ha), hsign a ha, mul_assoc]

theorem SameCofaces.hasOneCoface (h : SameCofaces K f K' f') (h' : K'.HasOneCoface f') :
    K.HasOneCoface f := by
  obtain ⟨φ, κ, hto, hinj, hsurj, -⟩ := h
  obtain ⟨a', ha'⟩ := h'
  obtain ⟨a, ha, hφ⟩ := hsurj a' ((ha' a').2 rfl)
  exact ⟨a, fun b => ⟨fun hb => hinj b a hb ha (((ha' _).1 (hto b hb)).trans hφ.symm),
    fun hb => hb ▸ ha⟩⟩

theorem SameCofaces.hasTwoCofaces (h : SameCofaces K f K' f') (h' : K'.HasTwoCofaces f') :
    K.HasTwoCofaces f := by
  obtain ⟨φ, κ, hto, hinj, hsurj, hsign⟩ := h
  obtain ⟨a', b', hab, hall, hneg⟩ := h'
  obtain ⟨a, ha, rfl⟩ := hsurj a' ((hall _).2 (.inl rfl))
  obtain ⟨b, hb, rfl⟩ := hsurj b' ((hall _).2 (.inr rfl))
  refine ⟨a, b, fun e => hab (congrArg φ e), fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
  · exact ((hall _).1 (hto d hd)).imp (hinj d a hd ha) (hinj d b hd hb)
  · rintro (rfl | rfl) <;> assumption
  · rw [hsign a ha, hsign b hb, ← mul_neg] at hneg
    exact mul_left_cancel hneg

/-- The simplices of codimension one in a stratum of positive dimension have two cofaces with
opposite signs. -/
def IsClosedFacets (K : StratifiedComplex L c) : Prop :=
  ∀ f x, K.label f = some x → f.card + c = x.1 → K.HasTwoCofaces f

/-- A simplex and its trace in the link of one of its vertices have the same cofaces. -/
theorem sameCofaces_link {x : Σ i, L i} (hf : K.label f = some x) (hv : v ∈ f)
    (hd : f.card + c = x.1) (hne : (f.erase v).Nonempty) :
    SameCofaces K f (K.link v) (f.erase v) := by
  have hmem : ∀ u : Finset ℕ, u.Nonempty → v ∉ u →
      (K.link v).label u = K.label (insert v u) := fun u hu hvu =>
    if_neg (not_or.2 ⟨hvu, hu.ne_empty⟩)
  have hlab : (K.link v).label (f.erase v) = some x := by
    rw [hmem _ hne (notMem_erase v f), insert_erase hv, hf]
  have hiff : ∀ a, K.IsCoface f a ↔ (K.link v).IsCoface (f.erase v) a := fun a => by
    constructor
    · rintro ⟨haf, ha⟩
      refine ⟨fun h => haf (mem_of_mem_erase h), ?_⟩
      rw [hlab, hmem _ (insert_nonempty _ _) (by
        simp [show v ≠ a from fun h => haf (h ▸ hv)]), Finset.insert_comm, insert_erase hv, ha, hf]
    · rintro ⟨hau, ha⟩
      rw [hlab] at ha
      have hva : v ≠ a := fun h => by
        have hmem' : insert a (f.erase v) ∈ (K.link v).faces := mem_faces.2 (by rw [ha]; rfl)
        exact (mem_faces_link.1 hmem').1 (by simp [h])
      refine ⟨fun h => hau (mem_erase.2 ⟨hva.symm, h⟩), ?_⟩
      rwa [hmem _ (insert_nonempty _ _) (by simp [hva]), Finset.insert_comm, insert_erase hv,
        ← hf] at ha
  refine ⟨id, -shuffleSign (f.erase v) {v}, fun a => (hiff a).1, fun _ _ _ _ e => e,
    fun b hb => ⟨b, (hiff b).2 hb, rfl⟩, fun a ha => ?_⟩
  obtain ⟨haf, -⟩ := id ha
  have hau : a ∉ f.erase v := fun h => haf (mem_of_mem_erase h)
  have hva : v ≠ a := fun h => haf (h ▸ hv)
  have hu : (K.link v).IsTop (insert a (f.erase v)) := by
    refine ⟨x, ((hiff a).1 ha).2.trans hlab, ?_⟩
    rw [card_insert_of_notMem hau, card_erase_of_mem hv]
    have := card_pos.2 ⟨v, hv⟩
    omega
  conv_rhs => rw [cofaceSign_eq a, ← insert_erase hv]
  rw [id, cofaceSign_eq a, orient_link hu, Finset.insert_comm a v,
    shuffleSign_insert_left hau, shuffleSign_insert_left (notMem_erase v f),
    shuffleSign_singleton_swap hva.symm]
  simp only [neg_mul, mul_neg]
  rw [erase_insert (notMem_erase v f)]
  ac_rfl

end StratifiedComplex

end DefectTQFT
