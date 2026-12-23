import Canon.FoamCategories.Webster.Proofs.RedKLR.PassMove

/-!
# A red strand slides past a block among other strands

Take a block of strands and, next to it, a strand of a red colour of its own, with any strands on
both sides. If what is killed in the block contains the diagrams from sequences with a black
strand at the end next to that strand, then putting the word of the strand over the diagrams is a
move at every colour sequence that has the reds in the order below the word. Killing the diagrams
through sequences that begin with a black strand, and further elements with such tops, keeps it.

## Main definitions

* `FloerLinks.Webster.RedKLR.inMiddle`: the diagrams of a part with strands on both sides.
* `FloerLinks.Webster.RedKLR.middleKilled`: what is killed in that part.

## Main results

* `FloerLinks.Webster.RedKLR.isMove_inMiddle`: a move of the part is a move of the whole.
* `FloerLinks.Webster.RedKLR.isMove_slide`, `FloerLinks.Webster.RedKLR.isMove_slideBack`:
  the slides.
* `FloerLinks.Webster.RedKLR.e_mul_mul_e_mem_span`: sequences that begin with a black strand
  may be taken with the reds in the order at the bottom.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ ν ν' : I →₀ ℕ}

/-- The colours that go to the left are some of the colours, in their order. -/
theorem leftPart_sublist : ∀ (f : List Bool) (l : List I), (leftPart f l).Sublist l
  | true :: f, i :: l => (leftPart_sublist f l).cons_cons i
  | false :: f, i :: l => (leftPart_sublist f l).cons i
  | [], l => by simp [leftPart]
  | true :: _, [] => by simp [leftPart]
  | false :: _, [] => by simp [leftPart]

/-- The colours that go to the right are some of the colours, in their order. -/
theorem rightPart_sublist : ∀ (f : List Bool) (l : List I), (rightPart f l).Sublist l
  | true :: f, i :: l => (rightPart_sublist f l).cons i
  | false :: f, i :: l => (rightPart_sublist f l).cons_cons i
  | [], l => by simp [rightPart]
  | true :: _, [] => by simp [rightPart]
  | false :: _, [] => by simp [rightPart]

/-- The first colour of a sublist and a later one form a sublist. -/
theorem sublist_head {L l : List I} {a : I} (h : (a :: l).Sublist L) {b : I} (hb : b ∈ l) :
    [a, b].Sublist L :=
  ((List.singleton_sublist.2 hb).cons_cons a).trans h

section Middle

variable {ν₁ ν₃ : I →₀ ℕ} {ν₂ : I →₀ ℕ}

variable (ν₁ ν₃) in
/-- The diagrams of a part with straight strands on both sides. -/
def inMiddle (u : KLRAlgebra P ν₂) : KLRAlgebra P (ν₁ + (ν₂ + ν₃)) :=
  juxtapose P ν₁ (ν₂ + ν₃) (1 ⊗ₜ juxtapose P ν₂ ν₃ (u ⊗ₜ 1))

variable (ν₁ ν₃) in
/-- What is killed in a part with strands on both sides. -/
def middleKilled (X : Submodule k (KLRAlgebra P ν₂)) :
    Submodule k (KLRAlgebra P (ν₁ + (ν₂ + ν₃))) :=
  juxtaposeKilled (P := P) (ν := ν₁) ⊥ (juxtaposeKilled (P := P) (ν := ν₂) (ν' := ν₃) X ⊥)

/-- The diagrams in the middle multiply as those of the part. -/
theorem inMiddle_mul (u u' : KLRAlgebra P ν₂) :
    inMiddle ν₁ ν₃ (u * u') = inMiddle ν₁ ν₃ u * inMiddle ν₁ ν₃ u' := by
  rw [inMiddle, inMiddle, inMiddle, ← juxtapose_mul_mul, ← juxtapose_mul_mul, one_mul, one_mul]

variable {X X' : Submodule k (KLRAlgebra P ν₂)} {a a' ψ : KLRAlgebra P ν₂}

/-- It is stable on the right. -/
theorem mul_mem_middleKilled {y : KLRAlgebra P (ν₁ + (ν₂ + ν₃))} (h : y ∈ middleKilled ν₁ ν₃ X)
    (r : KLRAlgebra P (ν₁ + (ν₂ + ν₃))) : y * r ∈ middleKilled ν₁ ν₃ X :=
  mul_mem_juxtaposeKilled _ _ h r

/-- What is killed in the part is killed in the middle. -/
theorem inMiddle_mem_middleKilled {u : KLRAlgebra P ν₂} (hu : u ∈ X) :
    inMiddle ν₁ ν₃ u ∈ middleKilled ν₁ ν₃ X := by
  refine Submodule.subset_span ⟨_, 1, ?_, (mul_one _).symm⟩
  rw [TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero (juxtaposeKilled X ⊥)).2
      (Submodule.subset_span ⟨u ⊗ₜ 1, 1, ?_, (mul_one _).symm⟩),
    TensorProduct.tmul_zero]
  rw [TensorProduct.map_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hu,
    TensorProduct.zero_tmul]

/-- **A move of the part above all its sequences is a move of the whole.** -/
theorem isMove_inMiddle (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (s : Canon.KLR.Seq (ν₁ + (ν₂ + ν₃)))
    (h : ∀ m : Canon.KLR.Seq ν₂, m.1.Sublist s.1 → IsMove a a' ψ X X' m) :
    IsMove (inMiddle ν₁ ν₃ a) (inMiddle ν₁ ν₃ a') (inMiddle ν₁ ν₃ ψ) (middleKilled ν₁ ν₃ X)
      (middleKilled ν₁ ν₃ X') s :=
  IsMove.juxtapose (by simp) (fun y hy r => mul_mem_juxtaposeKilled _ _ hy r)
    (fun f => IsMove.refl 1 (one_mul 1) f.leftSeq) fun f =>
      IsMove.juxtapose hX (by simp)
        (fun g => h g.leftSeq
          ((leftPart_sublist g.1 _).trans (rightPart_sublist f.1 s.1)))
        fun g => IsMove.refl 1 (one_mul 1) g.rightSeq

end Middle

section Slide

variable {β ν₁ ν₃ : I →₀ ℕ} {c : I} {R : Set I} {J : Submodule k (KLRAlgebra P β)}
  {Y : Submodule k (KLRAlgebra P (Finsupp.single c 1))} {b : KLRAlgebra P β}
  (hc : β c = 0) (hJ : ∀ x ∈ J, ∀ r, x * r ∈ J) (hYmul : ∀ y ∈ Y, ∀ r, y * r ∈ Y)
  (hY : ∀ d, ∃ a : k, d - a • 1 ∈ Y) {s : Canon.KLR.Seq (ν₁ + ((β + Finsupp.single c 1) + ν₃))}

include hc

/-- The strand is one of the colours of a sequence of the block and it. -/
theorem mem_of_seq_add_single (m : Canon.KLR.Seq (β + Finsupp.single c 1)) : c ∈ m.1 := by
  rw [← Multiset.mem_coe, m.2, Finsupp.mem_toMultiset, Finsupp.mem_support_iff]
  simp [hc]

omit hc in
/-- A colour other than the strand's is one of the block's. -/
theorem ne_zero_of_mem_of_ne {m : Canon.KLR.Seq (β + Finsupp.single c 1)} {r : I} (hr : r ∈ m.1)
    (hne : r ≠ c) : β r ≠ 0 := by
  rw [← Multiset.mem_coe, m.2, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hr
  simpa [Finsupp.single_eq_of_ne' hne.symm] using hr

omit hc in
/-- The block of a shuffle starts like the whole, unless that starts with the strand. -/
theorem exists_leftSeq_eq_cons {m : Canon.KLR.Seq (β + Finsupp.single c 1)} {a : I} {l : List I}
    (hm : m.1 = a :: l) (ha : a ≠ c) (f : Shuffle β (Finsupp.single c 1) m) :
    ∃ l', f.leftSeq.1 = a :: l' := by
  have hlen := f.length_eq
  have hr : ∀ x ∈ f.rightSeq.1, x = c := fun x hx => by
    rw [Seq.eq_const f.rightSeq, Seq.const_val] at hx
    exact List.eq_of_mem_replicate hx
  rcases hf : f.1 with _ | ⟨_ | _, g⟩
  · rw [hf, hm] at hlen; simp at hlen
  · refine absurd (hr a ?_) ha
    show a ∈ rightPart f.1 m.1
    rw [hf, hm, rightPart]
    exact List.mem_cons_self ..
  · exact ⟨leftPart g l, show leftPart f.1 m.1 = _ by rw [hf, hm, leftPart]⟩

omit hc in
/-- The block of a shuffle ends like the whole, unless that ends with the strand. -/
theorem exists_leftSeq_eq_append {m : Canon.KLR.Seq (β + Finsupp.single c 1)} {a : I} {l : List I}
    (hm : m.1 = l ++ [a]) (ha : a ≠ c) (f : Shuffle β (Finsupp.single c 1) m) :
    ∃ l', f.leftSeq.1 = l' ++ [a] := by
  have hlen : f.1.length = (l ++ [a]).length := f.length_eq.trans (congrArg List.length hm)
  have hr : ∀ x ∈ rightPart f.1 (l ++ [a]), x = c := fun x hx => by
    rw [← hm, show rightPart f.1 m.1 = f.rightSeq.1 from rfl, Seq.eq_const f.rightSeq,
      Seq.const_val] at hx
    exact List.eq_of_mem_replicate hx
  suffices h : ∀ (g : List Bool) (L : List I), g.length = (L ++ [a]).length →
      (∀ x ∈ rightPart g (L ++ [a]), x = c) → ∃ l', leftPart g (L ++ [a]) = l' ++ [a] by
    obtain ⟨l', hl'⟩ := h f.1 l hlen hr
    exact ⟨l', (congrArg (leftPart f.1) hm).trans hl'⟩
  intro g L
  induction L generalizing g with
  | nil =>
    intro hg hx
    rcases g with _ | ⟨x, _ | _⟩ <;> simp at hg
    cases x
    · exact absurd (hx a (by simp [rightPart])) ha
    · exact ⟨[], rfl⟩
  | cons i L ih =>
    intro hg hx
    rcases g with _ | ⟨x, g⟩
    · simp at hg
    cases x
    · obtain ⟨l', h⟩ := ih g (by simpa using hg) fun y hy => hx y (by simp [rightPart, hy])
      exact ⟨l', by simp [leftPart, h]⟩
    · obtain ⟨l', h⟩ := ih g (by simpa using hg) fun y hy => hx y (by simpa [rightPart] using hy)
      exact ⟨i :: l', by simp [leftPart, h]⟩

include hJ hYmul hY

/-- **A red strand slides to the right of a block among other strands**: its word is a move above
the sequences in which it is the first of the reds of the block and it, if the diagrams from
sequences of the block that begin with a black strand are killed. -/
theorem isMove_slide
    (hJR : ∀ t : Canon.KLR.Seq β, ∀ a l, t.1 = a :: l → a ∉ R → ∀ u, b * u * e P t ∈ J)
    (hs : ∀ r ∈ R, β r ≠ 0 → ¬ [r, c].Sublist s.1) :
    IsMove (inMiddle ν₁ ν₃ (juxtapose P β (Finsupp.single c 1) (b ⊗ₜ 1)))
      (inMiddle ν₁ ν₃ (besideStrand c b)) (inMiddle ν₁ ν₃ (passWord P β c))
      (middleKilled ν₁ ν₃ (juxtaposeKilled J Y)) (middleKilled ν₁ ν₃ (besideKilled c J Y)) s := by
  refine isMove_inMiddle (fun x hx r => mul_mem_juxtaposeKilled _ _ hx r) s fun m hm => ?_
  rcases hl : m.1 with _ | ⟨a, l⟩
  · exact absurd (mem_of_seq_add_single hc m) (by simp [hl])
  by_cases hac : a = c
  · subst hac
    have ht : (l : Multiset I) = Finsupp.toMultiset β := by
      have h := m.2
      rw [hl, map_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add,
        ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right a).1 h
    exact isMove_passWord hc hJ hYmul hY ⟨l, ht⟩ hl
  have ha : a ∉ R := fun haR => by
    have hcl : c ∈ l :=
      (List.mem_cons.1 (hl ▸ mem_of_seq_add_single hc m)).resolve_left (Ne.symm hac)
    exact hs a haR (ne_zero_of_mem_of_ne (r := a) (m := m) (by simp [hl]) hac)
      ((sublist_head (List.Sublist.refl _) hcl).trans (hl ▸ hm))
  refine IsMove.of_killed (fun z => juxtapose_mul_mem_killed_left 1 (fun f u => ?_) z) fun z => ?_
  · obtain ⟨l', hl'⟩ := exists_leftSeq_eq_cons hl hac f
    exact hJR _ a l' hl' ha u
  let m₀ : Canon.KLR.Seq (Finsupp.single c 1 + β) := ⟨m.1, (single_add_comm c β).symm ▸ m.2⟩
  refine ⟨(weightCast P (single_add_comm c β)).symm
    (besideStrand c b * z * e P m), ?_, AlgEquiv.apply_symm_apply _ _⟩
  rw [map_mul, map_mul, besideStrand, AlgEquiv.symm_apply_apply,
    show (weightCast P (single_add_comm c β)).symm (e P m) = e P m₀ from
      (weightCast P (single_add_comm c β)).injective
        (by rw [AlgEquiv.apply_symm_apply, weightCast_e])]
  refine juxtapose_mul_mem_killed_right 1 (fun f u => ?_) _
  have hlen : f.1.length = (a :: l).length := f.length_eq.trans (congrArg List.length hl)
  obtain ⟨l', hl'⟩ : ∃ l', f.rightSeq.1 = a :: l' := by
    rcases hf : f.1 with _ | ⟨_ | _, g⟩
    · rw [hf] at hlen; simp at hlen
    · exact ⟨rightPart g l, show rightPart f.1 m.1 = _ by rw [hf, hl, rightPart]⟩
    · have h : a ∈ f.leftSeq.1 := by
        show a ∈ leftPart f.1 m.1
        rw [hf, hl, leftPart]
        exact List.mem_cons_self ..
      rw [Seq.eq_const f.leftSeq, Seq.const_val] at h
      exact absurd (List.eq_of_mem_replicate h) hac
  exact hJR _ a l' hl' ha u

/-- **A red strand slides to the left of a block among other strands**: its word is a move above
the sequences in which it is the last of the reds of the block and it, if the diagrams from
sequences of the block that end with a black strand are killed. -/
theorem isMove_slideBack
    (hJR : ∀ t : Canon.KLR.Seq β, ∀ a l, t.1 = l ++ [a] → a ∉ R → ∀ u, b * u * e P t ∈ J)
    (hs : ∀ r ∈ R, β r ≠ 0 → ¬ [c, r].Sublist s.1) :
    IsMove (inMiddle ν₁ ν₃ (besideStrand c b))
      (inMiddle ν₁ ν₃ (juxtapose P β (Finsupp.single c 1) (b ⊗ₜ 1)))
      (inMiddle ν₁ ν₃ (passWordBack P β c))
      (middleKilled ν₁ ν₃ (besideKilled c J Y)) (middleKilled ν₁ ν₃ (juxtaposeKilled J Y)) s := by
  refine isMove_inMiddle (fun x hx r => mul_mem_besideKilled hx r) s fun m hm => ?_
  obtain hl | ⟨l, a, hl⟩ := List.eq_nil_or_concat m.1
  · exact absurd (mem_of_seq_add_single hc m) (by simp [hl])
  rw [List.concat_eq_append] at hl
  by_cases hac : a = c
  · subst hac
    have ht : (l : Multiset I) = Finsupp.toMultiset β := by
      have h := m.2
      rw [hl, map_add, Finsupp.toMultiset_single, one_smul, ← Multiset.coe_add,
        Multiset.coe_singleton] at h
      exact add_right_cancel h
    exact isMove_passWordBack hc hJ hYmul hY ⟨l, ht⟩ hl
  have ha : a ∉ R := fun haR => by
    have hcl : c ∈ l := by
      have := hl ▸ mem_of_seq_add_single hc m
      simpa [Ne.symm hac] using this
    exact hs a haR (ne_zero_of_mem_of_ne (r := a) (m := m) (by simp [hl]) hac)
      (((List.singleton_sublist.2 hcl).append_right [a]).trans (hl ▸ hm))
  refine IsMove.of_killed (fun z => ?_) fun z => juxtapose_mul_mem_killed_left 1 (fun f u => ?_) z
  swap
  · obtain ⟨l', hl'⟩ := exists_leftSeq_eq_append hl hac f
    exact hJR _ a l' hl' ha u
  let m₀ : Canon.KLR.Seq (Finsupp.single c 1 + β) := ⟨m.1, (single_add_comm c β).symm ▸ m.2⟩
  refine ⟨(weightCast P (single_add_comm c β)).symm
    (besideStrand c b * z * e P m), ?_, AlgEquiv.apply_symm_apply _ _⟩
  rw [map_mul, map_mul, besideStrand, AlgEquiv.symm_apply_apply,
    show (weightCast P (single_add_comm c β)).symm (e P m) = e P m₀ from
      (weightCast P (single_add_comm c β)).injective
        (by rw [AlgEquiv.apply_symm_apply, weightCast_e])]
  refine juxtapose_mul_mem_killed_right 1 (fun f u => ?_) _
  obtain ⟨l', hl'⟩ : ∃ l', f.rightSeq.1 = l' ++ [a] := by
    have hlen : f.1.length = (l ++ [a]).length := f.length_eq.trans (congrArg List.length hl)
    have hr : ∀ x ∈ leftPart f.1 (l ++ [a]), x = c := fun x hx => by
      rw [← hl, show leftPart f.1 m.1 = f.leftSeq.1 from rfl, Seq.eq_const f.leftSeq,
        Seq.const_val] at hx
      exact List.eq_of_mem_replicate hx
    suffices h : ∀ (g : List Bool) (L : List I), g.length = (L ++ [a]).length →
        (∀ x ∈ leftPart g (L ++ [a]), x = c) → ∃ l', rightPart g (L ++ [a]) = l' ++ [a] by
      obtain ⟨l', hl'⟩ := h f.1 l hlen hr
      exact ⟨l', (congrArg (rightPart f.1) hl).trans hl'⟩
    intro g L
    induction L generalizing g with
    | nil =>
      intro hg hx
      rcases g with _ | ⟨x, _ | _⟩ <;> simp at hg
      cases x
      · exact ⟨[], rfl⟩
      · exact absurd (hx a (by simp [leftPart])) hac
    | cons i L ih =>
      intro hg hx
      rcases g with _ | ⟨x, g⟩
      · simp at hg
      cases x
      · obtain ⟨l', h⟩ := ih g (by simpa using hg) fun y hy => hx y (by simpa [leftPart] using hy)
        exact ⟨i :: l', by simp [rightPart, h]⟩
      · obtain ⟨l', h⟩ := ih g (by simpa using hg) fun y hy => hx y (by simp [leftPart, hy])
        exact ⟨l', by simp [rightPart, h]⟩
  exact hJR _ a l' hl' ha u

end Slide

open scoped Classical in
/-- **A black strand in front may be taken with the reds in the order at the bottom.** Below a
diagram into a sequence that begins with a colour `a` lie diagrams through sequences that are `a`
and the other colours of the bottom in their order. -/
theorem e_mul_mul_e_mem_span {v s : Canon.KLR.Seq μ} {a : I} {l : List I} (hv : v.1 = a :: l)
    (z : KLRAlgebra P μ) :
    e P v * z * e P s ∈ Submodule.span k {y | ∃ r r' : KLRAlgebra P μ, ∃ v' : Canon.KLR.Seq μ,
      (∃ l₁ l₂, s.1 = l₁ ++ a :: l₂ ∧ v'.1 = a :: (l₁ ++ l₂)) ∧
        y = r * e P v' * r' * e P s} := by
  obtain ⟨ν', hν'⟩ : ∃ ν' : I →₀ ℕ, Finsupp.toMultiset ν' = (l : Multiset I) :=
    ⟨Multiset.toFinsupp (l : Multiset I), Multiset.toFinsupp_toMultiset _⟩
  have hμ : μ = Finsupp.single a 1 + ν' := (Function.LeftInverse.injective
      (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp) (by
    rw [map_add, hν', ← v.2, hv, Finsupp.toMultiset_single, one_smul, Multiset.singleton_add,
      Multiset.cons_coe])
  subst hμ
  obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s)
    (e P (Seq.const a 1) ⊗ₜ e P (⟨l, hν'.symm⟩ : Canon.KLR.Seq ν')) z
  have hve : juxtapose P (Finsupp.single a 1) ν'
      (e P (Seq.const a 1) ⊗ₜ e P (⟨l, hν'.symm⟩ : Canon.KLR.Seq ν')) = e P v := by
    rw [juxtapose_e]
    exact congrArg _ (Seq.ext (by rw [Seq.append_val, Seq.const_val, hv]; rfl))
  rw [← hve, hC]
  refine Submodule.sum_mem _ fun f _ => Submodule.subset_span
    ⟨juxtapose P _ ν' (e P (Seq.const a 1) ⊗ₜ e P (⟨l, hν'.symm⟩ : Canon.KLR.Seq ν') * C f),
      crossingWord P _ (shuffleLetters 0 f.1), f.leftSeq.append f.rightSeq, ?_, ?_⟩
  · have hone : leftPart f.1 s.1 = [a] := by
      show f.leftSeq.1 = _
      rw [Seq.eq_const f.leftSeq, Seq.const_val, List.replicate_one]
    suffices h : ∀ (g : List Bool) (L : List I), g.length = L.length → leftPart g L = [a] →
        ∃ l₁ l₂, L = l₁ ++ a :: l₂ ∧ rightPart g L = l₁ ++ l₂ by
      obtain ⟨l₁, l₂, h₁, h₂⟩ := h f.1 s.1 f.length_eq hone
      refine ⟨l₁, l₂, h₁, ?_⟩
      rw [Seq.append_val, show f.leftSeq.1 = [a] from hone, show f.rightSeq.1 = l₁ ++ l₂ from h₂]
      rfl
    intro g L
    induction L generalizing g with
    | nil => intro hg h; rcases g with _ | ⟨_, _⟩ <;> simp_all [leftPart]
    | cons i L ih =>
      intro hg h
      rcases g with _ | ⟨x, g⟩
      · simp at hg
      cases x
      · obtain ⟨l₁, l₂, h₁, h₂⟩ := ih g (by simpa using hg) (by simpa [leftPart] using h)
        exact ⟨i :: l₁, l₂, by simp [h₁], by simp [rightPart, h₂]⟩
      · simp only [leftPart, List.cons.injEq] at h
        refine ⟨[], L, by simp [h.1], ?_⟩
        have hp := perm_leftPart_append_rightPart (f := g) (l := L) (by simpa using hg)
        rw [h.2, List.nil_append] at hp
        simp only [rightPart, List.nil_append]
        exact (rightPart_sublist g L).eq_of_length hp.length_eq
  · rw [map_mul (juxtapose P (Finsupp.single a 1) ν') _ (_ ⊗ₜ _), juxtapose_e]
    simp only [mul_assoc]

end FloerLinks.Webster.RedKLR

end
