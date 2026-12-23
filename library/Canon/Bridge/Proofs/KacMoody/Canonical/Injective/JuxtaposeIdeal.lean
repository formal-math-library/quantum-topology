import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction

/-!
# Ideals and juxtapositions of KLR diagrams

As the words of shuffles are independent over juxtapositions, a map of `R(ν) ⊗ R(ν')` that kills
the coefficients of some elements of `R(ν + ν')` kills every tensor whose juxtaposition lies in
the right ideal of these elements. If no colour occurs in both contents, the corner of
`1_{ν,ν'}` consists of juxtapositions.

## Main statements

* `Canon.KLR.map_eq_zero_of_juxtapose_mem_span`: the tensors in such a right ideal.
* `Canon.KLR.shuffleCoeff_e_vanishes`: the coefficients of elements ending in a given colour.
* `Canon.KLR.exists_juxtapose_eq_of_disjoint`: the corner of contents without a common colour.
* `Canon.KLR.concatUnit_mul_mul_e_eq_zero`: a bound on degrees from the shuffles.
-/

noncomputable section

namespace Canon.KLR

universe u v w

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ν ν' : I →₀ ℕ}

/-- The shuffle of a concatenation that moves nothing. -/
lemma exists_shuffle_append (s : Seq ν) (t : Seq ν') : ∃ f : Shuffle ν ν' (s.append t),
    shuffleLetters 0 f.1 = [] ∧ f.leftSeq = s ∧ f.rightSeq = t := by
  have key : ∀ l l' : List I,
      leftPart (List.replicate l.length true ++ List.replicate l'.length false) (l ++ l') = l ∧
        rightPart (List.replicate l.length true ++ List.replicate l'.length false) (l ++ l') = l' :=
    fun l l' => by
      induction l with
      | nil =>
        induction l' with
        | nil => simp [leftPart, rightPart]
        | cons i l' ih => simpa [List.replicate_succ, leftPart, rightPart] using ih
      | cons i l ih => simpa [List.replicate_succ, leftPart, rightPart] using ih
  refine ⟨⟨List.replicate s.1.length true ++ List.replicate t.1.length false, ?_, ?_⟩,
    shuffleLetters_replicate_append_replicate _ _ 0, Seq.ext (key _ _).1, Seq.ext (key _ _).2⟩
  · simp [Seq.length_eq, size_add]
  · show ((leftPart _ (s.1 ++ t.1) : List I) : Multiset I) = _
    rw [(key _ _).1, s.2]

variable {B : Type w} [Ring B] [Algebra k B]

/-- A map that kills the coefficients of the elements of `G` kills the tensors whose
juxtaposition lies in their right ideal. -/
theorem map_eq_zero_of_juxtapose_mem_span (π : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₐ[k] B)
    {G : Set (KLRAlgebra P (ν + ν'))}
    (hG : ∀ g ∈ G, ∀ s, ∃ c, IsShuffleCoeff P s c ∧
      shuffleMap P s c = concatUnit P ν ν' * g * e P s ∧ ∀ f, π (c f) = 0)
    {z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'}
    (hz : juxtapose P ν ν' z ∈ Submodule.span k {y | ∃ g ∈ G, ∃ b, y = g * b}) : π z = 0 := by
  classical
  let S : KLRAlgebra P (ν + ν') → Prop := fun y => ∀ s, ∃ c, IsShuffleCoeff P s c ∧
    shuffleMap P s c = concatUnit P ν ν' * y * e P s ∧ ∀ f, π (c f) = 0
  have hS : S (juxtapose P ν ν' z) := by
    refine Submodule.span_induction (p := fun y _ => S y) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨g, hg, b, rfl⟩ s
      choose c hc hcg hcπ using hG g hg
      choose d hd hdb using fun (t : Seq (ν + ν')) (f : Shuffle ν ν' t) =>
        exists_shuffleMap_eq P s (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P t * b)
      refine ⟨∑ t, ∑ f, c t f • d t f, fun u => ?_, ?_, fun u => ?_⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ =>
          congrArg (c t f * ·) (hd t f u)
      · have e1 : concatUnit P ν ν' * g =
            ∑ t, concatUnit P ν ν' * g * e P t := by
          rw [← Finset.mul_sum, sum_e P, mul_one]
        rw [map_sum, ← mul_assoc, e1, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_sum, ← hcg t, shuffleMap_apply P t, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [shuffleMap_smul, hdb, ← mul_assoc, ← mul_assoc, juxtapose_mul_concatUnit]
        simp only [mul_assoc]
      · simp [Finset.sum_apply, map_sum, hcπ]
    · exact fun s => ⟨0, fun f => by simp, by simp, fun f => by simp⟩
    · intro y y' _ _ hy hy' s
      obtain ⟨c, hc, hcy, hcπ⟩ := hy s
      obtain ⟨c', hc', hcy', hcπ'⟩ := hy' s
      exact ⟨c + c', fun f => by simp [add_mul, hc f, hc' f],
        by rw [map_add, hcy, hcy', mul_add, add_mul], fun f => by simp [hcπ f, hcπ' f]⟩
    · intro a y _ hy s
      obtain ⟨c, hc, hcy, hcπ⟩ := hy s
      exact ⟨a • c, fun f => by simp [hc f], by rw [map_smul, hcy, mul_smul_comm, smul_mul_assoc],
        fun f => by simp [hcπ f]⟩
  have key : ∀ (s : Seq ν) (t : Seq ν'), π (z * e P s ⊗ₜ e P t) = 0 := fun s t => by
    obtain ⟨c, hc, hcz, hcπ⟩ := hS (s.append t)
    obtain ⟨f, hf, hfs, hft⟩ := exists_shuffle_append s t
    have hfix : IsShuffleCoeff P (s.append t) (Pi.single f (z * e P s ⊗ₜ e P t)) := fun g => by
      rcases eq_or_ne g f with rfl | hg
      · rw [Pi.single_eq_same, hfs, hft, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          e_mul_self, e_mul_self]
      · rw [Pi.single_eq_of_ne hg, zero_mul]
    have e1 : shuffleMap P (s.append t) (Pi.single f (z * e P s ⊗ₜ e P t)) =
        concatUnit P ν ν' * juxtapose P ν ν' z * e P (s.append t) := by
      rw [shuffleMap_apply, Finset.sum_eq_single f]
      · rw [Pi.single_eq_same, hf, show crossingWord P (ν + ν') ([] : List ℕ) = 1 from rfl,
          one_mul, map_mul, juxtapose_e, mul_assoc, e_mul_self, concatUnit_mul_juxtapose]
      · intro g _ hg
        simp [Pi.single_eq_of_ne hg]
      · simp
    have := hcπ f
    rwa [shuffleMap_injective P hc hfix (hcz.trans e1.symm), Pi.single_eq_same] at this
  have hone : (1 : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') =
      ∑ s : Seq ν, ∑ t : Seq ν', e P s ⊗ₜ e P t := by
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_e,
      Algebra.TensorProduct.one_def]
  rw [← mul_one z, hone, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun t _ => key s t

/-- A map that kills a colour in front of either block kills the coefficients of what ends in a
sequence with that colour in front. -/
theorem shuffleCoeff_e_vanishes (π : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₐ[k] B)
    {u : Seq (ν + ν')} {p : I} (hu : u.1.head? = some p)
    (hl : ∀ s : Seq ν, s.1.head? = some p → ∀ y, π (e P s ⊗ₜ y) = 0)
    (hr : ∀ t : Seq ν', t.1.head? = some p → ∀ y, π (y ⊗ₜ e P t) = 0)
    (a : KLRAlgebra P (ν + ν')) (s : Seq (ν + ν')) :
    ∃ c, IsShuffleCoeff P s c ∧ shuffleMap P s c = concatUnit P ν ν' * (a * e P u) * e P s ∧
      ∀ f, π (c f) = 0 := by
  classical
  rcases eq_or_ne u s with rfl | hus
  swap
  · exact ⟨0, fun f => by simp, by simp [mul_assoc, e_mul_of_ne P hus], fun f => by simp⟩
  obtain ⟨c, hc, hca⟩ := exists_shuffleMap_eq P u a
  refine ⟨c, hc, by rw [hca, mul_assoc _ (a * _), mul_assoc a, e_mul_self, mul_assoc],
    fun f => ?_⟩
  rw [← hc f, map_mul]
  suffices h : π (e P f.leftSeq ⊗ₜ e P f.rightSeq) = 0 by rw [h, mul_zero]
  obtain ⟨l, hl'⟩ := List.head?_eq_some_iff.1 hu
  have hlen := f.length_eq
  rcases hf : f.1 with _ | ⟨b, g⟩
  · rw [hf, hl'] at hlen
    simp at hlen
  cases b
  · refine hr _ ?_ _
    show (rightPart f.1 u.1).head? = _
    simp [hf, hl', rightPart]
  · refine hl _ ?_ _
    show (leftPart f.1 u.1).head? = _
    simp [hf, hl', leftPart]

/-- A map that kills a tensor kills the coefficients of the multiples of an element that has it as
its value in the juxtapositions. -/
theorem shuffleCoeff_mul_vanishes (π : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₐ[k] B)
    {d : KLRAlgebra P (ν + ν')} {z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'}
    (hd : concatUnit P ν ν' * d = juxtapose P ν ν' z) (hz : π z = 0)
    (y : KLRAlgebra P (ν + ν')) (s : Seq (ν + ν')) :
    ∃ c, IsShuffleCoeff P s c ∧ shuffleMap P s c = concatUnit P ν ν' * (d * y) * e P s ∧
      ∀ f, π (c f) = 0 := by
  obtain ⟨c, hc, hcy⟩ := exists_shuffleMap_eq P s y
  refine ⟨z • c, fun f => by simp [mul_assoc, hc f], ?_, fun f => by simp [hz]⟩
  rw [shuffleMap_smul, hcy, ← mul_assoc _ d, hd, ← mul_assoc, ← mul_assoc,
    juxtapose_mul_concatUnit]

/-- Words in which no colour of the left part occurs right have one shuffle. -/
lemma eq_replicate_of_disjoint : ∀ (u t : List I) (f : List Bool),
    f.length = (u ++ t).length → (∀ x ∈ rightPart f (u ++ t), x ∉ u) →
      (∀ x ∈ leftPart f (u ++ t), x ∉ t) →
        f = List.replicate u.length true ++ List.replicate t.length false
  | [], [], f, h, _, _ => by simpa using h
  | [], i :: t, [], h, _, _ => by simp at h
  | [], i :: t, b :: f, h, hr, hl => by
    cases b
    · simp only [List.length_nil, List.replicate_zero, List.nil_append, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and]
      simpa using eq_replicate_of_disjoint [] t f (by simpa using h) (fun x _ => by simp)
        fun x hx hxt => hl x (by simpa [leftPart] using hx) (List.mem_cons_of_mem _ hxt)
    · exact absurd (List.mem_cons_self ..) (hl i (by simp [leftPart]))
  | i :: u, t, [], h, _, _ => by simp at h
  | i :: u, t, b :: f, h, hr, hl => by
    cases b
    · exact absurd (List.mem_cons_self ..) (hr i (by simp [rightPart]))
    · simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and]
      exact eq_replicate_of_disjoint u t f (by simpa using h)
        (fun x hx hxu => hr x (by simpa [rightPart] using hx) (List.mem_cons_of_mem _ hxu))
        fun x hx => hl x (by simp [leftPart, hx])

/-- Without a common colour the corner of `1_{ν,ν'}` consists of juxtapositions. -/
theorem exists_juxtapose_eq_of_disjoint (h : Disjoint ν.support ν'.support)
    (y : KLRAlgebra P (ν + ν')) :
    ∃ z, juxtapose P ν ν' z = concatUnit P ν ν' * y * concatUnit P ν ν' := by
  classical
  have hd : ∀ x, x ∈ ν.support → x ∉ ν'.support := fun _ hx => Finset.disjoint_left.1 h hx
  have hs : ∀ (s : Seq ν) (t : Seq ν') (f : Shuffle ν ν' (s.append t)),
      shuffleLetters 0 f.1 = [] := fun s t f => by
    rw [eq_replicate_of_disjoint s.1 t.1 f.1 (by simpa using f.length_eq) ?_ ?_,
      shuffleLetters_replicate_append_replicate]
    · intro x hx hxs
      have h1 : x ∈ (f.rightSeq.1 : Multiset I) := hx
      have h2 : x ∈ (s.1 : Multiset I) := hxs
      rw [Seq.coe_val, Finsupp.mem_toMultiset] at h1 h2
      exact hd x h2 h1
    · intro x hx hxt
      have h1 : x ∈ (f.leftSeq.1 : Multiset I) := hx
      have h2 : x ∈ (t.1 : Multiset I) := hxt
      rw [Seq.coe_val, Finsupp.mem_toMultiset] at h1 h2
      exact hd x h1 h2
  have key : ∀ (s : Seq ν) (t : Seq ν'), ∃ z,
      juxtapose P ν ν' z = concatUnit P ν ν' * y * e P (s.append t) := fun s t => by
    obtain ⟨c, -, hc⟩ := exists_shuffleMap_eq P (s.append t) y
    refine ⟨(∑ f, c f) * e P s ⊗ₜ e P t, ?_⟩
    rw [← hc, shuffleMap_apply, map_mul, juxtapose_e, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      rw [hs s t f, show crossingWord P (ν + ν') ([] : List ℕ) = 1 from rfl, one_mul]
  choose z hz using key
  refine ⟨∑ s, ∑ t, z s t, ?_⟩
  rw [map_sum]
  conv_rhs => arg 2; rw [concatUnit]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => hz s t

/-- No product of degree below the degrees of the shuffles of the sequence on its right. -/
theorem concatUnit_mul_mul_e_eq_zero (s : Seq (ν + ν')) {m b : ℤ}
    (hb : ∀ j < b, tensorDegreePiece P ν ν' j = ⊥)
    (hs : ∀ f : Shuffle ν ν' s, m < b + shuffleDegree D f.1 s.1)
    {a : KLRAlgebra P (ν + ν')} (ha : a ∈ degreePiece P (ν + ν') m) :
    concatUnit P ν ν' * a * e P s = 0 := by
  obtain ⟨c, hc, hca⟩ := exists_shuffleMap_eq P s a
  have hm : shuffleMap P s c ∈ degreePiece P (ν + ν') m := by
    rw [hca]
    simpa using SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (concatUnit_mem_degreePiece P ν ν') ha) (e_mem_degreePiece P s)
  have hzero : c = 0 := funext fun f => by
    have h1 := mem_tensorDegreePiece_of_shuffleMap P hc hm f
    rw [hb _ (by linarith [hs f]), Submodule.mem_bot] at h1
    exact h1
  rw [← hca, hzero, map_zero]

/-- Degrees of a tensor are bounded below by sums of bounds of the factors. -/
lemma tensorDegreePiece_eq_bot {b b' : ℤ} (hb : ∀ j < b, degreePiece P ν j = ⊥)
    (hb' : ∀ j < b', degreePiece P ν' j = ⊥) {j : ℤ} (hj : j < b + b') :
    tensorDegreePiece P ν ν' j = ⊥ := by
  refine eq_bot_iff.2 (tensorPiece_le fun i y y' hy hy' => ?_)
  rcases lt_or_ge i b with hi | hi
  · rw [hb i hi, Submodule.mem_bot] at hy
    simp [hy]
  · rw [hb' _ (by omega), Submodule.mem_bot] at hy'
    simp [hy']

/-- A colour dot of the left content is a juxtaposed one. -/
lemma concatUnit_mul_sum_dot_left [DecidableEq I] (p : I) (hp : p ∈ ν.support) :
    concatUnit P ν ν' * ∑ s : Seq (ν + ν'), x P (ν + ν') (s.1.idxOf p) * e P s =
      juxtapose P ν ν' ((∑ s : Seq ν, x P ν (s.1.idxOf p) * e P s) ⊗ₜ 1) := by
  have hmem : ∀ s : Seq ν, p ∈ s.1 := fun s => by
    rw [← Multiset.mem_coe, Seq.coe_val, Finsupp.mem_toMultiset]
    exact hp
  rw [← sum_e P (ν := ν'), TensorProduct.sum_tmul, map_sum, concatUnit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hlt : s.1.idxOf p < size ν := by
    rw [← s.length_eq]
    exact List.idxOf_lt_length_of_mem (hmem s)
  rw [juxtapose_x_mul P hlt, juxtapose_e, Finset.mul_sum, Finset.sum_eq_single (s.append t)]
  · rw [← mul_assoc, ← x_mul_e, mul_assoc, e_mul_self, Seq.append_val,
      List.idxOf_append_of_mem (hmem s)]
  · intro u _ hu
    rw [← mul_assoc, ← x_mul_e, mul_assoc, e_mul_of_ne P hu.symm, mul_zero]
  · simp

/-- A colour dot of the right content alone is a juxtaposed one. -/
lemma concatUnit_mul_sum_dot_right [DecidableEq I] (p : I) (hp : p ∉ ν.support) :
    concatUnit P ν ν' * ∑ s : Seq (ν + ν'), x P (ν + ν') (s.1.idxOf p) * e P s =
      juxtapose P ν ν' (1 ⊗ₜ ∑ t : Seq ν', x P ν' (t.1.idxOf p) * e P t) := by
  have hmem : ∀ s : Seq ν, p ∉ s.1 := fun s => by
    rw [← Multiset.mem_coe, Seq.coe_val, Finsupp.mem_toMultiset]
    exact hp
  rw [← sum_e P (ν := ν), TensorProduct.sum_tmul, map_sum, concatUnit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [juxtapose_mul_x, juxtapose_e, Finset.mul_sum, Finset.sum_eq_single (s.append t)]
  · rw [← mul_assoc, ← x_mul_e, mul_assoc, e_mul_self, Seq.append_val,
      List.idxOf_append_of_notMem (hmem s), s.length_eq]
  · intro u _ hu
    rw [← mul_assoc, ← x_mul_e, mul_assoc, e_mul_of_ne P hu.symm, mul_zero]
  · simp

end Canon.KLR

end
