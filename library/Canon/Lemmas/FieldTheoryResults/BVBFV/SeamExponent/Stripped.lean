/-
The exponent of a pairing along a seam from its cancelled contraction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Reduction
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Exponent

/-!
# The exponent of a pairing along a seam

A function of two lists, summed over the divisions of one list, has as exponent the quadratic
function of a real form between marked entries of the two sides, when the function with the pairs
of this form cancelled has no marked entries at order zero and few at every order.

## Main results

* `FieldTheoryResults.BVBFV.hasExponent_pairSum`
* `FieldTheoryResults.BVBFV.hasExponent_of_stripped`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section General

variable {W W₁ W₂ : GradedSpace.{0}}

/-- Permuted entries keep a coefficient of a formal functional that vanishes. -/
theorem coeff_eq_zero_of_perm {F : List W.Point → StateRing}
    (hF : F ∈ formalFunctionals W StateRing) {K : ℕ} {l l' : List W.Point} (h : l.Perm l')
    (pre : List W.Point) (h0 : PowerSeries.coeff K (F (pre ++ l)) = 0) :
    PowerSeries.coeff K (F (pre ++ l')) = 0 := by
  induction h generalizing pre with
  | nil => exact h0
  | cons x _ ih => simpa using ih (pre ++ [x]) (by simpa using h0)
  | swap x y l => rw [hF.2.2, _root_.BVBFV.coeff_koszulSign_mul, h0, mul_zero]
  | trans _ _ ih ih' => exact ih' pre (ih pre h0)

/-- The entries of the first part of a division are entries of the list. -/
theorem mem_of_mem_splits_fst {l : List W.Point} {s : List W.Point × List W.Point × StateRing}
    (hs : s ∈ splits StateRing l) : ∀ x ∈ s.1, x ∈ l := by
  obtain ⟨r₁, r₂, t, ht, h₁, -, -, e₁, -⟩ := exists_of_mem_splits_append (p := (· ∈ l)) (res := l)
    (l := []) (fun _ h => h) (by rwa [List.append_nil])
  obtain rfl : t = ([], [], 1) := List.mem_singleton.1 ht
  rwa [e₁, List.append_nil]

/-- On lists of entries on which an even functional vanishes, its exponential acts as one. -/
theorem exp_mul_eq_right {f g : List W.Point → StateRing} (hf : ∀ b, twist b f = f)
    {l : List W.Point} (h : ∀ k, (∀ x ∈ k, x ∈ l) → f k = 0) : mul (exp f) g l = g l := by
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun s hs => ?_)) (congrFun (one_mul' g) l)
  refine congrArg (fun r => s.2.2 * (r * g s.2.1)) ?_
  have hs' := mem_of_mem_splits_fst hs
  obtain ⟨_ | ⟨x, k⟩, _, _⟩ := s
  · exact exp_nil f
  · rw [exp_cons hf]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    rw [insertion, h _ (List.forall_mem_cons.2 ⟨hs' x List.mem_cons_self, fun y hy =>
      hs' y (List.mem_cons_of_mem _ (mem_of_mem_splits_fst ht y hy))⟩), zero_mul, mul_zero]

variable (L₁ : GradedMap W W₁ 0) (L₂ : GradedMap W W₂ 0)

/-- A coefficient of the sum over the divisions of a list vanishes when it does at finitely many
pairs of lists of images. -/
theorem exists_divisions {p : W.Point → Prop} {p₁ : W₁.Point → Prop} {p₂ : W₂.Point → Prop}
    (h₁ : ∀ x, p x → ∀ y ∈ L₁.apply x, p₁ y) (h₂ : ∀ x, p x → ∀ z ∈ L₂.apply x, p₂ z)
    (l : List W.Point) (hl : ∀ x ∈ l, p x) :
    ∃ T : List (List W₁.Point × List W₂.Point),
      (∀ t ∈ T, (∀ y ∈ t.1, p₁ y) ∧ ∀ z ∈ t.2, p₂ z) ∧
      ∀ (w : List W₁.Point → List W₂.Point → StateRing) (K : ℕ),
        (∀ t ∈ T, PowerSeries.coeff K (w t.1 t.2) = 0) →
          PowerSeries.coeff K (pairSum L₁ L₂ w l) = 0 := by
  induction l with
  | nil => exact ⟨[([], [])], by simp, fun w K h => by simpa [pairSum_nil] using h⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨T, hT, h⟩ := ih hl
    refine ⟨(L₁.apply x).flatMap (fun y => T.map fun t => (y :: t.1, t.2)) ++
      (L₂.apply x).flatMap (fun z => T.map fun t => (t.1, z :: t.2)), fun t ht => ?_,
      fun w K hw => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨y, hy, ht⟩ := List.mem_flatMap.1 ht <;>
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      · exact ⟨List.forall_mem_cons.2 ⟨h₁ x hx y hy, (hT t' ht').1⟩, (hT t' ht').2⟩
      · exact ⟨(hT t' ht').1, List.forall_mem_cons.2 ⟨h₂ x hx y hy, (hT t' ht').2⟩⟩
    · have hw' := List.forall_mem_append.1 hw
      rw [pairSum_cons, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
      refine (congrArg₂ (· + ·) (List.sum_eq_zero fun r hr => ?_)
        (List.sum_eq_zero fun r hr => ?_)).trans (add_zero 0) <;>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      · exact h _ _ fun t ht => hw'.1 _ (List.mem_flatMap.2 ⟨y, hy, List.mem_map_of_mem ht⟩)
      · refine h _ _ fun t ht => ?_
        rw [_root_.BVBFV.coeff_koszulSign_mul,
          hw'.2 _ (List.mem_flatMap.2 ⟨y, hy, List.mem_map_of_mem ht⟩), mul_zero]

/-- Entries with one image, on the second side, in front of the list. -/
theorem coeff_pairSum_append_eq_zero {T : List (List W₁.Point × List W₂.Point)} {u : List W.Point}
    {K : ℕ} (hT : ∀ w : List W₁.Point → List W₂.Point → StateRing,
      (∀ t ∈ T, PowerSeries.coeff K (w t.1 t.2) = 0) → PowerSeries.coeff K (pairSum L₁ L₂ w u) = 0)
    {l : List W.Point} {ys : List W₂.Point}
    (h : List.Forall₂ (fun x z => HasImage L₁ L₂ x (Sum.inr z)) l ys)
    {w : List W₁.Point → List W₂.Point → StateRing}
    (hw : ∀ t ∈ T, PowerSeries.coeff K (w t.1 (ys ++ t.2)) = 0) :
    PowerSeries.coeff K (pairSum L₁ L₂ w (l ++ u)) = 0 := by
  induction h generalizing w with
  | nil => exact hT w hw
  | cons hx _ ih =>
    rw [List.cons_append, pairSum_cons, hx.1, hx.2, List.map_nil, List.sum_nil, zero_add,
      List.map_singleton, List.sum_singleton]
    refine ih fun t ht => ?_
    rw [_root_.BVBFV.coeff_koszulSign_mul]
    exact (congrArg _ (hw t ht)).trans (mul_zero _)

/-- The quadratic function of a form between the two sides on two entries. -/
theorem pairSum_pairEntries_pair (S : W₁.Point → W₂.Point → StateRing) (x x' : W.Point) :
    pairSum L₁ L₂ (pairEntries S) [x, x'] =
      ((L₁.apply x).map fun y => ((L₂.apply x').map fun z => S y z).sum).sum +
        ((L₂.apply x).map fun z => ((L₁.apply x').map fun y =>
          koszulSign StateRing (W₂.degree z.1) (W₁.degree y.1) * S y z).sum).sum := by
  refine (congrFun (insertion_pairSum_pairEntries L₁ L₂ S x) [x']).trans ?_
  rw [Pi.add_apply]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y _ => ?_))
    (congrArg List.sum (List.map_congr_left fun z _ => ?_)) <;>
  · rw [comap_cons]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    simp [comap, GradedMap.choices, insertion, linearPart]

variable {p : W.Point → Prop} {p₁ : W₁.Point → Prop} {p₂ : W₂.Point → Prop}
  {side : W.Point → W₁.Point ⊕ W₂.Point}

variable {L₁ L₂} in
/-- Marked entries with one image each, sorted by the side of the image. -/
theorem exists_sorted (hside : ∀ x, p x → HasImage L₁ L₂ x (side x) ∧ Sum.elim p₁ p₂ (side x))
    (m : List W.Point) (hm : ∀ x ∈ m, p x) :
    ∃ (l l' : List W.Point) (xs : List W₁.Point) (ys : List W₂.Point), m.Perm (l ++ l') ∧
      (∀ x ∈ l, p x) ∧ l.map side = xs.map Sum.inl ∧ (∀ y ∈ xs, p₁ y) ∧ (∀ z ∈ ys, p₂ z) ∧
      List.Forall₂ (fun x z => HasImage L₁ L₂ x (Sum.inr z)) l' ys := by
  induction m with
  | nil => exact ⟨[], [], [], [], .nil, by simp, rfl, by simp, by simp, .nil⟩
  | cons x m ih =>
    obtain ⟨hx, hm⟩ := List.forall_mem_cons.1 hm
    obtain ⟨l, l', xs, ys, hp, hl, h, hxs, hys, h'⟩ := ih hm
    have hx' := hside x hx
    rcases hs : side x with y | z <;> rw [hs] at hx'
    · exact ⟨x :: l, l', y :: xs, ys, hp.cons x, List.forall_mem_cons.2 ⟨hx, hl⟩, by simp [hs, h],
        List.forall_mem_cons.2 ⟨hx'.2, hxs⟩, hys, h'⟩
    · exact ⟨l, x :: l', xs, z :: ys, (hp.cons x).trans List.perm_middle.symm, hl, h, hxs,
        List.forall_mem_cons.2 ⟨hx'.2, hys⟩, .cons hx'.1 h'⟩

/-- **The exponent of a sum over divisions.**  Marked entries have one image each, which is marked,
and the images of the others are not.  If the function of two lists with the pairs of a real form
between marked entries cancelled has no marked entries at order zero and few at every order, then
the quadratic function of the form is the exponent. -/
theorem hasExponent_pairSum
    (hside : ∀ x, p x → HasImage L₁ L₂ x (side x) ∧ Sum.elim p₁ p₂ (side x))
    (h₁ : ∀ x, ¬ p x → ∀ y ∈ L₁.apply x, ¬ p₁ y) (h₂ : ∀ x, ¬ p x → ∀ z ∈ L₂.apply x, ¬ p₂ z)
    {S : W₁.Point → W₂.Point → StateRing}
    (hdeg : ∀ y z, S y z ≠ 0 → W₁.degree y.1 + W₂.degree z.1 = 0)
    (hbi : IsBiformal (pairEntries S)) (hreal : ∀ y z, S y z ∈ LinearMap.range actionCoeff)
    (hres : ∀ y z, S y z ≠ 0 → p₁ y ∧ p₂ z) {w : List W₁.Point → List W₂.Point → StateRing}
    (hw : IsBiformal w)
    (hlong : ∀ a c, (∀ y ∈ a, ¬ p₁ y) → (∀ z ∈ c, ¬ p₂ z) → ∀ K, ∃ N,
      ∀ (xs : List W₁.Point) (ys : List W₂.Point), (∀ y ∈ xs, p₁ y) → (∀ z ∈ ys, p₂ z) →
        N < xs.length + ys.length →
          PowerSeries.coeff K (strippedAll S (xs.map Sum.inl) w a (ys ++ c)) = 0)
    (hzero : ∀ (xs : List W₁.Point) (ys : List W₂.Point), (∀ y ∈ xs, p₁ y) → (∀ z ∈ ys, p₂ z) →
      ¬ (xs = [] ∧ ys = []) → PowerSeries.coeff 0 (strippedAll S (xs.map Sum.inl) w [] ys) = 0) :
    HasExponent p (pairSum L₁ L₂ (pairEntries S)) (pairSum L₁ L₂ w) := by
  have hS₁ : ∀ {y}, ¬ p₁ y → ∀ z, S y z = 0 := fun hy z => by_contra fun h => hy (hres _ _ h).1
  have hS₂ : ∀ {z}, ¬ p₂ z → ∀ y, S y z = 0 := fun hz y => by_contra fun h => hz (hres _ _ h).2
  have hS : IsParityZero S := fun y z b => by
    by_cases h : S y z = 0
    · rw [h, mul_zero, mul_zero]
    · rw [eq_neg_of_add_eq_zero_right (hdeg y z h), koszulSign, koszulSign, mul_neg,
        Int.negOnePow_neg]
  set Q := pairSum L₁ L₂ (pairEntries S)
  have hQ : ∀ x x', Q [x, x'] = _ := pairSum_pairEntries_pair L₁ L₂ S
  have hlen : ∀ l : List W.Point, l.length ≠ 2 → Q l = 0 :=
    fun l hl => pairSum_eq_zero L₁ L₂ fun a c hac => by
      rcases a with _ | ⟨y, _ | ⟨y', a⟩⟩
      · rfl
      · rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
        · rfl
        · exact absurd hac.symm hl
        · rfl
      · rfl
  have hQd : HasDegree 0 Q := fun l hl => by
    by_cases h2 : l.length = 2
    · obtain ⟨x, x', rfl⟩ := List.length_eq_two.1 h2
      have h0 : ∀ y z, W₁.degree y.1 + W₂.degree z.1 = W.degree x.1 + W.degree x'.1 →
          S y z = 0 := fun y z e => by_contra fun h => hl (by
        simpa [GradedSpace.listDegree] using e.symm.trans (hdeg y z h))
      rw [hQ]
      refine (congrArg₂ (· + ·) (List.sum_eq_zero fun r hr => ?_)
        (List.sum_eq_zero fun r hr => ?_)).trans (add_zero 0) <;>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr <;>
        refine List.sum_eq_zero fun r hr => ?_ <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      · exact h0 y z (by
          rw [L₁.degree_of_mem_apply hy, L₂.degree_of_mem_apply hz, add_zero, add_zero])
      · rw [h0 z y (by rw [L₁.degree_of_mem_apply hz, L₂.degree_of_mem_apply hy]; ring), mul_zero]
    · exact hlen l h2
  have hQ0 : ∀ {x x'}, (∀ y ∈ L₁.apply x, ¬ p₁ y) →
      (∀ y ∈ L₁.apply x', ¬ p₁ y) ∨ (∀ z ∈ L₂.apply x, ¬ p₂ z) → Q [x, x'] = 0 := by
    intro x x' hx hx'
    rw [hQ]
    refine (congrArg₂ (· + ·) (List.sum_eq_zero fun r hr => ?_)
      (List.sum_eq_zero fun r hr => ?_)).trans (add_zero 0) <;>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr <;>
      refine List.sum_eq_zero fun r hr => ?_ <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    · exact hS₁ (hx y hy) z
    · rw [hx'.elim (fun h => hS₁ (h z hz) y) fun h => hS₂ (h y hy) z, mul_zero]
  have hQn : HasDegree 0 (-Q) := fun l hl => by rw [Pi.neg_apply, hQd l hl, neg_zero]
  have hR := mul_mem (exp_mem (neg_mem (pairSum_mem hbi : Q ∈ formalFunctionals W StateRing)))
    (pairSum_mem (L₁ := L₁) (L₂ := L₂) hw)
  have key : ∀ (u : List W.Point), (∀ x ∈ u, ¬ p x) → ∀ T : List (List W₁.Point × List W₂.Point),
      ∀ K, (∀ w : List W₁.Point → List W₂.Point → StateRing,
        (∀ t ∈ T, PowerSeries.coeff K (w t.1 t.2) = 0) →
          PowerSeries.coeff K (pairSum L₁ L₂ w u) = 0) →
      ∀ (l l' : List W.Point) (xs : List W₁.Point) (ys : List W₂.Point), (∀ x ∈ l, p x) →
        l.map side = xs.map Sum.inl →
        List.Forall₂ (fun x z => HasImage L₁ L₂ x (Sum.inr z)) l' ys →
        (∀ t ∈ T, PowerSeries.coeff K (strippedAll S (xs.map Sum.inl) w t.1 (ys ++ t.2)) = 0) →
          PowerSeries.coeff K (mul (exp (-Q)) (pairSum L₁ L₂ w) (l ++ (l' ++ u))) = 0 := by
    intro u hu T K hT l l' xs ys hl hmap h' hw
    rw [mul_exp_neg_pairSum_append L₁ L₂ hS side l (fun x hx => (hside x (hl x hx)).1), hmap,
      exp_mul_eq_right (twist_eq_self_of_hasDegree hQn) fun k hk => ?_]
    · exact coeff_pairSum_append_eq_zero L₁ L₂ hT h' hw
    · have hl' : ∀ x ∈ l', L₁.apply x = [] := by
        clear hw hk
        induction h' with
        | nil => simp
        | cons hx _ ih => exact List.forall_mem_cons.2 ⟨hx.1, ih⟩
      have hk' : ∀ x ∈ k, ∀ y ∈ L₁.apply x, ¬ p₁ y := fun x hx y hy =>
        (List.mem_append.1 (hk x hx)).elim
          (fun h => by rw [hl' x h] at hy; exact absurd hy List.not_mem_nil)
          fun h => h₁ x (hu x h) y hy
      rw [Pi.neg_apply, neg_eq_zero]
      by_cases h2 : k.length = 2
      · obtain ⟨x, x', rfl⟩ := List.length_eq_two.1 h2
        exact hQ0 (hk' x (by simp)) (Or.inl (hk' x' (by simp)))
      · exact hlen k h2
  refine ⟨pairSum_mem hbi, hlen, hQd, fun x x' => ?_, fun x x' hx => ?_,
    mul (exp (-Q)) (pairSum L₁ L₂ w), hR, fun K l => ?_, fun l hl hlp => ?_, ?_⟩
  · rw [hQ]
    refine add_mem (list_sum_mem fun r hr => ?_) (list_sum_mem fun r hr => ?_) <;>
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr <;>
      refine list_sum_mem fun r hr => ?_ <;> obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
    · exact hreal y z
    · rw [koszulSign_mul_eq_smul]
      exact Submodule.smul_mem _ _ (hreal z y)
  · exact hQ0 (h₁ x hx) (Or.inr (h₂ x hx))
  · classical
    obtain ⟨T, hT, hT'⟩ := exists_divisions L₁ L₂ h₁ h₂ (l.filter (¬ p ·))
      fun x hx => by simpa using (List.mem_filter.1 hx).2
    choose N hN using fun t : { t // t ∈ T } => hlong t.1.1 t.1.2 (hT _ t.2).1 (hT _ t.2).2 K
    refine ⟨(T.attach.map N).sum, fun res hres hlen => ?_⟩
    obtain ⟨m, m', xs, ys, hp, hm, hmap, hxs, hys, h'⟩ := exists_sorted hside
      (res ++ l.filter (p ·)) (List.forall_mem_append.2
        ⟨hres, fun x hx => by simpa using (List.mem_filter.1 hx).2⟩)
    have hperm : (m ++ (m' ++ l.filter (¬ p ·))).Perm (res ++ l) := by
      rw [← List.append_assoc]
      refine (hp.symm.append_right _).trans ?_
      rw [List.append_assoc]
      refine List.Perm.append_left res ?_
      simpa using List.filter_append_perm (p ·) l
    refine coeff_eq_zero_of_perm hR hperm [] (key _ (fun x hx => by
      simpa using (List.mem_filter.1 hx).2) T K (fun w => hT' w K) m m' xs ys hm hmap h' fun t ht =>
        hN ⟨t, ht⟩ xs ys hxs hys (lt_of_le_of_lt (List.le_sum_of_mem
          (List.mem_map_of_mem (List.mem_attach _ ⟨t, ht⟩))) (hlen.trans_le ?_)))
    have e₁ := congrArg List.length hmap
    have e₂ := hp.length_eq
    simp only [List.length_map, List.length_append, h'.length_eq] at e₁ e₂
    omega
  · obtain ⟨m, m', xs, ys, hp, hm, hmap, hxs, hys, h'⟩ := exists_sorted hside l hlp
    refine coeff_eq_zero_of_perm hR (l := m ++ (m' ++ [])) (by simpa using hp.symm) []
      (key [] (by simp) [([], [])] 0 (fun w h => by simpa [pairSum_nil] using h) m m' xs ys hm hmap
        h' fun t ht => ?_)
    obtain rfl := List.mem_singleton.1 ht
    rw [List.append_nil]
    refine hzero xs ys hxs hys fun h => hl (List.length_eq_zero_iff.1 ?_)
    have e₁ := congrArg List.length hmap
    have e₂ := hp.length_eq
    simp only [List.length_map, List.length_append, h'.length_eq, h.1, h.2,
      List.length_nil] at e₁ e₂
    omega
  · rw [← mul_assoc', ← exp_add (twist_eq_self_of_hasDegree hQd) (twist_eq_self_of_hasDegree hQn),
      add_neg_cancel, exp_zero', one_mul']

end General

section Seam

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι ρ₁ ρ₂ : Type}
  {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- The part of a variable on the first piece is a residual coordinate when the variable is one. -/
theorem isLeft_of_mem_variableOnFirst
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {y : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    (hy : y ∈ (variableOnFirst G deg₂ deg₁ ι).apply x) : Sum.isLeft y.1 = Sum.isLeft x.1 := by
  obtain ⟨⟨a, i, r | r⟩ | ⟨_ | _, I, q⟩, v⟩ := x
  · rw [List.mem_singleton.1 hy]
    rfl
  · exact absurd hy List.not_mem_nil
  all_goals
    rw [List.mem_singleton.1 hy]
    rfl

/-- The part on the second piece. -/
theorem isLeft_of_mem_variableOnSecond
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {y : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (hy : y ∈ (variableOnSecond G deg₂ deg₁ ι).apply x) : Sum.isLeft y.1 = Sum.isLeft x.1 := by
  obtain ⟨⟨a, i, r | r⟩ | ⟨_ | _, I, q⟩, v⟩ := x
  · exact absurd hy List.not_mem_nil
  all_goals
    rw [List.mem_singleton.1 hy]
    rfl

/-- The piece and the coordinate of a residual coordinate of both pieces. -/
def outerSide (x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) :
    (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point ⊕
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point :=
  match x with
  | ⟨Sum.inl (a, i, Sum.inl r), v⟩ => Sum.inl ⟨Sum.inl (a, i, r), v⟩
  | ⟨Sum.inl (a, i, Sum.inr r), v⟩ => Sum.inr ⟨Sum.inl (a, i, r), v⟩
  | ⟨Sum.inr (inA, I, q), _⟩ => Sum.inl ⟨Sum.inr (inA, I, q),
      (0 : sideForms n M₂.N (bif inA then M₂.aPart else M₂.aPartᶜ) q)⟩

/-- **The exponent of a pairing along a seam.**  Let a function of variables on the two pieces, with
the pairs of a real form between residual coordinates cancelled, have no residual coordinates at
order zero and few at every order.  Then the quadratic function of the form is the exponent of its
sum over the divisions of the variables. -/
theorem hasExponent_of_stripped
    {S : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hdeg : ∀ y z, S y z ≠ 0 → (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).degree y.1 +
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).degree z.1 = 0)
    (hbi : IsBiformal (pairEntries S)) (hreal : ∀ y z, S y z ∈ LinearMap.range actionCoeff)
    (hres : ∀ y z, S y z ≠ 0 → y.1.isLeft ∧ z.1.isLeft)
    {w : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing} (hw : IsBiformal w)
    (hlong : ∀ a c, (∀ y ∈ a, ¬ y.1.isLeft) → (∀ z ∈ c, ¬ z.1.isLeft) → ∀ K, ∃ N,
      ∀ (xs : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
        (ys : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point), (∀ y ∈ xs, y.1.isLeft) →
          (∀ z ∈ ys, z.1.isLeft) → N < xs.length + ys.length →
            PowerSeries.coeff K (strippedAll S (xs.map Sum.inl) w a (ys ++ c)) = 0)
    (hzero : ∀ (xs : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
      (ys : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point), (∀ y ∈ xs, y.1.isLeft) →
        (∀ z ∈ ys, z.1.isLeft) → ¬ (xs = [] ∧ ys = []) →
          PowerSeries.coeff 0 (strippedAll S (xs.map Sum.inl) w [] ys) = 0) :
    HasExponent (fun x => Sum.isLeft x.1)
      (pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) (pairEntries S))
      (pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) w) := by
  refine hasExponent_pairSum (side := outerSide) _ _ (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) hdeg hbi hreal hres hw hlong hzero
  · obtain ⟨⟨a, i, r | r⟩ | _, v⟩ := x
    · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · cases hx
  · exact fun y hy => isLeft_of_mem_variableOnFirst hy ▸ hx
  · exact fun y hy => isLeft_of_mem_variableOnSecond hy ▸ hx

end Seam

end FieldTheoryResults.BVBFV
