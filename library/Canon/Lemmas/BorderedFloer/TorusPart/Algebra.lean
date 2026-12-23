/-
The part with one strand of the algebra of the torus circle.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.BorderedFloer.TorusAlgebra
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# The torus algebra in the algebra of the torus circle

The coefficients of an element of the strands algebra at the diagrams with one strand are a
matrix, and products of elements go to products of matrices.  For the reversed pointed matched
circle of the torus this is a map onto the torus algebra, which forgets the summands with no
strand and with two strands.

## Main definitions

* `BorderedFloer.TorusPart.oneStrand`: the diagram with one strand.
* `BorderedFloer.TorusPart.algebraPart`: the map to the torus algebra.

## Main results

* `BorderedFloer.TorusPart.algebraPart_idempotent`: the idempotents.
* `BorderedFloer.TorusPart.algebraPart_differential`: boundaries go to zero.
-/

open Finset

namespace BorderedFloer.TorusPart

open Strand MatchedAlgebra AnalyticDiagramTest

variable {n : ℕ}

/-- The diagram with one strand from `i` to `j`, empty if it would go down. -/
def oneStrand (i j : Fin n) : Strand n :=
  ⟨fun m => if m = i ∧ i ≤ j then some j else none, by grind, by grind⟩

theorem oneStrand_apply (i j m : Fin n) :
    (oneStrand i j).1 m = if m = i ∧ i ≤ j then some j else none :=
  rfl

/-- It starts at `i`. -/
theorem source_oneStrand {i j : Fin n} (h : i ≤ j) : (oneStrand i j).source = {i} := by
  ext m
  simp [mem_source, oneStrand_apply, h]

/-- It ends at `j`. -/
theorem target_oneStrand {i j : Fin n} (h : i ≤ j) : (oneStrand i j).target = {j} := by
  ext m
  simp [mem_target, oneStrand_apply, h, eq_comm]

/-- It has no inversion. -/
theorem inversions_oneStrand (i j : Fin n) : inversions (oneStrand i j).value = ∅ := by
  have key : ∀ m, 0 < (oneStrand i j).value m → m = i := fun m hm => by
    by_contra h
    simp [value, oneStrand_apply, h] at hm
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨h₁, h₂, h₃⟩ := mem_inversions.1 hp
  exact h₁.ne ((key _ (h₂.trans h₃)).trans (key _ h₂).symm)

/-- The composite of two diagrams with one strand. -/
theorem comp_oneStrand {i m j : Fin n} (h : i ≤ m) (h' : m ≤ j) :
    (oneStrand i m).comp (oneStrand m j) = oneStrand i j := by
  ext l : 1
  by_cases hl : l = i <;> simp [comp_apply, oneStrand_apply, hl, h, h', h.trans h']

/-- A factor of a diagram with one strand has one strand. -/
theorem eq_oneStrand_of_comp {f g : Strand n} {i j : Fin n} (hij : i ≤ j) (h : f.target = g.source)
    (hfg : f.comp g = oneStrand i j) :
    ∃ m, i ≤ m ∧ m ≤ j ∧ f = oneStrand i m ∧ g = oneStrand m j := by
  have hc : ∀ l, (f.1 l).bind g.1 = if l = i ∧ i ≤ j then some j else none := fun l => by
    rw [← comp_apply, hfg, oneStrand_apply]
  obtain ⟨m, hm, hj⟩ := Option.bind_eq_some_iff.1 ((hc i).trans (if_pos ⟨rfl, hij⟩))
  have hf : ∀ l r, f.1 l = some r → l = i := fun l r hl => by
    by_contra hne
    obtain ⟨s, hs⟩ := mem_source.1 (h ▸ mem_target.2 ⟨l, hl⟩ : r ∈ g.source)
    have := hc l
    rw [hl, Option.bind_some, hs, if_neg fun e => hne e.1] at this
    exact absurd this (by simp)
  refine ⟨m, f.le hm, g.le hj, Strand.ext fun l => ?_, Strand.ext fun l => ?_⟩
  · rw [oneStrand_apply]
    split_ifs with e
    · rw [e.1, hm]
    · rcases hl : f.1 l with _ | r
      · rfl
      · exact absurd ⟨hf l r hl, f.le hm⟩ e
  · rw [oneStrand_apply]
    split_ifs with e
    · rw [e.1, hj]
    · rcases hl : g.1 l with _ | r
      · rfl
      · obtain ⟨s, hs⟩ := mem_target.1 (h.symm ▸ mem_source.2 ⟨r, hl⟩ : l ∈ f.target)
        obtain rfl := hf s l hs
        exact absurd ⟨Option.some.inj (hs.symm.trans hm), g.le hj⟩ e

/-- The coefficients at the diagrams with one strand. -/
def coefficients (a : StrandsAlgebra n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i ≤ j then a (oneStrand i j) else 0

/-- **Products go to products of matrices.** -/
theorem coefficients_mul (a b : StrandsAlgebra n) :
    coefficients (a * b) = coefficients a * coefficients b := by
  ext i j
  rw [Matrix.mul_apply]
  have hR : ∑ m, coefficients a i m * coefficients b m j =
      ∑ m ∈ univ.filter (fun m => i ≤ m ∧ m ≤ j), a (oneStrand i m) * b (oneStrand m j) := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : i ≤ m <;> by_cases h' : m ≤ j <;> simp [coefficients, h, h']
  rw [hR, coefficients]
  split_ifs with hij
  swap
  · exact (sum_eq_zero fun m hm => absurd ((mem_filter.1 hm).2.1.trans (mem_filter.1 hm).2.2)
      hij).symm
  rw [StrandsAlgebra.mul_apply, ← Fintype.sum_prod_type', ← sum_filter]
  refine (sum_nbij (fun m => (oneStrand i m, oneStrand m j)) (fun m hm => ?_)
    (fun m hm m' hm' e => ?_) (fun p hp => ?_) fun _ _ => rfl).symm
  · obtain ⟨h, h'⟩ := (mem_filter.1 hm).2
    refine mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, comp_oneStrand h h'⟩
    · exact (target_oneStrand h).trans (source_oneStrand h').symm
    · simp [comp_oneStrand h h', inv, inversions_oneStrand]
  · have := congrFun (congrArg Subtype.val (congrArg Prod.fst e)) i
    simpa [oneStrand_apply, (mem_filter.1 hm).2.1, (mem_filter.1 hm').2.1] using this
  · obtain ⟨hc, he⟩ := (mem_filter.1 hp).2
    obtain ⟨m, h, h', e, e'⟩ := eq_oneStrand_of_comp hij hc.1 he
    exact ⟨m, mem_filter.2 ⟨mem_univ _, h, h'⟩, Prod.ext e.symm e'.symm⟩

/-- Boundaries have no coefficient at a diagram with one strand. -/
theorem coefficients_differential (a : StrandsAlgebra n) :
    coefficients (StrandsAlgebra.differential a) = 0 := by
  ext i j
  rw [coefficients, Matrix.zero_apply, ite_eq_right_iff]
  intro hij
  rw [StrandsAlgebra.differential_apply]
  refine sum_eq_zero fun f _ => sum_eq_zero fun σ hσ => if_neg fun h => ?_
  obtain ⟨h₁, h₂, h₃⟩ := mem_inversions.1 hσ
  have key : ∀ m, 0 < f.value m → Equiv.swap σ.1 σ.2 m = i := fun m hm => by
    have e := congrFun h.1 (Equiv.swap σ.1 σ.2 m)
    rw [Equiv.swap_apply_self, oneStrand_apply] at e
    by_contra hne
    rw [if_neg fun e => hne e.1] at e
    simp [value, e] at hm
  exact h₁.ne ((Equiv.swap σ.1 σ.2).injective ((key _ (h₂.trans h₃)).trans (key _ h₂).symm))

/-- A diagram with one strand is a section. -/
theorem isSection_oneStrand {k : ℕ} (Z : PointedMatchedCircle k) {i j : Fin (4 * k)} (h : i ≤ j) :
    Z.IsSection (oneStrand i j) := by
  simp [PointedMatchedCircle.IsSection, source_oneStrand h, target_oneStrand h]

/-- The moving strands of a diagram with one strand. -/
theorem moving_oneStrand {i j : Fin n} (h : i ≤ j) :
    (oneStrand i j).moving = if i = j then ∅ else {(i, j)} := by
  ext p
  rw [moving, mem_filter, oneStrand_apply]
  split_ifs with h₁ e e
  · simp [← e, h₁.1]
  · simp only [Option.some.injEq, mem_univ, true_and, mem_singleton, Prod.ext_iff]
    exact ⟨fun hp => ⟨h₁.1, hp.1.symm⟩, fun hp => ⟨hp.2.symm, fun he => e (hp.1.symm.trans
      (he.trans hp.2))⟩⟩
  · simp
  · simp only [false_and, and_false, mem_singleton, false_iff]
    rintro rfl
    exact h₁ ⟨rfl, h⟩

/-- The part with one strand of an element of the algebra of the reversed torus circle, in the
torus algebra. -/
noncomputable def algebraPart : MatchedAlgebra torusCircle.reverse →ₐ[ZMod 2] TorusAlgebra :=
  AlgHom.ofLinearMap
    { toFun := fun a => ⟨coefficients a.toStrands, fun i j hij => if_neg (not_le.2 hij),
        (a.isMatched.2 (oneStrand 0 0) 0 (isSection_oneStrand _ le_rfl) (by decide)).symm.trans
          (congrArg a.toStrands (by decide)),
        (a.isMatched.2 (oneStrand 1 1) 1 (isSection_oneStrand _ le_rfl) (by decide)).symm.trans
          (congrArg a.toStrands (by decide))⟩
      map_add' := fun a b => Subtype.ext <| Matrix.ext fun i j => by
        show (if i ≤ j then a.toStrands _ + b.toStrands _ else 0) =
          (if i ≤ j then a.toStrands _ else 0) + if i ≤ j then b.toStrands _ else 0
        split_ifs <;> simp
      map_smul' := fun c a => Subtype.ext <| Matrix.ext fun i j => by
        show (if i ≤ j then c * a.toStrands _ else 0) = c * if i ≤ j then a.toStrands _ else 0
        split_ifs <;> simp }
    (Subtype.ext <| Matrix.ext fun i j => by
      classical
      show (if i ≤ j then (1 : MatchedAlgebra torusCircle.reverse).toStrands _ else 0) =
        (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i j
      rw [Matrix.one_apply]
      by_cases h : i ≤ j
      · rw [if_pos h, MatchedAlgebra.one_apply, moving_oneStrand h]
        by_cases e : i = j <;> simp [e, isSection_oneStrand]
      · rw [if_neg h, if_neg fun e => h e.le])
    fun a b => Subtype.ext (coefficients_mul a.toStrands b.toStrands)

/-- Its entries. -/
theorem algebraPart_apply (a : MatchedAlgebra torusCircle.reverse) (i j : Fin 4) :
    (algebraPart a).1 i j = if i ≤ j then a.toStrands (oneStrand i j) else 0 :=
  rfl

/-- **Boundaries go to zero.** -/
theorem algebraPart_differential (a : MatchedAlgebra torusCircle.reverse) :
    algebraPart (differential a) = 0 :=
  Subtype.ext (coefficients_differential a.toStrands)

/-- The coefficient of an idempotent at a diagram with one strand. -/
theorem idempotent_oneStrand {k : ℕ} (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    {i j : Fin (4 * k)} (h : i ≤ j) : (idempotent Z s).toStrands (oneStrand i j) =
      if i = j ∧ {Z.matching i} = s then 1 else 0 := by
  classical
  rw [idempotent_apply, source_oneStrand h, image_singleton]
  refine if_congr ?_ rfl rfl
  rw [← moving_eq_empty, moving_oneStrand h]
  by_cases e : i = j <;> simp [e, isSection_oneStrand]

/-- The idempotents of one pair go to those of the torus algebra, all others to zero. -/
theorem algebraPart_idempotent (s : Finset (Fin (2 * 1))) :
    algebraPart (idempotent torusCircle.reverse s) =
      if s = {1} then TorusAlgebra.ι 0 else if s = {0} then TorusAlgebra.ι 1 else 0 := by
  have key : ∀ s : Finset (Fin 2), (Matrix.of fun i j : Fin 4 =>
      if i ≤ j then if i = j ∧ {torusCircle.reverse.matching i} = s then 1 else 0 else 0) =
        (if s = {1} then TorusAlgebra.ι 0 else if s = {0} then TorusAlgebra.ι 1 else 0 :
          TorusAlgebra).1 := by
    decide +kernel
  refine Subtype.ext (Eq.trans (Matrix.ext fun i j => ?_) (key s))
  rw [algebraPart_apply, Matrix.of_apply]
  split_ifs with h h'
  · rw [idempotent_oneStrand _ _ h, if_pos h']
  · rw [idempotent_oneStrand _ _ h, if_neg ‹_›]
  · rfl

/-- The labels of the regions at the boundary that a chord covers, numbered against the
orientation of the boundary from that of the base point. -/
def chordLabels (c : Fin (4 * 1) × Fin (4 * 1)) : Finset (ZMod 4) :=
  univ.filter fun l => (c.1 : ℕ) < 4 - l.val ∧ 4 - l.val ≤ c.2

/-- **A reversed chord goes to the Reeb element of its labels.** -/
theorem algebraPart_chordElement {c : Fin (4 * 1) × Fin (4 * 1)} (hc : c.1 < c.2) :
    algebraPart (chordElement torusCircle.reverse {(c.2.rev, c.1.rev)}) =
      TorusAlgebra.ρ (chordLabels c) := by
  classical
  have key : ∀ c : Fin 4 × Fin 4, c.1 < c.2 → (Matrix.of fun i j : Fin 4 =>
      if i ≤ j then if (i, j) = (c.2.rev, c.1.rev) then 1 else 0 else 0) =
        (TorusAlgebra.ρ (chordLabels c)).1 := by
    decide +kernel
  refine Subtype.ext (Eq.trans (Matrix.ext fun i j => ?_) (key c hc))
  have hne : c.2.rev ≠ c.1.rev := fun e => hc.ne' (Fin.rev_injective e)
  rw [algebraPart_apply, Matrix.of_apply]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  refine if_congr ?_ rfl rfl
  have hs : torusCircle.reverse.IsSection (oneStrand i j) := isSection_oneStrand (k := 1) _ h
  rw [moving_oneStrand h]
  split_ifs with e
  · subst e
    exact iff_of_false (fun h => singleton_ne_empty _ h.2.symm)
      fun h => hne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  · exact (and_iff_right hs).trans singleton_inj

end BorderedFloer.TorusPart
