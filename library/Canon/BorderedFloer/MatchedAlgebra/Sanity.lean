import Canon.BorderedFloer.BorderedAlgebra
import Canon.BorderedFloer.MatchedAlgebra
import Canon.BorderedFloer.StrandsAlgebra.Sanity
import Canon.BorderedFloer.TorusAlgebra
import Canon.Lemmas.BorderedFloer.ChordAlgebra.SingleChords
import Canon.Lemmas.BorderedFloer.CountModule.Constants
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Tests for the algebra of a pointed matched circle
-/

namespace BorderedFloer.MatchedAlgebraTest

open BorderedFloer Strand MatchedAlgebra Finset
open BorderedFloer.StrandsAlgebra (single chordSum)
open _root_.BorderedFloer.TorusAlgebra (e₀ e₁ r₁ r₂ r₃ r₁₂ r₂₃ r₁₂₃)

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A section has at most one point of each pair at either end. -/
theorem isSection_iff (Z : PointedMatchedCircle k) (f : Strand (4 * k)) :
    Z.IsSection f ↔
      (∀ a ∈ f.source, ∀ b ∈ f.source, Z.matching a = Z.matching b → a = b) ∧
        ∀ a ∈ f.target, ∀ b ∈ f.target, Z.matching a = Z.matching b → a = b :=
  Iff.rfl

local instance (Z : PointedMatchedCircle k) (f : Strand (4 * k)) : Decidable (Z.IsSection f) :=
  decidable_of_iff _ (isSection_iff Z f).symm

/-- The coefficients of `a(ρ)`. -/
theorem chordElement_apply (ρ : Finset (Fin (4 * k) × Fin (4 * k))) (f : Strand (4 * k)) :
    (chordElement Z ρ).toStrands f = if Z.IsSection f ∧ f.moving = ρ then 1 else 0 := by
  simp only [chordElement, toStrands, MatchedAlgebra.mk]
  congr

/-- The coefficients of `I(s)`. -/
theorem idempotent_coeff (s : Finset (Fin (2 * k))) (f : Strand (4 * k)) :
    (idempotent Z s).toStrands f =
      if Z.IsSection f ∧ f.IsHorizontal ∧ f.source.image Z.matching = s then 1 else 0 := by
  simp only [idempotent, toStrands, MatchedAlgebra.mk]
  congr

/-- The unit of `A(Z)` as a left factor keeps the terms with a section of initial points. -/
theorem horizontal_mul (Z : PointedMatchedCircle k) (a : StrandsAlgebra (4 * k))
    (h : Strand (4 * k)) :
    ((1 : MatchedAlgebra Z).toStrands * a) h =
      if ∀ x ∈ h.source, ∀ y ∈ h.source, Z.matching x = Z.matching y → x = y then a h else 0 := by
  have key : ∀ f g : Strand (4 * k),
      (if Composable f g ∧ f.comp g = h then (1 : MatchedAlgebra Z).toStrands f * a g else 0) =
        if ∀ x ∈ h.source, ∀ y ∈ h.source, Z.matching x = Z.matching y → x = y then
          (if Composable f g ∧ f.comp g = h then (1 : StrandsAlgebra _) f * a g else 0)
        else 0 := fun f g => by
    rw [show (1 : MatchedAlgebra Z).toStrands f = _ from chordElement_apply ∅ f,
      StrandsAlgebra.one_apply]
    simp only [moving_eq_empty, isSection_iff]
    by_cases hc : Composable f g ∧ f.comp g = h
    · rw [if_pos hc, if_pos hc]
      obtain ⟨hc, rfl⟩ := hc
      by_cases hf : f.IsHorizontal
      · have e : f.target = f.source := by
          rw [hf.eq_idStrand]; simp [target_idStrand]
        simp [(target_comp hc.1).2, e, hf]
      · simp [hf]
    · simp [hc]
  rw [StrandsAlgebra.mul_apply]
  simp only [key]
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_ite_irrel _ _ _ _]
  rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, ← StrandsAlgebra.mul_apply, one_mul]

/-- The unit of `A(Z)` as a right factor keeps the terms with a section of final points. -/
theorem mul_horizontal (Z : PointedMatchedCircle k) (a : StrandsAlgebra (4 * k))
    (h : Strand (4 * k)) :
    (a * (1 : MatchedAlgebra Z).toStrands) h =
      if ∀ x ∈ h.target, ∀ y ∈ h.target, Z.matching x = Z.matching y → x = y then a h else 0 := by
  have key : ∀ f g : Strand (4 * k),
      (if Composable f g ∧ f.comp g = h then a f * (1 : MatchedAlgebra Z).toStrands g else 0) =
        if ∀ x ∈ h.target, ∀ y ∈ h.target, Z.matching x = Z.matching y → x = y then
          (if Composable f g ∧ f.comp g = h then a f * (1 : StrandsAlgebra _) g else 0)
        else 0 := fun f g => by
    rw [show (1 : MatchedAlgebra Z).toStrands g = _ from chordElement_apply ∅ g,
      StrandsAlgebra.one_apply]
    simp only [moving_eq_empty, isSection_iff]
    by_cases hc : Composable f g ∧ f.comp g = h
    · rw [if_pos hc, if_pos hc]
      obtain ⟨hc, rfl⟩ := hc
      by_cases hg : g.IsHorizontal
      · have e : g.target = g.source := by
          rw [hg.eq_idStrand]; simp [target_idStrand]
        simp [(target_comp hc.1).1, e, hg]
      · simp [hg]
    · simp [hc]
  rw [StrandsAlgebra.mul_apply]
  simp only [key]
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_ite_irrel _ _ _ _]
  rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, ← StrandsAlgebra.mul_apply, mul_one]

/-- The source's definition: `a(ρ)` is `a₀(ρ)` multiplied by the maximal idempotent on both
sides. -/
theorem chordElement_eq_sandwich (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (chordElement Z ρ).toStrands =
      (1 : MatchedAlgebra Z).toStrands * chordSum ρ * (1 : MatchedAlgebra Z).toStrands := by
  ext f
  rw [mul_horizontal, horizontal_mul, chordElement_apply]
  simp only [isSection_iff, chordSum]
  split_ifs <;> grind

/-- A pair that does not go up is no chord, and a set with such a pair gives zero. -/
theorem chordElement_eq_zero {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {i j : Fin (4 * k)}
    (h : (i, j) ∈ ρ) (hij : j ≤ i) : chordElement Z ρ = 0 := by
  refine toStrands_injective (StrandsAlgebra.ext fun f => ?_)
  rw [chordElement_apply, if_neg]
  · rfl
  · rintro ⟨-, rfl⟩
    obtain ⟨hf, hne⟩ := (Finset.mem_filter.1 h).2
    exact hne (le_antisymm (f.le hf) hij)

/-- The elements `I(s) a(ρ)` span: every element is the combination given by its coefficients. -/
theorem spanning (a : MatchedAlgebra Z) (h : Strand (4 * k)) :
    a.toStrands h = ∑ s, ∑ ρ, a.coeffAt s ρ *
      (idempotent Z s * chordElement Z ρ).toStrands h := by
  simp only [idempotent_mul_apply, chordElement_apply]
  rw [Finset.sum_eq_single (h.source.image Z.matching), Finset.sum_eq_single h.moving]
  · by_cases hh : Z.IsSection h
    · simp [hh, coeffAt_eq a hh]
    · simpa [hh] using of_not_not fun e => hh ((isMatched a).1 h e)
  · intro ρ _ hρ
    simp [Ne.symm hρ]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- A coefficient is read at any section with those moving strands and initial pairs. -/
theorem coefficient_reading (a : MatchedAlgebra Z) (f : Strand (4 * k)) (hf : Z.IsSection f) :
    a.coeffAt (f.source.image Z.matching) f.moving = a.toStrands f :=
  coeffAt_eq a hf

/-- The sections over a set `s` of pairs: the sets of points that the matching maps bijectively
to `s`. -/
def sectionsOver (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    Finset (Finset (Fin (4 * k))) :=
  univ.filter fun S => S.image Z.matching = s ∧ S.card = s.card

theorem mem_sectionsOver {s : Finset (Fin (2 * k))} {S : Finset (Fin (4 * k))} :
    S ∈ sectionsOver Z s ↔ Set.BijOn Z.matching S s := by
  rw [sectionsOver, mem_filter, ← Finset.coe_inj, Finset.coe_image]
  constructor
  · rintro ⟨-, h, hc⟩
    refine ⟨fun x hx => h ▸ Set.mem_image_of_mem _ hx, ?_, h.ge⟩
    rw [← Finset.card_image_iff, hc]
    exact congrArg Finset.card (Finset.coe_injective (by rw [Finset.coe_image, h]))
  · intro h
    refine ⟨mem_univ _, h.image_eq, ?_⟩
    rw [← Finset.card_image_of_injOn h.injOn]
    exact congrArg Finset.card (Finset.coe_injective (by rw [Finset.coe_image, h.image_eq]))

/-- A set of pairs has as many sections as there are ways to pick one point of each pair. -/
theorem card_sectionsOver (s : Finset (Fin (2 * k))) : (sectionsOver Z s).card = 2 ^ s.card := by
  have hpi : (s.pi fun i => univ.filter fun p => Z.matching p = i).card = 2 ^ s.card := by
    rw [Finset.card_pi, Finset.prod_congr rfl fun i _ => Z.card_fiber i, Finset.prod_const]
  rw [← hpi]
  refine (Finset.card_bij (fun c _ => s.attach.image fun i => c i.1 i.2) ?_ ?_ ?_).symm
  · intro c hc
    rw [Finset.mem_pi] at hc
    have hm : ∀ i : s, Z.matching (c i.1 i.2) = i.1 := fun i => (mem_filter.1 (hc i.1 i.2)).2
    rw [mem_sectionsOver]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [hm i]
      exact i.2
    · intro x hx y hy e
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      rw [hm i, hm j] at e
      rw [Subtype.ext e]
    · intro i hi
      exact ⟨c i hi, Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩),
        hm ⟨i, hi⟩⟩
  · intro c hc c' hc' e
    rw [Finset.mem_pi] at hc hc'
    funext i hi
    have h : c i hi ∈ s.attach.image fun i => c' i.1 i.2 :=
      e ▸ Finset.mem_image.2 ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    have h1 := (mem_filter.1 (hc i hi)).2
    have h2 := (mem_filter.1 (hc' j.1 j.2)).2
    rw [← hj, h2] at h1
    obtain ⟨j, hj'⟩ := j
    subst h1
    exact hj.symm
  · intro S hS
    rw [mem_sectionsOver] at hS
    have hs : ∀ i : s, ∃ p ∈ S, Z.matching p = i.1 := fun i => hS.surjOn i.2
    choose g hg hgm using hs
    refine ⟨fun i hi => g ⟨i, hi⟩, ?_, ?_⟩
    · rw [Finset.mem_pi]
      exact fun i hi => mem_filter.2 ⟨mem_univ _, hgm ⟨i, hi⟩⟩
    · ext p
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hg _
      · intro hp
        have hi := hS.mapsTo hp
        exact ⟨Z.matching p, hi, hS.injOn (hg ⟨_, hi⟩) hp (hgm ⟨_, hi⟩)⟩

/-- The source's definition of `I(s)`: the sum of the idempotents of the sections over `s`, of
which there is one for each choice of a point in every pair of `s`. -/
theorem idempotent_eq_sum (s : Finset (Fin (2 * k))) :
    (idempotent Z s).toStrands = ∑ S ∈ sectionsOver Z s, single (idStrand S) ∧
      (sectionsOver Z s).card = 2 ^ s.card := by
  refine ⟨?_, card_sectionsOver s⟩
  ext f
  rw [StrandsAlgebraTest.sum_coeff, idempotent_coeff]
  by_cases hf : f.IsHorizontal
  · have e := hf.eq_idStrand
    have hsec : Z.IsSection f ↔ Set.InjOn Z.matching f.source := by
      rw [PointedMatchedCircle.IsSection, e, (target_idStrand _).1, (target_idStrand _).2.1, and_self]
    by_cases hs : f.source ∈ sectionsOver Z s
    · rw [Finset.sum_eq_single f.source]
      · have h := mem_sectionsOver.1 hs
        rw [if_pos ⟨hsec.2 h.injOn, hf, Finset.coe_injective (by rw [coe_image, h.image_eq])⟩]
        exact (if_pos e).symm
      · intro S _ hS
        exact if_neg fun h => hS (by rw [h, (target_idStrand S).2.1])
      · exact fun h => absurd hs h
    · rw [Finset.sum_eq_zero, if_neg]
      · rintro ⟨h1, -, rfl⟩
        refine hs (mem_sectionsOver.2 ?_)
        rw [coe_image]
        exact (hsec.1 h1).bijOn_image
      · intro S hS
        exact if_neg fun h => hs (by rw [h, (target_idStrand S).2.1]; exact hS)
  · rw [if_neg fun h => hf h.2.1]
    refine (Finset.sum_eq_zero fun S _ => if_neg fun h : f = idStrand S => hf ?_).symm
    exact h ▸ idStrand_isHorizontal S

/-- The `I(s)` are orthogonal idempotents with sum one, and none is zero. -/
theorem idempotents_orthogonal (Z : PointedMatchedCircle k) :
    (∀ s, idempotent Z s * idempotent Z s = idempotent Z s) ∧
      (∀ s t, s ≠ t → idempotent Z s * idempotent Z t = 0) ∧ ∑ s, idempotent Z s = 1 ∧
      ∀ s, idempotent Z s ≠ 0 := by
  refine ⟨fun s => by rw [idempotent_mul_idempotent, if_pos rfl],
    fun s t h => by rw [idempotent_mul_idempotent, if_neg h], sum_idempotent, fun s e => ?_⟩
  obtain ⟨f, hf, hm, hs⟩ := exists_horizontal_section (Z := Z) s
  have := idempotent_coeff (Z := Z) s f
  rw [e, if_pos ⟨hf, (moving_eq_empty f).1 hm, hs⟩] at this
  exact zero_ne_one this

/-- The elements of the strands algebra on horizontal diagrams are the subalgebra generated by the
idempotents `I(S)`. -/
theorem mem_adjoin_iff {n : ℕ} (a : StrandsAlgebra n) :
    a ∈ Algebra.adjoin (ZMod 2) (Set.range fun S : Finset (Fin n) => single (idStrand S)) ↔
      ∀ f, a f ≠ 0 → f.IsHorizontal := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨S, rfl⟩ := ha
      intro f hf
      have : f = idStrand S := by
        by_contra h
        exact hf (if_neg h)
      exact this ▸ idStrand_isHorizontal S
    | algebraMap c =>
      intro f hf
      by_contra h
      refine hf ?_
      rw [Algebra.algebraMap_eq_smul_one, StrandsAlgebra.smul_apply, StrandsAlgebra.one_apply,
        if_neg h, mul_zero]
    | add a b _ _ ha hb =>
      intro f hf
      by_cases h : a f = 0
      · exact hb f fun h' => hf (by rw [StrandsAlgebra.add_apply, h, h', add_zero])
      · exact ha f h
    | mul a b _ _ ha hb =>
      intro h hh
      rw [StrandsAlgebra.mul_apply] at hh
      obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
      obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hg
      obtain ⟨⟨-, rfl⟩, hne⟩ := hg
      intro i j hij
      rw [comp_apply, Option.bind_eq_some_iff] at hij
      obtain ⟨m, hm, hj⟩ := hij
      exact (ha f (left_ne_zero_of_mul hne) i m hm).trans (hb g (right_ne_zero_of_mul hne) m j hj)
  · intro h
    rw [(StrandsAlgebraTest.basis_strands a).1]
    refine Subalgebra.sum_mem _ fun f _ => ?_
    by_cases hf : a f = 0
    · rw [hf, zero_smul]
      exact Subalgebra.zero_mem _
    · rw [(h f hf).eq_idStrand]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self f.source)) _

/-- The algebra generated by the `I(s)` is the part of `A(Z)` on horizontal diagrams: it is the
intersection of `A(Z)` with the algebra generated by the `I(S)`. -/
theorem idempotents_inter (a : MatchedAlgebra Z) :
    a ∈ Algebra.adjoin (ZMod 2) (Set.range (idempotent Z)) ↔
      a.toStrands ∈ Algebra.adjoin (ZMod 2)
        (Set.range fun S : Finset (Fin (4 * k)) => single (idStrand S)) := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨s, rfl⟩ := ha
      rw [(idempotent_eq_sum s).1]
      exact Subalgebra.sum_mem _ fun S _ => Algebra.subset_adjoin (Set.mem_range_self S)
    | algebraMap c =>
      rw [mem_adjoin_iff]
      intro f hf
      by_contra h
      refine hf ?_
      rw [Algebra.algebraMap_eq_smul_one]
      change c * (1 : MatchedAlgebra Z).toStrands f = 0
      rw [show (1 : MatchedAlgebra Z).toStrands f = _ from chordElement_apply ∅ f,
        if_neg fun h' => h ((moving_eq_empty f).1 h'.2), mul_zero]
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  · rw [mem_adjoin_iff]
    intro h
    rw [eq_sum_coeffAt a]
    refine Subalgebra.sum_mem _ fun s _ => Subalgebra.sum_mem _ fun ρ _ => ?_
    by_cases hρ : ρ = ∅
    · subst hρ
      rw [show chordElement Z ∅ = 1 from rfl, mul_one]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self s)) _
    · have h0 : a.coeffAt s ρ = 0 := by
        rw [coeffAt]
        split_ifs with hs
        · by_contra h'
          exact hρ (hs.choose_spec.2.1.symm.trans ((moving_eq_empty _).2 (h _ h')))
        · rfl
      rw [h0, zero_smul]
      exact Subalgebra.zero_mem _

/-- How far the strands of a diagram go up, in total. -/
def rise {n : ℕ} (f : Strand n) : ℕ :=
  ∑ i, (f.1 i).elim 0 fun j => (j : ℕ) - i

theorem rise_comp {n : ℕ} {f g : Strand n} (h : f.target = g.source) :
    rise (f.comp g) = rise f + rise g := by
  have hg : rise g = ∑ i, (f.1 i).elim 0 fun m => (g.1 m).elim 0 fun j => (j : ℕ) - m := by
    have h1 : rise g = ∑ m ∈ g.source, (g.1 m).elim 0 fun j => (j : ℕ) - m := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
      rcases hgm : g.1 m with _ | j
      · rfl
      · exact absurd (mem_source.2 ⟨j, hgm⟩) hm
    have h2 : (∑ i, (f.1 i).elim 0 fun m => (g.1 m).elim 0 fun j => (j : ℕ) - m) =
        ∑ i ∈ f.source, (f.1 i).elim 0 fun m => (g.1 m).elim 0 fun j => (j : ℕ) - m := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
      rcases hgm : f.1 m with _ | j
      · rfl
      · exact absurd (mem_source.2 ⟨j, hgm⟩) hm
    rw [h1, h2, ← h]
    refine (Finset.sum_bij (fun i hi => (f.1 i).get (Finset.mem_filter.1 hi).2) (fun i hi => ?_)
      (fun i hi j hj e => ?_) (fun j hj => ?_) fun i hi => ?_).symm
    · exact mem_target.2 ⟨i, (Option.some_get _).symm⟩
    · exact f.inj (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some e.symm))
    · obtain ⟨i, hi⟩ := mem_target.1 hj
      exact ⟨i, mem_source.2 ⟨j, hi⟩, by simp [hi]⟩
    · obtain ⟨m, hm⟩ := mem_source.1 hi
      simp [hm]
  rw [hg, rise, rise, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply]
  rcases hf : f.1 i with _ | m
  · rfl
  · obtain ⟨j, hj⟩ := mem_source.1 (h ▸ mem_target.2 ⟨i, hf⟩)
    have h1 : (i : ℕ) ≤ m := f.le hf
    have h2 : (m : ℕ) ≤ j := g.le hj
    simp only [Option.bind_some, hj, Option.elim]
    omega

theorem rise_pos {n : ℕ} {f : Strand n} (h : ¬ f.IsHorizontal) : 0 < rise f := by
  simp only [IsHorizontal, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, ?_⟩
  have h1 : (i : ℕ) ≤ j := f.le hij
  have h2 : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
  rw [hij]
  simp only [Option.elim]
  omega

/-- An idempotent without horizontal diagrams is zero. -/
theorem eq_zero_of_no_horizontal {n : ℕ} {a : StrandsAlgebra n} (ha : a * a = a)
    (h0 : ∀ f, f.IsHorizontal → a f = 0) : a = 0 := by
  ext f
  induction hd : rise f using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    subst hd
    rw [← ha, StrandsAlgebra.mul_apply]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
    split_ifs with hc
    · by_cases hh : h.IsHorizontal
      · rw [h0 h hh, mul_zero]
      · have hlt : rise g < rise f := by
          rw [← hc.2, rise_comp hc.1.1]
          have := rise_pos hh
          omega
        rw [ih _ hlt g rfl, StrandsAlgebra.zero_apply, zero_mul]
    · rfl

/-- The idempotents `I(s)` are primitive in `A(Z)`. -/
theorem idempotent_primitive (s : Finset (Fin (2 * k))) (e : MatchedAlgebra Z) (he : e * e = e)
    (hl : idempotent Z s * e = e) (hr : e * idempotent Z s = e) :
    e = 0 ∨ e = idempotent Z s := by
  have key : ∀ a : MatchedAlgebra Z, a * a = a → idempotent Z s * a = a → a.coeffAt s ∅ = 0 →
      a = 0 := fun a ha hl h => by
    refine toStrands_injective (eq_zero_of_no_horizontal (congrArg toStrands ha) fun f hf => ?_)
    by_contra hne
    have hsec := (isMatched a).1 f hne
    have hs : f.source.image Z.matching = s := by
      by_contra h'
      refine hne ?_
      rw [← hl, idempotent_mul_apply, if_neg h']
    refine hne ?_
    rw [← coeffAt_eq a hsec, hs, (moving_eq_empty f).2 hf, h]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (e.coeffAt s ∅) with hc | hc
  · exact Or.inl (key e he hl hc)
  · right
    have hI := (idempotent_mul_idempotent (Z := Z) s s).trans (if_pos rfl)
    have h2 : ∀ a : MatchedAlgebra Z, a + a = 0 := fun a => by
      rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    have := key (idempotent Z s + e) (by
      rw [add_mul, mul_add, mul_add, hI, hl, hr, he, h2, add_zero]) (by rw [mul_add, hI, hl]) (by
      rw [coeffAt_add, hc]
      obtain ⟨f, hf, hm, hs⟩ := exists_horizontal_section (Z := Z) s
      rw [← hs, ← hm, coeffAt_eq _ hf, idempotent_coeff, if_pos ⟨hf, (moving_eq_empty f).1 hm, rfl⟩]
      rfl)
    rw [← sub_eq_zero, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left (h2 (idempotent Z s)),
      add_comm, this]

/-- The coefficient of an element of the strands algebra at a diagram. -/
def coeff {n : ℕ} (a : StrandsAlgebra n) (f : Strand n) : ZMod 2 :=
  a f

/-- The torus: the pairs alternate. -/
def torus : PointedMatchedCircle 1 where
  matching := ![0, 1, 0, 1]
  card_fiber := by decide
  connected p q := by
    have h : ∀ p q, ∃ j : Fin 4, (surgeryNext ![(0 : Fin 2), 1, 0, 1])^[(j : ℕ)] p = q := by decide
    obtain ⟨j, hj⟩ := h p q
    exact ⟨j, hj⟩

/-- The diagram of one strand from `i` to `j`. -/
def strand (i j : Fin 4) (h : i ≤ j := by decide) : Strand 4 :=
  ⟨fun m => if m = i then some j else none, by grind, by grind⟩

/-- The diagram of two strands from `i` to `j` and from `i'` to `j'`. -/
def pair (i j i' j' : Fin 4)
    (h : i ≤ j ∧ i' ≤ j' ∧ i ≠ i' ∧ j ≠ j' := by decide) : Strand 4 :=
  ⟨fun m => if m = i then some j else if m = i' then some j' else none, by grind, by grind⟩

/-- Two points of one pair do not make a section, and a strand within a pair does. -/
theorem sections :
    ¬ torus.IsSection (idStrand ({0, 2} : Finset (Fin 4))) ∧
      torus.IsSection (idStrand ({0, 1} : Finset (Fin 4))) ∧
      torus.IsSection (strand 0 2) ∧ torus.IsSection (idStrand ∅) := by
  decide

/-- One horizontal strand alone is no element of the algebra, nor are the horizontal strands at both
points of a pair, nor is a diagram with one point of each pair at its start and the two points of
one pair at its end. -/
theorem not_matched (a : MatchedAlgebra torus) :
    a.toStrands ≠ single (idStrand ({0} : Finset (Fin 4))) ∧
      a.toStrands ≠ single (idStrand ({0, 2} : Finset (Fin 4))) ∧
      a.toStrands ≠ single (pair 0 1 1 3) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> have h := e ▸ isMatched a
  · exact absurd (h.2 (idStrand {0}) 0 (by decide) (by decide)) (by decide)
  · exact absurd (h.1 (idStrand {0, 2}) (by decide)) (by decide)
  · exact absurd (h.1 (pair 0 1 1 3) (by decide)) (by decide)

/-- No idempotent of the torus vanishes. -/
theorem idempotent_ne_zero (s : Finset (Fin (2 * 1))) : idempotent torus s ≠ 0 := by
  have h : ∀ s : Finset (Fin (2 * 1)), ∃ f : Strand (4 * 1),
      torus.IsSection f ∧ f.IsHorizontal ∧ f.source.image torus.matching = s := by
    decide +kernel
  obtain ⟨f, hf⟩ := h s
  intro e
  have := idempotent_coeff (Z := torus) s f
  rw [e, if_pos hf] at this
  exact zero_ne_one this

/-- The image of an element of the torus algebra among combinations of one strand. -/
def fromTorus (a : TorusAlgebra) : StrandsAlgebra 4 :=
  (e₀ a) • (single (strand 0 0) + single (strand 2 2)) +
    (e₁ a) • (single (strand 1 1) + single (strand 3 3)) +
    (r₁ a) • single (strand 0 1) + (r₂ a) • single (strand 1 2) + (r₃ a) • single (strand 2 3) +
    (r₁₂ a) • single (strand 0 2) + (r₂₃ a) • single (strand 1 3) + (r₁₂₃ a) • single (strand 0 3)

/-- The idempotents of the torus algebra are those of one pair. -/
theorem fromTorus_idempotent :
    fromTorus (TorusAlgebra.ι 0) = (idempotent torus ({0} : Finset (Fin 2))).toStrands ∧
      fromTorus (TorusAlgebra.ι 1) = (idempotent torus ({1} : Finset (Fin 2))).toStrands := by
  constructor <;> ext f <;> rw [idempotent_coeff] <;> change coeff _ f = _ <;> revert f <;>
    decide +kernel

/-- The short Reeb elements are the elements of single chords. -/
theorem fromTorus_short :
    fromTorus (TorusAlgebra.ρ {1}) = (chordElement torus {((0 : Fin 4), 1)}).toStrands ∧
      fromTorus (TorusAlgebra.ρ {2}) = (chordElement torus {((1 : Fin 4), 2)}).toStrands ∧
      fromTorus (TorusAlgebra.ρ {3}) = (chordElement torus {((2 : Fin 4), 3)}).toStrands ∧
      fromTorus (TorusAlgebra.ρ {1, 2, 3}) =
        (chordElement torus {((0 : Fin 4), 3)}).toStrands := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext f <;> rw [chordElement_apply] <;> change coeff _ f = _ <;>
    revert f <;> decide +kernel

/-- A chord between the two points of a pair gives the long Reeb element once the idempotent of
one pair is applied, and also a term with two strands. -/
theorem fromTorus_long :
    fromTorus (TorusAlgebra.ρ {1, 2}) =
        (idempotent torus ({0} : Finset (Fin 2)) * chordElement torus {((0 : Fin 4), 2)}).toStrands ∧
      fromTorus (TorusAlgebra.ρ {2, 3}) =
        (idempotent torus ({1} : Finset (Fin 2)) * chordElement torus {((1 : Fin 4), 3)}).toStrands ∧
      fromTorus (TorusAlgebra.ρ {1, 2}) ≠ (chordElement torus {((0 : Fin 4), 2)}).toStrands := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · ext f; rw [idempotent_mul_apply, chordElement_apply]; change coeff _ f = _
    revert f; decide +kernel
  · ext f; rw [idempotent_mul_apply, chordElement_apply]; change coeff _ f = _
    revert f; decide +kernel
  · have := congrArg (fun a : StrandsAlgebra 4 =>
      coeff a ⟨![some 2, some 1, none, none], by decide⟩) e
    have h := this.trans (chordElement_apply (Z := torus) {((0 : Fin 4), 2)} _)
    exact absurd h (by decide +kernel)

/-- Products of one strand diagrams. -/
theorem strand_mul : ∀ (i j k l : Fin 4) (h : i ≤ j) (h' : k ≤ l),
    single (strand i j h) * single (strand k l h') =
      if e : j = k then single (strand i l (h.trans (e.le.trans h'))) else 0 := by
  intro i j k l h h'
  rw [StrandsAlgebraTest.single_mul_single]
  split_ifs with hc e e
  · revert i j k l
    intro i j k l h h' _ e
    subst e
    exact congrArg single (Strand.ext fun m => by
      simp only [Strand.comp, strand]; split_ifs <;> simp)
  · exact absurd hc (by revert i j k l; decide +kernel)
  · exact absurd hc (by revert i j k l; decide +kernel)
  · rfl

/-- The torus algebra multiplies as the summand of one strand. -/
theorem fromTorus_mul (a b : TorusAlgebra) : fromTorus (a * b) = fromTorus a * fromTorus b := by
  rw [fromTorus, fromTorus, fromTorus, TorusAlgebra.mul_def]
  simp only [TorusAlgebra.e₀_ofCoeffs, TorusAlgebra.e₁_ofCoeffs, TorusAlgebra.r₁_ofCoeffs,
    TorusAlgebra.r₂_ofCoeffs, TorusAlgebra.r₃_ofCoeffs, TorusAlgebra.r₁₂_ofCoeffs,
    TorusAlgebra.r₂₃_ofCoeffs, TorusAlgebra.r₁₂₃_ofCoeffs,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, strand_mul, smul_add]
  simp (decide := true) only [↓reduceDIte, smul_zero, add_zero, zero_add, add_smul]
  simp only [mul_comm (e₀ b), mul_comm (e₁ b), mul_comm (r₁ b), mul_comm (r₂ b), mul_comm (r₃ b),
    mul_comm (r₁₂ b), mul_comm (r₂₃ b), mul_comm (r₁₂₃ b)]
  generalize single (strand 0 0 _) = x00
  generalize single (strand 2 2 _) = x22
  generalize single (strand 1 1 _) = x11
  generalize single (strand 3 3 _) = x33
  generalize single (strand 0 1 _) = x01
  generalize single (strand 1 2 _) = x12
  generalize single (strand 2 3 _) = x23
  generalize single (strand 0 2 _) = x02
  generalize single (strand 1 3 _) = x13
  generalize single (strand 0 3 _) = x03
  abel

/-- The torus algebra embeds. -/
theorem fromTorus_injective : Function.Injective fromTorus := by
  have key : ∀ a : TorusAlgebra,
      (e₀ a) = coeff (fromTorus a) (strand 0 0) ∧ e₁ a = coeff (fromTorus a) (strand 1 1) ∧
        (r₁ a) = coeff (fromTorus a) (strand 0 1) ∧ r₂ a = coeff (fromTorus a) (strand 1 2) ∧
        (r₃ a) = coeff (fromTorus a) (strand 2 3) ∧ r₁₂ a = coeff (fromTorus a) (strand 0 2) ∧
        (r₂₃ a) = coeff (fromTorus a) (strand 1 3) ∧ r₁₂₃ a = coeff (fromTorus a) (strand 0 3) := by
    intro a
    rw [← TorusAlgebra.ofCoeffs_coeff a]
    simp only [TorusAlgebra.e₀_ofCoeffs, TorusAlgebra.e₁_ofCoeffs, TorusAlgebra.r₁_ofCoeffs,
    TorusAlgebra.r₂_ofCoeffs, TorusAlgebra.r₃_ofCoeffs, TorusAlgebra.r₁₂_ofCoeffs,
    TorusAlgebra.r₂₃_ofCoeffs, TorusAlgebra.r₁₂₃_ofCoeffs]
    generalize (e₀ a) = a₀, e₁ a = a₁, r₁ a = b₁, r₂ a = b₂, r₃ a = b₃, r₁₂ a = b₁₂, r₂₃ a = b₂₃,
      (r₁₂₃ a) = b₁₂₃
    revert a₀ a₁ b₁ b₂ b₃ b₁₂ b₂₃ b₁₂₃
    decide +kernel
  intro a b h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := key a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := key b
  rw [h] at a0 a1 a2 a3 a4 a5 a6 a7
  exact TorusAlgebra.ext (a0.trans b0.symm) (a1.trans b1.symm) (a2.trans b2.symm)
    (a3.trans b3.symm) (a4.trans b4.symm) (a5.trans b5.symm) (a6.trans b6.symm) (a7.trans b7.symm)

/-- With two strands the differential is not zero: the crossing of a chord and a horizontal
strand is smoothed. -/
theorem differential_two_strands :
    (differential (chordElement torus {((0 : Fin 4), 2)})).toStrands
        ⟨![some 1, some 2, none, none], by decide⟩ = 1 := by
  change StrandsAlgebra.differential (chordElement torus {((0 : Fin 4), 2)}).toStrands _ = 1
  refine (StrandsAlgebra.differential_apply _ _).trans ?_
  simp only [chordElement_apply]
  decide +kernel

/-- Chords of length one are cycles. -/
theorem differential_short :
    differential (chordElement torus {((0 : Fin 4), 1)}) = 0 := by
  apply toStrands_injective
  ext h
  change StrandsAlgebra.differential (chordElement torus {((0 : Fin 4), 1)}).toStrands h = 0
  rw [StrandsAlgebra.differential_apply]
  simp only [chordElement_apply]
  revert h
  decide +kernel

/-- The differential squares to zero and is a derivation. -/
theorem differential_laws (a b : MatchedAlgebra Z) :
    differential (differential a) = 0 ∧
      differential (a * b) = differential a * b + a * differential b :=
  ⟨differential_differential a, differential_mul a b⟩

/-- The differential cuts a chord at each point inside it. -/
theorem differential_one_chord (σ : Fin (4 * k) × Fin (4 * k)) (hσ : σ.1 < σ.2) :
    differential (chordElement Z {σ}) =
      ∑ p ∈ univ.filter (fun p => σ.1 < p ∧ p < σ.2), chordElement Z {(σ.1, p), (p, σ.2)} :=
  differential_chordElement σ hσ

/-- The crossing of two nested chords is undone: they become interleaved. -/
theorem differential_nested :
    differential (chordElement torus {((0 : Fin 4), 3), (1, 2)}) =
      chordElement torus {((0 : Fin 4), 2), (1, 3)} := by
  apply toStrands_injective
  ext h
  change StrandsAlgebra.differential (chordElement torus {((0 : Fin 4), 3), (1, 2)}).toStrands h = _
  rw [StrandsAlgebra.differential_apply]
  simp only [chordElement_apply]
  revert h
  decide +kernel

/-- The surface of genus two whose handles are attached one after the other. -/
def genusTwo : PointedMatchedCircle 2 where
  matching := ![0, 1, 0, 1, 2, 3, 2, 3]
  card_fiber := by decide
  connected p q := by
    have h : ∀ p q, ∃ j : Fin 8,
      (surgeryNext ![(0 : Fin 4), 1, 0, 1, 2, 3, 2, 3])^[(j : ℕ)] p = q := by decide
    obtain ⟨j, hj⟩ := h p q
    exact ⟨j, hj⟩

/-- A diagram with one moving strand, from the third point to the last, and a horizontal one. -/
def longStrand (p : Fin 8) (h : p ≠ 2 ∧ p ≠ 7 := by decide) : Strand (4 * 2) :=
  ⟨fun m => if m = 2 then some 7 else if m = p then some p else none, by grind, by grind⟩

/-- The source's element of the algebra of a surface of genus two: the horizontal strand is at
either point of its pair. -/
theorem genusTwo_example :
    (idempotent genusTwo ({0, 2} : Finset (Fin 4)) *
        chordElement genusTwo {((2 : Fin 8), 7)}).toStrands =
      single (longStrand 4) + single (longStrand 6) := by
  have hS : ∀ S : Finset (Fin 8), S.image genusTwo.matching = {0, 2} →
      (∀ a ∈ S, ∀ b ∈ S, genusTwo.matching a = genusTwo.matching b → a = b) → 2 ∈ S →
        S = {2, 4} ∨ S = {2, 6} := by
    decide +kernel
  ext f
  rw [idempotent_mul_apply, chordElement_apply]
  change _ = (if f = longStrand 4 then (1 : ZMod 2) else 0) + if f = longStrand 6 then 1 else 0
  have h4 : longStrand 4 ≠ longStrand 6 := by decide
  by_cases hf : f = longStrand 4
  · subst hf
    rw [if_pos (by decide), if_pos (by decide), if_pos rfl, if_neg h4]
    rfl
  by_cases hf' : f = longStrand 6
  · subst hf'
    rw [if_pos (by decide), if_pos (by decide), if_neg h4.symm, if_pos rfl]
    rfl
  rw [if_neg hf, if_neg hf', add_zero]
  split_ifs with h1 h2
  · exfalso
    have h2m : (2 : Fin 8) ∈ f.source := by
      have : ((2 : Fin 8), (7 : Fin 8)) ∈ f.moving := h2.2 ▸ Finset.mem_singleton_self _
      exact mem_source.2 ⟨7, (Finset.mem_filter.1 this).2.1⟩
    rcases hS f.source h1 (fun a ha b hb => h2.1.1 ha hb) h2m with e | e
    · exact hf (ext_of_source_moving (e.trans (by decide)) (h2.2.trans (by decide)))
    · exact hf' (ext_of_source_moving (e.trans (by decide)) (h2.2.trans (by decide)))
  · rfl
  · rfl

/-- The element with two strands of which one is the chord `ρ`. -/
noncomputable def twoStrands (ρ : Fin 4 × Fin 4) : MatchedAlgebra torus :=
  idempotent torus ({0, 1} : Finset (Fin 2)) * chordElement torus {ρ}

theorem twoStrands_02 : (twoStrands (0, 2)).toStrands =
    single (pair 0 2 1 1) + single (pair 0 2 3 3) := by
  ext f
  rw [twoStrands, idempotent_mul_apply, chordElement_apply]
  change _ = coeff _ f
  revert f
  decide +kernel

theorem twoStrands_13 : (twoStrands (1, 3)).toStrands =
    single (pair 1 3 0 0) + single (pair 1 3 2 2) := by
  ext f
  rw [twoStrands, idempotent_mul_apply, chordElement_apply]
  change _ = coeff _ f
  revert f
  decide +kernel

/-- The coefficients of the differential of a diagram, for all diagrams at once. -/
theorem differential_single_eq {n : ℕ} (f : Strand n) (a : StrandsAlgebra n)
    (h : ∀ g : Strand n, (((inversions f.value).filter fun σ =>
      (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = g.1 ∧ g.inv + 1 = f.inv).card : ZMod 2) =
        coeff a g) : StrandsAlgebra.differential (single f) = a := by
  ext g
  rw [StrandsAlgebraTest.differential_single]
  exact h g

/-- The source's example: a chord `x` that crosses a horizontal strand, and the other chord `y` of
the torus, with `∂(∂x · y) = y · x ≠ 0`. -/
theorem grading_example :
    differential (differential (twoStrands (0, 2)) * twoStrands (1, 3)) =
        twoStrands (1, 3) * twoStrands (0, 2) ∧
      twoStrands (1, 3) * twoStrands (0, 2) ≠ 0 := by
  have h1 : StrandsAlgebra.differential (single (pair 0 2 1 1)) = single (pair 0 1 1 2) :=
    differential_single_eq _ _ (by decide +kernel)
  have h2 : StrandsAlgebra.differential (single (pair 0 2 3 3)) = 0 :=
    differential_single_eq _ _ (by decide +kernel)
  have h3 : single (pair 0 1 1 2) * (single (pair 1 3 0 0) + single (pair 1 3 2 2)) =
      single (pair 0 3 1 2) := by
    rw [mul_add, StrandsAlgebraTest.single_mul_single, StrandsAlgebraTest.single_mul_single,
      if_neg (by decide), if_pos (by decide), zero_add]
    exact congrArg single (by decide)
  have h4 : StrandsAlgebra.differential (single (pair 0 3 1 2)) = single (pair 0 2 1 3) :=
    differential_single_eq _ _ (by decide +kernel)
  have h5 : (single (pair 1 3 0 0) + single (pair 1 3 2 2)) *
      (single (pair 0 2 1 1) + single (pair 0 2 3 3)) = single (pair 0 2 1 3) := by
    rw [add_mul, mul_add, mul_add]
    simp only [StrandsAlgebraTest.single_mul_single]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide), zero_add,
      add_zero, add_zero]
    exact congrArg single (by decide)
  have hyx : (twoStrands (1, 3) * twoStrands (0, 2)).toStrands = single (pair 0 2 1 3) := by
    change (twoStrands (1, 3)).toStrands * (twoStrands (0, 2)).toStrands = _
    rw [twoStrands_02, twoStrands_13, h5]
  refine ⟨toStrands_injective ?_, fun e => ?_⟩
  · change StrandsAlgebra.differential (StrandsAlgebra.differential (twoStrands (0, 2)).toStrands *
      (twoStrands (1, 3)).toStrands) = _
    rw [hyx, twoStrands_02, twoStrands_13, map_add, h1, h2, add_zero, h3, h4]
  · rw [e] at hyx
    have := congrArg (fun a : StrandsAlgebra 4 => coeff a (pair 0 2 1 3)) hyx
    exact absurd this (by decide +kernel)

/-- No integer grading of the algebra for which the differential lowers the degree by one has both
elements of the example homogeneous. -/
theorem no_integer_grading (A : ℤ → Submodule (ZMod 2) (MatchedAlgebra torus)) [GradedAlgebra A]
    (hA : ∀ n, ∀ a ∈ A n, differential a ∈ A (n - 1)) (m n : ℤ) (hx : twoStrands (0, 2) ∈ A m)
    (hy : twoStrands (1, 3) ∈ A n) : False := by
  have h1 : twoStrands (1, 3) * twoStrands (0, 2) ∈ A (n + m) := SetLike.mul_mem_graded hy hx
  have h2 := hA _ _ (SetLike.mul_mem_graded (hA m _ hx) hy)
  rw [grading_example.1] at h2
  have := DirectSum.degree_eq_of_mem_mem A h1 h2 grading_example.2
  omega

end BorderedFloer.MatchedAlgebraTest
