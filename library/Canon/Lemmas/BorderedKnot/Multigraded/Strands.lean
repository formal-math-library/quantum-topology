/-
Maps of type DA bimodules that keep a grading with one value on each strand.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms

/-!
# Maps that keep a grading on the strands of a diagram

The strands of a part of a knot diagram have names, and so have the points of the lines below and
above it: each point is named after the strand through it.  A grading of a type DA bimodule has one
value for each name.  Maps keep two such gradings if, for each name, the value changes by the
weights of the inputs and of the output at the points with this name.  Sums and composites of such
maps are of this kind, and the gradings of a box tensor product are sums.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `ComparisonTheorems.Strands.strandWeight`: the weights at the points of a line on one strand.
* `ComparisonTheorems.Strands.IsHomogeneous`: maps that keep gradings on strands.

## Main results

* `ComparisonTheorems.Strands.IsHomogeneous.box_op`: gradings of a box tensor product are sums.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ} {ι : Type}
  {e e' e'' : ℕ → ι}

/-- Half the weights `w` at the points of a line on the strand `s`, upward points counted
negatively.  The line has `m` points, with the upward points `S`, and `e` names the strands through
them. -/
noncomputable def strandWeight (m : ℕ) (S : Finset ℕ) (e : ℕ → ι) (w : ℕ → ℕ) (s : ι) : ℚ :=
  ∑ t ∈ Finset.Icc 1 m with e t = s, (if t ∈ S then -1 else 1) * ((w t : ℚ) / 2)

/-- The weights on a strand add up. -/
theorem strandWeight_add {m : ℕ} {S : Finset ℕ} {w u v : ℕ → ℕ} (h : ∀ t, w t = u t + v t)
    (s : ι) : strandWeight m S e w s = strandWeight m S e u s + strandWeight m S e v s := by
  simp only [strandWeight, ← Finset.sum_add_distrib, h, Nat.cast_add]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- No weights on a strand. -/
theorem strandWeight_zero {m : ℕ} {S : Finset ℕ} {w : ℕ → ℕ} (h : ∀ t, w t = 0) (s : ι) :
    strandWeight m S e w s = 0 := by
  simp [strandWeight, h]

/-- The weights on a strand only see the names of the points of the line. -/
theorem strandWeight_congr {m : ℕ} (he : ∀ t ∈ Finset.Icc 1 m, e' t = e t) (S : Finset ℕ)
    (w : ℕ → ℕ) (s : ι) : strandWeight m S e' w s = strandWeight m S e w s :=
  Finset.sum_congr (Finset.filter_congr fun t ht => by rw [he t ht]) fun _ _ => rfl

variable {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The maps keep the gradings `a` and `b` on all strands, whose names at the outgoing and incoming
points are given by `e` and `e'`. -/
def IsHomogeneous (e e' : ℕ → ι) (a : X.Gen → ι → ℚ) (b : Y.Gen → ι → ℚ) (f : DAMaps X Y) : Prop :=
  ∀ x as y, ∀ c : PureElement m₂ k₂ S₂, coeff (f x as y) c ≠ 0 → ∀ s,
    a x s + strandWeight m₁ S₁ e' (inputWeight as) s =
      b y s + strandWeight m₂ S₂ e c.totalWeight s

variable {a : X.Gen → ι → ℚ} {b : Y.Gen → ι → ℚ} {c : Z.Gen → ι → ℚ}

/-- Without inputs there are no weights. -/
@[simp]
theorem strandWeight_nil (m : ℕ) (S : Finset ℕ) (s : ι) :
    strandWeight m S e (inputWeight ([] : List (PureElement m₁ k₁ S₁))) s = 0 :=
  strandWeight_zero (fun _ => rfl) s

/-- An idempotent has no weights. -/
@[simp]
theorem strandWeight_idem (m : ℕ) (S : Finset ℕ) (x : IdemState m₂ k₂) (s : ι) :
    strandWeight m S e (PureElement.idem x : PureElement m₂ k₂ S₂).totalWeight s = 0 :=
  strandWeight_zero (PureElement.idem_gradings x).2.2 s

/-- The weights of two lists of inputs add up. -/
theorem strandWeight_append (m : ℕ) (S : Finset ℕ) (u v : List (PureElement m₁ k₁ S₁)) (s : ι) :
    strandWeight m S e (inputWeight (u ++ v)) s =
      strandWeight m S e (inputWeight u) s + strandWeight m S e (inputWeight v) s :=
  strandWeight_add (fun t => by simp [inputWeight]) s

/-- The zero map keeps all gradings. -/
theorem isHomogeneous_zero : IsHomogeneous e e' a b (0 : DAMaps X Y) :=
  fun _ _ _ _ hc => absurd rfl hc

/-- The sum of maps that keep gradings. -/
theorem IsHomogeneous.add {f g : DAMaps X Y} (hf : IsHomogeneous e e' a b f)
    (hg : IsHomogeneous e e' a b g) : IsHomogeneous e e' a b (f + g) := fun x as y p hp => by
  have h : coeff (f x as y) p + coeff (g x as y) p ≠ 0 := hp
  by_cases h1 : coeff (f x as y) p = 0
  · exact hg x as y p fun h2 => h (by rw [h1, h2, add_zero])
  · exact hf x as y p h1

/-- The composite of maps that keep gradings. -/
theorem IsHomogeneous.comp {f : DAMaps X Y} {g : DAMaps Y Z} (hf : IsHomogeneous e e' a b f)
    (hg : IsHomogeneous e e' b c g) : IsHomogeneous e e' a c (f.comp g) :=
  fun x as z p hp s => by
    have hp : coeff (∑ j ∈ Finset.range (as.length + 1), ∑ y : Y.Gen,
      f x (as.take j) y * g y (as.drop j) z) p ≠ 0 := hp
    rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at hp
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_sum, Finsupp.finsetSum_apply] at hj
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    obtain ⟨q, r, hq, hr, hm⟩ := exists_mul_of_coeff_ne_zero hy
    have h1 := hf x _ y q hq s
    have h2 := hg y _ z r hr s
    rw [← List.take_append_drop j as, strandWeight_append,
      strandWeight_add (PureElement.totalWeight_mul hm)]
    linarith

/-- A map that consists of arrows with coefficient one between generators with equal values. -/
theorem isHomogeneous_of_idem {f : DAMaps X Y} (h : ∀ x as y, ∀ c : PureElement m₂ k₂ S₂,
      coeff (f x as y) c ≠ 0 → as = [] ∧ (∃ i, c = PureElement.idem i) ∧ a x = b y) :
    IsHomogeneous e e' a b f := fun x as y p hp s => by
  obtain ⟨rfl, ⟨i, rfl⟩, h0⟩ := h x as y p hp
  rw [strandWeight_nil, strandWeight_idem, h0]

/-- The identity keeps all gradings. -/
theorem isHomogeneous_id (a : X.Gen → ι → ℚ) : IsHomogeneous e e' a a (DAMaps.id X) :=
  isHomogeneous_of_idem fun x as y p hp => by
    by_cases h : as = [] ∧ x = y
    · obtain ⟨rfl, rfl⟩ := h
      have hp' : coeff (basisElem (PureElement.idem (X.left x)) : SliceAlgebra m₂ k₂ S₂) p ≠ 0 :=
        fun h0 => hp ((congrArg (coeff · p) (if_pos ⟨rfl, rfl⟩)).trans h0)
      exact ⟨rfl, ⟨X.left x, by_contra fun hne => hp' (Finsupp.single_eq_of_ne hne)⟩, rfl⟩
    · exact absurd (congrArg (coeff · p) (if_neg h)) hp

/-- **The operations of a box tensor product keep the sum of the gradings.** -/
theorem IsHomogeneous.box_op {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {a : X.Gen → ι → ℚ} {b : Y.Gen → ι → ℚ}
    (hX : IsHomogeneous (X := X) (Y := X) e e' a a X.op)
    (hY : IsHomogeneous (X := Y) (Y := Y) e' e'' b b Y.op) :
    IsHomogeneous (X := X.box Y) (Y := X.box Y) e e'' (fun p => a p.1.1 + b p.1.2)
      (fun p => a p.1.1 + b p.1.2) (X.box Y).op := fun p as q c hc s => by
  obtain ⟨steps, rfl, hpath, hx⟩ := exists_steps_of_box hc
  have h1 := hX _ _ _ c hx s
  have h2 := path_induction (fun h u l h' => b h s + strandWeight m₁ S₁ e'' (inputWeight u) s =
      b h' s + strandWeight m₂ S₂ e' (inputWeight l) s)
    (fun h => by rw [strandWeight_nil, strandWeight_nil])
    (fun h u d z v l h' hd hv => by
      have h3 := hY h u z d hd s
      rw [strandWeight_append, strandWeight_add (w := inputWeight (d :: l)) (u := d.totalWeight)
        (v := inputWeight l) (fun t => by simp [inputWeight])]
      linarith) steps _ _ hpath
  simp only [Pi.add_apply]
  linarith

end ComparisonTheorems.Strands
