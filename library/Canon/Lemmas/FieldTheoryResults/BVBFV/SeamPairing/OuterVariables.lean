/-
The variables of two pieces as variables of the glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique

/-!
# Variables of the pieces on the glued manifold

A residual coordinate of one of two pieces is one of the glued manifold, and a field on its boundary
that vanishes on the seam extends by zero.  A formal functional of the fields of the glued manifold
is determined by its values on such variables.

## Main definitions

* `BVBFV.leftOuter`, `BVBFV.rightOuter`: the variables of the pieces on the glued manifold.
* `BVBFV.IsOffSeam`: a variable that is no field on the seam.

## Main results

* `BVBFV.isSeriesSeamPairing_iff_outer`: the pairing along the seam on such variables.
* `BVBFV.induction_on_outer`: properties that are additive and symmetric hold for all variables if
  they hold for these.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M) {ι ρ ρ₁ ρ₂ : Type}
  {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- A variable of the first piece on the glued manifold, a field extended by zero. -/
def leftOuter : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point
  | ⟨Sum.inl (inA, i, r), t⟩ => ⟨Sum.inl (inA, i, Sum.inl r), t⟩
  | ⟨Sum.inr (inA, I, q), α⟩ => ⟨Sum.inr (inA, I, q), ⟨_, pullback_outer_mem (G := G) inA α 0⟩⟩

/-- A variable of the second piece on the glued manifold, a field extended by zero. -/
def rightOuter : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point →
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point
  | ⟨Sum.inl (inA, i, r), t⟩ => ⟨Sum.inl (inA, i, Sum.inr r), t⟩
  | ⟨Sum.inr (inA, I, q), α⟩ => ⟨Sum.inr (inA, I, q), ⟨_, pullback_outer_mem (G := G) inA 0 α⟩⟩

/-- The variable is no field on the image of `j`. -/
def IsOffSeam {S : Type*} {P : PolarisedManifold n} (j : S → P.N) :
    (compositeSpace n P.N ι ρ P.aPart deg).Point → Prop
  | ⟨Sum.inl _, _⟩ => True
  | ⟨Sum.inr (inA, _, q), α⟩ =>
      ∀ s, (show sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q from α).1 (j s) = 0

variable {G}

theorem isOuterVariable_inl_iff
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {v : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point} :
    IsOuterVariable (deg₁ := deg₁) G x (Sum.inl v) ↔ IsOffSeam G.seam₁ v ∧ x = leftOuter G v := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, α⟩ := v
  · exact (iff_of_eq (true_and _)).symm
  · refine and_congr Iff.rfl ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨γ, rfl, hγ⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hγ))

theorem isOuterVariable_inr_iff
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {v : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} :
    IsOuterVariable (deg₂ := deg₂) G x (Sum.inr v) ↔ IsOffSeam G.seam₂ v ∧ x = rightOuter G v := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, α⟩ := v
  · exact (iff_of_eq (true_and _)).symm
  · refine and_congr Iff.rfl ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨γ, rfl, hγ⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hγ))

/-- The outer variables of a list are the images of those of the pieces. -/
theorem forall₂_isOuterVariable_iff
    {l : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} :
    List.Forall₂ (IsOuterVariable G) l (a.map Sum.inl ++ c.map Sum.inr) ↔
      (∀ x ∈ a, IsOffSeam G.seam₁ x) ∧ (∀ x ∈ c, IsOffSeam G.seam₂ x) ∧
        l = a.map (leftOuter G) ++ c.map (rightOuter G) := by
  induction a generalizing l with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.not_mem_nil, false_implies, implies_true,
      true_and]
    induction c generalizing l with
    | nil => simp
    | cons x c ih =>
      rw [List.map_cons, List.forall₂_cons_right_iff]
      simp only [isOuterVariable_inr_iff, ih, List.map_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨y, l', ⟨h1, rfl⟩, ⟨h2, rfl⟩, rfl⟩
        exact ⟨⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨_, _, ⟨h1, rfl⟩, ⟨h2, rfl⟩, rfl⟩
  | cons x a ih =>
    rw [List.map_cons, List.cons_append, List.forall₂_cons_right_iff]
    simp only [isOuterVariable_inl_iff, ih, List.map_cons, List.cons_append, List.forall_mem_cons]
    constructor
    · rintro ⟨y, l', ⟨h1, rfl⟩, ⟨h2, h3, rfl⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3, rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3, rfl⟩
      exact ⟨_, _, ⟨h1, rfl⟩, ⟨h2, h3, rfl⟩, rfl⟩

/-- **The pairing along the seam on variables of the pieces.** -/
theorem isSeriesSeamPairing_iff_outer [Fintype ι]
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {Ψ : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing} :
    IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ ↔ Ψ ∈ formalFunctions _ StateRing ∧
      ∀ a c, (∀ x ∈ a, IsOffSeam G.seam₁ x) → (∀ x ∈ c, IsOffSeam G.seam₂ x) →
        IsSeamIntegral G Ψ₂ Ψ₁ a c (Ψ (a.map (leftOuter G) ++ c.map (rightOuter G))) := by
  refine and_congr Iff.rfl ⟨fun h a c ha hc => h _ a c (forall₂_isOuterVariable_iff.2
    ⟨ha, hc, rfl⟩), fun h l a c hl => ?_⟩
  obtain ⟨ha, hc, rfl⟩ := forall₂_isOuterVariable_iff.1 hl
  exact h a c ha hc

/-- A property kept by exchanges is kept by permutations. -/
theorem of_perm {α : Type*} {p : List α → Prop}
    (hswap : ∀ pre post x y, p (pre ++ x :: y :: post) → p (pre ++ y :: x :: post))
    {l l' : List α} (h : l.Perm l') (pre : List α) (h0 : p (pre ++ l)) : p (pre ++ l') := by
  induction h generalizing pre with
  | nil => exact h0
  | cons x _ ih => simpa using ih (pre ++ [x]) (by simpa using h0)
  | swap x y l => exact hswap pre l y x h0
  | trans _ _ ih ih' => exact ih' pre (ih pre h0)

/-- **Properties that are additive and symmetric hold for all variables of the glued manifold** if
they hold for variables of the first piece followed by variables of the second. -/
theorem induction_on_outer
    {p : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → Prop}
    (hswap : ∀ pre post x y, p (pre ++ x :: y :: post) → p (pre ++ y :: x :: post))
    (hadd : ∀ pre post i
      (v v' : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).space i),
      p (pre ++ ⟨i, v⟩ :: post) → p (pre ++ ⟨i, v'⟩ :: post) → p (pre ++ ⟨i, v + v'⟩ :: post))
    (h : ∀ (a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
      (c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point),
      (∀ x ∈ a, IsOffSeam G.seam₁ x) → (∀ x ∈ c, IsOffSeam G.seam₂ x) →
        p (a.map (leftOuter G) ++ c.map (rightOuter G)))
    (l : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) : p l := by
  classical
  let X := compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)
  let q : X.Point → Prop := fun x => ∃ v, IsOffSeam G.seam₁ v ∧ x = leftOuter G v
  let q' : X.Point → Prop := fun x => ∃ v, IsOffSeam G.seam₂ v ∧ x = rightOuter G v
  have hlist : ∀ {α : Type} {f : α → X.Point} {o : α → Prop} (l : List X.Point),
      (∀ x ∈ l, ∃ v, o v ∧ x = f v) → ∃ a : List α, (∀ x ∈ a, o x) ∧ l = a.map f := by
    intro α f o l hl
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons x l ih =>
      obtain ⟨v, hv, rfl⟩ := hl x List.mem_cons_self
      obtain ⟨a, ha, rfl⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      exact ⟨v :: a, List.forall_mem_cons.2 ⟨hv, ha⟩, rfl⟩
  have h1 : ∀ l : List X.Point, (∀ x ∈ l, q x ∨ q' x) → p l := by
    intro l hl
    refine of_perm hswap (List.filter_append_perm (q ·) l) [] ?_
    obtain ⟨a, ha, h2⟩ := hlist (l.filter (q ·)) fun x hx => by
      simpa using (List.mem_filter.1 hx).2
    obtain ⟨c, hc, h3⟩ := hlist (o := IsOffSeam G.seam₂) (f := rightOuter G)
      (l.filter fun x => !decide (q x)) fun x hx => by
        obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
        exact (hl x hx).resolve_left (by simpa using hx')
    rw [List.nil_append, h2, h3]
    exact h a c ha hc
  have h2 : ∀ l pre : List X.Point, (∀ x ∈ pre, q x ∨ q' x) → p (pre ++ l) := by
    intro l
    induction l with
    | nil => exact fun pre hpre => by simpa using h1 pre hpre
    | cons x l ih =>
      intro pre hpre
      have hx : ∀ y, q y ∨ q' y → p (pre ++ y :: l) := fun y hy => by
        simpa using ih (pre ++ [y]) fun z hz => (List.mem_append.1 hz).elim (hpre z)
          fun hz => List.mem_singleton.1 hz ▸ hy
      obtain ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, v', he, ⟨u, hu⟩, u', hu'⟩ := isOuterVariable_cases (G := G) x
      · exact hx x (Or.inl ⟨v, isOuterVariable_inl_iff.1 hv⟩)
      · exact hx x (Or.inr ⟨v, isOuterVariable_inr_iff.1 hv⟩)
      · rw [show x = ⟨x.1, v + v'⟩ from Sigma.ext rfl (heq_of_eq he)]
        exact hadd pre l x.1 v v' (hx _ (Or.inl ⟨u, isOuterVariable_inl_iff.1 hu⟩))
          (hx _ (Or.inr ⟨u', isOuterVariable_inr_iff.1 hu'⟩))
  exact h2 l [] (by simp)

end BVBFV
