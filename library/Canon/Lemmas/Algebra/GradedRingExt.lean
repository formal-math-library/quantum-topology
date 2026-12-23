/-
A graded ring is determined by its product.
-/
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Graded rings with the same product

Mathlib's structures of graded ring and of graded algebra on a family of groups contain more data
than the product: the unit, the powers, the images of the integers and of the scalars. All of them
are determined by the product.
-/

namespace DirectSum

variable {ι : Type*} [AddMonoid ι] {A : ι → Type*}

/-- Two structures of graded ring on one family of groups with the same product are equal. -/
theorem GRing.ext_mul [∀ i, AddCommGroup (A i)] {g h : GRing A}
    (e : ∀ (i j : ι) (a : A i) (b : A j), g.mul a b = h.mul a b) : g = h := by
  obtain @⟨@⟨@⟨⟨mg⟩, _, _, _, _⟩, ⟨og⟩, og₁, _, _, pg, pg₀, pg₁, ng, ng₀, ng₁⟩, zg, zg₀, zg₁⟩ := g
  obtain @⟨@⟨@⟨⟨mh⟩, _, _, _, _⟩, ⟨oh⟩, _, oh₁, _, ph, ph₀, ph₁, nh, nh₀, nh₁⟩, zh, zh₀, zh₁⟩ := h
  have hm : @mg = @mh := by
    funext i j a b
    exact e i j a b
  subst hm
  have ho : og = oh :=
    eq_of_heq (Sigma.mk.inj ((oh₁ ⟨0, og⟩).symm.trans (og₁ ⟨0, oh⟩))).2
  subst ho
  have hp : @pg = @ph := by
    funext n i a
    induction n with
    | zero => exact eq_of_heq (Sigma.mk.inj ((pg₀ ⟨i, a⟩).trans (ph₀ ⟨i, a⟩).symm)).2
    | succ n ih =>
      refine eq_of_heq (Sigma.mk.inj ((pg₁ n ⟨i, a⟩).trans ?_)).2
      exact (congrArg (fun b => (⟨n • i + i, mg b a⟩ : GradedMonoid A)) ih).trans
        (ph₁ n ⟨i, a⟩).symm
  subst hp
  have hn : ng = nh := by
    funext n
    induction n with
    | zero => exact ng₀.trans nh₀.symm
    | succ n ih => rw [ng₁, nh₁, ih]
  subst hn
  have hz : zg = zh := by
    funext n
    cases n with
    | ofNat n => exact (zg₀ n).trans (zh₀ n).symm
    | negSucc n => exact (zg₁ n).trans (zh₁ n).symm
  subst hz
  rfl

/-- A graded ring is a graded algebra, for a given action of the scalars on its components, in at
most one way. -/
theorem GAlgebra.subsingleton {R : Type*} [CommSemiring R] [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] [GSemiring A] : Subsingleton (GAlgebra R A) := ⟨fun f g => by
  obtain ⟨f, _, _, _, hf⟩ := f
  obtain ⟨g, _, _, _, hg⟩ := g
  have h : f = g := by
    ext r
    have h₁ := hf r 1
    have h₂ := hg r 1
    rw [mul_one] at h₁ h₂
    exact eq_of_heq (Sigma.mk.inj (h₁.symm.trans h₂)).2
  subst h
  rfl⟩

end DirectSum
