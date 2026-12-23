/-
The spaces of closed diagrams of a subfactor planar algebra, after D. Bisch, Subfactors and planar
algebras.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.ShadedPositive
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Closed diagrams are numbers

Bisch (p. 4) asks that the two spaces of a subfactor planar algebra without marked points are lines,
so that every closed diagram is a number, and that the form of the closed diagrams is positive on
all spaces. The definition `ShadedPlanar.IsSubfactor` asks that the two spaces are spanned by their
empty diagrams, which have to be different from zero, and for positivity when the distinguished
interval is unshaded. The two agree, because the empty diagram is the unit of its space.
-/

namespace Checks.ShadedAlgebra

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- The empty diagram is a unit for the product of the elements without marked points. -/
theorem mul_empty (h : IsPlanarAlgebra O) (s : Bool) (x : P (s, 0)) :
    O.mul x (O.empty s) = x := by
  let I : Bool → Type := fun b => bif b then Empty else Unit
  let S : ∀ b, Picture (fun _ : I b => ((s, 0) : Colour)) (s, 0) := fun b =>
    match b with
    | false => Picture.one (s, 0)
    | true => ⟨[], rfl, List.nodup_nil, nofun⟩
  let e : (Σ b, I b) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨false, ()⟩
      left_inv := by rintro ⟨_ | _, i⟩ <;> first | rfl | exact i.elim
      right_inv := fun _ => rfl }
  have key : ∀ T T' : Picture (fun _ : Σ b, I b => ((s, 0) : Colour)) (s, 0),
      T.word = T'.word → O.act T = O.act T' := by
    rintro ⟨w, _, _, _⟩ ⟨w', _, _, _⟩ hw
    obtain rfl : w = w' := hw
    rfl
  have hempty : ∀ (X : Empty → Colour) (T : Picture X (s, 0)) (y : ∀ i, P (X i)),
      T.word = [] → O.act T y = O.empty s := by
    rintro X ⟨w, _, _, _⟩ y hw
    obtain rfl : w = [] := hw
    obtain rfl : X = Empty.elim := Subsingleton.elim _ _
    exact congrArg (O.act _) (Subsingleton.elim _ _)
  have h₁ := h.act_glue (Picture.mul s 0) S fun _ => x
  rw [← key ((Picture.one (s, 0)).relabel e) ((Picture.mul s 0).glue S) rfl,
    h.act_relabel (Picture.one (s, 0)) e fun _ => x, h.act_one] at h₁
  refine Eq.trans (congrArg (O.act _) (funext fun b => ?_)) h₁.symm
  cases b
  · exact (h.act_one fun _ => x).symm
  · exact (hempty _ (S true) _ rfl).symm

/-- **Bisch's definition.** A subfactor planar algebra is a spherical planar ∗-algebra with
finite-dimensional spaces in which the two spaces without marked points have dimension one, closed
strings of either shading count the same `δ > 0`, and the form `(x, y) ↦ rightTrace (y* x)` is
positive definite on every space. -/
theorem isSubfactor_iff_finrank :
    IsSubfactor O δ ↔ IsPlanarStarAlgebra O ∧ 0 < δ ∧ HasLoopValue O (δ : ℂ) ∧
      (∀ c, FiniteDimensional ℂ (P c)) ∧ (∀ s, Module.finrank ℂ (P (s, 0)) = 1) ∧
      (∀ (s : Bool) (n : ℕ) (x : P (s, n)), O.leftTrace x = O.rightTrace x) ∧
      ∀ (s : Bool) (n : ℕ) (x : P (s, n)), x ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ) := by
  constructor
  · intro h
    refine ⟨h.toIsPlanarStarAlgebra, h.pos_delta, h.loop, h.finiteDimensional, fun s =>
      finrank_eq_one (O.empty s) (h.empty_ne_zero s) (h.exists_smul_empty s), h.spherical,
      fun s n x hx => ?_⟩
    cases s
    · exact h.positive n x hx
    · exact PlanarEmbedding.rightTrace_star_mul_pos_shaded h x hx
  · rintro ⟨h, hδ, hloop, hfin, hone, hsph, hpos⟩
    have hne : ∀ s, O.empty s ≠ 0 := fun s h0 => by
      have : Nontrivial (P (s, 0)) := Module.nontrivial_of_finrank_pos (hone s ▸ one_pos)
      obtain ⟨x, hx⟩ := exists_ne (0 : P (s, 0))
      obtain ⟨f, hf⟩ := h.multilinear (Picture.mul s 0)
      rw [← mul_empty h.toIsPlanarAlgebra s x, Operations.mul, ← hf] at hx
      exact hx (f.map_coord_zero true h0)
    exact ⟨h, hfin, hne, fun s x => exists_smul_eq_of_finrank_eq_one (hone s) (hne s) x, hδ, hloop,
      hsph, hpos false⟩

end Checks.ShadedAlgebra
