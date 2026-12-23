import Canon.DouglasReutter.Bracket
import Canon.Lemmas.DouglasReutter.LineState
import Canon.Lemmas.DouglasReutter.PotentialState

/-!
# Tests for the bracket notation

For every edge and triangle the bracket is the label of that very edge or triangle, and for the
state of lines of `(x, y, z) ↦ x + 3 y + 5 z` on the 5-simplex the bracket `[035]` is the line
of degree `6` modulo `7`.  In the 2-vector spaces graded by `ℤ/7` the state of the potential
`x ↦ x²` has objects that differ from edge to edge: `[14]` is the degree `1`, `[25]` the degree
`0` and `[01]`, `[45]`, `[05]` are `1`, `2`, `4`.
-/

namespace DouglasReutter.BracketSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {n : ℕ}
  (Γ : State M (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))))

/-- `[ij]` is the object of the edge `(i, j)`. -/
theorem bracket_obj (e : (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).OrdEdge) :
    (Γ.bracket.obj e.1.1 e.1.2 e.2.1).1 = Γ.obj e :=
  rfl

/-- `[ijk]` is the 1-morphism of the triangle `(i, j, k)`. -/
theorem bracket_hom (t : (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).OrdTriangle) :
    HEq (Γ.bracket.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1).1 (Γ.hom t) :=
  HEq.rfl

/-- The fuller labels `[ab]^τ` and `[abc]^τ` of a face `τ` are the brackets of the numbers of
its vertices, restricted along `τ`. -/
theorem simplexLabel_eq_face_bracket {p : ℕ} (τ : Fin (p + 1) ↪o Fin (n + 1))
    (hτ : Finset.univ.map τ.toEmbedding ∈ (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).faces) :
    Γ.simplexLabel τ hτ = SimplexLabel.face τ Γ.bracket :=
  rfl

/-- The brackets determine the state, so they can stand for the fuller labels: no edge and no
triangle of the simplex is missed. -/
theorem bracket_injective :
    Function.Injective (State.bracket (M := M) (n := n)) := by
  rintro ⟨o, f, po, pf⟩ ⟨o', f', po', pf'⟩ h
  obtain rfl : o = o' :=
    funext fun e => congrArg (fun σ : SimplexLabel M n => (σ.obj e.1.1 e.1.2 e.2.1).1) h
  obtain rfl : f = f' := funext fun t =>
    eq_of_heq (congr_arg_heq
      (fun σ : SimplexLabel M n => (σ.hom t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1).1) h)
  rfl

end General

section Lines

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {k : Type} [Field k] (c : Bichar (ZMod 7) k)

/-- The bracket `[035]` of the state of lines of `x + 3 y + 5 z` is the line of degree `6`. -/
theorem bracket_hom_line :
    (((State.bracket (n := 5) (DouglasReutter.lineState c ⊤
        fun t => (Fin.val t.1.1 : ZMod 7) + 3 * Fin.val t.1.2.1 + 5 * Fin.val t.1.2.2))).hom 0 3 5
          (by decide) (by decide)).1 = (line 6 : Word (ZMod 7) k) := by
  change (line ((0 : ZMod 7) + 3 * (3 : ℕ) + 5 * (5 : ℕ)) : Word (ZMod 7) k) = line 6
  congr 1

/-- For the potential `x ↦ x²` modulo `7` the brackets of five edges of the 5-simplex are the
degrees `1`, `0`, `1`, `2`, `4`: each symbol is the object on its own edge, read from the lower
to the higher vertex. -/
theorem bracket_obj_squares :
    let Γ := State.bracket (n := 5) (M := Copies.semistrict
        (MonoidHom.id (Multiplicative (ZMod 7))) (Bichar.trivial PUnit ℚ))
      (potentialState _ fun x => Multiplicative.ofAdd ((Fin.val x : ZMod 7) ^ 2))
    (Γ.obj 1 4 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      (Γ.obj 2 5 (by decide)).1.as = Multiplicative.ofAdd 0 ∧
      (Γ.obj 0 1 (by decide)).1.as = Multiplicative.ofAdd 1 ∧
      (Γ.obj 4 5 (by decide)).1.as = Multiplicative.ofAdd 2 ∧
      (Γ.obj 0 5 (by decide)).1.as = Multiplicative.ofAdd 4 := by
  decide

/-- States with different 1-morphisms on the triangle have different brackets `[012]`, although
their brackets `[01]`, `[12]`, `[02]` agree: the symbol depends on the state. -/
theorem bracket_hom_lines_ne :
    ((DouglasReutter.lineState (Bichar.trivial (ZMod 2) ℚ)
        (⊤ : PreAbstractSimplicialComplex (Fin 3)) fun _ => 0).bracket.hom 0 1 2
          (by decide) (by decide)).1 ≠
      ((DouglasReutter.lineState (Bichar.trivial (ZMod 2) ℚ)
        (⊤ : PreAbstractSimplicialComplex (Fin 3)) fun _ => 1).bracket.hom 0 1 2
          (by decide) (by decide)).1 := by
  intro e
  have e' : (line 0 : Word (ZMod 2) ℚ) = line 1 := e
  have e'' := congrArg (fun w => Ix (Word.letters w)) e'
  simp only [Ix_line] at e''
  simp at e''

/-- The brackets of the line states on the triangle determine them. -/
theorem bracket_injective_lines :
    Function.Injective
      (State.bracket (M := semistrict (Bichar.trivial (ZMod 2) ℚ)) (n := 2)) :=
  bracket_injective

end Lines

end DouglasReutter.BracketSanity
