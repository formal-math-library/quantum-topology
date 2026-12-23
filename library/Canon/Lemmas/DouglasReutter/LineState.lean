import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.GradedWords.Pivotal
import Canon.Lemmas.Bicategory.GradedWords.Simple

/-!
# Line states of the 2-category of words

A function from the ordered triangles of a complex to an abelian group `G` gives a state of the
complex in the semistrict monoidal 2-category of words of `G`-graded finite sets: the object on
every edge is the only object and the 1-morphism on a triangle is the line of the value of the
function.  For a constant function the two composite 1-morphisms of the state at a tetrahedron
are the same word, so that its associator state spaces contain the identity matrices.

## Main definitions

* `DouglasReutter.lineState c K g`: the state of the lines of the values of `g`.
* `DouglasReutter.fourSimplex`: the 4-simplex of the full simplex on five vertices.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe v u u₁

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k) {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

variable (K) in
/-- The state of the 2-category of words that labels every triangle `t` of the complex `K`
with the line of the element `g t` of `G`. -/
def lineState (g : K.OrdTriangle → G) : State (semistrict c) K where
  obj _ := MonoidalSingleObj.star _
  hom t := (line (g t) : Word G k)
  isSimple_obj _ := isSimple_deloop _
  simple_hom t := simple_line (g t)

/-- The 1-morphism of a line state at a triangle has the one multi-index `[(g t, 0)]`. -/
theorem Ix_lineState_hom (g : K.OrdTriangle → G) (t : K.OrdTriangle) :
    Ix (Word.letters ((lineState c K g).hom t)) = {[(g t, 0)]} :=
  Ix_line (g t)

/-- In the state that labels every triangle with the line of one element `g`, the two
composite 1-morphisms at a tetrahedron are the same word. -/
theorem leftAssoc_lineState_const (g : G) (κ : K.OrdTetrahedron) :
    ((lineState c K fun _ => g).assocLabels κ).1 = ((lineState c K fun _ => g).assocLabels κ).2 :=
  hom_eq_of_letters_eq rfl

/-- The multi-index of the composite `[(012)3]` of the state that labels every triangle with
the line of `g`. -/
theorem mem_Ix_leftAssoc_lineState_const (g : G) (κ : K.OrdTetrahedron) :
    [(g, 0), (g, 0)] ∈ Ix (Word.letters (((lineState c K fun _ => g).assocLabels κ).1)) :=
  append_mem_Ix_append (l := [{(g, 0)}]) (l' := [{(g, 0)}]) (mem_Ix_line (k := k).2 rfl)
    (mem_Ix_line (k := k).2 rfl)

/-- The multi-index of the composite `[0(123)]` of the state that labels every triangle with
the line of `g`. -/
theorem mem_Ix_rightAssoc_lineState_const (g : G) (κ : K.OrdTetrahedron) :
    [(g, 0), (g, 0)] ∈ Ix (Word.letters (((lineState c K fun _ => g).assocLabels κ).2)) :=
  append_mem_Ix_append (l := [{(g, 0)}]) (l' := [{(g, 0)}]) (mem_Ix_line (k := k).2 rfl)
    (mem_Ix_line (k := k).2 rfl)

/-- The 2-morphism between two equal words has the entry `1` at every multi-index of the
words. -/
theorem toFun_eqToHom_self {A X : Deloop G k} {f f' : A ⟶ X} (e : f = f') {x : List (G × ℕ)}
    (hx : x ∈ Ix (Word.letters f)) : Hom.toFun (eqToHom e) x x = 1 := by
  rw [toFun_eqToHom₂]
  exact if_pos ⟨rfl, hx⟩

/-- The 4-simplex with the vertices `0 < 1 < 2 < 3 < 4` of the full simplex on five
vertices. -/
def fourSimplex : (⊤ : PreAbstractSimplicialComplex (Fin 5)).OrdFourSimplex :=
  ⟨(0, 1, 2, 3, 4), by decide, by decide, by decide, by decide, ⟨0, by simp⟩⟩

end DouglasReutter
