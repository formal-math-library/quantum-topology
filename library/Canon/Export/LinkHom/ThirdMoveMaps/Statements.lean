/-
Degree-zero maps of third Reidemeister moves between disoriented complexes: the statements.
-/
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.ThirdMove
import Mathlib.GroupTheory.Perm.Sign

/-!
# Maps of degree zero of third Reidemeister moves

A third Reidemeister move of oriented link diagrams has a map between the disoriented Khovanov
complexes that is homogeneous of quantum degree zero, and so has the move that undoes it.  The
third moves come in two configurations, mirror images of each other, which are stated apart.
-/

open CategoryTheory BarNatan

namespace Export

/-- **A third move of the first configuration has maps of degree zero.**  Over a commutative ring
with a square root `ω` of `-1`, let `σ` be a third move from the link diagram `X` to the link
diagram `Y`, undone by `τ`, whose three heights `h` form an even permutation.  (The move maps of
`ClarkMorrisonWalker.IsStepMap` exist only for `ω² = -1`, the value of the functorial theory, p.9.)
Then some chain map from the disoriented complex of `X` to that of `Y` is a map of `σ` and is
homogeneous of degree zero, and some chain map from the complex of `Y` to that of `X` is a map of
`τ` and is homogeneous of degree zero.

Catalogue: qt-thm-w-export-exists-movemap-three-of-iscolouredat
See more: clark-morrison-walker-functoriality p.22 ; clark-morrison-walker-functoriality p.27
See more: clark-morrison-walker-functoriality p.9
Convention: `ω² = -1`, else no move map exists (p.9); first configuration: the layer orthogonal to the lowest strand last, for movie triangles an even permutation of heights; no colouring chosen, each third move carrying the colours fixed on a diagram to the other's; data: the codes' complexes. -/
theorem exists_thirdMoveMap_isHomogeneous :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ (h : Equiv.Perm (Fin 3)), Equiv.Perm.sign h = 1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsThirdMove h σ τ →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap σ φ ∧ ClarkMorrisonWalker.IsHomogeneous φ s s' 0) ∧
    ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
        (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 :=
  sorry

/-- **A third move of the mirrored configuration has maps of degree zero.**  Over a commutative
ring with a square root `ω` of `-1`, let `σ` be a third move from the link diagram `X` to the link
diagram `Y`, undone by `τ`, whose heights `h`, reversed as in the mirror images of the diagrams,
form an even permutation.  (The move maps of `ClarkMorrisonWalker.IsStepMap` exist only for
`ω² = -1`, the value of the functorial theory, p.9.)  Then some chain map from the disoriented
complex of `X` to that of `Y` is a map of `σ` and is homogeneous of degree zero, and some chain
map from the complex of `Y` to that of `X` is a map of `τ` and is homogeneous of degree zero.

Catalogue: qt-thm-w-export-exists-movemap-mirrorthree-of-iscolouredat
See more: clark-morrison-walker-functoriality p.24 ; clark-morrison-walker-functoriality p.27
See more: clark-morrison-walker-functoriality p.9
Convention: `ω² = -1`, else no move map exists (p.9); the mirror image reverses heights, exchanging the configurations, the first being the even permutations, orthogonal layer last; no colouring chosen, each third move carrying the colours fixed on a diagram to the other's; data: the codes' complexes. -/
theorem exists_mirrorThirdMoveMap_isHomogeneous :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ (h : Equiv.Perm (Fin 3)), Equiv.Perm.sign (h.trans Fin.revPerm) = 1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsThirdMove h σ τ →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap σ φ ∧ ClarkMorrisonWalker.IsHomogeneous φ s s' 0) ∧
    ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
        (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 :=
  sorry

end Export
