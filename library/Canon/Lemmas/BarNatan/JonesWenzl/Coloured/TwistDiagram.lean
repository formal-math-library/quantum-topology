import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.SignedWordArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordDiagram
import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse
import Canon.Lemmas.FoamCategories.Kirby.ShiftLaws

/-!
# The diagrams of the full rotations

The complex `twistComplex R n m` is made by stacking the complexes of single crossings. For every
integer `m` it is the formal complex of the cube of smoothings of the diagram of the torus braid of
`m` full rotations, with both degrees lowered by the number of crossings.

## Main definitions

* `BarNatan.twistDiagram n m`: the diagram of `m` full rotations of `n` strands.

## Main results

* `BarNatan.nonempty_twistComplex_iso_cubeComplex`: the complex from the cube of the diagram.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- The **diagram of `m` full rotations of `n` strands**: the word `(σ₁ σ₂ ⋯ σₙ₋₁) ^ (n * m)`, for
negative `m` its inverse, read backwards with all crossings changed. -/
def twistDiagram (n : ℕ) : ℤ → TangleDiagram (n + n)
  | .ofNat k => wordDiagram (fullTwistWord n k)
  | .negSucc k => { wordDiagram (fullTwistWord n (k + 1)).reverse with oddOver := fun _ => false }

variable (R : Type) [CommRing R]

/-- The inverse of an elementary braid has the complex of the other crossing, both degrees lowered
by one. -/
theorem nonempty_inverseCrossingComplex_iso {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    Nonempty (inverseCrossingComplex R i h ≅
      (FoamCat.TangleKom.shift (-1) (-1) (signedLetter R (⟨i, by omega⟩, false))).1) := by
  refine (FoamCat.nonempty_shiftedComplex_twoTermOf (n := n + n) (p := -1) (q := 0) (a := -1)
    (ShiftedDotted.shiftBy R (n + n) (-1)) (crossingEdge R i h false 0)
    (crossingEdge R i h false (-1)) (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_))
    (eqToIso (ShiftedDotted.eq_of_obj_eq rfl ?_)) ?_ (by simp) (by simp)).map Iso.symm
  · show (crossingObj R i h false false 0).shift + -1 = (crossingObj R i h false false (-1)).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · show (crossingObj R i h false true (0 + 1)).shift + -1 =
      (crossingObj R i h false true (-1 + 1)).shift
    rw [shift_crossingObj, shift_crossingObj]
    rfl
  · simp only [eqToIso.hom]
    exact ShiftedDotted.eqToHom_square _ _ _ _ HEq.rfl

/-- The complex of a word in inverses of elementary braids is that of the word in the other
crossings, both degrees lowered by the number of letters. -/
theorem nonempty_inverseWordData_iso {n : ℕ} : ∀ w : List (Fin (n - 1)),
    Nonempty ((inverseWordData R w).1 ≅
      (FoamCat.TangleKom.shift (-w.length) (-w.length)
        (signedWord R (w.map fun i => (i, false)))).1)
  | [] => (FoamCat.nonempty_shift_zero (signedWord R ([] : List (Fin (n - 1) × Bool)))).map Iso.symm
  | i :: w => by
    obtain ⟨e⟩ := nonempty_inverseWordData_iso w
    obtain ⟨f⟩ := nonempty_inverseCrossingComplex_iso R (n := n) i (by omega)
    obtain ⟨g⟩ := FoamCat.nonempty_stack_shift (signedLetter R (i, false))
      (signedWord R (w.map fun i => (i, false))) (-1) (-1) (-w.length) (-w.length)
    rw [show (-1 : ℤ) + -w.length = -(i :: w).length by rw [List.length_cons]; push_cast; ring] at g
    exact ⟨FoamCat.stackMapIso (X := ⟨_, boundedAbove_inverseCrossingComplex R i _⟩)
      (X' := .shift (-1) (-1) (signedLetter R (i, false))) (Y := inverseWordData R w) f e ≪≫ g⟩

variable [Nontrivial R]

/-- **The complex of `m` full rotations of `n` strands** is the formal complex of the cube of
smoothings of their diagram, both degrees lowered by the number of crossings, for every integer
`m`. -/
theorem nonempty_twistComplex_iso_cubeComplex {n : ℕ} {m : ℤ} {T : TangleDiagram (n + n)}
    (hT : T.CodeIso (twistDiagram n m)) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty (twistComplex R n m ≅ cubeComplex (T.dottedEdge R (-T.numCrossings))
      (T.isCommCube_dottedEdge R _) lo so T.numCrossings) := by
  suffices h : ∀ N : ℕ, N = (twistDiagram n m).numCrossings → Nonempty (twistComplex R n m ≅
      cubeComplex (T.dottedEdge R (-N)) (T.isCommCube_dottedEdge R _) lo so N) from
    h _ (Fin.equiv_iff_eq.1 ⟨hT.2.choose⟩)
  rintro _ rfl
  cases m with
  | ofNat k => exact nonempty_braidWordComplex_iso_cubeComplex R _ hT lo so
  | negSucc k =>
    let w := (fullTwistWord n (k + 1)).reverse
    obtain ⟨e⟩ := nonempty_inverseWordData_iso R w
    obtain ⟨f⟩ := nonempty_signedWord_wordArcs R false w
    let so' : LinearOrder (twistDiagram n (.negSucc k)).State :=
      LinearOrder.lift' _ (Fintype.equivFin (twistDiagram n (.negSucc k)).State).injective
    obtain ⟨e₁⟩ := (twistDiagram n (.negSucc k)).nonempty_cubeComplex_iso_crossingsComplex R
      (-w.length) w.length Fin.instLinearOrder so'
    obtain ⟨e₂⟩ := hT.nonempty_dottedCubeComplex_iso (R := R) (c := -w.length) rfl
      (shift := w.length) rfl lo so Fin.instLinearOrder so'
    exact ⟨e ≪≫ shiftedComplexMapIso (ShiftedDotted.shiftBy R (n + n) (-w.length)) (-w.length)
      (Or.inl rfl) f ≪≫ e₁.symm ≪≫ ((ObjectProperty.ι _).mapIso e₂).symm⟩

end BarNatan

end
