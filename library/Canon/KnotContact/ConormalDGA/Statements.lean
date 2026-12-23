/-
The conormal Legendrian algebra and the combinatorial knot DGA: statement.
-/
import Canon.Braid.Closure
import Canon.KnotContact.ChordGrading
import Canon.KnotContact.ConormalDGA
import Canon.KnotContact.DGA
import Canon.KnotContact.LegendrianTorus
import Canon.KnotContact.StableTameIsomorphism

/-!
# Conormal contact homology

* `KnotContact.isStableTameIsomorphic_conormalDifferential`: the Legendrian algebra of the
  conormal of a knot, graded by Maslov indices, is stable tame isomorphic to the framed knot DGA of
  any braid closing to it.
-/

noncomputable section

namespace KnotContact

open scoped Manifold

/-- **Conormal contact homology agrees with the framed knot DGA.** Let `K` be an oriented knot in
`ℝ³` and `R = ℤ[λ^±1, μ^±1, U^±1]`.  The unit conormal lift of `K` is a Legendrian torus.  Some
knot isotopic to `K` has generic data and a differential of the Legendrian algebra of its lift; and
for every such knot, data and differential, the degrees of the Reeb chords are those of the
Legendrian algebra, which are given by Maslov indices, and the algebra is stable tame isomorphic
over `R` to the framed knot DGA of every braid word that closes to `K`, in the sign convention of
the Lie group spin structure.  That algebra composes the actions of the letters like operators, so
that it belongs to the braid that performs the last letter first, while the closure of a word
performs the first letter first; hence the word is reversed.

At `U = 1` the algebra is the one that the closed formulas of the source define
(`KnotContact.isStableTameIsomorphic_closedBraidDifferential`), and an isotopy of a knot gives a
Legendrian isotopy of the lifts (`KnotContact.legendrianIsotopic_unitConormal_of_isotopicB`).

Catalogue: qt-thm-w-conormal-contact-homology-agrees-with-ng-s-frame
First proved or stated (we believe): Ekholm, Etnyre, Ng, Sullivan (2011), Knot contact homology (case U=1); Ekholm, Etnyre, Ng, Sullivan (2010), Filtrations on the knot contact homology of transverse knots (together with the 2011 paper, form with U).
See more: eens-knot-contact-homology p.45
Convention: EENS's signs are `differential` at `V = 1` after `λ ↦ -λ`, `μ ↦ -μ`, and their words are in operator order (EENS p.45): the last letter is performed first, hence `w.reverse`; generic data come by an isotopy of the knot, Legendrian for the lift; `Fin 3 →₀ ℤ` holds the exponents of `λ`, `μ`, `U` -/
theorem isStableTameIsomorphic_conormalDifferential
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ φ : Circle × Circle → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      IsLegendrianEmbedding φ ∧ Set.range φ = unitConormal K) ∧
    (∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (J : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        (d : ReebChord K' → FreeAlgebra (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) (ReebChord K')),
      K'.IsotopicB K ∧ IsRegularStructure K' J ∧ IsConormalDifferential K' J d) ∧
    ∀ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (J : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (d : ReebChord K' → FreeAlgebra (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) (ReebChord K')),
      K'.IsotopicB K → IsRegularStructure K' J → IsConormalDifferential K' J d →
      (∀ c : ReebChord K', c.HasGrading c.degree) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        let t : Fin 3 → (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ))ˣ := fun i =>
          Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
            (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
        IsStableTameIsomorphic ReebChord.degree d Generator.degree fun g =>
          differential n (-t 0) (-t 1) (t 2) 1 w.reverse
            (FreeAlgebra.ι (AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)) g) := sorry

end KnotContact
