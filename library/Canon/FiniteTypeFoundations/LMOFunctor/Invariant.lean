/-
The Kontsevich–LMO invariant of bottom-top q-tangles in homology cubes, after
Cheptea–Habiro–Massuyeau, A functorial LMO invariant for Lagrangian cobordisms, §3.5 and §4.3.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.FiniteTypeFoundations.QTangleIntegral
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.StrandChord.Completion

/-!
# The Kontsevich–LMO invariant and the unnormalised LMO invariant

From a diagram of a surgery presentation `(L, γ)` of a bottom-top q-tangle in a homology cube the
Kontsevich integral with one more `ν` on every component of `L` is symmetrised and integrated
along the components of `L`; the signature of `L` is compensated by powers of the values `U±` of
the two unknots with framing `±1`.  For the tangle presenting a Lagrangian q-cobordism this is
the unnormalised LMO invariant of the cobordism.

## Main definitions

* `FiniteTypeFoundations.framedUnknotSeries Φ ε`: the series `ν ♯ Z(○ε)`.
* `FiniteTypeFoundations.unknotFactor Φ ε`: the series `U±`.
* `FiniteTypeFoundations.bulletWord`: the substitution `• ↦ (+-)`.
* `FiniteTypeFoundations.IsSurgeryValue`: the surgery formula on one diagram.
* `FiniteTypeFoundations.IsKontsevichLMOValue`: the invariant of a q-tangle in a homology cube.
* `FiniteTypeFoundations.IsUnnormalizedLMOValue`: the unnormalised LMO invariant of a cobordism.
-/

open StrandChord

noncomputable section

namespace FiniteTypeFoundations

/-- The series `ν ♯ Z(○ε)` that is symmetrised and integrated in the formula for `U±`: the Kontsevich
integral of the unknot with framing `ε` (`ν` times the exponential of `ε / 2` times the isolated
chord) with one more `ν`, cut open into a series of Jacobi diagrams on one interval.

See more: chm-functorial-lmo-invariant p.19
Convention: only the argument `ν ♯ Z(○ε)` in the formula for `U±`, not `U±`, which is `unknotFactor`; the circle is cut open into an interval, as the source identifies their spaces; every integer `ε`, the source's being `±1`; any series `Φ`, the source's being a Drinfeld associator with rational coefficients. -/
def framedUnknotSeries (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) :
    GradedCompletion.space
      (Jacobi.TangleSpace.degreePart ℚ (Jacobi.skeletonKinds fun _ : Fin 1 => false)) :=
  completedChordsToJacobi ℚ (fun _ : Fin 1 => false)
    (nu Φ * (nu Φ * GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ 0 0)))

/-- The quantity `U± = ∫ χ⁻¹(ν ♯ Z(○±₁))` of the unknot with framing `ε = ±1`: the series on the
colour of the component is integrated for the matrix `(ε)`, leaving diagrams without legs.

See more: chm-functorial-lmo-invariant p.19
Convention: stated for every integer `ε` and used for `±1`, and for any `Φ` as `framedUnknotSeries` is; the circle is cut open into a strand, as the source identifies their diagram spaces, so that `χ⁻¹` has one value. -/
def unknotFactor (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) : JacobiSeries ℚ Empty :=
  gaussianIntegralAlong (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
    (JacobiSeries.recolour ℚ Sum.inr (openSeries (framedUnknotSeries Φ ε)))

/-- The word in `+` and `-` obtained from a word in the letter `•` by `• ↦ (+-)`.

See more: chm-functorial-lmo-invariant p.24
Convention: `false` is the sign `+` and `true` the sign `-`, as in `QTangleDecomposition`. -/
def bulletWord : NonAssocWord Unit →* NonAssocWord Bool :=
  WithOne.lift (FreeMagma.lift fun _ => NonAssocWord.of false * NonAssocWord.of true)

variable {g f k : ℕ}

/-- The factor `U₊ ^ (-σ₊) ⊔ U₋ ^ (-σ₋)` for the numbers `σ±` of positive and of negative
eigenvalues of a linking matrix. -/
def signatureFactor (Φ : CompletedChordAlgebra ℚ (Fin 3)) (Lk : Matrix (Fin k) (Fin k) ℤ) :
    JacobiSeries ℚ Empty :=
  Ring.inverse (unknotFactor Φ 1) ^ (Lk.map ((↑) : ℤ → ℝ)).posInertia *
    Ring.inverse (unknotFactor Φ (-1)) ^ (Lk.map ((↑) : ℤ → ℝ)).negInertia

/-- The surgery formula for a diagram `D` of an arc-and-circle tangle whose last `k` components
carry the matrix `Lk`: for a representative `G` of `χ⁻¹ Z(L^ν ∪ γ)` that is Gaussian along these
components with the matrix `Lk`, `z` is `U₊ ^ (-σ₊) ⊔ U₋ ^ (-σ₋) ⊔ ∫_{π₀(L)} G`. -/
def IsSurgeryValue (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)) (Lk : Matrix (Fin k) (Fin k) ℤ)
    (z : JacobiSeries ℚ (ArcIndex g f)) : Prop :=
  (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
  ∃ G, IsSymmetrizedLift D.closed (D.integralNu Φ Sum.isRight) G ∧
    IsGaussianAlong (Lk.map ((↑) : ℤ → ℚ)) (ofOpenSeries (ArcIndex g f ⊕ Fin k) G) ∧
    z = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ Lk) *
        gaussianIntegralAlong (Lk.map ((↑) : ℤ → ℚ)) (ofOpenSeries (ArcIndex g f ⊕ Fin k) G)

/-- The series `z` is a value of the **Kontsevich–LMO invariant**, symmetrised to `χ⁻¹ Z(B, γ)`,
of the bottom-top q-tangle `(B, γ) = T` in a homology cube with the words `wt` at the top and `wb`
at the bottom: some surgery presentation `(L, γ)` of `T` in the standard cube, `L` with linking
matrix `Lk`, is drawn by a diagram with these words on which the surgery formula
`U₊ ^ (-σ₊) ⊔ U₋ ^ (-σ₋) ⊔ ∫_{π₀(L)} χ⁻¹ Z(L^ν ∪ γ)` gives `z`.

See more: chm-functorial-lmo-invariant p.20
Convention: values are the symmetrised `χ⁻¹ Z(B, γ)`, for bottom-top tangles, the only ones that the source uses; a relation, independence of the presentation being a theorem; negative powers are `Ring.inverse`, `0` for non-units; `Φ` is any series, the source's being an associator, with `U±` units. -/
def IsKontsevichLMOValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) (T : BottomTopTangle g f)
    (wt wb : NonAssocWord Bool) (z : JacobiSeries ℚ (ArcIndex g f)) : Prop :=
  T.toCobordism.IsHomologyCube ∧
  ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ)
    (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)),
    IsSurgeryPresentation S T ∧ IsCircleLinkingMatrix S Lk ∧
    D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S ∧
    D.top = wt ∧ D.bottom = wb ∧ IsSurgeryValue Φ D Lk z

/-- The series `z` is a value of the **unnormalised LMO invariant** in its symmetrised form
`χ⁻¹ Z(M)` of the Lagrangian q-cobordism `M` from `F_g` to `F_f` with the words `w` at the top and
`v` at the bottom: the Kontsevich–LMO invariant of a bottom-top tangle that presents `M`, with the
words `w/(• ↦ (+-))` and `v/(• ↦ (+-))`.

See more: chm-functorial-lmo-invariant p.24
Convention: the value is the symmetrised `χ⁻¹ Z(M)` with which the source works; a relation, independence of the presentation being a theorem; components are numbered by the arcs; stated for every cobordism, words and `Φ`, the source's being Lagrangian, words of lengths `g`, `f`, and an associator. -/
def IsUnnormalizedLMOValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) (w v : NonAssocWord Unit)
    (M : Cobordism g f) (z : JacobiSeries ℚ (ArcIndex g f)) : Prop :=
  ∃ T : BottomTopTangle g f, T.Presents M ∧
    IsKontsevichLMOValue Φ T (bulletWord w) (bulletWord v) z

end FiniteTypeFoundations

end
