/-
The normalised Khovanov complexes of the powers of the full twist.
-/
import Canon.Khovanov.JonesWenzlProjector.CrossingArcs
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.GradedCube
import Mathlib.Algebra.Homology.Double

/-!
# The complexes of the full twists

An elementary braid has one crossing, whose formal complex is a saddle between the turnback and
the identity tangle.  For the crossing whose complex ends at the identity, shifting the end of
the saddle to degree `(0, 0)` puts its start, the turnback, in degree `-1` with shift `-1`.  The complex
of a braid word is the tensor product of those of its letters, and the identity tangle, which
resolves every crossing vertically, then sits in degree `(0, 0)`.

## Main definitions

* `BarNatan.crossingComplex`: the normalised complex of an elementary braid.
* `BarNatan.braidWordComplex`: the normalised complex of a braid word in these crossings.
* `BarNatan.twistComplex R n m`: the complex of `m` full rotations of `n` strands, `m` an
  integer.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R] {n : ℕ}

/-- Formal direct sums of shifted smoothings have binary biproducts, so chain maps between their
complexes have mapping cones. -/
instance hasBinaryBiproducts_mat (k : ℕ) :
    Limits.HasBinaryBiproducts (Mat_ (ShiftedDotted R k)) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

/-- The two smoothings of the crossing whose `1`-smoothing is vertical, with shifts `-1` for the
`0`-smoothing and `0` for the `1`-smoothing, as the content of the hole of `crossingArcs`. -/
noncomputable def holeSmoothing (b : Bool) : ∀ _ : Fin 1, ShiftedDotted R 4 := fun _ =>
  ShiftedDotted.of R (crossingSmoothing true b) (cond b 0 (-1))

/-- The saddle from the `0`-smoothing to the `1`-smoothing, of degree `0` between the shifted
smoothings. -/
noncomputable def holeSaddle : holeSmoothing R false ⟶ holeSmoothing R true := fun _ =>
  ShiftedDotted.homMk R
    (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob true false true)))
    (by
      have h : (DottedCobordism.ofCobordism (crossingCob true false true)).deg = -1 := by
        rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
          degree_crossingCob]
        rfl
      have hm := Cob3Dotl.homMk_mem_homogeneous (R := R)
        (DottedCobordism.ofCobordism (crossingCob true false true))
      rw [h] at hm
      exact hm)

/-- The saddle of the crossing of the strands in the places `i` and `i + 1` among vertical
strands: from the turnback shifted by `-1` to the identity tangle. -/
noncomputable def crossingSaddle (i : ℕ) (h : i + 1 < n) :
    (Mat_.embedding (ShiftedDotted R (n + n))).obj
        (((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).obj
          (holeSmoothing R false)) ⟶
      (Mat_.embedding (ShiftedDotted R (n + n))).obj
        (((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).obj
          (holeSmoothing R true)) :=
  (Mat_.embedding (ShiftedDotted R (n + n))).map
    (((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).map (holeSaddle R))

/-- The **normalised complex `⟨σ⟩ₛ` of an elementary braid**: the Khovanov–Bar-Natan complex of
the crossing of the strands in the places `i` and `i + 1`, counted from `0`, with the degree shift
that goes with one crossing in Rozansky's normalisation (`⟨τ⟩` shifted by `{½, -½, ½}` for each
crossing), in Bar-Natan's degrees.  It is the turnback shifted by `-1`, in degree `-1`, mapped by
the saddle to the identity tangle in degree `0` without shift.

See more: rozansky-infinite-torus-braid p.8
See more: rozansky-infinite-torus-braid p.5
See more: bar-natan-tangles-cobordisms p.8
Convention: (ae1.7) shifted by (ae1.10b1): the end of the saddle gets {0,0,0}, its start {1,-1,1}. In a torus braid's letter that picture is turned, so the start is the turnback, the end the identity, as `P_n = cone(… → id)` needs; q is Bar-Natan's, minus Rozansky's; parity = q mod 2, so no datum. -/
noncomputable def crossingComplex (i : ℕ) (h : i + 1 < n) :
    CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  HomologicalComplex.double (crossingSaddle R i h)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

/-- The complex of an elementary braid is bounded above. -/
theorem boundedAbove_crossingComplex (i : ℕ) (h : i + 1 < n) :
    boundedAbove (crossingComplex R i h) :=
  ⟨0, fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)⟩

/-- The normalised complex of a braid word, together with the fact that it is bounded above. -/
noncomputable def braidWordData :
    List (Fin (n - 1)) → {K : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ // boundedAbove K}
  | [] => ⟨diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)),
      boundedAbove_diagramComplex R _ _⟩
  | i :: w => ⟨stackComplex (Or.inl rfl) (crossingComplex R i (by omega)) (braidWordData w).1
        (boundedAbove_crossingComplex R i (by omega)) (braidWordData w).2,
      boundedAbove_stackComplex _ _ _⟩

/-- The **normalised complex `⟨β⟩ₛ` of a braid word** in the crossings of
`BarNatan.crossingComplex`: the tensor product of the normalised complexes of its letters, the
first on top, and the identity tangle for the empty word.  As each letter carries the shift of one
crossing, this is the Khovanov–Bar-Natan complex of the braid with the degree shift proportional
to its number of crossings, and the resolution of every crossing into vertical strands gives the
identity tangle in degree `0` without shift.

See more: rozansky-infinite-torus-braid p.8
See more: rozansky-infinite-torus-braid p.6
See more: bar-natan-tangles-cobordisms p.24
Convention: the shifted complex of (ae1.10b1) in Bar-Natan's degrees, as for `crossingComplex`; the diagrams are the negative braids, products of elementary negative braids as the source's torus braids are; the first letter is on top. -/
noncomputable def braidWordComplex (w : List (Fin (n - 1))) :
    CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  (braidWordData R w).1

/-- The complex of a braid word is bounded above. -/
theorem boundedAbove_braidWordComplex (w : List (Fin (n - 1))) :
    boundedAbove (braidWordComplex R w) :=
  (braidWordData R w).2

/-- The word `(σ₁ σ₂ ⋯ σₙ₋₁) ^ (n * k)` of the `k`-th power of the full twist, the letters
numbered from `0`. -/
def fullTwistWord (n k : ℕ) : List (Fin (n - 1)) :=
  (List.replicate (n * k) (List.finRange (n - 1))).flatten

/-- The two smoothings of the crossing of the other sign, with the same shifts: `-1` for the
`0`-smoothing, now the vertical one, and `0` for the `1`-smoothing. -/
noncomputable def inverseHoleSmoothing (b : Bool) : ∀ _ : Fin 1, ShiftedDotted R 4 := fun _ =>
  ShiftedDotted.of R (crossingSmoothing false b) (cond b 0 (-1))

/-- The saddle in the hole of the crossing of the other sign. -/
noncomputable def inverseHoleSaddle :
    inverseHoleSmoothing R false ⟶ inverseHoleSmoothing R true := fun _ =>
  ShiftedDotted.homMk R
    (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob false false true)))
    (by
      have h : (DottedCobordism.ofCobordism (crossingCob false false true)).deg = -1 := by
        rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
          degree_crossingCob]
        rfl
      have hm := Cob3Dotl.homMk_mem_homogeneous (R := R)
        (DottedCobordism.ofCobordism (crossingCob false false true))
      rw [h] at hm
      exact hm)

/-- The normalised complex of the inverse of an elementary braid: the same degree shift for one
crossing puts the identity tangle shifted by `-1` in degree `-1`, mapped by the saddle to the
unshifted turnback in degree `0`. -/
noncomputable def inverseCrossingComplex (i : ℕ) (h : i + 1 < n) :
    CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  HomologicalComplex.double
    ((Mat_.embedding (ShiftedDotted R (n + n))).map
      (((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).map (inverseHoleSaddle R)))
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

/-- The complex of the inverse of an elementary braid is bounded above. -/
theorem boundedAbove_inverseCrossingComplex (i : ℕ) (h : i + 1 < n) :
    boundedAbove (inverseCrossingComplex R i h) :=
  ⟨0, fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)⟩

/-- The normalised complex of a word in inverses of elementary braids, the first on top, together
with the fact that it is bounded above. -/
noncomputable def inverseWordData :
    List (Fin (n - 1)) → {K : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ // boundedAbove K}
  | [] => ⟨diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)),
      boundedAbove_diagramComplex R _ _⟩
  | i :: w => ⟨stackComplex (Or.inl rfl) (inverseCrossingComplex R i (by omega))
        (inverseWordData w).1 (boundedAbove_inverseCrossingComplex R i (by omega))
        (inverseWordData w).2,
      boundedAbove_stackComplex _ _ _⟩

/-- The **complex of `m` full rotations of `n` strands**, the torus braid
`(σ₁ σ₂ ⋯ σₙ₋₁) ^ (n * m)` for an integer `m`: its Khovanov–Bar-Natan complex with the degree
shift proportional to its number of crossings.  For `m ≥ 0` the crossings have the sign for which
the resolution of every crossing into vertical strands is the identity tangle in degree `0`
without shift; these are the complexes `C_m` whose limit is the projector.  For `m < 0` the
diagram is the inverse word, of `(-m) n (n - 1)` crossings of the other sign, and that resolution
has degree and shift `m n (n - 1)`.

Convention: the shift proportional to the crossing number, crossing by crossing, in Bar-Natan's degrees (quantum degrees are minus the source's); the parity then equals the quantum degree mod 2, so it is not carried. `m ≥ 0` turns the way of the source's directed system.

See more: rozansky-infinite-torus-braid p.8
See more: rozansky-infinite-torus-braid p.6 -/
noncomputable def twistComplex (n : ℕ) : ℤ → CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ
  | .ofNat k => braidWordComplex R (fullTwistWord n k)
  | .negSucc k => (inverseWordData R (fullTwistWord n (k + 1)).reverse).1

/-- For a natural number of rotations it is the complex of the word of that power of the full
twist. -/
theorem twistComplex_natCast (n k : ℕ) :
    twistComplex R n k = braidWordComplex R (fullTwistWord n k) :=
  rfl

end BarNatan
