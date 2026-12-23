/-
Tests for `Knot.IsSphereSeifertMatrix`.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.LatticeDiscsSeifert
import Canon.Lemmas.Knot.PlaneAnnulusDisc
import Canon.Lemmas.Knot.SeifertNormalComponents
import Canon.Lemmas.Knot.SeifertTwoBoundary
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.Lemmas.FurtherProofs.NonReversible.SeifertForm

/-!
# Tests for Seifert matrices of links in the 3-sphere

* Oriented surfaces.  The connected oriented surfaces with boundary a link are those of
  `Knot.IsSeifertMatrix`, and for a knot there are no others.  The flat disc of the unknot is one
  with the upward normal field and is not one with the downward field.  The `n` flat discs
  spanned by the trivial link with `n` components form one, which is not connected for `n = 2`;
  with the downward field they do not.  The positive normal field is determined on the surface,
  and small push-offs along it do not meet the surface.
* The Seifert form of a surface.  On a connected oriented surface, the matrices are those
  congruent, by an integer matrix of determinant `1` or `-1`, to the matrices read off closed
  curves as in `Knot.IsSeifertMatrix`.  So the flat disc has the empty matrices only, the flat
  annulus the `1 × 1` zero matrix only, the band with one full twist the matrix `(-1)` only, and
  the matrices of the torus with one hole have size two and `det (S - Sᵀ) = 1`.  The union of
  `n` discs, which is not connected for `n ≥ 2`, has the empty matrices only, and the union of
  the flat annulus and a disc in its hole has the `1 × 1` zero matrix only.  There is a surface with
  boundary a knot for which the transpose of a matrix of the form is none.
* Seifert matrices of links.  A Seifert matrix of a link of `ℝ³` with at least one component is
  a Seifert matrix of its image in the 3-sphere; for a knot, the Seifert matrices are the
  matrices congruent to the Seifert matrices of any knot of `ℝ³` that represents it.  For a link,
  those read off connected surfaces are the matrices congruent to the Seifert matrices of the links
  of `ℝ³` that represent it.  Seifert matrices are isotopy invariant, and a matrix congruent to a
  Seifert matrix is one.
* Examples: the unknot has the empty Seifert matrix, the matrix with rows `0, 0` and `-1, 0`,
  from a torus with one hole, and the congruent matrix with rows `0, 0` and `-1, -1`; so has the
  great circle through the pole.  The Hopf link of the band with one full twist has the matrix
  `(-1)`, its mirror image the matrix `(1)`.  The trivial link with `n` components has the empty
  Seifert matrix, from `n` discs; for `n = 2` no connected surface gives it.
* Knots.  Every knot has a Seifert matrix.  For a Seifert matrix `S` of a knot,
  `det (S - Sᵀ) = 1`, the size is even and at least twice the genus, size twice the genus occurs,
  the empty matrix occurs exactly for genus zero, a symmetric matrix of positive size does not
  occur, and the transpose is a Seifert matrix of the reverse knot.
* The Alexander polynomial.  For a Seifert matrix `S` of a knot `K`,
  `det (t^{1/2} S - t^{-1/2} Sᵀ)` is the Conway-normalised Alexander polynomial of `K`.  So the
  matrix with rows `-1, 1` and `0, -1` is not a Seifert matrix of the unknot, the trefoil has no
  empty Seifert matrix, and no matrix is a Seifert matrix of both the unknot and the trefoil.
-/

namespace Knot

open scoped Manifold ContDiff Topology
open Metric

/-! ### Congruent matrices -/

/-- A congruence `S ↦ Pᵀ S P` by an integer matrix of determinant `1` or `-1` does not change the
determinant of `S - Sᵀ`. -/
theorem det_congr_sub_transpose {r : ℕ} (S P : Matrix (Fin r) (Fin r) ℤ) (hP : IsUnit P.det) :
    (P.transpose * S * P - (P.transpose * S * P).transpose).det = (S - S.transpose).det := by
  have e : P.transpose * S * P - (P.transpose * S * P).transpose =
      P.transpose * (S - S.transpose) * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hsq : P.det * P.det = 1 := by
    rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [h1] <;> norm_num
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (S - S.transpose).det * hsq

/-- A congruence `S ↦ Pᵀ S P` by an integer matrix of determinant `1` or `-1` does not change the
Laurent polynomial `det (t^{1/2} S - t^{-1/2} Sᵀ)`. -/
theorem det_seifert_congr_of_isUnit {r : ℕ} (S P : Matrix (Fin r) (Fin r) ℤ)
    (hP : IsUnit P.det) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
          (P.transpose * S * P).map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          (P.transpose * S * P).transpose.map LaurentPolynomial.C).det =
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det := by
  have hsq : P.transpose.det ^ 2 = 1 := by
    rw [Matrix.det_transpose]
    rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [h1] <;> norm_num
  have key := Matrix.det_seifert_congr P.transpose S
  rw [Matrix.transpose_transpose, hsq, map_one, one_mul] at key
  exact key

/-- An integer matrix of determinant `1` or `-1` has a two-sided inverse with integer entries,
whose determinant is again `1` or `-1`. -/
theorem exists_mul_eq_one_of_isUnit_det {r : ℕ} {P : Matrix (Fin r) (Fin r) ℤ}
    (hP : IsUnit P.det) :
    ∃ Q : Matrix (Fin r) (Fin r) ℤ, P * Q = 1 ∧ Q * P = 1 ∧ IsUnit Q.det :=
  ⟨P⁻¹, Matrix.mul_nonsing_inv P hP, Matrix.nonsing_inv_mul P hP,
    Matrix.isUnit_nonsing_inv_det P hP⟩

/-! ### Oriented surfaces -/

/-- A connected oriented surface whose boundary is a link with at least one component, as in
`Knot.IsSeifertMatrix`, is an oriented surface in the present sense. -/
theorem IsSeifertMatrix.IsOrientedSurface.isSphereOrientedSurface {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    IsSphereSeifertMatrix.IsOrientedSurface L F ν := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hc : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  exact ⟨⟨hc, hint, hedge, fun p hp => ⟨g, n, hn, hg.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)⟩⟩, hν, hunit, ho⟩

/-- For a knot, the oriented surfaces are the connected oriented surfaces of
`Knot.IsSeifertMatrix`: a Seifert surface of a knot is connected. -/
theorem isSphereOrientedSurface_knot_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSphereSeifertMatrix.IsOrientedSurface K F ν ↔ IsSeifertMatrix.IsOrientedSurface K F ν :=
  ⟨fun h => ⟨h.1.exists_isOfType_of_knot, h.1.2.1, h.1.2.2.1, h.2⟩,
    fun h => h.isSphereOrientedSurface one_pos⟩

/-- **Connected surfaces of links.**  The connected oriented surfaces with boundary a link with at
least one component are the oriented surfaces of `Knot.IsSeifertMatrix`. -/
theorem isSphereOrientedSurface_iff_of_isConnected {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsConnected F) (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSphereSeifertMatrix.IsOrientedSurface L F ν ↔ IsSeifertMatrix.IsOrientedSurface L F ν := by
  refine ⟨fun h => ⟨?_, h.1.2.1, h.1.2.2.1, h.2⟩, fun h => h.isSphereOrientedSurface hn⟩
  exact IsOrientedSpan.exists_isOfType_link (L := L) (ν := ν)
    ⟨h.1.1, hF, h.1.2.1, h.1.2.2.1, h.2.1.continuous.continuousOn, h.2.2.1,
      fun γ w hγ hw => (h.2.2.2 γ w hγ hw).1⟩

/-- The flat disc with the upward unit normal field is an oriented surface with boundary the
standard unknot, which runs counterclockwise seen from above. -/
theorem isSphereOrientedSurface_unknot_planeDisc :
    IsSphereSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
  isOrientedSeifertSurface_unknot_planeDisc.isSphereOrientedSurface one_pos

/-- With the downward unit normal field, the flat disc is not an oriented surface with boundary
the standard unknot: its oriented boundary is then the clockwise circle. -/
theorem not_isSphereOrientedSurface_unknot_planeDisc_downward :
    ¬ IsSphereSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) := fun h =>
  not_isOrientedSeifertSurface_unknot_planeDisc_downward
    ((isSphereOrientedSurface_knot_iff _ _ _).1 h)

/-- **A surface that is not connected.**  The union of the `n` flat discs of radius `1/4` about
the points `(i, 0, 0)`, `i < n`, with the upward unit normal field, is an oriented surface whose
oriented boundary is the trivial link with `n` components. -/
theorem isSphereOrientedSurface_trivialLink_latticeDiscs (n : ℕ) :
    IsSphereSeifertMatrix.IsOrientedSurface (trivialLink n) (latticeDiscs n)
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  refine ⟨⟨isCompact_latticeDiscs n, fun p hp => isSurfaceAt_latticeDiscs hp,
    fun p hp => isSurfaceWithEdgeAt_latticeDiscs hp, ?_⟩, contDiff_const, fun p _ => by simp,
    fun γ w hγ hw => latticeDiscs_velocity hγ hw⟩
  rintro p ⟨hp2, i, hpi⟩
  exact ⟨0, 1, one_pos, (isOfType_latticeDisc i).of_homeomorph
    (Homeomorph.setCongr (connectedComponentIn_latticeDiscs i ⟨hp2, hpi⟩).symm)⟩

/-- The two discs spanned by the trivial link with two components are not connected, so they are
not an oriented surface in the sense of `Knot.IsSeifertMatrix`, whatever the normal field. -/
theorem not_isOrientedSeifertSurface_trivialLink_two_latticeDiscs
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSeifertMatrix.IsOrientedSurface (trivialLink 2) (latticeDiscs 2) ν := by
  rintro ⟨⟨g, hg⟩, -⟩
  exact not_isPreconnected_latticeDiscs_two
    (isConnected_iff_connectedSpace.2 hg.connectedSpace).isPreconnected

/-- With the downward unit normal field, the discs spanned by the trivial link are not an
oriented surface with oriented boundary the trivial link: a curve that enters the first disc
along a radius has a negative determinant with the normal and the velocity of the link. -/
theorem not_isSphereOrientedSurface_trivialLink_latticeDiscs_downward {n : ℕ} (hn : 0 < n) :
    ¬ IsSphereSeifertMatrix.IsOrientedSurface (trivialLink n) (latticeDiscs n)
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) := by
  rintro ⟨-, -, -, h⟩
  have hmem : ∀ s : ℝ, 0 ≤ s → (1 / 4 : ℝ) • radialCurve s ∈ latticeDiscs n := by
    intro s hs
    obtain ⟨h2, h1⟩ := radialCurve_mem_planeDisc s hs
    refine ⟨by simp [h2], ⟨0, hn⟩, ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_zero, sub_zero]
    nlinarith
  have hder : HasDerivWithinAt (fun s : ℝ => (1 / 4 : ℝ) • radialCurve s)
      ((1 / 4 : ℝ) • -EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.Ici 0) 0 :=
    hasDerivWithinAt_radialCurve.const_smul (1 / 4 : ℝ)
  have h0 : (1 / 4 : ℝ) • radialCurve 0 = trivialLink n ⟨0, hn⟩ 0 := by
    ext j
    fin_cases j <;> simp [radialCurve, trivialLink_apply, latticeCircle]
  have h1 := (h _ _ hmem hder).2 ⟨0, hn⟩ 0 h0
  rw [det_single_two_deriv_trivialLink] at h1
  simp at h1
  linarith

/-- **The normal field is no choice.**  The positive unit normal field of an oriented surface is
determined on the surface, connected or not: two vector fields that make the same set an
oriented surface with the same oriented boundary agree at its points, since every component of
the surface has a boundary circle, where the direction of the link fixes the side. -/
theorem IsSphereSeifertMatrix.IsOrientedSurface.normal_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSphereSeifertMatrix.IsOrientedSurface L F ν)
    (h₂ : IsSphereSeifertMatrix.IsOrientedSurface L F ν₂)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : ν p = ν₂ p :=
  normal_eq_of_orientedSurface_of_inter_nonempty h.1.2.1 h.1.2.2.1
    h.2.1.continuous.continuousOn h₂.2.1.continuous.continuousOn h.2.2.1 h₂.2.2.1 h.2.2.2
    h₂.2.2.2 hp (h.1.nonempty_connectedComponentIn_inter_carrier hp)

/-- A small push-off of an oriented surface along its positive normal field does not meet the
surface, whether the surface is connected or not: for every small enough `ε > 0`, no point
`p + ε • ν p` with `p` in the surface lies in the surface.  So a closed curve of the surface does
not meet the push-off of another one, and their linking number is defined. -/
theorem IsSphereSeifertMatrix.IsOrientedSurface.eventually_pushOff_notMem {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSphereSeifertMatrix.IsOrientedSurface L F ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F, p + ε • ν p ∉ F :=
  eventually_forall_add_smul_notMem h.1.1 h.1.2.1 h.1.2.2.1 h.2.1.continuous.continuousOn
    h.2.2.1 fun γ w hγ hw => (h.2.2.2 γ w hγ hw).1

/-- The entries of a matrix of the Seifert form do not depend on the size of the push-off: for
two smooth closed curves `a`, `b` of an oriented surface, in the same component or not, the
linking number of `a` with the push-off of `b` by `ε` along the positive normal field is the
same for all small enough `ε > 0`. -/
theorem IsSphereSeifertMatrix.IsOrientedSurface.exists_eventually_curveLinkingNumber_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSphereSeifertMatrix.IsOrientedSurface L F ν) {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hpa : Function.Periodic a (2 * Real.pi))
    (hpb : Function.Periodic b (2 * Real.pi)) (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∃ m : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber a (fun t => b t + ε • ν (b t)) = m :=
  exists_eventually_curveLinkingNumber_add_smul_eq h.2.1 h.eventually_pushOff_notMem ha hb hpa
    hpb haF hbF

/-! ### The Seifert form of a surface -/

/-- The matrices of the Seifert form of a surface depend on the vector field along which curves
are pushed off only through its values on the surface. -/
theorem IsSphereSeifertMatrix.onSurface_congr_normal {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : ∀ p ∈ F, ν p = ν₂ p)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface F ν S ↔ IsSphereSeifertMatrix.OnSurface F ν₂ S := by
  have key : ∀ μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ F, μ₁ p = μ₂ p) → IsSphereSeifertMatrix.OnSurface F μ₁ S →
        IsSphereSeifertMatrix.OnSurface F μ₂ S := by
    rintro μ₁ μ₂ h12 ⟨a, S₀, P, ha, hb, hS, hP, hSP⟩
    refine ⟨a, S₀, P, ha, hb, hS.mono fun ε hε k l => ?_, hP, hSP⟩
    have e : (fun t : ℝ => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • μ₂ (a l (Circle.exp t))) =
        fun t : ℝ => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • μ₁ (a l (Circle.exp t)) := by
      funext t
      rw [h12 _ (a l (Circle.exp t)).2]
    rw [e]
    exact hε k l
  exact ⟨key ν ν₂ h, key ν₂ ν fun p hp => (h p hp).symm⟩

/-- On a path connected surface, a matrix read off closed curves whose classes form a basis of
the abelianised fundamental group, as in `Knot.IsSeifertMatrix`, is a matrix of the Seifert
form in the present sense. -/
theorem IsSeifertMatrix.OnSurface.isSphereOnSurface {F : Set (EuclideanSpace ℝ (Fin 3))}
    [PathConnectedSpace F] {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix.OnSurface F ν S) :
    IsSphereSeifertMatrix.OnSurface F ν S := by
  obtain ⟨x₁, a, b, hsm, hrep, hOf⟩ := h
  exact ⟨a, S, 1, hsm, fun x₀ => FundamentalGroup.exists_basis_joined_of_basis a b hrep x₀, hOf,
    by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- **Change of basis.**  If `S` is a matrix of the Seifert form of a surface and `P` is an
integer matrix of determinant `1` or `-1`, then `Pᵀ S P`, the matrix of the form in the basis
with the columns of `P` as coordinates, is a matrix of the Seifert form too. -/
theorem IsSphereSeifertMatrix.OnSurface.congr {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSphereSeifertMatrix.OnSurface F ν S)
    {P : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) :
    IsSphereSeifertMatrix.OnSurface F ν (P.transpose * S * P) := by
  obtain ⟨a, S₀, Q, hsm, hb, hS₀, hQ, rfl⟩ := h
  refine ⟨a, S₀, Q * P, hsm, hb, hS₀, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hQ.mul hP
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Connected surfaces.**  On a path connected surface, the matrices of the Seifert form are
the matrices congruent, by an integer matrix of determinant `1` or `-1`, to the matrices read
off closed curves whose classes form a basis of the abelianised fundamental group at one base
point, as in `Knot.IsSeifertMatrix`. -/
theorem isSphereSeifertMatrixOn_iff_of_pathConnectedSpace {F : Set (EuclideanSpace ℝ (Fin 3))}
    [PathConnectedSpace F] (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface F ν S ↔
      ∃ S₀ P : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix.OnSurface F ν S₀ ∧ IsUnit P.det ∧
        S = P.transpose * S₀ * P := by
  constructor
  · rintro ⟨a, S₀, P, hsm, hb, hS₀, hP, rfl⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty F)
    obtain ⟨b, hb'⟩ := hb x₀
    obtain ⟨b', hb''⟩ := FundamentalGroup.exists_basis_of_basis_joined a b hb'
    exact ⟨S₀, P, ⟨x₀, a, b', hsm, hb'', hS₀⟩, hP, rfl⟩
  · rintro ⟨S₀, P, h, hP, rfl⟩
    exact h.isSphereOnSurface.congr hP

/-- A connected oriented surface bounded by a link is path connected. -/
theorem IsSeifertMatrix.IsOrientedSurface.pathConnectedSpace {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) : PathConnectedSpace F := by
  obtain ⟨⟨g, hg⟩, hint, hedge, -⟩ := h
  have : ConnectedSpace F := hg.connectedSpace
  exact pathConnectedSpace_of_surface hint hedge

/-- **The flat disc.**  The matrices of the Seifert form of the flat disc are the empty
matrices: the first homology of the disc is trivial. -/
theorem isSphereSeifertMatrixOn_planeDisc_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔ r = 0 := by
  have := isOrientedSeifertSurface_unknot_planeDisc.pathConnectedSpace
  rw [isSphereSeifertMatrixOn_iff_of_pathConnectedSpace]
  constructor
  · rintro ⟨S₀, P, h, -⟩
    exact (isSeifertMatrixOn_planeDisc_iff _ S₀).1 h
  · rintro rfl
    exact ⟨S, 1, (isSeifertMatrixOn_planeDisc_iff _ S).2 rfl,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- **The flat annulus.**  The matrices of the Seifert form of the flat annulus, pushed off
upwards, are exactly the `1 × 1` zero matrix. -/
theorem isSphereSeifertMatrixOn_planeAnnulus_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔ r = 1 ∧ ∀ i j, S i j = 0 := by
  have := isOrientedSeifertSurface_annulusLink_planeAnnulus.pathConnectedSpace
  rw [isSphereSeifertMatrixOn_iff_of_pathConnectedSpace]
  constructor
  · rintro ⟨S₀, P, h, -, rfl⟩
    obtain ⟨rfl, h0⟩ := (isSeifertMatrixOn_planeAnnulus_iff S₀).1 h
    have hS₀ : S₀ = 0 := Matrix.ext h0
    refine ⟨rfl, fun i j => ?_⟩
    rw [hS₀, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  · rintro ⟨rfl, h0⟩
    exact ⟨S, 1, (isSeifertMatrixOn_planeAnnulus_iff S).2 ⟨rfl, h0⟩,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- **The band with one full twist.**  The matrices of the Seifert form of the twisted band are
exactly the `1 × 1` matrix with entry `-1`: a change of basis of a group of rank one does not
change the matrix, so the sign of the Seifert form is determined. -/
theorem isSphereSeifertMatrixOn_twistedBand_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface twistedBand bandNormal S ↔ r = 1 ∧ ∀ i j, S i j = -1 := by
  have := isOrientedSeifertSurface_bandLink_twistedBand.pathConnectedSpace
  rw [isSphereSeifertMatrixOn_iff_of_pathConnectedSpace]
  constructor
  · rintro ⟨S₀, P, h, hP, rfl⟩
    obtain ⟨rfl, h0⟩ := (isSeifertMatrixOn_twistedBand_iff S₀).1 h
    refine ⟨rfl, fun i j => ?_⟩
    have hsq : P 0 0 * P 0 0 = 1 := by
      rw [Matrix.det_unique] at hP
      rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [show (default : Fin 1) = 0 from rfl] at h1 <;>
        rw [h1] <;> norm_num
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, h0 0 0]
    linear_combination -hsq
  · rintro ⟨rfl, h0⟩
    exact ⟨S, 1, (isSeifertMatrixOn_twistedBand_iff S).2 ⟨rfl, h0⟩,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- **The torus with one hole.**  The matrix with rows `0, 0` and `-1, 0` is a matrix of the
Seifert form of the torus with one hole, in the basis of its longitude and its meridian, and so
is the matrix with rows `0, 0` and `-1, -1`, in the basis of the longitude and the sum of the
two curves. -/
theorem isSphereSeifertMatrixOn_handleSurface :
    IsSphereSeifertMatrix.OnSurface handleSurface handleNormal !![0, 0; -1, 0] ∧
      IsSphereSeifertMatrix.OnSurface handleSurface handleNormal !![0, 0; -1, -1] := by
  have := isOrientedSeifertSurface_unknot_handleSurface.pathConnectedSpace
  have h := isSeifertMatrixOn_handleSurface.isSphereOnSurface
  refine ⟨h, ?_⟩
  have hP : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [Matrix.det_fin_two_of]
    norm_num
  have e : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![0, 0; -1, 0] *
      !![1, 1; 0, 1] = !![0, 0; -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e]
  exact h.congr hP

/-- **The order of the two arguments matters.**  There are an oriented surface with boundary a knot
and a matrix of its Seifert form `(x, y) ↦ lk (x, y⁺)` whose transpose, a matrix of the form
`(x, y) ↦ lk (y, x⁺)`, is none. -/
theorem exists_onSurface_not_transpose :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℕ)
      (S : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix.IsOrientedSurface k F ν ∧
        IsSphereSeifertMatrix.OnSurface F ν S ∧
        ¬ IsSphereSeifertMatrix.OnSurface F ν S.transpose := by
  obtain ⟨k, F, ν, r, S, hF, hS, hne⟩ :=
    FurtherProofs.NonReversible.exists_forall_onSurface_ne_congr_transpose
  have := hF.pathConnectedSpace
  refine ⟨k, F, ν, r, S, hF.isSphereOrientedSurface one_pos, hS.isSphereOnSurface, fun h => ?_⟩
  obtain ⟨S₀, P, h₀, hP, e⟩ := (isSphereSeifertMatrixOn_iff_of_pathConnectedSpace _ _).1 h
  refine hne S₀ P h₀ hP ?_
  rw [← S.transpose_transpose, e]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Every matrix `S` of the Seifert form of the torus with one hole has size two and
`det (S - Sᵀ) = 1`, the determinant of the intersection form; so it is not symmetric, and the
zero matrix is not one. -/
theorem IsSphereSeifertMatrix.OnSurface.size_and_det_handleSurface {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSphereSeifertMatrix.OnSurface handleSurface handleNormal S) :
    r = 2 ∧ (S - S.transpose).det = 1 ∧ S ≠ S.transpose := by
  have := isOrientedSeifertSurface_unknot_handleSurface.pathConnectedSpace
  obtain ⟨S₀, P, h₀, hP, rfl⟩ := (isSphereSeifertMatrixOn_iff_of_pathConnectedSpace _ _).1 h
  obtain rfl := h₀.size_handleSurface
  have hdet : (P.transpose * S₀ * P - (P.transpose * S₀ * P).transpose).det = 1 := by
    rw [det_congr_sub_transpose S₀ P hP]
    exact h₀.det_sub_transpose_handleSurface
  refine ⟨rfl, hdet, fun hsym => ?_⟩
  rw [← hsym, sub_self] at hdet
  simp at hdet

/-- **Discs.**  The matrices of the Seifert form of the union of the `n` flat discs spanned by
the trivial link, a surface with `n` components, are the empty matrices, whatever the normal
field: every component has trivial first homology. -/
theorem isSphereSeifertMatrixOn_latticeDiscs_iff (n : ℕ)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface (latticeDiscs n) ν S ↔ r = 0 := by
  constructor
  · rintro ⟨a, S₀, P, -, hb, -⟩
    by_contra hr
    obtain ⟨b, -⟩ := hb (a ⟨0, Nat.pos_of_ne_zero hr⟩ 1)
    have := subsingleton_abelianization_latticeDiscs (a ⟨0, Nat.pos_of_ne_zero hr⟩ 1)
    exact b.ne_zero ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Joined.refl _⟩ (Subsingleton.elim _ _)
  · rintro rfl
    refine ⟨fun i => i.elim0, S, 1, fun i => i.elim0, fun x₀ => ?_,
      Filter.Eventually.of_forall fun _ i => i.elim0, by rw [Matrix.det_one]; exact isUnit_one,
      by simp⟩
    have := subsingleton_abelianization_latticeDiscs x₀
    exact ⟨Module.Basis.empty _, fun i => i.1.elim0⟩

/-- The `1 × 1` zero matrix is not a matrix of the Seifert form of two discs: a closed curve of
one of the discs is not part of a basis of the first homology. -/
theorem not_isSphereSeifertMatrixOn_latticeDiscs_two_zero :
    ¬ IsSphereSeifertMatrix.OnSurface (latticeDiscs 2)
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  fun h => one_ne_zero ((isSphereSeifertMatrixOn_latticeDiscs_iff 2 _ _).1 h)

/-- **A surface with two components.**  The matrices of the Seifert form of the union of the
flat annulus and the flat disc of radius `1/4` about the origin, which lies in the hole of the
annulus, pushed off upwards, are exactly the `1 × 1` zero matrix.  The first homology of the
union is the sum of that of the annulus, of rank one, and that of the disc, which is trivial,
and the unit circle has linking number `0` with its vertical translates. -/
theorem isSphereSeifertMatrixOn_planeAnnulus_union_latticeDisc_iff {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix.OnSurface (planeAnnulus ∪ latticeDisc 0)
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔ r = 1 ∧ ∀ i j, S i j = 0 := by
  constructor
  · rintro ⟨a, S₀, P, hsm, hb, hS₀, -, rfl⟩
    obtain rfl : r = 1 := eq_one_of_forall_basis_planeAnnulus_union_latticeDisc a
      fun x₀ => let ⟨b, _⟩ := hb x₀; ⟨b⟩
    obtain ⟨ε, hε, hpos⟩ := (hS₀.and self_mem_nhdsWithin).exists
    have hpos' : (0 : ℝ) < ε := hpos
    have hS₀' : S₀ = 0 := by
      ext i j
      rw [Subsingleton.elim j i, hε i i]
      exact curveLinkingNumber_add_vertical ((hsm i).of_le (by exact_mod_cast le_top))
        (fun t => (a i (Circle.exp t)).2.elim (fun h => h.1) fun h => h.1) hpos'.ne'
    refine ⟨rfl, fun i j => ?_⟩
    rw [hS₀', Matrix.mul_zero, Matrix.zero_mul]
    rfl
  · rintro ⟨rfl, h0⟩
    have e : (fun t : ℝ => ((annulusUnionInclusion.comp annulusCore) (Circle.exp t) :
        EuclideanSpace ℝ (Fin 3))) = unknotCurve := funext annulusCore_exp
    refine ⟨fun _ => annulusUnionInclusion.comp annulusCore, 0, 1, fun _ => ?_,
      fun x₀ => exists_basis_annulusCore_union x₀, ?_,
      by rw [Matrix.det_one]; exact isUnit_one, ?_⟩
    · rw [e]
      exact contDiff_unknotCurve
    · filter_upwards [self_mem_nhdsWithin] with ε hε i j
      have hpos : (0 : ℝ) < ε := hε
      exact (curveLinkingNumber_add_vertical
        (c := fun t : ℝ => ((annulusUnionInclusion.comp annulusCore) (Circle.exp t) :
          EuclideanSpace ℝ (Fin 3)))
        (by
          rw [e]
          exact contDiff_unknotCurve.of_le (by exact_mod_cast le_top))
        (fun t => (annulusCore (Circle.exp t)).2.1) hpos.ne').symm
    · ext i j
      simp [h0 i j]

/-! ### Seifert matrices of links -/

/-- **Seifert matrices of links of `ℝ³`.**  A Seifert matrix of a link of `ℝ³` with at least one
component, read off a connected Seifert surface as in `Knot.IsSeifertMatrix`, is a Seifert
matrix of the image of the link in the 3-sphere. -/
theorem IsSeifertMatrix.isSphereSeifertMatrix {n r : ℕ} (hn : 0 < n)
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix k S) : IsSphereSeifertMatrix k.toSphere S := by
  obtain ⟨F, ν, hF, hOn⟩ := hS
  have := hF.pathConnectedSpace
  exact ⟨k, F, ν, Link.IsotopicB.refl _, hF.isSphereOrientedSurface hn, hOn.isSphereOnSurface⟩

/-- **Seifert matrices are isotopy invariant.**  A Seifert matrix of a link of the 3-sphere is
a Seifert matrix of every link isotopic to it. -/
theorem IsSphereSeifertMatrix.of_isotopic {n r : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix L S) :
    IsSphereSeifertMatrix L' S := by
  obtain ⟨k, F, ν, hk, hkS⟩ := hS
  exact ⟨k, F, ν, h.symm.trans hk, hkS⟩

/-- Isotopic links of the 3-sphere have the same Seifert matrices. -/
theorem isSphereSeifertMatrix_iff_of_isotopic {n r : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (S : Matrix (Fin r) (Fin r) ℤ) : IsSphereSeifertMatrix L S ↔ IsSphereSeifertMatrix L' S :=
  ⟨IsSphereSeifertMatrix.of_isotopic h, IsSphereSeifertMatrix.of_isotopic h.symm⟩

/-- **Change of basis.**  A matrix congruent to a Seifert matrix of a link, by an integer matrix
of determinant `1` or `-1`, is a Seifert matrix of the link: it is the matrix of the Seifert
form of the same surface in another basis of its first homology. -/
theorem IsSphereSeifertMatrix.congr {n r : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix L S) {P : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) :
    IsSphereSeifertMatrix L (P.transpose * S * P) := by
  obtain ⟨k, F, ν, hk, hF, hOn⟩ := hS
  exact ⟨k, F, ν, hk, hF, hOn.congr hP⟩

/-- Congruent matrices are Seifert matrices of the same links: if `P` is an integer matrix of
determinant `1` or `-1`, then `Pᵀ S P` is a Seifert matrix of a link exactly when `S` is. -/
theorem isSphereSeifertMatrix_congr_iff {n r : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (S : Matrix (Fin r) (Fin r) ℤ)
    {P : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) :
    IsSphereSeifertMatrix L (P.transpose * S * P) ↔ IsSphereSeifertMatrix L S := by
  refine ⟨fun h => ?_, fun h => h.congr hP⟩
  obtain ⟨Q, hPQ, -, hQ⟩ := exists_mul_eq_one_of_isUnit_det hP
  have e : Q.transpose * (P.transpose * S * P) * Q = S := by
    calc Q.transpose * (P.transpose * S * P) * Q = (P * Q).transpose * S * (P * Q) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S := by rw [hPQ]; simp
  rw [← e]
  exact h.congr hQ

/-- Being a Seifert matrix does not depend on a choice of normal field: `S` is a Seifert matrix
of `L` exactly when, for some link `k` of `ℝ³` whose image is isotopic to `L` and some set `F`
that is an oriented surface with oriented boundary `k` for some vector field, `S` is a matrix of
the Seifert form of `F` pushed off along every vector field that makes `F` such a surface. -/
theorem isSphereSeifertMatrix_iff_forall_normal {n r : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix L S ↔
      ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3))),
        L.IsotopicB k.toSphere ∧ (∃ ν, IsSphereSeifertMatrix.IsOrientedSurface k F ν) ∧
          ∀ ν, IsSphereSeifertMatrix.IsOrientedSurface k F ν →
            IsSphereSeifertMatrix.OnSurface F ν S := by
  constructor
  · rintro ⟨k, F, ν, hk, hF, hS⟩
    exact ⟨k, F, hk, ⟨ν, hF⟩, fun ν₂ hF₂ =>
      (IsSphereSeifertMatrix.onSurface_congr_normal (fun p hp => hF.normal_eq hF₂ hp) S).1 hS⟩
  · rintro ⟨k, F, hk, ⟨ν, hF⟩, hS⟩
    exact ⟨k, F, ν, hk, hF, hS ν hF⟩

/-- **Knots.**  Let the knot `K` of the 3-sphere be isotopic to the image of the knot `k` of
`ℝ³`.  The Seifert matrices of `K` are the matrices congruent, by an integer matrix of
determinant `1` or `-1`, to the Seifert matrices of `k` in the sense of `Knot.IsSeifertMatrix`,
which are read off closed curves of a Seifert surface: a Seifert surface of a knot is
connected, and the matrices do not depend on the knot of `ℝ³` that represents `K`. -/
theorem isSphereSeifertMatrix_knot_iff
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB k.toSphere) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix K S ↔
      ∃ S₀ P : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix k S₀ ∧ IsUnit P.det ∧
        S = P.transpose * S₀ * P := by
  constructor
  · rintro ⟨k', F, ν, hk', ⟨hF, hν, hunit, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩
    exact ⟨S₀, P, (isSeifertMatrix_of_curves hF hν hunit ho hsm hb hS₀).of_isotopic
      (Link.isotopic_of_isotopic_toSphere_both hk' h), hP, rfl⟩
  · rintro ⟨S₀, P, hS₀, hP, rfl⟩
    exact ((hS₀.isSphereSeifertMatrix one_pos).of_isotopic h.symm).congr hP

/-- **The usual Seifert matrices of links.**  For a link with at least one component, the Seifert
matrices read off connected surfaces are those congruent to the Seifert matrices, in the sense of
`Knot.IsSeifertMatrix`, of the links of `ℝ³` that represent it. -/
theorem exists_isConnected_onSurface_iff {n r : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (S : Matrix (Fin r) (Fin r) ℤ) :
    (∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
        (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), IsConnected F ∧
        L.IsotopicB k.toSphere ∧ IsSphereSeifertMatrix.IsOrientedSurface k F ν ∧
          IsSphereSeifertMatrix.OnSurface F ν S) ↔
      ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (S₀ P : Matrix (Fin r) (Fin r) ℤ),
        L.IsotopicB k.toSphere ∧ IsSeifertMatrix k S₀ ∧ IsUnit P.det ∧
          S = P.transpose * S₀ * P := by
  constructor
  · rintro ⟨k, F, ν, hF, hk, ho, hS⟩
    have ho' := (isSphereOrientedSurface_iff_of_isConnected hn k hF ν).1 ho
    have := ho'.pathConnectedSpace
    obtain ⟨S₀, P, h, hP, e⟩ := (isSphereSeifertMatrixOn_iff_of_pathConnectedSpace ν S).1 hS
    exact ⟨k, S₀, P, hk, ⟨F, ν, ho', h⟩, hP, e⟩
  · rintro ⟨k, S₀, P, hk, ⟨F, ν, ho, h⟩, hP, e⟩
    have := ho.pathConnectedSpace
    exact ⟨k, F, ν, isConnected_iff_connectedSpace.2 inferInstance, hk,
      ho.isSphereOrientedSurface hn,
      (isSphereSeifertMatrixOn_iff_of_pathConnectedSpace ν S).2 ⟨S₀, P, h, hP, e⟩⟩

/-! ### Examples -/

/-- The empty matrix is a Seifert matrix of the unknot of the 3-sphere, from a disc. -/
theorem isSphereSeifertMatrix_unknot (S : Matrix (Fin 0) (Fin 0) ℤ) :
    IsSphereSeifertMatrix unknot.toSphere S :=
  (isSeifertMatrix_unknot S).isSphereSeifertMatrix one_pos

/-- The matrix with rows `0, 0` and `-1, 0` is a Seifert matrix of the unknot of the 3-sphere,
from a torus with one hole, and so is the congruent matrix with rows `0, 0` and `-1, -1`, the
matrix of the same Seifert form in another basis. -/
theorem isSphereSeifertMatrix_unknot_genus_one :
    IsSphereSeifertMatrix unknot.toSphere !![0, 0; -1, 0] ∧
      IsSphereSeifertMatrix unknot.toSphere !![0, 0; -1, -1] :=
  ⟨⟨unknot, handleSurface, handleNormal, Link.IsotopicB.refl _,
      isOrientedSeifertSurface_unknot_handleSurface.isSphereOrientedSurface one_pos,
      isSphereSeifertMatrixOn_handleSurface.1⟩,
    ⟨unknot, handleSurface, handleNormal, Link.IsotopicB.refl _,
      isOrientedSeifertSurface_unknot_handleSurface.isSphereOrientedSurface one_pos,
      isSphereSeifertMatrixOn_handleSurface.2⟩⟩

/-- The great circle through the pole `(0, 0, 0, 1)` of the 3-sphere, which is not the image of
a knot of `ℝ³`, is an unknot: it has the empty Seifert matrix and the Seifert matrix with rows
`0, 0` and `-1, 0`. -/
theorem isSphereSeifertMatrix_poleCircle (S : Matrix (Fin 0) (Fin 0) ℤ) :
    IsSphereSeifertMatrix Link.poleCircle S ∧
      IsSphereSeifertMatrix Link.poleCircle !![0, 0; -1, 0] :=
  ⟨(isSphereSeifertMatrix_unknot S).of_isotopic Link.poleCircle_isotopic_unknot_toSphere.symm,
    isSphereSeifertMatrix_unknot_genus_one.1.of_isotopic
      Link.poleCircle_isotopic_unknot_toSphere.symm⟩

/-- The `1 × 1` matrix with entry `-1` is a Seifert matrix of the Hopf link of the band with one
full twist, seen in the 3-sphere, and the matrix with entry `1` is a Seifert matrix of its mirror
image. -/
theorem isSphereSeifertMatrix_bandLink :
    IsSphereSeifertMatrix bandLink.toSphere !![-1] ∧
      IsSphereSeifertMatrix bandLink.mirror.toSphere !![1] :=
  ⟨isSeifertMatrix_bandLink.isSphereSeifertMatrix two_pos,
    isSeifertMatrix_mirror_bandLink.isSphereSeifertMatrix two_pos⟩

/-- The `1 × 1` zero matrix is a Seifert matrix of the link of two concentric circles of the
plane that run in opposite directions, from the flat annulus between them. -/
theorem isSphereSeifertMatrix_annulusLink :
    IsSphereSeifertMatrix annulusLink.toSphere (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  isSeifertMatrix_annulusLink.isSphereSeifertMatrix two_pos

/-- **A Seifert surface that is not connected.**  The empty matrix is a Seifert matrix of the
trivial link with `n` components of the 3-sphere: the link bounds `n` disjoint discs, whose
first homology is trivial. -/
theorem isSphereSeifertMatrix_trivialLink (n : ℕ) (S : Matrix (Fin 0) (Fin 0) ℤ) :
    IsSphereSeifertMatrix (trivialLink n).toSphere S :=
  ⟨trivialLink n, latticeDiscs n, fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    Link.IsotopicB.refl _, isSphereOrientedSurface_trivialLink_latticeDiscs n,
    (isSphereSeifertMatrixOn_latticeDiscs_iff n _ S).2 rfl⟩

/-- The empty Seifert matrix of the trivial link with two components does not come from a
connected surface: a link with two components has no empty Seifert matrix in the sense of
`Knot.IsSeifertMatrix`, since the first homology of a compact connected surface with two
boundary circles is not trivial. -/
theorem not_isSeifertMatrix_two_components_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (S : Matrix (Fin 0) (Fin 0) ℤ) : ¬ IsSeifertMatrix L S := by
  rintro ⟨F, ν, ⟨⟨g, hg⟩, hint, hedge, -⟩, x₀, a, b, -⟩
  exact not_subsingleton_abelianization_of_two_boundary hint hedge hg x₀
    (b.repr.toEquiv.subsingleton)

/-! ### Knots -/

/-- **Every knot of the 3-sphere has a Seifert matrix.** -/
theorem exists_isSphereSeifertMatrix (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K S := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_knot k
  exact ⟨r, S, (hS.isSphereSeifertMatrix one_pos).of_isotopic hk.symm⟩

/-- **Seifert matrices of knots are unimodular.**  For every Seifert matrix `S` of a knot of the
3-sphere, the determinant of `S - Sᵀ` is `1` and the size of `S` is even. -/
theorem IsSphereSeifertMatrix.det_sub_transpose
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) :
    (S - S.transpose).det = 1 ∧ Even r := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨S₀, P, hS₀, hP, rfl⟩ := (isSphereSeifertMatrix_knot_iff hk S).1 hS
  exact ⟨by rw [det_congr_sub_transpose S₀ P hP]; exact hS₀.det_sub_transpose, hS₀.even_size⟩

/-- A symmetric matrix of positive size is not a Seifert matrix of a knot of the 3-sphere; in
particular the zero matrix of positive size is not. -/
theorem not_isSphereSeifertMatrix_of_transpose_eq
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℤ} (h : S.transpose = S) : ¬ IsSphereSeifertMatrix K S := by
  intro hS
  have h1 := hS.det_sub_transpose.1
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [h, sub_self, Matrix.det_zero] at h1
  exact zero_ne_one h1

/-- The size of a Seifert matrix of a knot of the 3-sphere is at least twice the genus of the
knot. -/
theorem IsSphereSeifertMatrix.two_mul_genus_le
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) : 2 * genus K ≤ r := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨S₀, P, hS₀, -, -⟩ := (isSphereSeifertMatrix_knot_iff hk S).1 hS
  rw [genus_eq_of_isotopic_sphere hk, genus_toSphere]
  exact hS₀.two_mul_genus_le

/-- **The smallest Seifert matrices of a knot have size twice its genus**: every knot of the
3-sphere has a Seifert matrix of size twice its genus. -/
theorem exists_isSphereSeifertMatrix_two_mul_genus
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S : Matrix (Fin (2 * genus K)) (Fin (2 * genus K)) ℤ, IsSphereSeifertMatrix K S := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  rw [genus_eq_of_isotopic_sphere hk, genus_toSphere]
  obtain ⟨S, hS⟩ := IsSeifertMatrix.exists_size_two_mul_genus k
  exact ⟨S, (hS.isSphereSeifertMatrix one_pos).of_isotopic hk.symm⟩

/-- A knot of the 3-sphere has the empty Seifert matrix exactly when its genus is zero. -/
theorem isSphereSeifertMatrix_empty_iff_genus_eq_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Matrix (Fin 0) (Fin 0) ℤ) : IsSphereSeifertMatrix K S ↔ genus K = 0 := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  rw [genus_eq_of_isotopic_sphere hk, genus_toSphere,
    ← isSeifertMatrix_empty_iff_genus_eq_zero k S]
  constructor
  · intro hS
    obtain ⟨S₀, P, hS₀, -, -⟩ := (isSphereSeifertMatrix_knot_iff hk S).1 hS
    rwa [Subsingleton.elim S S₀]
  · intro hS
    exact (hS.isSphereSeifertMatrix one_pos).of_isotopic hk.symm

/-- **Reversal transposes the Seifert matrix.**  The transpose of a Seifert matrix of a knot of
the 3-sphere is a Seifert matrix of the reverse knot, the knot run backwards. -/
theorem IsSphereSeifertMatrix.transpose_reverse
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) :
    IsSphereSeifertMatrix K.reverse S.transpose := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨S₀, P, hS₀, hP, rfl⟩ := (isSphereSeifertMatrix_knot_iff hk S).1 hS
  have hk' : K.reverse.IsotopicB k.reverse.toSphere := by
    simpa only [Link.toSphere_reverse] using hk.reverse
  refine (isSphereSeifertMatrix_knot_iff hk' _).2 ⟨S₀.transpose, P, hS₀.transpose_reverse, hP, ?_⟩
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### The Alexander polynomial -/

/-- **The Alexander polynomial from a Seifert matrix.**  A knot `K` of the 3-sphere with a
Seifert matrix `S` has a Conway-normalised Alexander polynomial, and every Conway-normalised
Alexander polynomial `Δ` of `K` satisfies `Δ(t) = det (t^{1/2} S - t^{-1/2} Sᵀ)`, where `t^{1/2}`
is the variable `T` of the Laurent polynomials and `Δ` enters with all its exponents doubled. -/
theorem IsSphereSeifertMatrix.conwayNormalized_eq_det
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) :
    (∃ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧
        Alexander.IsConwayNormalized Δ) ∧
      ∀ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥K.complement Δ →
        Alexander.IsConwayNormalized Δ →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
            (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
              S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨S₀, P, hS₀, hP, rfl⟩ := (isSphereSeifertMatrix_knot_iff hk S).1 hS
  rw [det_seifert_congr_of_isUnit S₀ P hP]
  exact Alexander.conwayNormalized_eq_det_of_isSeifertMatrix K k hk.symm S₀ hS₀

/-- Every Seifert matrix `S` of the unknot of the 3-sphere, from any Seifert surface and in any
basis, has `det (t^{1/2} S - t^{-1/2} Sᵀ) = 1`. -/
theorem IsSphereSeifertMatrix.det_seifert_unknot {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix unknot.toSphere S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det = 1 := by
  obtain ⟨S₀, P, hS₀, hP, rfl⟩ :=
    (isSphereSeifertMatrix_knot_iff (Link.IsotopicB.refl unknot.toSphere) S).1 hS
  rw [det_seifert_congr_of_isUnit S₀ P hP]
  exact hS₀.det_seifert_of_isotopic_unknot (Link.IsotopicB.refl unknot)

/-- The matrix with rows `-1, 1` and `0, -1`, whose determinant
`det (t^{1/2} S - t^{-1/2} Sᵀ)` is `t - 1 + t⁻¹`, is not a Seifert matrix of the unknot of the
3-sphere, although `det (S - Sᵀ) = 1`. -/
theorem not_isSphereSeifertMatrix_unknot_trefoilMatrix :
    ¬ IsSphereSeifertMatrix unknot.toSphere !![-1, 1; 0, -1] := fun h => by
  have h1 := h.det_seifert_unknot
  rw [Matrix.det_seifert_trefoil] at h1
  exact LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one h1

/-- **Seifert matrices of the trefoil.**  Every Seifert matrix `S` of the left trefoil knot of
the 3-sphere has `det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`, written `T² - 1 + T⁻²` in the
variable `T = t^{1/2}`, and its size is at least two. -/
theorem IsSphereSeifertMatrix.det_seifert_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix leftTrefoil.toSphere S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) ∧ 2 ≤ r := by
  obtain ⟨S₀, P, hS₀, hP, rfl⟩ :=
    (isSphereSeifertMatrix_knot_iff (Link.IsotopicB.refl leftTrefoil.toSphere) S).1 hS
  rw [det_seifert_congr_of_isUnit S₀ P hP]
  exact ⟨hS₀.det_seifert_leftTrefoil, hS₀.two_le_size_leftTrefoil⟩

/-- No matrix is a Seifert matrix of both the unknot and the left trefoil knot of the
3-sphere. -/
theorem IsSphereSeifertMatrix.not_unknot_and_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (h0 : IsSphereSeifertMatrix unknot.toSphere S)
    (h3 : IsSphereSeifertMatrix leftTrefoil.toSphere S) : False := by
  have h1 := h3.det_seifert_leftTrefoil.1
  rw [h0.det_seifert_unknot] at h1
  exact LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one h1.symm

end Knot
