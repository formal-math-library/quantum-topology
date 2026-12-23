/-
Tests for `Canon.CGP.ReducedInvariant`.
-/
import Canon.CGP.ReducedInvariant
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.QPowTwo
import Canon.Lemmas.CGP.ReducedKirbyColor
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.RoundLinkIntegral
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.ModifiedTrace.Ideal
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.RibbonGraph.DrawingFigure

/-!
# Tests for the invariant `Z₂`

* The normalisation factor `(1 / 2) i^{-σ}`: `1 / 2` for the empty link and for a knot with
  framing `0`, `-i / 2` for a knot with framing `1` and `i / 2` for a knot with framing `-1`; for
  a knot with framing `f` it is `(1 / 2) i^{-sign f}`; `(1 / 2) i^(s - p)` for a diagonal matrix
  with `p` positive and `s` negative entries, so `-1 / 2` for two unlinked knots with framing
  `1`; `1 / 2` for a symmetric matrix of size two with negative determinant, as the linking
  matrix `((0, 1), (1, 0))` of the Hopf link with framings `0`; at `r = 2` the scalars of the
  invariant `Z` are `λ = 1 / 4`, `η = 1 / 2` and `δ = λ Δ₊ = i`, with `Δ₊ = 4 i` and
  `Δ₋ = -4 i`, the factor is `η δ^{-σ}`, and it is `η 4^(p + s) / (Δ₊^p Δ₋^s)`, the factor of
  the invariant `N` with four reduced Kirby colours for each Kirby colour.
* Triples with a value: the triple is compatible; the manifold is Hausdorff, compact and
  connected, so the triples of Euclidean space have no value; the class is not zero on some
  closed curve or the graph has a ribbon of projective colour, so a triple whose class vanishes
  on all closed curves and whose graph has no ribbon of projective colour has no value, as the
  empty graph with the zero class in any manifold; a class that vanishes on all closed curves
  has a value only on a manifold homeomorphic to the 3-sphere.
* The normalisation of a presentation: by the empty link the value is `F' / 2`; by a knot it is
  `-(i / 2) F'`, `(i / 2) F'` or `F' / 2`, by the sign of the framing; by an algebraically split
  link it is `(1 / 2) i^(s - p) F'`; by a link of two components whose linking matrix has
  negative determinant it is `F' / 2`.
* Graphs of the 3-sphere: with a compatible class, `Z₂ = F' / 2`, and `F'` is then a value of the
  invariant `N` at `r = 2`; the same for the zero class and colours of degree `0`; the unknot
  coloured by a typical module `V_α`, `α` not an integer or an even integer: a compatible class
  has the value `α + 1` on its meridians and `Z₂ = d(α) / 2`, which is `-1 / 2` for `α = 0`, and
  `(1 / 2) d(α) q^((α² - 1) / 2)` with one full twist; the unknot coloured by the projective
  module `V_α ⊗ V_α^*` of degree `0`, with the zero class, is a compatible triple with the value
  `t(id) / 2` for the modified trace `t`; the round unknot coloured `V_α` with the class of
  value `α + 1` on its meridians is a compatible triple on which every value of `F'` gives a value
  of `Z₂`, and `d(α) / 2` is one; a triple that is not compatible has no value, as the unknot
  coloured by the projective module `V_0` with the zero class.
* A surgery link: the round annulus with its vertical framing presents the empty graph of the
  manifold of the surgery on the unknot with framing `0`; with a class of value `a` on the
  meridian, `a` not an even integer, this is a compatible triple, and every value of `F'` on the
  round annulus coloured by the reduced Kirby colour `Ω̃_a` gives the value `F' / 2` of `Z₂`;
  with a class of value `1` on the meridian and integral values on all closed curves, the triple
  has no value of the invariant `N`, and every value of `F'` on the round annulus coloured by
  `Ω̃_1` gives a value of `Z₂`; the value for this manifold, `S² × S¹`, is `-(i^a - i^{-a})⁻²`,
  which is `1 / 4` for `a = 1`.
* Invariance: a triple and its image under an orientation-preserving diffeomorphism of triples
  have the same values of `Z₂`.
-/

namespace CGP

universe u

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology Metric
open scoped Manifold ContDiff Topology

section Normalization

/-! ### The normalisation factor -/

/-- Value. A link with no component has the factor `1 / 2`. -/
theorem IsReducedValue.normalization_of_isEmpty (B : Matrix (Fin 0) (Fin 0) ℤ) :
    IsReducedValue.normalization B = 1 / 2 := by
  rw [IsReducedValue.normalization, Matrix.signature_of_isEmpty]
  simp

/-- Value. A knot with framing `f` has the factor `(1 / 2) i^{-sign f}`. -/
theorem IsReducedValue.normalization_fin_one (B : Matrix (Fin 1) (Fin 1) ℤ) :
    IsReducedValue.normalization B = 1 / 2 * Complex.I ^ (-Int.sign (B 0 0)) := by
  rw [IsReducedValue.normalization, Matrix.signature_map_intCast_of_subsingleton B 0]

/-- Value. A knot with framing `1` has the factor `-i / 2`: the signature is `1`. -/
theorem IsReducedValue.normalization_one :
    IsReducedValue.normalization (1 : Matrix (Fin 1) (Fin 1) ℤ) = -Complex.I / 2 := by
  rw [IsReducedValue.normalization_fin_one]
  simp [Complex.inv_I]
  ring

/-- Value. A knot with framing `-1` has the factor `i / 2`: the signature is `-1`. -/
theorem IsReducedValue.normalization_neg_one :
    IsReducedValue.normalization (-1 : Matrix (Fin 1) (Fin 1) ℤ) = Complex.I / 2 := by
  rw [IsReducedValue.normalization_fin_one]
  simp
  ring

/-- Value. A knot with framing `0` has the factor `1 / 2`: the signature is `0`. -/
theorem IsReducedValue.normalization_zero :
    IsReducedValue.normalization (0 : Matrix (Fin 1) (Fin 1) ℤ) = 1 / 2 := by
  rw [IsReducedValue.normalization_fin_one]
  simp

/-- Value. A framed knot with framing `f` has the factor `-i / 2` when `f > 0`, `i / 2` when
`f < 0` and `1 / 2` when `f = 0`: the signature of the linking matrix `(f)` is the sign of
`f`. -/
theorem IsReducedValue.normalization_linkingMatrix_knot
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (f : Fin 1 → ℤ) :
    IsReducedValue.normalization (L.linkingMatrix f) =
      if 0 < f 0 then -Complex.I / 2 else if f 0 < 0 then Complex.I / 2 else 1 / 2 := by
  have hB : L.linkingMatrix f 0 0 = f 0 := by simp [Knot.Link.linkingMatrix]
  rw [IsReducedValue.normalization_fin_one, hB]
  rcases lt_trichotomy (f 0) 0 with h | h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, Int.sign_eq_neg_one_of_neg h]
    simp
    ring
  · simp [h]
  · rw [if_pos h, Int.sign_eq_one_of_pos h]
    simp [Complex.inv_I]
    ring

/-- Value, a diagonal linking matrix. For an integer diagonal matrix with `p` positive and `s`
negative entries the factor is `(1 / 2) i^(s - p)`. -/
theorem IsReducedValue.normalization_diagonal {n : ℕ} (d : Fin n → ℤ) :
    IsReducedValue.normalization (Matrix.diagonal d) =
      1 / 2 * Complex.I ^ ((Fintype.card {j // d j < 0} : ℤ) - Fintype.card {j // 0 < d j}) := by
  have hB : (Matrix.diagonal d).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun j => (d j : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [IsReducedValue.normalization, Matrix.signature, hB, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal, neg_sub]
  congr 3
  · exact_mod_cast Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  · exact_mod_cast Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- Value. Two unlinked knots with framing `1` have the factor `-1 / 2`: the signature is `2`,
and `i^{-2} = -1`. -/
theorem IsReducedValue.normalization_one_fin_two :
    IsReducedValue.normalization (1 : Matrix (Fin 2) (Fin 2) ℤ) = -1 / 2 := by
  rw [← Matrix.diagonal_one, IsReducedValue.normalization_diagonal]
  simp [Fintype.card_subtype]
  norm_num [zpow_neg, zpow_ofNat]

/-- Value, a linking matrix that is not diagonal. A symmetric integer matrix of size two with
negative determinant, as the linking matrix `((0, 1), (1, 0))` of the Hopf link with framings
`0`, has the signature `0` and the factor `1 / 2`. -/
theorem IsReducedValue.normalization_of_det_neg {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.IsSymm)
    (hd : B.det < 0) : IsReducedValue.normalization B = 1 / 2 := by
  have hH : (B.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hB i) j)
  have hdet : (B.map (Int.cast : ℤ → ℝ)).det < 0 := by
    have h := (Int.castRingHom ℝ).map_det B
    have h2 : (B.map (Int.cast : ℤ → ℝ)).det = ((B.det : ℤ) : ℝ) := by
      simpa using h.symm
    rw [h2]
    exact_mod_cast hd
  obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (by simp) hdet
  rw [IsReducedValue.normalization, Matrix.signature, hp, hn]
  simp

/-- Value. The linking matrix `((0, 1), (1, 0))` of the Hopf link with framings `0` has the
factor `1 / 2`: the signature is `0`. -/
theorem IsReducedValue.normalization_hopf : IsReducedValue.normalization !![0, 1; 1, 0] = 1 / 2 :=
  IsReducedValue.normalization_of_det_neg (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by simp [Matrix.det_fin_two])

/-- The constant `Δ₊` at `r = 2` is `4 i`. -/
theorem deltaPlus_two : deltaPlus 2 = 4 * Complex.I := by
  have h4 : ¬ 4 ∣ 2 := by norm_num
  have he : Even 2 := even_two
  have hq : qPow 2 (-3 / 2) * Complex.exp (-(Complex.I * (((2 % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) =
      Complex.I := by
    rw [qPow_eq_exp, ← Complex.exp_add]
    have h : (Real.pi : ℂ) * Complex.I * (-3 / 2) / ((2 : ℕ) : ℂ) +
        -(Complex.I * (((2 % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) =
        ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc : Real.cos (-(3 * Real.pi / 2)) = 0 := by
      rw [Real.cos_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hs : Real.sin (-(3 * Real.pi / 2)) = 1 := by
      rw [Real.sin_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two, neg_neg]
    rw [hc, hs]
    simp
  unfold deltaPlus
  rw [if_neg h4, if_pos he, hq]
  norm_num

/-- The constant `Δ₋` at `r = 2` is `-4 i`. -/
theorem deltaMinus_two : deltaMinus 2 = -(4 * Complex.I) := by
  have h := deltaPlus_eq_conj_deltaMinus 2
  rw [deltaPlus_two] at h
  have h2 := congrArg (starRingEnd ℂ) h
  rw [Complex.conj_conj] at h2
  rw [← h2, map_mul, Complex.conj_I]
  simp [Complex.ext_iff]

/-- The parameters of the source: at `r = 2` the scalars of the invariant `Z` are
`λ = 1 / 4`, `η = 1 / 2` and `δ = λ Δ₊ = i`. -/
theorem lambda_two_eta_two_delta_two :
    lambda 2 = 1 / 4 ∧ eta 2 = 1 / 2 ∧ lambda 2 * deltaPlus 2 = Complex.I := by
  have hl : lambda 2 = 1 / 4 := by
    unfold lambda
    rw [if_pos even_two]
    norm_num
  have he : eta 2 = 1 / 2 := by
    unfold eta
    rw [if_pos even_two]
    norm_num
  refine ⟨hl, he, ?_⟩
  rw [hl, deltaPlus_two]
  ring

/-- Link with the scalars of the invariant `Z`: the factor is `η δ^{-σ}` for the scalars
`η` and `δ = λ Δ₊` of the invariant `Z` at `r = 2`. -/
theorem IsReducedValue.normalization_eq_eta_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsReducedValue.normalization B =
      eta 2 * (lambda 2 * deltaPlus 2) ^ (-(B.map (Int.cast : ℤ → ℝ)).signature) := by
  obtain ⟨-, he, hd⟩ := lambda_two_eta_two_delta_two
  rw [he, hd, IsReducedValue.normalization]

/-- Link with the normalisation of the invariant `N`, for a linking matrix with `p` positive and
`s` negative eigenvalues: the factor `(1 / 2) i^{-σ}` of `Z₂` is `η 4^(p + s) / (Δ₊^p Δ₋^s)` at
`r = 2`.  So with `F'` four times larger for each component, as it is when a reduced Kirby
colour is replaced by a Kirby colour, `(1 / 2) i^{-σ} F'` becomes `η λ^(n - p - s) F' /
(Δ₊^p Δ₋^s)`, the formula of `Z` in terms of `N` on a connected manifold whose first Betti
number is the nullity `n - p - s` of the linking matrix. -/
theorem IsReducedValue.normalization_eq_eta_mul_div_surgeryNormalization {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) :
    IsReducedValue.normalization B =
      eta 2 * 4 ^ ((B.map (Int.cast : ℤ → ℝ)).posInertia +
        (B.map (Int.cast : ℤ → ℝ)).negInertia) / surgeryNormalization 2 B := by
  obtain ⟨-, he, -⟩ := lambda_two_eta_two_delta_two
  rw [IsReducedValue.normalization, surgeryNormalization, Matrix.signature, he, deltaPlus_two,
    deltaMinus_two]
  set p := (B.map (Int.cast : ℤ → ℝ)).posInertia
  set s := (B.map (Int.cast : ℤ → ℝ)).negInertia
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : (-(4 * Complex.I)) ^ s = 4 ^ s * (-Complex.I) ^ s := by
    rw [← mul_pow]
    congr 1
    ring
  have h2 : Complex.I ^ s * (-Complex.I) ^ s = 1 := by
    rw [← mul_pow]
    simp
  have h3 : (-Complex.I) ^ s ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hI)
  rw [neg_sub, zpow_sub₀ hI, zpow_natCast, zpow_natCast, pow_add, mul_pow, h1]
  field_simp
  linear_combination h2

end Normalization

section Value

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-! ### Triples with a value -/

/-- Property. A triple with a value of `Z₂` is compatible: the class gives to the meridians of
every ribbon of the graph the degree of its colour. -/
theorem IsReducedValue.isCompatible {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z) : IsCompatible 2 T w :=
  h.1

/-- Property. A triple with a value of `Z₂` has a Hausdorff manifold. -/
theorem IsReducedValue.t2Space {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z) : T2Space M := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  exact hP.1.1.1

/-- Property. A triple with a value of `Z₂` has a compact manifold: it is obtained by surgery
on the 3-sphere. -/
theorem IsReducedValue.compactSpace {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z) : CompactSpace M := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  obtain ⟨hN, -, h, r', s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hP.1.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Property. A triple with a value of `Z₂` has a connected manifold, as in the source: the
result of a surgery on the 3-sphere is connected. -/
theorem IsReducedValue.pathConnectedSpace {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z) : PathConnectedSpace M := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hP.1.1.1
  exact ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
    ⟨φ, hP.1.1⟩).pathConnectedSpace

/-- Failing example. A triple of Euclidean space has no value of `Z₂`: the invariant is defined
for closed manifolds. -/
theorem not_isReducedValue_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (z : ℂ) :
    ¬ IsReducedValue T w z := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- Property: the triples with a value. If `Z₂(M, T, ω)` has a value, then the class `ω` is not
zero on some closed curve, or the graph `T` has a ribbon of projective colour: a presentation by
a link that is not empty asks for non-zero values of `ω` on the meridians of its components, and
one by the empty link for an edge of projective colour. -/
theorem IsReducedValue.exists_loop_ne_zero_or_projective
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z) :
    (∃ (y : ↥(T.support)ᶜ) (γ : Path y y),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠ 0) ∨
      ∃ x ∈ T.strands, Projective x.2.2.2 := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hP, hg | ⟨rfl, hΛ⟩, -⟩ := h
  · obtain ⟨y, γ, hγ⟩ := hP.exists_evalLoop_eq (κ ⟨0, Nat.pos_of_ne_zero hg.1⟩)
    exact Or.inl ⟨y, γ, hγ ▸ hg.2 _⟩
  · exact Or.inr (hP.1.exists_projective_of_emptyLink hΛ)

/-- Failing example: the zero class. A triple whose class vanishes on all closed curves, as the
zero class, and whose graph has no ribbon of projective colour, as the empty graph, has no value
of `Z₂`: the source asks for colours `α_j` that are not zero in `ℂ/2ℤ`. -/
theorem not_isReducedValue_of_forall_evalLoop_eq_zero
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = 0)
    (hT : ∀ x ∈ T.strands, ¬ Projective x.2.2.2) (z : ℂ) : ¬ IsReducedValue T w z := by
  intro h
  rcases h.exists_loop_ne_zero_or_projective with ⟨y, γ, hγ⟩ | ⟨x, hx, hP⟩
  · exact hγ (hw y γ)
  · exact hT x hx hP

/-- Failing example: the empty graph with the zero class. In any 3-manifold, the 3-sphere and
the manifold of the surgery on an unknot with framing `0` too, the triple of a graph without
ribbons and the zero class has no value of `Z₂`. -/
theorem not_isReducedValue_zero_of_strands_eq_empty
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o) (hT : T.strands = ∅) (z : ℂ) :
    ¬ IsReducedValue T 0 z :=
  not_isReducedValue_of_forall_evalLoop_eq_zero T 0 (fun y γ => by simp)
    (fun x hx => by rw [hT] at hx; exact hx.elim) z

/-- Property: a class that vanishes on all closed curves has a value only in the 3-sphere. If
the class `ω` vanishes on all closed curves and `Z₂(M, T, ω)` has a value, then the link of the
presentation is empty and `M` is homeomorphic to the 3-sphere. -/
theorem IsReducedValue.nonempty_homeomorph_sphere_of_forall_evalLoop_eq_zero
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsReducedValue T w z)
    (hw : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = 0) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M) := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hP, hg | ⟨rfl, -⟩, -⟩ := h
  · obtain ⟨y, γ, hγ⟩ := hP.exists_evalLoop_eq (κ ⟨0, Nat.pos_of_ne_zero hg.1⟩)
    exact absurd ((hw y γ).symm.trans hγ).symm (hg.2 _)
  · exact hP.1.1.nonempty_homeomorph_of_emptyLink

/-! ### The normalisation of a presentation -/

/-- Property: the normalisation for the empty link. If the link without components, with the
diagram `Λ` of `T`, is a surgery presentation of the compatible triple `(M, T, ω)`, some edge of
`T` has a projective colour and `v` is a value of `F'` on `T`, then `v / 2` is a value of
`Z₂(M, T, ω)`: the signature is `0`. -/
theorem isReducedValue_of_isEmpty {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
      RibbonGraphB.Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 0 → ℂ} {v : ℂ}
    (hc : IsCompatible 2 T w) (hP : IsPresentationColouring Tb φ Λ κ T w g)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ))
    (hv : IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v) :
    IsReducedValue T w (1 / 2 * v) := by
  refine ⟨hc, 0, L, Tb, φ, Λ, κ, g, α, v, hP, Or.inr ⟨rfl, hΛ⟩, fun j => j.elim0, hv, ?_⟩
  rw [IsReducedValue.normalization_of_isEmpty]

/-- Value and property: the normalisation for a knot with positive framing. The linking matrix
`(1)` has the signature `1` and the factor `-i / 2`. If a framed knot `L`, with the diagram `Λ`
of `L ∪ T`, is a surgery presentation of the compatible triple `(M, T, ω)`, the class `ω` is not
zero on the meridian of `L`, the number `α` has the class `g_ω(L)` modulo `2` and `v` is a value
of `F'` on `L ∪ T` with the reduced Kirby colour `Ω̃_α` on `L`, then `-(i / 2) v` is a value of
`Z₂(M, T, ω)` when the framing of `L` is positive. -/
theorem isReducedValue_of_knot_pos :
    IsReducedValue.normalization (1 : Matrix (Fin 1) (Fin 1) ℤ) = -Complex.I / 2 ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible 2 T w → IsPresentationColouring Tb φ Λ κ T w g → g (κ 0) ≠ 0 →
        ((α 0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ 0) →
        IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v →
        0 < (Tb.corePair 0).sphereLinkingNumber 0 1 →
        IsReducedValue T w (-Complex.I / 2 * v) := by
  refine ⟨IsReducedValue.normalization_one, fun {T w L Tb φ Λ κ g α v} hc hP hg hα hv hf => ?_⟩
  refine ⟨hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP,
    Or.inl ⟨one_ne_zero, fun j => by rwa [Subsingleton.elim j 0]⟩,
    fun j => by rwa [Subsingleton.elim j 0], hv, ?_⟩
  rw [IsReducedValue.normalization_linkingMatrix_knot, if_pos hf]

/-- Value and property: the normalisation for a knot with negative framing. The linking matrix
`(-1)` has the signature `-1` and the factor `i / 2`. In the same situation, `(i / 2) v` is a
value of `Z₂(M, T, ω)` when the framing of `L` is negative. -/
theorem isReducedValue_of_knot_neg :
    IsReducedValue.normalization (-1 : Matrix (Fin 1) (Fin 1) ℤ) = Complex.I / 2 ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible 2 T w → IsPresentationColouring Tb φ Λ κ T w g → g (κ 0) ≠ 0 →
        ((α 0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ 0) →
        IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v →
        (Tb.corePair 0).sphereLinkingNumber 0 1 < 0 →
        IsReducedValue T w (Complex.I / 2 * v) := by
  refine ⟨IsReducedValue.normalization_neg_one, fun {T w L Tb φ Λ κ g α v} hc hP hg hα hv hf => ?_⟩
  refine ⟨hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP,
    Or.inl ⟨one_ne_zero, fun j => by rwa [Subsingleton.elim j 0]⟩,
    fun j => by rwa [Subsingleton.elim j 0], hv, ?_⟩
  rw [IsReducedValue.normalization_linkingMatrix_knot, if_neg (not_lt.2 hf.le), if_pos hf]

/-- Value and property: the normalisation for a knot with framing `0`. The linking matrix `(0)`
has the signature `0` and the factor `1 / 2`. In the same situation, `v / 2` is a value of
`Z₂(M, T, ω)` when the framing of `L` is zero. -/
theorem isReducedValue_of_knot_zero :
    IsReducedValue.normalization (0 : Matrix (Fin 1) (Fin 1) ℤ) = 1 / 2 ∧
      ∀ {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
        {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
          RibbonGraphB.Boundary.empty}
        {κ : Fin 1 → Fin Λ.graph.ribbons}
        {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 1 → ℂ} {v : ℂ},
        IsCompatible 2 T w → IsPresentationColouring Tb φ Λ κ T w g → g (κ 0) ≠ 0 →
        ((α 0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ 0) →
        IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v →
        (Tb.corePair 0).sphereLinkingNumber 0 1 = 0 →
        IsReducedValue T w (1 / 2 * v) := by
  refine ⟨IsReducedValue.normalization_zero, fun {T w L Tb φ Λ κ g α v} hc hP hg hα hv hf => ?_⟩
  refine ⟨hc, 1, L, Tb, φ, Λ, κ, g, α, v, hP,
    Or.inl ⟨one_ne_zero, fun j => by rwa [Subsingleton.elim j 0]⟩,
    fun j => by rwa [Subsingleton.elim j 0], hv, ?_⟩
  rw [IsReducedValue.normalization_linkingMatrix_knot, hf, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]

/-- Property: the normalisation for an algebraically split link. If a framed link `L` with at
least one component, whose components have pairwise linking number zero, with the diagram `Λ`
of `L ∪ T`, is a surgery presentation of the compatible triple `(M, T, ω)`, the class `ω` is not
zero on the meridians of the components, the numbers `α j` have the classes `g_ω(L_j)` modulo
`2` and `v` is a value of `F'` on `L ∪ T` with the reduced Kirby colours `Ω̃_{α_j}` on `L`, then
`(1 / 2) i^(s - p) v` is a value of `Z₂(M, T, ω)`, where `p` components of `L` have a positive
framing and `s` components a negative one: the linking matrix is diagonal. -/
theorem isReducedValue_of_isAlgebraicallySplit
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin n → ℂ} {v : ℂ}
    (hn : n ≠ 0) (hL : L.IsAlgebraicallySplit) (hc : IsCompatible 2 T w)
    (hP : IsPresentationColouring Tb φ Λ κ T w g) (hg : ∀ j, g (κ j) ≠ 0)
    (hα : ∀ j, ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ j))
    (hv : IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v) :
    IsReducedValue T w
      (1 / 2 * Complex.I ^
        ((Fintype.card {j // (Tb.corePair j).sphereLinkingNumber 0 1 < 0} : ℤ) -
          Fintype.card {j // 0 < (Tb.corePair j).sphereLinkingNumber 0 1}) * v) := by
  refine ⟨hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, Or.inl ⟨hn, hg⟩, hα, hv, ?_⟩
  have hB : (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1) =
      Matrix.diagonal fun j => (Tb.corePair j).sphereLinkingNumber 0 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Knot.Link.linkingMatrix]
    · simp [Knot.Link.linkingMatrix, hij, hL i j hij]
  rw [hB, IsReducedValue.normalization_diagonal]

/-- Property: the normalisation for a linking matrix that is not diagonal. If a framed link `L`
with two components whose linking matrix has a negative determinant, as the Hopf link with
framings `0`, with the diagram `Λ` of `L ∪ T`, is a surgery presentation of the compatible triple
`(M, T, ω)`, the class `ω` is not zero on the meridians of the components, the numbers `α j`
have the classes `g_ω(L_j)` modulo `2` and `v` is a value of `F'` on `L ∪ T` with the reduced
Kirby colours `Ω̃_{α_j}` on `L`, then `v / 2` is a value of `Z₂(M, T, ω)`: the signature is
`0`. -/
theorem isReducedValue_of_det_neg {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
      RibbonGraphB.Boundary.empty}
    {κ : Fin 2 → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin 2 → ℂ} {v : ℂ}
    (hc : IsCompatible 2 T w) (hP : IsPresentationColouring Tb φ Λ κ T w g)
    (hg : ∀ j, g (κ j) ≠ 0)
    (hα : ∀ j, ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ j))
    (hv : IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v)
    (hd : (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).det < 0) :
    IsReducedValue T w (1 / 2 * v) := by
  refine ⟨hc, 2, L, Tb, φ, Λ, κ, g, α, v, hP, Or.inl ⟨two_ne_zero, hg⟩, hα, hv, ?_⟩
  rw [IsReducedValue.normalization_of_det_neg (L.linkingMatrix_isSymm _) hd]

/-! ### Graphs of the 3-sphere -/

/-- Property: in the 3-sphere `Z₂ = (1 / 2) F'`, and link with the invariant `N`. If the class
`ω` is compatible with the graph that the closed diagram `Λ` of the cube draws in the 3-sphere,
the colour of every ribbon `ρ` of `Λ` has no other degree than `g ρ` and some colour of `Λ` is
projective, then for every value `x` of `F'` on `Λ` the number `x / 2` is a value of `Z₂`,
through the empty link, and `x` is a value of the invariant `N` at `r = 2`: here `Z₂ = η N`
with `η = 1 / 2`. -/
theorem isReducedValue_sphereGraph_of_isCompatible (Λ : ClosedDiagram 2)
    {w : singularCohomologyB ℤ ↥((RibbonGraphB.sphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible 2 (RibbonGraphB.sphereGraph Λ) w)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : ∀ ρ a, WeightModuleB.hasDegree 2 a (Λ.colouring.ribbon ρ) → a = g ρ)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) {x : ℂ}
    (hx : IsRenormalizedValue 2 Λ x) :
    IsReducedValue (RibbonGraphB.sphereGraph Λ) w (1 / 2 * x) ∧
      IsSurgeryValue 2 (RibbonGraphB.sphereGraph Λ) w x := by
  refine ⟨?_, isSurgeryValue_sphereGraph_of_isCompatible (by norm_num) Λ hc g hg hΛ (fun i : Fin 0 => i.elim0) hx⟩
  refine isReducedValue_of_isEmpty (L := emptyLink) (Tb := emptyTube) (φ := id)
    (κ := fun i => i.elim0) (α := fun i => i.elim0) (g := g) hc
    ⟨isSurgeryPresentation_sphereGraph Λ _, fun ρ p a b hd μ hμ => ?_⟩ hΛ ?_
  · exact hg ρ _ (hc _ _ ((RibbonGraphB.sphereDrawing Λ).isEdge ρ) μ
      ((RibbonGraphB.sphereDrawing Λ).isMeridian_of_isMeridianDisc hd
        (fun _ _ _ => mem_univ _) hμ))
  · exact (isColouredValue_zero_iff _ _ _).2 hx

/-- Property: the zero class in the 3-sphere. If all colours of the closed diagram `Λ` of the
cube are homogeneous of degree `0` and one of them is projective, then the graph that `Λ` draws
in the 3-sphere, with the zero class, is a compatible triple, and for every value `x` of `F'`
on `Λ` the number `x / 2` is a value of `Z₂`, and `x` a value of the invariant `N` at
`r = 2`. -/
theorem isReducedValue_sphereGraph_zero (Λ : ClosedDiagram 2)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree 2 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) {x : ℂ}
    (hx : IsRenormalizedValue 2 Λ x) :
    IsCompatible 2 (RibbonGraphB.sphereGraph Λ) 0 ∧
      IsReducedValue (RibbonGraphB.sphereGraph Λ) 0 (1 / 2 * x) ∧
      IsSurgeryValue 2 (RibbonGraphB.sphereGraph Λ) 0 x := by
  have hc : IsCompatible 2 (RibbonGraphB.sphereGraph Λ) 0 :=
    isCompatible_zero (RibbonGraphB.sphereDrawing Λ) hdeg
  refine ⟨hc, ?_, isSurgeryValue_sphereGraph (by norm_num) Λ hdeg hΛ (fun i : Fin 0 => i.elim0) hx⟩
  refine isReducedValue_of_isEmpty (L := emptyLink) (Tb := emptyTube) (φ := id)
    (κ := fun i => i.elim0) (α := fun i => i.elim0) hc
    (isPresentationColouring_zero (isSurgeryPresentation_sphereGraph Λ _)) hΛ ?_
  exact (isColouredValue_zero_iff _ _ _).2 hx

/-- Value: `Z₂(S³, u_α, ω) = d(α) / 2`. Let `α` be a complex number that is not an integer or is
an even integer, and `u_α` the unknot of the 3-sphere with framing `0` coloured by the typical
module `V_α`. A class compatible with `u_α` takes the value `α + 1` modulo `2` on every meridian
of `u_α`, and with every such class the empty link presents the triple and half of the modified
dimension `d(α)` is a value of `Z₂`. -/
theorem isReducedValue_unknot_of_isCompatible {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = 2 * n) :
    ∃ Λ : ClosedDiagram 2,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule 2 α, true)))) ∧
      ∀ w, IsCompatible 2 (RibbonGraphB.sphereGraph Λ) w →
        (∀ e μ, (RibbonGraphB.sphereGraph Λ).IsMeridian e μ →
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop μ) w =
              ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        IsReducedValue (RibbonGraphB.sphereGraph Λ) w (1 / 2 * modifiedDim 2 α) := by
  have hα' : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * (2 : ℕ) :=
    hα.imp_right fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; ring⟩
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn_closure_id (typicalModule 2 α)
  refine ⟨Λ, hΛ, fun w hc => ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule 2 α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule 2 α) (typicalModule 2 α) true)))
  have hdeg : ∀ a, WeightModuleB.hasDegree 2 a (typicalModule 2 α) →
      a = ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun a ha => by
    rw [(hasDegree_typicalModule_iff 2 α a).1 ha]
    congr 1
    push_cast
    ring
  have hv := isRenormalizedValue_of_figure_eq_closure_typical (le_refl 2) hα' hΛ (a := 1)
    (by rw [one_smul]; rfl)
  rw [mul_one] at hv
  refine ⟨fun e μ hμ => ?_, (isReducedValue_sphereGraph_of_isCompatible Λ hc
    (fun _ => ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun ρ a ha => hdeg a (hcol ρ ▸ ha))
    ⟨ρ, hcol ρ ▸ WeightModuleB.projective_typicalModule hα'⟩ hv).1⟩
  obtain ⟨X, he⟩ := hμ.exists_isEdge
  obtain ⟨ρ', rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing Λ)
  exact hdeg _ (hcol ρ' ▸ hc _ _ he μ hμ)

/-- Value: the unknot coloured by `V_0`. With every class compatible with the unknot of the
3-sphere coloured by the module `V_0`, a class with the value `1` modulo `2` on the meridians,
a value of `Z₂` is `-1 / 2`: the modified dimension `d(0)` is `-1` at `r = 2`. -/
theorem isReducedValue_unknot_zero :
    ∃ Λ : ClosedDiagram 2,
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule 2 0, true)))) ∧
      ∀ w, IsCompatible 2 (RibbonGraphB.sphereGraph Λ) w →
        IsReducedValue (RibbonGraphB.sphereGraph Λ) w (-1 / 2) := by
  obtain ⟨Λ, hΛ, h⟩ := isReducedValue_unknot_of_isCompatible (α := 0) (Or.inr ⟨0, by simp⟩)
  refine ⟨Λ, hΛ, fun w hc => ?_⟩
  have h1 : modifiedDim 2 0 = -1 := by
    have h' : modifiedDim 2 0 = (-1) ^ (2 - 1) := ModifiedDim.zero 2
    rw [h']
    norm_num
  have h2 := (h w hc).2
  rw [h1] at h2
  convert h2 using 1
  ring

/-- Value, a twist. Let `α` be a complex number that is not an integer or is an even integer.
With every class compatible with the unknot of the 3-sphere with one full twist coloured by the
typical module `V_α`, a value of `Z₂` is `(1 / 2) d(α) q^((α² - 1) / 2)`: half of the modified
dimension times the twist of `V_α`. -/
theorem isReducedValue_twisted_unknot_of_isCompatible {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = 2 * n) :
    ∃ Λ : ClosedDiagram 2,
      Λ.figure = (RibbonDiagramB.twist
        (FreeMonoidalCategory.of (typicalModule 2 α, true))).closure.figure ∧
      ∀ w, IsCompatible 2 (RibbonGraphB.sphereGraph Λ) w →
        IsReducedValue (RibbonGraphB.sphereGraph Λ) w
          (1 / 2 * (modifiedDim 2 α * qPow 2 ((α ^ 2 - 1) / 2))) := by
  have hα' : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * (2 : ℕ) :=
    hα.imp_right fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; ring⟩
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_twist
    (FreeMonoidalCategory.of (typicalModule 2 α, true))).closure
  refine ⟨Λ, hΛ, fun w hc => ?_⟩
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule 2 α :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_twist (typicalModule 2 α) (typicalModule 2 α) true)))
  have hv := isRenormalizedValue_of_figure_eq_closure_typical (le_refl 2) hα' hΛ
    (WeightModuleB.hom_app_typicalModule_eq_smul _ ribbonSum_twist α)
  have e : qPow 2 ((α ^ 2 - (((2 : ℕ) : ℂ) - 1) ^ 2) / 2) = qPow 2 ((α ^ 2 - 1) / 2) := by
    congr 1
    push_cast
    ring
  rw [e] at hv
  exact (isReducedValue_sphereGraph_of_isCompatible Λ hc
    (fun _ => ((α + (2 : ℕ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun ρ a ha => (hasDegree_typicalModule_iff 2 α a).1 (hcol ρ ▸ ha))
    ⟨ρ, hcol ρ ▸ WeightModuleB.projective_typicalModule hα'⟩ hv).1

/-- Real example, the zero class. For `α` not an integer or an even integer, the module
`V_α ⊗ V_α^*` is projective and homogeneous of degree `0`, so the unknot of the 3-sphere
coloured by it, with framing `0` and the zero class, is a compatible triple; the empty link
presents it, and for the modified trace `t` half of its value on the identity of this module is
a value of `Z₂`, and its value a value of the invariant `N`. -/
theorem isReducedValue_unknot_tensor_dual {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = 2 * n)
    {t : ∀ P : (isProjective (WeightModuleB 2)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace 2 t) :
    ∃ (hP : isProjective (WeightModuleB 2) (typicalModule 2 α ⊗ (typicalModule 2 α)ᘁ))
      (Λ : ClosedDiagram 2),
      Λ.figure = RibbonDiagramB.figure (RibbonDiagramB.closure (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule 2 α ⊗ (typicalModule 2 α)ᘁ, true)))) ∧
      IsCompatible 2 (RibbonGraphB.sphereGraph Λ) 0 ∧
      IsReducedValue (RibbonGraphB.sphereGraph Λ) 0
        (1 / 2 * t ⟨_, hP⟩ (𝟙 (typicalModule 2 α ⊗ (typicalModule 2 α)ᘁ))) ∧
      IsSurgeryValue 2 (RibbonGraphB.sphereGraph Λ) 0
        (t ⟨_, hP⟩ (𝟙 (typicalModule 2 α ⊗ (typicalModule 2 α)ᘁ))) := by
  have hα' : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * (2 : ℕ) :=
    hα.imp_right fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; ring⟩
  set X : WeightModuleB 2 := typicalModule 2 α ⊗ (typicalModule 2 α)ᘁ with hX
  have hP : isProjective (WeightModuleB 2) X := by
    rw [WeightModuleB.isProjective_eq_rightIdealOf hα']
    exact ModifiedTrace.rightIdealOf_tensor_right _ (ModifiedTrace.rightIdealOf_self _) _
  have hdeg : WeightModuleB.hasDegree 2 0 X := by
    have h1 := (hasDegree_typicalModule_iff 2 α _).2 rfl
    have h2 := WeightModuleB.hasDegree_tensor h1 (WeightModuleB.hasDegree_dual h1)
    rwa [add_neg_cancel] at h2
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn_closure_id X
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = X :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id X X true)))
  have hv := isRenormalizedValue_of_figure_eq_closure (le_refl 2) hP hΛ ht
  have h := isReducedValue_sphereGraph_zero Λ (fun ρ => (hcol ρ).symm ▸ hdeg) ⟨ρ, hcol ρ ▸ hP⟩ hv
  exact ⟨hP, Λ, hΛ, h.1, h.2.1, h.2.2⟩

/-- Real example, the unknot with its compatible class. For `α` not an integer or an even
integer, the round unknot of the 3-sphere coloured by the typical module `V_α`, with the class
that takes the value `α + 1` modulo `2` on its meridians, is a compatible triple, and the empty
link presents it: for every value `x` of `F'` on the round annulus coloured `V_α`, the number
`x / 2` is a value of `Z₂`. -/
theorem isReducedValue_roundAnnulus_unknot {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = 2 * n) :
    IsCompatible 2 (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
          (typicalModule 2 α) true))
        (RibbonGraphB.sphereRoundClass (typicalModule 2 α) true
          (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + 1 : ℂ) : ℂ ⧸ _)) ∧
      ∀ x : ℂ, IsRenormalizedValue 2 (RibbonGraphB.Diagram.roundAnnulus (typicalModule 2 α) true) x →
        IsReducedValue (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
            (typicalModule 2 α) true))
          (RibbonGraphB.sphereRoundClass (typicalModule 2 α) true
            (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + 1 : ℂ) : ℂ ⧸ _)) (1 / 2 * x) := by
  have hα' : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * (2 : ℕ) :=
    hα.imp_right fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; ring⟩
  have hdeg : WeightModuleB.hasDegree 2 ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (typicalModule 2 α) := by
    refine (hasDegree_typicalModule_iff 2 α _).2 ?_
    congr 1
    push_cast
    ring
  have hc : IsCompatible 2 (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
      (typicalModule 2 α) true))
      (RibbonGraphB.sphereRoundClass (typicalModule 2 α) true
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + 1 : ℂ) : ℂ ⧸ _)) := by
    intro e Y he μ hμ
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing
      (RibbonGraphB.Diagram.roundAnnulus (typicalModule 2 α) true))
    rw [RibbonGraphB.evalLoop_sphereRoundClass_of_isMeridian _ _ _ _ μ hμ]
    have h1 : RibbonGraphB.roundSign true •
        ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = ((α + 1 : ℂ) : ℂ ⧸ _) := by
      simp [RibbonGraphB.roundSign]
    rw [h1]
    exact hdeg
  refine ⟨hc, fun x hx => ?_⟩
  refine isReducedValue_of_isEmpty (L := emptyLink) (Tb := emptyTube) (φ := id)
    (κ := fun i => i.elim0) (α := fun i => i.elim0)
    (g := fun _ => ((α + 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) hc
    ((isPresentationColouring_sphereRoundClass_iff (typicalModule 2 α) true _ _ _).2
      fun _ => by simp [RibbonGraphB.roundSign])
    ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule hα'⟩ ?_
  exact (isColouredValue_zero_iff _ _ _).2 hx

/-- Value: the round unknot of the 3-sphere coloured by the typical module `V_α`, with the class
that takes the value `α + 1` modulo `2` on its meridians, has the value `d(α) / 2`. -/
theorem isReducedValue_roundAnnulus_unknot_modifiedDim {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = 2 * n) :
    IsReducedValue (RibbonGraphB.sphereGraph (RibbonGraphB.Diagram.roundAnnulus
        (typicalModule 2 α) true))
      (RibbonGraphB.sphereRoundClass (typicalModule 2 α) true
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((α + 1 : ℂ) : ℂ ⧸ _)) (1 / 2 * modifiedDim 2 α) :=
  (isReducedValue_roundAnnulus_unknot hα).2 _ <|
    isRenormalizedValue_roundAnnulus_typical (le_refl 2) <|
      hα.imp_right fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; ring⟩

/-- Failing example. A triple that is not compatible has no value of `Z₂`. For `α` not an odd
integer the module `V_α` is not homogeneous of degree `0`; so the closure of an expression with
both ends coloured `V_α`, as the unknot coloured by the projective module `V_0`, read in the
3-sphere with the zero class, has no value of `Z₂`, whichever diagram draws it. -/
theorem not_isReducedValue_closure_of_not_odd {α : ℂ} (hα : ∀ k : ℤ, α ≠ 2 * k + 1)
    {T : RibbonDiagramB (WeightModuleB 2) (FreeMonoidalCategory.of (typicalModule 2 α, true))
      (FreeMonoidalCategory.of (typicalModule 2 α, true))}
    (Λ : ClosedDiagram 2) (hΛ : Λ.figure = T.closure.figure) (z : ℂ) :
    ¬ IsReducedValue (RibbonGraphB.sphereGraph Λ) 0 z := by
  intro h
  obtain ⟨x, ⟨ρ, s, hs, b, hb, c, hc, d, rfl⟩, hx⟩ :=
    RibbonDiagramB.mem_colours_figure_of_isotopic_closure (RibbonDiagramB.IsotopicB.refl _) hΛ
      (Relation.EqvGen.refl _)
  have hcol : Λ.colouring.ribbon ρ = typicalModule 2 α := hx
  have h0 : WeightModuleB.hasDegree 2 0 (Λ.colouring.ribbon ρ) :=
    h.isCompatible.hasDegree_zero (P := RibbonGraphB.sphereDrawing Λ) ρ
  rw [hcol, hasDegree_typicalModule_iff] at h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h0.symm)
  refine hα (k - 1) ?_
  have hk' : (k : ℂ) * 2 = α + 2 - 1 := by simpa using hk
  push_cast
  linear_combination -hk'


/-! ### A surgery link -/

/-- The class of a complex number that is not an even integer is not zero in `ℂ/2ℤ`. -/
theorem coe_ne_zero_of_forall_ne_two_mul {a : ℂ} (ha : ∀ k : ℤ, a ≠ 2 * k) :
    ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff a).1 h)
  refine ha k ?_
  rw [← hk, zsmul_eq_mul, mul_comm]

/-- Real example with a surgery link, the surgery on the unknot with framing `0`. Let `a` be a
complex number that is not an even integer. The round annulus of the cube with its vertical
framing, taken as the surgery link, presents the empty graph of a closed oriented 3-manifold
`M`, and `M` carries a class `ω` with the value `a` on the meridian of the annulus. The triple
`(M, ∅, ω)` is compatible, and its linking matrix is `(0)`, of signature `0`: for every value
`v` of `F'` on the round annulus coloured by the reduced Kirby colour `Ω̃_a`, the number `v / 2`
is a value of `Z₂(M, ∅, ω)`. -/
theorem exists_isReducedValue_roundAnnulus_link (X : WeightModuleB 2) {a : ℂ}
    (ha : ∀ k : ℤ, a ≠ 2 * k) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ IsCompatible 2 T w ∧
        ∀ v : ℂ, IsColouredValue 2 (RibbonGraphB.Diagram.roundAnnulus X true)
            (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => reducedKirbyColor a) v →
          IsReducedValue T w (1 / 2 * v) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hstr, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop X
      ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hc : IsCompatible 2 T w := fun e _ _ μ hμ =>
    (T.not_isMeridian_of_strands_eq_empty hstr e μ hμ).elim
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT, hc, fun v hv => ?_⟩
  exact isReducedValue_of_knot_zero.2 (α := fun _ => a) hc ⟨hP, hw⟩
    (coe_ne_zero_of_forall_ne_two_mul ha) rfl hv sphereLinkingNumber_corePair_roundLinkTube

/-- Real example, a class with odd integral values (Remark 6.21 of the source): a triple where
`Z₂` is defined and the invariant `N` is not. The round annulus of the cube with its vertical
framing, taken as the surgery link, presents the empty graph of a closed oriented 3-manifold
`M`, and `M` carries a class `ω` with the value `1` on the meridian of the annulus and integral
values on all closed curves. The triple `(M, ∅, ω)` is compatible; it has no value of `N` at
`r = 2`, as the class is integral and no edge has a projective colour; and for every value `v`
of `F'` on the round annulus coloured by the reduced Kirby colour `Ω̃_1 = (1 / 2) V_2`, the
number `v / 2` is a value of `Z₂(M, ∅, ω)`. -/
theorem exists_isReducedValue_roundAnnulus_link_one (X : WeightModuleB 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ IsCompatible 2 T w ∧ (∀ x : ℂ, ¬ IsSurgeryValue 2 T w x) ∧
        ∀ v : ℂ, IsColouredValue 2 (RibbonGraphB.Diagram.roundAnnulus X true)
            (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => reducedKirbyColor 1) v →
          IsReducedValue T w (1 / 2 * v) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, hstr, hP, hw, hint⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_intCast X 1
  have hc : IsCompatible 2 T w := fun e _ _ μ hμ =>
    (T.not_isMeridian_of_strands_eq_empty hstr e μ hμ).elim
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT, hc, fun x hx => ?_,
    fun v hv => ?_⟩
  · rcases hx.exists_loop_not_integral_or_projective with ⟨y, γ, hγ⟩ | ⟨z, hz, -⟩
    · obtain ⟨m, hm⟩ := hint y γ
      exact hγ m hm
    · rw [hstr] at hz
      exact hz
  · have h1 : ∀ k : ℤ, (1 : ℂ) ≠ 2 * k := fun k h => by
      have h2 : ((1 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; exact h
      have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    exact isReducedValue_of_knot_zero.2 (α := fun _ => 1) hc
      ⟨hP, fun ρ p u v' hd μ hμ => by simpa using hw ρ p u v' hd μ hμ⟩
      (by simpa using coe_ne_zero_of_forall_ne_two_mul h1) (by simp) hv
      sphereLinkingNumber_corePair_roundLinkTube

/-- Value: the reduced Kirby colour on the unknot.  For `a` not an even integer `F'` of the round
annulus coloured by `Ω̃_a` is `-2 / (i^a - i^{-a})²`, which is `d(a + 1)² / 2`. -/
theorem isColouredValue_roundAnnulus_reducedKirbyColor (X : WeightModuleB 2) {a : ℂ}
    (ha : ∀ k : ℤ, a ≠ 2 * k) :
    IsColouredValue 2 (RibbonGraphB.Diagram.roundAnnulus X true) (fun _ : Fin 1 => (0 : Fin 1))
      (fun _ => reducedKirbyColor a) (-2 / (qPow 2 a - qPow 2 (-a)) ^ 2) := by
  have hα : (∀ n : ℤ, a + 1 ≠ n) ∨ ∃ n : ℤ, a + 1 = n * ((2 : ℕ) : ℂ) := by
    by_contra! h
    obtain ⟨⟨n, hn⟩, h⟩ := h
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := n.even_or_odd
    · exact h k (by rw [hn]; push_cast; ring)
    · exact ha k (by push_cast at hn; linear_combination hn)
  have h := isColouredValue_of_values (le_refl 2) (Λ := RibbonGraphB.Diagram.roundAnnulus X true)
    (0 : Fin 1) (reducedKirbyColor a) (fun _ => modifiedDim 2 (a + 1)) fun U hU => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hU)
      exact ⟨_, RibbonGraphB.Diagram.isRecolouring_roundAnnulus _ X true _,
        isRenormalizedValue_roundAnnulus_typical (le_refl 2) hα⟩
  convert h using 1
  rw [reducedKirbyColor, Finsupp.sum_single_index (zero_mul _), modifiedDim_two_add_one]
  have h0 : qPow 2 a - qPow 2 (-a) ≠ 0 := fun h0 =>
    let ⟨k, hk⟩ := (qPow_two_sub_qPow_two_neg_eq_zero_iff a).1 h0
    ha k hk
  field_simp
  linear_combination -Complex.I_sq

/-- Value: `Z₂(S² × S¹, ∅, ω) = -(i^a - i^{-a})⁻²`.  Here `S² × S¹` is the surgery on the round
unknot with framing `0`, and `ω` takes on its meridian the class of `a`, not an even integer. -/
theorem isReducedValue_of_roundLinkTube {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {X : WeightModuleB 2} {a : ℂ}
    (ha : ∀ k : ℤ, a ≠ 2 * k) (hT : T.support = ∅)
    (hP : IsPresentationColouring roundLinkTube φ (RibbonGraphB.Diagram.roundAnnulus X true)
      (fun _ => (0 : Fin 1)) T w fun _ => ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsReducedValue T w (-1 / (qPow 2 a - qPow 2 (-a)) ^ 2) := by
  convert isReducedValue_of_knot_zero.2 (α := fun _ => a)
    (fun e _ _ μ hμ => (T.not_isMeridian_of_strands_eq_empty
      (T.strands_eq_empty_of_support_eq_empty hT) e μ hμ).elim)
    hP (coe_ne_zero_of_forall_ne_two_mul ha) rfl
    (isColouredValue_roundAnnulus_reducedKirbyColor X ha)
    sphereLinkingNumber_corePair_roundLinkTube using 1
  ring

/-- Value: if `ω` takes the value `1` on the meridian, where the invariant `N` is not defined, then
`Z₂(S² × S¹, ∅, ω) = 1 / 4`. -/
theorem isReducedValue_of_roundLinkTube_one {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {X : WeightModuleB 2}
    (hT : T.support = ∅)
    (hP : IsPresentationColouring roundLinkTube φ (RibbonGraphB.Diagram.roundAnnulus X true)
      (fun _ => (0 : Fin 1)) T w fun _ => ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsReducedValue T w (1 / 4) := by
  convert isReducedValue_of_roundLinkTube (a := 1) (fun k hk => ?_) hT hP using 1
  · rw [qPow_two_one_eq_I, qPow_two_neg_one_eq_neg_I, sub_neg_eq_add, ← two_mul, mul_pow,
      Complex.I_sq]
    norm_num
  · have hk : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega

/-- Real example: such a triple exists for every `a` that is not an even integer. -/
theorem exists_isReducedValue_zeroSurgery {a : ℂ} (ha : ∀ k : ℤ, a ≠ 2 * k) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.support = ∅ ∧ IsReducedValue T w (-1 / (qPow 2 a - qPow 2 (-a)) ^ 2) := by
  obtain ⟨M, _, _, _, o, φ, T, w, hT, -, hP, hw⟩ :=
    exists_isSurgeryPresentation_roundLinkTube_evalLoop (typicalModule 2 0)
      ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, T, w, hT,
    isReducedValue_of_roundLinkTube ha hT ⟨hP, hw⟩⟩

/-! ### Invariance under diffeomorphisms of triples -/

/-- Property. The values of `Z₂` are invariants of the triple: if `f` is an
orientation-preserving diffeomorphism which carries the graph `T` to the graph `T'` and through
which the class `ω'` pulls back to the class `ω`, the triples `(M, T, ω)` and `(M', T', ω')`
have the same values.  A presentation of the first through the surgery map `φ` is a presentation
of the second through `f ∘ φ`, with the same link, diagram and colours. -/
theorem IsTripleDiffeomorphism.isReducedValue_iff {M' : Type u} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T' : RibbonGraphB.InManifold (WeightModuleB 2) o'}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsTripleDiffeomorphism f T w T' w') (z : ℂ) :
    IsReducedValue T' w' z ↔ IsReducedValue T w z := by
  constructor
  · rintro ⟨hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, hn, hα, hv, rfl⟩
    exact ⟨h.isCompatible_iff.1 hc, n, L, Tb, fun y => f.symm (φ y), Λ, κ, g, α, v,
      h.symm.isPresentationColouring_iff.2 hP, hn, hα, hv, rfl⟩
  · rintro ⟨hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, hn, hα, hv, rfl⟩
    exact ⟨h.isCompatible_iff.2 hc, n, L, Tb, fun y => f (φ y), Λ, κ, g, α, v,
      h.isPresentationColouring_iff.2 hP, hn, hα, hv, rfl⟩

end Value

end CGP
