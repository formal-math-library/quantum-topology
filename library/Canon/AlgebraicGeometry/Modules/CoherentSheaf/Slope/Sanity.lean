import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Slope
import Canon.AlgebraicGeometry.Modules.TensorTwist.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.RingTheory.KrullDimension.Field

universe u

open Polynomial CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

namespace Modules

private lemma support_eq_of_iso {A B : Z.Modules}
    (φ : A ≅ B) : support A = support B := by
  refine Set.ext fun p => ?_
  have stalkIso :=
    (TopCat.Presheaf.stalkFunctor Ab.{u} p).mapIso ((toPresheaf Z).mapIso φ)
  simp only [not_subsingleton_iff_nontrivial, AddCommGrpCat.isZero_iff_subsingleton,
    Set.mem_ofPred_eq, TopCat.Presheaf.stalkSupport, support]
  exact Equiv.nontrivial_congr stalkIso.addCommGroupIsoToAddEquiv.toEquiv

private lemma dimension_eq_of_iso {A B : Z.Modules}
    (φ : A ≅ B) : dimension A = dimension B := by
  rw [dimension, dimension, support_eq_of_iso φ]

/-- A zero sheaf has dimension `⊥`, because its support is empty. -/
theorem dimension_eq_bot_of_isZero {A : Z.Modules}
    (hA : IsZero A) : dimension A = ⊥ := by
  have stalkZero (p : Z) : IsZero (A.presheaf.stalk p) := by
    have zeroMod : @IsZero (SheafOfModules Z.ringCatSheaf) _ A := hA
    have zeroPre := Functor.map_isZero (SheafOfModules.forget Z.ringCatSheaf) zeroMod
    have zeroAb :=
      Functor.map_isZero (PresheafOfModules.toPresheaf Z.ringCatSheaf.obj) zeroPre
    exact Functor.map_isZero (TopCat.Presheaf.stalkFunctor Ab.{u} p) zeroAb
  rw [dimension, topologicalKrullDim, Order.krullDim_eq_bot_iff]
  refine ⟨fun T => ?_⟩
  obtain ⟨⟨p, hp⟩, -⟩ := T.isIrreducible.nonempty
  simp only [not_subsingleton_iff_nontrivial, AddCommGrpCat.isZero_iff_subsingleton,
    Set.mem_ofPred_eq, TopCat.Presheaf.stalkSupport, support] at hp
  exact absurd hp (not_nontrivial_iff_subsingleton.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp (stalkZero p)))

/-- A sheaf on `Z` never has dimension larger than that of `Z`. -/
theorem dimension_le_topologicalKrullDim
    (A : Z.Modules) : dimension A ≤ topologicalKrullDim Z :=
  topologicalKrullDim_subspace_le Z (support A)

/-- The stalks of `𝒪_Z` are all nonzero. Indeed, if the germ at `p` of the global section `1`
vanished, then `1` would become `0` on some neighbourhood of `p`, and passing to the local ring
`𝒪_{Z,p}` would yield `1 = 0` there. -/
theorem nontrivial_stalk_unit (p : Z) : Nontrivial
    ((presheaf (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).stalk p) := by
  refine nontrivial_of_ne
    ((presheaf
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).germ ⊤ p trivial
        (show Γ(Z, ⊤) from 1)) 0 fun eqZero => ?_
  have eqGerm := eqZero.trans
    (map_zero ((presheaf
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).germ ⊤ p trivial).hom).symm
  obtain ⟨W, memW, r, s, agree⟩ :=
    TopCat.Presheaf.germ_eq _ p (U := ⊤) (V := ⊤) trivial trivial _ _ eqGerm
  rw [map_zero] at agree
  have resOne : (Z.presheaf.map r.op (1 : Γ(Z, ⊤))) = 0 := agree
  have oneZero := congrArg (Z.presheaf.germ W p memW) resOne
  simp only [map_zero, map_one] at oneZero
  exact one_ne_zero oneZero

/-- The support of `𝒪_Z` is the whole space. -/
theorem support_unit :
    support (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun p => ?_
  simp only [not_subsingleton_iff_nontrivial, AddCommGrpCat.isZero_iff_subsingleton,
    Set.mem_ofPred_eq, TopCat.Presheaf.stalkSupport, support]
  exact nontrivial_stalk_unit p

/-- The structure sheaf has the dimension of the scheme, `d(𝒪_Z) = dim Z`. -/
theorem dimension_unit : dimension
    (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) = topologicalKrullDim Z := by
  change topologicalKrullDim
    (support (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) = topologicalKrullDim Z
  rw [support_unit]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph

/-- Purity holds trivially for the zero sheaf, which has no nonzero subsheaf. -/
theorem isPure_of_isZero {A : Z.Modules}
    (hA : IsZero A) : A.IsPure :=
  fun _ j _ hG => (hG (IsZero.of_mono j hA)).elim

/-- Purity passes to nonzero subsheaves, which moreover keep the same dimension. -/
theorem IsPure.of_mono {A B : Z.Modules}
    (hA : A.IsPure) (j : B ⟶ A) [Mono j] (hB : ¬ IsZero B) : B.IsPure :=
  fun _ k _ hG => (hA (k ≫ j) hG).trans (hA j hB).symm

/-- Purity fails as soon as there is a nonzero subsheaf of strictly lower dimension, for
instance a skyscraper in a sheaf of positive dimension. -/
theorem not_isPure_of_dimension_lt {A B : Z.Modules}
    (j : B ⟶ A) [Mono j]
    (hB : ¬ IsZero B) (smaller : B.dimension < A.dimension) :
    ¬ A.IsPure :=
  fun hA => absurd (hA j hB) smaller.ne

/-- When `A` itself has dimension `< e`, the subsheaf `A_<` is all of `A`. -/
theorem lowerDimPart_eq_top
    {e : WithBot ℕ∞} {A : Z.Modules} (hA : A.dimension < e) :
    lowerDimPart e A = ⊤ := by
  have topLt : dimension ((⊤ : Subobject A) : Z.Modules) < e :=
    (dimension_eq_of_iso (asIso (⊤ : Subobject A).arrow)).trans_lt hA
  have greatest : IsGreatest {S : Subobject A | dimension (S : Z.Modules) < e} ⊤ :=
    ⟨topLt, fun _ _ => le_top⟩
  have attained : ∃ T : Subobject A,
      IsGreatest {S : Subobject A | dimension (S : Z.Modules) < e} T := ⟨⊤, greatest⟩
  rw [lowerDimPart, dif_pos attained]
  exact attained.choose_spec.unique greatest

/-- For `d = ⊥` the subsheaf `A_<` is zero, as no dimension is `< ⊥`. -/
theorem lowerDimPart_bot
    (A : Z.Modules) : lowerDimPart ⊥ A = ⊥ := by
  rw [lowerDimPart, dif_neg]
  rintro ⟨S, hS, -⟩
  have below : dimension (S : Z.Modules) < ⊥ := hS
  exact not_lt_bot below

/-- The saturation of `S` is all of `A` whenever `d(A/S) < d(A)`, as happens on a curve when
`A/S` is torsion. -/
theorem saturation_eq_top_of_dimension_lt {A : Z.Modules}
    (S : Subobject A) (hS : (cokernel S.arrow).dimension < A.dimension) :
    saturation S = ⊤ := by
  rw [saturation, lowerDimPart_eq_top hS, Subobject.pullback_top]

/-- Saturating a subsheaf can only enlarge it. -/
theorem le_saturation {A : Z.Modules}
    (S : Subobject A) : S ≤ saturation S := by
  rw [saturation, Subobject.pullback_obj]
  refine Subobject.le_mk_of_comm
    (pullback.lift 0 S.arrow ?_) (pullback.lift_snd _ _ _)
  simp

/-- `A` is saturated as a subsheaf of itself. -/
theorem isSaturated_top (A : Z.Modules) : IsSaturated (⊤ : Subobject A) := by
  unfold IsSaturated
  exact top_unique (le_saturation ⊤)

/-- Characterisation: for pure `A` and `d = d(A)` one has `A_< = 0`, since no nonzero subsheaf has
smaller dimension. It matters here that `A_<` is defined with the strict inequality `<`. -/
theorem lowerDimPart_eq_bot_of_isPure
    {A : Z.Modules} (hA : A.IsPure) : lowerDimPart A.dimension A = ⊥ := by
  by_cases noDim : A.dimension = ⊥
  · rw [noDim, lowerDimPart_bot]
  have botZero : IsZero ((⊥ : Subobject A) : Z.Modules) :=
    IsZero.of_iso (isZero_zero Z.Modules) Subobject.botCoeIsoZero
  have botLt : dimension ((⊥ : Subobject A) : Z.Modules) < A.dimension := by
    rw [dimension_eq_bot_of_isZero botZero]
    exact bot_lt_iff_ne_bot.mpr noDim
  have onlyBot : ∀ S : Subobject A,
      dimension (S : Z.Modules) < A.dimension → S ≤ ⊥ := by
    intro S hS
    have zeroS : IsZero (S : Z.Modules) := by
      by_contra nonzero
      exact hS.ne (hA S.arrow nonzero)
    have zeroArrow : S.arrow = 0 := zeroS.eq_of_src _ _
    exact ((Subobject.mk_arrow S).symm.trans
      (Subobject.mk_eq_bot_iff_zero.mpr zeroArrow)).le
  have greatest :
      IsGreatest {S : Subobject A | dimension (S : Z.Modules) < A.dimension} ⊥ :=
    ⟨botLt, fun S hS => onlyBot S hS⟩
  have attained : ∃ T : Subobject A,
      IsGreatest {S : Subobject A | dimension (S : Z.Modules) < A.dimension} T :=
    ⟨⊥, greatest⟩
  rw [lowerDimPart, dif_pos attained]
  exact attained.choose_spec.unique greatest

/-- Test (the case `V = 0` of Simpson's statement that `E/V^sat` is pure): in a pure sheaf the
zero subsheaf is saturated. In particular saturated subsheaves may be proper. -/
theorem isSaturated_bot_of_isPure
    {A : Z.Modules} (hA : A.IsPure) : IsSaturated (⊥ : Subobject A) := by
  have arrowZero : (⊥ : Subobject A).arrow = 0 :=
    IsZero.eq_of_src
      (IsZero.of_iso (isZero_zero Z.Modules) Subobject.botCoeIsoZero) _ _
  have projIso : IsIso (cokernel.π (⊥ : Subobject A).arrow) := by
    rw [arrowZero]
    infer_instance
  have sameDim := dimension_eq_of_iso (asIso (cokernel.π (⊥ : Subobject A).arrow))
  have pureQuot : (cokernel (⊥ : Subobject A).arrow).IsPure := fun _ k _ hG =>
    (hA (k ≫ inv (cokernel.π (⊥ : Subobject A).arrow)) hG).trans sameDim
  have quotArrowZero :
      (⊥ : Subobject (cokernel (⊥ : Subobject A).arrow)).arrow = 0 :=
    IsZero.eq_of_src
      (IsZero.of_iso (isZero_zero Z.Modules) Subobject.botCoeIsoZero) _ _
  unfold IsSaturated saturation
  rw [sameDim, lowerDimPart_eq_bot_of_isPure pureQuot, Subobject.pullback_obj]
  refine Subobject.mk_eq_bot_iff_zero.mpr ?_
  refine (cancel_mono (cokernel.π (⊥ : Subobject A).arrow)).mp ?_
  refine pullback.condition.symm.trans ?_
  rw [quotArrowZero, Limits.comp_zero, Limits.zero_comp]

/-- Non-instance: if `S ⊊ A` and `d(A/S) < d(A)`, then `S` is not saturated, because its
saturation is `A`. The ideal sheaf of a point on a curve is an example. -/
theorem not_isSaturated_of_dimension_lt {A : Z.Modules}
    (S : Subobject A) (hS : (cokernel S.arrow).dimension < A.dimension)
    (proper : S ≠ ⊤) : ¬ IsSaturated S :=
  fun sat => proper (sat.symm.trans (saturation_eq_top_of_dimension_lt S hS))

end Modules

/-- A family with at least one member cannot be `k`-bounded when there are no planes. -/
theorem LinearSections.not_isKBounded_of_isEmpty {A B : Scheme.{u}}
    (D : LinearSections A B) [IsEmpty D.Planes]
    {K : Type u} [Field K] (f : B ⟶ Spec (.of K))
    {𝒢 : Set A.Modules} {M : A.Modules} (hM : M ∈ 𝒢) :
    ¬ D.IsKBounded f 𝒢 := by
  intro bounded
  obtain ⟨_, _, cover⟩ := bounded
  obtain ⟨_, _, inhabited, _⟩ := cover M hM
  exact isEmptyElim inhabited.some

/-- Suppose some plane exists and a single bounded family contains the restriction of each member
to each plane. Then the original family is `k`-bounded. -/
theorem LinearSections.isKBounded_of_forall {A B : Scheme.{u}}
    (D : LinearSections A B) [Nonempty D.Planes]
    {K : Type u} [Field K] (f : B ⟶ Spec (.of K))
    {𝒢 : Set A.Modules} {ℛ : Set B.Modules}
    (bounded : Modules.IsBoundedFamily f ℛ)
    (restr : ∀ M ∈ 𝒢, ∀ s, (Modules.pullback (D.embed s)).obj M ∈ ℛ) :
    D.IsKBounded f 𝒢 :=
  ⟨ℛ, bounded, fun M hM =>
    ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun s _ => restr M hM s⟩⟩

namespace HilbertPolynomialData

variable (H : HilbertPolynomialData Z)

/-- The Hilbert polynomial of `𝒪_{ℙ³}`, namely `(n+1)(n+2)(n+3)/6` in expanded form. -/
private noncomputable def p3 : ℚ[X] :=
  C (1 / 6) * X ^ 3 + X ^ 2 +
    C (11 / 6) * X + 1

/-- The Hilbert polynomial of `𝒪_{ℙ²}`, namely `(n+1)(n+2)/2` in expanded form. -/
private noncomputable def p2 : ℚ[X] :=
  C (1 / 2) * X ^ 2 +
    C (3 / 2) * X + 1

private lemma p3_natDegree : p3.natDegree = 3 := by
  unfold p3
  compute_degree!

private lemma p2_natDegree : p2.natDegree = 2 := by
  unfold p2
  compute_degree!

private lemma lin_natDegree {s : ℚ} (t : ℚ) (hs : s ≠ 0) :
    (C s * X + C t).natDegree = 1 :=
  natDegree_linear hs

private lemma rank_of_linear {A : Z.Modules}
    {s : ℚ} (t : ℚ) (hs : s ≠ 0)
    (hA : H.hilbertPoly A = C s * X + C t) :
    H.rank A = s := by
  rw [rank, hA, leadingCoeff_linear hs, lin_natDegree t hs, Nat.factorial_one,
    Nat.cast_one, mul_one]

/-- The rank is `1` for any sheaf sharing its Hilbert polynomial with `𝒪_{ℙ³}`. -/
theorem rank_of_projectiveSpace {A : Z.Modules}
    (hA : H.hilbertPoly A = p3) : H.rank A = 1 := by
  rw [rank, hA, leadingCoeff, p3_natDegree]
  norm_num [Nat.factorial, coeff_C, coeff_one, coeff_X, p3]

/-- On a conic, a line bundle has `p = 2n + t`; its rank in this sense is `1 · deg X = 2` rather
than `1`. -/
theorem rank_of_conic_line {A : Z.Modules}
    (t : ℚ) (hA : H.hilbertPoly A = C 2 * X + C t) : H.rank A = 2 :=
  H.rank_of_linear t two_ne_zero hA

/-- Writing `p = n³/3! + 2 n²/2! + …` for `𝒪_{ℙ³}` shows that `a = 2`. -/
theorem secondCoeff_of_projectiveSpace {A : Z.Modules}
    (hA : H.hilbertPoly A = p3) : H.secondCoeff A = 2 := by
  have degNe : ¬ (3 : ℕ) = 0 := by decide
  rw [secondCoeff, hA, p3_natDegree, if_neg degNe]
  norm_num [Nat.factorial, coeff_C, coeff_one, coeff_X, p3]

/-- If the Hilbert polynomial is constant, as for a zero-dimensional sheaf, then `a = 0`. -/
theorem secondCoeff_of_constant {A : Z.Modules}
    (t : ℚ) (hA : H.hilbertPoly A = C t) : H.secondCoeff A = 0 := by
  rw [secondCoeff, hA, natDegree_C, if_pos rfl]

/-- Normalizing does not change the Hilbert polynomial of `𝒪_{ℙ²}`, whose rank is `1`. -/
theorem normalizedHilbertPoly_of_projectivePlane {A : Z.Modules}
    (hA : H.hilbertPoly A = p2) : H.normalizedHilbertPoly A = p2 := by
  have rankOne : H.rank A = 1 := by
    rw [rank, hA, leadingCoeff, p2_natDegree]
    norm_num [Nat.factorial, coeff_C, coeff_one, coeff_X, p2]
  rw [normalizedHilbertPoly, rankOne, hA, inv_one, C_1, one_mul]

/-- Multiplying `p(A)` by a nonzero constant, as in passing from `A` to `A ⊕ A`, leaves the
normalized Hilbert polynomial alone. -/
theorem normalizedHilbertPoly_of_eq_C_mul {A B : Z.Modules}
    {t : ℚ} (ht : t ≠ 0)
    (hAB : H.hilbertPoly A = C t * H.hilbertPoly B) :
    H.normalizedHilbertPoly A = H.normalizedHilbertPoly B := by
  have rankMul : H.rank A = t * H.rank B := by
    unfold rank
    rw [hAB, natDegree_C_mul ht, leadingCoeff_mul, leadingCoeff_C, mul_assoc]
  unfold normalizedHilbertPoly
  rw [rankMul, hAB, ← mul_assoc, ← C_mul, mul_inv_rev, inv_mul_cancel_right₀ ht]

/-- For a nonzero sheaf of dimension zero, `p` is a constant `t ≠ 0` and `r = t`, whence
`p / r = 1`. -/
theorem normalizedHilbertPoly_of_constant {A : Z.Modules}
    {t : ℚ} (ht : t ≠ 0) (hA : H.hilbertPoly A = C t) :
    H.normalizedHilbertPoly A = 1 := by
  have rankEq : H.rank A = t := by
    rw [rank, hA, leadingCoeff_C, natDegree_C, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [normalizedHilbertPoly, rankEq, hA, ← C_mul, inv_mul_cancel₀ ht, C_1]

/-- The slope `μ = a / r` of `𝒪_{ℙ³}` equals `2`. -/
theorem slope_of_projectiveSpace {A : Z.Modules}
    (hA : H.hilbertPoly A = p3) : H.slope A = 2 := by
  rw [slope, H.secondCoeff_of_projectiveSpace hA, H.rank_of_projectiveSpace hA]
  norm_num

/-- On a conic, the line bundle whose Hilbert polynomial is `2n + 3` has slope `μ = 3 / 2`. -/
theorem slope_of_conic_line {A : Z.Modules}
    (hA : H.hilbertPoly A = C 2 * X + C 3) : H.slope A = 3 / 2 := by
  have rankTwo := H.rank_of_conic_line 3 hA
  rw [slope, rankTwo, secondCoeff, hA, lin_natDegree 3 two_ne_zero, if_neg one_ne_zero]
  norm_num [coeff_C, coeff_one, coeff_X]

/-- A zero-dimensional sheaf, whose Hilbert polynomial is constant, has `a = 0` and therefore
`μ = 0`. -/
theorem slope_of_constant {A : Z.Modules}
    (t : ℚ) (hA : H.hilbertPoly A = C t) : H.slope A = 0 := by
  have coeffZero := H.secondCoeff_of_constant t hA
  rw [slope, coeffZero, zero_div]

/-- A conic has `p(𝒪_X) = 2n + 1`, and its degree is `deg X = 2`. -/
theorem ambientDegree_of_conic
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 2 * X + C 1) :
    H.ambientDegree = 2 :=
  H.rank_of_linear 1 two_ne_zero unitPoly

/-- The line `ℙ¹` has `p(𝒪_X) = n + 1`, and its degree is `deg X = 1`. -/
theorem ambientDegree_of_projectiveLine
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 1 * X + C 1) :
    H.ambientDegree = 1 :=
  H.rank_of_linear (s := 1) 1 one_ne_zero unitPoly

/-- A sheaf on a conic with `p = 4n + t` has `r = 4`, so its normalized rank is
`r / deg X = 2`. -/
theorem genericRank_of_conic {A : Z.Modules}
    (t : ℚ)
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 2 * X + C 1)
    (hA : H.hilbertPoly A = C 4 * X + C t) :
    H.genericRank A = 2 := by
  rw [genericRank, H.ambientDegree_of_conic unitPoly, unitPoly, hA,
    lin_natDegree 1 two_ne_zero]
  norm_num [coeff_one, coeff_C, coeff_X]

/-- Torsion sheaves on a conic, those with `p` constant, have generic rank zero. -/
theorem genericRank_of_torsion {A : Z.Modules}
    (t : ℚ)
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 2 * X + C 1)
    (hA : H.hilbertPoly A = C t) :
    H.genericRank A = 0 := by
  rw [genericRank, H.ambientDegree_of_conic unitPoly, unitPoly, hA,
    lin_natDegree 1 two_ne_zero]
  norm_num [coeff_one, coeff_C]

/-- On `ℙ¹` the sheaf `𝒪(d)` has Hilbert polynomial `n + d + 1`, and its degree is `d`. -/
theorem degree_of_projectiveLine {A : Z.Modules}
    (d : ℚ)
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 1 * X + C 1)
    (hA : H.hilbertPoly A = C 1 * X + C (d + 1)) :
    H.degree A = d := by
  have rankOne : H.genericRank A = 1 := by
    rw [genericRank, H.ambientDegree_of_projectiveLine unitPoly, unitPoly, hA,
      lin_natDegree 1 one_ne_zero]
    norm_num [coeff_one, coeff_C, coeff_X]
  rw [degree, rankOne, unitPoly, hA, lin_natDegree 1 one_ne_zero]
  norm_num [coeff_one, coeff_C, coeff_X]

/-- A torsion sheaf of length `t` on a conic has `p = t`, and its degree is that length. -/
theorem degree_of_torsion {A : Z.Modules}
    (t : ℚ)
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 2 * X + C 1)
    (hA : H.hilbertPoly A = C t) :
    H.degree A = t := by
  rw [degree, H.genericRank_of_torsion t unitPoly hA, unitPoly, hA,
    lin_natDegree 1 two_ne_zero]
  norm_num [coeff_one, coeff_C]

/-- A rank 2 bundle on a conic with `p = 4n + 8` is of degree `6`, which gives the slope
`6 / 2 = 3`. -/
theorem bundleSlope_of_conic
    {A : Z.Modules}
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 2 * X + C 1)
    (hA : H.hilbertPoly A = C 4 * X + C 8) :
    H.bundleSlope A = 3 := by
  rw [bundleSlope, degree, H.genericRank_of_conic 8 unitPoly hA, unitPoly, hA,
    lin_natDegree 1 two_ne_zero]
  norm_num [coeff_one, coeff_C, coeff_X]

/-- For sheaves of generic rank `1`, normalizing the degree changes nothing. -/
theorem normalizedCurveDegree_of_genericRank_one
    {A : Z.Modules} (rankOne : H.genericRank A = 1) :
    H.normalizedCurveDegree A = H.degree A := by
  rw [normalizedCurveDegree, rankOne]
  ring

/-- The normalization of FGV: a sheaf of generic rank `r` and degree `r (r - 1) (g - 1)`, such as
`𝒪 ⊕ Ω ⊕ ⋯ ⊕ Ω^{r-1}`, has normalized degree `0`. -/
theorem normalizedCurveDegree_of_degree_eq
    {A : Z.Modules} {r : ℚ} (rankEq : H.genericRank A = r)
    (degEq : H.degree A = r * (r - 1) * (H.genus - 1)) :
    H.normalizedCurveDegree A = 0 := by
  rw [normalizedCurveDegree, degEq, rankEq]
  ring

/-- The sheaf `free J` is finitely presented when `J` is finite: it is the cokernel of
`0 : free ∅ ⟶ free J`. -/
private lemma isFinitePresentation_free
    (J : Type u) [Finite J] : SheafOfModules.IsFinitePresentation
      (R := Z.ringCatSheaf) (SheafOfModules.free J) := by
  let P := SheafOfModules.presentationOfIsCokernelFree
    (ι := PEmpty.{u + 1}) (0 : SheafOfModules.free PEmpty ⟶
      SheafOfModules.free (R := Z.ringCatSheaf) J)
    (𝟙 _) (by simp)
    (CokernelCofork.IsColimit.ofId _ rfl)
  have finData : P.quasicoherentData.IsFinitePresentation := by
    constructor <;> intro _ <;> constructor
    · exact ⟨inferInstanceAs (Finite J)⟩
    · exact ⟨inferInstanceAs (Finite PEmpty)⟩
  exact SheafOfModules.IsFinitePresentation.mk.{u, u, u} ⟨_, finData⟩

private lemma isFinitePresentation_unit : SheafOfModules.IsFinitePresentation
    (R := Z.ringCatSheaf) (SheafOfModules.unit Z.ringCatSheaf) := by
  have single := coproductUniqueIso fun _ : PUnit.{u + 1} =>
    SheafOfModules.unit Z.ringCatSheaf
  exact (SheafOfModules.isFinitePresentation Z.ringCatSheaf).prop_of_iso single
    (isFinitePresentation_free PUnit)

private lemma isZero_free_empty : IsZero
    (SheafOfModules.free (R := Z.ringCatSheaf) (ULift.{u} (Fin 0))) := by
  refine IsInitial.isZero (IsInitial.ofUniqueHom
    (fun _ => Sigma.desc fun i => Fin.elim0 i.down) fun _ _ => ?_)
  exact Sigma.hom_ext _ _ fun i => Fin.elim0 i.down

private lemma isFinitePresentation_twist_iterate
    (n : ℕ) {A : Z.Modules}
    (hA : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) A) :
    SheafOfModules.IsFinitePresentation
      (R := Z.ringCatSheaf) (H.twist.obj^[n] A) := by
  induction n generalizing A with
  | zero => exact hA
  | succ m ih => exact ih (H.isFinitePresentation_twist A hA)

private lemma eulerChar_twist_iterate_additive
    (n : ℕ) (T : ShortComplex Z.Modules) (hT : T.ShortExact)
    (fp₁ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₁)
    (fp₂ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₂)
    (fp₃ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₃) :
    H.eulerChar (H.twist.obj^[n] T.X₂) = H.eulerChar (H.twist.obj^[n] T.X₁) +
      H.eulerChar (H.twist.obj^[n] T.X₃) := by
  induction n generalizing T with
  | zero => exact H.eulerChar_additive T hT fp₁ fp₂ fp₃
  | succ m ih =>
    have twisted := H.shortExact_twist T hT fp₁ fp₂ fp₃
    exact ih (T.map H.twist) twisted
      (H.isFinitePresentation_twist _ fp₁)
      (H.isFinitePresentation_twist _ fp₂)
      (H.isFinitePresentation_twist _ fp₃)

/-- The Hilbert polynomial is additive on short exact sequences of coherent sheaves. -/
private lemma hilbertPoly_shortExact
    (T : ShortComplex Z.Modules) (hT : T.ShortExact)
    (fp₁ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₁)
    (fp₂ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₂)
    (fp₃ : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) T.X₃) :
    H.hilbertPoly T.X₂ =
      H.hilbertPoly T.X₁ + H.hilbertPoly T.X₃ := by
  have agree (m : ℕ) : Polynomial.eval (m : ℚ) (H.hilbertPoly T.X₂) =
      Polynomial.eval (m : ℚ) (H.hilbertPoly T.X₁ + H.hilbertPoly T.X₃) := by
    simp only [eval_add, H.hilbertPoly_eval _ fp₁,
      H.hilbertPoly_eval _ fp₂, H.hilbertPoly_eval _ fp₃]
    rw [H.eulerChar_twist_iterate_additive m T hT fp₁ fp₂ fp₃, Int.cast_add]
  exact eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ))
      Nat.cast_injective fun m => agree m)

/-- The last summand of a free sheaf splits off: `𝒪^(r+1) ≅ 𝒪^r ⊞ 𝒪`. -/
private noncomputable def freeSuccIso (r : ℕ) : SheafOfModules.free
    (R := Z.ringCatSheaf) (ULift.{u} (Fin (r + 1))) ≅
      SheafOfModules.free (ULift.{u} (Fin r)) ⊞
        SheafOfModules.unit Z.ringCatSheaf :=
  SheafOfModules.freeFunctor.mapIso (Equiv.toIso
    ((Equiv.ulift.trans finSumFinEquiv.symm).trans (Equiv.sumCongr
      Equiv.ulift.symm (Equiv.equivPUnit.{1, u + 1} (Fin 1))))) ≪≫
    (SheafOfModules.freeSumIso _ _).symm ≪≫ (biprod.isoCoprod _ _).symm ≪≫
      biprod.mapIso (Iso.refl _) (coproductUniqueIso fun _ : PUnit.{u + 1} =>
        SheafOfModules.unit Z.ringCatSheaf)

private lemma hilbertPoly_free (r : ℕ) : H.hilbertPoly
    (SheafOfModules.free (ULift.{u} (Fin r))) = C (r : ℚ) *
      H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) := by
  induction r with
  | zero =>
    have polyZero :=
      H.degree_hilbertPoly _ (isFinitePresentation_free (ULift.{u} (Fin 0)))
    rw [Modules.dimension_eq_bot_of_isZero isZero_free_empty] at polyZero
    rw [WithBot.map_eq_bot_iff, degree_eq_bot] at polyZero
    rw [polyZero, Nat.cast_zero, C_0, zero_mul]
  | succ m ih =>
    let θ := freeSuccIso (Z := Z) m
    let K : ShortComplex (SheafOfModules Z.ringCatSheaf) :=
      ShortComplex.mk (biprod.inl ≫ θ.inv) (θ.hom ≫ biprod.snd) (by simp)
    have hK : K.ShortExact := ShortComplex.Splitting.shortExact
      { r := θ.hom ≫ biprod.fst
        s := biprod.inr ≫ θ.inv
        f_r := by simp [K]
        s_g := by simp [K]
        id := by
          simp only [K, Category.assoc, ← Preadditive.comp_add]
          rw [← Category.assoc biprod.fst]
          rw [← Category.assoc biprod.snd, ← Preadditive.add_comp]
          rw [biprod.total, Category.id_comp]
          exact θ.hom_inv_id }
    have additive := H.hilbertPoly_shortExact K hK
      (isFinitePresentation_free _) (isFinitePresentation_free _)
      isFinitePresentation_unit
    refine additive.trans ?_
    simp only [K, ih, Nat.cast_succ, C_add, C_1, add_mul, one_mul]

/-- The rank of a zero sheaf is `0`. -/
theorem rank_eq_zero_of_isZero {A : Z.Modules}
    (hA : IsZero A) : H.rank A = 0 := by
  have polyZero := H.degree_hilbertPoly A
    ((SheafOfModules.isFinitePresentation Z.ringCatSheaf).prop_of_iso (isZero_free_empty.iso hA)
      (isFinitePresentation_free _))
  rw [Modules.dimension_eq_bot_of_isZero hA] at polyZero
  rw [WithBot.map_eq_bot_iff, degree_eq_bot] at polyZero
  rw [rank, polyZero, leadingCoeff_zero, zero_mul]

/-- The trivial bundle `𝒪^m` has `r = m · deg X`. -/
theorem rank_free (m : ℕ) : H.rank
    (SheafOfModules.free (ULift.{u} (Fin m))) = m * H.ambientDegree := by
  unfold ambientDegree rank
  rw [H.hilbertPoly_free m]
  rcases eq_or_ne (m : ℚ) 0 with hm | hm
  · simp [hm]
  · rw [leadingCoeff_mul, leadingCoeff_C, natDegree_C_mul hm, mul_assoc]

/-- Evaluating `p(𝒪_X)` at `0` gives the Euler characteristic of `𝒪_X`. -/
private lemma eulerChar_unit_eq_eval : (H.eulerChar
    (SheafOfModules.unit Z.ringCatSheaf) : ℚ) = Polynomial.eval 0
      (H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf)) := by
  have atZero := H.hilbertPoly_eval _ isFinitePresentation_unit 0
  rw [Nat.cast_zero] at atZero
  exact atZero.symm

/-- The line `ℙ¹`, with `p(𝒪_X) = n + 1`, has genus `0`. -/
theorem genus_of_projectiveLine
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 1 * X + C 1) :
    H.genus = 0 := by
  rw [genus, H.eulerChar_unit_eq_eval, unitPoly]
  norm_num

/-- A curve with `p(𝒪_X) = n + 1 - γ` has genus `γ`. -/
theorem genus_of_hilbertPoly_unit
    (γ : ℚ)
    (unitPoly : H.hilbertPoly (SheafOfModules.unit Z.ringCatSheaf) = C 1 * X + C (1 - γ)) :
    H.genus = γ := by
  rw [genus, H.eulerChar_unit_eq_eval, unitPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- The twist of a polarisation is, by definition, the tensor product with its invertible sheaf;
the structure does not store a functor of its own. -/
theorem twist_eq :
    H.twist = Modules.tensorRight H.lineBundle :=
  rfl

/-- Two polarisations of `Z` with the same invertible sheaf have the same twist. -/
theorem twist_eq_of_lineBundle_eq
    {D D' : Z.HilbertPolynomialData}
    (same : D.lineBundle = D'.lineBundle) : D.twist = D'.twist :=
  calc
    D.twist = Modules.tensorRight D.lineBundle := D.twist_eq
    _ = Modules.tensorRight D'.lineBundle := by rw [same]
    _ = D'.twist := D'.twist_eq.symm

/-- The twist of the structure sheaf is the invertible sheaf itself: `𝒪_X ⊗ 𝒪_X(1) = 𝒪_X(1)`. -/
theorem nonempty_twist_unit_iso : Nonempty
    (H.twist.obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      H.lineBundle) :=
  ⟨Modules.tensorRightObjUnitIso H.lineBundle⟩

/-- A scheme carrying Hilbert-polynomial data is quasi-compact. -/
theorem compactSpace
    (D : Z.HilbertPolynomialData) : CompactSpace Z :=
  compactSpace_of_universallyClosed D.structureMorphism

/-- Non-instance: a scheme that is not quasi-compact has no Hilbert-polynomial data whatsoever,
whichever functor is proposed as the twist. -/
theorem isEmpty_of_not_compactSpace
    (notCompact : ¬ CompactSpace Z) :
    IsEmpty Z.HilbertPolynomialData :=
  IsEmpty.mk fun D => notCompact D.compactSpace

/-- The structure morphism of Hilbert-polynomial data obeys the source's standing convention on
schemes: it is separated and of finite type, the latter meaning locally of finite type and
quasi-compact. -/
theorem isSeparated_locallyOfFiniteType_quasiCompact : IsSeparated H.structureMorphism ∧
    LocallyOfFiniteType H.structureMorphism ∧ QuasiCompact H.structureMorphism :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end HilbertPolynomialData

namespace Modules

/-- Since `Opens.map g` sends the terminal open `⊤` to `⊤`, it is a final functor. -/
private instance final_opensMap {V W : Scheme.{u}}
    (g : V ⟶ W) : (TopologicalSpace.Opens.map g.base).Final := by
  have atW : (Functor.fromPUnit.{0} (⊤ : W.Opens)).Final := by
    exact Functor.final_fromPUnit_of_isTerminal isTerminalTop
  have atV : (Functor.fromPUnit.{0} (⊤ : W.Opens) ⋙
      TopologicalSpace.Opens.map g.base).Final := by
    exact Functor.final_fromPUnit_of_isTerminal (C := V.Opens) isTerminalTop
  exact Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : W.Opens)) _

private instance {V W : Scheme.{u}}
    (g : V ⟶ W) :
    (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint := by
  have adj := pullbackPushforwardAdjunction g
  exact adj.isRightAdjoint

/-- Pulling back the structure sheaf yields the structure sheaf: `g^* 𝒪_W ≅ 𝒪_V`. -/
private noncomputable def pullbackObjUnitIso {V W : Scheme.{u}}
    (g : V ⟶ W) : (pullback g).obj
      (SheafOfModules.unit W.ringCatSheaf) ≅ SheafOfModules.unit V.ringCatSheaf :=
  @asIso _ _ _ _
    (SheafOfModules.pullbackObjUnitToUnit.{u} g.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (φ := g.toRingCatSheafHom))

/-- The family with no members is bounded, as one sees from `𝒪` over the base `Spec K`. -/
theorem isBoundedFamily_empty
    {K : Type u} [Field K] {W : Scheme.{u}}
    (q : W ⟶ Spec (.of K)) : IsBoundedFamily q ∅ := by
  refine ⟨Spec (.of K), 𝟙 _, inferInstance, inferInstance,
    SheafOfModules.unit _, HilbertPolynomialData.isFinitePresentation_unit, ?_⟩
  exact fun _ mem => mem.elim

/-- The one-member family `{𝒪_W}` is bounded: the fibre over the point `𝟙` of the sheaf `𝒪` on
`W ×_K Spec K` is `𝒪_W`. -/
theorem isBoundedFamily_singleton_unit
    {K : Type u} [Field K] {W : Scheme.{u}} (q : W ⟶ Spec (.of K)) :
    IsBoundedFamily q {SheafOfModules.unit W.ringCatSheaf} := by
  refine ⟨Spec (.of K), 𝟙 _, inferInstance, inferInstance,
    SheafOfModules.unit _, HilbertPolynomialData.isFinitePresentation_unit, ?_⟩
  intro M mem
  obtain rfl : M = _ := mem
  refine ⟨𝟙 _, Category.comp_id _, ?_⟩
  exact ⟨pullbackObjUnitIso _⟩

/-- A one-element family `{M}` is bounded: take `T = Spec K` and let `E` be the pullback `pr₁^* M`
to `W ×_K Spec K`, so that the fibre of `E` at the point `𝟙` is `M`. That `E` is finitely presented
is a hypothesis, since Mathlib does not yet show that pullback preserves finite presentation. -/
theorem isBoundedFamily_singleton
    {K : Type u} [Field K] {W : Scheme.{u}}
    (q : W ⟶ Spec (.of K)) (M : W.Modules)
    (fp : SheafOfModules.IsFinitePresentation
      (R := (Limits.pullback q (𝟙 _)).ringCatSheaf)
      ((pullback (Limits.pullback.fst q (𝟙 _))).obj M)) :
    IsBoundedFamily q {M} := by
  refine ⟨Spec (.of K), 𝟙 _, inferInstance, inferInstance, _, fp, ?_⟩
  intro G memG
  obtain rfl : G = M := memG
  refine ⟨𝟙 _, Category.comp_id _, ⟨?_⟩⟩
  refine (pullbackComp _ _).app G ≪≫ (pullbackCongr ?_).app G ≪≫ (pullbackId W).app G
  refine Limits.pullback.lift_fst _ _ _

end Modules

namespace PointSections

attribute [local instance]
  MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (r : ℕ)

/-- The polynomial ring `K[x₀, …, xᵣ]`, graded by total degree. -/
abbrev grading :
    ℕ → Submodule K (MvPolynomial (Fin (r + 1)) K) :=
  MvPolynomial.homogeneousSubmodule
    (Fin (r + 1)) K

/-- The projective space `ℙʳ_K`, defined as `Proj K[x₀, …, xᵣ]`. -/
noncomputable abbrev projectiveSpace :
    Scheme.{u} :=
  Proj (grading K r)

/-- The projection of `ℙʳ_K` to its base `Spec K`. -/
noncomputable def toBase :
    projectiveSpace K r ⟶ Spec (.of K) :=
  Proj.toSpecZero (grading K r) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap K (grading K r 0)))

/-- The set `ℙʳ(K)` of `K`-points, that is, of sections of `ℙʳ_K ⟶ Spec K`. -/
def Points : Type u :=
  {x : Spec (.of K) ⟶ projectiveSpace K r //
    x ≫ toBase K r = 𝟙 _}

/-- `ℙʳ(K)` with its Zariski topology, induced from `ℙʳ_K` by sending a `K`-point to the closed
point that is its image. -/
noncomputable instance :
    TopologicalSpace (Points K r) :=
  .induced (fun x => x.1.base (IsLocalRing.closedPoint K)) inferInstance

/-- Every `K`-point `Spec K ⟶ ℙʳ_K` is a closed immersion, being a section of a separated
morphism. -/
theorem isClosedImmersion_point
    (x : Points K r) : IsClosedImmersion x.1 := by
  have baseSeparated : IsSeparated (toBase K r) := by
    unfold toBase
    infer_instance
  have compClosed : IsClosedImmersion (x.1 ≫ toBase K r) := by
    rw [x.2]
    infer_instance
  refine IsClosedImmersion.of_comp x.1 (toBase K r)

/-- Linear sections of dimension `0`, `ℙ⁰ ↪ ℙʳ_K`: this is Simpson's `ℙ^{n-k} ⊂ ℙⁿ` for `k = n`.
The parameter space of planes is the set of `K`-points of `ℙʳ_K`, in other words the Grassmannian
`Gr(1, r + 1) = ℙʳ`, with the Zariski topology. -/
noncomputable def pointSections :
    LinearSections (projectiveSpace K r)
      (Spec (.of K)) where
  Planes := Points K r
  embed x := x.1
  isClosedImmersion_embed :=
    isClosedImmersion_point K r

/-- The first homogeneous coordinate `x₀` of `K[x₀, …, xᵣ]`. -/
noncomputable abbrev x₀ :
    MvPolynomial (Fin (r + 1)) K :=
  MvPolynomial.X 0

lemma x₀_mem : x₀ K r ∈ grading K r 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 0)

/-- The ring map `(A_{x₀})₀ → K` that evaluates at `[1 : 0 : ⋯ : 0]`; it is the restriction of the
evaluation on `A_{x₀}`. -/
noncomputable def awayToField :
    HomogeneousLocalization.Away (grading K r) (x₀ K r) →+* K :=
  (IsLocalization.Away.lift (x₀ K r) (S := Localization.Away (x₀ K r))
    (g := MvPolynomial.eval (Pi.single 0 1))
    (by simp)).comp
      (algebraMap _ (Localization.Away (x₀ K r)))

/-- The morphism `Spec K ⟶ ℙʳ_K` with image `[1 : 0 : ⋯ : 0]`, which factors through the affine
chart `D₊(x₀) = Spec (A_{x₀})₀`. -/
noncomputable def basePointHom :
    Spec (.of K) ⟶ projectiveSpace K r :=
  Spec.map (CommRingCat.ofHom (awayToField K r)) ≫ Proj.awayι
    (grading K r) (x₀ K r) (x₀_mem K r) zero_lt_one

/-- The point `[1 : 0 : ⋯ : 0]` as an element of `ℙʳ(ℚ)`. -/
noncomputable def basePoint :
    Points ℚ r :=
  ⟨basePointHom ℚ r, by
    have endo_eq : ∀ e : CommRingCat.of ℚ ⟶ CommRingCat.of ℚ, e = 𝟙 _ := by
      intro e
      exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
    simp only [toBase, basePointHom, Category.assoc,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, endo_eq, Spec.map_id]⟩

instance :
    Nonempty (Points ℚ r) :=
  ⟨basePoint r⟩

end PointSections

/-- Degenerate witness: the `0`-planes `ℙ⁰ ↪ ℙ²_ℚ`, i.e. the rational points of the projective
plane. Here a plane is a single point (`k = n`), a case that Simpson's range `0 ≤ k < d ≤ n`
leaves out.
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def pointsOfProjectivePlane : LinearSections
    (PointSections.projectiveSpace ℚ 2) (Spec (.of ℚ)) :=
  PointSections.pointSections ℚ 2

/-- There is at least one plane in `pointsOfProjectivePlane`. -/
instance :
    Nonempty pointsOfProjectivePlane.Planes :=
  ⟨PointSections.basePoint 2⟩

section LinearPlanes

open HomogeneousIdeal

namespace ProjMap

variable {R S ρ θ : Type u}
  [CommRing R] [SetLike ρ R] [AddSubgroupClass ρ R]
  [CommRing S] [SetLike θ S] [AddSubgroupClass θ S]
  {𝒢 : ℕ → ρ} {ℋ : ℕ → θ}
  [GradedRing 𝒢] [GradedRing ℋ]
  (φ : 𝒢 →+*ᵍ ℋ)

/-- If a graded ring map is surjective, the image of the irrelevant ideal of the source generates
the irrelevant ideal of the target. -/
theorem irrelevant_le_map_of_surjective
    (surj : Function.Surjective φ) : ℋ₊ ≤ 𝒢₊.map φ := by
  classical
  rw [← toIdeal_le_toIdeal_iff]
  rw [toIdeal_map]
  refine (toIdeal_irrelevant_le _).mpr ?_
  intro e he y hy
  obtain ⟨x, rfl⟩ := surj y
  have component : φ (DirectSum.decompose 𝒢 x e) = φ x := by
    have same := DirectSum.decompose_of_mem_same ℋ (show φ x ∈ ℋ e from hy)
    rw [GradedRingHom.map_directSumDecompose, same]
  rw [← component]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ he (SetLike.coe_mem _))

/-- For a surjective graded ring map, the induced maps between the degree-zero parts of the
localizations are surjective too. -/
theorem away_map_surjective
    (surj : Function.Surjective φ) {e : ℕ} {a : R} (ha : a ∈ 𝒢 e) :
    Function.Surjective
      (HomogeneousLocalization.Away.map φ a) := by
  classical
  intro z
  obtain ⟨N, y, hy, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℋ (φ.map_mem ha) z
  obtain ⟨x, rfl⟩ := surj y
  refine ⟨HomogeneousLocalization.Away.mk 𝒢 ha N _ (SetLike.coe_mem
    (DirectSum.decompose 𝒢 x (N • e))), ?_⟩
  rewrite [HomogeneousLocalization.Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same _ hy]

/-- A surjective graded ring map induces a closed immersion on `Proj`. -/
theorem isClosedImmersion_projMap
    (surj : Function.Surjective φ) (le : ℋ₊ ≤ 𝒢₊.map φ) :
    IsClosedImmersion (Proj.map φ le) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := @IsClosedImmersion) (fun c : Σ i : PNat, 𝒢 i =>
      Proj.basicOpen 𝒢 c.2.1) ?_ (fun c => ?_)
  · refine Proj.iSup_basicOpen_eq_top 𝒢 _ (fun w memw => ?_)
    classical
    have expand := DirectSum.sum_support_decompose 𝒢 w
    rw [← expand]
    refine Ideal.sum_mem _ fun e _ => ?_
    rcases eq_or_ne e 0 with he | he
    · subst he
      convert Ideal.zero_mem _
      refine (mem_irrelevant_iff _ _).mp memw
    · exact Ideal.subset_span ⟨⟨⟨e, Nat.pos_iff_ne_zero.mpr he⟩, _⟩, rfl⟩
  · obtain ⟨i, a, ha⟩ := c
    have pos : 0 < (i : ℕ) := i.pos
    -- On the affine chart `D₊(a)` the map is `Spec` of a surjection.
    have chart : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map φ a))) :=
      IsClosedImmersion.spec_of_surjective _
        (away_map_surjective φ surj ha)
    have afterι :
        ((Proj.basicOpenIsoSpec ℋ (φ a) (φ.map_mem ha) pos).hom ≫ Spec.map
          (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ a)) ≫
            (Proj.basicOpenIsoSpec 𝒢 a ha pos).inv) ≫
              (Proj.basicOpen 𝒢 a).ι =
          (Proj.basicOpen ℋ (φ a)).ι ≫
            Proj.map φ le := by
      rw [Category.assoc, Category.assoc]
      rw [Proj.basicOpenIsoSpec_inv_ι, ← Proj.awayι_comp_map φ le pos a ha]
      rw [← Proj.basicOpenIsoSpec_inv_ι]
      simp only [Iso.hom_inv_id_assoc, Category.assoc]
    have restricted : Proj.map φ le ∣_ Proj.basicOpen 𝒢 a =
        (Proj.basicOpenIsoSpec ℋ (φ a) (φ.map_mem ha) pos).hom ≫ Spec.map
          (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ a)) ≫
            (Proj.basicOpenIsoSpec 𝒢 a ha pos).inv :=
      (cancel_mono (Proj.basicOpen 𝒢 a).ι).mp ((morphismRestrict_ι _ _).trans afterι.symm)
    rw [restricted]
    change @IsClosedImmersion
      (Proj.basicOpen ℋ (φ a)).toScheme _ _
    refine (MorphismProperty.cancel_left_of_respectsIso
      (P := @IsClosedImmersion) _ _).mpr ?_
    exact (MorphismProperty.cancel_right_of_respectsIso
      (P := @IsClosedImmersion) _ _).mpr chart

end ProjMap

namespace LinearSubspaces

attribute [local instance]
  MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]
  (m : ℕ) (n : ℕ)

open PointSections

/-- The `k`-points of the Grassmannian `Gr(m + 1, n + 1)`: linear subspaces `V ⊆ kⁿ⁺¹` of dimension
`m + 1`. Each one gives an `m`-plane `ℙ(V) ⊆ ℙⁿ_k`. -/
def Subspaces : Type u :=
  {V : Submodule k (Fin (n + 1) → k) //
    Module.finrank k V = m + 1}

variable {k m n}

namespace Subspaces

/-- A choice of basis `b₀, …, bₘ` for the subspace `V`. -/
noncomputable def basis (V : Subspaces k m n) :
    Module.Basis (Fin (m + 1)) k V.1 :=
  Module.finBasisOfFinrankEq k V.1 V.2

/-- The linear form `Σⱼ (bⱼ)ᵢ yⱼ`, which is the restriction of `xᵢ` to `V` written in the
coordinates `yⱼ` of the chosen basis. -/
noncomputable def linearForm
    (V : Subspaces k m n) (i : Fin (n + 1)) : MvPolynomial (Fin (m + 1)) k :=
  ∑ c, MvPolynomial.C ((V.basis c : Fin (n + 1) → k) i) *
    MvPolynomial.X c

/-- The algebra map `k[x₀, …, xₙ] → k[y₀, …, yₘ]` that restricts polynomials to `V`; it sends `xᵢ`
to `Σⱼ (bⱼ)ᵢ yⱼ`. -/
noncomputable def restrict
    (V : Subspaces k m n) : MvPolynomial (Fin (n + 1)) k →ₐ[k]
      MvPolynomial (Fin (m + 1)) k :=
  MvPolynomial.aeval V.linearForm

/-- Every polynomial on `V` is a restriction. It suffices to reach each `yⱼ`, and for this one
extends the `j`-th coordinate functional of `V` to a linear form on `kⁿ⁺¹`. -/
theorem restrict_surjective
    (V : Subspaces k m n) : Function.Surjective V.restrict := by
  classical
  rw [← AlgHom.range_eq_top, _root_.eq_top_iff]
  rw [← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  obtain ⟨ψ, extends_coord⟩ := LinearMap.exists_extend (V.basis.coord j)
  -- Pairing the coefficients of `ψ` with a basis vector evaluates `ψ` on that vector.
  have pairing : ∀ c, ∑ i, MvPolynomial.C (ψ fun l => if i = l then 1 else 0) *
      (MvPolynomial.C ((V.basis c : Fin (n + 1) → k) i) * MvPolynomial.X c) =
        MvPolynomial.C (ψ (V.basis c : Fin (n + 1) → k)) * MvPolynomial.X c := by
    intro c
    rw [ψ.pi_apply_eq_sum_univ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_eq_mul, MvPolynomial.C_mul]
    ring
  have dual : ∀ c, ψ (V.basis c : Fin (n + 1) → k) = if c = j then 1 else 0 := by
    intro c
    have atBasis := LinearMap.congr_fun extends_coord (V.basis c)
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.coe_comp,
      Function.comp_apply, Submodule.subtype_apply] at atBasis
    rw [atBasis, Finsupp.single_apply]
  refine ⟨∑ i, MvPolynomial.C (ψ fun l => if i = l then 1 else 0) * MvPolynomial.X i, ?_⟩
  change MvPolynomial.aeval V.linearForm
      (∑ i, MvPolynomial.C (ψ fun l => if i = l then 1 else 0) * MvPolynomial.X i) =
    MvPolynomial.X j
  simp only [map_sum, map_mul, linearForm, Finset.mul_sum, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [Finset.sum_comm]
  simp only [pairing, dual]
  simp

/-- The restriction map to `V` as a map of graded rings. -/
noncomputable def gradedRestrict (V : Subspaces k m n) :
    grading k n →+*ᵍ grading k m where
  toRingHom := V.restrict.toRingHom
  map_mem {e p} hp := by
    have linear : ∀ i, (V.linearForm i).IsHomogeneous 1 := fun i =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => MvPolynomial.isHomogeneous_C_mul_X _ _
    have degree := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).aeval V.linearForm
      (n := 1) linear
    rw [one_mul] at degree
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr degree

/-- The inclusion of the `m`-plane `ℙ(V) = ℙᵐ_k` in `ℙⁿ_k`, obtained by applying `Proj` to the
restriction map. -/
noncomputable def embed (V : Subspaces k m n) :
    projectiveSpace k m ⟶ projectiveSpace k n :=
  Proj.map V.gradedRestrict
    (ProjMap.irrelevant_le_map_of_surjective _ V.restrict_surjective)

theorem isClosedImmersion_embed
    (V : Subspaces k m n) : IsClosedImmersion V.embed :=
  ProjMap.isClosedImmersion_projMap V.gradedRestrict
    V.restrict_surjective _

/-- The Plücker coordinates of `V`, namely the minors of size `m + 1` of the matrix of its basis.
They are indexed by embeddings `Fin (m + 1) ↪ Fin (n + 1)`, which stand for the `(m + 1)`-element
subsets of the coordinates. A change of basis scales all of them by its determinant, a nonzero
scalar. -/
noncomputable def plucker (V : Subspaces k m n) :
    (Fin (m + 1) ↪ Fin (n + 1)) → k :=
  fun e => (Matrix.of fun a b : Fin (m + 1) =>
    (V.basis b : Fin (n + 1) → k) (e a)).det

/-- The Zariski topology on `Gr(m + 1, n + 1)(k)` given by the Plücker embedding. Its generating
open sets are `D₊(Q) = {V | Q(plücker V) ≠ 0}`, for `Q` a homogeneous polynomial in the Plücker
coordinates; the condition does not depend on the basis, because `Q` is homogeneous and the
coordinates are determined up to a common nonzero scalar. -/
noncomputable instance :
    TopologicalSpace (Subspaces k m n) :=
  .generateFrom {D | ∃ (Q : MvPolynomial (Fin (m + 1) ↪ Fin (n + 1)) k) (e : ℕ),
    Q.IsHomogeneous e ∧
      D = {V | MvPolynomial.eval V.plucker Q ≠ 0}}

/-- If `m ≤ n` then `m`-planes exist: the first `m + 1` coordinate vectors span one. -/
theorem nonempty
    (hmn : m ≤ n) : Nonempty (Subspaces k m n) := by
  have hle : m + 1 ≤ n + 1 := by omega
  have castInj : Function.Injective (Fin.castLE hle) := Fin.castLE_injective _
  have extInj : Function.Injective (Function.ExtendByZero.linearMap k (Fin.castLE hle)) := by
    intro a b hab
    funext i
    have hi := congrFun hab (Fin.castLE hle i)
    change Function.extend _ a (0 : Fin (n + 1) → k) _ =
      Function.extend _ b (0 : Fin (n + 1) → k) _ at hi
    rwa [castInj.extend_apply, castInj.extend_apply] at hi
  refine ⟨⟨LinearMap.range (Function.ExtendByZero.linearMap k (Fin.castLE hle)), ?_⟩⟩
  rw [LinearMap.finrank_range_of_inj extInj, Module.finrank_fin_fun]

end Subspaces

/-- The linear sections `ℙ^{n-k} ⊂ ℙⁿ` of Simpson, with `m` in place of `n - k`. The planes are
parametrised by the subspaces `V ⊆ kⁿ⁺¹` of dimension `m + 1`, with the Zariski topology of the
Grassmannian, and the embedding of `V` is the closed immersion `ℙ(V) ≅ ℙᵐ_k ↪ ℙⁿ_k` that `Proj`
assigns to restriction to `V`. -/
noncomputable def linearSubspaces : LinearSections
    (projectiveSpace k n) (projectiveSpace k m) where
  Planes := Subspaces k m n
  embed V := V.embed
  isClosedImmersion_embed V := V.isClosedImmersion_embed

end LinearSubspaces

/-- Model: lines in the projective plane over `ℚ`. The parameter space is the set of `2`-dimensional
subspaces of `ℚ³`, that is, the dual plane `ℙ²∨(ℚ) = Gr(2, 3)(ℚ)` with the Zariski topology given by
Plücker coordinates; a subspace is sent to the closed immersion `ℙ¹_ℚ ↪ ℙ²_ℚ` which is `Proj` of
restriction. This is the case `n = 2`, `k = 1` of Simpson's `ℙ^{n-k} ⊂ ℙⁿ`, and for `d = 2` it lies
in his range `0 ≤ k < d ≤ n` (simpson-moduli-i, §1, p. 56). -/
noncomputable def linesInProjectivePlane : LinearSections
    (PointSections.projectiveSpace ℚ 2)
    (PointSections.projectiveSpace ℚ 1) :=
  LinearSubspaces.linearSubspaces

/-- The plane `ℙ²_ℚ` contains a line. -/
instance nonempty_planes_linesInProjectivePlane :
    Nonempty linesInProjectivePlane.Planes :=
  LinearSubspaces.Subspaces.nonempty (by omega)

/-- A check on the model: along the lines of `ℙ²_ℚ`, the family with no sheaves is `1`-bounded. -/
theorem linesInProjectivePlane_isKBounded_empty : linesInProjectivePlane.IsKBounded
    (PointSections.toBase ℚ 1) (∅ : Set
      (PointSections.projectiveSpace ℚ 2).Modules) :=
  LinearSections.isKBounded_of_forall _ _ (Modules.isBoundedFamily_empty _)
    fun _ hE => hE.elim

end LinearPlanes

/-- Modules on the empty scheme have dimension `⊥`, there being no points to support them. -/
private lemma dimension_of_empty
    (P : (∅ : Scheme.{0}).Modules) : P.dimension = ⊥ := by
  rewrite [Modules.dimension, topologicalKrullDim]
  rewrite [Order.krullDim_eq_bot_iff]
  refine ⟨fun c => ?_⟩
  obtain ⟨p, -⟩ := c.isIrreducible.nonempty
  exact isEmptyElim p.1

/-- Degenerate witness: the empty scheme over `ℚ` carries Hilbert-polynomial data. All modules
vanish, so `χ` and `p` are identically `0`; for `𝒪(1)` we take `𝒪`, written as the free module on
one generator. -/
noncomputable def hilbertPolynomialDataEmpty :
    (∅ : Scheme.{0}).HilbertPolynomialData where
  baseField := ℚ
  structureMorphism := emptyTo _
  lineBundle := SheafOfModules.free <| ULift.{0} (Fin 1)
  isLocallyFreeOfRank_lineBundle :=
    Modules.isLocallyFreeOfRank_free 1
  isFinitePresentation_twist M hM :=
    Modules.isFinitePresentation_of_iso (Modules.tensorRightFreeOneIso.app M).symm hM
  shortExact_twist T hT _ _ _ :=
    ShortComplex.shortExact_of_iso (T.mapNatIso Modules.tensorRightFreeOneIso.symm) hT
  eulerChar _ := 0
  eulerChar_additive := fun _ _ _ _ _ => rfl
  eulerChar_eq_finrank_global M _ := ⟨0, fun r _ => by
    -- the `ℚ`-structure on the global sections of the `r`-th twist
    let : Module ℚ
        ((((Modules.tensorRight
          (SheafOfModules.free (ULift.{0} (Fin 1)) :
            (∅ : Scheme.{0}).Modules)).obj)^[r] M).val.obj (Opposite.op ⊤)) :=
      Module.compHom
        (R := (∅ : Scheme.{0}).ringCatSheaf.obj.obj (Opposite.op ⊤)) _
        (show ℚ →+*
            (∅ : Scheme.{0}).ringCatSheaf.obj.obj (Opposite.op ⊤) from
          ((Scheme.ΓSpecIso (.of ℚ)).inv ≫
            (Scheme.emptyTo _).appTop).hom)
    -- these sections form a module over the zero ring
    have : Subsingleton
        ((((Modules.tensorRight
          (SheafOfModules.free (ULift.{0} (Fin 1)) :
            (∅ : Scheme.{0}).Modules)).obj)^[r] M).val.obj (Opposite.op ⊤)) :=
      Module.subsingleton
        Γ((∅ : Scheme.{0}), ⊤) Γ(((Modules.tensorRight
          (SheafOfModules.free (ULift.{0} (Fin 1)) :
            (∅ : Scheme.{0}).Modules)).obj)^[r] M, ⊤)
    rewrite [Module.finrank_zero_of_subsingleton]
    rw [Nat.cast_zero]⟩
  hilbertPoly _ := 0
  hilbertPoly_eval _ _ _ := by simp
  degree_hilbertPoly M _ := by
    rw [dimension_of_empty, degree_zero]
    rfl

namespace SpecField

variable {k : Type u} [Field k]

/-- The `k`-module `Γ(Spec k, E)` of global sections of an `𝒪_{Spec k}`-module `E`. -/
noncomputable abbrev gammaK
    (P : (Spec (.of k)).Modules) : ModuleCat k :=
  moduleSpecΓFunctor (R := .of k) |>.obj P

set_option backward.isDefEq.respectTransparency false in private lemma exists_epi_free_of_top
    {P : (Spec (.of k)).Modules}
    (W : (Spec (.of k)).Opens) (hW : W = ⊤)
    (gen : (P.over W).GeneratingSections) [gen.IsFiniteType] :
    ∃ (J : Type u) (_ : Finite J) (p : (SheafOfModules.free J :
      (Spec (.of k)).Modules) ⟶ P), Epi p := by
  subst hW
  let Y := Spec (.of k)
  let r := Y.homOfLE (U := ⊤) (V := ⊤) le_rfl
  have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor r) := inferInstance
  have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor Y.topIso.inv) :=
    inferInstance
  -- from modules over the slice at `⊤` to modules on the open subscheme `⊤`, then to `Y` itself
  let Φ := (Scheme.Modules.overEquiv (⊤ : Y.Opens)).functor ⋙ Scheme.Modules.restrictFunctor r
  let Ψ := Φ ⋙ Scheme.Modules.restrictFunctor Y.topIso.inv
  let unitΦ : SheafOfModules.unit _ ≅
      Φ.obj (SheafOfModules.unit _) := (Scheme.Modules.restrictUnitIso _).symm
  let unitΨ : SheafOfModules.unit _ ≅
      Ψ.obj (SheafOfModules.unit _) := (Scheme.Modules.restrictUnitIso _).symm ≪≫
        (Scheme.Modules.restrictFunctor Y.topIso.inv).mapIso unitΦ
  let α : SheafOfModules.overFunctor Y.ringCatSheaf _ ⋙ Φ ≅
      Scheme.Modules.restrictFunctor (Scheme.Opens.ι ⊤) := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Scheme.Modules.overFunctorEquiv _) _ ≪≫ (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr (by simp [r]))
  -- the composite round trip is the identity
  let β : SheafOfModules.overFunctor Y.ringCatSheaf _ ⋙ Ψ ≅ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _ ≪≫
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫ Scheme.Modules.restrictFunctorCongr
        Y.toIso_inv_ι ≪≫ Scheme.Modules.restrictFunctorId
  let gens := (gen.map Ψ unitΨ).ofEpi (β.app P).hom
  exact ⟨gen.I, inferInstance, gens.π, gens.epi⟩

/-- Every finitely presented module on `Spec k` receives an epimorphism from a free module of
finite rank. -/
theorem exists_epi_free
    (P : (Spec (.of k)).Modules) (fp : SheafOfModules.IsFinitePresentation
      (R := (Spec (.of k)).ringCatSheaf) P) :
    ∃ (J : Type u) (_ : Finite J) (p : (SheafOfModules.free J :
      (Spec (.of k)).Modules) ⟶ P), Epi p := by
  obtain ⟨data, finData⟩ := fp.exists_quasicoherentData
  have hcov := data.coversTop
  rw [Opens.coversTop_iff] at hcov
  -- a member of the cover containing the only point is everything
  have hp : (default : Spec (.of k)) ∈ (⊤ : (Spec (.of k)).Opens) := trivial
  rw [← hcov] at hp
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  have htop : data.X j = ⊤ := eq_top_iff.mpr fun y _ => Subsingleton.elim _ y ▸ hj
  have hfin := (finData.isFinite_presentation j).isFiniteType_generators
  exact @exists_epi_free_of_top _ _ _ (data.X j) htop (data.presentation j).generators hfin

private lemma isQuasicoherent_free
    (J : Type u) : (SheafOfModules.free J :
      (Spec (.of k)).Modules).IsQuasicoherent := by
  refine (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr ?_
  exact isIso_fromTildeΓ_iff.mpr ⟨_, ⟨tildeFinsupp (R := .of k) J⟩⟩

/-- An epimorphism of quasi-coherent modules on `Spec k` is surjective on global sections. -/
theorem surjective_gammaK_map
    {P Q : (Spec (.of k)).Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent]
    (p : P ⟶ Q) [Epi p] : Function.Surjective
      ((moduleSpecΓFunctor (R := .of k)).map p).hom := by
  let QC := SheafOfModules.isQuasicoherent (Spec (.of k)).ringCatSheaf
  let q : (⟨P, inferInstance⟩ : QC.FullSubcategory) ⟶ ⟨Q, inferInstance⟩ :=
    ObjectProperty.homMk p
  have : Epi q := (ObjectProperty.ι QC).epi_of_epi_map (by exact inferInstanceAs (Epi p))
  have hΓ : Epi ((tildeEquiv (R := .of k)).inverse.map q) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp hΓ

/-- If an `𝒪_{Spec k}`-module is finitely presented, its global sections have finite dimension
over `k`. -/
theorem finite_gammaK
    (P : (Spec (.of k)).Modules) (fp : SheafOfModules.IsFinitePresentation
      (R := (Spec (.of k)).ringCatSheaf) P) :
    Module.Finite k (gammaK P) := by
  obtain ⟨data, -⟩ := fp.exists_quasicoherentData
  have qcP : SheafOfModules.IsQuasicoherent
      (R := (Spec (.of k)).ringCatSheaf) P := data.isQuasicoherent
  obtain ⟨J, _, q, hq⟩ := exists_epi_free P fp
  have := isQuasicoherent_free (k := k) J
  -- the sections of the free module on `J` are `J →₀ k`
  let φ : ModuleCat.of k (J →₀ k) ≅ gammaK (SheafOfModules.free J) :=
    (tilde.toTildeΓNatIso (R := .of k)).app (ModuleCat.of k (J →₀ k)) ≪≫
      (moduleSpecΓFunctor (R := .of k)).mapIso (tildeFinsupp J)
  have : Module.Finite k (gammaK (SheafOfModules.free J : (Spec (.of k)).Modules)) :=
    Module.Finite.equiv φ.toLinearEquiv
  exact Module.Finite.of_surjective _ (@surjective_gammaK_map _ _ _ _ _ _ q hq)

/-- The functor `Γ` on `Spec k` has the left adjoint `M ↦ M^~`. -/
instance isRightAdjoint_moduleSpecΓFunctor :
    (moduleSpecΓFunctor (R := .of k)).IsRightAdjoint :=
  tilde.adjunction.isRightAdjoint

/-- Taking global sections on `Spec k` preserves short exact sequences of finitely presented
modules. -/
theorem shortExact_gammaK
    (T : ShortComplex (Spec (.of k)).Modules) (exT : T.ShortExact)
    (fp₂ : SheafOfModules.IsFinitePresentation
      (R := (Spec (.of k)).ringCatSheaf) T.X₂)
    (fp₃ : SheafOfModules.IsFinitePresentation
      (R := (Spec (.of k)).ringCatSheaf) T.X₃) : (T.map
        (moduleSpecΓFunctor (R := .of k))).ShortExact := by
  obtain ⟨data₂, -⟩ := fp₂.exists_quasicoherentData
  obtain ⟨data₃, -⟩ := fp₃.exists_quasicoherentData
  have qc₂ : SheafOfModules.IsQuasicoherent
      (R := (Spec (.of k)).ringCatSheaf) T.X₂ := data₂.isQuasicoherent
  have qc₃ : SheafOfModules.IsQuasicoherent
      (R := (Spec (.of k)).ringCatSheaf) T.X₃ := data₃.isQuasicoherent
  have := exT.mono_f
  have := exT.epi_g
  exact
    { mono_f := by
        change Mono (moduleSpecΓFunctor (R := .of k) |>.map T.f)
        infer_instance
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (surjective_gammaK_map T.g)
      exact := exT.exact.map_of_mono_of_preservesKernel _ exT.mono_f inferInstance }

/-- Since `Spec k` has a single point, the stalk there is zero if and only if there are no nonzero
global sections. -/
theorem subsingleton_stalk_iff
    (P : (Spec (.of k)).Modules) (pt : Spec (.of k)) : Subsingleton
      (P.presheaf.stalk pt) ↔ Subsingleton (gammaK P) := by
  have whole : ∀ {U : (Spec (.of k)).Opens}, pt ∈ U → U = ⊤ := fun hx =>
    eq_top_iff.mpr fun z _ => Subsingleton.elim pt z ▸ hx
  constructor
  · -- sections with equal germs agree on a neighbourhood, which is the whole space
    intro hstalk
    refine ⟨fun s t => ?_⟩
    obtain ⟨V, hxV, r₁, r₂, hst⟩ := TopCat.Presheaf.germ_eq P.presheaf pt (U := ⊤) (V := ⊤)
      trivial trivial s t (Subsingleton.elim _ _)
    obtain rfl := whole hxV
    obtain ⟨rfl, rfl⟩ : r₁ = 𝟙 _ ∧ r₂ = 𝟙 _ :=
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id] at hst
    exact hst
  · -- every germ comes from a global section
    intro hglobal
    have : Subsingleton (P.presheaf.obj (Opposite.op ⊤)) := hglobal
    refine ⟨fun a b => ?_⟩
    obtain ⟨V, hV, s, rfl⟩ := P.presheaf.exists_germ_eq a
    obtain ⟨W, hW, t, rfl⟩ := P.presheaf.exists_germ_eq b
    obtain rfl := whole hV
    obtain rfl := whole hW
    rw [Subsingleton.elim s t]

open Scheme.Modules in
/-- A finitely presented `𝒪_{Spec k}`-module has dimension `0`, unless `Γ = 0`, when its dimension
is `⊥`. -/
theorem dimension_eq
    (P : (Spec (.of k)).Modules) (fp : SheafOfModules.IsFinitePresentation
      (R := (Spec (.of k)).ringCatSheaf) P) : P.dimension =
        if Module.finrank k (gammaK P) = 0 then ⊥ else 0 := by
  have := finite_gammaK P fp
  by_cases h0 : Module.finrank k (gammaK P) = 0
  · rw [if_pos h0]
    have hsub : Subsingleton (gammaK P) := Module.finrank_zero_iff.mp h0
    have hempty : P.support = ∅ := by
      ext p
      simp only [not_nontrivial_iff_subsingleton, iff_false, Set.mem_empty_iff_false,
        not_subsingleton_iff_nontrivial, AddCommGrpCat.isZero_iff_subsingleton,
        Set.mem_ofPred_eq, TopCat.Presheaf.stalkSupport, Modules.support]
      exact (subsingleton_stalk_iff P p).mpr hsub
    rw [Modules.dimension, hempty, topologicalKrullDim, Order.krullDim_eq_bot_iff]
    refine ⟨fun c => ?_⟩
    obtain ⟨p, -⟩ := c.isIrreducible.nonempty
    exact p.2
  · rw [if_neg h0]
    have : Nontrivial (gammaK P) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
    have hfull : P.support = Set.univ := by
      ext p
      simp only [iff_true, Set.mem_univ, AddCommGrpCat.isZero_iff_subsingleton,
        Set.mem_ofPred_eq, TopCat.Presheaf.stalkSupport, Modules.support]
      rw [subsingleton_stalk_iff P p]
      exact not_subsingleton _
    rw [Modules.dimension, hfull, IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ _).isHomeomorph]
    exact
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans <|
        ringKrullDim_eq_zero_of_field k

/-- Hilbert-polynomial data on the point `ℙ⁰_k = Spec k`, with polarisation `𝒪(1) = 𝒪`, as line
bundles on a point are trivial. We write `𝒪` as the free module on one generator, so that twisting
is isomorphic to the identity functor. Both `χ(E)` and `p(E)` are `dim_k Γ(E)`; the latter is a
constant polynomial, whose degree is `d(E) = 0`, or `⊥` when `E = 0`. -/
noncomputable def hilbertPolynomialDataSpecField
    (k : Type u) [Field k] : (Spec (.of k)).HilbertPolynomialData where
  baseField := k
  structureMorphism := 𝟙 _
  lineBundle := SheafOfModules.free <| ULift.{u} (Fin 1)
  isLocallyFreeOfRank_lineBundle :=
    Modules.isLocallyFreeOfRank_free 1
  isFinitePresentation_twist M hM :=
    Modules.isFinitePresentation_of_iso (Modules.tensorRightFreeOneIso.app M).symm hM
  shortExact_twist T hT _ _ _ :=
    ShortComplex.shortExact_of_iso (T.mapNatIso Modules.tensorRightFreeOneIso.symm) hT
  eulerChar M := Module.finrank k (gammaK M)
  eulerChar_additive T hT h₁ h₂ h₃ := by
    have : Module.Finite (CommRingCat.of k) (T.map (moduleSpecΓFunctor (R := .of k))).X₁ :=
      finite_gammaK _ h₁
    have : Module.Finite (CommRingCat.of k) (T.map (moduleSpecΓFunctor (R := .of k))).X₃ :=
      finite_gammaK _ h₃
    have hΓ := shortExact_gammaK T hT h₂ h₃
    have hadd := ModuleCat.free_shortExact_finrank_add hΓ rfl rfl
    change ((Module.finrank k (gammaK T.X₂) : ℕ) : ℤ) = _
    rw [show Module.finrank k (gammaK T.X₂) = _ from hadd]
    push_cast
    rfl
  eulerChar_eq_finrank_global := fun _ _ => ⟨0, fun _ _ => rfl⟩
  hilbertPoly M := Polynomial.C (Module.finrank k (gammaK M) : ℚ)
  hilbertPoly_eval M _ r := by
    -- twisting `r` times does not change the dimension of the space of sections
    have htwist : Module.finrank k (gammaK (((Modules.tensorRight
        (SheafOfModules.free (ULift.{u} (Fin 1)) : (Spec (.of k)).Modules)).obj)^[r] M)) =
          Module.finrank k (gammaK M) :=
      ((moduleSpecΓFunctor (R := .of k)).mapIso (Modules.iterateIso
        Modules.tensorRightFreeOneIso r M)).toLinearEquiv.finrank_eq
    rw [Polynomial.eval_C]
    exact (Int.cast_natCast _).symm.trans <| congrArg
      (fun d : ℕ => ((d : ℤ) : ℚ)) htwist.symm
  degree_hilbertPoly M hM := by
    rw [dimension_eq M hM]
    split_ifs with h0
    · rw [h0, Nat.cast_zero, map_zero, Polynomial.degree_zero]
      rfl
    · rw [Polynomial.degree_C (by exact_mod_cast h0)]
      rfl

end SpecField

/-- A degenerate case, `ℙ⁰` over `ℚ`: the Hilbert-polynomial data of the point `Spec ℚ`, with
structure morphism `𝟙` and polarisation `𝒪(1) = 𝒪`. Here `χ(E) = dim_ℚ Γ(E)`, and `p(𝒪) = 1`,
`r(𝒪) = 1` (see `rank_unit_specField`). All the polynomials `p(E)` are constants, which forces
`a(E) = μ(E) = 0`. -/
noncomputable def hilbertDataSpecRat :
    HilbertPolynomialData (Spec (.of ℚ)) :=
  SpecField.hilbertPolynomialDataSpecField (k := ℚ)

namespace SpecField

variable {K : Type u} [Field K]

/-- Check on the model: as `Γ(Spec k, 𝒪) = k` is one-dimensional, `p(𝒪_{ℙ⁰}) = 1`. -/
theorem hilbertPoly_unit_specField : (hilbertPolynomialDataSpecField K).hilbertPoly
    (SheafOfModules.unit _) = 1 := by
  let globalSections : ModuleCat.of (CommRingCat.of K) K ≅ gammaK (SheafOfModules.unit _) :=
    (tilde.toTildeΓNatIso (R := .of K)).app _ ≪≫ (moduleSpecΓFunctor
      (R := .of K)).mapIso (tildeSelf (R := .of K))
  have dimOne :
      Module.finrank K (gammaK (SheafOfModules.unit (Spec (.of K)).ringCatSheaf)) = 1 :=
    globalSections.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  change Polynomial.C (Module.finrank K (gammaK _) : ℚ) = 1
  rw [dimOne, Nat.cast_one, map_one]

/-- Check on the model: `𝒪_{ℙ⁰}` has rank `r(𝒪_{ℙ⁰}) = 1`. -/
theorem rank_unit_specField : (hilbertPolynomialDataSpecField K).rank
    (SheafOfModules.unit _) = 1 := by
  simp [HilbertPolynomialData.rank, hilbertPoly_unit_specField]

end SpecField

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.PlaneSectionsChecks

open PlaneSections

/-- Scaling the argument of a degree-`d` form by `c` multiplies its value by `c ^ d`. -/
theorem eval_smul_of_isHomogeneous {ι : Type} [Fintype ι]
    {F : MvPolynomial ι ℚ} {n : ℕ} (hF : F.IsHomogeneous n) (a : ℚ) (v : ι → ℚ) :
    MvPolynomial.eval (a • v) F = a ^ n * MvPolynomial.eval v F := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total : ∑ i ∈ m.support, m i = n := by
    have weight := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [← weight, Finsupp.weight_apply, Finsupp.sum]
    simp
  have scaled : ∏ i ∈ m.support, (a • v) i ^ m i = a ^ n * ∏ i ∈ m.support, v i ^ m i := by
    rw [← total, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [scaled, mul_left_comm]

/-- Substituting polynomials `g s` into `P` and then setting the variable to `t` amounts to
evaluating `P` at the numbers `g s (t)`. -/
theorem eval_aeval_eq {ι : Type} (f : ι → ℚ[X])
    (F : MvPolynomial ι ℚ) (a : ℚ) :
    (MvPolynomial.aeval f F).eval a =
      MvPolynomial.eval (fun i => (f i).eval a) F := by
  induction F using MvPolynomial.induction_on with
  | C b => simp
  | add F₁ F₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X F₁ i h₁ => simp [h₁]

/-- The `3 × 2` matrix representing `(a, b) ↦ (a, b, t b)`. -/
def pencilMatrix (s : ℚ) :
    Matrix (Fin 3) (Fin 2) ℚ :=
  !![1, 0; 0, 1; 0, s]

/-- The generic version of `pencilMatrix`, with entries in `ℚ[X]` and `X` in place of `t`. -/
noncomputable def pencilMatrixPoly :
    Matrix (Fin 3) (Fin 2) ℚ[X] :=
  !![1, 0; 0, 1; 0, Polynomial.X]

/-- The linear map `(a, b) ↦ (a, b, t b)` has trivial kernel: its first two coordinates recover
`(a, b)`. -/
theorem pencilMatrix_injective (s : ℚ) :
    Function.Injective (pencilMatrix s).mulVecLin := by
  intro x y hxy
  have h₀ := congrFun hxy 0
  have h₁ := congrFun hxy 1
  simp [pencilMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  exact funext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

/-- The member `W_t = {(a, b, t b)}` of a pencil of lines; `t = 0` gives `W₀ = {x₂ = 0}`. -/
noncomputable def pencil (s : ℚ) :
    Subspaces ℚ 1 2 :=
  ⟨LinearMap.range (pencilMatrix s).mulVecLin, by
    rw [LinearMap.finrank_range_of_inj (pencilMatrix_injective s),
      Module.finrank_fin_fun]⟩

/-- Up to a common nonzero factor, the determinant of a change of basis, the Plücker coordinates
of `W_t` are the maximal minors of `pencilMatrix t`. -/
theorem plucker_pencil (s : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ (pencil s).plucker = r •
      fun φ : Fin (1 + 1) ↪ Fin (2 + 1) => ((pencilMatrix s).submatrix φ id).det := by
  let toRange := LinearEquiv.ofInjective _ (pencilMatrix_injective s)
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => (toRange.symm ((pencil s).basis j)) i
  have colsA : A.col = fun j => toRange.symm ((pencil s).basis j) :=
    funext fun _ => funext fun _ => rfl
  have indep : LinearIndependent ℚ A.col := by
    rw [colsA]
    exact ((pencil s).basis.map toRange.symm).linearIndependent
  have unitA : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp indep
  have detA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp unitA).ne_zero
  have image (j : Fin 2) : ((pencil s).basis j : Fin 3 → ℚ) =
      (pencilMatrix s).mulVec (fun i => A i j) := by
    have back := congrArg Subtype.val (toRange.apply_symm_apply ((pencil s).basis j))
    exact back.symm
  refine ⟨A.det, detA, funext fun φ => ?_⟩
  have factor : (Matrix.of fun i j : Fin 2 => ((pencil s).basis j : Fin 3 → ℚ) (φ i)) =
      ((pencilMatrix s).submatrix φ id) * A := by
    ext i j
    rw [Matrix.of_apply, image j, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  simp only [Subspaces.plucker, smul_eq_mul, Pi.smul_apply]
  rw [factor, Matrix.det_mul, mul_comm]

/-- Each maximal minor of `pencilMatrix t` is the value at `t` of the corresponding minor of
`pencilMatrixPoly`. -/
theorem det_pencil_eval (s : ℚ)
    (φ : Fin (1 + 1) ↪ Fin (2 + 1)) :
    ((pencilMatrix s).submatrix φ id).det =
      ((pencilMatrixPoly.submatrix φ id).det).eval s := by
  rw [← Polynomial.coe_evalRingHom]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.map_apply, id,
    RingHom.mapMatrix_apply]
  generalize φ i = l
  fin_cases l <;> fin_cases j <;> simp [pencilMatrix, pencilMatrixPoly]

/-- If `t ≠ 0`, the lines `W_t` and `W₀ = {x₂ = 0}` differ: the vector `(0, 1, t)` lies only in
the former. -/
theorem pencil_ne_pencil_zero {s : ℚ} (hs : s ≠ 0) :
    pencil s ≠ pencil 0 := fun same => hs <| by
  have mem : (pencilMatrix s).mulVecLin ![0, 1] ∈ (pencil 0).1 := by
    rw [← same]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp mem
  have third := congrFun hv 2
  simp [pencilMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at third
  exact third.symm

/-- For a form `P` in the Plücker coordinates, non-vanishing at `W_t` is the non-vanishing at `t`
of a single one-variable polynomial, obtained by substituting the generic minors into `P`. -/
theorem eval_plucker_pencil_ne_zero_iff
    {F : MvPolynomial (Fin (1 + 1) ↪ Fin (2 + 1)) ℚ} {n : ℕ}
    (hF : F.IsHomogeneous n) (s : ℚ) :
    MvPolynomial.eval (pencil s).plucker F ≠ 0 ↔ (MvPolynomial.aeval
      (fun φ : Fin (1 + 1) ↪ Fin (2 + 1) =>
        (pencilMatrixPoly.submatrix φ id).det) F).eval s ≠ 0 := by
  obtain ⟨r, hr, coords⟩ := plucker_pencil s
  rw [coords, eval_smul_of_isHomogeneous hF, eval_aeval_eq]
  simp_rw [← det_pencil_eval]
  refine Iff.trans mul_ne_zero_iff (and_iff_right (pow_ne_zero _ hr))

/-- Finality of the functor `Opens.map f`; a public restatement of an instance of this file. -/
theorem final_opensMap {V W : Scheme.{u}} (g : V ⟶ W) :
    (TopologicalSpace.Opens.map g.base).Final := by
  have finalTop : (Functor.fromPUnit.{0}
      (⊤ : W.Opens)).Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  have finalComp : (Functor.fromPUnit.{0} (⊤ : W.Opens) ⋙
      TopologicalSpace.Opens.map g.base).Final :=
    Functor.final_fromPUnit_of_isTerminal
      (C := V.Opens) isTerminalTop
  exact Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : W.Opens)) _

/-- The structure sheaf pulls back to the structure sheaf, `f^* 𝒪_Y ≅ 𝒪_X`; a public restatement
of a definition of this file. -/
noncomputable def pullbackObjUnitIso {V W : Scheme.{u}} (g : V ⟶ W) :
    (Modules.pullback g).obj
      (SheafOfModules.unit W.ringCatSheaf) ≅ SheafOfModules.unit V.ringCatSheaf :=
  haveI := final_opensMap g
  haveI : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  @asIso _ _ _ _
    (SheafOfModules.pullbackObjUnitToUnit.{u} g.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (φ := g.toRingCatSheafHom))

/-- The isomorphism class of `𝒪_Y` is a bounded family: the family bounding `{𝒪_Y}` also bounds
every sheaf isomorphic to it. -/
theorem isBoundedFamily_isoUnit {K : Type u} [Field K]
    {W : Scheme.{u}} (g : W ⟶ Spec (.of K)) :
    Modules.IsBoundedFamily g
      {G | Nonempty (G ≅ SheafOfModules.unit W.ringCatSheaf)} := by
  obtain ⟨B, r, hr₁, hr₂, H, hH, fibres⟩ := Modules.isBoundedFamily_singleton_unit g
  obtain ⟨b, hb, ⟨α⟩⟩ := fibres _ rfl
  refine ⟨B, r, hr₁, hr₂, H, hH, ?_⟩
  rintro G ⟨β⟩
  exact ⟨b, hb, ⟨α ≪≫ β.symm⟩⟩

end AlgebraicGeometry.Scheme.PlaneSectionsChecks

namespace AlgebraicGeometry.Scheme

open PlaneSectionsChecks in
/-- In the Plücker topology, some line of `ℙ²_ℚ` is a non-isolated point of the Grassmannian of
lines. Hence a family consisting of one plane `L₀`, where `{L₀}` is open, differs from the family
that `IsKBoundedOnProjective` uses.
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem planeSections_exists_not_isOpen_singleton : ∃ L : PlaneSections.Subspaces ℚ 1 2,
    ¬ IsOpen ({L} : Set (PlaneSections.Subspaces ℚ 1 2)) := by
  -- The pencil is continuous for the cofinite topology on the parameter line.
  have cont : Continuous
      (fun x : CofiniteTopology ℚ => pencil (CofiniteTopology.of.symm x)) := by
    refine continuous_generateFrom_iff.mpr fun U hU => ?_
    obtain ⟨F, n, hF, rfl⟩ := hU
    have crit := eval_plucker_pencil_ne_zero_iff hF
    rw [CofiniteTopology.isOpen_iff]
    rintro ⟨x, hx⟩
    have nonzero : MvPolynomial.aeval (fun φ : Fin (1 + 1) ↪ Fin (2 + 1) =>
        (pencilMatrixPoly.submatrix φ id).det) F ≠ 0 := by
      intro vanish
      exact (crit (CofiniteTopology.of.symm x)).mp hx (by rw [vanish, Polynomial.eval_zero])
    have finiteRoots :=
      (Polynomial.finite_setOfPred_isRoot nonzero).image CofiniteTopology.of
    refine finiteRoots.subset fun y hy =>
      ⟨CofiniteTopology.of.symm y, ?_, Equiv.apply_symm_apply _ _⟩
    by_contra notRoot
    exact hy ((crit (CofiniteTopology.of.symm y)).mpr notRoot)
  -- Were `{W₀}` open, only finitely many `t` could have `W_t ≠ W₀`.
  refine ⟨pencil 0, fun isolated => ?_⟩
  have opened := isolated.preimage cont
  rw [CofiniteTopology.isOpen_iff] at opened
  have few := (opened ⟨CofiniteTopology.of 0, rfl⟩).preimage
    (Equiv.injective (CofiniteTopology.of (X := ℚ))).injOn
  refine Set.infinite_univ (α := ℚ) ((few.insert 0).subset fun y _ => ?_)
  by_cases hy : y = 0
  · exact Or.inl hy
  · right
    change ¬ pencil (CofiniteTopology.of.symm (CofiniteTopology.of y)) ∈
      ({pencil 0} : Set (PlaneSections.Subspaces ℚ 1 2))
    rw [Set.mem_singleton_iff, Equiv.symm_apply_apply]
    exact pencil_ne_pencil_zero hy

/-- A positive example: the family `{𝒪_{ℙ²_ℚ}}` on `ℙ²_ℚ` is `1`-bounded. Restricting to any line
gives `𝒪_{ℙ¹_ℚ}`, whose isomorphism class is a bounded family.
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem isKBoundedOnProjective_unit : IsKBoundedOnProjective ℚ 2 1
    {SheafOfModules.unit
      (PlaneSections.projectiveSpace ℚ 2).ringCatSheaf} := by
  have someLine : Nonempty
      (PlaneSections.linearSubspaces ℚ 1 2).Planes := ⟨PlaneSectionsChecks.pencil 0⟩
  refine LinearSections.isKBounded_of_forall _ _ (PlaneSectionsChecks.isBoundedFamily_isoUnit _)
    ?_
  rintro G rfl M
  refine ⟨PlaneSectionsChecks.pullbackObjUnitIso _⟩

end AlgebraicGeometry.Scheme
