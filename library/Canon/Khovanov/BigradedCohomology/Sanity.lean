/-
Tests for the bigraded Khovanov cohomology of an oriented link diagram.
-/
import Canon.Khovanov.BigradedCohomology
import Canon.Khovanov.Homology.Sanity
import Canon.Khovanov.KhovanovHomology.Sanity
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Lemmas.Homology.DegreeRefine
import Canon.Lemmas.Homology.PiecesTotal
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.Subquotient

/-!
# Tests for the bigraded Khovanov cohomology

The groups `KhovanovB.bigradedCohomology D o i j` are computed for the round circle, the diagram
of the unknot with one negative crossing, the Hopf link with two negative crossings and
Bar-Natan's diagram of the right-handed trefoil, where the group of bidegree `(3, 7)` is cyclic
of order two.  For a planar diagram the differential maps the chains of bidegree `(i, j)` to
chains of bidegree `(i + 1, j)` and squares to zero, so that the chains of quantum degree `j`
form a subcomplex; the cohomology of the whole complex in the cohomological degree `i` is the
direct sum over `j` of the groups of bidegree `(i, j)`, the class of a cocycle of bidegree
`(i, j)` going to its class; and the groups do not change under an oriented Reidemeister move.
The bigrading is the one of Lipshitz and Sarkar, `gr_h = -n₋ + |u|` and
`gr_q = n - 3 n₋ + |u| + #x₊ - #x₋`, and the groups are the groups `KhovanovB.homology` with
integer coefficients.
-/

namespace KhovanovB

namespace BigradedCohomologySanity

open Diagram Diagram.Example BasicSanity HomologySanity QuantumGradingSanity

open scoped DirectSum

/-! ### The chains of a bidegree -/

/-- Property. A chain has the cohomological degree `i` exactly when every generator that occurs
in it has the homological grading `i`. -/
theorem mem_homologicalGrading_iff (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (i : ℤ)
    (f : EnhancedState D → R) :
    f ∈ homologicalGrading R D o i ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i := by
  unfold homologicalGrading
  rw [ModuleComplex.span_basisFun_image_eq_supportedOn, ModuleComplex.mem_supportedOn]
  exact forall_congr' fun x => not_imp_comm

/-- Property. The generator of an enhanced state `x` lies in the piece of degree `i` exactly when
`gr(x) = i`, over a ring that is not zero. -/
theorem single_mem_homologicalGrading_iff (R : Type) [CommRing R] [Nontrivial R] (D : PD)
    (o : D.Orientation) (i : ℤ) (x : EnhancedState D) :
    Pi.single x 1 ∈ homologicalGrading R D o i ↔ x.homologicalDegree o = i := by
  rw [mem_homologicalGrading_iff]
  constructor
  · intro h
    exact h x (by rw [Pi.single_eq_same]; exact one_ne_zero)
  · intro h y hy
    by_cases hxy : y = x
    · rw [hxy]
      exact h
    · exact absurd (Pi.single_eq_of_ne hxy 1) hy

/-- Property. The pieces of the homological grading form a direct sum decomposition of the
complex. -/
theorem isInternal_homologicalGrading (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal (homologicalGrading R D o) := by
  have h : homologicalGrading R D o =
      ModuleComplex.supportedOn R fun x : EnhancedState D => x.homologicalDegree o :=
    funext fun i => ModuleComplex.span_basisFun_image_eq_supportedOn R _ i
  rw [h]
  exact DirectSum.Decomposition.isInternal _

/-- Property. For a planar diagram the Khovanov differential raises the homological grading by
one. -/
theorem differential_mem_homologicalGrading (D : PD) (hD : D.IsPlanar) (o : D.Orientation)
    (i : ℤ) (f : EnhancedState D → ℤ) (hf : f ∈ homologicalGrading ℤ D o i) :
    differential ℤ D f ∈ homologicalGrading ℤ D o (i + 1) := by
  rw [mem_homologicalGrading_iff] at hf ⊢
  intro y hy
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h1 := (incidence_ne_zero hD fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])).1
  have h3 := hf x fun h0 => hx (by rw [h0, zero_mul])
  unfold EnhancedState.homologicalDegree at h3 ⊢
  unfold EnhancedState.height at h1
  omega

/-- Value. On the diagram of the unknot with one negative crossing, `n₋ = 1`: the generators of
the resolution `1` have the homological grading `0`, those of the resolution `0` the grading
`-1`, and neither kind has the other's. -/
theorem homologicalGrading_kinkNeg :
    Pi.single (⟨fun _ => true, fun _ => false⟩ : EnhancedState kinkNeg) (1 : ℤ) ∈
        homologicalGrading ℤ kinkNeg kinkNegOrientation 0 ∧
      Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState kinkNeg) (1 : ℤ) ∈
        homologicalGrading ℤ kinkNeg kinkNegOrientation (-1) ∧
      Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState kinkNeg) (1 : ℤ) ∉
        homologicalGrading ℤ kinkNeg kinkNegOrientation 0 := by
  simp only [single_mem_homologicalGrading_iff]
  decide

/-- Property. A chain has the bidegree `(i, j)` exactly when every generator `x` that occurs in
it has `gr(x) = i` and `q(x) = j`. -/
theorem mem_bigradedCochains_iff (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (i j : ℤ)
    (f : EnhancedState D → R) :
    f ∈ bigradedCochains R D o i j ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = j := by
  unfold bigradedCochains
  rw [Submodule.mem_inf, mem_homologicalGrading_iff, mem_quantumGrading_iff]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1,
    fun x hx => (h x hx).2⟩⟩

/-- The numbers of positive and of negative crossings add up to the number of crossings. -/
theorem card_sign_add_card_sign (D : PD) (o : D.Orientation) :
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = D.numCrossings := by
  have hdisj : Disjoint (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1)
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) :=
    Finset.disjoint_filter.2 fun c _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have hunion : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) ∪
      (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = Finset.univ := by
    ext c
    simpa using D.sign_eq_one_or o c
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

/-- Value. The bigrading of a generator is the bigrading of Lipshitz and Sarkar: for a diagram
with `n` crossings, `n₋` of them negative, a generator over the vertex `u` has
`gr_h = -n₋ + |u|` and `gr_q = n - 3 n₋ + |u| + #x₊ - #x₋`, where `#x₊` and `#x₋` count the
circles with the two labels. -/
theorem bigrading_eq_lipshitz_sarkar (D : PD) (o : D.Orientation) (x : EnhancedState D) :
    x.homologicalDegree o =
        -((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) +
          ((Finset.univ.filter fun c => x.state c = true).card : ℤ) ∧
      x.quantumDegree o = (D.numCrossings : ℤ) -
        3 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) +
          ((Finset.univ.filter fun c => x.state c = true).card : ℤ) +
          ((Finset.univ.filter fun C => x.label C = false).card : ℤ) -
          ((Finset.univ.filter fun C => x.label C = true).card : ℤ) := by
  have h := card_sign_add_card_sign D o
  unfold EnhancedState.quantumDegree EnhancedState.pDegree EnhancedState.homologicalDegree
  constructor <;> omega

/-- Link. The chains of bidegree `(i, j)` are the chains of the bracket of height `i + n₋` and
degree `j - n₊ + 2 n₋`, from which the group `KhovanovB.homology ℤ D o i j` is built. -/
theorem bigradedCochains_eq_bracketPiece (D : PD) (o : D.Orientation) (i j : ℤ) :
    bigradedCochains ℤ D o i j = bracketPiece ℤ D
      (i + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ))
      (j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) := by
  ext f
  unfold bigradedCochains
  rw [Submodule.mem_inf, mem_homologicalGrading_iff, mem_bracketPiece_iff_mem_quantumGrading]

/-- Property. For a planar diagram the differential maps the chains of bidegree `(i, j)` to
chains of bidegree `(i + 1, j)`, and it squares to zero: the chains of quantum degree `j` form a
subcomplex `C^{*,j}`, graded by the cohomological degree. -/
theorem differential_mem_bigradedCochains (D : PD) (hD : D.IsPlanar) (o : D.Orientation)
    (i j : ℤ) (f : EnhancedState D → ℤ) (hf : f ∈ bigradedCochains ℤ D o i j) :
    differential ℤ D f ∈ bigradedCochains ℤ D o (i + 1) j ∧
      differential ℤ D (differential ℤ D f) = 0 := by
  refine ⟨?_, LinearMap.congr_fun (differential_comp_differential ℤ hD) f⟩
  rw [mem_bigradedCochains_iff] at hf ⊢
  intro y hy
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : incidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  have h1 := (incidence_ne_zero hD hinc).1
  have h2 := (incidence_ne_zero hD hinc).2
  obtain ⟨h3, h4⟩ := hf x hfx
  constructor
  · unfold EnhancedState.homologicalDegree at h3 ⊢
    unfold EnhancedState.height at h1
    omega
  · rw [quantumDegree_eq_qDegree] at h4 ⊢
    omega

/-! ### Comparison with `KhovanovB.homology` -/

/-- The group of bidegree `(i, j)` is the homology of the bracket in the bidegree `(i', j')` when
`i' = i + n₋` and `j' = j - n₊ + 2 n₋`. -/
noncomputable def toBracket (D : PD) (o : D.Orientation) (i j i' j' : ℤ)
    (hi : i + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = i')
    (hj : j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) = j') :
    bigradedCohomology D o i j ≃ₗ[ℤ] bracketHomology ℤ D i' j' :=
  DegreeTotal.subquotientCongr (differential ℤ D)
    (by rw [bigradedCochains_eq_bracketPiece, hi, hj])
    (by rw [bigradedCochains_eq_bracketPiece, hj, ← hi]; congr 1; ring)

/-- The comparison with the homology of the oriented diagram with integer coefficients. -/
noncomputable def toHomology (D : PD) (o : D.Orientation) (i j : ℤ) :
    bigradedCohomology D o i j ≃ₗ[ℤ] homology ℤ D o i j :=
  (toBracket D o i j _ _ rfl rfl).trans (homologyEquiv ℤ D o i j _ _ rfl rfl).symm

/-- Link. In every bidegree the group is the Khovanov homology `KhovanovB.homology` of the
oriented diagram with coefficients in the integers. -/
theorem bigradedCohomology_linearEquiv_homology (D : PD) (o : D.Orientation) (i j : ℤ) :
    Nonempty (bigradedCohomology D o i j ≃ₗ[ℤ] homology ℤ D o i j) :=
  ⟨toHomology D o i j⟩

/-- Link. In every bidegree the group is the group `KhovanovB.khovanovHomology` of the oriented
diagram, which is defined from the bracket by the two shifts. -/
theorem bigradedCohomology_linearEquiv_khovanovHomology (D : PD) (o : D.Orientation) (i j : ℤ) :
    Nonempty (bigradedCohomology D o i j ≃ₗ[ℤ] khovanovHomology D o i j) :=
  ⟨(toHomology D o i j).trans (KhovanovHomologySanity.toHomology D o i j).symm⟩

/-! ### The cohomology in one degree is the direct sum of the groups of the bidegrees -/

/-- Property. For a planar diagram, the cohomology `H^i(D)` of the Khovanov complex in the
cohomological degree `i`, the cocycles of degree `i` modulo the coboundaries of the chains of
degree `i - 1`, is the direct sum over `j` of the groups `H^{i,j}(D)`: the class of a cocycle of
bidegree `(i, j)`, in the summand `j`, corresponds to its class in `H^i(D)`.  So `H^{i,j}(D)` is
the homogeneous piece of quantum degree `j` of `H^i(D)`. -/
theorem exists_directSum_bigradedCohomology_linearEquiv (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) (i : ℤ) :
    ∃ e : (⨁ j : ℤ, bigradedCohomology D o i j) ≃ₗ[ℤ]
        (↥(LinearMap.ker (differential ℤ D) ⊓ homologicalGrading ℤ D o i) ⧸
          ((homologicalGrading ℤ D o (i - 1)).map (differential ℤ D)).comap
            (LinearMap.ker (differential ℤ D) ⊓ homologicalGrading ℤ D o i).subtype),
      ∀ (j : ℤ) (z : ↥(LinearMap.ker (differential ℤ D) ⊓ bigradedCochains ℤ D o i j)),
        e (DirectSum.lof ℤ ℤ (fun j => bigradedCohomology D o i j) j (Submodule.Quotient.mk z)) =
          Submodule.Quotient.mk ⟨(z : EnhancedState D → ℤ), z.2.1, z.2.2.1⟩ :=
  ⟨DegreeTotal.refineEquiv (mem_homologicalGrading_iff ℤ D o) (mem_quantumGrading_iff ℤ D o)
      (fun j f hf => differential_mem_quantumGrading ℤ D hD o j f hf) i,
    fun j z => DegreeTotal.refineEquiv_lof (mem_homologicalGrading_iff ℤ D o)
      (mem_quantumGrading_iff ℤ D o)
      (fun j f hf => differential_mem_quantumGrading ℤ D hD o j f hf) i j z⟩

/-- Property. For a planar diagram, a cocycle of bidegree `(i, j)` that is the coboundary of a
chain of cohomological degree `i - 1` is the coboundary of a chain of bidegree `(i - 1, j)`: the
group `H^{i,j}(D)` embeds in `H^i(D)`. -/
theorem exists_bigradedCochains_of_differential_eq (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) (i j : ℤ) (w : EnhancedState D → ℤ)
    (hw : w ∈ homologicalGrading ℤ D o (i - 1))
    (hz : differential ℤ D w ∈ bigradedCochains ℤ D o i j) :
    ∃ w' ∈ bigradedCochains ℤ D o (i - 1) j, differential ℤ D w' = differential ℤ D w := by
  have hB := mem_quantumGrading_iff ℤ D o
  have hd : ∀ j, ∀ f ∈ quantumGrading ℤ D o j, differential ℤ D f ∈ quantumGrading ℤ D o j :=
    fun j f hf => differential_mem_quantumGrading ℤ D hD o j f hf
  refine ⟨DegreeTotal.restr ℤ (fun x : EnhancedState D => x.quantumDegree o) j w,
    ⟨DegreeTotal.restr_mem_of_mem (mem_homologicalGrading_iff ℤ D o) hw j,
      DegreeTotal.restr_mem hB j w⟩, ?_⟩
  rw [← DegreeTotal.restr_comm hB hd j w]
  exact DegreeTotal.restr_of_mem hB hz.2

/-! ### Values -/

/-- Value. The round circle, with either orientation: the groups of bidegrees `(0, 1)` and
`(0, -1)` are infinite cyclic and all others vanish. -/
theorem bigradedCohomology_unknot (o : unknot.Orientation) :
    Nonempty (bigradedCohomology unknot o 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology unknot o 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 1) ∧ (i, j) ≠ (0, -1) →
        Subsingleton (bigradedCohomology unknot o i j) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩⟩ := homology_unknot ℤ o
  exact ⟨⟨(toHomology _ o 0 1).trans e1⟩, ⟨(toHomology _ o 0 (-1)).trans e2⟩, fun i j hij =>
    ((toHomology _ o i j).toEquiv.subsingleton_congr).2 (homology_unknot_eq_zero ℤ o i j hij)⟩

/-- Value. The diagram of the unknot with one negative crossing has the groups of the round
circle: infinite cyclic in the bidegrees `(0, 1)` and `(0, -1)`, trivial in `(0, -3)`, `(-1, -1)`
and `(-1, -3)`, the three other bidegrees that carry chains.  The generator `v₋ ⊗ v₋` of
bidegree `(0, -3)` is the coboundary of the generator `v₋` of bidegree `(-1, -3)`, and the
generator `v₊` of bidegree `(-1, -1)` is not a cocycle. -/
theorem bigradedCohomology_kinkNeg :
    Nonempty (bigradedCohomology kinkNeg kinkNegOrientation 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology kinkNeg kinkNegOrientation 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      Subsingleton (bigradedCohomology kinkNeg kinkNegOrientation 0 (-3)) ∧
      Subsingleton (bigradedCohomology kinkNeg kinkNegOrientation (-1) (-1)) ∧
      Subsingleton (bigradedCohomology kinkNeg kinkNegOrientation (-1) (-3)) := by
  obtain ⟨e1⟩ := homology_kinkNeg_zero_one ℤ
  obtain ⟨⟨e2⟩, h3, h4, h5⟩ := homology_kinkNeg ℤ
  exact ⟨⟨(toHomology _ _ 0 1).trans e1⟩, ⟨(toHomology _ _ 0 (-1)).trans e2⟩,
    ((toHomology _ _ 0 (-3)).toEquiv.subsingleton_congr).2 h3,
    ((toHomology _ _ (-1) (-1)).toEquiv.subsingleton_congr).2 h4,
    ((toHomology _ _ (-1) (-3)).toEquiv.subsingleton_congr).2 h5⟩

/-- Value. The Hopf link with two negative crossings: the groups of bidegrees `(0, 0)`,
`(0, -2)`, `(-2, -4)` and `(-2, -6)` are infinite cyclic. -/
theorem bigradedCohomology_hopf_neg :
    Nonempty (bigradedCohomology hopf hopfOrientationNeg 0 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology hopf hopfOrientationNeg 0 (-2) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology hopf hopfOrientationNeg (-2) (-4) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology hopf hopfOrientationNeg (-2) (-6) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, -⟩ := homology_hopf_neg ℤ
  exact ⟨⟨(toHomology _ _ 0 0).trans e1⟩, ⟨(toHomology _ _ 0 (-2)).trans e2⟩,
    ⟨(toHomology _ _ (-2) (-4)).trans e3⟩, ⟨(toHomology _ _ (-2) (-6)).trans e4⟩⟩

/-- Value. The right-handed trefoil, with three positive crossings: the groups of bidegrees
`(0, 1)`, `(0, 3)`, `(2, 5)` and `(3, 9)` are infinite cyclic, the group of bidegree `(3, 7)` is
cyclic of order two, and all other groups vanish. -/
theorem bigradedCohomology_trefoil :
    Nonempty (bigradedCohomology trefoil trefoilOrientation 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology trefoil trefoilOrientation 0 3 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology trefoil trefoilOrientation 2 5 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology trefoil trefoilOrientation 3 9 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (bigradedCohomology trefoil trefoilOrientation 3 7 ≃+ ZMod 2) ∧
      ∀ i j : ℤ, (i, j) ∉ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9), (3, 7)] →
        Subsingleton (bigradedCohomology trefoil trefoilOrientation i j) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩, ⟨e4⟩⟩ := homology_trefoil ℤ
  obtain ⟨e5⟩ := homology_trefoil_int
  exact ⟨⟨(toHomology _ _ 0 1).trans e1⟩, ⟨(toHomology _ _ 0 3).trans e2⟩,
    ⟨(toHomology _ _ 2 5).trans e3⟩, ⟨(toHomology _ _ 3 9).trans e4⟩,
    ⟨(toHomology _ _ 3 7).toAddEquiv.trans e5⟩, fun i j hij =>
    ((toHomology _ _ i j).toEquiv.subsingleton_congr).2
      (homology_trefoil_eq_zero ℤ (fun x hx => by omega) i j hij)⟩

/-! ### Properties -/

/-- Property. The group of a bidegree that no generator has is zero. -/
theorem bigradedCohomology_subsingleton_of_forall_ne (D : PD) (o : D.Orientation) (i j : ℤ)
    (h : ∀ x : EnhancedState D, ¬ (x.homologicalDegree o = i ∧ x.quantumDegree o = j)) :
    Subsingleton (bigradedCohomology D o i j) :=
  subsingleton_subquotient_of_degrees (differential ℤ D)
    (fun x => x.homologicalDegree o) (fun x => x.quantumDegree o) i j
    (bigradedCochains ℤ D o (i - 1) j) (bigradedCochains ℤ D o i j)
    (mem_bigradedCochains_iff ℤ D o i j) h

/-- Property. The bigraded Khovanov cohomology does not change under an oriented Reidemeister
move between planar diagrams, of any of the three types and in any of its oriented forms: the
groups of the two diagrams are isomorphic in every bidegree. -/
theorem bigradedCohomology_of_isOrientedMove
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) (X Y : Σ D : PD, D.Orientation)
    (h : PD.IsOrientedMove τ X Y) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) (i j : ℤ) :
    Nonempty (bigradedCohomology X.1 X.2 i j ≃ₗ[ℤ] bigradedCohomology Y.1 Y.2 i j) := by
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_isPlanarStep ℤ ⟨hX, hY, Or.inr ⟨τ, Or.inl h⟩⟩ i j
  exact ⟨((toHomology X.1 X.2 i j).trans e).trans (toHomology Y.1 Y.2 i j).symm⟩

end BigradedCohomologySanity

end KhovanovB
