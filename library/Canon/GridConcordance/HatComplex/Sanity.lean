/-
Tests for the filtered hat complex of a knot.
-/
import Canon.GridConcordance.FilteredComplex.Sanity
import Canon.GridConcordance.HatComplex
import Canon.Knot.SphereMirror.Sanity
import Canon.KnotFloer.GridTau
import Canon.Lemmas.Grid.HatTauTrefoilFive
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.GridConcordance.Algebra.PointComplex
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.GridConcordance.Hat.Basis
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences
import Canon.Lemmas.GridConcordance.Hat.UnknotTwoPresents
import Canon.Lemmas.GridConcordance.Hat.UnknotTwoRetraction
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Invariance.TauSum
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex
import Canon.Lemmas.GridConcordance.Symmetry.Reverse
import Canon.Models.GridConcordance.TrefoilStaircase

/-!
# Tests for `GridConcordance.IsHatKnotComplex`

* `Ĉ(G)` as a graded filtered complex of vector spaces: its differential is that of the grid
  complex on classes, squares to zero, lowers the Maslov grading by one and keeps every level, and
  the levels increase; on the two by two diagram of the unknot the two states have the gradings
  `-1`, `0` and the levels `-1`, `0`, a variable lowers them by `2` and by `1`, and the
  differential sends the identity state to a variable times the transposition, which is not zero.
* For either column that complex is filtered homotopy equivalent to one generator of grading `0`
  and level `0`, and to no other complex with one generator.
* The complex with one generator at grading `0`, level `0` is a complex of the unknot; the unknot
  has no other with one generator, and the left-handed trefoil has none at level `0`.
* The least level of any complex of a knot that is non-zero on homology is `τ` of the knot, and
  such a complex has one more dimension of cycles than of boundaries; with one generator of level
  `A` it gives `τ = A`; the notion depends on the isotopy class alone.
* Every knot has a complex; the staircase with generators of grading and level `(0, -1)`, `(1, 0)`,
  `(2, 1)` is one of the left-handed trefoil, and its least such level is `-1`.
* Any one diagram and column decide; the complexes of a knot are one class up to equivalence,
  their Euler characteristic is the normalised Alexander polynomial, and the right-handed trefoil
  has `trefoilComplex` and not its dual.
* In each complex `Ĉ(G)` that a complex of a knot models a variable lowers the Maslov grading by
  two and the level by one.
* Exactly one level is least for homology; it adds under connected sums and changes sign under
  the mirror image and the reversed mirror image.
-/

namespace GridConcordance.HatComplexTest

open Grid Diagram
open scoped Manifold

/-- The differential on classes. -/
theorem hatDifferential_mkQ {n : ℕ} (G : Diagram n) (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    hatDifferential G i ((IsHatTau.varMultiples n i).mkQ c) =
      (IsHatTau.varMultiples n i).mkQ (G.differential (ZMod 2) (fun _ => 1) c) :=
  rfl

/-- The differential squares to zero. -/
theorem hatDifferential_comp_self {n : ℕ} (G : Diagram n) (i : Fin n) :
    hatDifferential G i ∘ₗ hatDifferential G i = 0 :=
  LinearMap.ext fun q => GridConcordance.differential_differential G i q

/-- The differential lowers the Maslov grading by one and keeps every level. -/
theorem hatDifferential_mem {n : ℕ} (G : Diagram n) (i : Fin n) :
    (∀ e, ∀ q ∈ hatGrading G i e, hatDifferential G i q ∈ hatGrading G i (e - 1)) ∧
      ∀ m, ∀ q ∈ hatFiltration G i m, hatDifferential G i q ∈ hatFiltration G i m :=
  ⟨fun _ _ hq => GridConcordance.differential_mem_hatGrading G i hq,
    fun _ _ hq => GridConcordance.differential_mem_level G i hq⟩

/-- A variable lowers the Maslov grading by two and, for the diagrams of knots, the level by
one. -/
theorem X_smul_mem {n : ℕ} (G : Diagram n) (i j : Fin n)
    (hG : ∀ k k', G.comp k = G.comp k') :
    (∀ e, ∀ q ∈ hatGrading G i e,
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • q ∈ hatGrading G i (e - 2)) ∧
      ∀ m, ∀ q ∈ hatFiltration G i m,
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • q ∈ hatFiltration G i (m - 1) := by
  constructor
  · rintro e _ ⟨c, hc, rfl⟩
    exact ⟨_, G.X_smul_mem_maslovPiece (ZMod 2) j hc,
      (IsHatTau.varMultiples n i).mkQ.map_smul _ c⟩
  · rintro m _ ⟨c, hc, rfl⟩
    refine ⟨_, G.alexanderFiltration_mono (ZMod 2) (fun comp => ?_)
      (G.X_smul_mem_alexanderFiltration (ZMod 2) j hc),
      (IsHatTau.varMultiples n i).mkQ.map_smul _ c⟩
    obtain ⟨k, rfl⟩ := G.comp_surjective comp
    simp [hG k j]

/-- The levels increase. -/
theorem hatFiltration_mono {n : ℕ} (G : Diagram n) (i : Fin n) :
    Monotone (hatFiltration G i) :=
  fun _ _ h => GridConcordance.level_mono G i h

/-- The levels are those whose least non-zero one on homology is the grid `τ`. -/
theorem mem_hatFiltration_iff {n : ℕ} (G : Diagram n) (i : Fin n) (m : ℤ)
    (q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :
    q ∈ hatFiltration G i m ↔ q ∈ IsHatTau.level G i m :=
  Iff.rfl

/-- The identity state of the unknot diagram: grading `-1`, level `-1`. -/
theorem mkQ_one_mem (i : Fin 2) :
    (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single 1 1) ∈ hatGrading unknotTwo i (-1) ∧
      (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single 1 1) ∈ hatFiltration unknotTwo i (-1) := by
  refine ⟨⟨_, Submodule.subset_span ⟨1, 0, ?_, by simp⟩, rfl⟩,
    ⟨_, Submodule.subset_span ⟨1, 0, fun comp => ?_, by simp⟩, rfl⟩⟩
  · rw [unknotTwo_maslov_one]; simp
  · rw [unknotTwo_alexander_one]; simp

/-- The transposition: grading `0`, level `0`. -/
theorem mkQ_swap_mem (i : Fin 2) :
    (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) 1) ∈
        hatGrading unknotTwo i 0 ∧
      (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) 1) ∈
        hatFiltration unknotTwo i 0 := by
  refine ⟨⟨_, Submodule.subset_span ⟨Equiv.swap 0 1, 0, ?_, by simp⟩, rfl⟩,
    ⟨_, Submodule.subset_span ⟨Equiv.swap 0 1, 0, fun comp => ?_, by simp⟩, rfl⟩⟩
  · rw [unknotTwo_maslov_swap]; simp
  · rw [unknotTwo_alexander_swap]; simp

/-- A variable times the transposition: grading `-2`, level `-1`. -/
theorem mkQ_X_swap_mem (i j : Fin 2) :
    (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X j)) ∈
        hatGrading unknotTwo i (-2) ∧
      (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X j)) ∈
        hatFiltration unknotTwo i (-1) := by
  refine ⟨⟨_, Submodule.subset_span ⟨Equiv.swap 0 1, Finsupp.single j 1, ?_, rfl⟩, rfl⟩,
    ⟨_, Submodule.subset_span ⟨Equiv.swap 0 1, Finsupp.single j 1, fun comp => ?_, rfl⟩,
      rfl⟩⟩
  · rw [unknotTwo_maslov_swap, Fin.sum_univ_two]
    fin_cases j <;> simp
  · rw [unknotTwo_alexander_swap, unknotTwo_columns, Fin.sum_univ_two]
    fin_cases j <;> simp

/-- The class of the transposition is not zero and is not in the level `-1`. -/
theorem mkQ_swap_not_mem (i : Fin 2) :
    (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) 1) ∉
      hatFiltration unknotTwo i (-1) := by
  obtain ⟨p, s, h, hps, hs, -, -, -, -, hlev, -⟩ := exists_unknotTwo_hat_retraction i
  intro hq
  have := hlev (-1) _ hq (by norm_num)
  rw [← hs, hps] at this
  exact one_ne_zero this

/-- The differential sends the identity state to the variable of the other column times the
transposition, which is not zero. -/
theorem hatDifferential_one {i j : Fin 2} (hij : i ≠ j) :
    hatDifferential unknotTwo i ((IsHatTau.varMultiples 2 i).mkQ (Finsupp.single 1 1)) =
        (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X j)) ∧
      (IsHatTau.varMultiples 2 i).mkQ (Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X j)) ≠
        0 := by
  have hN : ∀ c, c ∈ IsHatTau.varMultiples 2 i ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • e = c := by
    intro c; simp [IsHatTau.varMultiples]
  constructor
  · rw [hatDifferential_mkQ, unknotTwo_differential_single_one, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, ← Finsupp.single_sub, single_mem_iff_X_dvd hN]
    rcases GridConcordance.fin_two_cases i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero, single_mem_iff_X_dvd hN]
    intro h
    have h' := map_dvd (MvPolynomial.eval fun k : Fin 2 => if k = i then (0 : ZMod 2) else 1) h
    rw [MvPolynomial.eval_X, if_pos rfl, MvPolynomial.eval_X, if_neg hij.symm] at h'
    exact one_ne_zero (zero_dvd_iff.1 h')

/-- For either column the complex of the unknot diagram is one generator of grading `0` and
level `0`, up to filtered homotopy equivalence. -/
theorem unknotTwo_equivalent_point (i : Fin 2) :
    FilteredHomotopyEquivalent (hatGrading unknotTwo i) (hatFiltration unknotTwo i)
      (hatDifferential unknotTwo i) (FilteredComplex.point 0 0).grading
      (FilteredComplex.point 0 0).filtration (FilteredComplex.point 0 0).d := by
  obtain ⟨p, s, h, hps, hs, hpd, hds, hhom, hhl, hpl, hgr⟩ := exists_unknotTwo_hat_retraction i
  have hself : ∀ q : (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) ⧸
      IsHatTau.varMultiples 2 i, q + q = 0 := fun q => ZModModule.add_self q
  have hsa : ∀ a : ZMod 2, s a = a • s 1 := fun a => by rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨(gradedFiltered_hat unknotTwo i presents_unknotTwo.comp_eq).isComplex
      (exists_hatFiltration_eq_top unknotTwo i presents_unknotTwo.comp_eq),
    (FilteredComplex.point 0 0).isComplex, (Finsupp.lsingle ()).comp p,
    s.comp (Finsupp.lapply ()), h, 0, ?_, ?_, ?_, ?_, ?_, ?_, hhl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e _ ⟨c, hc, rfl⟩
    by_cases he : e = 0
    · subst he
      exact Finsupp.single_mem_supported _ _ (Set.mem_ofPred.2 rfl)
    · change Finsupp.single () (p ((IsHatTau.varMultiples 2 i).mkQ c)) ∈ _
      rw [(hgr e c hc).1 he, Finsupp.single_zero]
      exact zero_mem _
  · intro e b hb
    change s (b ()) ∈ _
    rw [hsa, hs]
    by_cases he : e = 0
    · subst he
      exact Submodule.smul_mem _ _ (mkQ_swap_mem i).1
    · rw [FilteredComplex.eq_zero_of_mem_point_grading hb (Ne.symm he), Finsupp.zero_apply,
        zero_smul]
      exact zero_mem _
  · rintro e _ ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hh⟩ := (hgr e c hc).2
    exact ⟨c', hc', hh.symm⟩
  · intro e b _
    exact zero_mem _
  · intro m q hq
    by_cases hm : m < 0
    · change Finsupp.single () (p q) ∈ _
      rw [hpl m q hq hm, Finsupp.single_zero]
      exact zero_mem _
    · exact Finsupp.single_mem_supported _ _ (Set.mem_ofPred.2 (not_lt.1 hm))
  · intro m b hb
    change s (b ()) ∈ _
    rw [hsa, hs]
    by_cases hm : m < 0
    · rw [FilteredComplex.eq_zero_of_mem_point_filtration hb hm, Finsupp.zero_apply, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (hatFiltration_mono _ _ (not_lt.1 hm) (mkQ_swap_mem i).2)
  · intro m b _
    exact zero_mem _
  · refine LinearMap.ext fun q => ?_
    change Finsupp.single () (p (IsHatTau.differential unknotTwo i q)) = 0
    rw [hpd, Finsupp.single_zero]
  · refine LinearMap.ext fun b => ?_
    change s 0 = IsHatTau.differential unknotTwo i (s (b ()))
    rw [map_zero, hsa, LinearMap.map_smul_of_tower, hds, smul_zero]
  · refine LinearMap.ext fun q => ?_
    change IsHatTau.differential unknotTwo i (h q) + h (IsHatTau.differential unknotTwo i q) =
      s ((Finsupp.single () (p q) : Unit →₀ ZMod 2) ()) - q
    rw [← hhom, Finsupp.single_eq_same, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (hself q),
      add_comm]
  · refine LinearMap.ext fun b => ?_
    change (0 : (Unit →₀ ZMod 2)) + 0 = Finsupp.single () (p (s (b ()))) - b
    rw [hsa, map_smul, hps, smul_eq_mul, mul_one, add_zero]
    ext
    simp

/-- The complex of the unknot diagram is no other complex with one generator. -/
theorem unknotTwo_point_unique (i : Fin 2) {M A : ℤ}
    (hC : FilteredHomotopyEquivalent (hatGrading unknotTwo i) (hatFiltration unknotTwo i)
      (hatDifferential unknotTwo i) (FilteredComplex.point M A).grading
      (FilteredComplex.point M A).filtration (FilteredComplex.point M A).d) :
    M = 0 ∧ A = 0 := by
  obtain ⟨-, -, f, g, k, k', hfg, hgg, -, -, hfl, hgl, -, -, hfd, hgd, hgf, hfgid⟩ := hC
  have hne := unknotTwo_apply_swap_ne_zero f g k hgf
  have hM : M = 0 := by
    by_contra hM
    exact hne (FilteredComplex.eq_zero_of_mem_point_grading
      (hfg 0 _ (mkQ_swap_mem i).1) hM)
  have hA : A ≤ 0 := by
    by_contra hA
    exact hne (FilteredComplex.eq_zero_of_mem_point_filtration
      (hfl 0 _ (mkQ_swap_mem i).2) (not_le.1 hA))
  refine ⟨hM, le_antisymm hA ?_⟩
  by_contra hA'
  have hgA := hgl A _ (FilteredComplex.single_mem_point_filtration M A)
  have hgid : f (g (Finsupp.single () 1)) = Finsupp.single () 1 := by
    have h2 := LinearMap.congr_fun hfgid (Finsupp.single () 1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_zero, add_zero] at h2
    exact sub_eq_zero.1 h2.symm
  have hd : hatDifferential unknotTwo i (g (Finsupp.single () 1)) = 0 := by
    have h3 := LinearMap.congr_fun hgd (Finsupp.single () 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at h3
    exact h3.symm
  obtain ⟨p', s', h', -, -, -, -, hhom', -, hpl', -⟩ := exists_unknotTwo_hat_retraction i
  have h3 := hhom' (g (Finsupp.single () 1))
  rw [hpl' A _ hgA (not_le.1 hA'), map_zero, add_zero,
    show IsHatTau.differential unknotTwo i (g (Finsupp.single () 1)) = 0 from hd, map_zero,
    add_zero] at h3
  have h5 := LinearMap.congr_fun hfd (h' (g (Finsupp.single () 1)))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h5
  change f (IsHatTau.differential unknotTwo i (h' (g (Finsupp.single () 1)))) = 0 at h5
  rw [← h3, hgid] at h5
  exact one_ne_zero (Finsupp.single_eq_zero.1 h5)

/-- A complex with one generator of level `A` has, on every diagram and column, a cycle of level
`A` that is not a boundary, and none of a lower level. -/
theorem hasHatCycle_iff_of_point {n : ℕ} (G : Diagram n) (i : Fin n) {M A : ℤ}
    (hC : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      (FilteredComplex.point M A).grading (FilteredComplex.point M A).filtration
      (FilteredComplex.point M A).d) (k : ℤ) :
    G.HasHatCycle i k ↔ A ≤ k := by
  obtain ⟨-, -, f, g, h, h', -, -, -, -, hfl, hgl, -, -, hfd, hgd, hgf, hfg⟩ := hC
  have hN : ∀ c, c ∈ IsHatTau.varMultiples n i ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c := by
    intro c; simp [IsHatTau.varMultiples]
  rw [G.hasHatCycle_iff_mem hN]
  constructor
  · rintro ⟨c, hc, hdc, hce⟩
    by_contra hk
    have h0 : hatDifferential G i ((IsHatTau.varMultiples n i).mkQ c) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hdc
    have h1 : f ((IsHatTau.varMultiples n i).mkQ c) = 0 :=
      FilteredComplex.eq_zero_of_mem_point_filtration (hfl k _ ⟨c, hc, rfl⟩) (not_le.1 hk)
    have h2 := LinearMap.congr_fun hgf ((IsHatTau.varMultiples n i).mkQ c)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      h0, h1, map_zero, add_zero, zero_sub] at h2
    obtain ⟨e, he⟩ := (IsHatTau.varMultiples n i).mkQ_surjective
      (h ((IsHatTau.varMultiples n i).mkQ c))
    rw [← he, hatDifferential_mkQ, eq_neg_iff_add_eq_zero,
      ← map_add (IsHatTau.varMultiples n i).mkQ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h2
    exact hce (-e) (by rw [map_neg, sub_neg_eq_add, add_comm]; exact h2)
  · intro hk
    obtain ⟨c, hc, hce⟩ := hatFiltration_mono G i hk
      (hgl A _ (FilteredComplex.single_mem_point_filtration M A))
    refine ⟨c, hc, ?_, fun e he => ?_⟩
    · rw [← Submodule.Quotient.mk_eq_zero]
      have := LinearMap.congr_fun hgd (Finsupp.single () 1)
      simp only [LinearMap.comp_apply] at this
      rw [← hce] at this
      refine Eq.trans this.symm ?_
      rw [LinearMap.zero_apply, map_zero]
    · have h1 : g (Finsupp.single () 1) =
          hatDifferential G i ((IsHatTau.varMultiples n i).mkQ e) := by
        rw [← hce, hatDifferential_mkQ, ← sub_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero _).2 he
      have h2 := LinearMap.congr_fun hfg (Finsupp.single () 1)
      have h3 := LinearMap.congr_fun hfd ((IsHatTau.varMultiples n i).mkQ e)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at h2 h3
      rw [h1, h3] at h2
      simp only [LinearMap.zero_apply, map_zero, add_zero, zero_sub] at h2
      exact one_ne_zero (Finsupp.single_eq_zero.1 (neg_eq_zero.1 h2.symm))

/-- One generator of grading `0` and level `0` is a complex of the unknot: it serves every grid
diagram of the unknot and every column. -/
theorem isHatKnotComplex_unknot :
    IsHatKnotComplex Knot.unknot.toSphere (FilteredComplex.point 0 0) :=
  GridConcordance.isHatKnotComplex_of_presents GridConcordance.presents_unknotTwo 0
    (unknotTwo_equivalent_point 0)

/-- A complex of the unknot with one generator has grading `0` and level `0`. -/
theorem unknot_point_unique {M A : ℤ}
    (h : IsHatKnotComplex Knot.unknot.toSphere (FilteredComplex.point M A)) : M = 0 ∧ A = 0 :=
  unknotTwo_point_unique 0 (h.2 2 unknotTwo GridConcordance.presents_unknotTwo 0)

/-- One generator at level `0` is not a complex of the left-handed trefoil. -/
theorem not_isHatKnotComplex_leftTrefoil (M : ℤ) :
    ¬ IsHatKnotComplex Knot.leftTrefoil.toSphere (FilteredComplex.point M 0) := fun h =>
  absurd ((hasHatCycle_iff_of_point trefoilFive 0 (h.2 5 trefoilFive presents_leftTrefoil 0) (-1)).1
    ((hasHatCycle_trefoilFive_iff _ _).2 le_rfl)) (by norm_num)

/-- For every complex of a knot the cycles have one dimension more than the boundaries, and the
least level that is non-zero on homology is `τ` of the knot. -/
theorem finrank_and_isGridTau_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : FilteredComplex}
    (h : IsHatKnotComplex K C) (t : ℤ) :
    Module.finrank (ZMod 2) (LinearMap.ker C.d) =
        Module.finrank (ZMod 2) (LinearMap.range C.d) + 1 ∧
      (KnotFloer.IsGridTau K t ↔
        IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t) :=
  ⟨GridConcordance.IsHatKnotComplex.finrank_ker_d h,
    GridConcordance.IsHatKnotComplex.isGridTau_iff h t⟩

/-- Every knot of the three-sphere has a complex. -/
theorem exists_isHatKnotComplex
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C, IsHatKnotComplex K C := by
  obtain ⟨n, G, hn, hG⟩ := exists_presents_of_smooth le_rfl K
  obtain ⟨C, hC, -⟩ := GridConcordance.exists_hatModel hG ⟨0, hn⟩
  exact ⟨C, GridConcordance.isHatKnotComplex_of_presents hG ⟨0, hn⟩ hC⟩

/-- The staircase is a complex of the left-handed trefoil: three generators of Maslov gradings
`0`, `1`, `2` and levels `-1`, `0`, `1`, the last going to the middle one. -/
theorem isHatKnotComplex_leftTrefoil :
    IsHatKnotComplex Knot.leftTrefoil.toSphere trefoilComplex.dual :=
  GridConcordance.isHatKnotComplex_of_presents presents_leftTrefoil 0
    (GridConcordance.trefoilFive_hat_equivalent_staircase 0)

/-- The least level of the staircase of the left-handed trefoil that is non-zero on homology is
`-1`. -/
theorem isLeast_leftTrefoil :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration trefoilComplex.dual.d
      trefoilComplex.dual.filtration k ≠ ⊥} (-1) :=
  (GridConcordance.IsHatKnotComplex.isHatTau_iff isHatKnotComplex_leftTrefoil presents_leftTrefoil
      (-1)).1
    ((trefoilFive.isHatTau_iff_hasHatCycle (-1)).2
      ⟨(hasHatCycle_trefoilFive_iff _ _).2 le_rfl,
        fun hc => absurd ((hasHatCycle_trefoilFive_iff _ _).1 hc) (by norm_num)⟩)

/-- A complex with one generator of level `A` gives `τ = A`. -/
theorem isGridTau_of_point
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M A : ℤ}
    (h : IsHatKnotComplex K (FilteredComplex.point M A)) : KnotFloer.IsGridTau K A := by
  refine ⟨h.1, fun n G hG => ?_⟩
  have : NeZero n := by
    obtain ⟨start, -, -, -⟩ := hG
    exact NeZero.of_pos (start 0).pos
  exact (G.isHatTau_iff_hasHatCycle A).2
    ⟨(hasHatCycle_iff_of_point G 0 (h.2 n G hG 0) A).2 le_rfl,
      fun hc => absurd ((hasHatCycle_iff_of_point G 0 (h.2 n G hG 0) _).1 hc) (by omega)⟩

/-- One diagram and one column decide: the complexes of a knot are those equivalent to the hat
complex of any one of its diagrams with any one column. -/
theorem iff_of_presents
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
    {G : Diagram n} (hG : G.Presents K) (i : Fin n) (C : FilteredComplex) :
    IsHatKnotComplex K C ↔
      FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
        C.grading C.filtration C.d :=
  ⟨fun h => h.2 n G hG i, GridConcordance.isHatKnotComplex_of_presents hG i⟩

/-- Every complex `Ĉ(G)` that a complex of a knot models is one of modules over the polynomial
ring in which a variable lowers the Maslov grading by two and the level by one. -/
theorem X_smul_mem_of_isHatKnotComplex
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : FilteredComplex} (h : IsHatKnotComplex K C) {n : ℕ} {G : Diagram n}
    (hG : G.Presents K) (i j : Fin n) :
    (∀ e, ∀ q ∈ hatGrading G i e,
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • q ∈ hatGrading G i (e - 2)) ∧
      (∀ m, ∀ q ∈ hatFiltration G i m,
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • q ∈ hatFiltration G i (m - 1)) ∧
      FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
        C.grading C.filtration C.d :=
  ⟨(X_smul_mem G i j hG.comp_eq).1, (X_smul_mem G i j hG.comp_eq).2, h.2 n G hG i⟩

/-- The complexes of a knot are one class up to filtered homotopy equivalence. -/
theorem equivalent_and_of_equivalent
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C C' : FilteredComplex} (h : IsHatKnotComplex K C) :
    IsHatKnotComplex K C' ↔ C.Equivalent C' :=
  ⟨GridConcordance.IsHatKnotComplex.equivalent h,
    fun e => ⟨h.1, fun n G hG i =>
      GridConcordance.FilteredHomotopyEquivalent.trans (h.2 n G hG i) e⟩⟩

/-- Every complex of a knot has exactly one least level that is non-zero on homology. -/
theorem existsUnique_isLeast
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : FilteredComplex} (h : IsHatKnotComplex K C) :
    ∃! t : ℤ,
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t := by
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  have ht := (GridConcordance.IsHatKnotComplex.isGridTau_iff h (τ K)).1 ⟨(hτ K).2, (hτ K).1⟩
  exact ⟨τ K, ht, fun s hs => hs.unique ht⟩

/-- The least level non-zero on homology adds under connected sums. -/
theorem isLeast_add_of_isSphereConnectedSum
    {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C C₁ C₂ : FilteredComplex} (hK : Knot.IsSphereConnectedSum K₁ K₂ K)
    (h₁ : IsHatKnotComplex K₁ C₁) (h₂ : IsHatKnotComplex K₂ C₂) (h : IsHatKnotComplex K C)
    {a b : ℤ}
    (ha : IsLeast {k | _root_.FilteredComplex.inducedFiltration C₁.d C₁.filtration k ≠ ⊥} a)
    (hb : IsLeast {k | _root_.FilteredComplex.inducedFiltration C₂.d C₂.filtration k ≠ ⊥} b) :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} (a + b) :=
  (GridConcordance.IsHatKnotComplex.isGridTau_iff h _).1
    (GridConcordance.isGridTau_connectedSum hK
      ((GridConcordance.IsHatKnotComplex.isGridTau_iff h₁ a).2 ha)
      ((GridConcordance.IsHatKnotComplex.isGridTau_iff h₂ b).2 hb))

/-- The least level non-zero on homology changes sign under the mirror image and under the
reversed mirror image. -/
theorem isLeast_neg_of_sphereMirror
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C C' C'' : FilteredComplex} (h : IsHatKnotComplex K C)
    (h' : IsHatKnotComplex K.sphereMirror C') (h'' : IsHatKnotComplex K.sphereMirror.reverse C'')
    {a : ℤ}
    (ha : IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} a) :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration C'.d C'.filtration k ≠ ⊥} (-a) ∧
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C''.d C''.filtration k ≠ ⊥} (-a) :=
  have ht := (GridConcordance.IsHatKnotComplex.isGridTau_iff h a).2 ha
  ⟨(GridConcordance.IsHatKnotComplex.isGridTau_iff h' _).1
      (GridConcordance.isGridTau_sphereMirror ht),
    (GridConcordance.IsHatKnotComplex.isGridTau_iff h'' _).1
      (GridConcordance.isGridTau_sphereMirror_reverse ht)⟩

/-- The normalisation of the levels: the Euler characteristic of every complex of a knot is the
normalised Alexander polynomial. -/
theorem isNormalizedAlexanderPolynomial
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : FilteredComplex}
    (h : IsHatKnotComplex K C) :
    Alexander.IsNormalizedAlexanderPolynomial K.complement C.eulerCharacteristic :=
  GridConcordance.IsHatKnotComplex.isNormalizedAlexanderPolynomial h

/-- The right-handed trefoil, the mirror image of the left-handed one, has `trefoilComplex`,
whose least level is `1`, and not the dual one. -/
theorem rightTrefoil :
    IsHatKnotComplex Knot.rightTrefoil.toSphere trefoilComplex ∧
      ¬ IsHatKnotComplex Knot.rightTrefoil.toSphere trefoilComplex.dual := by
  obtain ⟨C, hC⟩ := exists_isHatKnotComplex Knot.rightTrefoil.toSphere
  have hm : Knot.rightTrefoil.toSphere = Knot.leftTrefoil.toSphere.sphereMirror :=
    Knot.SphereMirrorSanity.toSphere_mirror Knot.leftTrefoil
  have e1 := GridConcordance.IsHatKnotComplex.equivalent_dual_sphereMirror
    isHatKnotComplex_leftTrefoil (C' := C) (hm ▸ hC)
  have hdd := GridConcordance.TensorDualTest.dual_dual trefoilComplex
  have e2 : trefoilComplex.dual.dual.Equivalent trefoilComplex :=
    FilteredComplex.Equivalent.of_generatorEquiv (Equiv.refl (Fin 3))
      (fun x => (congrFun hdd.1 x).symm) (fun x => (congrFun hdd.2.1 x).symm)
      (fun x => (Finsupp.mapDomain_id ..).trans (LinearMap.congr_fun hdd.2.2 _))
  have h := (equivalent_and_of_equivalent hC).2 (e1.trans e2)
  refine ⟨h, fun h' => ?_⟩
  have h1 := (GridConcordance.IsHatKnotComplex.isGridTau_iff h 1).2
    GridConcordance.TensorDualTest.isLeast_trefoil
  exact absurd (((GridConcordance.IsHatKnotComplex.isGridTau_iff h' 1).1 h1).unique
    isLeast_leftTrefoil) (by norm_num)

/-- The notion depends on the isotopy class alone. -/
theorem of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : FilteredComplex} (h : K.IsotopicB K') (hC : IsHatKnotComplex K C) :
    IsHatKnotComplex K' C := by
  obtain ⟨n, G, hG⟩ := hC.1
  exact ⟨⟨n, G, hG.of_isotopic h⟩, fun n' G' hG' => hC.2 n' G' (hG'.of_isotopic h.symm)⟩

end GridConcordance.HatComplexTest
