/-
Tests for sutured annular Khovanov homology.
-/
import Canon.Khovanov.AnnularHomology
import Canon.Khovanov.AnnularComplex.Sanity
import Canon.Khovanov.LeePhi.Sanity
import Canon.Lemmas.Homology.HomogeneousClasses
import Canon.Lemmas.Khovanov.AnnularCurrentChain
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.Incidence

/-!
# Tests for sutured annular Khovanov homology

The homology is computed in tridegrees on a circle around the puncture, on a circle beside it, on
the circle around the puncture with a kink, which has the same homology as the round one, and on
the closure of the positive braid with two strands and one crossing, where it is larger than the
Khovanov homology of the unknot.  In general it is the direct sum of its parts of one tridegree
and of its parts of one annular degree, which are computed on the two circles.
-/

namespace KhovanovB

namespace AnnularHomologySanity

open Diagram Diagram.Example AnnularComplexSanity

/-! ### Classes -/

/-- Property. Two cycles have the same class exactly when they differ by a boundary. -/
theorem class_eq_iff (R : Type) [CommRing R] (A : AnnularPD)
    (z w : LinearMap.ker (annularDifferential R A)) :
    SKh.class R A z = SKh.class R A w ↔
      z.1 - w.1 ∈ LinearMap.range (annularDifferential R A) :=
  Submodule.Quotient.eq _

/-- Property. Every class is the class of a cycle. -/
theorem class_surjective (R : Type) [CommRing R] (A : AnnularPD) :
    Function.Surjective (SKh.class R A) :=
  Submodule.mkQ_surjective _

/-- Property. A chain lies in the piece of a tridegree exactly when it vanishes at all other
generators. -/
theorem mem_annularPiece_iff (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation)
    (i j k : ℤ) (f : EnhancedState A.toPD → R) :
    f ∈ annularPiece R A o i j k ↔ ∀ x, f x ≠ 0 →
      x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k := by
  rw [annularPiece, (Pi.basisFun R (EnhancedState A.toPD)).mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
    Set.mem_ofPred_eq]

/-- A cycle that is supported at one generator of tridegree `(i, j, k)` which no boundary meets
gives a non-zero class in `SKh^{i,j,k}`. -/
theorem skhPiece_ne_bot (A : AnnularPD) (o : A.toPD.Orientation) (i j k : ℤ)
    (z : EnhancedState A.toPD → ℤ) (hz : annularDifferential ℤ A z = 0)
    (hdeg : ∀ x, z x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k)
    (y : EnhancedState A.toPD) (hy : z y ≠ 0)
    (hin : ∀ x, ¬ (kDegree A y = kDegree A x + 0 ∧ incidence A.toPD x y ≠ 0)) :
    skhPiece ℤ A o i j k ≠ ⊥ := by
  intro h
  have hmem : SKh.class ℤ A ⟨z, hz⟩ ∈ skhPiece ℤ A o i j k :=
    ⟨⟨z, hz⟩, (mem_annularPiece_iff ℤ A o i j k z).2 hdeg, rfl⟩
  rw [h, Submodule.mem_bot, ← (SKh.class ℤ A).map_zero, class_eq_iff] at hmem
  obtain ⟨u, hu⟩ := hmem
  apply hy
  have hy' := congrFun hu y
  simp only [ZeroMemClass.coe_zero, sub_zero] at hy'
  rw [← hy']
  simp only [annularDifferential, kComponent, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.of_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hk
  · have h0 : cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 := by
      by_contra h0
      exact hin x ⟨hk, h0⟩
    simp [h0]
  · simp

/-- Where there is no generator of a tridegree the homology of that tridegree vanishes. -/
theorem skhPiece_eq_bot (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation)
    (i j k : ℤ)
    (h : ∀ x : EnhancedState A.toPD,
      ¬ (x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k)) :
    skhPiece R A o i j k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨w, hw, rfl⟩
  have hw0 : w = 0 := by
    apply Subtype.ext
    funext x
    by_contra hx
    exact h x ((mem_annularPiece_iff R A o i j k w.1).1 hw x hx)
  rw [hw0, map_zero]

/-- Property. Where the sutured differential vanishes, the classes in the summand of degree `k` are
those of the chains supported in degree `k`. -/
theorem class_mem_skhWeightPiece (R : Type) [CommRing R] (A : AnnularPD)
    (h0 : annularDifferential R A = 0) (k : ℤ) (z : LinearMap.ker (annularDifferential R A))
    (hz : SKh.class R A z ∈ skhWeightPiece R A k) :
    ∀ x, z.1 x ≠ 0 → kDegree A x = k := by
  obtain ⟨w, hw, hwz⟩ := hz
  obtain ⟨u, hu⟩ := (class_eq_iff R A w z).1 hwz
  have hzero : w.1 - z.1 = 0 := by
    rw [← hu]
    exact LinearMap.congr_fun h0 u
  rw [← sub_eq_zero.1 hzero]
  have hw' : w.1 ∈ Submodule.span R (Pi.basisFun R (EnhancedState A.toPD) '' {x | kDegree A x = k}) :=
    hw
  rw [(Pi.basisFun R (EnhancedState A.toPD)).mem_span_image] at hw'
  intro x hx
  exact hw' (by simpa using hx)

/-- Property. The homology of all gradings together is the internal direct sum of the groups of
one tridegree. -/
theorem isInternal_trigraded (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation) :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => skhPiece R A o t.1 t.2.1 t.2.2 := by
  have e : (fun t : ℤ × ℤ × ℤ => skhPiece R A o t.1 t.2.1 t.2.2) =
      Cancellation.classesIn (annularDifferential R A)
        fun x => (x.homologicalDegree o, x.quantumDegree o, kDegree A x) := by
    funext t
    unfold skhPiece Cancellation.classesIn annularPiece
    simp only [Prod.ext_iff]
    rfl
  rw [e]
  refine Cancellation.isInternal_classesIn (σ := fun t => t + (1, 0, 0)) (add_left_injective _)
    fun t f hf y hy => ?_
  refine vecMul_apply_ne_zero
    (Q := fun y => (y.homologicalDegree o, y.quantumDegree o, kDegree A y) = t + (1, 0, 0))
    (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar (x := x) (y := y) fun h0 => hxy (by
      rw [show cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 from h0, Int.cast_zero])
    subst hx
    simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero]
    simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 ⊢
    omega
  · exact absurd rfl hxy

/-- Property. It is also the internal direct sum of the summands of one annular degree. -/
theorem isInternal_weights (R : Type) [CommRing R] (A : AnnularPD) :
    DirectSum.IsInternal (skhWeightPiece R A) :=
  Cancellation.isInternal_classesIn (σ := id) Function.injective_id fun k f hf y hy => by
    refine vecMul_apply_ne_zero (Q := fun y => kDegree A y = k) (fun x y hxy hx => ?_) hf hy
    rw [Matrix.of_apply] at hxy
    split_ifs at hxy with hk
    · rw [hk, hx, add_zero]
    · exact absurd rfl hxy

/-- Property. A chain of homological degree `i` lives on vertices of height `i + n₋` of the cube. -/
theorem annularPiece_height (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation)
    (i j k : ℤ) (f : EnhancedState A.toPD → R) (hf : f ∈ annularPiece R A o i j k)
    (x : EnhancedState A.toPD) (hx : f x ≠ 0) :
    ((Finset.univ.filter fun c => x.state c = true).card : ℤ) =
      i + ((Finset.univ.filter fun c : A.toPD.Crossing => A.toPD.sign o c = -1).card : ℤ) := by
  have h := ((mem_annularPiece_iff R A o i j k f).1 hf x hx).1
  simp only [EnhancedState.homologicalDegree] at h
  omega

/-- Link. The chains of one tridegree lie in Khovanov's piece of that quantum degree. -/
theorem annularPiece_le_quantumGrading (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k : ℤ) :
    annularPiece R A o i j k ≤ quantumGrading R A.toPD o j :=
  Submodule.span_mono (Set.image_mono fun _ hx => hx.2.1)

/-- Link. The chains of one tridegree lie in the filtration step of their annular degree. -/
theorem annularPiece_le_annularFiltration (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k : ℤ) :
    annularPiece R A o i j k ≤ annularFiltration R A k :=
  Submodule.span_mono (Set.image_mono fun _ hx => le_of_eq hx.2.2)

/-- Property. The sutured differential has degree `(1, 0, 0)`. -/
theorem annularDifferential_mem_annularPiece (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k : ℤ) (f : EnhancedState A.toPD → R)
    (hf : f ∈ annularPiece R A o i j k) :
    annularDifferential R A f ∈ annularPiece R A o (i + 1) j k := by
  rw [annularPiece, mem_span_basisFun_iff] at hf ⊢
  intro y hy
  refine vecMul_apply_ne_zero (Q := fun y : EnhancedState A.toPD => y ∈
    {x | x.homologicalDegree o = i + 1 ∧ x.quantumDegree o = j ∧ kDegree A x = k})
    (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar (x := x) (y := y) fun h0 => hxy (by
      rw [show cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 from h0, Int.cast_zero])
    obtain ⟨hi, hj, hk'⟩ := hx
    simp only [Set.mem_ofPred_eq, EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 hi hj ⊢
    omega
  · exact absurd rfl hxy

/-- Property. The pieces of all tridegrees give the whole module of chains. -/
theorem iSup_annularPiece (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation) :
    ⨆ (i : ℤ) (j : ℤ) (k : ℤ), annularPiece R A o i j k = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun R (EnhancedState A.toPD)).span_eq, Submodule.span_le]
  rintro - ⟨x, rfl⟩
  exact Submodule.mem_iSup_of_mem (x.homologicalDegree o) (Submodule.mem_iSup_of_mem
    (x.quantumDegree o) (Submodule.mem_iSup_of_mem (kDegree A x)
      (Submodule.subset_span ⟨x, ⟨rfl, rfl, rfl⟩, rfl⟩)))

/-- Property. The group of a tridegree is the homology of the trigraded complex there: the class
of a cycle of tridegree `(i, j, k)` is zero exactly when it is the boundary of a chain of
tridegree `(i - 1, j, k)`. -/
theorem class_eq_zero_iff (R : Type) [CommRing R] (A : AnnularPD) (o : A.toPD.Orientation)
    (i j k : ℤ) (z : LinearMap.ker (annularDifferential R A))
    (hz : z.1 ∈ annularPiece R A o i j k) :
    SKh.class R A z = 0 ↔ ∃ u ∈ annularPiece R A o (i - 1) j k,
      annularDifferential R A u = z.1 := by
  rw [← (SKh.class R A).map_zero, class_eq_iff, ZeroMemClass.coe_zero, sub_zero]
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨u, _, hu⟩ => ⟨u, hu⟩⟩
  classical
  let deg : EnhancedState A.toPD → ℤ × ℤ × ℤ := fun x =>
    (x.homologicalDegree o, x.quantumDegree o, kDegree A x)
  have hmem : ∀ (t : ℤ × ℤ × ℤ) (f : EnhancedState A.toPD → R),
      Cancellation.SupportedIn deg t f ↔ f ∈ annularPiece R A o t.1 t.2.1 t.2.2 := by
    intro t f
    rw [annularPiece, mem_span_basisFun_iff]
    simp [Cancellation.SupportedIn, deg, Prod.ext_iff]
  refine ⟨Cancellation.restrictTo deg (i - 1, j, k) v,
    (hmem (i - 1, j, k) _).1 (Cancellation.supportedIn_restrictTo deg (i - 1, j, k) v), ?_⟩
  have hd : ∀ (t : ℤ × ℤ × ℤ) (f : EnhancedState A.toPD → R),
      Cancellation.SupportedIn deg t f →
        Cancellation.SupportedIn deg (t + (1, 0, 0)) (annularDifferential R A f) := by
    rintro ⟨a, b, c⟩ f hf
    refine (hmem ((a, b, c) + (1, 0, 0)) (annularDifferential R A f)).2 ?_
    have h : annularDifferential R A f ∈ annularPiece R A o (a + 1) (b + 0) (c + 0) := by
      rw [add_zero, add_zero]
      exact annularDifferential_mem_annularPiece R A o a b c f ((hmem (a, b, c) f).1 hf)
    exact h
  have h := Cancellation.restrictTo_comp_of_mapsTo (d := annularDifferential R A)
    (σ := fun t : ℤ × ℤ × ℤ => t + (1, 0, 0)) (add_left_injective _) hd (i - 1, j, k) v
  have e : ((i - 1, j, k) : ℤ × ℤ × ℤ) + (1, 0, 0) = (i, j, k) := by simp
  have hz' : Cancellation.SupportedIn deg (i, j, k) z.1 := (hmem (i, j, k) z.1).2 hz
  rw [e, hv, Cancellation.restrictTo_of_supportedIn hz', if_pos rfl] at h
  exact h.symm

/-- Property. Boundaries have class zero. -/
theorem class_boundary (R : Type) [CommRing R] (A : AnnularPD) (f : EnhancedState A.toPD → R)
    (hf : annularDifferential R A f ∈ LinearMap.ker (annularDifferential R A)) :
    SKh.class R A ⟨annularDifferential R A f, hf⟩ = 0 := by
  rw [← (SKh.class R A).map_zero, class_eq_iff]
  exact ⟨f, by simp⟩

/-! ### The bicomplex -/

/-- Property. An entry of the cube keeps the annular grading or lowers it by two. -/
theorem kDegree_of_cubeIncidence (A : AnnularPD) (x y : EnhancedState A.toPD)
    (h : cubeIncidence mulCoeff comulCoeff A.toPD x y ≠ 0) :
    kDegree A y = kDegree A x ∨ kDegree A y = kDegree A x - 2 := by
  rw [cubeIncidence_mul_eq] at h
  by_cases hq : y.qDegree = x.qDegree
  · rw [if_pos hq] at h
    have hd := (isLeeCube_planar A.toPD A.arcSign
      fun s C => A.abs_circleWeight_arcSign_le_one s C).degree_mem _ _ h
    simp only [CircleWeight.biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, kDegree_eq_annularDeg, ← qDegree_eq_cube] at hd ⊢
    omega
  · exact absurd (if_neg hq) h

/-- Property. The Khovanov differential is the sum of the sutured differential and of a component
which lowers the annular grading by two. -/
theorem differential_eq_add (R : Type) [CommRing R] (A : AnnularPD) :
    differential R A.toPD =
      annularDifferential R A + kComponent R mulCoeff comulCoeff A (-2) := by
  refine LinearMap.ext fun f => funext fun y => ?_
  simp only [differential, annularDifferential, kComponent, LinearMap.add_apply, Pi.add_apply,
    Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
    ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun x _ => congrArg (f x * ·) ?_
  show ((cubeIncidence mulCoeff comulCoeff A.toPD x y : ℤ) : R) = _
  by_cases h0 : cubeIncidence mulCoeff comulCoeff A.toPD x y = 0
  · simp [h0]
  · rcases kDegree_of_cubeIncidence A x y h0 with hk | hk
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos (by omega), zero_add]

/-- Property. The two components form a bicomplex: each squares to zero and they anticommute. -/
theorem bicomplex (R : Type) [CommRing R] (A : AnnularPD) :
    annularDifferential R A * annularDifferential R A = 0 ∧
      kComponent R mulCoeff comulCoeff A (-2) * kComponent R mulCoeff comulCoeff A (-2) = 0 ∧
      annularDifferential R A * kComponent R mulCoeff comulCoeff A (-2) +
        kComponent R mulCoeff comulCoeff A (-2) * annularDifferential R A = 0 :=
  have h := annular_currentRelations R (A := A) (w := A.arcSign) A.circleWeight_arcSign
  ⟨h.d₀_d₀, h.dMinus_dMinus, h.d₀_dMinus⟩

/-- Property. The component which lowers the grading has degree `(1, 0, -2)`, so degree
`(1, 2, -2)` in the gradings `(i, j - k, k)`. -/
theorem kComponent_mem_annularPiece (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k : ℤ) (f : EnhancedState A.toPD → R)
    (hf : f ∈ annularPiece R A o i j k) :
    kComponent R mulCoeff comulCoeff A (-2) f ∈ annularPiece R A o (i + 1) j (k - 2) := by
  rw [annularPiece, mem_span_basisFun_iff] at hf ⊢
  intro y hy
  refine vecMul_apply_ne_zero (Q := fun y : EnhancedState A.toPD => y ∈
    {x | x.homologicalDegree o = i + 1 ∧ x.quantumDegree o = j ∧ kDegree A x = k - 2})
    (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar (x := x) (y := y) fun h0 => hxy (by
      rw [show cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 from h0, Int.cast_zero])
    obtain ⟨hi, hj, hk'⟩ := hx
    simp only [Set.mem_ofPred_eq, EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 hi hj ⊢
    omega
  · exact absurd rfl hxy

/-- Property. The parts of Lee's deformation which keep and which raise the annular grading have
degree `(1, 4, r)` for `r = 0, 2`: in the gradings `(i, j - k, k)` degree `(1, 4, 0)` and
`(1, 2, 2)`. -/
theorem kComponent_phi_mem_annularPiece (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k r : ℤ) (f : EnhancedState A.toPD → R)
    (hf : f ∈ annularPiece R A o i j k) :
    kComponent R phiMulCoeff phiComulCoeff A r f ∈ annularPiece R A o (i + 1) (j + 4) (k + r) := by
  rw [annularPiece, mem_span_basisFun_iff] at hf ⊢
  intro y hy
  refine vecMul_apply_ne_zero (Q := fun y : EnhancedState A.toPD => y ∈
    {x | x.homologicalDegree o = i + 1 ∧ x.quantumDegree o = j + 4 ∧ kDegree A x = k + r})
    (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · obtain ⟨h1, h2⟩ := LeePhiSanity.height_qDegree_of_phi_ne_zero A.toPD (x := x) (y := y)
      fun h0 => hxy (by rw [h0, Int.cast_zero])
    obtain ⟨hi, hj, hk'⟩ := hx
    simp only [Set.mem_ofPred_eq, EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 hi hj ⊢
    omega
  · exact absurd rfl hxy

/-! ### Values -/

/-- The direction of the one loop of `annularCore` and of the small circles. -/
def loopOrientation : (unlink 1).Orientation := unlinkOrientation 1 fun _ => false

/-- The circle around the puncture has homology in the tridegrees `(0, 1, 1)` and `(0, -1, -1)`,
none in `(0, 1, 0)`. -/
theorem skhPiece_core (b : Bool) :
    skhPiece ℤ (annularCore b) loopOrientation 0 1 1 ≠ ⊥ ∧
      skhPiece ℤ (annularCore b) loopOrientation 0 (-1) (-1) ≠ ⊥ ∧
      skhPiece ℤ (annularCore b) loopOrientation 0 1 0 = ⊥ := by
  refine ⟨?_, ?_, skhPiece_eq_bot ℤ _ _ _ _ _ (by revert b; decide)⟩
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (coreGen b false) 1) ?_ ?_ (coreGen b false) ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert b; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      revert b; decide +kernel
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (coreGen b true) 1) ?_ ?_ (coreGen b true) ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert b; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      revert b; decide +kernel

/-- The generator of the circle beside the puncture labelled `v₊`. -/
def smallGen : EnhancedState annularSmall.toPD := BasicSanity.mk _ (fun _ => false) [] []

/-- A circle beside the puncture has homology in the tridegree `(0, 1, 0)`, none in
`(0, 1, 1)`. -/
theorem skhPiece_small :
    skhPiece ℤ annularSmall loopOrientation 0 1 0 ≠ ⊥ ∧
      skhPiece ℤ annularSmall loopOrientation 0 1 1 = ⊥ := by
  refine ⟨skhPiece_ne_bot _ _ _ _ _ (Pi.single smallGen 1) ?_ ?_ smallGen ?_ ?_,
    skhPiece_eq_bot ℤ _ _ _ _ _ (by decide)⟩
  · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
  all_goals
    try simp only [Pi.single_apply]
    decide +kernel

/-- The closed positive braid with two strands and one crossing has homology in the tridegrees
`(0, 3, 2)`, `(0, 1, 0)`, `(0, -1, -2)` and `(1, 3, 0)`: more than the Khovanov homology of the
unknot, which is of rank two. -/
theorem skhPiece_braid :
    skhPiece ℤ annularBraid kinkOrientation 0 3 2 ≠ ⊥ ∧
      skhPiece ℤ annularBraid kinkOrientation 0 1 0 ≠ ⊥ ∧
      skhPiece ℤ annularBraid kinkOrientation 0 (-1) (-2) ≠ ⊥ ∧
      skhPiece ℤ annularBraid kinkOrientation 1 3 0 ≠ ⊥ ∧
      skhPiece ℤ annularBraid kinkOrientation 1 3 2 = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_, skhPiece_eq_bot ℤ _ _ _ _ _ (by decide)⟩
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (braidGen false []) 1) ?_ ?_ (braidGen false [])
      ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel
  · refine skhPiece_ne_bot _ _ _ _ _
      (Pi.single (braidGen false [1]) 1 - Pi.single (braidGen false [2]) 1) ?_ ?_
      (braidGen false [1]) ?_ ?_
    · funext y
      rw [map_sub, Pi.sub_apply, annularDifferential, kComponent_single, kComponent_single]
      revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply, Pi.sub_apply]
      decide +kernel
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (braidGen false [1, 2]) 1) ?_ ?_
      (braidGen false [1, 2]) ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (braidGen true []) 1) ?_ ?_ (braidGen true [])
      ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel

/-- In the tridegree `(1, 1, 0)` of the closed braid every cycle is a boundary, so the class of
`v₋` there is zero. -/
theorem class_braid_boundary (h : annularDifferential ℤ annularBraid
      (Pi.single (braidGen true [1]) 1) = 0) :
    SKh.class ℤ annularBraid ⟨Pi.single (braidGen true [1]) 1, h⟩ = 0 := by
  rw [← (SKh.class ℤ annularBraid).map_zero, class_eq_iff]
  refine ⟨Pi.single (braidGen false [1]) 1, ?_⟩
  funext y
  simp only [ZeroMemClass.coe_zero, sub_zero]
  rw [annularDifferential, kComponent_single, Pi.single_apply]
  revert y
  decide +kernel

/-- Values. On the closed braid `v₊ ⊗ v₊` has tridegree `(0, 3, 2)`, `v₋ ⊗ v₋` has `(0, -1, -2)`
and `v₊` over the 1-smoothing has `(1, 3, 0)`. -/
theorem annularPiece_braid :
    (Pi.single ⟨fun _ => false, fun _ => false⟩ 1 : EnhancedState annularBraid.toPD → ℤ) ∈
        annularPiece ℤ annularBraid kinkOrientation 0 3 2 ∧
      (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState annularBraid.toPD → ℤ) ∈
        annularPiece ℤ annularBraid kinkOrientation 0 (-1) (-2) ∧
      (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState annularBraid.toPD → ℤ) ∈
        annularPiece ℤ annularBraid kinkOrientation 1 3 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact Submodule.subset_span ⟨_, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      Pi.basisFun_apply ℤ _ _⟩

/-- The closed braid with two strands whose one crossing is switched. -/
def annularBraidNegative : AnnularPD :=
  ⟨⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
      PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4))], by decide⟩

/-- Its direction, in which both strands leave at the darts `1` and `2`. -/
def negativeBraidDirection : annularBraidNegative.toPD.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- Values. With a negative crossing both shifts of the orientation count: `v₊ ⊗ v₊` over the
oriented smoothing has tridegree `(0, 1, 2)` and `v₋` over the other has `(-1, -3, 0)`. -/
theorem annularPiece_negativeBraid :
    (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 :
        EnhancedState annularBraidNegative.toPD → ℤ) ∈
        annularPiece ℤ annularBraidNegative negativeBraidDirection 0 1 2 ∧
      (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 :
        EnhancedState annularBraidNegative.toPD → ℤ) ∈
        annularPiece ℤ annularBraidNegative negativeBraidDirection (-1) (-3) 0 := by
  refine ⟨?_, ?_⟩ <;>
    exact Submodule.subset_span ⟨_, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      Pi.basisFun_apply ℤ _ _⟩

/-- Where the one generator of a tridegree is a boundary the homology of that tridegree
vanishes. -/
theorem skhPiece_eq_bot_of_boundary (A : AnnularPD) (o : A.toPD.Orientation) (i j k : ℤ)
    (g : EnhancedState A.toPD)
    (honly : ∀ x : EnhancedState A.toPD,
      x.homologicalDegree o = i ∧ x.quantumDegree o = j ∧ kDegree A x = k → x = g)
    (h0 : annularDifferential ℤ A (Pi.single g 1) = 0)
    (hb : SKh.class ℤ A ⟨Pi.single g 1, h0⟩ = 0) : skhPiece ℤ A o i j k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨z, hz, rfl⟩
  have e : z = z.1 g • (⟨Pi.single g 1, h0⟩ : LinearMap.ker (annularDifferential ℤ A)) := by
    apply Subtype.ext
    funext x
    rcases eq_or_ne x g with rfl | hx
    · simp
    · have hzero : z.1 x = 0 := by
        by_contra hne
        exact hx (honly x ((mem_annularPiece_iff ℤ A o i j k z.1).1 hz x hne))
      simp [hzero, hx]
  rw [e, map_smul, hb, smul_zero]

/-- Value. The closed braid has chains but no homology in the tridegree `(1, 1, 0)`, where the
Khovanov homology of the unknot vanishes as well: the one generator is a boundary. -/
theorem skhPiece_braid_boundary :
    skhPiece ℤ annularBraid kinkOrientation 1 1 0 = ⊥ := by
  have h0 : annularDifferential ℤ annularBraid (Pi.single (braidGen true [1]) 1) = 0 := by
    funext y
    rw [annularDifferential, kComponent_single]
    revert y
    decide +kernel
  exact skhPiece_eq_bot_of_boundary _ _ _ _ _ _ (by decide +kernel) h0 (class_braid_boundary h0)

/-- The circle around the puncture with a kink has the homology of the round one in the tridegrees
`(0, 1, 1)` and `(0, -1, -1)`, as invariance asks. -/
theorem skhPiece_kink :
    skhPiece ℤ annularKink kinkOrientation 0 1 1 ≠ ⊥ ∧
      skhPiece ℤ annularKink kinkOrientation 0 (-1) (-1) ≠ ⊥ := by
  refine ⟨?_, ?_⟩
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (kinkGen false [2]) 1) ?_ ?_ (kinkGen false [2])
      ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel
  · refine skhPiece_ne_bot _ _ _ _ _ (Pi.single (kinkGen false [1, 2]) 1) ?_ ?_
      (kinkGen false [1, 2]) ?_ ?_
    · funext y; rw [annularDifferential, kComponent_single]; revert y; decide +kernel
    all_goals
      try simp only [Pi.single_apply]
      decide +kernel

/-! ### Annular degrees -/

/-- Property. The piece of a tridegree lies in the summand of its annular degree. -/
theorem skhPiece_le_skhWeightPiece (R : Type) [CommRing R] (A : AnnularPD)
    (o : A.toPD.Orientation) (i j k : ℤ) :
    skhPiece R A o i j k ≤ skhWeightPiece R A k :=
  Submodule.map_mono (Submodule.comap_mono
    (Submodule.span_mono (Set.image_mono fun _ hx => hx.2.2)))

/-- Property. The summands of the annular degrees span the homology: the sutured differential
keeps the annular grading. -/
theorem iSup_skhWeightPiece (R : Type) [CommRing R] (A : AnnularPD) :
    (⨆ k, skhWeightPiece R A k) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨z, rfl⟩ := class_surjective R A v
  let P : ℤ → (EnhancedState A.toPD → R) := fun k x => if kDegree A x = k then z.1 x else 0
  have hP : ∀ k, P k ∈ LinearMap.ker (annularDifferential R A) := fun k => by
    rw [LinearMap.mem_ker]
    funext y
    have hz := congrFun (LinearMap.mem_ker.1 z.2) y
    simp only [annularDifferential, kComponent, Matrix.vecMulLinear_apply, Matrix.vecMul,
      dotProduct, Matrix.of_apply, add_zero, P] at hz ⊢
    by_cases hy : kDegree A y = k
    · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hz
      by_cases hx : kDegree A x = k
      · simp [hx]
      · simp [show ¬ kDegree A y = kDegree A x by omega]
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : kDegree A x = k
      · simp [show ¬ kDegree A y = kDegree A x by omega]
      · simp [hx]
  let S : Finset ℤ := Finset.univ.image (kDegree A)
  have hsum : z = ∑ k ∈ S, (⟨P k, hP k⟩ : LinearMap.ker (annularDifferential R A)) := by
    apply Subtype.ext
    funext x
    simp [P, S]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨⟨P k, hP k⟩, ?_, rfl⟩
  show P k ∈ Submodule.span R _
  rw [(Pi.basisFun R (EnhancedState A.toPD)).mem_span_image]
  intro x hx
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr, P] at hx
  by_contra hk
  exact hx (if_neg hk)

/-- Values. The homology of one circle around the puncture lives in the annular degrees `1` and
`-1`, and none of it in the degree `0`. -/
theorem skhWeightPiece_core : ∀ b : Bool,
    skhWeightPiece ℤ (annularCore b) 1 ≠ ⊥ ∧ skhWeightPiece ℤ (annularCore b) (-1) ≠ ⊥ ∧
      skhWeightPiece ℤ (annularCore b) 0 = ⊥ := fun b => by
  obtain ⟨h1, h2, -⟩ := skhPiece_core b
  refine ⟨fun h => h1 (le_bot_iff.1 (h ▸ skhPiece_le_skhWeightPiece ..)),
    fun h => h2 (le_bot_iff.1 (h ▸ skhPiece_le_skhWeightPiece ..)), ?_⟩
  have he : {x : EnhancedState (annularCore b).toPD | kDegree (annularCore b) x = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2
      ((by decide : ∀ (b : Bool) x, kDegree (annularCore b) x ≠ 0) b)
  rw [skhWeightPiece, he, Set.image_empty, Submodule.span_empty, Submodule.submoduleOf,
    Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot]

/-- Values. On one circle around the puncture the class of the state labelled `v₊` is in the
summand of annular degree `1` and not in that of degree `-1`. -/
theorem class_core_mem_skhWeightPiece : ∀ (b : Bool)
    (h : annularDifferential ℤ (annularCore b) (Pi.single (coreGen b false) 1) = 0),
    SKh.class ℤ (annularCore b) ⟨Pi.single (coreGen b false) 1, h⟩ ∈
        skhWeightPiece ℤ (annularCore b) 1 ∧
      SKh.class ℤ (annularCore b) ⟨Pi.single (coreGen b false) 1, h⟩ ∉
        skhWeightPiece ℤ (annularCore b) (-1) := fun b h => by
  have hI : ∀ x y, cubeIncidence mulCoeff comulCoeff (annularCore b).toPD x y = 0 := by
    clear h; revert b; decide +kernel
  have h0 : annularDifferential ℤ (annularCore b) = 0 := by
    refine LinearMap.ext fun v => funext fun y => ?_
    simp [annularDifferential, kComponent, Matrix.vecMul, dotProduct, hI]
  have hk : kDegree (annularCore b) (coreGen b false) = 1 := by clear h hI h0; revert b; decide
  refine ⟨⟨⟨_, h⟩, Submodule.subset_span ⟨coreGen b false, hk, Pi.basisFun_apply ℤ _ _⟩, rfl⟩,
    fun hm => ?_⟩
  have := class_mem_skhWeightPiece ℤ _ h0 (-1) _ hm (coreGen b false) (by simp)
  rw [hk] at this
  exact absurd this (by decide)

/-- Values. On a circle beside the puncture only the annular degree `0` survives. -/
theorem skhWeightPiece_small : skhWeightPiece ℤ annularSmall 0 ≠ ⊥ ∧
    ∀ k : ℤ, k ≠ 0 → skhWeightPiece ℤ annularSmall k = ⊥ := by
  refine ⟨fun h => skhPiece_small.1 (le_bot_iff.1 (h ▸ skhPiece_le_skhWeightPiece ..)),
    fun k hk => ?_⟩
  have he : {x : EnhancedState annularSmall.toPD | kDegree annularSmall x = k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x hx =>
      hk (hx.symm.trans ((by decide : ∀ y, kDegree annularSmall y = 0) x))
  rw [skhWeightPiece, he, Set.image_empty, Submodule.span_empty, Submodule.submoduleOf,
    Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot]

end AnnularHomologySanity

end KhovanovB
