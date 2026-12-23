/-
Tests for the annular grading, its filtration and the sutured annular differential.
-/
import Canon.Khovanov.AnnularComplex
import Canon.Diagram.AnnularCode.Sanity
import Canon.Khovanov.Basic.Sanity
import Canon.Lemmas.Diagram.AnnularWeight
import Canon.Lemmas.FurtherTheory.AnnularApsEdge
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.EdgeSigns
import Canon.Lemmas.Khovanov.PlanarWeightedCube
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange

/-!
# Tests for the annular grading

The grading is computed on circles and on the closures of the braids with two strands and one
crossing; on these the differential has components of degrees `0` and `-2` only, the sutured
differential is the part of degree `0`, and it differs from the Khovanov differential.  In
general the Khovanov differential does not raise the grading, both it and the sutured
differential square to zero, the filtration consists of the chains supported in low grading, the usual signs are a
sign assignment whose differential is the Khovanov differential, and the grading is bounded by
the number of circles.  The sutured differential is the one that Asaeda, Przytycki and Sikora
define by markers and signed circles, and another ordering of the crossings gives a conjugate.
-/

namespace KhovanovB

namespace AnnularComplexSanity

open Diagram Diagram.Example

/-! ### Generators -/

/-- The generator of the crossingless annular circle with the given label. -/
def coreGen (b : Bool) (v : Bool) : EnhancedState (annularCore b).toPD :=
  ⟨fun c => c.elim0, fun _ => v⟩

/-- The generator of the closed positive braid over the smoothing `a` in which the circles through
the listed darts are labelled `v₋`. -/
def braidGen (a : Bool) (xs : List (ZMod 4)) : EnhancedState annularBraid.toPD :=
  BasicSanity.mk annularBraid.toPD (fun _ => a) (xs.map fun i => ((0 : Fin 1), i)) []

/-- The generator of the circle with a kink around the puncture, written in the same way. -/
def kinkGen (a : Bool) (xs : List (ZMod 4)) : EnhancedState annularKink.toPD :=
  BasicSanity.mk annularKink.toPD (fun _ => a) (xs.map fun i => ((0 : Fin 1), i)) []

/-! ### The grading -/

/-- An essential circle labelled `v₊` has grading `1`, labelled `v₋` grading `-1`. -/
theorem kDegree_core :
    ∀ b, kDegree _ (coreGen b false) = 1 ∧ kDegree _ (coreGen b true) = -1 := by
  decide

/-- A circle beside the puncture has grading `0` with either label. -/
theorem kDegree_small : ∀ x : EnhancedState annularSmallCrossed.toPD,
    kDegree annularSmallCrossed x = 0 := by
  decide

/-- On the closed positive braid the braid-like smoothing gives `2`, `0`, `0`, `-2` and the other
smoothing `0`. -/
theorem kDegree_braid :
    kDegree annularBraid (braidGen false []) = 2 ∧
      kDegree annularBraid (braidGen false [1]) = 0 ∧
      kDegree annularBraid (braidGen false [2]) = 0 ∧
      kDegree annularBraid (braidGen false [1, 2]) = -2 ∧
      kDegree annularBraid (braidGen true []) = 0 ∧
      kDegree annularBraid (braidGen true [1]) = 0 := by
  decide

/-- Property. The grading is at most the number of circles in absolute value. -/
theorem abs_kDegree_le (A : AnnularPD) (x : EnhancedState A.toPD) :
    |kDegree A x| ≤ Fintype.card (A.toPD.Circle x.state) := by
  have h1 := Finset.card_le_univ
    (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false)
  have h2 := Finset.card_le_univ
    (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = true)
  unfold kDegree
  rw [abs_le]
  constructor <;> omega

/-- Property. Exchanging the labels on all circles changes the sign of the grading. -/
theorem kDegree_flip (A : AnnularPD) (x : EnhancedState A.toPD) :
    kDegree A ⟨x.state, fun C => !x.label C⟩ = -kDegree A x := by
  unfold kDegree
  simp only [Bool.not_eq_false', Bool.not_eq_true']
  ring

/-- Property. If the path from `X` to `O` misses the diagram, as it can for a diagram in a disc,
every generator has grading `0`. -/
theorem kDegree_eq_zero_of_gamma_nil (A : AnnularPD) (h : A.gamma = [])
    (x : EnhancedState A.toPD) : kDegree A x = 0 := by
  have : IsEmpty (Fin A.gamma.length) := by
    rw [h]
    exact Fin.isEmpty
  have he : ∀ C, ¬ A.IsEssential x.state C := fun C => by
    simp [AnnularPD.IsEssential]
  simp [kDegree, he]

/-! ### The filtration -/

/-- Property. A chain lies in the `p`-th term exactly when it vanishes at all generators of
grading above `p`. -/
theorem mem_annularFiltration_iff (R : Type) [CommRing R] (A : AnnularPD) (p : ℤ)
    (f : EnhancedState A.toPD → R) :
    f ∈ annularFiltration R A p ↔ ∀ x, p < kDegree A x → f x = 0 := by
  rw [annularFiltration, (Pi.basisFun R (EnhancedState A.toPD)).mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
    Set.mem_ofPred_eq]
  refine forall_congr' fun x => ?_
  rw [← not_le]
  exact not_imp_comm

/-- The terms of the filtration increase. -/
theorem annularFiltration_mono (R : Type) [CommRing R] (A : AnnularPD) :
    Monotone (annularFiltration R A) := by
  intro p q hpq f hf
  rw [mem_annularFiltration_iff] at hf ⊢
  exact fun x hx => hf x (lt_of_le_of_lt hpq hx)

/-- On the closed braid the filtration is zero below `-2`, everything from `2` on, and neither in
between: the generator of grading `2` is not in the term `1`, that of grading `-2` is in the
term `-2`. -/
theorem annularFiltration_braid :
    annularFiltration ℤ annularBraid (-3) = ⊥ ∧ annularFiltration ℤ annularBraid 2 = ⊤ ∧
      Pi.single (braidGen false []) 1 ∉ annularFiltration ℤ annularBraid 1 ∧
      Pi.single (braidGen false [1, 2]) 1 ∈ annularFiltration ℤ annularBraid (-2) := by
  have hb : ∀ x : EnhancedState annularBraid.toPD,
      -2 ≤ kDegree annularBraid x ∧ kDegree annularBraid x ≤ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro f hf
    funext x
    exact (mem_annularFiltration_iff ℤ _ _ f).1 hf x (by have := (hb x).1; omega)
  · rw [Submodule.eq_top_iff']
    intro f
    rw [mem_annularFiltration_iff]
    intro x hx
    have := (hb x).2
    omega
  · rw [mem_annularFiltration_iff]
    intro h
    have := h (braidGen false []) (by rw [kDegree_braid.1]; norm_num)
    rw [Pi.single_eq_same] at this
    exact one_ne_zero this
  · rw [mem_annularFiltration_iff]
    intro x hx
    refine Pi.single_eq_of_ne ?_ 1
    rintro rfl
    rw [kDegree_braid.2.2.2.1] at hx
    omega

/-- The code of one circle without crossings. -/
def circleCode : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩

/-- One circle around the puncture. -/
def essentialCircle : AnnularPD := ⟨circleCode, [Sum.inr ((0 : Fin 1), true)], by decide⟩

/-- One circle beside the puncture. -/
def trivialCircle : AnnularPD := ⟨circleCode, [], by decide⟩

/-- The generator of one circle labelled `v₋` if `v` is `true` and `v₊` if `v` is `false`. -/
def circleGen (v : Bool) : EnhancedState circleCode := ⟨fun c => c.elim0, fun _ => v⟩

/-- Values. On one circle around the puncture `v₋` enters the filtration with the term `-1` and
`v₊` with the term `1`; on a circle beside the puncture both labels enter with the term `0`. -/
theorem annularFiltration_circle :
    (Pi.single (circleGen true) 1 ∉ annularFiltration ℤ essentialCircle (-2) ∧
      Pi.single (circleGen true) 1 ∈ annularFiltration ℤ essentialCircle (-1) ∧
      Pi.single (circleGen false) 1 ∉ annularFiltration ℤ essentialCircle 0 ∧
      Pi.single (circleGen false) 1 ∈ annularFiltration ℤ essentialCircle 1) ∧
    ∀ v, Pi.single (circleGen v) 1 ∉ annularFiltration ℤ trivialCircle (-1) ∧
      Pi.single (circleGen v) 1 ∈ annularFiltration ℤ trivialCircle 0 := by
  have key : ∀ (A : AnnularPD) (x : EnhancedState A.toPD) (p : ℤ),
      Pi.single x 1 ∈ annularFiltration ℤ A p ↔ kDegree A x ≤ p := fun A x p => by
    rw [mem_annularFiltration_iff]
    refine ⟨fun h => not_lt.1 fun hx => ?_, fun h y hy => Pi.single_eq_of_ne ?_ 1⟩
    · have := h x hx
      rw [Pi.single_eq_same] at this
      exact one_ne_zero this
    · rintro rfl
      exact hy.not_ge h
  have he : kDegree essentialCircle (circleGen true) = -1 ∧
      kDegree essentialCircle (circleGen false) = 1 := by decide
  have ht : ∀ v, kDegree trivialCircle (circleGen v) = 0 := by decide
  refine ⟨⟨fun h => ?_, (key essentialCircle _ _).2 he.1.le, fun h => ?_,
    (key essentialCircle _ _).2 he.2.le⟩, fun v => ⟨fun h => ?_,
    (key trivialCircle _ _).2 (ht v).le⟩⟩
  · exact absurd (he.1.ge.trans ((key essentialCircle _ _).1 h)) (by decide)
  · exact absurd (he.2.ge.trans ((key essentialCircle _ _).1 h)) (by decide)
  · exact absurd ((ht v).ge.trans ((key trivialCircle _ _).1 h)) (by decide)

/-! ### Signs -/

/-- The usual signs form a sign assignment. -/
theorem isSignAssignment_edgeSign_kink_hopf :
    IsSignAssignment kink edgeSign ∧ IsSignAssignment hopf edgeSign := by
  unfold IsSignAssignment
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- The constant signs are not a sign assignment of a diagram with two crossings: they make the
squares commute. -/
theorem not_isSignAssignment_one : ¬ IsSignAssignment hopf fun _ _ => 1 := by
  intro h
  have := h.2 (fun _ => false) (0 : Fin 2) (1 : Fin 2) (Fin.ne_of_val_ne Nat.zero_ne_one) rfl rfl
  norm_num at this

/-- Property. With the usual signs the signed differential is the Khovanov differential. -/
theorem signedDifferential_edgeSign (R : Type) [CommRing R] (D : PD) :
    signedDifferential R D edgeSign = differential R D :=
  rfl

/-- Property. The signed differential is linear in the signs. -/
theorem signedDifferential_neg (R : Type) [CommRing R] (D : PD)
    (σ : D.State → D.Crossing → ℤ) (f : EnhancedState D → R) :
    signedDifferential R D (fun s c => -σ s c) f = -signedDifferential R D σ f := by
  funext y
  simp only [signedDifferential, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.of_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Int.cast_neg, mul_neg]

/-- Property. The signed differentials of all sign assignments are conjugate to the Khovanov
differential by signs of the states. -/
theorem exists_signedDifferential_eq_conj (R : Type) [CommRing R] (D : PD)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ f : EnhancedState D → R,
      signedDifferential R D σ f =
        fun y => (η y.state : R) * differential R D (fun x => (η x.state : R) * f x) y :=
  exists_edgeSum_eq σ (fun s c => by rcases hσ.1 s c with h | h <;> rw [h] <;> norm_num) hσ.2

/-- With the opposite signs the differential of a diagram with one crossing changes its sign. -/
theorem signedDifferential_negOne : ∀ x y,
    signedDifferential ℤ kink (fun _ _ => -1) (Pi.single x 1) y = -incidence kink x y := by
  decide +kernel

/-! ### The homogeneous components -/

/-- The image of a generator under a component: the matrix entry between generators whose
gradings differ by the degree. -/
theorem kComponent_single (R : Type) [CommRing R] (m Δ : Bool → Bool → Bool → ℤ) (A : AnnularPD)
    (r : ℤ) (x y : EnhancedState A.toPD) :
    kComponent R m Δ A r (Pi.single x 1) y =
      if kDegree A y = kDegree A x + r then (cubeIncidence m Δ A.toPD x y : R) else 0 := by
  simp only [kComponent, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The image of a generator under the Khovanov differential. -/
theorem differential_single (R : Type) [CommRing R] (D : PD) (x y : EnhancedState D) :
    differential R D (Pi.single x 1) y = (incidence D x y : R) := by
  simp only [differential, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- On the closed braids and on the kink around the puncture the Khovanov differential has
components of degrees `0` and `-2` only. -/
theorem incidence_degree :
    (∀ x y, incidence annularBraid.toPD x y ≠ 0 →
        kDegree annularBraid y = kDegree annularBraid x ∨
          kDegree annularBraid y = kDegree annularBraid x - 2) ∧
      (∀ x y, incidence annularBraidNeg.toPD x y ≠ 0 →
        kDegree annularBraidNeg y = kDegree annularBraidNeg x ∨
          kDegree annularBraidNeg y = kDegree annularBraidNeg x - 2) ∧
      ∀ x y, incidence annularKink.toPD x y ≠ 0 →
        kDegree annularKink y = kDegree annularKink x ∨
          kDegree annularKink y = kDegree annularKink x - 2 := by
  decide

/-- The sutured differential of the closed positive braid sends `v₊ ⊗ v₊` to zero, unlike the
Khovanov differential, and both mixed generators to `v₋`. -/
theorem annularDifferential_braid :
    annularDifferential ℤ annularBraid (Pi.single (braidGen false []) 1) = 0 ∧
      differential ℤ annularBraid.toPD (Pi.single (braidGen false []) 1) (braidGen true []) = 1 ∧
      annularDifferential ℤ annularBraid (Pi.single (braidGen false [1]) 1) (braidGen true [1]) =
        1 ∧
      annularDifferential ℤ annularBraid (Pi.single (braidGen false [2]) 1) (braidGen true [1]) =
        1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext y
    rw [annularDifferential, kComponent_single]
    revert y
    decide
  · rw [differential_single]
    decide
  all_goals
    rw [annularDifferential, kComponent_single]
    decide

/-- On the closed braid the sutured differential consists of the entries of the Khovanov
differential between generators of equal grading. -/
theorem annularDifferential_braid_entries : ∀ x y,
    annularDifferential ℤ annularBraid (Pi.single x 1) y =
      if kDegree annularBraid y = kDegree annularBraid x then incidence annularBraid.toPD x y
      else 0 := by
  decide +kernel

/-- Property. A component of degree `r` sends a generator of grading `p` to a combination of
generators of grading `p + r`. -/
theorem kComponent_degree (R : Type) [CommRing R] (m Δ : Bool → Bool → Bool → ℤ) (A : AnnularPD)
    (r : ℤ) (x y : EnhancedState A.toPD) (h : kDegree A y ≠ kDegree A x + r) :
    kComponent R m Δ A r (Pi.single x 1) y = 0 := by
  rw [kComponent_single, if_neg h]

/-- Where the Khovanov differential does not raise the grading, the sutured differential is the
differential of the associated graded complex: modulo the generators of lower grading the two
agree on a generator. -/
theorem differential_sub_annularDifferential (A : AnnularPD) (x : EnhancedState A.toPD)
    (h : ∀ y, incidence A.toPD x y ≠ 0 → kDegree A y ≤ kDegree A x) :
    differential ℤ A.toPD (Pi.single x 1) - annularDifferential ℤ A (Pi.single x 1) ∈
      annularFiltration ℤ A (kDegree A x - 1) := by
  rw [mem_annularFiltration_iff]
  intro y hy
  rw [Pi.sub_apply, annularDifferential, kComponent_single]
  have hd : differential ℤ A.toPD (Pi.single x 1) y = incidence A.toPD x y := by
    rw [differential_single, Int.cast_id]
  rw [hd]
  by_cases h0 : incidence A.toPD x y = 0
  · have h0' : cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 := h0
    simp [h0, h0']
  · have := h y h0
    rw [if_pos (by omega)]
    show incidence A.toPD x y - incidence A.toPD x y = 0
    ring

/-- Link. The signed differential is the differential of the rank two cube at `h = t = 0`. -/
theorem signedDifferential_eq_rankTwoIncidence (R : Type) [CommRing R] (D : PD)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    signedDifferential R D σ =
      Matrix.vecMulLinear (Matrix.of fun x y => rankTwoIncidence (0 : R) 0 D σ hσ x y) := by
  unfold signedDifferential
  congr 1
  ext x y
  simp only [Matrix.of_apply, rankTwoIncidence, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [rankTwoEdgeCoeff, edgeIncidence]
  simp only [apply_ite (Int.cast : ℤ → R), Int.cast_zero, (RankTwo.table_zero_zero _ _ _).1,
    (RankTwo.table_zero_zero _ _ _).2]
  rfl

/-! ### Complexes -/

open CircleWeight HomogeneousPart Matrix

/-- The annular grading is the annular degree of the cube weighted by the meetings with the
path. -/
theorem kDegree_eq_annularDeg (A : AnnularPD) (x : EnhancedState A.toPD) :
    annularDeg A.toPD.circleOf A.arcSign (EnhancedState.equivSigma A.toPD x) = kDegree A x := by
  unfold annularDeg kDegree
  show ∑ C : A.toPD.Circle x.state, _ = _
  simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  show |circleWeight (A.toPD.circleOf x.state) A.arcSign C| * labelSign (x.label C) = _
  rw [A.abs_circleWeight_arcSign]
  by_cases hC : A.IsEssential x.state C <;> cases hb : x.label C <;> simp [hC, labelSign]

/-- Property of the source. An entry of the Khovanov differential keeps the annular grading or
lowers it by two. -/
theorem kDegree_eq_or_of_incidence (A : AnnularPD) (x y : EnhancedState A.toPD)
    (h : incidence A.toPD x y ≠ 0) :
    kDegree A y = kDegree A x ∨ kDegree A y = kDegree A x - 2 := by
  have h' : cubeIncidence mulCoeff comulCoeff A.toPD x y ≠ 0 := h
  rw [cubeIncidence_mul_eq] at h'
  by_cases hq : y.qDegree = x.qDegree
  · rw [if_pos hq] at h'
    have hd := (isLeeCube_planar A.toPD A.arcSign
      fun s C => A.abs_circleWeight_arcSign_le_one s C).degree_mem _ _ h'
    simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, kDegree_eq_annularDeg, ← qDegree_eq_cube] at hd
    omega
  · exact absurd (if_neg hq) h'

/-- Property. The Khovanov differential does not raise the annular grading. -/
theorem kDegree_le_of_incidence (A : AnnularPD) (x y : EnhancedState A.toPD)
    (h : incidence A.toPD x y ≠ 0) : kDegree A y ≤ kDegree A x := by
  rcases kDegree_eq_or_of_incidence A x y h with h | h <;> omega

/-- Property. The filtration is one by subcomplexes. -/
theorem differential_mem_annularFiltration (R : Type) [CommRing R] (A : AnnularPD) (p : ℤ)
    (f : EnhancedState A.toPD → R) (hf : f ∈ annularFiltration R A p) :
    differential R A.toPD f ∈ annularFiltration R A p := by
  rw [mem_annularFiltration_iff] at hf ⊢
  intro y hy
  by_contra hne
  obtain ⟨x, hxy, hx⟩ : ∃ x, (incidence A.toPD x y : R) ≠ 0 ∧ f x ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne ?_
    show Matrix.vecMul f (Matrix.of fun x y => (incidence A.toPD x y : R)) y = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h0 : (incidence A.toPD x y : R) = 0
    · simp [Matrix.of_apply, h0]
    · simp [hall x h0]
  have h1 := kDegree_le_of_incidence A x y fun h0 => hxy (by rw [h0, Int.cast_zero])
  have h2 : ¬ p < kDegree A x := fun h => hx (hf x h)
  omega

/-- Property. The sutured differential squares to zero. -/
theorem annularDifferential_sq (R : Type) [CommRing R] (A : AnnularPD) :
    annularDifferential R A * annularDifferential R A = 0 := by
  have e : annularDifferential R A =
      chainHom R A.toPD
        (part (biDeg A.toPD.circleOf A.arcSign) (0, 0) (planarLeeCube A.toPD))ᵀ := by
    rw [chainHom_transpose]
    refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
    simp only [Matrix.of_apply, part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      add_zero, kDegree_eq_annularDeg, ← qDegree_eq_cube, cubeIncidence_mul_eq]
    by_cases hk : kDegree A y = kDegree A x <;> by_cases hq : y.qDegree = x.qDegree <;>
      simp [hk, hq]
  rw [e]
  exact ((isLeeCube_planar A.toPD A.arcSign
    fun s C => A.abs_circleWeight_arcSign_le_one s C).currentRelations.map (chainHom R A.toPD)).d₀_d₀

/-- Property of the source. The Khovanov differential is the sum of the sutured differential and
the part `∂₋` of degree `-2`, and the two form a bicomplex: `∂₋` squares to zero and
anticommutes with `∂₀`. -/
theorem annularDifferential_bicomplex (R : Type) [CommRing R] (A : AnnularPD) :
    differential R A.toPD =
        annularDifferential R A + kComponent R mulCoeff comulCoeff A (-2) ∧
      kComponent R mulCoeff comulCoeff A (-2) * kComponent R mulCoeff comulCoeff A (-2) = 0 ∧
      annularDifferential R A * kComponent R mulCoeff comulCoeff A (-2) +
        kComponent R mulCoeff comulCoeff A (-2) * annularDifferential R A = 0 := by
  have e : ∀ r, kComponent R mulCoeff comulCoeff A r =
      chainHom R A.toPD
        (part (biDeg A.toPD.circleOf A.arcSign) (0, r) (planarLeeCube A.toPD))ᵀ := fun r => by
    rw [chainHom_transpose]
    refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
    simp only [Matrix.of_apply, part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      add_zero, kDegree_eq_annularDeg, ← qDegree_eq_cube, cubeIncidence_mul_eq]
    by_cases hk : kDegree A y = kDegree A x + r <;> by_cases hq : y.qDegree = x.qDegree <;>
      simp [hk, hq]
  have hrel := (isLeeCube_planar A.toPD A.arcSign
    fun s C => A.abs_circleWeight_arcSign_le_one s C).currentRelations.map (chainHom R A.toPD)
  refine ⟨LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_), ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.add_apply, Pi.add_apply,
      annularDifferential, differential_single, kComponent_single]
    by_cases h0 : incidence A.toPD x y = 0
    · have h0' : cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 := h0
      simp [h0, h0']
    · rcases kDegree_eq_or_of_incidence A x y h0 with h | h
      · rw [if_pos (by omega), if_neg (by omega), add_zero]
        rfl
      · rw [if_neg (by omega), if_pos (by omega), zero_add]
        rfl
  · rw [e]
    exact hrel.dMinus_dMinus
  · rw [annularDifferential, e, e]
    exact hrel.d₀_dMinus

/-- Property. With a sign assignment the signed differential squares to zero. -/
theorem signedDifferential_sq (R : Type) [CommRing R] (D : PD) (hD : D.IsPlanar)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (f : EnhancedState D → R) :
    signedDifferential R D σ (signedDifferential R D σ f) = 0 :=
  edgeSum_edgeSum hD σ
    (fun s c => by rcases hσ.1 s c with h | h <;> rw [h] <;> norm_num) hσ.2 f

/-! ### Values with signs -/

/-- The generator of the closed negative braid over the smoothing `a`, written in the same way
as `braidGen`. -/
def braidNegGen (a : Bool) (xs : List (ZMod 4)) : EnhancedState annularBraidNeg.toPD :=
  BasicSanity.mk annularBraidNeg.toPD (fun _ => a) (xs.map fun i => ((0 : Fin 1), i)) []

/-- Values of the source: a merge sends `v₊ ⊗ v₊` to `v₊`, the mixed generators to `v₋` and
`v₋ ⊗ v₋` to zero. -/
theorem signedDifferential_merge :
    ∀ y, signedDifferential ℤ annularBraid.toPD edgeSign (Pi.single (braidGen false []) 1) y =
          (if y = braidGen true [] then 1 else 0) ∧
        signedDifferential ℤ annularBraid.toPD edgeSign (Pi.single (braidGen false [1]) 1) y =
          (if y = braidGen true [1] then 1 else 0) ∧
        signedDifferential ℤ annularBraid.toPD edgeSign (Pi.single (braidGen false [2]) 1) y =
          (if y = braidGen true [1] then 1 else 0) ∧
        signedDifferential ℤ annularBraid.toPD edgeSign (Pi.single (braidGen false [1, 2]) 1) y =
          0 := by
  intro y
  simp only [signedDifferential_edgeSign, differential_single, Int.cast_id]
  revert y
  decide +kernel

/-- Values of the source: a split sends `v₊` to `v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋` to `v₋ ⊗ v₋`; the
sutured differential keeps both images of `v₊`, two essential circles of opposite labels, and
kills `v₋`, whose image has lower grading. -/
theorem signedDifferential_split :
    ∀ y, signedDifferential ℤ annularBraidNeg.toPD edgeSign
            (Pi.single (braidNegGen false []) 1) y =
          (if y = braidNegGen true [0] ∨ y = braidNegGen true [2] then 1 else 0) ∧
        signedDifferential ℤ annularBraidNeg.toPD edgeSign
            (Pi.single (braidNegGen false [0]) 1) y =
          (if y = braidNegGen true [0, 2] then 1 else 0) ∧
        annularDifferential ℤ annularBraidNeg (Pi.single (braidNegGen false []) 1) y =
          (if y = braidNegGen true [0] ∨ y = braidNegGen true [2] then 1 else 0) ∧
        annularDifferential ℤ annularBraidNeg (Pi.single (braidNegGen false [0]) 1) y = 0 := by
  intro y
  simp only [signedDifferential_edgeSign, differential_single, Int.cast_id, annularDifferential,
    kComponent_single]
  revert y
  decide +kernel

/-- On an edge that follows another one in the cube the sutured differential carries the sign
`-1`. -/
theorem annularDifferential_trefoil_neg :
    ∃ x y, annularDifferential ℤ annularTrefoil (Pi.single x 1) y = -1 := by
  simp only [annularDifferential, kComponent_single, Int.cast_id]
  decide +kernel

/-! ### The differential by markers and signed circles

Asaeda, Przytycki and Sikora define the differential without the maps `m` and `Δ`, from markers
(`false` is `+`), signs of circles (`true`, that is `v₋`, is `+`) and an ordering of the
crossings. -/

/-- The number `I` of a state: its positive markers less its negative ones. -/
def markerSum (A : AnnularPD) (S : EnhancedState A.toPD) : ℤ :=
  ((Finset.univ.filter fun v => S.state v = false).card : ℤ) -
    ((Finset.univ.filter fun v => S.state v = true).card : ℤ)

/-- The number `τ` of a state: its positive trivial circles less its negative ones. -/
def trivialSum (A : AnnularPD) (S : EnhancedState A.toPD) : ℤ :=
  ((Finset.univ.filter fun C => ¬ A.IsEssential S.state C ∧ S.label C = true).card : ℤ) -
    ((Finset.univ.filter fun C => ¬ A.IsEssential S.state C ∧ S.label C = false).card : ℤ)

/-- The grading `J = I + 2τ`. -/
def apsJ (A : AnnularPD) (S : EnhancedState A.toPD) : ℤ :=
  markerSum A S + 2 * trivialSum A S

/-- The grading `Ψ`, the signed count of the essential circles: in the annulus they are all
homotopic to the core. -/
def apsPsi (A : AnnularPD) (S : EnhancedState A.toPD) : ℤ :=
  ((Finset.univ.filter fun C => A.IsEssential S.state C ∧ S.label C = true).card : ℤ) -
    ((Finset.univ.filter fun C => A.IsEssential S.state C ∧ S.label C = false).card : ℤ)

/-- The conditions (a)–(d) for the incidence number of `S` and `S'` at `v` to be `1`: the marker
at `v` turns from `+` to `-`, the other markers stay, a circle that is the same set of arcs in
both states keeps its sign, and `J` and `Ψ` are kept. -/
def IsApsIncident (A : AnnularPD) (v : A.toPD.Crossing) (S S' : EnhancedState A.toPD) : Prop :=
  (S.state v = false ∧ S'.state v = true) ∧ (∀ k, k ≠ v → S'.state k = S.state k) ∧
    (∀ z : A.toPD.Edge, (∀ z', A.toPD.circleOf S.state z' = A.toPD.circleOf S.state z ↔
        A.toPD.circleOf S'.state z' = A.toPD.circleOf S'.state z) →
      S'.label (A.toPD.circleOf S'.state z) = S.label (A.toPD.circleOf S.state z)) ∧
    apsJ A S' = apsJ A S ∧ apsPsi A S' = apsPsi A S

open Classical in
/-- The coefficient of `S'` in `d S` for the ordering `π` of the crossings: the incidence numbers
with the signs `(-1) ^ t(S, v)`, `t(S, v)` counting the negative markers at bigger crossings. -/
noncomputable def apsEntry (A : AnnularPD) (π : Equiv.Perm A.toPD.Crossing)
    (S S' : EnhancedState A.toPD) : ℤ :=
  ∑ v, if IsApsIncident A v S S' then
    (-1) ^ (Finset.univ.filter fun k => π v < π k ∧ S.state k = true).card else 0

/-- The two gradings in the terms of the degree and the annular grading: `Ψ = -k` and
`J = n - 2 (q - k)` for `n` crossings. -/
theorem apsJ_apsPsi (A : AnnularPD) (S : EnhancedState A.toPD) :
    apsJ A S = A.toPD.numCrossings - 2 * (S.qDegree - kDegree A S) ∧
      apsPsi A S = -kDegree A S := by
  have h : ∀ b, (Finset.univ.filter fun C => S.label C = b).card =
      (Finset.univ.filter fun C => A.IsEssential S.state C ∧ S.label C = b).card +
        (Finset.univ.filter fun C => ¬ A.IsEssential S.state C ∧ S.label C = b).card := fun b => by
    rw [← Finset.card_filter_add_card_filter_not (fun C => A.IsEssential S.state C),
      Finset.filter_filter, Finset.filter_filter]
    simp only [and_comm]
  have hn : (Finset.univ.filter fun v => S.state v = false).card +
      (Finset.univ.filter fun v => S.state v = true).card = A.toPD.numCrossings := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun v => S.state v = false
    simpa using this
  constructor
  · unfold apsJ markerSum trivialSum kDegree EnhancedState.qDegree EnhancedState.height
    rw [h true, h false]
    omega
  · unfold apsPsi kDegree
    ring

/-- At a crossing the incidence number is `1` exactly where the edge map of the cube has a
non-zero entry that keeps the annular grading. -/
theorem isApsIncident_iff (A : AnnularPD) (v : A.toPD.Crossing) (x y : EnhancedState A.toPD) :
    IsApsIncident A v x y ↔
      kDegree A y = kDegree A x ∧ edgeIncidence mulCoeff comulCoeff A.toPD v x y = 1 := by
  have hab : ((x.state v = false ∧ y.state v = true) ∧ ∀ k, k ≠ v → y.state k = x.state k) ↔
      x.state v = false ∧ y.state = Function.update x.state v true := by
    rw [Function.eq_update_iff, and_assoc]
  rw [FurtherTheory.edgeIncidence_eq_ite A.toPD.isPlanar, ite_eq_left_iff, IsApsIncident,
    ← and_assoc, hab, (apsJ_apsPsi A x).1, (apsJ_apsPsi A x).2, (apsJ_apsPsi A y).1,
    (apsJ_apsPsi A y).2]
  simp only [zero_ne_one, imp_false, not_not]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, h1, h2, by omega⟩
  · rintro ⟨h4, h1, h2, h3⟩
    exact ⟨h1, h2, by omega, by omega⟩

/-- Every signed sum of the incidence numbers is the part of the edge maps with these signs that
keeps the annular grading. -/
theorem apsEntry_eq_sum (A : AnnularPD) (π : Equiv.Perm A.toPD.Crossing)
    (x y : EnhancedState A.toPD) :
    apsEntry A π x y = if kDegree A y = kDegree A x then
      ∑ v, (-1) ^ (Finset.univ.filter fun k => π v < π k ∧ x.state k = true).card *
        edgeIncidence mulCoeff comulCoeff A.toPD v x y else 0 := by
  unfold apsEntry
  simp only [isApsIncident_iff]
  by_cases hk : kDegree A y = kDegree A x
  · simp only [eq_true hk, true_and, if_true]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [FurtherTheory.edgeIncidence_eq_ite A.toPD.isPlanar]
    split_ifs <;> simp_all
  · simp [hk]

/-- The source's notion. The sutured differential is `d S = ∑ (-1) ^ t(S, v) d_v S` for the
ordering of the crossings against their listing. -/
theorem annularDifferential_eq_apsEntry (R : Type) [CommRing R] (A : AnnularPD)
    (x y : EnhancedState A.toPD) :
    annularDifferential R A (Pi.single x 1) y = (apsEntry A Fin.revPerm x y : R) := by
  rw [annularDifferential, kComponent_single, apsEntry_eq_sum, add_zero]
  unfold cubeIncidence edgeSign
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, apply_ite (Int.cast : ℤ → R), Int.cast_zero]

/-- The ordering is harmless: for every ordering of the crossings the differential so defined is
the sutured differential conjugated by signs of the states. -/
theorem exists_apsEntry_eq_conj (R : Type) [CommRing R] (A : AnnularPD)
    (π : Equiv.Perm A.toPD.Crossing) :
    ∃ η : A.toPD.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ x y,
      (apsEntry A π x y : R) =
        η x.state * annularDifferential R A (Pi.single x 1) y * η y.state := by
  obtain ⟨η, hη, hg⟩ := FurtherTheory.exists_gauge_orderSign π
  refine ⟨η, hη, fun x y => ?_⟩
  have hterm : ∀ v, (-1 : ℤ) ^ (Finset.univ.filter fun k => π v < π k ∧ x.state k = true).card *
      edgeIncidence mulCoeff comulCoeff A.toPD v x y =
      η x.state * (edgeSign x.state v * edgeIncidence mulCoeff comulCoeff A.toPD v x y) *
        η y.state := fun v => by
    by_cases h0 : edgeIncidence mulCoeff comulCoeff A.toPD v x y = 0
    · simp [h0]
    · obtain ⟨hv, hy⟩ : x.state v = false ∧ y.state = Function.update x.state v true := by
        by_contra hno
        exact h0 (if_neg fun h => hno ⟨h.1, h.2.1⟩)
      rw [hg x.state v hv, ← hy]
      unfold CubeCommutes.edgeSign edgeSign
      ring
  rw [apsEntry_eq_sum, annularDifferential, kComponent_single, add_zero, cubeIncidence]
  simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  split_ifs <;> simp

/-- Property of the source. In the gradings `(i, j', k)`, with `j' = j - k`, the sutured
differential has degree `(1, 0, 0)` and the part `∂₋` has degree `(1, 2, -2)`. -/
theorem annularDifferential_degree (A : AnnularPD) (x y : EnhancedState A.toPD) :
    (annularDifferential ℤ A (Pi.single x 1) y ≠ 0 →
        y.height = x.height + 1 ∧ y.qDegree - kDegree A y = x.qDegree - kDegree A x ∧
          kDegree A y = kDegree A x) ∧
      (kComponent ℤ mulCoeff comulCoeff A (-2) (Pi.single x 1) y ≠ 0 →
        y.height = x.height + 1 ∧ y.qDegree - kDegree A y = x.qDegree - kDegree A x + 2 ∧
          kDegree A y = kDegree A x - 2) := by
  simp only [annularDifferential, kComponent_single]
  constructor <;> intro h <;> rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at h <;>
    obtain ⟨hk, h⟩ := h <;>
    obtain ⟨hh, hq⟩ := incidence_ne_zero A.toPD.isPlanar (fun h0 => h (by
      rw [Int.cast_id]
      exact h0) : incidence A.toPD x y ≠ 0) <;>
    exact ⟨hh, by omega, by omega⟩

/-- The involution that exchanges the labels on the essential circles and keeps those on the
trivial ones, as exchanging `X` and `O` does. -/
def flipEssential (A : AnnularPD) (x : EnhancedState A.toPD) : EnhancedState A.toPD :=
  ⟨x.state, fun C => if A.IsEssential x.state C then !x.label C else x.label C⟩

/-- Property of the source. The sutured differential is symmetric in the two labels of the
essential circles: exchanging them changes no coefficient, while it turns `k` into `-k`. -/
theorem annularDifferential_flipEssential (R : Type) [CommRing R] (A : AnnularPD)
    (x y : EnhancedState A.toPD) :
    annularDifferential R A (Pi.single (flipEssential A x) 1) (flipEssential A y) =
        annularDifferential R A (Pi.single x 1) y ∧
      kDegree A (flipEssential A x) = -kDegree A x := by
  have hJ : ∀ S : EnhancedState A.toPD, apsJ A (flipEssential A S) = apsJ A S ∧
      apsPsi A (flipEssential A S) = -apsPsi A S := fun S => by
    let g : A.toPD.Circle S.state → Bool := fun C =>
      if A.IsEssential S.state C then !S.label C else S.label C
    have h1 : ∀ b, (Finset.univ.filter fun C : A.toPD.Circle S.state =>
        ¬ A.IsEssential S.state C ∧ g C = b) =
        Finset.univ.filter fun C => ¬ A.IsEssential S.state C ∧ S.label C = b := fun b =>
      Finset.filter_congr fun C _ => and_congr_right fun hC => by simp [g, hC]
    have h2 : ∀ b, (Finset.univ.filter fun C : A.toPD.Circle S.state =>
        A.IsEssential S.state C ∧ g C = b) =
        Finset.univ.filter fun C => A.IsEssential S.state C ∧ S.label C = !b := fun b =>
      Finset.filter_congr fun C _ => and_congr_right fun hC => by
        cases hb : S.label C <;> cases b <;> simp [g, hC, hb]
    constructor
    · show markerSum A S + 2 * (((Finset.univ.filter fun C : A.toPD.Circle S.state =>
          ¬ A.IsEssential S.state C ∧ g C = true).card : ℤ) -
        ((Finset.univ.filter fun C : A.toPD.Circle S.state =>
          ¬ A.IsEssential S.state C ∧ g C = false).card : ℤ)) = _
      rw [h1, h1]
      rfl
    · show ((Finset.univ.filter fun C : A.toPD.Circle S.state =>
          A.IsEssential S.state C ∧ g C = true).card : ℤ) -
        ((Finset.univ.filter fun C : A.toPD.Circle S.state =>
          A.IsEssential S.state C ∧ g C = false).card : ℤ) = _
      rw [h2, h2, apsPsi, Bool.not_true, Bool.not_false]
      ring
  constructor
  · have hess : ∀ z : A.toPD.Edge,
        (∀ z', A.toPD.circleOf x.state z' = A.toPD.circleOf x.state z ↔
          A.toPD.circleOf y.state z' = A.toPD.circleOf y.state z) →
        (A.IsEssential x.state (A.toPD.circleOf x.state z) ↔
          A.IsEssential y.state (A.toPD.circleOf y.state z)) := fun z hz => by
      unfold AnnularPD.IsEssential AnnularPD.meetingCircle
      simp only [hz]
    have hinc : ∀ v, IsApsIncident A v (flipEssential A x) (flipEssential A y) ↔
        IsApsIncident A v x y := fun v => by
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
      · refine forall₂_congr fun z hz => ?_
        have he := hess z hz
        show (if A.IsEssential y.state (A.toPD.circleOf y.state z) then
            !y.label (A.toPD.circleOf y.state z) else y.label (A.toPD.circleOf y.state z)) =
          (if A.IsEssential x.state (A.toPD.circleOf x.state z) then
            !x.label (A.toPD.circleOf x.state z) else x.label (A.toPD.circleOf x.state z)) ↔ _
        by_cases h : A.IsEssential x.state (A.toPD.circleOf x.state z)
        · simp [h, he.1 h]
        · simp [h, mt he.2 h]
      · rw [(hJ x).1, (hJ y).1, (hJ x).2, (hJ y).2, neg_inj]
    rw [annularDifferential_eq_apsEntry, annularDifferential_eq_apsEntry]
    unfold apsEntry
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    by_cases h : IsApsIncident A v x y
    · rw [if_pos h, if_pos ((hinc v).2 h)]
      rfl
    · rw [if_neg h, if_neg (mt (hinc v).1 h)]
  · have e := (hJ x).2
    rw [(apsJ_apsPsi A _).2, (apsJ_apsPsi A _).2] at e
    omega

/-- Values on the closed braid with three crossings: on an edge at the middle crossing, a negative
marker at the crossing listed before it gives the sign `-1`, and one at the crossing listed after
it the sign `1`. -/
theorem annularDifferential_trefoil_order :
    (∃ x y, x.state = (fun c => decide (c.val = 0)) ∧ y.state = (fun c => decide (c.val ≠ 2)) ∧
        annularDifferential ℤ annularTrefoil (Pi.single x 1) y = -1) ∧
      ∃ x y, x.state = (fun c => decide (c.val = 2)) ∧ y.state = (fun c => decide (c.val ≠ 0)) ∧
        annularDifferential ℤ annularTrefoil (Pi.single x 1) y = 1 := by
  simp only [annularDifferential, kComponent_single, Int.cast_id]
  decide +kernel

end AnnularComplexSanity

end KhovanovB
