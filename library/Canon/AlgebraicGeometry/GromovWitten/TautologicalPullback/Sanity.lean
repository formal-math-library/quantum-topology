/-
Tests for the pull back of the tautological line of the projective line.
-/
import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for the pull back of the tautological line

The transition functions form a cocycle, so the pull back is a line bundle. Its sections over an
open are exactly the pairs of functions there that lie on the line through the homogeneous
coordinates. Along the identity of the projective line both `H⁰` and `H¹` are zero, which among
the line bundles on the line holds for degree `-1` alone. It is trivial when the map lands in one
chart, and sections pull back to sections along any further map.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten.TautologicalPullbackSanity

open ClassicalLanglands (restrictFun restrictFun_restrictFun)

variable (k : Type) [Field k]

/-- The polynomials of each degree in the two coordinates. -/
abbrev grading : ℕ → Submodule k (MvPolynomial (Fin 2) k) := homogeneousSubmodule (Fin 2) k

theorem X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) k) ∈ (grading k) 1 := isHomogeneous_X k i

/-- The ratio of a coordinate with itself is one. -/
theorem coordinateRatio_self (i : Fin 2) : coordinateRatio k i i = 1 := by
  have h : Away.mk (grading k) (X_mem k i) 1 (X i)
    (by simpa using X_mem k i) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, val_one]
    simp [pow_one]
  show (Proj.awayToSection (grading k) (X i)) (Away.mk (grading k) (X_mem k i) 1 (X i) _) = 1
  rw [h, map_one]

/-- The two charts cover the line. -/
theorem iSup_standardChart : ⨆ i : Fin 2, standardChart k i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem k i⟩) ?_
  refine eq_top_iff.2 fun p hp0 => ?_
  clear hp0
  have hp : p ∈ Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap k ((grading k) 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The chart where neither coordinate vanishes. -/
def overlap : (projectiveLine k).left.Opens := Proj.basicOpen (grading k) (X 0 * X 1)

theorem overlap_le (i : Fin 2) : overlap k ≤ standardChart k i :=
  Proj.basicOpen_mono _ _ _ (by fin_cases i <;> simp)

theorem overlap_eq : overlap k = standardChart k 0 ⊓ standardChart k 1 := Proj.basicOpen_mul ..

/-- Restriction from the first chart to the overlap. -/
theorem restrict_chart_zero (x : Away (grading k) (X 0 : MvPolynomial (Fin 2) k)) :
    restrictFun (overlap_le k 0) (Proj.awayToSection (grading k) (X 0) x) =
      Proj.awayToSection (grading k) (X 0 * X 1)
        (awayMap (grading k) (X_mem k 1) (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) rfl x) :=
  (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (grading k) (X_mem k 1)
    (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) rfl) x).symm

/-- Restriction from the second chart to the overlap. -/
theorem restrict_chart_one (x : Away (grading k) (X 1 : MvPolynomial (Fin 2) k)) :
    restrictFun (overlap_le k 1) (Proj.awayToSection (grading k) (X 1) x) =
      Proj.awayToSection (grading k) (X 0 * X 1)
        (awayMap (grading k) (X_mem k 0) (x := (X 0 * X 1 : MvPolynomial
          (Fin 2) k)) (mul_comm _ _) x) :=
  (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection (grading k) (X_mem k 0)
    (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) (mul_comm _ _)) x).symm

/-- On the overlap the two ratios are inverse to each other. -/
theorem ratio_mul_ratio : restrictFun (overlap_le k 0) (coordinateRatio k 0 1) *
    restrictFun (overlap_le k 1) (coordinateRatio k 1 0) = 1 := by
  refine (congrArg₂ (· * ·) (restrict_chart_zero k _) (restrict_chart_one k _)).trans ?_
  refine (map_mul (Proj.awayToSection (grading k) _).hom _ _).symm.trans ?_
  refine (congrArg _ ?_).trans (map_one (Proj.awayToSection (grading k) (X 0 * X 1 :
    MvPolynomial (Fin 2) k)).hom)
  apply HomogeneousLocalization.val_injective
  simp only [awayMap_mk, val_mul, val_one, Away.val_mk, pow_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

variable {k} {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- A transition function is the ratio pulled back. -/
theorem restrictFun_transition {T : C.Opens} (i j : Fin 2) (hi : T ≤ φ ⁻¹ᵁ standardChart k i)
    (hj : T ≤ φ ⁻¹ᵁ standardChart k j) :
    restrictFun (le_inf hi hj) (tautologicalTransition φ i j) =
      restrictFun hi (φ.app (standardChart k i) (coordinateRatio k i j)) :=
  restrictFun_restrictFun _ _ _

theorem transition_self (i : Fin 2) : tautologicalTransition φ i i = 1 := by
  simp [tautologicalTransition, coordinateRatio_self]

theorem transition_swap {T : C.Opens} (h0 : T ≤ φ ⁻¹ᵁ standardChart k 0)
    (h1 : T ≤ φ ⁻¹ᵁ standardChart k 1) :
    restrictFun (le_inf h0 h1) (tautologicalTransition φ 0 1) *
      restrictFun (le_inf h1 h0) (tautologicalTransition φ 1 0) = 1 := by
  have hT : T ≤ φ ⁻¹ᵁ overlap k := by
    rw [overlap_eq]; exact le_inf h0 h1
  have e : ∀ i j (hi : T ≤ φ ⁻¹ᵁ standardChart k i),
      restrictFun hi (φ.app (standardChart k i) (coordinateRatio k i j)) =
        restrictFun hT (φ.app (overlap k) (restrictFun (overlap_le k i) (coordinateRatio k i j))) :=
    fun i j hi => by
      have := ConcreteCategory.congr_hom (φ.naturality (homOfLE (overlap_le k i)).op)
        (coordinateRatio k i j)
      refine Eq.trans ?_ (congrArg (restrictFun hT) this).symm
      exact (restrictFun_restrictFun _ _ _).symm
  rw [restrictFun_transition φ 0 1 h0 h1, restrictFun_transition φ 1 0 h1 h0, e, e, ← map_mul,
    ← map_mul, ratio_mul_ratio, map_one, map_one]

/-- The transition functions form a cocycle. -/
theorem transition_cocycle (i j l : Fin 2) (T : C.Opens) (hi : T ≤ φ ⁻¹ᵁ standardChart k i)
    (hj : T ≤ φ ⁻¹ᵁ standardChart k j) (hl : T ≤ φ ⁻¹ᵁ standardChart k l) :
    restrictFun (le_inf hi hl) (tautologicalTransition φ i l) =
      restrictFun (le_inf hj hl) (tautologicalTransition φ j l) *
        restrictFun (le_inf hi hj) (tautologicalTransition φ i j) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | (simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue]; simp [transition_self]; done)
      | (rw [transition_self, map_one]; first
          | exact (transition_swap φ hi hj).symm.trans (mul_comm _ _)
          | exact (transition_swap φ hj hi).symm)

/-- The pull back has a frame on the preimage of each chart. -/
theorem isFrame_chart (i : Fin 2) (f : C ⟶ Spec (CommRingCat.of k)) :
    ClassicalLanglands.IsFrame (X := Over.mk f) (pullbackTautologicalLine φ)
      (ClassicalLanglands.cocycleFrame (transition_cocycle φ) i) :=
  ClassicalLanglands.isFrame_cocycleFrame (X := Over.mk f) (transition_self φ)
    (transition_cocycle φ) i

/-- The pull back is a line bundle. -/
theorem hasFrames_pullback (f : C ⟶ Spec (CommRingCat.of k)) :
    ClassicalLanglands.HasFrames (X := Over.mk f) (pullbackTautologicalLine φ) :=
  ClassicalLanglands.hasFrames_cocycleLine (X := Over.mk f)
    (by rw [← Scheme.Hom.preimage_iSup, iSup_standardChart]; rfl) (transition_self φ)
    (transition_cocycle φ)

variable (k)

/-- `O(-1)` on the projective line has no non-zero global section. -/
theorem eq_zero_id (s : Γ(pullbackTautologicalLine (𝟙 (projectiveLine k).left), ⊤)) :
    s = 0 := by
  let z : ClassicalLanglands.cocycleSections (fun i => (𝟙 (projectiveLine k).left) ⁻¹ᵁ
    standardChart k i) (tautologicalTransition (𝟙 (projectiveLine k).left)) ⊤ := s
  have surj : ∀ i : Fin 2, ∃ (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ (grading k) (n • 1)),
      restrictFun (le_inf le_top le_rfl) (z.1 i) =
        Proj.awayToSection (grading k) (X i) (Away.mk (grading k) (X_mem k i) n a ha) := fun i => by
    obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      (Proj.basicOpenIsoAway (grading k) (X i) (X_mem k i) one_pos).isIso_hom).2
        (restrictFun (le_inf le_top (le_refl (standardChart k i))) (z.1 i))
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading k) (X_mem k i) y
    exact ⟨n, a, ha, hy.symm⟩
  obtain ⟨n, P, hP, e0⟩ := surj 0
  obtain ⟨m, Q, hQ, e1⟩ := surj 1
  have e := z.2 0 1 (overlap k) le_top (overlap_le k 0) (overlap_le k 1)
  rw [restrictFun_transition (𝟙 _) 0 1 (overlap_le k 0) (overlap_le k 1)] at e
  have eP : restrictFun (le_inf le_top (overlap_le k 0)) (z.1 0) =
      restrictFun (overlap_le k 0) (restrictFun (le_inf le_top le_rfl) (z.1 0)) :=
    (restrictFun_restrictFun _ _ _).symm
  have eQ : restrictFun (le_inf le_top (overlap_le k 1)) (z.1 1) =
      restrictFun (overlap_le k 1) (restrictFun (le_inf le_top le_rfl) (z.1 1)) :=
    (restrictFun_restrictFun _ _ _).symm
  replace e : restrictFun (overlap_le k 1) (restrictFun (le_inf le_top le_rfl) (z.1 1)) =
      restrictFun (overlap_le k 0) (coordinateRatio k 0 1) *
        restrictFun (overlap_le k 0) (restrictFun (le_inf le_top le_rfl) (z.1 0)) :=
    eQ.symm.trans (e.trans (congrArg (_ * ·) eP))
  replace e := (congrArg (restrictFun (overlap_le k 1)) e1).symm.trans
    (e.trans (congrArg (fun w => restrictFun (overlap_le k 0) (coordinateRatio k 0 1) *
      restrictFun (overlap_le k 0) w) e0))
  replace e := ((restrict_chart_one k _).symm.trans (e.trans
    (congrArg₂ (· * ·) (restrict_chart_zero k _) (restrict_chart_zero k _)))).trans
      (map_mul (Proj.awayToSection (grading k) _).hom _ _).symm
  have hb := ((ConcreteCategory.isIso_iff_bijective _).1 (Proj.basicOpenIsoAway
    (grading k) (X 0 * X 1)
    (SetLike.mul_mem_graded (X_mem k 0) (X_mem k 1)) two_pos).isIso_hom).1
  replace e := congrArg HomogeneousLocalization.val (hb e)
  simp only [awayMap_mk, val_mul, Away.val_mk, pow_one, Localization.mk_mul] at e
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at e
  obtain ⟨⟨c, r, rfl⟩, hc⟩ := e
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) k) ≠ 0 := fun i => X_ne_zero i
  simp only [Submonoid.coe_mul] at hc
  replace hc := mul_left_cancel₀ (pow_ne_zero r (mul_ne_zero (hX 0) (hX 1))) hc
  have hcore : Q * X 0 ^ (n + 1) = P * X 1 ^ (m + 1) := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero m (hX 0)) (pow_ne_zero (n + 1) (hX 1))) ?_
    linear_combination hc
  have hP0 : P = 0 := by
    ext u
    rw [coeff_zero]
    by_contra hu
    have hdeg : u.degree = n := by
      by_contra hne
      exact hu (IsHomogeneous.coeff_eq_zero (by simpa using hP) hne)
    have h := congrArg (coeff (u + Finsupp.single 1 (m + 1))) hcore
    rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_mul_monomial', coeff_mul_monomial',
      if_pos le_add_self, add_tsub_cancel_right, mul_one, if_neg] at h
    · exact hu (by simpa using h.symm)
    · intro hle
      have h0 := hle 0
      simp at h0
      have : u 0 ≤ u.degree := Finsupp.le_degree 0 u
      omega
  have hQ0 : Q = 0 := by
    rw [hP0, zero_mul] at hcore
    exact (mul_eq_zero.1 hcore).resolve_right (pow_ne_zero _ (hX 0))
  refine Subtype.ext (funext fun i => ?_)
  show z.1 i = 0
  have hz : ∀ i : Fin 2, restrictFun (le_inf le_top (le_refl (standardChart k i))) (z.1 i) = 0 →
      z.1 i = 0 := fun i hi => by
    have := congrArg (restrictFun (inf_le_right :
      (⊤ : (projectiveLine k).left.Opens) ⊓ standardChart k i ≤ standardChart k i)) hi
    exact (ClassicalLanglands.restrictFun_self _).symm.trans
      ((restrictFun_restrictFun _ _ _).symm.trans (this.trans (map_zero _)))
  have zmk : ∀ i n (ha : (0 : MvPolynomial (Fin 2) k) ∈ (grading k) (n • 1)),
      Away.mk (grading k) (X_mem k i) n 0 ha = 0 := fun i n ha =>
    HomogeneousLocalization.val_injective _ ((Away.val_mk _ _ _ _ _).trans
      ((Localization.mk_zero _).trans val_zero.symm))
  subst hP0 hQ0
  fin_cases i
  · exact hz 0 (e0.trans ((congrArg _ (zmk 0 n _)).trans (map_zero _)))
  · exact hz 1 (e1.trans ((congrArg _ (zmk 1 m _)).trans (map_zero _)))

/-- Over the first chart the tautological line has a non-zero section, the vector with first
coordinate one, whose second coordinate is the ratio of the two. -/
theorem exists_section_chart :
    ∃ s : ClassicalLanglands.cocycleSections
        (fun i => (𝟙 (projectiveLine k).left) ⁻¹ᵁ standardChart k i)
        (tautologicalTransition (𝟙 (projectiveLine k).left)) (standardChart k 0),
      restrictFun (le_inf (le_refl _) (le_refl (standardChart k 0))) (s.1 0) = 1 ∧
        restrictFun (le_inf (overlap_le k 0) (overlap_le k 1)) (s.1 1) =
          restrictFun (overlap_le k 0) (coordinateRatio k 0 1) := by
  refine ⟨ClassicalLanglands.cocycleFrame (transition_cocycle (𝟙 (projectiveLine k).left)) 0,
    ?_, ?_⟩
  · show restrictFun _ (tautologicalTransition (𝟙 (projectiveLine k).left) 0 0) = 1
    rw [transition_self, map_one]
  · exact restrictFun_transition (𝟙 (projectiveLine k).left) 0 1 (overlap_le k 0) (overlap_le k 1)

variable {k}

/-- A pair of functions is **on the line** through the homogeneous coordinates: over the chart of
`x i` the coordinate `j` is `x j / x i` times the coordinate `i`. The ratios are those of
projective space. -/
def IsOnLine {V : C.Opens} (v : Fin 2 → Γ(C, V)) : Prop :=
  ∀ (i j : Fin 2) (T : C.Opens) (hV : T ≤ V) (hi : T ≤ φ ⁻¹ᵁ standardChart k i),
    restrictFun hV (v j) =
      restrictFun hi (φ.app (standardChart k i) (AlgebraicGeometry.coordinateRatio 1 k i j)) *
        restrictFun hV (v i)

/-- The components of a section over `V` are the coordinates of exactly one pair of functions on
`V` that is on the line. -/
theorem existsUnique_vector {V : C.Opens}
    (s : ClassicalLanglands.cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i)
      (tautologicalTransition φ) V) :
    ∃! v : Fin 2 → Γ(C, V), IsOnLine φ v ∧
      ∀ i, restrictFun inf_le_left (v i) = s.1 i := by
  have hf := isFormValues_coordinateValue φ
  have hU := iSup_preimage_standardChart φ
  refine ⟨fun l => ClassicalLanglands.cocycleFormValue hU (hf l) s, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro i j T hV hi
    have hspec (l : Fin 2) := congrArg (restrictFun (le_inf hV hi))
      (ClassicalLanglands.cocycleFormValue_spec hU (hf l) s i)
    simp only [map_mul, restrictFun_restrictFun] at hspec
    rw [hspec j, hspec i, coordinateValue_self, map_one, mul_one, coordinateValue,
      coordinateRatio_eq]
    exact mul_comm _ _
  · rw [ClassicalLanglands.cocycleFormValue_spec hU (hf i) s i, coordinateValue_self, map_one,
      mul_one]
  · rintro w ⟨hw, hws⟩
    refine funext fun l => (ClassicalLanglands.eq_cocycleFormValue hU (hf l) s fun i => ?_).symm
    rw [hw i l _ inf_le_left inf_le_right, hws i, coordinateValue, coordinateRatio_eq]
    exact mul_comm _ _

/-- Every pair of functions on the line is a section of the pull back. -/
theorem exists_section_vector {V : C.Opens} (v : Fin 2 → Γ(C, V)) (hv : IsOnLine φ v) :
    ∃ s : ClassicalLanglands.cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i)
        (tautologicalTransition φ) V, ∀ i, s.1 i = restrictFun inf_le_left (v i) := by
  refine ⟨⟨fun i => restrictFun inf_le_left (v i), fun i j T hV hi hj => ?_⟩, fun i => rfl⟩
  rw [restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_transition φ i j hi hj,
    hv i j T hV hi, coordinateRatio_eq]

/-- For a map into one chart, of degree zero for a proper curve, the pull back is the structure
sheaf: its coordinate there is bijective on every open. So it then has non-zero global sections. -/
theorem bijective_coordinate_of_preimage_eq_top {i : Fin 2}
    (h : φ ⁻¹ᵁ standardChart k i = ⊤) (T : C.Opens) :
    Function.Bijective ((coordinateForm φ i).app T) :=
  bijective_coordinateForm_app φ (h ▸ le_top)

/-- Sections pull back along a further map, component by component. -/
theorem mem_cocycleSections_comp {D : Scheme.{0}} (ψ : D ⟶ C) {V : C.Opens}
    (s : ClassicalLanglands.cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i)
      (tautologicalTransition φ) V) :
    (fun i => ψ.app (V ⊓ φ ⁻¹ᵁ standardChart k i) (s.1 i)) ∈
      ClassicalLanglands.cocycleSections (fun i => (ψ ≫ φ) ⁻¹ᵁ standardChart k i)
        (tautologicalTransition (ψ ≫ φ)) (ψ ⁻¹ᵁ V) := by
  obtain ⟨v, ⟨hv, hvs⟩, -⟩ := existsUnique_vector φ s
  have nat : ∀ {W W' : C.Opens} (h : W' ≤ W) (a : Γ(C, W)),
      ψ.app W' (restrictFun h a) = restrictFun (ψ.preimage_mono h) (ψ.app W a) :=
    fun h a => ConcreteCategory.congr_hom (ψ.naturality (homOfLE h).op) a
  intro i j T hV hi hj
  have key : ψ.app ((V ⊓ φ ⁻¹ᵁ standardChart k i) ⊓ φ ⁻¹ᵁ standardChart k j)
      (restrictFun (inf_le_left.trans inf_le_left) (v j)) =
    ψ.app ((V ⊓ φ ⁻¹ᵁ standardChart k i) ⊓ φ ⁻¹ᵁ standardChart k j)
      (restrictFun (inf_le_left.trans inf_le_right)
          (φ.app (standardChart k i) (coordinateRatio k i j)) *
        restrictFun (inf_le_left.trans inf_le_left) (v i)) := congrArg _ (by
    rw [hv i j _ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right),
      coordinateRatio_eq])
  have hT : T ≤ ψ ⁻¹ᵁ ((V ⊓ φ ⁻¹ᵁ standardChart k i) ⊓ φ ⁻¹ᵁ standardChart k j) :=
    fun x hx => ⟨⟨hV hx, hi hx⟩, hj hx⟩
  replace key := congrArg (restrictFun hT) key
  rw [map_mul, map_mul, nat, nat, nat, restrictFun_restrictFun, restrictFun_restrictFun,
    restrictFun_restrictFun] at key
  have e : ∀ l (hl : T ≤ ψ ⁻¹ᵁ (V ⊓ φ ⁻¹ᵁ standardChart k l)),
      restrictFun hl (ψ.app (V ⊓ φ ⁻¹ᵁ standardChart k l) (s.1 l)) =
        restrictFun hV (ψ.app V (v l)) := fun l hl => by
    rw [← hvs l, nat, restrictFun_restrictFun]
  refine (e j fun x hx => ⟨hV hx, hj hx⟩).trans (key.trans ?_)
  refine congrArg₂ (· * ·) ?_ (e i fun x hx => ⟨hV hx, hi hx⟩).symm
  exact (restrictFun_transition (ψ ≫ φ) i j hi hj).symm

variable (k)

/-- On the line, every section over the overlap is a difference of sections over the two charts.
This is false for `O(-n)` with `n ≥ 2`, where `x 0 / x 1` is not one. -/
theorem exists_sub_eq_overlap
    (z : ClassicalLanglands.cocycleSections
      (fun i => (𝟙 (projectiveLine k).left) ⁻¹ᵁ standardChart k i)
      (tautologicalTransition (𝟙 (projectiveLine k).left)) (overlap k)) :
    ∃ (a : ClassicalLanglands.cocycleSections
        (fun i => (𝟙 (projectiveLine k).left) ⁻¹ᵁ standardChart k i)
        (tautologicalTransition (𝟙 (projectiveLine k).left)) (standardChart k 0))
      (b : ClassicalLanglands.cocycleSections
        (fun i => (𝟙 (projectiveLine k).left) ⁻¹ᵁ standardChart k i)
        (tautologicalTransition (𝟙 (projectiveLine k).left)) (standardChart k 1)),
      ∀ i, z.1 i = restrictFun (inf_le_inf_right _ (overlap_le k 0)) (a.1 i) -
        restrictFun (inf_le_inf_right _ (overlap_le k 1)) (b.1 i) := by
  let φ : (projectiveLine k).left ⟶ (projectiveLine k).left := 𝟙 _
  let U : Fin 2 → (projectiveLine k).left.Opens := fun i => φ ⁻¹ᵁ standardChart k i
  obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
    (Proj.basicOpenIsoAway (grading k) (X 0 * X 1)
      (SetLike.mul_mem_graded (X_mem k 0) (X_mem k 1)) two_pos).isIso_hom).2
        (restrictFun (le_inf le_rfl (overlap_le k 0) : overlap k ≤ overlap k ⊓ U 0) (z.1 0))
  obtain ⟨n, P, hP, rfl⟩ := Away.mk_surjective (grading k)
    (SetLike.mul_mem_graded (X_mem k 0) (X_mem k 1)) y
  -- every monomial of degree `2 n + 1` has an exponent above `n`
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : MvPolynomial (Fin 2) k,
      A.IsHomogeneous n ∧ B.IsHomogeneous n ∧
        P * X 1 = A * X 1 ^ (n + 1) + B * X 0 ^ (n + 1) := by
    have hR : (P * X 1).IsHomogeneous (2 * n + 1) :=
      ((show P.IsHomogeneous (2 * n) by simpa [mul_comm] using hP)).mul (isHomogeneous_X k 1)
    conv in _ = _ => lhs; rw [MvPolynomial.as_sum (P * X 1)]
    refine Finset.sum_induction _ (fun R : MvPolynomial (Fin 2) k => ∃ A B,
      A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ R = A * X 1 ^ (n + 1) + B * X 0 ^ (n + 1))
      ?_ ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩ fun e he => ?_
    · rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
      exact ⟨A + A', B + B', hA.add hA', hB.add hB', by ring⟩
    have hdeg : e 0 + e 1 = 2 * n + 1 := by
      by_contra hne
      refine mem_support_iff.1 he (hR.coeff_eq_zero ?_)
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have hsingle : ∀ i, n + 1 ≤ e i → Finsupp.single i (n + 1) ≤ e ∧
        (e - Finsupp.single i (n + 1)).degree = n := fun i hi => by
      refine ⟨Finsupp.single_le_iff.2 hi, ?_⟩
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      fin_cases i <;> simp at hi ⊢ <;> omega
    rcases Nat.lt_or_ge (e 1) (n + 1) with h | h
    · obtain ⟨hle, hd⟩ := hsingle 0 (by omega)
      refine ⟨0, monomial (e - Finsupp.single 0 (n + 1)) (coeff e (P * X 1)),
        isHomogeneous_zero _ _ _, isHomogeneous_monomial _ hd, ?_⟩
      rw [zero_mul, zero_add, X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
    · obtain ⟨hle, hd⟩ := hsingle 1 h
      refine ⟨monomial (e - Finsupp.single 1 (n + 1)) (coeff e (P * X 1)), 0,
        isHomogeneous_monomial _ hd, isHomogeneous_zero _ _ _, ?_⟩
      rw [zero_mul, add_zero, X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
  let p : Γ((projectiveLine k).left, standardChart k 0) := Proj.awayToSection (grading k) (X 0)
    (Away.mk (grading k) (X_mem k 0) n A (by simpa using hA))
  let q : Γ((projectiveLine k).left, standardChart k 1) := -Proj.awayToSection (grading k) (X 1)
    (Away.mk (grading k) (X_mem k 1) n B (by simpa using hB))
  obtain ⟨a, ha⟩ := (bijective_coordinateForm_app φ (l := 0) (T := standardChart k 0) le_rfl).2 p
  obtain ⟨b, hb⟩ := (bijective_coordinateForm_app φ (l := 1) (T := standardChart k 1) le_rfl).2 q
  let a' : ClassicalLanglands.cocycleSections U (tautologicalTransition φ) (standardChart k 0) := a
  let b' : ClassicalLanglands.cocycleSections U (tautologicalTransition φ) (standardChart k 1) := b
  refine ⟨a', b', fun i => ?_⟩
  have comp0 : restrictFun (le_inf (overlap_le k 0) (overlap_le k 0)) (a'.1 0) =
      restrictFun (overlap_le k 0) p := by
    have h := congrArg (restrictFun (le_inf (overlap_le k 0) (overlap_le k 0) :
        overlap k ≤ standardChart k 0 ⊓ U 0))
      (ClassicalLanglands.cocycleFormValue_spec (iSup_preimage_standardChart φ)
        (isFormValues_coordinateValue φ 0) a' 0)
    rw [show ClassicalLanglands.cocycleFormValue (iSup_preimage_standardChart φ)
      (isFormValues_coordinateValue φ 0) a' = p from ha, restrictFun_restrictFun,
      coordinateValue_self, map_one, mul_one] at h
    exact h.symm
  have comp1 : restrictFun (le_inf (overlap_le k 1) (overlap_le k 1)) (b'.1 1) =
      restrictFun (overlap_le k 1) q := by
    have h := congrArg (restrictFun (le_inf (overlap_le k 1) (overlap_le k 1) :
        overlap k ≤ standardChart k 1 ⊓ U 1))
      (ClassicalLanglands.cocycleFormValue_spec (iSup_preimage_standardChart φ)
        (isFormValues_coordinateValue φ 1) b' 1)
    rw [show ClassicalLanglands.cocycleFormValue (iSup_preimage_standardChart φ)
      (isFormValues_coordinateValue φ 1) b' = q from hb, restrictFun_restrictFun,
      coordinateValue_self, map_one, mul_one] at h
    exact h.symm
  have e0 : restrictFun (le_inf le_rfl (overlap_le k 0)) (z.1 0) =
      restrictFun (le_inf (overlap_le k 0) (overlap_le k 0)) (a'.1 0) -
        restrictFun (le_inf (overlap_le k 1) (overlap_le k 0)) (b'.1 0) := by
    rw [comp0]
    refine hy.symm.trans (Eq.trans ?_ (congrArg (_ - ·) ((b'.2 1 0 (overlap k) (overlap_le k 1)
      (overlap_le k 1) (overlap_le k 0)).trans (congrArg₂ (· * ·)
        (restrictFun_transition φ 1 0 (overlap_le k 1) (overlap_le k 0)) comp1))).symm)
    show _ = restrictFun (overlap_le k 0) p -
      restrictFun (overlap_le k 1) (coordinateRatio k 1 0) * restrictFun (overlap_le k 1) q
    refine Eq.trans ?_ (((congrArg (_ - _ * ·) (map_neg (restrictFun (overlap_le k 1))
      (Proj.awayToSection (grading k) (X 1) _))).trans ((congrArg (_ - ·) (mul_neg _ _)).trans
        (sub_neg_eq_add _ _))).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (restrict_chart_zero k _).symm
      (congrArg₂ (· * ·) (restrict_chart_one k _).symm (restrict_chart_one k _).symm))
    refine Eq.trans (congrArg _ ?_) (((map_add (Proj.awayToSection (grading k) _).hom _ _).trans
      (congrArg (_ + ·) (map_mul (Proj.awayToSection (grading k) _).hom _ _))))
    apply HomogeneousLocalization.val_injective
    simp only [awayMap_mk, val_mul, val_add, Away.val_mk, pow_one, Localization.mk_mul,
      Localization.add_mk]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one]
    linear_combination (X 0 ^ (2 * n + 1) * X 1 ^ (2 * n)) * hAB
  have e : ∀ T (hT : T ≤ overlap k), ∀ hi : T ≤ U i,
      restrictFun (le_inf hT hi) (z.1 i) =
        restrictFun (le_inf (hT.trans (overlap_le k 0)) hi) (a'.1 i) -
          restrictFun (le_inf (hT.trans (overlap_le k 1)) hi) (b'.1 i) := fun T hT hi => by
    have h0 : T ≤ U 0 := hT.trans (overlap_le k 0)
    have h := congrArg (restrictFun hT) e0
    replace h := ((restrictFun_restrictFun _ _ _).symm.trans h).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) (restrictFun_restrictFun _ _ _) (restrictFun_restrictFun _ _ _)))
    rw [z.2 0 i T hT h0 hi, a'.2 0 i T (hT.trans (overlap_le k 0)) h0 hi,
      b'.2 0 i T (hT.trans (overlap_le k 1)) h0 hi, ← mul_sub]
    exact congrArg (_ * ·) h
  exact (ClassicalLanglands.restrictFun_self _).symm.trans (e _ inf_le_left inf_le_right)

/-- **`H¹(ℙ¹, O(-1)) = 0`**, a value that `O(-n)` takes for `n = 1` alone among `n ≥ 1`. -/
theorem cohomology_one_id_eq_zero [HasDerivedCategory.{1} (projectiveLine k).left.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} k)]
    (x : Scheme.Modules.cohomologyModule (projectiveLine k).hom
      (pullbackTautologicalLine (𝟙 (projectiveLine k).left)) 1) : x = 0 := by
  let f : (projectiveLine k).left ⟶ Spec (CommRingCat.of k) := (projectiveLine k).hom
  let L := pullbackTautologicalLine (𝟙 (projectiveLine k).left)
  let := Scheme.Modules.sectionsModuleOver f L
  have : (projectiveLine k).left.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have : L.IsQuasicoherent := isQuasicoherent_pullbackTautologicalLine _
  have hcov : standardChart k 0 ⊔ standardChart k 1 = ⊤ := by
    refine top_le_iff.1 ((iSup_standardChart k).ge.trans (iSup_le ?_))
    exact Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩
  let E := Scheme.Modules.cohomologyOneEquivTwoCech f L (isAffineOpen_standardChart k 0)
    (isAffineOpen_standardChart k 1) hcov
  obtain ⟨y, rfl⟩ := E.surjective x
  obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ y
  have hle : standardChart k 0 ⊓ standardChart k 1 ≤ overlap k := (overlap_eq k).ge
  obtain ⟨a, b, hab⟩ := exists_sub_eq_overlap k (L.res (overlap_eq k).le s)
  refine (congrArg E ((Submodule.Quotient.mk_eq_zero _).2 ⟨(a, b), ?_⟩)).trans (map_zero E)
  refine Subtype.ext (funext fun i => ?_)
  have h := congrArg (restrictFun (inf_le_inf_right _ hle :
    (standardChart k 0 ⊓ standardChart k 1) ⊓ _ ≤ overlap k ⊓ _)) (hab i)
  rw [map_sub, restrictFun_restrictFun, restrictFun_restrictFun] at h
  refine h.symm.trans ?_
  exact (restrictFun_restrictFun _ _ _).trans (ClassicalLanglands.restrictFun_self _)

end GromovWitten.TautologicalPullbackSanity

end
