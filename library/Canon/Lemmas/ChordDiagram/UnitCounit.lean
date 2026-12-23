/-
The unit and the counit of the algebra of chord diagrams: values and laws.
-/
import Canon.ChordDiagram.UnitCounit
import Canon.ChordDiagram.Algebra
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.OrderCount

/-!
# The unit and the counit of the algebra of chord diagrams

The pair `ChordDiagram.Space.unitCounit R` consists of the unit `ι : R → A` and the counit
`ε : A → R` of the algebra `A = ChordDiagram.Space R 1` of chord diagrams on a circle. This file
proves

* that `ι` is the structure map of the algebra: `ι x = x • 1`
  (`ChordDiagram.Space.unitCounit_fst_eq_algebraMap`), with range the part of degree zero
  (`ChordDiagram.Space.range_unitCounit_fst`);
* that `ε` sends a combination of diagrams to the coefficient of the diagram without chords
  (`ChordDiagram.Space.unitCounit_snd_mk`), that `ε (ι x) = x`, that `ε` vanishes on the parts of
  positive degree, which span its kernel (`ChordDiagram.Space.ker_unitCounit_snd`), and that `ε`
  is multiplicative (`ChordDiagram.Space.unitCounit_snd_mul`);
* that `ε` is the only linear functional with value `1` at the unit that vanishes on the diagrams
  with at least one chord (`ChordDiagram.Space.eq_unitCounit_snd`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R]

/-- The only chord diagram without chords on the circle is the diagram of the empty word. -/
theorem OnCircles.order_eq_zero_iff_eq_mk_empty (D : OnCircles 1) :
    D.order = 0 ↔ D = OnCircles.mk (fun _ => []) isCode_empty := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 0 = {OnCircles.mk (fun _ => []) isCode_empty} by decide,
    Finset.mem_singleton]

/-! ### The unit -/

/-- The unit sends a scalar `x` to `x` times the class of the diagram without chords. -/
theorem Space.unitCounit_fst_apply (x : R) :
    (Space.unitCounit R).1 x = x • Space.of R (OnCircles.mk (fun _ => []) isCode_empty) :=
  rfl

/-- The unit sends a scalar `x` to `x` times the unit element of the algebra of chord
diagrams. -/
theorem Space.unitCounit_fst_apply_eq_smul_one (x : R) :
    (Space.unitCounit R).1 x = x • (1 : Space R 1) :=
  rfl

/-- The unit is the structure map of the algebra of chord diagrams. -/
theorem Space.unitCounit_fst_eq_algebraMap (x : R) :
    (Space.unitCounit R).1 x = algebraMap R (Space R 1) x := by
  rw [Algebra.algebraMap_eq_smul_one, Space.unitCounit_fst_apply_eq_smul_one]

/-- The unit sends `1` to the unit element. -/
theorem Space.unitCounit_fst_one : (Space.unitCounit R).1 1 = 1 := by
  rw [Space.unitCounit_fst_apply_eq_smul_one, one_smul]

/-- Multiplying by the image of a scalar under the unit is multiplying by the scalar. -/
theorem Space.unitCounit_fst_mul (x : R) (a : Space R 1) :
    (Space.unitCounit R).1 x * a = x • a := by
  rw [Space.unitCounit_fst_apply_eq_smul_one, smul_mul_assoc, one_mul]

/-- The range of the unit is the part of degree zero of the space of chord diagrams. -/
theorem Space.range_unitCounit_fst :
    LinearMap.range (Space.unitCounit R).1 = Space.degree R 1 0 := by
  have h : Space.of R '' {D : OnCircles 1 | D.order = 0}
      = {Space.of R (OnCircles.mk (fun _ => []) isCode_empty)} := by
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hD' : D.order = 0 := hD
      rw [(OnCircles.order_eq_zero_iff_eq_mk_empty D).mp hD']
      rfl
    · rintro rfl
      exact ⟨_, OnCircles.order_mk_empty, rfl⟩
  unfold Space.degree
  rw [h]
  exact (LinearMap.span_singleton_eq_range R (Space R 1) _).symm

/-! ### The counit -/

/-- The value of the counit at the class of a diagram: `1` when the diagram has no chord, and `0`
when it has at least one. -/
theorem Space.unitCounit_snd_of (D : OnCircles 1) :
    (Space.unitCounit R).2 (Space.of R D) = if D.order = 0 then 1 else 0 := by
  have h : (Space.unitCounit R).2 (Space.of R D)
      = Finsupp.linearCombination R (fun D : OnCircles 1 => if D.order = 0 then (1 : R) else 0)
        (single D 1) := rfl
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The counit is the functional that counts the diagrams without chords. -/
theorem Space.unitCounit_snd_eq_orderCount : (Space.unitCounit R).2 = Space.orderCount R 1 0 :=
  Space.hom_ext fun D => by rw [Space.unitCounit_snd_of, Space.orderCount_of]

/-- The counit sends the class of a combination of chord diagrams to the coefficient of the
diagram without chords. -/
theorem Space.unitCounit_snd_mk (x : OnCircles 1 →₀ R) :
    (Space.unitCounit R).2 (Submodule.Quotient.mk x)
      = x (OnCircles.mk (fun _ => []) isCode_empty) := by
  have key : ∀ y : OnCircles 1 →₀ R,
      Finsupp.linearCombination R (fun D : OnCircles 1 => if D.order = 0 then (1 : R) else 0) y
        = y (OnCircles.mk (fun _ => []) isCode_empty) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply]
    | single D r =>
      rw [Finsupp.linearCombination_single, Finsupp.single_apply]
      by_cases hD : D = OnCircles.mk (fun _ => []) isCode_empty
      · rw [if_pos ((OnCircles.order_eq_zero_iff_eq_mk_empty D).mpr hD), if_pos hD, smul_eq_mul,
          mul_one]
      · rw [if_neg fun h => hD ((OnCircles.order_eq_zero_iff_eq_mk_empty D).mp h), if_neg hD,
          smul_zero]
  exact key x

/-- The counit sends the unit element to `1`. -/
theorem Space.unitCounit_snd_one : (Space.unitCounit R).2 1 = 1 := by
  rw [Space.one_eq_of, Space.unitCounit_snd_of, if_pos OnCircles.order_mk_empty]

/-- The counit is a left inverse of the unit. -/
theorem Space.unitCounit_snd_fst (x : R) :
    (Space.unitCounit R).2 ((Space.unitCounit R).1 x) = x := by
  rw [Space.unitCounit_fst_apply_eq_smul_one, map_smul, Space.unitCounit_snd_one, smul_eq_mul,
    mul_one]

/-- The counit vanishes on the parts of positive degree. -/
theorem Space.unitCounit_snd_eq_zero_of_mem_degree {n : ℕ} (hn : n ≠ 0) {a : Space R 1}
    (ha : a ∈ Space.degree R 1 n) : (Space.unitCounit R).2 a = 0 := by
  have h : Space.degree R 1 n ≤ LinearMap.ker (Space.unitCounit R).2 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = n := hD
    rw [SetLike.mem_coe, LinearMap.mem_ker, Space.unitCounit_snd_of, if_neg (hD' ▸ hn)]
  exact h ha

/-- The counit sends the sum of `ι x` and an element of positive degree to `x`. -/
theorem Space.unitCounit_snd_fst_add (x : R) {a : Space R 1}
    (ha : a ∈ ⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n) :
    (Space.unitCounit R).2 ((Space.unitCounit R).1 x + a) = x := by
  have h : (⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n) ≤ LinearMap.ker (Space.unitCounit R).2 :=
    iSup₂_le fun n hn a ha =>
      LinearMap.mem_ker.mpr (Space.unitCounit_snd_eq_zero_of_mem_degree R hn ha)
  rw [map_add, Space.unitCounit_snd_fst, LinearMap.mem_ker.mp (h ha), add_zero]

/-- The counit is multiplicative. -/
theorem Space.unitCounit_snd_mul (a b : Space R 1) :
    (Space.unitCounit R).2 (a * b) = (Space.unitCounit R).2 a * (Space.unitCounit R).2 b := by
  have key : ∀ A B : OnCircles 1, (Space.unitCounit R).2 (Space.of R A * Space.of R B)
      = (Space.unitCounit R).2 (Space.of R A) * (Space.unitCounit R).2 (Space.of R B) := by
    intro A B
    by_cases h : A.order + B.order = 0
    · obtain ⟨hA, hB⟩ := Nat.add_eq_zero_iff.mp h
      rw [(OnCircles.order_eq_zero_iff_eq_mk_empty A).mp hA,
        (OnCircles.order_eq_zero_iff_eq_mk_empty B).mp hB, ← Space.one_eq_of, one_mul,
        Space.unitCounit_snd_one, one_mul]
    · have hmem : Space.of R A * Space.of R B ∈ Space.degree R 1 (A.order + B.order) :=
        Space.connectedSum_mem_degree 0 (Space.of_mem_degree R A) (Space.of_mem_degree R B)
      rw [Space.unitCounit_snd_eq_zero_of_mem_degree R h hmem, Space.unitCounit_snd_of,
        Space.unitCounit_snd_of]
      by_cases hA : A.order = 0
      · rw [if_pos hA, if_neg fun hB => h (by rw [hA, hB]), mul_zero]
      · rw [if_neg hA, zero_mul]
  have h1 : ∀ A : OnCircles 1,
      (Space.unitCounit R).2.comp (LinearMap.mulLeft R (Space.of R A))
        = (Space.unitCounit R).2 (Space.of R A) • (Space.unitCounit R).2 := fun A =>
    Space.hom_ext fun B => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul, key]
  have h2 : (Space.unitCounit R).2.comp (LinearMap.mulRight R b)
      = (Space.unitCounit R).2 b • (Space.unitCounit R).2 := Space.hom_ext fun A => by
    have h := LinearMap.congr_fun (h1 A) b
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul, h,
      mul_comm]
  have h := LinearMap.congr_fun h2 a
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [h, mul_comm]

/-- The kernel of the counit is spanned by the parts of positive degree. -/
theorem Space.ker_unitCounit_snd :
    LinearMap.ker (Space.unitCounit R).2 = ⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n := by
  apply le_antisymm
  · have key : ∀ x : OnCircles 1 →₀ R,
        Space.mkQ R 1 x - (Space.unitCounit R).1 ((Space.unitCounit R).2 (Space.mkQ R 1 x))
          ∈ ⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        have e : Space.mkQ R 1 (f + g)
            - (Space.unitCounit R).1 ((Space.unitCounit R).2 (Space.mkQ R 1 (f + g)))
            = (Space.mkQ R 1 f - (Space.unitCounit R).1 ((Space.unitCounit R).2 (Space.mkQ R 1 f)))
              + (Space.mkQ R 1 g
                - (Space.unitCounit R).1 ((Space.unitCounit R).2 (Space.mkQ R 1 g))) := by
          simp only [map_add]
          abel
        rw [e]
        exact Submodule.add_mem _ hf hg
      | single D r =>
        have h1 : Space.mkQ R 1 (single D r) = r • Space.of R D := by
          rw [Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul, Space.unitCounit_snd_of]
        by_cases hD : D.order = 0
        · rw [if_pos hD, smul_eq_mul, mul_one, Space.unitCounit_fst_apply,
            ← (OnCircles.order_eq_zero_iff_eq_mk_empty D).mp hD, sub_self]
          exact Submodule.zero_mem _
        · rw [if_neg hD, smul_zero, map_zero, sub_zero]
          exact Submodule.smul_mem _ _
            (Submodule.mem_iSup_of_mem D.order
              (Submodule.mem_iSup_of_mem hD (Space.of_mem_degree R D)))
    intro a ha
    obtain ⟨x, rfl⟩ := Space.mkQ_surjective R a
    have h := key x
    rwa [LinearMap.mem_ker.mp ha, map_zero, sub_zero] at h
  · exact iSup₂_le fun n hn a ha =>
      LinearMap.mem_ker.mpr (Space.unitCounit_snd_eq_zero_of_mem_degree R hn ha)

/-- The space of chord diagrams is the direct sum of the image of the unit and the kernel of the
counit. -/
theorem Space.isCompl_range_fst_ker_snd :
    IsCompl (LinearMap.range (Space.unitCounit R).1) (LinearMap.ker (Space.unitCounit R).2) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    rw [LinearMap.mem_ker, Space.unitCounit_snd_fst] at hx
    rw [hx, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro a
    refine Submodule.mem_sup.mpr ⟨(Space.unitCounit R).1 ((Space.unitCounit R).2 a), ⟨_, rfl⟩,
      a - (Space.unitCounit R).1 ((Space.unitCounit R).2 a), ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, Space.unitCounit_snd_fst, sub_self]

/-- The counit is the only linear functional on the space of chord diagrams that takes the value
`1` at the unit element and vanishes at the classes of the diagrams with at least one chord. -/
theorem Space.eq_unitCounit_snd {φ : Space R 1 →ₗ[R] R} (h1 : φ 1 = 1)
    (h0 : ∀ D : OnCircles 1, D.order ≠ 0 → φ (Space.of R D) = 0) :
    φ = (Space.unitCounit R).2 :=
  Space.hom_ext fun D => by
    rw [Space.unitCounit_snd_of]
    by_cases hD : D.order = 0
    · rw [if_pos hD, (OnCircles.order_eq_zero_iff_eq_mk_empty D).mp hD, ← Space.one_eq_of, h1]
    · rw [if_neg hD, h0 D hD]

end ChordDiagram

end
