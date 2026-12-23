import Canon.AlgebraicTopology.CapProduct.Sanity
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.MasseyProduct
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.HomologyCylinder.MasseyThreefold
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Tests for Massey products of classes of degree one

* for two classes the product is the cup product and nothing else; for one class or none it is
  zero and nothing else;
* a product of three classes is defined only if the cup products of neighbours vanish; explicit
  defining systems of three classes give its members, so that `⟨0, 0, 0⟩` contains zero and
  `⟨x, 0, 0⟩` contains every `x ⌣ t`;
* the product is natural;
* on a closed 3-manifold, the closure of a homology cylinder, a product of three classes is
  defined and does not contain zero;
* on the torus `⟨a, b⟩` is not zero and `⟨a, b, b⟩` is not defined;
* on the torus the product `⟨a, 0, 0, 0⟩` of four classes contains `a ⌣ b ≠ 0`, while
  `⟨0, a, a, 0⟩` contains zero and not `b ⌣ a`: this uses every equation of a defining system of
  four classes, those of length three with both terms of their sums.
-/

namespace AlgebraicTopology.MasseyProductSanity

universe u v

open CategoryTheory

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The class of the cup product of two cocycles of degree one. -/
theorem cup_mk_mk (α β : singularCocyclesB R X R 1) (χ : singularCocyclesB R X R 2)
    (h : (χ : singularCochain X R 2) = cochainCup (LinearMap.mul R R) 1 1 α.1 β.1) :
    cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk α : singularCohomologyB R X R 1)
        (Submodule.Quotient.mk β : singularCohomologyB R X R 1) =
      (Submodule.Quotient.mk χ : singularCohomologyB R X R 2) := by
  have e : χ = ⟨cochainCup (LinearMap.mul R R) 1 1 α.1 β.1,
      cochainCup_mem_singularCocycles _ α.2 β.2⟩ := Subtype.ext h
  rw [e]
  rfl

/-- For two classes the product is the cup product. -/
theorem isMasseyProduct_two_iff (u : Fin 2 → singularCohomologyB R X R 1)
    (m : singularCohomologyB R X R 2) :
    IsMasseyProduct u m ↔ m = cupProductB (LinearMap.mul R R) (u 0) (u 1) := by
  constructor
  · rintro ⟨a, ha, -, b, hb, rfl⟩
    obtain ⟨α, hα, hu⟩ := ha 0
    obtain ⟨β, hβ, hv⟩ := ha 1
    rw [← hu, ← hv]
    refine (cup_mk_mk α β b ?_).symm
    rw [hb, show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton, hα, hβ]
    rfl
  · rintro rfl
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (u 0)
    obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective _ (u 1)
    refine ⟨fun i _ => if i = 0 then α.1 else β.1, fun i => ?_, fun i j h1 h2 h3 => ?_,
      ⟨_, cochainCup_mem_singularCocycles (LinearMap.mul R R) α.2 β.2⟩, ?_, ?_⟩
    · fin_cases i
      · exact ⟨α, rfl, hα⟩
      · exact ⟨β, rfl, hβ⟩
    · exact absurd (⟨by omega, by omega⟩ : i = 0 ∧ j = 2) h3
    · rw [show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton]
      rfl
    · rw [← hα, ← hβ]
      exact (cup_mk_mk α β _ rfl).symm

/-- For one class or none the sum is empty. -/
theorem isMasseyProduct_iff_of_lt_two {n : ℕ} (hn : n < 2)
    (u : Fin n → singularCohomologyB R X R 1) (m : singularCohomologyB R X R 2) :
    IsMasseyProduct u m ↔ m = 0 := by
  have he : Finset.Ioo 0 n = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    simp only [Finset.mem_Ioo] at hx
    omega
  constructor
  · rintro ⟨a, -, -, b, hb, rfl⟩
    rw [he, Finset.sum_empty] at hb
    rw [show b = 0 from Subtype.ext hb]
    rfl
  · rintro rfl
    choose α hα using fun i => Submodule.Quotient.mk_surjective _ (u i)
    refine ⟨fun i _ => if h : i < n then (α ⟨i, h⟩).1 else 0,
      fun i => ⟨α i, by simp, hα i⟩, fun i j h1 h2 _ => absurd h1 (by omega), 0, ?_, rfl⟩
    rw [he, Finset.sum_empty]
    rfl

/-- An explicit defining system of three classes. -/
theorem isMasseyProduct_three (α β γ : singularCocyclesB R X R 1) (e f : singularCochain X R 1)
    (he : singularCoboundary R X R 1 e = cochainCup (LinearMap.mul R R) 1 1 α.1 β.1)
    (hf : singularCoboundary R X R 1 f = cochainCup (LinearMap.mul R R) 1 1 β.1 γ.1)
    (b : singularCocyclesB R X R 2)
    (hb : (b : singularCochain X R 2) = cochainCup (LinearMap.mul R R) 1 1 α.1 f +
      cochainCup (LinearMap.mul R R) 1 1 e γ.1) :
    IsMasseyProduct ![(Submodule.Quotient.mk α : singularCohomologyB R X R 1),
      Submodule.Quotient.mk β, Submodule.Quotient.mk γ] (Submodule.Quotient.mk b) := by
  refine ⟨fun i j => if j = i + 1 then (if i = 0 then α.1 else if i = 1 then β.1 else γ.1)
      else if i = 0 then e else f, fun i => ?_, fun i j h1 h2 h3 => ?_, b, ?_, rfl⟩
  · fin_cases i
    · exact ⟨α, rfl, rfl⟩
    · exact ⟨β, rfl, rfl⟩
    · exact ⟨γ, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3 := by omega
    · rw [show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton]
      exact he
    · rw [show Finset.Ioo 1 3 = {2} from rfl, Finset.sum_singleton]
      exact hf
  · rw [show Finset.Ioo 0 3 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
    exact hb

/-- Every `x ⌣ t` belongs to `⟨x, 0, 0⟩`: the product is a set, not one class. -/
theorem isMasseyProduct_indeterminacy (x t : singularCohomologyB R X R 1) :
    IsMasseyProduct ![x, 0, 0] (cupProductB (LinearMap.mul R R) x t) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨τ, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  exact isMasseyProduct_three α 0 0 0 τ.1 (by simp) (by simpa using mem_singularCocycles.1 τ.2)
    ⟨cochainCup (LinearMap.mul R R) 1 1 α.1 τ.1, cochainCup_mem_singularCocycles _ α.2 τ.2⟩
    (by simp)

/-- `⟨0, 0, 0⟩` contains zero. -/
theorem isMasseyProduct_zero_three :
    IsMasseyProduct ![(0 : singularCohomologyB R X R 1), 0, 0] 0 := by
  simpa using isMasseyProduct_indeterminacy (0 : singularCohomologyB R X R 1) 0

/-- If `α ⌣ β` is a coboundary, the product of the classes vanishes. -/
theorem cup_eq_zero_of_coboundary (α β : singularCocyclesB R X R 1) (e : singularCochain X R 1)
    (h : singularCoboundary R X R 1 e = cochainCup (LinearMap.mul R R) 1 1 α.1 β.1) :
    cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk α : singularCohomologyB R X R 1)
      (Submodule.Quotient.mk β : singularCohomologyB R X R 1) = 0 :=
  (cup_mk_mk α β ⟨_, cochainCup_mem_singularCocycles _ α.2 β.2⟩ rfl).trans
    (singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ.2 ⟨e, h⟩))

/-- A product of three classes needs the cup products of neighbours to vanish. -/
theorem cup_eq_zero_of_three {u : Fin 3 → singularCohomologyB R X R 1}
    {m : singularCohomologyB R X R 2} (h : IsMasseyProduct u m) :
    cupProductB (LinearMap.mul R R) (u 0) (u 1) = 0 ∧
      cupProductB (LinearMap.mul R R) (u 1) (u 2) = 0 := by
  obtain ⟨a, ha, hδ, -⟩ := h
  obtain ⟨α, hα, hu⟩ := ha 0
  obtain ⟨β, hβ, hv⟩ := ha 1
  obtain ⟨γ, hγ, hw⟩ := ha 2
  have h1 := hδ 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hδ 1 3 (by norm_num) le_rfl (by norm_num)
  rw [show Finset.Ioo 0 2 = {1} from rfl, Finset.sum_singleton] at h1
  rw [show Finset.Ioo 1 3 = {2} from rfl, Finset.sum_singleton] at h2
  constructor
  · rw [← hu, ← hv]
    refine cup_eq_zero_of_coboundary α β (a 0 2) ?_
    rw [h1, hα, hβ]
    rfl
  · rw [← hv, ← hw]
    refine cup_eq_zero_of_coboundary β γ (a 1 3) ?_
    rw [h2, hβ, hγ]
    rfl

/-- Naturality. -/
theorem isMasseyProduct_map {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    {u : Fin n → singularCohomologyB R Y R 1} {m : singularCohomologyB R Y R 2}
    (h : IsMasseyProduct u m) (f : C(X, Y)) :
    IsMasseyProduct (fun i => singularCohomologyB.map R R 1 f (u i))
      (singularCohomologyB.map R R 2 f m) := by
  obtain ⟨a, ha, hδ, b, hb, rfl⟩ := h
  refine ⟨fun i j => singularCochainMap R R 1 f (a i j), fun i => ?_, fun i j h1 h2 h3 => ?_,
    singularCocycleMap R R 2 f b, ?_, rfl⟩
  · obtain ⟨α, hα, hu⟩ := ha i
    exact ⟨singularCocycleMap R R 1 f α, congrArg (singularCochainMap R R 1 f) hα,
      congrArg (singularCohomologyB.map R R 1 f) hu⟩
  · rw [← singularCochainMap_singularCoboundary, hδ i j h1 h2 h3, map_sum]
    exact Finset.sum_congr rfl fun l _ => rfl
  · refine (congrArg (singularCochainMap R R 2 f) hb).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => rfl

/-- Every `x ⌣ t` belongs to `⟨x, 0, 0, 0⟩`. -/
theorem isMasseyProduct_four_indeterminacy (x t : singularCohomologyB R X R 1) :
    IsMasseyProduct ![x, 0, 0, 0] (cupProductB (LinearMap.mul R R) x t) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨τ, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  refine ⟨fun i j => if i = 0 ∧ j = 1 then α.1 else if i = 1 ∧ j = 4 then τ.1 else 0,
    fun i => ?_, fun i j h1 h2 h3 => ?_,
    ⟨cochainCup (LinearMap.mul R R) 1 1 α.1 τ.1, cochainCup_mem_singularCocycles _ α.2 τ.2⟩,
    ?_, (cup_mk_mk α τ _ rfl).symm⟩
  · fin_cases i
    · exact ⟨α, rfl, rfl⟩
    all_goals exact ⟨0, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 4 := by omega
    · simp [show Finset.Ioo 0 2 = {1} from rfl]
    · simp [show Finset.Ioo 1 3 = {2} from rfl]
    · simp [show Finset.Ioo 2 4 = {3} from rfl]
    · simp [show Finset.Ioo 0 3 = {1, 2} from rfl]
    · simpa [show Finset.Ioo 1 4 = {2, 3} from rfl] using mem_singularCocycles.1 τ.2
  · simp [show Finset.Ioo 0 4 = {1, 2, 3} from rfl]

section Torus

open TorusCup

/-- The two winding classes of the torus. -/
noncomputable def windClass : Fin 2 → singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1 :=
  ![Submodule.Quotient.mk ⟨windCochainOne, windCochainOne_mem⟩,
    Submodule.Quotient.mk ⟨windCochainTwo, windCochainTwo_mem⟩]

/-- No non-zero multiple of the product of the winding classes vanishes. -/
theorem zsmul_cup_ne_zero {k : ℤ} (hk : k ≠ 0) :
    k • cupProductB (LinearMap.mul ℤ ℤ) (windClass 0) (windClass 1) ≠ 0 := fun h => by
  rw [show cupProductB (LinearMap.mul ℤ ℤ) (windClass 0) (windClass 1) = Submodule.Quotient.mk
    ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainTwo,
      cochainCup_mem_singularCocycles _ windCochainOne_mem windCochainTwo_mem⟩ from rfl,
    ← singularCohomologyB.mk_zsmul, singularCohomologyB.mk_eq_zero_iff] at h
  exact smul_cup_notMem_singularCoboundaries k hk h

/-- The product of the two winding classes is not zero, and no class is both it and its
negative. -/
theorem not_isMasseyProduct_torus :
    ¬ IsMasseyProduct windClass 0 ∧
      ∀ m, IsMasseyProduct windClass m → ¬ IsMasseyProduct windClass (-m) := by
  refine ⟨fun h => ?_, fun m h h' => ?_⟩
  · exact zsmul_cup_ne_zero one_ne_zero
      ((one_zsmul _).trans ((isMasseyProduct_two_iff _ _).1 h).symm)
  · rw [isMasseyProduct_two_iff] at h h'
    rw [h] at h'
    exact zsmul_cup_ne_zero two_ne_zero ((two_zsmul _).trans (neg_eq_iff_add_eq_zero.1 h'))

/-- The product of the first class and twice the second is not defined. -/
theorem not_isMasseyProduct_torus_three (m) :
    ¬ IsMasseyProduct ![windClass 0, windClass 1, windClass 1] m := fun h =>
  zsmul_cup_ne_zero one_ne_zero ((one_zsmul _).trans (cup_eq_zero_of_three h).1)

/-- `⟨a, 0, 0⟩` has more than one member. -/
theorem isMasseyProduct_torus_two_members :
    ∃ m m', m ≠ m' ∧ IsMasseyProduct ![windClass 0, 0, 0] m ∧
      IsMasseyProduct ![windClass 0, 0, 0] m' := by
  refine ⟨_, _, fun h => zsmul_cup_ne_zero one_ne_zero ((one_zsmul _).trans (h.trans (map_zero _))),
    isMasseyProduct_indeterminacy (windClass 0) (windClass 1),
    isMasseyProduct_indeterminacy (windClass 0) 0⟩

/-- `⟨a, 0, 0, 0⟩` contains `a ⌣ b`, which is not zero. -/
theorem isMasseyProduct_torus_four :
    IsMasseyProduct ![windClass 0, 0, 0, 0]
        (cupProductB (LinearMap.mul ℤ ℤ) (windClass 0) (windClass 1)) ∧
      cupProductB (LinearMap.mul ℤ ℤ) (windClass 0) (windClass 1) ≠ 0 :=
  ⟨isMasseyProduct_four_indeterminacy _ _,
    fun h => zsmul_cup_ne_zero one_ne_zero ((one_zsmul _).trans h)⟩

/-- Two cocycles of one class agree on an edge that is a loop. -/
theorem apply_eq_of_mk_eq {α β : singularCocyclesB ℤ Torus ℤ 1}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℤ Torus ℤ 1) = Submodule.Quotient.mk β)
    (Q : ℝ × ℝ) (hQ : cover Q = base) :
    α.1 (SingularSimplex.seg cover (0, 0) Q) = β.1 (SingularSimplex.seg cover (0, 0) Q) := by
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
  have h1 := congrFun hη (SingularSimplex.seg cover (0, 0) Q)
  have e : SingularSimplex.point cover Q = SingularSimplex.point cover (0, 0) := by
    have h := point_cover_translate (0, 0) Q hQ
    rwa [Prod.mk_zero_zero, zero_add] at h
  rw [singularCoboundary_apply, Fin.sum_univ_two, SingularSimplex.δ_zero_seg,
    SingularSimplex.δ_one_seg, e] at h1
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Pi.sub_apply] at h1
  linarith

/-- The difference of the values of `φ ⌣ ψ` on the two triangles of the square. -/
theorem cup_square (φ ψ : singularCochain Torus ℤ 1) :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ ψ (SingularSimplex.tri cover (0, 0) (1, 0) (1, 1)) -
        cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ ψ (SingularSimplex.tri cover (0, 0) (0, 1) (1, 1)) =
      φ (SingularSimplex.seg cover (0, 0) (1, 0)) * ψ (SingularSimplex.seg cover (0, 0) (0, 1)) -
        φ (SingularSimplex.seg cover (0, 0) (0, 1)) *
          ψ (SingularSimplex.seg cover (0, 0) (1, 0)) := by
  have e1 : SingularSimplex.seg cover ((1 : ℝ), (0 : ℝ)) (1, 1) =
      SingularSimplex.seg cover (0, 0) (0, 1) := by
    have h := seg_cover_translate (0, 0) (0, 1) (1, 0) cover_one_zero
    simpa using h
  have e2 : SingularSimplex.seg cover ((0 : ℝ), (1 : ℝ)) (1, 1) =
      SingularSimplex.seg cover (0, 0) (1, 0) := by
    have h := seg_cover_translate (0, 0) (1, 0) (0, 1) cover_zero_one
    simpa using h
  simp only [cochainCup_one_one_apply, SingularSimplex.δ_two_tri, SingularSimplex.δ_zero_tri, e1,
    e2, LinearMap.mul_apply']

/-- In `⟨0, a, a, 0⟩` every member vanishes on the square, so `b ⌣ a` is none.  The equations of
length three make the middle cochains vanish on the edge in the direction of `b`. -/
theorem not_isMasseyProduct_torus_four :
    ¬ IsMasseyProduct
      ![(0 : singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1),
        Submodule.Quotient.mk ⟨windCochainOne, windCochainOne_mem⟩,
        Submodule.Quotient.mk ⟨windCochainOne, windCochainOne_mem⟩, 0]
      (cupProductB (LinearMap.mul ℤ ℤ)
        (Submodule.Quotient.mk ⟨windCochainTwo, windCochainTwo_mem⟩)
        (Submodule.Quotient.mk ⟨windCochainOne, windCochainOne_mem⟩)) := by
  rintro ⟨a, ha, hδ, b, hb, hm⟩
  set ex := SingularSimplex.seg cover ((0 : ℝ), (0 : ℝ)) (1, 0) with hex
  set ey := SingularSimplex.seg cover ((0 : ℝ), (0 : ℝ)) (0, 1) with hey
  have hw : windCochainOne ex = 1 ∧ windCochainOne ey = 0 ∧ windCochainTwo ex = 0 ∧
      windCochainTwo ey = 1 :=
    ⟨windCochainOne_seg _ _ cover_zero cover_one_zero 1 (by simp),
      windCochainOne_seg _ _ cover_zero cover_zero_one 0 (by simp),
      windCochainTwo_seg _ _ cover_zero cover_one_zero 0 (by simp),
      windCochainTwo_seg _ _ cover_zero cover_zero_one 1 (by simp)⟩
  obtain ⟨α, hα, h0⟩ := ha 0
  obtain ⟨β, hβ, h1⟩ := ha 1
  obtain ⟨γ, hγ, h2⟩ := ha 2
  obtain ⟨ε, hε, h3⟩ := ha 3
  have v01 : a 0 1 ex = 0 ∧ a 0 1 ey = 0 :=
    ⟨(congrFun hα ex).symm.trans
        (apply_eq_of_mk_eq (β := 0) (h0.trans singularCohomologyB.mk_zero.symm) _ cover_one_zero),
      (congrFun hα ey).symm.trans
        (apply_eq_of_mk_eq (β := 0) (h0.trans singularCohomologyB.mk_zero.symm) _ cover_zero_one)⟩
  have v34 : a 3 4 ex = 0 ∧ a 3 4 ey = 0 :=
    ⟨(congrFun hε ex).symm.trans
        (apply_eq_of_mk_eq (β := 0) (h3.trans singularCohomologyB.mk_zero.symm) _ cover_one_zero),
      (congrFun hε ey).symm.trans
        (apply_eq_of_mk_eq (β := 0) (h3.trans singularCohomologyB.mk_zero.symm) _ cover_zero_one)⟩
  have v12 : a 1 2 ex = 1 ∧ a 1 2 ey = 0 :=
    ⟨((congrFun hβ ex).symm.trans (apply_eq_of_mk_eq h1 _ cover_one_zero)).trans hw.1,
      ((congrFun hβ ey).symm.trans (apply_eq_of_mk_eq h1 _ cover_zero_one)).trans hw.2.1⟩
  have v23 : a 2 3 ex = 1 ∧ a 2 3 ey = 0 :=
    ⟨((congrFun hγ ex).symm.trans (apply_eq_of_mk_eq h2 _ cover_one_zero)).trans hw.1,
      ((congrFun hγ ey).symm.trans (apply_eq_of_mk_eq h2 _ cover_zero_one)).trans hw.2.1⟩
  have key : ∀ i j, i + 1 < j → j ≤ 4 → ¬(i = 0 ∧ j = 4) →
      ∑ l ∈ Finset.Ioo i j, (a i l ex * a l j ey - a i l ey * a l j ex) = 0 := fun i j p1 p2 p3 => by
    have hL := congrFun (hδ i j p1 p2 p3) (SingularSimplex.tri cover (0, 0) (1, 0) (1, 1))
    have hU := congrFun (hδ i j p1 p2 p3) (SingularSimplex.tri cover (0, 0) (0, 1) (1, 1))
    rw [Finset.sum_apply] at hL hU
    rw [singularCoboundary_lowerTriangle_eq] at hL
    rw [← Finset.sum_congr rfl fun l _ => cup_square (a i l) (a l j), Finset.sum_sub_distrib]
    linarith
  have k03 := key 0 3 (by norm_num) (by norm_num) (by norm_num)
  have k14 := key 1 4 (by norm_num) (by norm_num) (by norm_num)
  rw [show Finset.Ioo 0 3 = {1, 2} from rfl, Finset.sum_pair (by norm_num)] at k03
  rw [show Finset.Ioo 1 4 = {2, 3} from rfl, Finset.sum_pair (by norm_num)] at k14
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 (singularCohomologyB.mk_eq_mk_iff.1
    (hm.trans (cup_mk_mk ⟨windCochainTwo, windCochainTwo_mem⟩ ⟨windCochainOne, windCochainOne_mem⟩
      ⟨_, cochainCup_mem_singularCocycles _ windCochainTwo_mem windCochainOne_mem⟩ rfl)))
  have hL := congrFun hη (SingularSimplex.tri cover (0, 0) (1, 0) (1, 1))
  have hU := congrFun hη (SingularSimplex.tri cover (0, 0) (0, 1) (1, 1))
  rw [singularCoboundary_lowerTriangle_eq] at hL
  simp only [Pi.sub_apply, hb, show Finset.Ioo 0 4 = {1, 2, 3} from rfl,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.sum_pair (show (2 : ℕ) ≠ 3 by norm_num), Pi.add_apply] at hL hU
  have c1 := cup_square (a 0 1) (a 1 4)
  have c2 := cup_square (a 0 2) (a 2 4)
  have c3 := cup_square (a 0 3) (a 3 4)
  have c4 := cup_square windCochainTwo windCochainOne
  simp only [← hex, ← hey, v01.1, v01.2, v12.1, v12.2, v23.1, v23.2, v34.1, v34.2, hw.1, hw.2.1,
    hw.2.2.1, hw.2.2.2, mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_add]
    at k03 k14 c1 c2 c3 c4
  have y02 : a 0 2 ey = 0 := by linarith
  rw [y02, k14, mul_zero, zero_mul] at c2
  linarith

/-- A cochain whose coboundary is the square of the first winding cochain. -/
theorem exists_coboundary_eq_windCochainOne_sq :
    ∃ q : singularCochain Torus ℤ 1, singularCoboundary ℤ Torus ℤ 1 q =
      cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainOne := by
  refine ⟨fun e => -(windCochainOne e * (windCochainOne e - 1) / 2), funext fun s => ?_⟩
  have h := congrFun (mem_singularCocycles.1 windCochainOne_mem) s
  rw [singularCoboundary_one_apply] at h ⊢
  rw [cochainCup_one_one_apply, LinearMap.mul_apply']
  generalize windCochainOne ((TopCat.toSSet.obj (TopCat.of Torus)).δ 0 s) = x at h ⊢
  generalize windCochainOne ((TopCat.toSSet.obj (TopCat.of Torus)).δ 1 s) = z at h ⊢
  generalize windCochainOne ((TopCat.toSSet.obj (TopCat.of Torus)).δ 2 s) = y at h ⊢
  obtain rfl : z = x + y := by simp only [Pi.zero_apply] at h; linarith
  rw [show (x + y) * (x + y - 1) = x * (x - 1) + y * (y - 1) + 2 * (y * x) by ring,
    Int.add_mul_ediv_left _ _ two_ne_zero,
    Int.add_ediv_of_dvd_left (even_iff_two_dvd.1 (Int.even_mul_pred_self x))]
  ring

/-- `⟨0, a, a, 0⟩` is defined: it contains zero. -/
theorem isMasseyProduct_torus_four_zero :
    IsMasseyProduct ![0, windClass 0, windClass 0, 0] 0 := by
  obtain ⟨q, hq⟩ := exists_coboundary_eq_windCochainOne_sq
  refine ⟨fun i j => if j = i + 1 then (if i = 1 ∨ i = 2 then windCochainOne else 0)
      else if i = 1 ∧ j = 3 then q else 0, fun i => ?_, fun i j h1 h2 h3 => ?_, 0, ?_, rfl⟩
  · fin_cases i
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 4 := by omega
    · simp [show Finset.Ioo 0 2 = {1} from rfl]
    · simpa [show Finset.Ioo 1 3 = {2} from rfl] using hq
    · simp [show Finset.Ioo 2 4 = {3} from rfl]
    · simp [show Finset.Ioo 0 3 = {1, 2} from rfl]
    · simp [show Finset.Ioo 1 4 = {2, 3} from rfl]
  · simp [show Finset.Ioo 0 4 = {1, 2, 3} from rfl]

end Torus

section Threefold

/-- On the closure of the cylinder of the twist along the boundary of the holed torus, which is a
closed 3-manifold, some product of three classes is defined and does not contain zero. -/
theorem exists_isMasseyProduct_three_ne_zero :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (U : Fin 3 → singularCohomologyB ℤ Y ℤ 1),
      (∃ m, IsMasseyProduct U m) ∧ ¬IsMasseyProduct U 0 := by
  obtain ⟨S, M, ω, u, c, -, -, ⟨a, U, m, w, hU, hm, hw, -⟩, h⟩ :=
    HomologyCylinder.exists_masseySet_three_eq_one
  refine ⟨M.Closure, inferInstance, U, ⟨m, hm⟩, fun h0 => ?_⟩
  have h1 := h 0 ⟨U, 0, w, hU, h0, hw, CapProductSanity.isCapProduct_zero_left_iff.2 (map_zero _)⟩
  rw [map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

end Threefold

end AlgebraicTopology.MasseyProductSanity
