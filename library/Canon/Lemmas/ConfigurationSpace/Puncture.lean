/-
Cohomology of the complement of a section of a plane bundle chart.
-/
import Canon.Lemmas.ConfigurationSpace.CircleClass
import Mathlib.Analysis.Complex.Basic

/-!
# Removing a section

A puncture datum on a map `p : T → X` is a function `f : T → ℂ` whose zero set lies in an open
set that `p` and `f` identify with `X × D`, `D` the open unit disc, up to a non-vanishing factor
on `X`.  The complement `V` of the zero set then has, in degree `m + 1`, the classes `a + b ⌣ ω`,
with `a` restricted from `T`, `b` pulled back from `Hᵐ(X)` and `ω` the class of the direction of
`f`; the pair `(a, b)` is unique.  In degree zero `V` and `T` agree.

## Main results

* `AlgebraicTopology.PunctureDatum.exists_eq`: existence of the decomposition.
* `AlgebraicTopology.PunctureDatum.eq_zero`: uniqueness of the decomposition.
* `AlgebraicTopology.PunctureDatum.bijective_zero`: degree zero.
-/

universe w

open CategoryTheory Simplicial Opposite Metric

noncomputable section

namespace AlgebraicTopology

/-- A map to `X` with a function whose zeros form a section, together with an open tubular
neighbourhood of that section. -/
structure PunctureDatum (X T : Type) [TopologicalSpace X] [TopologicalSpace T] where
  /-- The map to the base. -/
  proj : C(T, X)
  /-- The function that vanishes on the section. -/
  coord : C(T, ℂ)
  /-- The parametrisation of the neighbourhood. -/
  chart : C(X × ball (0 : ℂ) 1, T)
  /-- The factor between the disc and the function. -/
  scale : C(X, ℂ)
  /-- The factor has no zero. -/
  scale_ne : ∀ x, scale x ≠ 0
  /-- The neighbourhood is open. -/
  isOpen_range : IsOpen (Set.range chart)
  /-- The parametrisation lies over the base. -/
  proj_chart : ∀ q, proj (chart q) = q.1
  /-- The function is linear in the disc. -/
  coord_chart : ∀ q, coord (chart q) = scale q.1 * (q.2 : ℂ)
  /-- All zeros lie in the neighbourhood. -/
  mem_range : ∀ t, coord t = 0 → t ∈ Set.range chart

namespace PunctureDatum

variable (R : Type w) [CommRing R] {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  (P : PunctureDatum X T)

/-- The complement of the section. -/
abbrev complement : Set T := {t | P.coord t ≠ 0}

/-- The neighbourhood of the section. -/
abbrev nbhd : Set T := Set.range P.chart

/-- The complement of the section is open. -/
theorem isOpen_complement : IsOpen P.complement :=
  isOpen_ne_fun P.coord.continuous continuous_const

/-- The neighbourhood and the complement cover the space. -/
theorem nbhd_union_complement : P.nbhd ∪ P.complement = Set.univ :=
  Set.eq_univ_iff_forall.2 fun t => by
    by_cases h : P.coord t = 0
    · exact Or.inl (P.mem_range t h)
    · exact Or.inr h

/-- The function has no zero on the complement. -/
theorem coord_ne (t : P.complement) : P.coord.comp (subsetInclusion P.complement) t ≠ 0 :=
  t.2

/-- The class of the direction of the function on the complement of its zeros. -/
def puncClass : singularCohomologyB R P.complement R 1 :=
  directionClass R (P.coord.comp (subsetInclusion P.complement)) P.coord_ne

/-- The point of the disc of a point of the neighbourhood. -/
theorem chart_eq {t : T} (ht : t ∈ P.nbhd) :
    ∃ h : P.coord t / P.scale (P.proj t) ∈ ball (0 : ℂ) 1,
      P.chart (P.proj t, ⟨_, h⟩) = t := by
  obtain ⟨q, rfl⟩ := ht
  have e : P.coord (P.chart q) / P.scale (P.proj (P.chart q)) = q.2 := by
    rw [P.proj_chart, P.coord_chart, mul_div_cancel_left₀ _ (P.scale_ne _)]
  exact ⟨e ▸ q.2.2, congrArg P.chart (Prod.ext (P.proj_chart q) (Subtype.ext e))⟩

/-- The disc coordinate on the neighbourhood. -/
def discCoord : C(P.nbhd, ball (0 : ℂ) 1) where
  toFun t := ⟨P.coord t / P.scale (P.proj t), (P.chart_eq t.2).1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (P.coord.continuous.comp continuous_subtype_val).div
      (P.scale.continuous.comp (P.proj.continuous.comp continuous_subtype_val))
      (fun t => P.scale_ne _)

/-- The chart undoes the disc coordinate. -/
theorem chart_discCoord (t : P.nbhd) : P.chart (P.proj t, P.discCoord t) = t :=
  (P.chart_eq t.2).2

/-- The zero section of the neighbourhood. -/
def zeroSection : C(X, P.nbhd) :=
  ⟨fun x => ⟨P.chart (x, ⟨0, mem_ball_self one_pos⟩), ⟨_, rfl⟩⟩, by fun_prop⟩

/-- The classes of the neighbourhood come from the base. -/
theorem eq_map_proj_nbhd (n : ℕ) (γ : singularCohomologyB R P.nbhd R n) :
    singularCohomologyB.map R R n (P.proj.comp (subsetInclusion P.nbhd))
      (singularCohomologyB.map R R n P.zeroSection γ) = γ := by
  rw [singularCohomologyB.map_map]
  refine (singularCohomologyB.map_apply_eq_of_homotopic n ?_ γ).trans
    (LinearMap.congr_fun (singularCohomologyB.map_id R R n) γ)
  have hb : ∀ q : unitInterval × P.nbhd,
      (q.1 : ℝ) • (P.discCoord q.2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro q
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg q.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans_lt
      (mem_ball_zero_iff.1 (P.discCoord q.2).2)
  refine ⟨{ toFun := fun q => ⟨P.chart (P.proj q.2.1, ⟨_, hb q⟩), ⟨_, rfl⟩⟩
            continuous_toFun := by
              refine Continuous.subtype_mk ((map_continuous P.chart).comp (Continuous.prodMk
                ((map_continuous P.proj).comp (continuous_subtype_val.comp continuous_snd))
                (Continuous.subtype_mk ?_ _))) _
              exact (continuous_subtype_val.comp continuous_fst).smul
                (continuous_subtype_val.comp ((map_continuous P.discCoord).comp continuous_snd))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_ }⟩
  · refine Subtype.ext (congrArg P.chart (Prod.ext rfl (Subtype.ext ?_)))
    simp
  · refine Subtype.ext (Eq.trans ?_ (P.chart_discCoord t))
    refine congrArg P.chart (Prod.ext rfl (Subtype.ext ?_))
    simp

/-- The point of the disc of radius one half over a point of the circle. -/
def halfPoint : C(Circle, ball (0 : ℂ) 1) :=
  ⟨fun z => ⟨(1 / 2 : ℂ) * z, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe]; norm_num⟩, by fun_prop⟩

/-- The circle bundle in the overlap. -/
def circleIncl : C(X × Circle, ↥(P.nbhd ∩ P.complement)) :=
  ⟨fun q => ⟨P.chart (q.1, halfPoint q.2), ⟨_, rfl⟩, by
    simp [P.coord_chart, halfPoint, P.scale_ne, Circle.coe_ne_zero]⟩, by fun_prop⟩

/-- The disc coordinate on the overlap. -/
def overlapCoord : C(↥(P.nbhd ∩ P.complement), ℂ) :=
  (⟨fun v => (v : ℂ), continuous_subtype_val⟩ : C(ball (0 : ℂ) 1, ℂ)).comp
    (P.discCoord.comp (inclusionMap Set.inter_subset_left))

/-- The disc coordinate has no zero on the overlap. -/
theorem overlapCoord_ne (t : ↥(P.nbhd ∩ P.complement)) : P.overlapCoord t ≠ 0 :=
  div_ne_zero t.2.2 (P.scale_ne _)

/-- The overlap retracts onto the circle bundle: pulling back to it is injective. -/
theorem circleIncl_injective (n : ℕ) :
    Function.Injective (singularCohomologyB.map R R n P.circleIncl) := by
  let k : C(↥(P.nbhd ∩ P.complement), X × Circle) :=
    (P.proj.comp (subsetInclusion _)).prodMk (Circle.unitDirection P.overlapCoord P.overlapCoord_ne)
  have h : ∀ a, singularCohomologyB.map R R n k (singularCohomologyB.map R R n P.circleIncl a) =
      a := by
    intro a
    rw [singularCohomologyB.map_map]
    refine (singularCohomologyB.map_apply_eq_of_homotopic n ?_ a).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id R R n) a)
    let c : C(unitInterval × ↥(P.nbhd ∩ P.complement), ℝ) :=
      ⟨fun q => (1 - (q.1 : ℝ)) / (2 * ‖P.overlapCoord q.2‖) + q.1, by
        refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_) (by fun_prop)
        simpa using P.overlapCoord_ne q.2⟩
    have hc : ∀ q, 0 < c q := by
      intro q
      have h1 : 0 < 2 * ‖P.overlapCoord q.2‖ :=
        mul_pos two_pos (norm_pos_iff.2 (P.overlapCoord_ne q.2))
      rcases q.1.2.2.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.2 h) h1) q.1.2.1
      · simp [c, h]
    have hb : ∀ q, c q • P.overlapCoord q.2 ∈ ball (0 : ℂ) 1 := by
      intro q
      have hv : ‖P.overlapCoord q.2‖ < 1 := mem_ball_zero_iff.1
        (P.discCoord (inclusionMap Set.inter_subset_left q.2)).2
      have h0 : 0 < ‖P.overlapCoord q.2‖ := norm_pos_iff.2 (P.overlapCoord_ne q.2)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hc q).le]
      have e : c q * ‖P.overlapCoord q.2‖ =
          (1 - (q.1 : ℝ)) * (1 / 2) + q.1 * ‖P.overlapCoord q.2‖ := by
        simp only [c, ContinuousMap.coe_mk]
        field_simp
      rw [e]
      rcases q.1.2.1.lt_or_eq with h | h
      · nlinarith [mul_lt_mul_of_pos_left hv h, q.1.2.2]
      · rw [← h]; norm_num
    refine ⟨{ toFun := fun q => ⟨P.chart (P.proj q.2.1, ⟨c q • P.overlapCoord q.2, hb q⟩),
                ⟨_, rfl⟩, ?_⟩
              continuous_toFun := by
                refine Continuous.subtype_mk ((map_continuous P.chart).comp (Continuous.prodMk
                  ((map_continuous P.proj).comp (continuous_subtype_val.comp continuous_snd))
                  (Continuous.subtype_mk ?_ _))) _
                exact (map_continuous c).smul ((map_continuous P.overlapCoord).comp continuous_snd)
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_ }⟩
    · simpa [P.coord_chart, P.scale_ne] using ⟨(hc q).ne', P.overlapCoord_ne q.2⟩
    · refine Subtype.ext (congrArg P.chart (Prod.ext rfl (Subtype.ext ?_)))
      simp [c, halfPoint, k, Circle.coe_unitDirection, Complex.real_smul]
      ring
    · refine Subtype.ext (Eq.trans ?_ (P.chart_discCoord (inclusionMap Set.inter_subset_left t)))
      refine congrArg P.chart (Prod.ext rfl (Subtype.ext ?_))
      simp [c, overlapCoord]
  exact fun a b e => (h a).symm.trans ((congrArg _ e).trans (h b))

/-- The class of the function on the circle bundle is the class of the factor plus the class of
the circle. -/
theorem map_circleIncl_puncClass :
    singularCohomologyB.map R R 1 ((inclusionMap Set.inter_subset_right).comp P.circleIncl)
        (P.puncClass R) =
      singularCohomologyB.map R R 1 (prodProjFst X Circle) (directionClass R P.scale P.scale_ne) +
        singularCohomologyB.map R R 1 (prodProjSnd X Circle) (circleGenerator R) := by
  let h : C(X × Circle, ℂ) := ⟨fun q => (1 / 2 : ℂ) * q.2, by fun_prop⟩
  have hh : ∀ q, h q ≠ 0 := fun q => mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
  have e : Circle.unitDirection h hh = prodProjSnd X Circle := by
    refine ContinuousMap.ext fun q => Circle.ext ?_
    rw [Circle.coe_unitDirection]
    have hn : ‖h q‖ = 1 / 2 := by
      show ‖(1 / 2 : ℂ) * q.2‖ = 1 / 2
      rw [norm_mul, Circle.norm_coe]; norm_num
    rw [hn]
    show (1 / 2 : ℂ) * (q.2 : ℂ) / ((1 / 2 : ℝ) : ℂ) = q.2
    push_cast
    field_simp
  rw [puncClass, map_directionClass, map_directionClass, ← e]
  refine Eq.trans (directionClass_congr R fun q => ?_)
    (directionClass_mul R (P.scale.comp (prodProjFst X Circle)) h (fun q => P.scale_ne _) hh)
  exact P.coord_chart (q.1, halfPoint q.2)

/-- The restriction to the circle bundle of a class of the neighbourhood. -/
theorem map_circleIncl_nbhd (n : ℕ) (γ : singularCohomologyB R P.nbhd R n) :
    singularCohomologyB.map R R n P.circleIncl
        (singularCohomologyB.map R R n (inclusionMap Set.inter_subset_left) γ) =
      singularCohomologyB.map R R n (prodProjFst X Circle)
        (singularCohomologyB.map R R n P.zeroSection γ) := by
  conv_lhs => rw [← P.eq_map_proj_nbhd R n γ]
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
  refine congrArg (fun φ => singularCohomologyB.map R R n φ _) ?_
  exact ContinuousMap.ext fun q => P.proj_chart _

/-- The restriction to the circle bundle of a product of a class of the base and the class of
the function. -/
theorem map_circleIncl_cup (m : ℕ) (b : singularCohomologyB R X R m) :
    singularCohomologyB.map R R (m + 1) P.circleIncl
        (singularCohomologyB.map R R (m + 1) (inclusionMap Set.inter_subset_right)
          (cupProductB (LinearMap.mul R R)
            (singularCohomologyB.map R R m (P.proj.comp (subsetInclusion P.complement)) b)
            (P.puncClass R))) =
      singularCohomologyB.map R R (m + 1) (prodProjFst X Circle)
          (cupProductB (LinearMap.mul R R) b (directionClass R P.scale P.scale_ne)) +
        cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R m (prodProjFst X Circle) b)
          (singularCohomologyB.map R R 1 (prodProjSnd X Circle) (circleGenerator R)) := by
  rw [singularCohomologyB.map_map, singularCohomologyB.map_cupProductB,
    P.map_circleIncl_puncClass R, singularCohomologyB.map_map, map_add,
    singularCohomologyB.map_cupProductB]
  have e : (P.proj.comp (subsetInclusion P.complement)).comp
      ((inclusionMap Set.inter_subset_right).comp P.circleIncl) = prodProjFst X Circle :=
    ContinuousMap.ext fun q => P.proj_chart _
  rw [e]

/-- A class of the base that vanishes on the circle bundle is zero. -/
theorem eq_zero_of_map_fst (n : ℕ) (a : singularCohomologyB R X R n)
    (h : singularCohomologyB.map R R n (prodProjFst X Circle) a = 0) : a = 0 := by
  have e := congrArg (singularCohomologyB.map R R n (prodSection X (1 : Circle))) h
  rw [singularCohomologyB.map_map, map_zero] at e
  exact (LinearMap.congr_fun (singularCohomologyB.map_id R R n) a).symm.trans e

/-- Every class of the overlap is a sum of restrictions from the two sets. -/
theorem overlap_surjective (k : ℕ) (g : singularCohomologyB R ↥(P.nbhd ∩ P.complement) R k) :
    ∃ (α : singularCohomologyB R P.nbhd R k) (β : singularCohomologyB R P.complement R k),
      singularCohomologyB.map R R k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R R k (inclusionMap Set.inter_subset_right) β = g := by
  have hg := isSphereClass_circleGenerator R 1
  cases k with
  | zero =>
    obtain ⟨α, hα⟩ := hg.low X 0 one_pos (singularCohomologyB.map R R 0 P.circleIncl g)
    refine ⟨singularCohomologyB.map R R 0 (P.proj.comp (subsetInclusion P.nbhd)) α, 0,
      P.circleIncl_injective R 0 ?_⟩
    rw [map_zero, add_zero, singularCohomologyB.map_map, singularCohomologyB.map_map, ← hα]
    exact congrArg (fun φ => singularCohomologyB.map R R 0 φ α)
      (ContinuousMap.ext fun q => P.proj_chart _)
  | succ m =>
    obtain ⟨α, β, h⟩ := hg.exists_eq X m (singularCohomologyB.map R R (m + 1) P.circleIncl g)
    refine ⟨singularCohomologyB.map R R (m + 1) (P.proj.comp (subsetInclusion P.nbhd))
        (α - cupProductB (LinearMap.mul R R) β (directionClass R P.scale P.scale_ne)),
      cupProductB (LinearMap.mul R R)
        (singularCohomologyB.map R R m (P.proj.comp (subsetInclusion P.complement)) β)
        (P.puncClass R), P.circleIncl_injective R (m + 1) ?_⟩
    rw [map_add, P.map_circleIncl_cup R, ← h, singularCohomologyB.map_map,
      singularCohomologyB.map_map]
    have e : (P.proj.comp (subsetInclusion P.nbhd)).comp
        ((inclusionMap Set.inter_subset_left).comp P.circleIncl) = prodProjFst X Circle :=
      ContinuousMap.ext fun q => P.proj_chart _
    rw [e, map_sub]
    abel

/-- **Existence.**  Every class of degree `m + 1` of the complement is a class of the whole
space plus a class of the base times the class of the function. -/
theorem exists_eq (m : ℕ) (γ : singularCohomologyB R P.complement R (m + 1)) :
    ∃ (a : singularCohomologyB R T R (m + 1)) (b : singularCohomologyB R X R m),
      singularCohomologyB.map R R (m + 1) (subsetInclusion P.complement) a +
        cupProductB (LinearMap.mul R R)
          (singularCohomologyB.map R R m (P.proj.comp (subsetInclusion P.complement)) b)
          (P.puncClass R) = γ := by
  obtain ⟨α, β, h⟩ := (isSphereClass_circleGenerator R 1).exists_eq X m
    (singularCohomologyB.map R R (m + 1) P.circleIncl
      (singularCohomologyB.map R R (m + 1) (inclusionMap Set.inter_subset_right) γ))
  refine (singularCohomologyB.exists_map_eq_of_openCover P.isOpen_range
    P.isOpen_complement P.nbhd_union_complement
    (singularCohomologyB.map R R (m + 1) (P.proj.comp (subsetInclusion P.nbhd))
      (α - cupProductB (LinearMap.mul R R) β (directionClass R P.scale P.scale_ne)))
    (γ - cupProductB (LinearMap.mul R R)
      (singularCohomologyB.map R R m (P.proj.comp (subsetInclusion P.complement)) β)
      (P.puncClass R)) ?_).elim fun a ha => ⟨a, β, by rw [ha.2, sub_add_cancel]⟩
  refine P.circleIncl_injective R (m + 1) ?_
  simp only [map_sub]
  rw [P.map_circleIncl_cup R, ← h]
  simp only [singularCohomologyB.map_map, ContinuousMap.comp_assoc]
  have e : (P.proj.comp (subsetInclusion P.nbhd)).comp
      ((inclusionMap Set.inter_subset_left).comp P.circleIncl) = prodProjFst X Circle :=
    ContinuousMap.ext fun q => P.proj_chart _
  simp only [ContinuousMap.comp_assoc] at e
  rw [e]
  abel

/-- **Uniqueness.**  A class of the whole space and a class of the base whose combination
vanishes on the complement are both zero. -/
theorem eq_zero (m : ℕ) (a : singularCohomologyB R T R (m + 1)) (b : singularCohomologyB R X R m)
    (h : singularCohomologyB.map R R (m + 1) (subsetInclusion P.complement) a +
      cupProductB (LinearMap.mul R R)
        (singularCohomologyB.map R R m (P.proj.comp (subsetInclusion P.complement)) b)
        (P.puncClass R) = 0) : a = 0 ∧ b = 0 := by
  set aU := singularCohomologyB.map R R (m + 1) (subsetInclusion P.nbhd) a with haU
  have hres : singularCohomologyB.map R R (m + 1) (inclusionMap Set.inter_subset_right)
        (singularCohomologyB.map R R (m + 1) (subsetInclusion P.complement) a) =
      (singularCohomologyB.map R R (m + 1) (inclusionMap Set.inter_subset_left) aU :
        singularCohomologyB R ↥(P.nbhd ∩ P.complement) R (m + 1)) := by
    rw [haU, singularCohomologyB.map_map, singularCohomologyB.map_map]
    rfl
  have h' := congrArg (fun z => singularCohomologyB.map R R (m + 1) P.circleIncl
    (singularCohomologyB.map R R (m + 1) (inclusionMap Set.inter_subset_right) z)) h
  simp only [map_add, map_zero] at h'
  rw [P.map_circleIncl_cup R, hres, P.map_circleIncl_nbhd R, ← add_assoc, ← map_add] at h'
  have hb : b = 0 := (isSphereClass_circleGenerator R 1).unique X m _ b h'
  subst hb
  simp only [map_zero, LinearMap.zero_apply, add_zero] at h h'
  have h0 := eq_zero_of_map_fst R _ _ h'
  have hU : aU = 0 := by rw [← P.eq_map_proj_nbhd R (m + 1) aU, h0, map_zero]
  exact ⟨singularCohomologyB.eq_zero_of_openCover P.isOpen_range P.isOpen_complement
    P.nbhd_union_complement (P.overlap_surjective R m) a hU h, rfl⟩

/-- **Degree zero.**  Restriction to the complement is bijective in degree zero. -/
theorem bijective_zero :
    Function.Bijective
      (singularCohomologyB.map R R 0 (subsetInclusion P.complement) :
        singularCohomologyB R T R 0 → singularCohomologyB R P.complement R 0) := by
  constructor
  · intro a a' h
    refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_openCover_zero P.isOpen_range
      P.isOpen_complement P.nbhd_union_complement _ ?_ (by rw [map_sub]; exact sub_eq_zero.2 h))
    rw [← P.eq_map_proj_nbhd R 0
      (singularCohomologyB.map R R 0 (subsetInclusion P.nbhd) (a - a'))]
    rw [eq_zero_of_map_fst R 0 (singularCohomologyB.map R R 0 P.zeroSection
      (singularCohomologyB.map R R 0 (subsetInclusion P.nbhd) (a - a'))) ?_, map_zero]
    rw [← P.map_circleIncl_nbhd R]
    have e : (subsetInclusion P.nbhd).comp
        (inclusionMap Set.inter_subset_left : C(↥(P.nbhd ∩ P.complement), P.nbhd)) =
        (subsetInclusion P.complement).comp (inclusionMap Set.inter_subset_right) := rfl
    rw [singularCohomologyB.map_map _ (subsetInclusion P.nbhd), e, ← singularCohomologyB.map_map,
      map_sub, h, sub_self, map_zero, map_zero]
  · intro γ
    obtain ⟨α, hα⟩ := (isSphereClass_circleGenerator R 1).low X 0 one_pos
      (singularCohomologyB.map R R 0 P.circleIncl
        (singularCohomologyB.map R R 0 (inclusionMap Set.inter_subset_right) γ))
    refine (singularCohomologyB.exists_map_eq_of_openCover P.isOpen_range
      P.isOpen_complement P.nbhd_union_complement
      (singularCohomologyB.map R R 0 (P.proj.comp (subsetInclusion P.nbhd)) α) γ ?_).elim
      fun a ha => ⟨a, ha.2⟩
    refine P.circleIncl_injective R 0 ?_
    rw [← hα, singularCohomologyB.map_map, singularCohomologyB.map_map]
    exact congrArg (fun φ => singularCohomologyB.map R R 0 φ α)
      (ContinuousMap.ext fun q => P.proj_chart _)

end PunctureDatum

end AlgebraicTopology
