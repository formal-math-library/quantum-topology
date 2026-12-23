/-
Cohomology of the product with the plane minus finitely many disjoint sections.
-/
import Canon.Lemmas.ConfigurationSpace.Puncture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The plane bundle minus finitely many disjoint sections

For continuous functions `s j : X → ℂ`, no two of which agree at a point, the space of the
`(x, w)` with `w ≠ s j x` for every `j` has, over the cohomology of `X`, the free basis given by
`1` and the classes `ω j` of the directions of `w - s j x`.  This is the Leray–Hirsch statement
for this bundle, proved by removing one section after the other.

## Main results

* `AlgebraicTopology.AvoidSections.bijective_avoidSum`: positive degrees.
* `AlgebraicTopology.AvoidSections.bijective_zero`: degree zero.
-/

universe w

open CategoryTheory Simplicial Opposite Metric

noncomputable section

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The points of `X × ℂ` off all the given sections. -/
abbrev AvoidSections (s : Fin m → C(X, ℂ)) : Type :=
  {q : X × ℂ // ∀ j, q.2 ≠ s j q.1}

namespace AvoidSections

/-- The projection to the base. -/
def proj (s : Fin m → C(X, ℂ)) : C(AvoidSections s, X) :=
  ⟨fun q => q.1.1, by fun_prop⟩

/-- The difference with a section. -/
def diff (s : Fin m → C(X, ℂ)) (j : Fin m) : C(AvoidSections s, ℂ) :=
  ⟨fun q => q.1.2 - s j q.1.1, by fun_prop⟩

/-- The difference with a section has no zero. -/
theorem diff_ne (s : Fin m → C(X, ℂ)) (j : Fin m) (q : AvoidSections s) : diff s j q ≠ 0 :=
  sub_ne_zero.2 (q.2 j)

/-- The class of the direction of the difference with a section. -/
def cls (s : Fin m → C(X, ℂ)) (j : Fin m) : singularCohomologyB R (AvoidSections s) R 1 :=
  directionClass R (diff s j) (diff_ne s j)

/-- The combination of a class of the base in degree `k + 1` and classes of the base in degree
`k`, one for each section. -/
def avoidSum (s : Fin m → C(X, ℂ)) (k : ℕ)
    (ab : singularCohomologyB R X R (k + 1) × (Fin m → singularCohomologyB R X R k)) :
    singularCohomologyB R (AvoidSections s) R (k + 1) :=
  singularCohomologyB.map R R (k + 1) (proj s) ab.1 +
    ∑ j, cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R k (proj s) (ab.2 j))
      (cls R s j)

variable (s : Fin (m + 1) → C(X, ℂ))

/-- The first sections. -/
abbrev init : Fin m → C(X, ℂ) := fun j => s j.castSucc

/-- Forgetting the last section. -/
def forget : C(AvoidSections s, AvoidSections (init s)) :=
  ⟨fun q => ⟨q.1, fun j => q.2 j.castSucc⟩, by fun_prop⟩

/-- The radius of a tube about the last section that misses the other sections. -/
def radius : C(X, ℝ) :=
  ⟨fun x => ∏ j : Fin m, min 1 ‖init s j x - s (Fin.last m) x‖, by fun_prop⟩

variable {s}

/-- The radius is positive. -/
theorem radius_pos (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x) (x : X) : 0 < radius s x := by
  show 0 < ∏ j : Fin m, min 1 ‖init s j x - s (Fin.last m) x‖
  exact Finset.prod_pos fun j _ => lt_min one_pos
    (norm_pos_iff.2 (sub_ne_zero.2 (hs _ _ (Fin.castSucc_lt_last j).ne x)))

/-- The radius is at most the distance to another section. -/
theorem radius_le (x : X) (j : Fin m) :
    radius s x ≤ ‖init s j x - s (Fin.last m) x‖ := by
  show ∏ i : Fin m, min 1 ‖init s i x - s (Fin.last m) x‖ ≤ _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  refine (mul_le_of_le_one_right (le_min zero_le_one (norm_nonneg _)) ?_).trans (min_le_right _ _)
  exact Finset.prod_le_one (fun i _ => le_min zero_le_one (norm_nonneg _))
    fun i _ => min_le_left _ _

variable (s) in
/-- Removing the last section from the space that avoids the others. -/
def datum (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x) :
    PunctureDatum X (AvoidSections (init s)) where
  proj := proj (init s)
  coord := ⟨fun q => q.1.2 - s (Fin.last m) q.1.1, by fun_prop⟩
  chart := ⟨fun q => ⟨(q.1, s (Fin.last m) q.1 + radius s q.1 * q.2), fun j h => by
      have h1 : ‖(radius s q.1 : ℂ) * q.2‖ < radius s q.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_pos hs _).le]
        exact mul_lt_of_lt_one_right (radius_pos hs _) (mem_ball_zero_iff.1 q.2.2)
      refine (h1.trans_le (radius_le q.1 j)).ne ?_
      rw [← h, add_sub_cancel_left]⟩, by fun_prop⟩
  scale := ⟨fun x => (radius s x : ℂ), by fun_prop⟩
  scale_ne x := Complex.ofReal_ne_zero.2 (radius_pos hs x).ne'
  isOpen_range := by
    have e : IsOpen ({q | ‖q.1.2 - s (Fin.last m) q.1.1‖ < radius s q.1.1} :
        Set (AvoidSections (init s))) :=
      isOpen_lt (by fun_prop) (by fun_prop)
    convert e using 1
    refine Set.ext fun q => ⟨?_, fun h => ?_⟩
    · rintro ⟨⟨x, v⟩, rfl⟩
      show ‖s (Fin.last m) x + (radius s x : ℂ) * v - s (Fin.last m) x‖ < radius s x
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (radius_pos hs _).le]
      exact mul_lt_of_lt_one_right (radius_pos hs _) (mem_ball_zero_iff.1 v.2)
    · have hr := radius_pos hs q.1.1
      refine ⟨(q.1.1, ⟨(q.1.2 - s (Fin.last m) q.1.1) / radius s q.1.1, ?_⟩),
        Subtype.ext (Prod.ext rfl ?_)⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_one hr]
        exact h
      · show s (Fin.last m) q.1.1 + (radius s q.1.1 : ℂ) *
          ((q.1.2 - s (Fin.last m) q.1.1) / radius s q.1.1) = q.1.2
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
  proj_chart _ := rfl
  coord_chart _ := add_sub_cancel_left _ _
  mem_range q h := by
    have hr := radius_pos hs q.1.1
    refine ⟨(q.1.1, ⟨0, mem_ball_self one_pos⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    show s (Fin.last m) q.1.1 + (radius s q.1.1 : ℂ) * 0 = q.1.2
    rw [mul_zero, add_zero]
    exact (sub_eq_zero.1 h).symm

variable (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x)

/-- The avoiding space as the complement of the last section. -/
def toComplement : C(AvoidSections s, (datum s hs).complement) :=
  ⟨fun q => ⟨forget s q, sub_ne_zero.2 (q.2 (Fin.last m))⟩, by fun_prop⟩

/-- The complement of the last section as the avoiding space. -/
def ofComplement : C((datum s hs).complement, AvoidSections s) :=
  ⟨fun q => ⟨q.1.1, fun j => Fin.lastCases (sub_ne_zero.1 q.2) q.1.2 j⟩, by fun_prop⟩

/-- Pulling back to the avoiding space is bijective. -/
theorem bijective_toComplement (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n (toComplement hs)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨singularCohomologyB.map R R n (ofComplement hs), fun a => ?_, fun a => ?_⟩
  all_goals rw [singularCohomologyB.map_map]
  all_goals exact LinearMap.congr_fun (singularCohomologyB.map_id R R n) a

/-- The combination for all sections, from the one for the first sections and the last class. -/
theorem map_toComplement_eq (k : ℕ) (a : singularCohomologyB R X R (k + 1))
    (b : Fin (m + 1) → singularCohomologyB R X R k) :
    singularCohomologyB.map R R (k + 1) (toComplement hs)
      (singularCohomologyB.map R R (k + 1) (subsetInclusion (datum s hs).complement)
          (avoidSum R (init s) k (a, fun j => b j.castSucc)) +
        cupProductB (LinearMap.mul R R)
          (singularCohomologyB.map R R k
            ((datum s hs).proj.comp (subsetInclusion (datum s hs).complement)) (b (Fin.last m)))
          ((datum s hs).puncClass R)) =
      avoidSum R s k (a, b) := by
  rw [avoidSum, avoidSum, Fin.sum_univ_castSucc]
  simp only [map_add, map_sum, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
    cls, PunctureDatum.puncClass, map_directionClass]
  rw [add_assoc]
  rfl

include hs in
/-- The step of the induction in positive degrees. -/
theorem bijective_avoidSum_succ (k : ℕ)
    (ih : Function.Bijective (avoidSum R (init s) k)) : Function.Bijective (avoidSum R s k) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [← map_toComplement_eq R hs, ← map_toComplement_eq R hs] at h
    have h' := (bijective_toComplement R hs (k + 1)).1 h
    set A := avoidSum R (init s) k (a, fun j => b j.castSucc)
    set A' := avoidSum R (init s) k (a', fun j => b' j.castSucc)
    obtain ⟨hA, hb⟩ := (datum s hs).eq_zero R k (A - A') (b (Fin.last m) - b' (Fin.last m)) (by
      simp only [map_sub, LinearMap.sub_apply]
      rw [← sub_eq_zero.2 h']
      abel)
    obtain ⟨hab, hbb⟩ := Prod.ext_iff.1 (ih.1 (sub_eq_zero.1 hA))
    refine Prod.ext hab (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => exact sub_eq_zero.1 hb
    | cast j => exact congrFun hbb j
  · intro γ
    obtain ⟨γ', rfl⟩ := (bijective_toComplement R hs (k + 1)).2 γ
    obtain ⟨A, β, rfl⟩ := (datum s hs).exists_eq R k γ'
    obtain ⟨⟨a, b⟩, rfl⟩ := ih.2 A
    refine ⟨(a, Fin.snoc b β), ?_⟩
    rw [← map_toComplement_eq R hs]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

include hs in
/-- The step of the induction in degree zero. -/
theorem bijective_zero_succ
    (ih : Function.Bijective (singularCohomologyB.map R R 0 (proj (init s)))) :
    Function.Bijective (singularCohomologyB.map R R 0 (proj s)) := by
  have e : (proj (init s)).comp ((subsetInclusion (datum s hs).complement).comp
      (toComplement hs)) = proj s := rfl
  rw [← e, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.coe_comp,
    LinearMap.coe_comp]
  exact ((bijective_toComplement R hs 0).comp ((datum s hs).bijective_zero R)).comp ih

/-- Without sections the projection is a homotopy equivalence. -/
theorem bijective_map_proj_of_isEmpty (s : Fin 0 → C(X, ℂ)) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n (proj s)) := by
  let e : C(AvoidSections s, X × ℂ) := ⟨fun q => q.1, by fun_prop⟩
  let e' : C(X × ℂ, AvoidSections s) := ⟨fun q => ⟨q, fun j => j.elim0⟩, by fun_prop⟩
  refine Function.bijective_iff_has_inverse.2
    ⟨fun a => singularCohomologyB.map R R n (prodSection X (0 : ℂ))
      (singularCohomologyB.map R R n e' a), fun a => ?_, fun a => ?_⟩
  · show singularCohomologyB.map R R n (prodSection X (0 : ℂ))
      (singularCohomologyB.map R R n e' (singularCohomologyB.map R R n (proj s) a)) = a
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
    exact LinearMap.congr_fun (singularCohomologyB.map_id R R n) a
  · show singularCohomologyB.map R R n (proj s) (singularCohomologyB.map R R n
      (prodSection X (0 : ℂ)) (singularCohomologyB.map R R n e' a)) = a
    have h := congrArg (singularCohomologyB.map R R n e)
      (singularCohomologyB.eq_map_fst_of_contractible (R := R) (Y := X) (0 : ℂ) n
        (singularCohomologyB.map R R n e' a))
    simp only [singularCohomologyB.map_map] at h ⊢
    exact h.trans (LinearMap.congr_fun (singularCohomologyB.map_id R R n) a)

/-- **The Leray–Hirsch basis**: in degree `k + 1`, a class of the space that avoids the sections
is a unique combination of `1` and the classes of the differences. -/
theorem bijective_avoidSum {m : ℕ} (s : Fin m → C(X, ℂ))
    (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x) (k : ℕ) :
    Function.Bijective (avoidSum R s k) := by
  induction m with
  | zero =>
    have h := bijective_map_proj_of_isEmpty R s (k + 1)
    have e : avoidSum R s k = fun ab => singularCohomologyB.map R R (k + 1) (proj s) ab.1 :=
      funext fun ab => by rw [avoidSum, Fin.sum_univ_zero, add_zero]
    rw [e]
    exact ⟨fun ab ab' hh => Prod.ext (h.1 hh) (funext fun j => j.elim0),
      fun γ => ⟨((h.2 γ).choose, 0), (h.2 γ).choose_spec⟩⟩
  | succ m ih =>
    exact bijective_avoidSum_succ R hs k
      (ih (init s) fun i j hij => hs _ _ ((Fin.castSucc_injective _).ne hij))

/-- **Degree zero**: the projection to the base is bijective on classes. -/
theorem bijective_zero {m : ℕ} (s : Fin m → C(X, ℂ))
    (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x) :
    Function.Bijective (singularCohomologyB.map R R 0 (proj s)) := by
  induction m with
  | zero => exact bijective_map_proj_of_isEmpty R s 0
  | succ m ih =>
    exact bijective_zero_succ R hs
      (ih (init s) fun i j hij => hs _ _ ((Fin.castSucc_injective _).ne hij))

end AvoidSections

end AlgebraicTopology
