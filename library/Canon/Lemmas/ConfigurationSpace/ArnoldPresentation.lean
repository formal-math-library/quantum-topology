/-
The presentation of the cohomology ring of configurations of points of the plane.
-/
import Canon.Lemmas.Braid.Arnold.Family
import Canon.Lemmas.ConfigurationSpace.ConfigurationCohomology
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The presentation of the cohomology ring

The classes of pairs of points satisfy the relations of Arnold's algebra.  An algebra generated
by a family with these relations that maps to the cohomology ring of the configurations, carrying
the family to these classes, is isomorphic to it: as a module it is
spanned over the algebra of one point fewer by `1` and the `e last j`, which go to a basis.

## Main results

* `ConfigurationSpace.isArnoldFamily_pairClass`: the classes form an Arnold system.
* `ConfigurationSpace.bijective_of_isArnoldFamily`: the presentation.
-/

universe u w

open CategoryTheory Simplicial Opposite DirectSum AlgebraicTopology BraidArnold

noncomputable section

namespace ConfigurationSpace

variable (R : Type w) [CommRing R]

/-- The classes of pairs of points satisfy the relations of Arnold's algebra. -/
theorem isArnoldFamily_pairClass (n : ℕ) :
    IsArnoldFamily fun i j => ofDegreeOne R (pairClass R n i j) where
  symm i j := by rw [pairClass_comm]
  self i := by rw [pairClass_self, ofDegreeOne, map_zero]
  sq i j := pairClass_mul_self R n i j
  comm _ _ _ _ := eq_neg_iff_add_eq_zero.1 (ofDegreeOne_mul_comm R _ _)
  arnold i j k := by
    rcases eq_or_ne i j with rfl | hij
    · simp only [ofDegreeOne, pairClass_self, map_zero, zero_mul, zero_add, mul_zero, add_zero]
      rw [pairClass_comm R n i k]
      exact pairClass_mul_self R n k i
    rcases eq_or_ne j k with rfl | hjk
    · simp only [ofDegreeOne, pairClass_self, map_zero, zero_mul, mul_zero, zero_add]
      rw [pairClass_comm R n i j]
      exact pairClass_mul_self R n j i
    rcases eq_or_ne k i with rfl | hki
    · simp only [ofDegreeOne, pairClass_self, map_zero, zero_mul, mul_zero, add_zero]
      rw [pairClass_comm R n j k]
      exact pairClass_mul_self R n k j
    exact pairClass_three_term R n hij hjk hki

/-- Forgetting the last point pulls classes of pairs back to classes of pairs. -/
theorem map_initMap_pairClass (n : ℕ) (i j : Fin n) :
    singularCohomologyRingMap R (initMap n) (ofDegreeOne R (pairClass R n i j)) =
      ofDegreeOne R (pairClass R (n + 1) i.castSucc j.castSucc) := by
  rw [ofDegreeOne, singularCohomologyRingMap_of]
  refine congrArg _ ?_
  rcases eq_or_ne i j with rfl | h
  · rw [pairClass_self, pairClass_self, map_zero]
  · rw [pairClass_of_ne R n h, pairClass_of_ne R (n + 1) ((Fin.castSucc_injective n).ne h),
      map_directionClass]
    rfl

/-- Forgetting the last point is injective on cohomology rings. -/
theorem injective_map_initMap (n : ℕ) :
    Function.Injective (singularCohomologyRingMap R (initMap n)) := by
  intro a b h
  have e : addPoint R n (a, 0) = addPoint R n (b, 0) := by simp [addPoint, h]
  exact congrArg Prod.fst ((bijective_addPoint R n).1 e)

section Span

variable {A : Type u} [Ring A] [Algebra R A] {n : ℕ} (e : Fin (n + 1) → Fin (n + 1) → A)

/-- The subalgebra of the elements of the first points. -/
abbrev oldAlgebra : Subalgebra R A :=
  Algebra.adjoin R (Set.range fun p : Fin n × Fin n => e p.1.castSucc p.2.castSucc)

/-- A combination over the first points of `1` and the elements of the last point. -/
def comb (ab : oldAlgebra R e × (Fin n → oldAlgebra R e)) : A :=
  (ab.1 : A) + ∑ j, (ab.2 j : A) * e (Fin.last n) j.castSucc

/-- Combinations add. -/
theorem comb_add (u v : oldAlgebra R e × (Fin n → oldAlgebra R e)) :
    comb R e (u + v) = comb R e u + comb R e v := by
  simp only [comb, Prod.fst_add, Prod.snd_add, Pi.add_apply, Subalgebra.coe_add, add_mul,
    Finset.sum_add_distrib]
  abel

/-- Sums of combinations are combinations. -/
theorem add_mem_range_comb {x y : A} (hx : x ∈ Set.range (comb R e))
    (hy : y ∈ Set.range (comb R e)) : x + y ∈ Set.range (comb R e) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, comb_add R e u v⟩

/-- Finite sums of combinations are combinations. -/
theorem sum_mem_range_comb {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, f i ∈ Set.range (comb R e)) : ∑ i ∈ s, f i ∈ Set.range (comb R e) :=
  Finset.sum_induction f (· ∈ Set.range (comb R e)) (fun _ _ => add_mem_range_comb R e)
    ⟨0, by simp [comb]⟩ h

/-- An element of the first points is a combination. -/
theorem old_mem_range_comb (a : oldAlgebra R e) : (a : A) ∈ Set.range (comb R e) :=
  ⟨(a, 0), by simp [comb]⟩

/-- A multiple of an element of the last point is a combination. -/
theorem mul_last_mem_range_comb (b : oldAlgebra R e) (j : Fin n) :
    (b : A) * e (Fin.last n) j.castSucc ∈ Set.range (comb R e) := by
  refine ⟨(0, Pi.single j b), ?_⟩
  rw [comb, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

variable {e} (he : IsArnoldFamily e)
include he

/-- A combination times an element of the last point is a combination. -/
theorem comb_mul_last (ab : oldAlgebra R e × (Fin n → oldAlgebra R e)) (l : Fin n) :
    comb R e ab * e (Fin.last n) l.castSucc ∈ Set.range (comb R e) := by
  rw [comb, add_mul, Finset.sum_mul]
  refine add_mem_range_comb R e (mul_last_mem_range_comb R e _ l)
    (sum_mem_range_comb R e _ _ fun j _ => ?_)
  rcases eq_or_ne j l with rfl | hjl
  · rw [mul_assoc, he.sq, mul_zero]
    exact old_mem_range_comb R e 0
  let E : oldAlgebra R e :=
    ⟨e l.castSucc j.castSucc, Algebra.subset_adjoin ⟨(l, j), rfl⟩⟩
  have h3 := he.arnold j.castSucc (Fin.last n) l.castSucc
  rw [he.symm j.castSucc (Fin.last n),
    eq_neg_of_add_eq_zero_left (he.comm (Fin.last n) l.castSucc l.castSucc j.castSucc)] at h3
  have key : e (Fin.last n) j.castSucc * e (Fin.last n) l.castSucc =
      (E : A) * e (Fin.last n) l.castSucc + ((-E : oldAlgebra R e) : A) *
        e (Fin.last n) j.castSucc := by
    rw [Subalgebra.coe_neg, neg_mul, ← sub_eq_zero, ← h3]
    abel
  rw [mul_assoc, key, mul_add, ← mul_assoc, ← mul_assoc, ← Subalgebra.coe_mul,
    ← Subalgebra.coe_mul]
  exact add_mem_range_comb R e (mul_last_mem_range_comb R e _ l) (mul_last_mem_range_comb R e _ j)

/-- A combination times a generator is a combination. -/
theorem comb_mul_generator (ab : oldAlgebra R e × (Fin n → oldAlgebra R e))
    (i j : Fin (n + 1)) : comb R e ab * e i j ∈ Set.range (comb R e) := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [he.self, mul_zero]
      exact old_mem_range_comb R e 0
    | cast l => exact comb_mul_last R he ab l
  | cast p =>
    induction j using Fin.lastCases with
    | last =>
      rw [he.symm]
      exact comb_mul_last R he ab p
    | cast q =>
      let E : oldAlgebra R e :=
        ⟨e p.castSucc q.castSucc, Algebra.subset_adjoin ⟨(p, q), rfl⟩⟩
      refine ⟨(ab.1 * E, fun j => -(ab.2 j * E)), ?_⟩
      simp only [comb, Subalgebra.coe_mul, Subalgebra.coe_neg, add_mul, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_assoc (ab.2 j : A),
        eq_neg_of_add_eq_zero_left (he.comm (Fin.last n) j.castSucc _ _), mul_neg, neg_mul,
        ← mul_assoc]

/-- **Spanning.**  In the algebra generated by the system every element is a combination. -/
theorem mem_range_comb (hgen : Algebra.adjoin R (Set.range fun p : Fin (n + 1) × Fin (n + 1) =>
    e p.1 p.2) = ⊤) (x : A) : x ∈ Set.range (comb R e) := by
  suffices h : ∀ w ∈ Set.range (comb R e), w * x ∈ Set.range (comb R e) by
    simpa using h 1 (old_mem_range_comb R e 1)
  refine Algebra.adjoin_induction
    (p := fun y _ => ∀ w ∈ Set.range (comb R e), w * y ∈ Set.range (comb R e))
    ?_ ?_ ?_ ?_ (by rw [hgen]; exact Algebra.mem_top : x ∈ _)
  · rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨ab, rfl⟩
    exact comb_mul_generator R he ab i j
  · rintro r _ ⟨ab, rfl⟩
    refine ⟨r • ab, ?_⟩
    rw [← Algebra.commutes, ← Algebra.smul_def, comb, comb, smul_add, Finset.smul_sum]
    simp
  · intro y z _ _ hy hz w hw
    rw [mul_add]
    exact add_mem_range_comb R e (hy w hw) (hz w hw)
  · intro y z _ _ hy hz w hw
    rw [← mul_assoc]
    exact hz _ (hy w hw)

end Span

/-- The value of the component of degree zero, at any configuration of no point. -/
def degreeZeroValue : (⨁ m, singularCohomologyB R (Tuples 0) R m) →ₗ[R] R :=
  have := pathConnectedSpace 0
  (singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R).toLinearMap.comp
    (DirectSum.component R ℕ (fun m => singularCohomologyB R (Tuples 0) R m) 0)

/-- The value of the unit is one. -/
theorem degreeZeroValue_one : degreeZeroValue R 1 = 1 := by
  have := pathConnectedSpace 0
  exact (congrArg (singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R)
    (DirectSum.of_eq_same 0 (GradedMonoid.GOne.one : singularCohomologyB R (Tuples 0) R 0))).trans
    (singularCohomologyZeroEquivOfPathConnected_mk _ (standard 0))

/-- The cohomology ring of no point is the coefficient ring. -/
theorem eq_of_degreeZeroValue_eq {x y : ⨁ m, singularCohomologyB R (Tuples 0) R m}
    (h : degreeZeroValue R x = degreeZeroValue R y) : x = y := by
  have := pathConnectedSpace 0
  have hs : Subsingleton (Tuples 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
  refine DFinsupp.ext fun k => ?_
  cases k with
  | zero => exact (singularCohomologyZeroEquivOfPathConnected R (Tuples 0) R).injective h
  | succ k =>
    have := subsingleton_singularCohomology_of_subsingleton R (Tuples 0) R k.succ_ne_zero
    exact Subsingleton.elim _ _

/-- The classes of no points are the scalars. -/
theorem exists_smul_one_eq (x : ⨁ m, singularCohomologyB R (Tuples 0) R m) :
    ∃ r : R, r • (1 : ⨁ m, singularCohomologyB R (Tuples 0) R m) = x :=
  ⟨degreeZeroValue R x, eq_of_degreeZeroValue_eq R
    (by rw [map_smul, degreeZeroValue_one, smul_eq_mul, mul_one])⟩

/-- No non-zero scalar vanishes in the cohomology ring of no points. -/
theorem eq_zero_of_smul_one_eq_zero (r : R)
    (h : r • (1 : ⨁ m, singularCohomologyB R (Tuples 0) R m) = 0) : r = 0 := by
  have h' := congrArg (degreeZeroValue R) h
  rwa [map_smul, degreeZeroValue_one, smul_eq_mul, mul_one, map_zero] at h'

/-- **The presentation.**  An algebra generated by an Arnold system that maps to the cohomology
ring, carrying the system to the classes of pairs, maps bijectively. -/
theorem bijective_of_isArnoldFamily {n : ℕ} {A : Type u} [Ring A] [Algebra R A]
    {e : Fin n → Fin n → A} (he : IsArnoldFamily e)
    (hgen : Algebra.adjoin R (Set.range fun p : Fin n × Fin n => e p.1 p.2) = ⊤)
    (φ : A →ₐ[R] ⨁ m, singularCohomologyB R (Tuples n) R m)
    (hφ : ∀ i j, φ (e i j) = ofDegreeOne R (pairClass R n i j)) : Function.Bijective φ := by
  induction n generalizing A with
  | zero =>
    have hs : ∀ x : A, ∃ r : R, r • (1 : A) = x := by
      intro x
      have hx : x ∈ Algebra.adjoin R (Set.range fun p : Fin 0 × Fin 0 => e p.1 p.2) := by
        rw [hgen]; exact Algebra.mem_top
      rw [Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hx
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨r, rfl⟩ := hs x
      rw [map_smul, map_one] at hx
      rw [eq_zero_of_smul_one_eq_zero R r hx, zero_smul]
    · obtain ⟨r, rfl⟩ := exists_smul_one_eq R y
      exact ⟨r • 1, by rw [map_smul, map_one]⟩
  | succ n ih =>
    let F := singularCohomologyRingMap R (initMap n)
    have hmem : ∀ a : oldAlgebra R e, φ (a : A) ∈ F.range := by
      intro a
      have h : (oldAlgebra R e).map φ ≤ F.range := by
        rw [AlgHom.map_adjoin]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
        exact ⟨_, (map_initMap_pairClass R n i j).trans (hφ _ _).symm⟩
      exact h ⟨a, a.2, rfl⟩
    let ψ : oldAlgebra R e →ₐ[R] ⨁ m, singularCohomologyB R (Tuples n) R m :=
      (AlgEquiv.ofInjective F (injective_map_initMap R n)).symm.toAlgHom.comp
        ((φ.comp (oldAlgebra R e).val).codRestrict F.range hmem)
    have hFψ : ∀ a : oldAlgebra R e, F (ψ a) = φ a := fun a =>
      congrArg Subtype.val ((AlgEquiv.ofInjective F (injective_map_initMap R n)).apply_symm_apply
        ((φ.comp (oldAlgebra R e).val).codRestrict F.range hmem a))
    let e' : Fin n → Fin n → oldAlgebra R e := fun i j =>
      ⟨e i.castSucc j.castSucc, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
    have he' : IsArnoldFamily e' :=
      { symm := fun i j => Subtype.ext (he.symm _ _)
        self := fun i => Subtype.ext (he.self _)
        sq := fun i j => Subtype.ext (he.sq _ _)
        comm := fun i j k l => Subtype.ext (he.comm _ _ _ _)
        arnold := fun i j k => Subtype.ext (he.arnold _ _ _) }
    have hψ : Function.Bijective ψ := by
      refine ih he' ?_ ψ fun i j => ?_
      · refine eq_top_iff.2 fun a _ => ?_
        have h := Algebra.adjoin_adjoin_coe_preimage (R := R)
          (s := Set.range fun p : Fin n × Fin n => e p.1.castSucc p.2.castSucc)
        refine Algebra.adjoin_mono ?_ (h.ge (Algebra.mem_top (x := a)))
        rintro b ⟨p, hp⟩
        exact ⟨p, Subtype.ext hp⟩
      · refine injective_map_initMap R n ?_
        rw [map_initMap_pairClass]
        exact (hFψ (e' i j)).trans (hφ _ _)
    have hcomb : ∀ ab, φ (comb R e ab) = addPoint R n (ψ ab.1, fun j => ψ (ab.2 j)) := by
      intro ab
      simp only [comb, addPoint, map_add, map_sum, map_mul, hφ, ← hFψ]
      rfl
    constructor
    · refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
      obtain ⟨⟨a, b⟩, rfl⟩ := mem_range_comb R he hgen x
      rw [hcomb] at hx
      have h0 := (bijective_addPoint R n).1
        (hx.trans (by simp [addPoint] : (0 : _) = addPoint R n (0, 0)))
      have ha : a = 0 := hψ.1 ((congrArg Prod.fst h0).trans (map_zero ψ).symm)
      have hb : ∀ j, b j = 0 := fun j =>
        hψ.1 ((congrFun (congrArg Prod.snd h0) j).trans (map_zero ψ).symm)
      simp [comb, ha, hb]
    · intro y
      obtain ⟨⟨a, b⟩, rfl⟩ := (bijective_addPoint R n).2 y
      refine ⟨comb R e ((hψ.2 a).choose, fun j => (hψ.2 (b j)).choose), ?_⟩
      rw [hcomb]
      exact congrArg (addPoint R n) (Prod.ext (hψ.2 a).choose_spec
        (funext fun j => (hψ.2 (b j)).choose_spec))

end ConfigurationSpace
