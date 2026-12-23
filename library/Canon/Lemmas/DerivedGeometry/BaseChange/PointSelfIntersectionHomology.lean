import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TorAlgebra

/-!
# The homology of the self-intersection of a point of a line

Let `R` be a semifree algebra over a field of characteristic zero without higher homology and `E` a
cell extension of it with a quasi-isomorphism to the ground ring, whose map on `H₀` has for kernel
the ideal of a regular element.  Then the pushout of `E` with itself has for homology an exterior
algebra on one class of degree one over the ground field.

See more: the Koszul resolution of a regular element.

## Main results

* `DerivedGeometry.exists_homology_pushout_self_of_regular`.
-/

universe u

open CategoryTheory CommDGAlgCat RingTheory.Sequence
open DerivedGeometry.CellExtension

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- When every class of degree zero is a scalar, the classes of degree zero form a field. -/
theorem exists_mul_sub_one_mem_boundaries {P : CommDGAlgCat.{u} k} (F : k →+* P.homologyZero)
    (hF : Function.Surjective F) {a : P.obj.carrier} (ha : a ∈ homogeneousCycles P 0)
    (hb : a ∉ homogeneousBoundaries P 0) :
    ∃ a' ∈ homogeneousCycles P 0, a * a' - 1 ∈ homogeneousBoundaries P 0 := by
  obtain ⟨r, hr⟩ := hF (zeroCycleClass P ⟨a, ha⟩)
  have hr₀ : r ≠ 0 := fun h =>
    hb ((homologyClass_eq_zero_iff (⟨a, ha⟩ : homogeneousCycles P 0)).1
      (congrArg Subtype.val (show zeroCycleClass P ⟨a, ha⟩ = 0 by rw [← hr, h, map_zero])))
  obtain ⟨c, hc⟩ := zeroCycleClass_surjective (A := P) (F r⁻¹)
  refine ⟨c.1, c.2, ?_⟩
  let d : zeroCycles P := ⟨a, ha⟩ * c - 1
  have h : zeroCycleClass P d = 0 := by
    rw [map_sub, map_mul, map_one, hc, ← hr, ← map_mul, mul_inv_cancel₀ hr₀, map_one, sub_self]
  exact (homologyClass_eq_zero_iff (homogeneousOfZero d)).1 (congrArg Subtype.val h)

/-- A basis with one member of the homology of degree `n` over the classes of degree zero gives a
cycle generating it. -/
theorem exists_generating_cycle {P : CommDGAlgCat.{u} k} [Nontrivial P.homologyZero] {n : ℤ}
    (e : Module.Basis (Fin 1) P.homologyZero (P.homologyModule n)) :
    ∃ z ∈ homogeneousCycles P n, z ∉ homogeneousBoundaries P n ∧
      ∀ x ∈ homogeneousCycles P n, ∃ a ∈ homogeneousCycles P 0,
        x - z * a ∈ homogeneousBoundaries P n := by
  obtain ⟨z, hz⟩ := toHomologyModule_surjective (A := P) n (e 0)
  refine ⟨z.1, z.2, fun h => e.ne_zero 0 (hz.symm.trans ((toHomologyModule_eq_zero_iff z).2 h)),
    fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := zeroCycleClass_surjective (A := P)
    (e.repr (toHomologyModule P n ⟨x, hx⟩) 0)
  refine ⟨c.1, c.2, (toHomologyModule_eq_zero_iff
    (⟨x, hx⟩ - ⟨z.1 * c.1, mul_zeroCycle_mem_cycles z.2 c⟩ : homogeneousCycles P n)).1 ?_⟩
  rw [map_sub, toHomologyModule_mul, hz, hc, sub_eq_zero]
  exact (e.sum_repr (toHomologyModule P n ⟨x, hx⟩)).symm.trans (Fin.sum_univ_one _)


/-- The ground algebra has no homology outside degree zero. -/
theorem homogeneousCycles_groundSemifree_le {n : ℤ} (hn : n ≠ 0) :
    homogeneousCycles (groundSemifree k).1 n ≤ homogeneousBoundaries (groundSemifree k).1 n :=
  fun x hx => by
    rw [eq_zero_of_mem_groundDeg k hn hx.1]
    exact zero_mem _

/-- Every class of degree zero of the ground algebra is a scalar. -/
theorem algebraMap_zeroHomology_groundSemifree_surjective :
    Function.Surjective (algebraMap k (groundSemifree k).1.zeroHomology) := by
  intro a
  obtain ⟨⟨(r : k), hr⟩, rfl⟩ :=
    (Ideal.Quotient.mk_surjective : Function.Surjective
      (CommDGAlgCat.toZeroHomology (groundSemifree k).1)) a
  exact ⟨r, rfl⟩

/-- The one is not zero among the classes of degree zero of the ground algebra. -/
theorem one_ne_zero_zeroHomology_groundSemifree :
    (1 : (groundSemifree k).1.zeroHomology) ≠ 0 := fun h => by
  obtain ⟨b, hb, hb'⟩ := Ideal.Quotient.eq_zero_iff_mem.1
    ((map_one (CommDGAlgCat.toZeroHomology (groundSemifree k).1)).trans h)
  rw [eq_zero_of_mem_groundDeg k (by norm_num) hb, map_zero] at hb'
  exact one_ne_zero (α := k) hb'.symm

variable [Algebra ℚ k]

/-- **The exterior algebra of the self-intersection.** -/
theorem exists_homology_pushout_self_of_regular {R : (semifreeAlgebras k).Obj}
    (hd : ∀ n : ℤ, n ≠ 0 → homogeneousCycles R.1 n ≤ homogeneousBoundaries R.1 n)
    (E : CellExtension R.1) (q : E.total ⟶ (groundSemifree k).1) (hq : IsHomologyBijective q)
    {t : R.1.zeroHomology} (ht : IsSMulRegular R.1.zeroHomology t)
    (ht₀ : zeroHomologyMap E.incl t = 0)
    (hker : ∀ x, zeroHomologyMap E.incl x = 0 → x ∈ Ideal.span {t}) :
    (∀ a ∈ homogeneousCycles (semifreePushout E E).1 0,
      a ∉ homogeneousBoundaries (semifreePushout E E).1 0 →
      ∃ a' ∈ homogeneousCycles (semifreePushout E E).1 0,
        a * a' - 1 ∈ homogeneousBoundaries (semifreePushout E E).1 0) ∧
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles (semifreePushout E E).1 n ≤
      homogeneousBoundaries (semifreePushout E E).1 n) ∧
    ∃ z ∈ homogeneousCycles (semifreePushout E E).1 1,
      z ∉ homogeneousBoundaries (semifreePushout E E).1 1 ∧
      ∀ x ∈ homogeneousCycles (semifreePushout E E).1 1,
        ∃ a ∈ homogeneousCycles (semifreePushout E E).1 0,
          x - z * a ∈ homogeneousBoundaries (semifreePushout E E).1 1 := by
  classical
  have hq₀ := bijective_zeroHomologyMap_of_isHomologyBijective hq
  have hk : Function.Surjective (algebraMap k E.total.zeroHomology) := fun a => by
    obtain ⟨r, hr⟩ := algebraMap_zeroHomology_groundSemifree_surjective (zeroHomologyMap q a)
    exact ⟨r, hq₀.1 (((zeroHomologyMap q).commutes r).trans hr)⟩
  have hC : ∀ n : ℤ, n ≠ 0 → homogeneousCycles E.total n ≤ homogeneousBoundaries E.total n :=
    fun n hn x hx => hq.mem_boundaries_of_map_mem hx
      (homogeneousCycles_groundSemifree_le hn (map_mem_cycles q hx))
  have hu : IsWeaklyRegular R.1.zeroHomology (List.ofFn fun _ : Fin 1 => t) := by
    simpa [List.ofFn_succ, isWeaklyRegular_cons_iff] using ht
  have hout := CellExtension.exists_exterior_homology_push
    (fun m hm a ha => (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) a ha) hd hC E (𝟙 _)
    ⟨fun y hy => ⟨y, 0, hy, by rw [map_zero, add_zero]; rfl⟩, fun a _ ⟨b, hb⟩ => ⟨b, hb⟩⟩
    (fun _ : Fin 1 => t) hu
    (fun _ => by rw [Category.comp_id]; exact ht₀)
    (fun a => by
      obtain ⟨r, rfl⟩ := hk a
      exact ⟨algebraMap k _ r, (zeroHomologyMap _).commutes r⟩)
    1 (map_one _) (fun x hx => by
      rw [Category.comp_id] at hx
      rw [one_mul, Set.range_const]
      exact hker x hx)
  rw [Category.comp_id] at hout
  obtain ⟨h₀, hzero, -, e, -⟩ := hout
  -- the classes of degree zero are the scalars
  let P := (E.push E.incl).total
  let F : k →+* P.homologyZero := (homologyZeroMap (E.push E.incl).incl).comp
    ((zeroClassEquiv E.total).toRingHom.comp (algebraMap k E.total.zeroHomology))
  have hF : Function.Surjective F :=
    h₀.2.comp ((zeroClassEquiv E.total).surjective.comp hk)
  have hne : (1 : P.homologyZero) ≠ 0 := fun h => by
    have h1 : homologyZeroMap (E.push E.incl).incl (zeroClassEquiv E.total 1) =
        homologyZeroMap (E.push E.incl).incl (zeroClassEquiv E.total 0) := by
      rw [map_one, map_one, map_zero, map_zero, h]
    have h2 := congrArg (zeroHomologyMap q) ((zeroClassEquiv E.total).injective (h₀.1 h1))
    rw [map_one, map_zero] at h2
    exact one_ne_zero_zeroHomology_groundSemifree h2
  have : Nontrivial P.homologyZero := ⟨⟨1, 0, hne⟩⟩
  refine ⟨fun a ha hb => exists_mul_sub_one_mem_boundaries (P := P) F hF ha hb,
    fun n hn₀ hn₁ x hx => ?_, exists_generating_cycle (P := P) e⟩
  have := hzero n (by omega)
  exact (toHomologyModule_eq_zero_iff (A := P) ⟨x, hx⟩).1 (Subsingleton.elim _ _)

end DerivedGeometry

end
