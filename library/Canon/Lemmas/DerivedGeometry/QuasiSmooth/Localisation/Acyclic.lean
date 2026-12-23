import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology

/-!
# Localisations without higher homology

A semifree algebra has no homology in positive degrees exactly when its localisations at classes
generating the unit ideal have none.

* `DerivedGeometry.Localisation.exists_d_eq_algebra`: passing to a localisation;
* `DerivedGeometry.Localisation.exists_d_eq_of_span`: passing back from a cover;
* `DerivedGeometry.Localisation.nonempty_zeroHomology_algEquiv`: `H₀` as a `k`-algebra.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- Without homology in degree `q`, a localisation has none. -/
theorem exists_d_eq_algebra (a : A.zeroCycles) {q : ℤ}
    (hA : ∀ z ∈ A.obj.deg q, A.obj.d z = 0 → ∃ w ∈ A.obj.deg (q + 1), A.obj.d w = z)
    {x : (algebra a).obj.carrier} (hx : x ∈ (algebra a).obj.deg q)
    (hdx : (algebra a).obj.d x = 0) :
    ∃ w ∈ (algebra a).obj.deg (q + 1), (algebra a).obj.d w = x := by
  obtain ⟨m, z, hz, hzx⟩ := exists_cycle_eq a (q := q) (x := x) ⟨hx, hdx⟩
  have hxa : x * (incl a).hom.toAlgHom (a.1 ^ m) ∈ homogeneousBoundaries (algebra a) q := by
    have h := add_mem hzx (map_mem_boundaries (incl a)
      (mem_homogeneousBoundaries.2 (hA z hz.1 (mem_homogeneousCycles.1 hz).2)))
    rwa [sub_add_cancel] at h
  -- the image of `a` times the adjoined inverse is one up to a boundary
  let T : (algebra a).zeroCycles := zeroCyclesMap (incl a) a * inverse a
  let U : (algebra a).obj.carrier := (inverterCells a).gen PUnit.unit
  have hU : U ∈ (algebra a).obj.deg 1 := (inverterCells a).gen_mem PUnit.unit
  have hrel : T.1 - 1 = (algebra a).obj.d U := by
    refine Eq.symm ((CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_)
    show (inverterCells a).incl.hom.toAlgHom
      ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
    rw [map_sub, map_mul, map_one]
    rfl
  have hone : ∀ l : ℕ, x * (T ^ l).1 - x ∈ homogeneousBoundaries (algebra a) q := by
    have hx' : x ∈ homogeneousCycles (algebra a) q := ⟨hx, hdx⟩
    intro l
    induction l with
    | zero => rw [pow_zero, Subalgebra.coe_one, mul_one, sub_self]; exact zero_mem _
    | succ l ih =>
      have hb : x * (T ^ l).1 * (T.1 - 1) ∈ homogeneousBoundaries (algebra a) q := by
        have hc := mul_zeroCycle_mem_cycles hx' (T ^ l)
        have hs : (((q.negOnePow : ℤ)) • (x * (T ^ l).1 * U)) ∈
            (algebra a).obj.deg (q + 1) := by
          refine zsmul_mem ?_ _
          exact SetLike.mul_mem_graded (mem_homogeneousCycles.1 hc).1 hU
        refine ⟨_, hs, ?_⟩
        rw [map_zsmul, (algebra a).obj.d_mul _ (mem_homogeneousCycles.1 hc).1,
          (mem_homogeneousCycles.1 hc).2, zero_mul, zero_add, smul_smul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul, ← hrel]
      have e : x * (T ^ (l + 1)).1 - x = x * (T ^ l).1 * (T.1 - 1) + (x * (T ^ l).1 - x) := by
        rw [pow_succ, Subalgebra.coe_mul, mul_sub, mul_one, mul_assoc]
        abel
      rw [e]
      exact add_mem hb ih
  have hxT : x * (T ^ m).1 ∈ homogeneousBoundaries (algebra a) q := by
    have h := mul_zeroCycle_mem_boundaries hxa (inverse a ^ m)
    have hT : (T ^ m).1 = (incl a).hom.toAlgHom (a.1 ^ m) * (inverse a ^ m).1 := by
      rw [mul_pow, Subalgebra.coe_mul, map_pow, Subalgebra.coe_pow]
      rfl
    rwa [hT, ← mul_assoc]
  have h := sub_mem hxT (hone m)
  rw [sub_sub_cancel] at h
  exact mem_homogeneousBoundaries.1 h

/-- **Vanishing of homology in a degree is local.** -/
theorem exists_d_eq_of_span {ι : Type*} (b : ι → A.zeroCycles)
    (hb : Ideal.span (Set.range fun j => A.toZeroHomology (b j)) = ⊤) {q : ℤ}
    (h : ∀ j, ∀ x ∈ (algebra (b j)).obj.deg q, (algebra (b j)).obj.d x = 0 →
      ∃ w ∈ (algebra (b j)).obj.deg (q + 1), (algebra (b j)).obj.d w = x)
    {z : A.obj.carrier} (hz : z ∈ A.obj.deg q) (hdz : A.obj.d z = 0) :
    ∃ w ∈ A.obj.deg (q + 1), A.obj.d w = z := by
  let J : Ideal A.zeroCycles :=
    { carrier := {c | z * c.1 ∈ homogeneousBoundaries A q}
      add_mem' := fun {c c'} hc hc' => by
        show z * (c + c').1 ∈ homogeneousBoundaries A q
        rw [Subalgebra.coe_add, mul_add]
        exact add_mem hc hc'
      zero_mem' := by
        show z * (0 : A.zeroCycles).1 ∈ homogeneousBoundaries A q
        rw [Subalgebra.coe_zero, mul_zero]
        exact zero_mem _
      smul_mem' := fun r c hc => by
        show z * (r * c).1 ∈ homogeneousBoundaries A q
        rw [mul_comm r, Subalgebra.coe_mul, ← mul_assoc]
        exact mul_zeroCycle_mem_boundaries hc r }
  have hle : A.zeroBoundaries ≤ J := fun c hc => by
    obtain ⟨y, hy, e⟩ := hc
    refine ⟨(q.negOnePow : ℤ) • (z * y), zsmul_mem (SetLike.mul_mem_graded hz hy) _, ?_⟩
    rw [map_zsmul, A.obj.d_mul y hz, hdz, zero_mul, zero_add, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, e]
  have hmap : J.map A.toZeroHomology = ⊤ := by
    refine Ideal.radical_eq_top.1 (top_le_iff.1 (hb.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨j, rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_boundaries (b j) (q := q) (z := z) ⟨hz, hdz⟩
      (mem_homogeneousBoundaries.2 (h j _ ((incl (b j)).hom.map_mem hz)
        (by rw [← (incl (b j)).hom.map_d, hdz, map_zero])))
    refine ⟨N, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hN
  have h1 : (1 : A.zeroCycles) ∈ J := by
    have hJ : (J.map A.toZeroHomology).comap A.toZeroHomology = J := by
      refine (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective J).trans ?_
      refine sup_eq_left.2 fun c hc => hle ?_
      exact Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.mem_bot (R := A.zeroHomology)).1 hc)
    rw [← hJ, hmap, Ideal.comap_top]
    trivial
  have h2 : z * (1 : A.zeroCycles).1 ∈ homogeneousBoundaries A q := h1
  rw [Subalgebra.coe_one, mul_one] at h2
  exact mem_homogeneousBoundaries.1 h2

/-- `H₀` of the localisation at `a` is `H₀` with the class of `a` inverted, over the ground
ring. -/
theorem nonempty_zeroHomology_algEquiv (a : A.zeroCycles) (G : FreeGenerators A) :
    Nonempty (Localization.Away (A.toZeroHomology a) ≃ₐ[k] (algebra a).zeroHomology) := by
  let := (zeroMap a).toRingHom.toAlgebra
  have := isLocalization_zeroMap a G
  have : IsScalarTower k A.zeroHomology (algebra a).zeroHomology :=
    IsScalarTower.of_algebraMap_eq fun c => ((zeroMap a).commutes c).symm
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (A.toZeroHomology a))
    (Localization.Away (A.toZeroHomology a)) (algebra a).zeroHomology).restrictScalars k⟩

end DerivedGeometry.Localisation
