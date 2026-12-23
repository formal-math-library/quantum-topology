import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness

/-!
# Homology of a dg module that is an algebra

When a dg module `N` over `X` has the underlying complex of an algebra `T`, its homology is that
of `T`; if moreover the scalars act through a map `j : X → T` the comparison is semilinear over
the map of homology in degree zero induced by `j`.

## Main definitions and results

* `CommDGAlgCat.moduleClass θ hmem hd n`: the comparison in degree `n`.
* `CommDGAlgCat.moduleClass_smul`: semilinearity.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X T : CommDGAlgCat.{u} k} {N : DGModule X.obj}
  (θ : N.carrier ≃+ T.obj.carrier) (hmem : ∀ n x, θ x ∈ T.obj.deg n ↔ x ∈ N.deg n)
  (hd : ∀ x, θ (N.d x) = T.obj.d (θ x))

/-- The comparison of the homology of a dg module with that of an algebra on the same complex. -/
noncomputable def moduleClass (n : ℤ) : N.homology n →+ T.homologyModule n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun z => toHomologyModule T n ⟨θ z.1, (hmem n z.1).2 z.2.1, by
        show T.obj.d (θ z.1) = 0
        rw [← hd, show N.d z.1 = 0 from z.2.2, map_zero]⟩)
      fun x y => (congrArg (toHomologyModule T n) (Subtype.ext (map_add θ x.1 y.1))).trans
        (map_add (toHomologyModule T n) _ _))
    fun z hz => by
      obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hz
      exact (toHomologyModule_eq_zero_iff _).2
        ⟨θ y, (hmem _ y).2 hy, (hd y).symm.trans (congrArg θ e)⟩

include hmem hd in
/-- A cycle of the module is one of the algebra. -/
theorem map_mem_homogeneousCycles {n : ℤ} (z : N.cycles n) :
    θ z.1 ∈ homogeneousCycles T n :=
  ⟨(hmem n z.1).2 z.2.1, by
    show T.obj.d (θ z.1) = 0
    rw [← hd, show N.d z.1 = 0 from z.2.2, map_zero]⟩

/-- The comparison on the class of a cycle. -/
theorem moduleClass_mk {n : ℤ} (z : N.cycles n) :
    moduleClass θ hmem hd n (QuotientAddGroup.mk z) =
      toHomologyModule T n ⟨θ z.1, map_mem_homogeneousCycles θ hmem hd z⟩ :=
  rfl

/-- The comparison is bijective. -/
theorem moduleClass_bijective (n : ℤ) : Function.Bijective (moduleClass θ hmem hd n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy, e⟩ := (toHomologyModule_eq_zero_iff _).1 hc
    obtain ⟨y, rfl⟩ := θ.surjective y
    exact (DGModule.mk_eq_zero_iff z).2
      ⟨y, (hmem _ y).1 hy, θ.injective ((hd y).trans e)⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := T) n c
    obtain ⟨y, hy⟩ := θ.surjective z.1
    refine ⟨QuotientAddGroup.mk ⟨y, (hmem n y).1 (hy ▸ z.2.1), θ.injective ?_⟩,
      congrArg (toHomologyModule T n) (Subtype.ext hy)⟩
    rw [hd, hy, map_zero]
    exact z.2.2

set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison is semilinear when the scalars act through a map of algebras. -/
theorem moduleClass_smul (j : X ⟶ T) (hsmul : ∀ a x, θ (a • x) = j.hom.toAlgHom a * θ x) (n : ℤ)
    (r : X.zeroHomology) (c : N.homology n) :
    moduleClass θ hmem hd n (r • c) =
      homologyZeroMap j (zeroClassEquiv X r) • moduleClass θ hmem hd n c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hz := map_mem_homogeneousCycles θ hmem hd z
  refine Eq.trans ?_ (toHomologyModule_mul n ⟨θ z.1, hz⟩ (zeroCyclesMap j a))
  refine congrArg (toHomologyModule T n) (Subtype.ext ((hsmul a.1 z.1).trans ?_))
  have h := T.property (j.hom.map_mem a.2.1) hz.1
  rwa [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h

end CommDGAlgCat
