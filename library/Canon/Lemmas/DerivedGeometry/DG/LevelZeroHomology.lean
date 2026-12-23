import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Homology at level zero of the forms

The forms of level zero are the constants, so the homology of a semifree module at level zero is the
homology of the module.

## Main results

* `DerivedGeometry.zeroHomologyMap_constIncl_bijective`: the homology algebra of degree zero.
* `DerivedGeometry.SemifreePair.homologyMapAlong_toLevel_bijective`: the homology of a module.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A bijective map of algebras is bijective on homology of degree zero. -/
theorem zeroHomologyMap_bijective_of_bijective {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hf : Function.Bijective f.hom.toAlgHom) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap f) := by
  have hdeg : ∀ {n : ℤ} {x}, x ∈ B.obj.deg n →
      ∃ y ∈ A.obj.deg n, f.hom.toAlgHom y = x := fun {n x} hx => by
    obtain ⟨y, rfl⟩ := hf.2 x
    exact ⟨_, (DirectSum.decompose A.obj.deg y n).2,
      (CommDGAlgCat.map_decompose f y n).trans (DirectSum.decompose_of_mem_same _ hx)⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hy, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1
      ((CommDGAlgCat.zeroHomologyMap_toZeroHomology f a).symm.trans hr)
    obtain ⟨z, hz, rfl⟩ := hdeg hy
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨z, hz, hf.1 ((f.hom.map_d z).trans e)⟩
  · obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hy, rfl⟩ := hdeg hx
    refine ⟨CommDGAlgCat.toZeroHomology A ⟨y, hy, hf.1 ?_⟩, rfl⟩
    rw [f.hom.map_d, hdx, map_zero]

/-- The constants induce a bijection on homology of degree zero at level zero. -/
theorem zeroHomologyMap_constIncl_bijective (A : CommDGAlgCat.{u} k) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap ((constIncl A).app (op ⦋0⦌))) :=
  zeroHomologyMap_bijective_of_bijective _ (DGModule.constIncl_zero_bijective (R := A))

namespace SemifreePair

/-- The homology at level zero is that of the module, semilinearly over the constants. -/
theorem homologyMapAlong_toLevel_bijective {A : CommDGAlgCat.{u} k} (M : SemifreeModule A.obj)
    (n : ℤ) : Function.Bijective (DGModule.homologyMapAlong ((constIncl A).app (op ⦋0⦌))
      (DGModule.toBaseChangeHom ((constIncl A).app (op ⦋0⦌)).hom M) n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [DGModule.homologyMapAlong_mk, QuotientAddGroup.eq_zero_iff] at hc
    exact (QuotientAddGroup.eq_zero_iff _).2 (mem_boundaries_toLevel_zero_iff.1 hc)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨u, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
    exact ⟨QuotientAddGroup.mk ⟨u, mem_cycles_toLevel_zero_iff.1 hx⟩, rfl⟩

end SemifreePair

end DerivedGeometry

end
