import Canon.DerivedGeometry.CanonicalModule
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Mathlib.RingTheory.Unramified.Basic

/-!
# Free modules and one-forms at level zero

At level zero of the forms the free module on a generator of degree `l` has homology in degree `l`
where `1` does not bound and none below, and an algebra with unramified homology of degree zero
has no one-forms.

## Main results

* `DerivedGeometry.not_homologyVanishes_freeSection_level`
* `DerivedGeometry.homologyVanishes_freeSection_level`
* `DerivedGeometry.subsingleton_oneForms_level`
* `DerivedGeometry.isEmpty_freeSection_level_equiv_oneForms`
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {l n : ℤ} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {T : SemifreeTuple k}

/-- At level zero a free module on a generator of degree `l` has homology in degree `l`. -/
theorem not_homologyVanishes_freeSection_level (h : ∀ e ∈ R.1.obj.deg 1, R.1.obj.d e ≠ 1)
    (hT : T = freeSectionTuple (fun _ : PUnit.{u + 1} => l) R) :
    ¬ ∀ a, ((T.forms.obj (op ⦋0⦌)).obj a).HomologyVanishes l := by
  subst hT
  exact fun ha => not_homologyVanishes_free h fun u hu =>
    SemifreePair.mem_boundaries_toLevel_zero_iff.1
      (ha (0 : Fin 1) (SemifreePair.mem_cycles_toLevel_zero_iff.2 hu))

/-- At level zero a free module on a generator of degree `l` has no homology below `l`. -/
theorem homologyVanishes_freeSection_level (hn : n < l)
    (hT : T = freeSectionTuple (fun _ : PUnit.{u + 1} => l) R) (a) :
    ((T.forms.obj (op ⦋0⦌)).obj a).HomologyVanishes n := by
  subst hT
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have h : (SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => l).toDGModule.HomologyVanishes n :=
    homologyVanishes_free fun _ hr => G.eq_zero_of_neg (by omega) hr
  intro x hx
  obtain ⟨u, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
  exact SemifreePair.mem_boundaries_toLevel_zero_iff.2
    (h (SemifreePair.mem_cycles_toLevel_zero_iff.1 hx))

/-- An algebra of constants has unramified homology of degree zero. -/
theorem formallyUnramified_zeroHomology {A : CommDGAlgCat.{u} k}
    (h : Function.Surjective (algebraMap k A.obj.carrier)) :
    Algebra.FormallyUnramified k A.zeroHomology :=
  .of_surjective (Algebra.ofId k _) fun r => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨c, hc⟩ := h a.1
    exact ⟨c, congrArg (CommDGAlgCat.toZeroHomology A)
      (Subtype.ext hc : algebraMap k (CommDGAlgCat.zeroCycles A) c = a)⟩

/-- At level zero an algebra with unramified homology of degree zero has no one-forms. -/
theorem subsingleton_oneForms_level {A : CommDGAlgCat.{u} k}
    [Algebra.FormallyUnramified k A.zeroHomology] :
    Subsingleton (canonicalModule k ((tensorForms A).obj (op ⦋0⦌)).zeroHomology 1) := by
  let φ : A ⟶ (tensorForms A).obj (op ⦋0⦌) := (constIncl A).app (op ⦋0⦌)
  have hφ : Function.Bijective φ.hom.toAlgHom := DGModule.constIncl_zero_bijective
  have hs : Function.Surjective (CommDGAlgCat.zeroHomologyMap φ) := fun r => by
    obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := hφ.2 x
    have hy : y ∈ A.obj.deg 0 := by
      rw [← hφ.1 ((CommDGAlgCat.map_decompose φ y 0).trans
        (DirectSum.decompose_of_mem_same _ hx))]
      exact Subtype.property _
    refine ⟨CommDGAlgCat.toZeroHomology A ⟨y, hy, hφ.1 ?_⟩, rfl⟩
    rw [φ.hom.map_d, hdx, map_zero]
  have := Algebra.FormallyUnramified.of_surjective _ hs
  exact (exteriorPower.oneEquiv _ _).toEquiv.subsingleton

/-- The same for the algebra of a free module. -/
theorem subsingleton_oneForms_freeSection_level [Algebra.FormallyUnramified k R.1.zeroHomology]
    (hT : T = freeSectionTuple (fun _ : PUnit.{u + 1} => l) R) :
    Subsingleton (canonicalModule k (T.forms.obj (op ⦋0⦌)).alg.zeroHomology 1) := by
  subst hT
  exact subsingleton_oneForms_level (A := R.1)

/-- Over an algebra with unramified homology of degree zero the free module does not have the
one-forms as homology. -/
theorem isEmpty_freeSection_level_equiv_oneForms [Algebra.FormallyUnramified k R.1.zeroHomology]
    (h : ∀ e ∈ R.1.obj.deg 1, R.1.obj.d e ≠ 1)
    (hT : T = freeSectionTuple (fun _ : PUnit.{u + 1} => l) R) :
    IsEmpty (∀ a, ((T.forms.obj (op ⦋0⦌)).obj a).homology l ≃
      canonicalModule k (T.forms.obj (op ⦋0⦌)).alg.zeroHomology 1) := by
  refine ⟨fun θ => not_homologyVanishes_freeSection_level h hT fun a =>
    (DGModule.homologyVanishes_iff_subsingleton l).2 ?_⟩
  have := subsingleton_oneForms_freeSection_level hT
  exact (θ a).subsingleton

/-- The tuple of the section of `O[l]` at a dg point. -/
theorem Prestack.tupleOf_section_freeSheaf [Algebra ℚ k] (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (((InfinityCat.homVertexEquiv _ _).symm (freeSheaf Y l).1.1.1).app _ y) =
      freeSectionTuple (fun _ : PUnit.{u + 1} => l) (algebraOf ((dgPoints.algebra Y).app _ y)) :=
  congrArg (fun φ : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => tupleOf (φ.app _ y))
    ((InfinityCat.homVertexEquiv _ _).symm_apply_apply
      (dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => l))

end DerivedGeometry

end
