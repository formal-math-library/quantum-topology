import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.FurtherNotions.SectionLocus.FiniteEquations

/-!
# Points of an ind-projective functor come from algebras of finite type

A point in an algebra `A` of a functor that is ind-projective over a scheme locally of finite type
over a field comes from a subalgebra of `A` of finite type.  If the image of the point lies in an
open part of the scheme, so does that of the point of the subalgebra, chosen large enough.

## Main results

* `AlgebraicGeometry.IsIndProjectiveOnAlgebras.exists_subalgebra_map_eq`
-/

universe u w

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry

/-- **A point of an ind-projective functor over an open part of the base comes from a subalgebra of
finite type.** -/
theorem IsIndProjectiveOnAlgebras.exists_subalgebra_map_eq {k : Type u} [Field k]
    {F : CommAlgCat.{u} k ⥤ Type (max u w)} {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom]
    {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w}}
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) {A : CommAlgCat.{u} k}
    (x : F.obj A) {U : Y.left.Opens} (hx : Set.range (p.app A x).down.left ⊆ (U : Set Y.left)) :
    ∃ (S : ReducedPoints.FGSubalgebra A) (y : F.obj (CommAlgCat.of k S.1)),
      F.map (CommAlgCat.ofHom S.1.val) y = x ∧
        Set.range (p.app _ y).down.left ⊆ (U : Set Y.left) := by
  obtain ⟨J, _, _, Z, ι, hZ, hq⟩ := hp
  obtain ⟨j, ⟨z⟩, rfl⟩ := hZ.exists_preimage A x
  obtain ⟨q, hq, hqι⟩ := hq j
  have := hq.locallyOfFiniteType
  let V : (Z.obj j).left.Opens := q.left ⁻¹ᵁ U
  have : LocallyOfFiniteType (openOver V).hom :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ (Z.obj j).hom))
  have key {B : CommAlgCat.{u} k} (z) :
      (p.app B ((ι j).app B ⟨z⟩)).down = z ≫ q :=
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hqι B) ⟨z⟩)).symm
  obtain ⟨z', hz', -⟩ := openOver_lift V z (by
    rintro _ ⟨t, rfl⟩
    exact hx ⟨t, congrArg (fun f : (algSpec (CommRingCat.of k)).obj (.op A) ⟶ Y => f.left t)
      (key z)⟩)
  obtain ⟨S, a, ha⟩ := Scheme.exists_subalgebra_point (X := openOver V) z'
  refine ⟨S, (ι j).app _ ⟨a ≫ openι V⟩, ?_, ?_⟩
  · refine (NatTrans.naturality_apply (ι j) _ _).symm.trans
      (congrArg (fun z => (ι j).app A ⟨z⟩) ?_)
    exact (Category.assoc _ a (openι V)).symm.trans ((congrArg (· ≫ openι V) ha).trans hz')
  · rintro _ ⟨t, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg
      (fun f : (algSpec (CommRingCat.of k)).obj (.op (CommAlgCat.of k S.1)) ⟶ Y => f.left t)
      (key (a ≫ openι V))) (a.left t).2

end AlgebraicGeometry

end
