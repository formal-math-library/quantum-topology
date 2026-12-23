/-
The automorphism group functor of an object over the field, and its Hopf algebra.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Automorphism
import Canon.Lemmas.RingTheory.HopfAlgebra.OfPointGroup

/-!
# The automorphism group of an object over the field

The automorphisms of an object `g` over `k` of a cospan form a group functor, with a universal
element over an algebra of finite type when arrows are representable.

## Main results

* `BunUnipotent.Cospan.autFunctor`: the group functor.
* `BunUnipotent.Cospan.HasIsoms.exists_universalPoint`: its universal element.
-/

noncomputable section

universe u

open CategoryTheory

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k}

/-- The base change of an object over the field is natural. -/
theorem map_baseChange (g : d.M.obj (CommAlgCat.of k k)) {C C' : CommAlgCat.{u} k} (f : C ⟶ C') :
    d.M.map f (d.baseChange g C) = d.baseChange g C' :=
  (map_map _ _ _ _).trans (congrArg (fun φ ↦ d.M.map φ g)
    (CommAlgCat.hom_ext (Algebra.ext_id _ _ _)))

/-- Changes of algebra keep automorphisms. -/
theorem map_mem_autGroup (g : d.M.obj (CommAlgCat.of k k)) {C C' : CommAlgCat.{u} k} (f : C ⟶ C')
    {p : d.pairs.obj C} (hp : p ∈ d.autGroup g C) : d.pairs.map f p ∈ d.autGroup g C' := by
  have h := Carries.map d (g := d.baseChange g C) (g' := d.baseChange g C) hp f
  rw [map_baseChange] at h
  exact h

variable (d) in
/-- The automorphisms of an object over the field, as a group functor. -/
def autFunctor (g : d.M.obj (CommAlgCat.of k k)) : GroupFunctor k where
  obj C := GrpCat.of (d.autGroup g C)
  map f := GrpCat.ofHom
    (((d.pairs.map f).hom.comp (d.autGroup g _).subtype).codRestrict _
      fun p ↦ map_mem_autGroup g f p.2)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun p ↦ Subtype.ext (map_id_apply d.pairs p.1))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun p ↦
    Subtype.ext (map_map d.pairs f f' p.1).symm)

/-- The pair of a change of algebra of an automorphism. -/
@[simp]
theorem coe_autFunctor_map (g : d.M.obj (CommAlgCat.of k k)) {C C' : CommAlgCat.{u} k} (f : C ⟶ C')
    (p : (d.autFunctor g).obj C) : ((d.autFunctor g).map f p).1 = d.mapArrow f p.1 := rfl

/-- Representable arrows give a universal automorphism over an algebra of finite type. -/
theorem HasIsoms.exists_universalPoint (hd : d.HasIsoms) (g : d.M.obj (CommAlgCat.of k k)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      Algebra.FiniteType k A ∧ Nonempty (CommAlgCat.UniversalPoint (d.autFunctor g) A) := by
  obtain ⟨B, j, p₀, hj, hp₀, hu⟩ := hd (CommAlgCat.of k k) g g
  have hB (C : CommAlgCat.{u} k) (i : CommAlgCat.of k k ⟶ C) : d.M.map i g = d.baseChange g C :=
    congrArg (fun φ ↦ d.M.map φ g) (CommAlgCat.hom_ext (Algebra.ext_id _ _ _))
  refine ⟨B, inferInstance, inferInstance, ?_, ⟨⟨⟨p₀, ?_⟩, fun C ↦ ⟨fun f f' e ↦ ?_, fun q ↦ ?_⟩⟩⟩⟩
  · have : j.hom = Algebra.ofId k B := Algebra.ext_id _ _ _
    rw [this] at hj
    exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_finitePresentation hj)
  · change d.Carries (d.baseChange g B) (d.baseChange g B) p₀
    rw [← hB B j]
    exact hp₀
  · obtain ⟨h, -, huniq⟩ := hu C (j ≫ f) (d.mapArrow f p₀) (by
      have := hp₀.map d f
      rwa [map_map] at this)
    refine (huniq f ⟨rfl, rfl⟩).trans (huniq f' ⟨?_, ?_⟩).symm
    · exact CommAlgCat.hom_ext (Algebra.ext_id _ _ _)
    · exact (congrArg Subtype.val e).symm
  · obtain ⟨h, ⟨-, hh⟩, -⟩ := hu C (CommAlgCat.ofHom (Algebra.ofId k C)) q.1 q.2
    exact ⟨h, Subtype.ext hh⟩

end BunUnipotent.Cospan
