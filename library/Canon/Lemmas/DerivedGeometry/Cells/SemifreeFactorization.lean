import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects

/-!
# Maps of semifree algebras as cell extensions followed by invertible maps

A map that is surjective with acyclic kernel is bijective on homology, so between semifree
algebras it gives an invertible edge of the infinity-category of dg algebras.  Applied to the
factorisation of a map of semifree algebras this writes every such map as a cell extension
followed by an invertible one.

* `DerivedGeometry.isHomologyBijective_of_surjective`: acyclic surjections.
* `DerivedGeometry.CellExtension.semifreeTotal`: an extension, as a semifree algebra.
* `DerivedGeometry.CellExtension.exists_semifree_factorization`: the factorisation.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A surjection in whose kernel every cycle bounds is bijective on homology. -/
theorem isHomologyBijective_of_surjective {R S : CommDGAlgCat.{u} k} (f : R ⟶ S)
    (hf : Function.Surjective f.hom.toAlgHom)
    (hker : ∀ a, f.hom.toAlgHom a = 0 → R.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ R.obj.d c = a) :
    IsHomologyBijective f := by
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := hf y
    obtain ⟨c, hc, hdc⟩ := hker (R.obj.d a) ((f.hom.map_d a).trans hy) (R.obj.d_d a)
    refine ⟨a - c, 0, ?_, ?_⟩
    · rw [map_sub, hdc, sub_self]
    · rw [map_sub, hc, sub_zero, map_zero, add_zero]
  · obtain ⟨e, rfl⟩ := hf b
    obtain ⟨c, -, hdc⟩ := hker (a - R.obj.d e)
      (by rw [map_sub, f.hom.map_d, hb, sub_self]) (by rw [map_sub, ha, R.obj.d_d, sub_zero])
    exact ⟨c + e, by rw [map_add, hdc, sub_add_cancel]⟩

variable [Algebra ℚ k]

/-- The edge of a map bijective on homology between semifree algebras is invertible. -/
theorem IsHomologyBijective.isInvertibleEdge_algebraEdge
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    (hφ : IsHomologyBijective φ) : InfinityCat.IsInvertibleEdge (algebraEdge φ) :=
  hφ.isInvertibleEdge

namespace CellExtension

/-- An extension of a semifree algebra, as a semifree algebra. -/
noncomputable abbrev semifreeTotal {B : (semifreeAlgebras k).Obj}
    (E : CellExtension B.1) : (semifreeAlgebras k).Obj :=
  ⟨E.total, isSemifree_total E B.2⟩

/-- **Every map of semifree algebras is a cell extension followed by a map bijective on
homology**, whose edge is invertible. -/
theorem exists_semifree_factorization {B C : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : B.1 ⟶ C.1) :
    ∃ (E : CellExtension B.1) (q : E.semifreeTotal.1 ⟶ C.1),
      E.incl ≫ q = f ∧ Function.Surjective q.hom.toAlgHom ∧ IsHomologyBijective q ∧
        InfinityCat.IsInvertibleEdge (algebraEdge q) := by
  have hneg : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, ∀ m : ℤ, m < 0 →
      ∀ a ∈ R.1.obj.deg m, a = 0 := fun R m hm a ha =>
    (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) a ha
  obtain ⟨E, q, hq, hsurj, hker⟩ := exists_factorization f (hneg B) (hneg C)
  have hs := CommDGAlgCat.surjective_of_forall_mem q hsurj
  have hb := isHomologyBijective_of_surjective q hs (CommDGAlgCat.exists_kernel_primitive q hker)
  exact ⟨E, q, hq, hs, hb,
    hb.isInvertibleEdge_algebraEdge (R := E.semifreeTotal) (S := C)⟩

end CellExtension

end DerivedGeometry
