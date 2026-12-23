/-
The disks over a surface.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.NerveConstCocone
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# The disks over a surface

The disks over a surface `M` have a first object, the empty disk: it has an edge to every disk
over `M`.  So, in a target whose underlying ∞-category is the nerve of a category, the colimit
over the disks over `M` of a constant diagram is its value, and a functor on surfaces that is
constant is a left Kan extension of its restriction to disks.

## Main results

* `FactorizationHomology.exists_forall_nonempty_edge_disksOver`: the empty disk has an edge to
  every disk over a surface.
* `FactorizationHomology.isLeftKanExtendedFromDisk2_of_underlyingMap_eq_const`: a constant
  functor is a left Kan extension of its restriction to disks.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace InfinityCat

/-- An edge between two vertices of a full simplicial subset lies in it. -/
theorem edge_mem_fullSubcomplex {X : SSet.{u}} {P : Set (X _⦋0⦌)} (x : X _⦋1⦌)
    (h₁ : X.δ 1 x ∈ P) (h₀ : X.δ 0 x ∈ P) : x ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := by
  intro v
  obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
    have h := SimplexCategory.eq_const_of_zero v
    have h1 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))
    have h0 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))
    generalize v.toOrderHom 0 = i at h
    subst h
    rw [h1, h0]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact h₁
  · exact h₀

end InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- The disks over a surface have a first object: the empty disk over a surface `M`, the
morphism to `M` from the empty surface, has an edge to every disk over `M`. -/
theorem exists_forall_nonempty_edge_disksOver (b : Bool) (M : Surface.{u} s) :
    ∃ k₀ : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) _⦋0⦌,
      ∀ k : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) _⦋0⦌, Nonempty (Edge k₀ k) :=
  OperadicNerve.exists_forall_nonempty_edge_subcomplexOver
    (fun _ _ f => Surface.Hom.injective f) (Disk2Op s b)
    (fun x h₁ h₀ => edge_mem_fullSubcomplex x ((vertex_mem_fullSubcomplex_iff _).1 h₁)
      ((vertex_mem_fullSubcomplex_iff _).1 h₀))
    (M.restrict ⊥)
    ((vertex_mem_fullSubcomplex_iff _).2 fun _ =>
      show Surface.IsDiskUnion b (M.restrict ⊥) from Surface.IsDiskUnion.of_isEmpty b _)
    (fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z) M (Mfld2Op.vertex M) rfl

/-- A constant functor is a left Kan extension of its restriction to disks, in a target whose
underlying ∞-category is the nerve of a category: the colimit over the disks over a surface of
a constant diagram is its value, because the empty disk has an edge to every disk over the
surface. -/
theorem isLeftKanExtendedFromDisk2_of_underlyingMap_eq_const {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1})) (b : Bool) (F : (Mfld2Op.{u} s).1 ⟶ V)
    (hF : F ≫ q = (Mfld2Op.{u} s).2) (y : (underlying q : SSet.{u + 1}) _⦋0⦌)
    (hy : underlyingMap F hF = const y) : IsLeftKanExtendedFromDisk2.{u, v} s b q F := by
  intro M _
  refine (isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ F hF).1 ?_
  rw [hy, comp_const, const_app_vertex]
  refine (isColimitCocone_comp_iso_iff e.inv _ _).1 ?_
  rw [const_comp]
  obtain ⟨k₀, hk⟩ := exists_forall_nonempty_edge_disksOver b M
  exact isColimitCocone_const_nerve.{u, u + 1} _ k₀ hk

end FactorizationHomology
