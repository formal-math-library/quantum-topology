import Canon.DerivedGeometry.ProjectiveModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.FreeModuleMaps
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan

/-!
# Retracts in the homotopy category of pairs are retracts over the algebra

A retraction in the homotopy category of the source of an inner fibration whose two maps lie over
identities gives a retraction in the fibre.  So a pair that is a retract of a free module of finite
rank in the homotopy category of pairs, by maps over the identity of its algebra, is finitely
generated projective.

## Main results

* `InfinityCat.exists_retraction_fibre`: retractions in fibres.
* `DerivedGeometry.animatedModules.isFiniteProjective_of_retract`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {q : X ⟶ S} [InnerFibration q]
  {a : S _⦋0⦌}

omit [Quasicategory X] [Quasicategory S] [InnerFibration q] in
/-- An edge over the identity is an edge of the fibre. -/
theorem exists_edge_fibre_eq {x y : (fibre q a : SSet.{u}) _⦋0⦌} (e : Edge x.1 y.1)
    (he : q.app _ e.edge = (Edge.id a).edge) : ∃ e' : Edge x y, e'.edge.1 = e.edge := by
  have hmem : e.edge ∈ (fibre q a).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff a _).2 ⟨SimplexCategory.σ 0, he.symm⟩
  exact ⟨Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩

/-- **Retractions in a fibre.**  Two maps between objects of a fibre over identities whose
composite is the identity in the homotopy category of the source give a retraction in the
fibre. -/
theorem exists_retraction_fibre {x y : (fibre q a : SSet.{u}) _⦋0⦌}
    (i : Edge x.1 y.1) (r : Edge y.1 x.1) (hx : q.app _ x.1 = a) (hy : q.app _ y.1 = a)
    (hi : HomotopyCategory.homMk (i.map q).toTruncated =
      eqToHom (congrArg HomotopyCategory.mk (hx.trans hy.symm)))
    (hr : HomotopyCategory.homMk (r.map q).toTruncated =
      eqToHom (congrArg HomotopyCategory.mk (hy.trans hx.symm)))
    (hir : HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      𝟙 (HomotopyCategory.mk (V := (truncation 2).obj X) x.1)) :
    ∃ (i' : Edge x y) (r' : Edge y x), Nonempty (Edge.CompStruct i' r' (Edge.id x)) := by
  have := quasicategory_fibre q a
  let ι := (fibre q a).ι
  obtain ⟨i₁, hi₁, ci⟩ := exists_edge_over_id i hx hy hi
  obtain ⟨r₁, hr₁, cr⟩ := exists_edge_over_id r hy hx hr
  obtain ⟨i', hi'⟩ := exists_edge_fibre_eq i₁ hi₁
  obtain ⟨r', hr'⟩ := exists_edge_fibre_eq r₁ hr₁
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom i' ≫ homotopyHom r')
  have hci : HomotopyCategory.homMk (i'.map ι).toTruncated =
      HomotopyCategory.homMk i.toTruncated := by
    rw [← ci]
    exact congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext hi')
  have hcr : HomotopyCategory.homMk (r'.map ι).toTruncated =
      HomotopyCategory.homMk r.toTruncated := by
    rw [← cr]
    exact congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext hr')
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff i' r' c).2 hc.symm
  have hcomp : HomotopyCategory.homMk (c.map ι).toTruncated =
      𝟙 (HomotopyCategory.mk (V := (truncation 2).obj X) x.1) := by
    refine ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.map ι⟩).symm.trans ?_
    exact (congrArg₂ (· ≫ ·) hci hcr).trans hir
  have hinv : X.IsInvertibleEdge (c.map ι).edge := by
    rw [SSet.isInvertibleEdge_iff_isIso_homMk, hcomp]
    exact IsIso.id _
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre c
    (isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration q› (c.map ι) hinv)
  obtain ⟨r'', hr''⟩ := TwoCells.exists_homMk_eq (homotopyHom r' ≫ homotopyHom I.inv)
  refine ⟨i', r'', (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [hr'', ← Category.assoc, ← hc]
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId⟩

end InfinityCat

namespace DerivedGeometry.animatedModules

open InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- **A retract of a free module of finite rank is finitely generated projective.**  The two maps
lie over the identity of the algebra and compose to the identity in the homotopy category of
pairs. -/
theorem isFiniteProjective_of_retract {X : (animatedModules k) _⦋0⦌} {m : ℕ}
    (i : SSet.Edge X (free m ((toAlgebra k).app _ X)))
    (r : SSet.Edge (free m ((toAlgebra k).app _ X)) X)
    (hi : homotopyHom (i.map (toAlgebra k)) =
      eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X)).symm))
    (hr : homotopyHom (r.map (toAlgebra k)) =
      eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))))
    (hir : homotopyHom i ≫ homotopyHom r = 𝟙 (homotopyObj X)) :
    IsFiniteProjective X := by
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have := Cotangent.quasicategory_animatedAlgebras k
  have : SSet.Quasicategory (animatedModules k) := inferInstanceAs (SSet.Quasicategory
    (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _ : SSet.{u + 1}))
  exact ⟨m, exists_retraction_fibre (x := overSelf X)
    (y := freeOver m ((toAlgebra k).app _ X)) i r rfl (toAlgebra_free m _) hi hr hir⟩

end DerivedGeometry.animatedModules

end
