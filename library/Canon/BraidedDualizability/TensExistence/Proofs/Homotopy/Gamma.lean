import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsPlane
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# The homotopy categories on points of a symmetric monoidal Segal space

For a symmetric monoidal (m + 1)-fold Segal space `T` the homotopy categories on the points of
the first direction of the values `T⟨p⟩` form a diagram of categories over Segal's category whose
Segal functors are equivalences, so that the category at `⟨1⟩` is symmetric monoidal.

## Main definitions and results

* `BraidedDualizability.hoPointsDiagram hT`: the diagram.
* `BraidedDualizability.segalDiagram_hoPointsDiagram`: its Segal functors are equivalences.
* `BraidedDualizability.isPinned_plane`: the plane in which duals of objects are read is pinned.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace BraidedDualizability

variable {m : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)}

/-- The first direction of a value of a symmetric monoidal Segal space is a Segal space. -/
theorem isSegalSpace_firstSlice (hT : IsSymmetricMonoidal T) (p : SegalGamma) :
    IsSegalSpace ((T.obj p).slice 0 (zeroIndex (m + 1))) :=
  (hT.1 p).1 0 _

/-- The homotopy categories on points of the values, as a diagram over Segal's category. -/
noncomputable def hoPointsDiagram (hT : IsSymmetricMonoidal T) : SegalGamma ⥤ Cat.{u, u} where
  obj p := Cat.of (HoPoint (isSegalSpace_firstSlice hT p))
  map f := (HoPoint.map (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (m + 1))).op
    (T.map f))).toCatHom
  map_id p := by
    rw [T.map_id]
    exact Cat.Hom.ext HoPoint.map_id
  map_comp f g := by
    rw [T.map_comp]
    refine Cat.Hom.ext ?_
    exact HoPoint.map_comp (hZ' := isSegalSpace_firstSlice hT _)
      (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (m + 1))).op (T.map f))
      (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (m + 1))).op (T.map g))

/-- The Segal functors of the homotopy categories on points are equivalences. -/
theorem segalDiagram_hoPointsDiagram (hT : IsSymmetricMonoidal T) :
    SegalDiagram (hoPointsDiagram hT) := fun p =>
  HoPoint.isEquivalence_pi' (ι := Fin p)
    (W := fun _ => (T.obj (1 : ℕ)).slice 0 (zeroIndex (m + 1)))
    (isSegalSpace_firstSlice hT p) (fun _ => isSegalSpace_firstSlice hT _)
    (fun β => Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (m + 1))).op
      (T.map (SegalGamma.segalMorphism p β)))
    (fun b => hT.2 p (op ((sliceFunctor 0 (zeroIndex (m + 1))).obj b.unop)))

/-- The plane in which duals of objects are read is pinned. -/
theorem isPinned_plane (hT : IsSymmetricMonoidal T) : Bridge.IsPinned (Bridge.deloopingPlane T) :=
  Bridge.isPinned_deloopingPlane T (fun p => (hT.1 p).1) hT.2

end BraidedDualizability
