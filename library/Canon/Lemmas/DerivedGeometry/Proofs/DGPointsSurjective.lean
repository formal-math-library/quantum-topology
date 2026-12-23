import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Every point lies under a dg point

Over a `ℚ`-algebra every animated algebra is that of a semifree dg algebra up to equivalence, and
points of a prestack move along equivalences of their animated algebras; so every point of a
prestack is isomorphic to the point under a dg point.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_iso`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every animated algebra receives an invertible edge from that of a semifree dg algebra. -/
theorem exists_invertibleEdge_toAnimated (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ (v : (DGAlgebra k) _⦋0⦌) (e : (animatedAlgebras k) _⦋1⦌),
      (animatedAlgebras k).δ 1 e = (toAnimated k).app _ v ∧ (animatedAlgebras k).δ 0 e = A ∧
        (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  have hF := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_toAnimated k)
  let F := (hoFunctor.map (toAnimated k)).toFunctor
  obtain ⟨v, hv⟩ := HomotopyCategory.mk_surjective (F.objPreimage (SSet.hoObj A))
  have i : SSet.hoObj ((toAnimated k).app _ v) ≅ SSet.hoObj A :=
    (eqToIso (congrArg F.obj hv) : F.obj (SSet.hoObj v) ≅ _) ≪≫ F.objObjPreimageIso (SSet.hoObj A)
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq i.hom
  refine ⟨v, e.edge, e.src_eq, e.tgt_eq, ?_⟩
  refine (SSet.isInvertibleEdge_iff_isIso_homMk e).2 ?_
  rw [he]
  exact i.isIso_hom

/-- **Every point is isomorphic to the point under a dg point.** -/
theorem exists_dgPoint_iso (Y : Prestack k) (σ : Y.points _⦋0⦌) :
    ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj σ) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨v, f, h₁, h₀, hf⟩ := exists_invertibleEdge_toAnimated (Y.proj.app _ σ)
  obtain ⟨e, he₀, he⟩ := SSet.leftFibrations.exists_edge_to_of_invertible Y.property σ f
    h₀ hf
  have hw : Y.proj.app _ (Y.points.δ 1 e) = (toAnimated k).app _ v := by
    rw [δ_naturality_apply, he, h₁]
  refine ⟨⟨(Y.points.δ 1 e, v), hw⟩, ?_⟩
  let E : SSet.Edge (Y.points.δ 1 e) σ := SSet.Edge.mk e rfl he₀
  have hE : IsIso (HomotopyCategory.homMk E.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk E).1
      (SSet.leftFibrations.isInvertibleEdge_of_map Y.property (he.symm ▸ hf))
  exact ⟨@asIso _ _ _ _ _ hE⟩

end DerivedGeometry.Prestack

end
