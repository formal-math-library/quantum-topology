import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Conditions
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Quasi-smoothness of isomorphic animated algebras

Semifree algebras with isomorphic animated algebras are joined by a quasi-isomorphism, which is
smooth, so quasi-smoothness with `H₀` of finite type passes between them.

## Main results

* `DerivedGeometry.finiteType_isQuasiSmooth_of_iso`: the transfer.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Finite type and quasi-smoothness pass along isomorphisms of animated algebras.** -/
theorem finiteType_isQuasiSmooth_of_iso [IsNoetherianRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {R S : (semifreeAlgebras k).Obj}
    (c : SSet.hoObj ((toAnimated k).app _ (vertexOf R)) ≅
      SSet.hoObj ((toAnimated k).app _ (vertexOf S)))
    (h : Algebra.FiniteType k R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R) :
    Algebra.FiniteType k S.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra S := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨φ, hφ⟩ := exists_map_model hT c.hom
  obtain ⟨hflat, hs⟩ := (isSmooth_toAnimated_morphismEdge_iff φ).1
    (animatedAlgebras.isSmooth_of_isInvertibleEdge ((morphismEdge (homOfMap φ)).map (toAnimated k))
      ((isInvertibleEdge_iff_isIso_class _).2 (by
        show IsIso (imageClass (toAnimated k) (classOfHom (homOfMap φ)))
        rw [hφ]
        infer_instance)))
  have := h.1
  have hft : Algebra.FiniteType k S.1.zeroHomology := by
    refine RingHom.finiteType_algebraMap.1 ?_
    rw [← (mapZeroHomology φ).comp_algebraMap]
    exact (RingHom.FiniteType.of_finitePresentation hs.finitePresentation).comp (RingHom.finiteType_algebraMap.2 h.1)
  exact ⟨hft, isQuasiSmoothAlgebra_of_smooth hflat hs R.2 S.2 h.2⟩

end DerivedGeometry

end
