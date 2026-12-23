/-
2-bordisms between Moore bordisms of signed points as oriented bordisms with corners.
-/
import Canon.Bordism.TwoBordism
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSlab
import Canon.Bridge.Proofs.Bord2.Geometry.Square

/-!
# Oriented squares

For signs in `ℤˣ` the square of a 2-bordism is oriented by the signs of the surface: it is then an
oriented bordism from the slab of the source to that of the target.

## Main definitions

* `Bridge.Bord2.squareOrientation S`, `Bridge.Bord2.orientedSquare S`: the oriented square.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y} {S : Canon.TwoBordism M N}

/-- The map of a square into the normalised surface is smooth. -/
theorem contMDiff_squarePoint :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (squarePoint (S := S)) :=
  (normaliseSurface S).toSubmanifold.contMDiff_of_incl isSmoothDomain_squareVal.contMDiff

/-- The map of a square into the normalised surface is a local isomorphism on tangent spaces. -/
theorem bijective_mfderiv_squarePoint (z : Square S) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡 2) (squarePoint (S := S)) z) :=
  bijective_mfderiv_of_incl ((contMDiff_squarePoint z).mdifferentiableAt (by simp))
    (by rw [finrank_prod, finrank_euclideanSpace_fin])
    (DomainChart.injective_mfderiv_val (exists_squareChart S) z)

/-- The orientation of a square by the signs of the surface. -/
def squareOrientation (S : Canon.TwoBordism M N) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 1)) (Square S) :=
  (Manifold.Orientation.ofOther (normaliseSurface S).toSubmanifold.orientation).comap squarePoint
    (contMDiff_squarePoint.of_le (by simp)) bijective_mfderiv_squarePoint

/-- A map into a square preserves orientations as soon as its composite into the surface does. -/
theorem preservesAt_square {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace H Q] [IsManifold I 1 Q] {o : Manifold.Orientation I Q} {f : Q → Square S}
    {q : Q} (hf : MDifferentiableAt I ((𝓡∂ 1).prod (𝓡∂ 1)) f q)
    (h : o.PreservesAt (Manifold.Orientation.ofOther (normaliseSurface S).toSubmanifold.orientation)
      (squarePoint ∘ f) q) :
    o.PreservesAt (squareOrientation S) f q :=
  Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ (contMDiff_squarePoint.of_le (by simp))
      bijective_mfderiv_squarePoint (f q))
    h ((contMDiff_squarePoint _).mdifferentiableAt (by simp)) hf

/-- A frame of a slab and the sign of its image on the normalised curve. -/
theorem exists_slab_sign (z : Slab M) : ∃ s : ℤˣ,
    IsPositiveFrame (orientationOfSign ((slabOrientation M).toFun z) s)
      (fun i => (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
        (Fin.cast finrank_euclideanSpace_fin i)) ∧
      (normalise M).toSubmanifold.HasSign (slabVal z)
        (fun i => mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) (slabVal (M := M)) z
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) s :=
  exists_hasSign_of_preservesAt (g := slabPoint (M := M))
    ((contMDiff_slabPoint z).mdifferentiableAt (by simp)) finrank_euclideanSpace_fin
    (DomainChart.injective_mfderiv_val (exists_slabChart M) z) _
    (Manifold.Orientation.preserves_comap _ _ (contMDiff_slabPoint.of_le (by simp))
      bijective_mfderiv_slabPoint z)

/-- The collar of the source preserves orientations. -/
theorem preserves_squareSourceCollar (S : Canon.TwoBordism M N) :
    (BordismB.halfLine.prod (slabOrientation M)).Preserves (squareOrientation S)
      (squareSourceCollar S) := fun p => by
  obtain ⟨s, hs, hsign⟩ := exists_slab_sign p.2
  refine preservesAt_square (((squareSourceCollar_spec S).1.contMDiff p).mdifferentiableAt
    (by simp)) (preservesAt_collar (g := squarePoint ∘ squareSourceCollar S) (Homeomorph.refl _)
      contDiff_id (isCollarProfile_square S) isSmoothDomain_slabVal.contMDiff (fun _ => rfl) p
      finrank_euclideanSpace_fin _ hs ?_)
  have h := ((agreeOn_square_bottom S (squareProfile S (halfLineCoord p.1), slabVal p.2)
    (squareProfile_mem S p.1).1.2).2 _ _).2
      ((normalise M).toSubmanifold.hasSign_cylinderFrame hsign _)
  rw [show ⇑(Homeomorph.refl (ℝ × ℝ × BordismAmbient)) = id from rfl, fderiv_id]
  exact h

/-- The collar of the target reverses orientations. -/
theorem reverses_squareTargetCollar (S : Canon.TwoBordism M N) :
    (BordismB.halfLine.prod (slabOrientation N)).Reverses (squareOrientation S)
      (squareTargetCollar S) := by
  rw [← Manifold.Orientation.neg_preserves_iff, ← Manifold.Orientation.prod_neg]
  intro p
  obtain ⟨s, hs, hsign⟩ := exists_slab_sign p.2
  refine preservesAt_square (((squareTargetCollar_spec S).1.contMDiff p).mdifferentiableAt
    (by simp)) (preservesAt_collar (g := squarePoint ∘ squareTargetCollar S) (reflectLine _)
      (contDiff_reflectLine _) (isCollarProfile_square S) isSmoothDomain_slabVal.contMDiff
      (fun _ => rfl) p finrank_euclideanSpace_fin
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis) (s := -s) ?_ ?_)
  · exact (congrArg (fun o => IsPositiveFrame o _) (orientationOfSign_neg _ s)).mpr hs
  · refine hasSign_reflect _ ?_ _ _
    exact ((agreeOn_square_top S (1 - squareProfile S (halfLineCoord p.1), slabVal p.2)
      (show 1 - squareWidth S < 1 - squareProfile S _ by
        linarith [(squareProfile_mem S p.1).1.2])).2 _ _).2
      ((normalise N).toSubmanifold.hasSign_cylinderFrame hsign _)

/-- A 2-bordism of signed points as an oriented bordism with corners between the oriented
slabs. -/
def orientedSquare (S : Canon.TwoBordism M N) :
    BordismB.TwoBordism (orientedSlab M) (orientedSlab N) where
  carrier := Square S
  topologicalSpace := inferInstanceAs (TopologicalSpace (Square S))
  t2Space := inferInstanceAs (T2Space (Square S))
  compactSpace := inferInstanceAs (CompactSpace (Square S))
  chartedSpace :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
      (Square S))
  isManifold := inferInstanceAs (IsManifold ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (Square S))
  orientation := squareOrientation S
  sourceCollar := squareSourceCollar S
  targetCollar := squareTargetCollar S
  inCollar := squareInCollar S
  outCollar := squareOutCollar S
  isLocalDiffeomorph_sourceCollar := (squareSourceCollar_spec S).1
  injective_sourceCollar := (squareSourceCollar_spec S).2.1
  preserves_sourceCollar := preserves_squareSourceCollar S
  isLocalDiffeomorph_targetCollar := (squareTargetCollar_spec S).1
  injective_targetCollar := (squareTargetCollar_spec S).2.1
  reverses_targetCollar := reverses_squareTargetCollar S
  isLocalDiffeomorph_inCollar := (squareInCollar_spec S).1
  injective_inCollar := (squareInCollar_spec S).2.1
  isLocalDiffeomorph_outCollar := (squareOutCollar_spec S).1
  injective_outCollar := (squareOutCollar_spec S).2.1
  disjoint_range_sourceCollar_targetCollar := (square S).disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := (square S).disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := squareSourceCollar_squareInCollar S
  exists_sourceCollar_outCollar := squareSourceCollar_squareOutCollar S
  exists_targetCollar_inCollar := squareTargetCollar_squareInCollar S
  exists_targetCollar_outCollar := squareTargetCollar_squareOutCollar S
  boundary_eq := by
    show ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Square S) = _
    exact boundary_square S

end Bridge.Bord2
