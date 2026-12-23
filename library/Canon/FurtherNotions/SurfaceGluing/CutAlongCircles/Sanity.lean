import Canon.LinearAlgebra.Lagrangian.Sanity
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutExists
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutUnique
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.FurtherNotions.SurfaceGluing.CutAlongCircles

/-!
# Tests for surfaces that are cut along circles

* Real example: a round sphere with marked points at its poles, cut along the equator, is two such
  spheres.
* A surface can be cut exactly along finitely many disjoint circles with collars that avoid the
  marked points, and the result is unique, with its marked points and Lagrangian subspace.
* Values: there are two more marked points for each circle; the rims of the identified discs are
  the circles; ribbons run over the new points; off the circles the classes of the Lagrangian
  subspace agree with old ones.
* What fails: widths `0` and `1`, a surface as a cut of itself, a circle through a marked point, a
  mirrored collar.
* The notion is that of `FurtherTheory.FRSGluing`.
-/

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing.CutTest

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere (S2 ofSpace)
open FurtherTheory.FRSGluing (SurfaceCut)
open FurtherNotions.SurfaceGluing.CutAlongCircles (equivSurfaceCut)
open scoped Manifold ContDiff Topology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ Γ' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}

/-- The notion is that of `FurtherTheory.FRSGluing`, field by field. -/
theorem exists_equiv_surfaceCut : ∃ e : CutAlongCircles E f ε U Γ ≃ SurfaceCut E f ε U Γ,
    ∀ K, (e K).rest = K.rest ∧ (e K).cap = K.cap ∧ (e K).cobordism = K.cobordism :=
  ⟨equivSurfaceCut, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Real example: the round sphere with a marked point at each pole, cut along its equator.  The
northern half gets a lower hemisphere with `(U, -)` at its pole, the southern half an upper one with
`(U, +)`. -/
theorem exists_cut_poleSphere (s : Bool → Bool) (c : Bool → C) (U : C) {f : Unit → S2 → S2}
    (hf : ∀ u, |height u| < 1 / 2 → f () u = u) :
    ∃ K : CutAlongCircles (poleSphere s c) f (1 / 2) (fun _ => U)
        (twoPoleSpheres s (! ·) c fun _ => U), K.rest = equatorRest ∧ K.cap = equatorCap := by
  obtain ⟨K, h1, h2⟩ := exists_surfaceCut_poleSphere s c hf U
  exact ⟨equivSurfaceCut.symm K, h1, h2⟩

/-- A decorated surface can be cut exactly along finitely many disjoint circles with collars that
avoid the marked points. -/
theorem exists_cut_iff : (∃ Γ, Nonempty (CutAlongCircles E f ε U Γ)) ↔
    Finite ι ∧ (0 < ε ∧ ε < 1) ∧ (∀ m ∈ E.marks, m.pt ∉ equators f) ∧
      (∀ i u, |height u| < ε →
        IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := E.surface) (f i) u) ∧
      ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v := by
  constructor
  · rintro ⟨Γ, ⟨K⟩⟩
    exact ⟨(equivSurfaceCut K).toPieces.finite_index, K.width, K.marks_notMem, K.collar_oriented,
      K.collar_injective⟩
  · rintro ⟨_, hε, hm, ho, hi⟩
    obtain ⟨N, ⟨K⟩⟩ := exists_cutPieces hε ho hi
    obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing N
    obtain ⟨L, hL⟩ := LinearMap.BilinForm.exists_isLagrangian β
    obtain ⟨Γ, ⟨K'⟩⟩ := exists_surfaceCut K hm ⟨β, hβ, hL⟩ U
    exact ⟨Γ, ⟨equivSurfaceCut.symm K'⟩⟩

/-- The cut surface is unique: two cuts along the same circles are diffeomorphic by a map that
matches the pieces, the marked points and the Lagrangian subspaces. -/
theorem exists_diffeomorph (K : CutAlongCircles E f ε U Γ) (K' : CutAlongCircles E f ε U Γ') :
    ∃ h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      Γ.surface.orientation.Preserves Γ'.surface.orientation h ∧
      (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u) ∧
      (∀ x s v V, HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V ↔ HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ Γ.lagrangian ↔ a ∈ Γ'.lagrangian :=
  exists_diffeomorph_surfaceCut (equivSurfaceCut K) (equivSurfaceCut K')

section Values

variable (K : CutAlongCircles E f ε U Γ)
include K

/-- A value: the cut surface has two more marked points for each circle. -/
theorem card_marks : Nat.card Γ.marks = Nat.card E.marks + 2 * Nat.card ι :=
  card_marks_of_isMarked (equivSurfaceCut K).isMarked

/-- A value: on top of the cylinder the rims of the hemispheres go to the circles. -/
theorem proj_rim (i : ι) (b : Bool) {u : S2} (hu : height u = 0) :
    K.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i b u) =
      K.cobordism.toBordismB.outEnd (f i u) :=
  (equivSurfaceCut K).proj_rim i b hu

/-- A value: below the top a ribbon of the colour `U i` runs over each of the two poles of a pair. -/
theorem exists_ribbon (i : ι) (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ K.cobordism.graph.figure.1,
      z.1 = K.proj (projIcc (0 : ℝ) 1 zero_le_one t, K.cap i b (ofSpace (pole b))) ∧
        z.2.2.2 = U i := by
  obtain ⟨m, hm, hp, -, hU, -⟩ := K.marks_new i b
  have h := K.ribbons.ge (show _ ∈ (verticalFigure Γ _).1 from
    ⟨m, hm, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)
  exact ⟨_, h.1, by rw [← hp], hU⟩

/-- A value: off the circles a class of the Lagrangian subspace agrees with one of the old
Lagrangian subspace. -/
theorem exists_map_eq (r : C(↥(equators f)ᶜ, Γ.surface.carrier)) (hr : ∀ x, r x = K.rest x)
    {a : singularCohomologyB ℝ Γ.surface.carrier ℝ 1} (ha : a ∈ Γ.lagrangian) :
    ∃ b ∈ E.lagrangian, singularCohomologyB.map ℝ ℝ 1 r a =
      singularCohomologyB.map ℝ ℝ 1 ⟨Subtype.val, continuous_subtype_val⟩ b := by
  rw [K.lagrangian] at ha
  obtain ⟨w, hw, rfl⟩ := ha
  refine ⟨_, hw, ?_⟩
  rw [show r = (equivSurfaceCut K).toPieces.restMap from ContinuousMap.ext hr]
  exact (equivSurfaceCut K).isCobordism.map_inEnd w

end Values

section Fails

/-- What fails: widths `0` and `1`. -/
theorem isEmpty_width :
    IsEmpty (CutAlongCircles E f 0 U Γ) ∧ IsEmpty (CutAlongCircles E f 1 U Γ) :=
  ⟨⟨fun K => K.width.1.false⟩, ⟨fun K => K.width.2.false⟩⟩

/-- What fails: a surface is no cut of itself along circles. -/
theorem isEmpty_self [Nonempty ι] : IsEmpty (CutAlongCircles E f ε U E) := ⟨fun K => by
  have := (equivSurfaceCut K).toPieces.finite_index
  have h := card_marks K
  have := Nat.card_pos (α := ι)
  omega⟩

/-- What fails: a circle through a marked point. -/
theorem isEmpty_through_mark {m : MarkedPoint C E.surface} (hm : m ∈ E.marks) {i : ι} {u : S2}
    (hu : height u = 0) (hi : f i u = m.pt) : IsEmpty (CutAlongCircles E f ε U Γ) :=
  ⟨fun K => K.marks_notMem m hm (mem_iUnion.2 ⟨i, u, hu, hi⟩)⟩

/-- What fails: the reflection `(x, y, z) ↦ (x, -y, z)` of the round sphere reverses orientation. -/
theorem isEmpty_flip (s : Bool → Bool) (c : Bool → C) {U : Unit → C} :
    IsEmpty (CutAlongCircles (poleSphere s c) (fun _ => DefectTQFT.RoundSheets.flip) ε U Γ) :=
  ⟨fun K => by
    have h0 : height (ofSpace (1, 0, 0)) = 0 := by
      rw [height, FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength (by
        norm_num [DefectTQFT.RoundSphere.sqLength])]
    exact (K.collar_oriented () (ofSpace (1, 0, 0)) (by
      rw [h0, abs_zero]
      exact K.width.1)).2.not_neg (DefectTQFT.RoundSheets.reverses_flip _)⟩

end Fails

end FurtherNotions.SurfaceGluing.CutTest

end
