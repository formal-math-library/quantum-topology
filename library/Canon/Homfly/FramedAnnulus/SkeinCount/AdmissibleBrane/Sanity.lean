/-
Tests for admissible branes on a given Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane.Linking.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.AdmissibleBrane
import Canon.Lemmas.SkeinCount.ChainBrane
import Canon.Lemmas.SkeinCount.SingleFilm

/-!
# Tests for admissible branes

The main example is `ℝ³ ⊆ ℂ³` with the field `∂/∂x₃` and a four-chain that comes back to `ℝ³` in the
third axis.  A disc whose boundary, a unit circle, moves through the axis keeps its linking number.
-/

namespace SkeinCount.AdmissibleBraneSanity

open Set SkeinsOnBranes
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {ξ : ∀ m : M, TangentSpace IM m}

/-- **The choice of the form does no harm**: `X` always has the orientation of `J`. -/
theorem ambientOrientation_eq (B : AdmissibleBrane J i o ξ) (hJ : IsAlmostComplexStructure J) :
    B.brane.ambientOrientation = almostComplexOrientation hJ := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨b, hb, hbo⟩ := B.brane.isPositive_ambientOrientation () x
  exact hbo.symm.trans (B.isTamed.orientation_eq hb (AlmostComplex.exists_frame hJ x).choose_spec)

/-- **Lagrangians are totally real**: `J` carries no tangent vector of `L` to another. -/
theorem eq_zero_of_apply_eq (B : AdmissibleBrane J i o ξ) {m : M} {v w : TangentSpace IM m}
    (h : J (i m) (mfderiv IM 𝓘(ℝ, E) i m v) = mfderiv IM 𝓘(ℝ, E) i m w) : v = 0 := by
  obtain ⟨form, hJ, brane, rfl, -, -, -, -⟩ := B
  exact eq_zero_of_isLagrangianEmbedding hJ (brane.isLagrangian ()) m v w h

end General

/-- The brane `ℝ³ ⊆ ℂ³` with the field `∂/∂x₃`.  Its chain consists of half-spaces and, twice, the
four-space `{x₁ = y₂, x₂ = y₁}`. -/
noncomputable def crossed : AdmissibleBrane Flat.complexStructure Flat.real
    (Manifold.Orientation.euclidean 3) fun _ => Flat.field where
  form := Flat.symplectic
  isTamed := Flat.isTamed
  brane := Flat.crossed.single 0 (Flat.isTransverseAt_crossed 0)
  map_eq := rfl
  orientation_eq := rfl
  vectorField_eq := rfl
  isCompatible := ⟨Flat.isTamed, (Flat.crossed.startsAlongCovectors 0).startsAlongRays
    (Flat.crossed.isLagrangian 0) Flat.symplectic_dual⟩
  film := Flat.film.single 0 (Flat.isTransverseAt_crossed 0)

/-- **The curve `γ`** in which the chain comes back to `ℝ³` is the third axis. -/
theorem crossing_axis :
    Prod.snd '' crossed.brane.crossing () = {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0} :=
  LinkingSanity.crossing_axis 0

/-- **Transversality.** The disc with the unit circle about `(p, 0, 0)` as its boundary is
transverse to the brane unless the circle meets `γ`. -/
theorem isTransverse_disc_iff {p : ℝ} (hp : 0 ≤ p) :
    crossed.IsTransverse (Disc.movedMap p) ↔ p ≠ 1 :=
  Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Disc.moved p).contMDiff_toFun, h⟩⟩
    (LinkingSanity.isTransverse_disc 0 hp).2.2.2

/-- **The linking number** stays while the boundary of the disc moves through `γ`. -/
theorem linkingNumber_disc {p : ℝ} (hp : 0 ≤ p) (h1 : p ≠ 1) :
    crossed.linkingNumber Flat.isAlmostComplexStructure (Disc.movedMap p) = -1 :=
  (dif_pos (Disc.moved p).contMDiff_toFun).trans ((congrArg Finsupp.degree
    (Disc.linkingNumber_moved 0 hp h1)).trans (Finsupp.degree_single _ _))

end SkeinCount.AdmissibleBraneSanity
