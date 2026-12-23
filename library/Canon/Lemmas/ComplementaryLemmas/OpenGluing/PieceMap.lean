/-
Isomorphisms of pieces of Riemann surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Pieces
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# Isomorphisms of parts of Riemann surfaces

A homeomorphism of two parts of Riemann surfaces, which may have a boundary, is an isomorphism if it
is holomorphic inside.  Isomorphisms can be composed and inverted.

## Main definitions

* `PieceMap`: a pair of inverse maps.

## Main results

* `mapsTo_interior_of_bijOn`: the interior goes to the interior.
* `PieceMap.comp`, `PieceMap.symm`, `PieceMap.of_isOpenEmbedding`, `PieceMap.exists_image`.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The maps `Φ` and `Ψ` are inverse homeomorphisms of the parts `P` and `Q` of two surfaces.  If
`h` holds, `Φ` is holomorphic inside. -/
structure PieceMap (h : Prop) (P : Set X) (Q : Set Y) (Φ : X → Y) (Ψ : Y → X) : Prop where
  bijOn : BijOn Φ P Q
  invOn : InvOn Ψ Φ P Q
  continuousOn : ContinuousOn Φ P
  continuousOn_symm : ContinuousOn Ψ Q
  mdifferentiableOn : h → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior P)

/-- A homeomorphism maps the interior into the interior, by invariance of domain. -/
theorem mapsTo_interior_of_bijOn {P : Set X} {Q : Set Y} {Φ : X → Y} (hb : BijOn Φ P Q)
    (hc : ContinuousOn Φ P) : MapsTo Φ (interior P) (interior Q) :=
  mapsTo_iff_image_subset.2 <| interior_maximal
    ((image_mono interior_subset).trans hb.image_eq.subset)
    (Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := ℂ) rfl
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) (fun y => ⟨chartAt ℂ y, mem_chart_source ℂ y⟩)
      isOpen_interior (hc.mono interior_subset) (hb.injOn.mono interior_subset))

namespace PieceMap

variable {h : Prop} {P : Set X} {Q : Set Y} {R : Set Z} {Φ : X → Y} {Ψ : Y → X}

theorem bijOn_symm (m : PieceMap h P Q Φ Ψ) : BijOn Ψ Q P :=
  m.invOn.symm.bijOn (fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := m.bijOn.surjOn hy
    exact (m.invOn.1 hx).symm ▸ hx) m.bijOn.mapsTo

/-- The interior goes to the interior. -/
theorem mapsTo_interior (m : PieceMap h P Q Φ Ψ) : MapsTo Φ (interior P) (interior Q) :=
  mapsTo_interior_of_bijOn m.bijOn m.continuousOn

/-- Isomorphisms can be composed. -/
theorem comp {Φ' : Y → Z} {Ψ' : Z → Y} (m' : PieceMap h Q R Φ' Ψ') (m : PieceMap h P Q Φ Ψ) :
    PieceMap h P R (Φ' ∘ Φ) (Ψ ∘ Ψ') where
  bijOn := m'.bijOn.comp m.bijOn
  invOn := m.invOn.comp m'.invOn m.bijOn.mapsTo m'.bijOn_symm.mapsTo
  continuousOn := m'.continuousOn.comp m.continuousOn m.bijOn.mapsTo
  continuousOn_symm := m.continuousOn_symm.comp m'.continuousOn_symm m'.bijOn_symm.mapsTo
  mdifferentiableOn hh := (m'.mdifferentiableOn hh).comp (m.mdifferentiableOn hh)
    m.mapsTo_interior

theorem mono {h' : Prop} (m : PieceMap h P Q Φ Ψ) (hh : h' → h) : PieceMap h' P Q Φ Ψ :=
  { m with mdifferentiableOn := fun H => m.mdifferentiableOn (hh H) }

protected theorem refl (h : Prop) (P : Set X) : PieceMap h P P id id :=
  ⟨bijOn_id P, invOn_id P, continuousOn_id, continuousOn_id, fun _ => mdifferentiableOn_id⟩

variable [RiemannSurface X] [RiemannSurface Y]

/-- Isomorphisms can be inverted. -/
theorem symm (m : PieceMap h P Q Φ Ψ) : PieceMap h Q P Ψ Φ where
  bijOn := m.bijOn_symm
  invOn := m.invOn.symm
  continuousOn := m.continuousOn_symm
  continuousOn_symm := m.continuousOn
  mdifferentiableOn hh := by
    have h1 := mapsTo_interior_of_bijOn m.bijOn_symm m.continuousOn_symm
    exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior isOpen_interior
      (m.mdifferentiableOn hh) ⟨m.mapsTo_interior, m.bijOn.injOn.mono interior_subset,
        fun y hy => ⟨Ψ y, h1 hy, m.invOn.2 (interior_subset hy)⟩⟩
      (m.invOn.mono interior_subset interior_subset) (m.continuousOn_symm.mono interior_subset)

/-- A holomorphic open embedding is an isomorphism of each part with its image. -/
theorem of_isOpenEmbedding [Nonempty X] {e : X → Y} (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (he' : IsOpenEmbedding e) (P : Set X) : PieceMap h P (e '' P) e (invFun e) where
  bijOn := he'.injective.injOn.bijOn_image
  invOn := by
    refine ⟨fun x _ => leftInverse_invFun he'.injective x, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact invFun_eq ⟨x, rfl⟩
  continuousOn := he'.continuous.continuousOn
  continuousOn_symm := (StableMappingClass.Moduli.mdifferentiableOn_invFun he he').continuousOn.mono
    (image_subset_range e P)
  mdifferentiableOn _ := he.mdifferentiableOn

/-- An isomorphism of two parts is one of their images in larger surfaces. -/
theorem exists_image {X' Y' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
    [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [RiemannSurface Y'] {e : X → X'} {e' : Y → Y'}
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (he' : IsOpenEmbedding e)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e') (hd' : IsOpenEmbedding e') (x : X)
    (m : PieceMap h P Q Φ Ψ) : ∃ (Φ' : X' → Y') (Ψ' : Y' → X'),
      PieceMap h (e '' P) (e' '' Q) Φ' Ψ' ∧ ∀ x, Φ' (e x) = e' (Φ x) := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨Φ x⟩
  exact ⟨_, _, (of_isOpenEmbedding hd hd' Q).comp (m.comp (of_isOpenEmbedding he he' P).symm),
    fun y => congrArg (e' ∘ Φ) (leftInverse_invFun he'.injective y)⟩

end PieceMap

end ComplementaryLemmas.GluingStage
