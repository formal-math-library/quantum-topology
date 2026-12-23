/-
Piecewise linear homeomorphisms of realisations in other coordinate spaces.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Piecewise linear homeomorphisms in the space of all functions on the vertices

The library realises an abstract complex on the basis vectors of the finitely supported functions
on its vertex type.  Sources often take the basis vectors of the space of all functions.  The
inclusion of the first space into the second is linear and injective, so subdivisions, affine maps
and piecewise linear homeomorphisms pass from one realisation to the other.

## Main results

* `ComparisonTheorems.OrientedPL.exists_complex_image_eq`: a complex in the larger space whose polyhedron
  is the image of a set is the image of a complex.
* `ComparisonTheorems.OrientedPL.exists_plEquiv`: a bijection between the images of two polyhedra that is
  affine on the simplices of a finite subdivision comes from a piecewise linear homeomorphism.
* `ComparisonTheorems.OrientedPL.iUnion_convexHull_single`: the union of the convex hulls of the basis
  vectors of the faces is the image of the polyhedron of the realisation.
-/

open Set Geometry.SimplicialComplex

namespace ComparisonTheorems.OrientedPL

variable {E F E' F' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']

/-- A complex whose polyhedron is the image of a set `A` under an injective linear map is the image
of a complex with polyhedron `A`. -/
theorem exists_complex_image_eq [DecidableEq F] {φ : E →ₗ[ℝ] F} (hφ : Function.Injective φ)
    (T : Geometry.SimplicialComplex ℝ F) {A : Set E} (hT : T.space = φ '' A) :
    ∃ S : Geometry.SimplicialComplex ℝ E, S.space = A ∧
      T.faces = (fun s : Finset E => s.image φ) '' S.faces := by
  classical
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
  have hψ' : ∀ x, ψ (φ x) = x := fun x => congrArg (fun l : E →ₗ[ℝ] E => l x) hψ
  have hinj : InjOn ψ T.space := by
    rw [hT]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    rw [hψ', hψ'] at h
    rw [h]
  refine ⟨T.imageOfInjOn ψ hinj, ?_, ?_⟩
  · rw [space_imageOfInjOn, hT, image_image]
    simp [hψ']
  · have hid : ∀ s ∈ T.faces, (s.image ψ).image φ = s := fun s hs => by
      rw [Finset.image_image]
      refine (Finset.image_congr fun y hy => ?_).trans Finset.image_id
      obtain ⟨x, -, rfl⟩ := hT ▸ T.convexHull_subset_space hs (subset_convexHull ℝ _ hy)
      exact congrArg φ (hψ' x)
    show T.faces = (fun s : Finset E => s.image φ) '' ((fun s : Finset F => s.image ψ) '' T.faces)
    rw [image_image]
    exact (image_congr hid).trans (image_id _) |>.symm

/-- A bijection between two polyhedra that is affine on the simplices of a finite subdivision, all
read after injective linear maps of the ambient spaces, is a piecewise linear homeomorphism. -/
theorem exists_plEquiv {K : Geometry.SimplicialComplex ℝ E} {L : Geometry.SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) {φ : E →ₗ[ℝ] E'} (hφ : Function.Injective φ)
    {χ : F →ₗ[ℝ] F'} (hχ : Function.Injective χ) (e : K.space ≃ L.space)
    {T : Geometry.SimplicialComplex ℝ E'} (hT : T.faces.Finite) (hTK : T.space = φ '' K.space)
    (he : ∀ s ∈ T.faces, ∃ a : E' →ᵃ[ℝ] F', ∀ x : K.space,
      φ x ∈ convexHull ℝ (s : Set E') → χ (e x) = a (φ x)) :
    ∃ e' : PLEquiv K L, e'.toEquiv = e := by
  classical
  obtain ⟨S, hSK, hST⟩ := exists_complex_image_eq hφ T hTK
  obtain ⟨ψ, hψ⟩ := χ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hχ)
  have hψ' : ∀ y, ψ (χ y) = y := fun y => congrArg (fun l : F →ₗ[ℝ] F => l y) hψ
  have hS : S.faces.Finite :=
    Finite.of_finite_image (hST ▸ hT) (Finset.image_injective hφ).injOn
  have key : ∃ S : Geometry.SimplicialComplex ℝ E, S.faces.Finite ∧ S.space = K.space ∧
      ∀ s ∈ S.faces, ∃ a : E →ᵃ[ℝ] F,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → (e x : F) = a x := by
    refine ⟨S, hS, hSK, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := he (s.image φ) (hST ▸ mem_image_of_mem _ hs)
    refine ⟨ψ.toAffineMap.comp (a.comp φ.toAffineMap), fun x hx => ?_⟩
    have h := ha x (by
      rw [Finset.coe_image, ← φ.image_convexHull]
      exact mem_image_of_mem φ hx)
    exact (hψ' _).symm.trans (congrArg ψ h)
  exact ⟨⟨e, ⟨hK, key⟩, ⟨hL, exists_subdivision_inverse e key⟩⟩, rfl⟩

section Functions

variable {V : Type*} [DecidableEq V]

/-- The convex hull of basis vectors in the space of all functions on the vertices is the image of
that in the space of finitely supported functions. -/
theorem convexHull_pi_single (s : Finset V) :
    convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' (s : Set V)) =
      Finsupp.lcoeFun (R := ℝ) '' convexHull ℝ
        ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (V →₀ ℝ)) : Set (V →₀ ℝ)) := by
  rw [LinearMap.image_convexHull, Finset.coe_image, image_image]
  exact congrArg _ (image_congr fun v _ => (Finsupp.single_eq_pi_single v (1 : ℝ)).symm)

/-- The convex hulls of the basis vectors `e_v` of the functions on the vertices, `v` in a face of
the complex, make up the image of the polyhedron of its realisation. -/
theorem iUnion_convexHull_single (K : PreAbstractSimplicialComplex V) :
    ⋃ s ∈ K.faces, convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' (s : Set V)) =
      Finsupp.lcoeFun (R := ℝ) '' K.realization.space := by
  ext x
  simp only [mem_iUnion, mem_image, mem_space_iff, exists_prop]
  constructor
  · rintro ⟨s, hsK, hx⟩
    rw [convexHull_pi_single] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨_, (image_single_mem_faces_onFinsupp K s).2 hsK, hy⟩, rfl⟩
  · rintro ⟨y, ⟨_, ⟨s, hsK, rfl⟩, hy⟩, rfl⟩
    exact ⟨s, hsK, convexHull_pi_single s ▸ mem_image_of_mem _ hy⟩

end Functions

end ComparisonTheorems.OrientedPL
