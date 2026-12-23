/-
Tests for topological quantum field theories on extended bordisms.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.ExtendedTQFT.Witnesses.Anomaly
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.ColouringLink
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.NonemptyLink
import Canon.Lemmas.Skein.TubeBandFraming
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.WRT.TQFT.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for `BordismB.ExtendedTQFTB`

* The cylinders and the mapping cylinders that the laws are stated with: they have the weight
  zero; the mapping cylinder is the cylinder over the target surface with the collar of the
  incoming end read through the diffeomorphism, and for the identity it is the cylinder; it
  carries a Lagrangian subspace by the diffeomorphism, so the mapping cylinders of the canonical
  diffeomorphisms of disjoint unions carry Lagrangian subspace to Lagrangian subspace, and
  gluing such a mapping cylinder does not change the weight.
* An example: the trivial theory, with a line for every extended surface and the identity for
  every extended bordism.
* Consequences of the laws for every theory: the space of the empty surface is a line and the
  spaces of disjoint unions have the product of the dimensions; a closed extended 3-manifold
  acts on the line of the empty surface by a number, which is multiplicative for gluings and for
  disjoint unions; the exchange of two surfaces acts as an involution, and the rotation of three
  copies of a surface fixes the cubes; equivalent bordisms with equal weights have one map.
* The link with `BordismB.TQFT`: every symmetric monoidal functor from the bordism category of
  surfaces to complex vector spaces is a theory on extended surfaces; for the functor that counts
  colourings the 3-sphere gets the number of colours.  In the theory of the colourings with two
  colours the symmetry is not trivial: `x ⊗ y` and `y ⊗ x` can have different images.
* A theory that sees the weight: the theory that lives on the empty 3-manifold
  (`BordismB.ExtendedTQFTSanity.anomaly`), with the line for a surface without points and zero for
  the others, gives the empty 3-manifold of weight `n` the number `κ ^ n`; so two extended
  bordisms with the same bordism and different weights can have different maps.
* Families of spaces that carry no theory, and maps that no theory has.
* Theories with framed links, `BordismB.ExtendedLinkTQFT`.  Two framed links have exactly one
  union in a disjoint union, and a framed link has exactly one image under a diffeomorphism, so
  the laws for disjoint unions and for diffeomorphic bordisms are laws about all pairs of links.
  Every theory is the restriction of two theories with framed links: one does not see the
  links, the other sends every non-empty link to the zero map; so the maps of the links are not
  determined by the theory without links.  For every theory with framed links a closed extended
  3-manifold with a framed link has a number, multiplicative for gluings and for disjoint
  unions, which at the empty link is the number of the theory without links; the maps of the
  links are not all zero.
* The vector of a 3-manifold `M` with boundary `S` and a framed link `L` in it, as in the
  theories of the sources (`BordismB.ExtendedTQFTSanity.vecOfLink`): the image of the unit
  vector of the line of the empty surface under the map of `(M, L)`.  The map of an extended
  bordism with a framed link sends it to the vector of the gluing with the union of the two
  links; the isomorphisms of disjoint unions send the tensor product of two such vectors to the
  image of the tensor product of the unit vectors under the map of the disjoint union with the
  union of the links; for a closed manifold the unit isomorphism sends it to the number.
* Framed links that are not empty: the 3-sphere contains one, so the two theories with framed
  links over the trivial theory are different, and in one of them the 3-sphere has the number
  `1` with the empty link and `0` with another link; the map of an extended bordism with a
  framed link need not be the map of the extended bordism, and a framed link in one piece of a
  gluing can change the composite.  The space of the empty surface has finite dimension in every
  theory.
* A theory whose maps depend on the link without vanishing: for every complex number `c` every
  theory is the restriction of the theory with framed links in which each component of the link
  multiplies the map by `c` (`BordismB.ExtendedTQFTSanity.countLinks`); over the trivial theory,
  with `c = 2`, the 3-sphere with a framed link of one component has the number `2`.
* A theory whose maps depend on where the link lies: for a finite set of colours and a set `A`
  of allowed colours, the colouring theory is the restriction of the theory with framed links in
  which a framed link allows only the colours of `A` on the components of the bordism that it
  meets (`BordismB.Colouring.linkTQFT`).  A connected closed extended 3-manifold has the number
  of colours with the empty link and the number of allowed colours with every other framed link:
  with two colours, one of them allowed, the 3-sphere has the numbers `2` and `1`.  In the
  disjoint union of two 3-spheres a framed link with two components in one sphere and a framed
  link with one component in each sphere have different maps, so the map is not a function of
  the bordism and the number of components of the link.  A theory with framed links can also see
  the weight of a bordism with a link.
* The framing.  The colouring theories do not see the framing: two framings of one link have the
  same map there.  The theories of Blanchet, Habegger, Masbaum and Vogel do.  The 3-sphere
  contains a knot `K` with a framing for every integer `m`, an annulus around `K` whose edge
  links `K` exactly `m` times, for which the 3-sphere of weight `n` has the value
  `κ ^ n η (-A³) ^ m (-A² - A⁻²)` of `θ_p`.  So every theory with framed links which gives the
  3-sphere with a framed link its value `θ_p`, for `p = 2r` with `r ≥ 3` and a primitive
  `4r`-th root of unity, has two framings of one knot with different maps: a notion in which
  the map depended on the link without its framing would have no such theory.

What is not proved here: that a theory with framed links which sees the framing exists.  Its
existence is the theorem of Blanchet, Habegger, Masbaum and Vogel, `WRT.exists_tqft`.
-/

namespace BordismB.ExtendedTQFTSanity

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

/-! ### The cylinders and the mapping cylinders of the laws -/

/-- The cylinder has weight zero. -/
theorem cylinder_weight (S : ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L') : (ExtendedBordismB.cylinder S hL hL').weight = 0 :=
  rfl

/-- The bordism of the cylinder is the cylinder over the surface. -/
theorem cylinder_toBordism (S : ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L') :
    (ExtendedBordismB.cylinder S hL hL').toBordismB = BordismB.cylinder S :=
  rfl

/-- The mapping cylinder has weight zero. -/
theorem mappingCylinder_weight {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (ExtendedBordismB.mappingCylinder f hf).weight = 0 :=
  rfl

/-- The manifold of the mapping cylinder is the cylinder over the target surface, with the same
collar of the outgoing end, and the collar of the incoming end is that of the cylinder read
through the diffeomorphism. -/
theorem mappingCylinder_inCollar {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (t : EuclideanHalfSpace 1) (x : S.surface.carrier) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.inCollar (t, x) =
      (BordismB.cylinder S'.surface).inCollar (t, f x) :=
  rfl

/-- The collar of the outgoing end of the mapping cylinder is that of the cylinder over the
target surface. -/
theorem mappingCylinder_outCollar {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (p : EuclideanHalfSpace 1 × S'.surface.carrier) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.outCollar p =
      (BordismB.cylinder S'.surface).outCollar p :=
  rfl

/-- Through the mapping cylinder of `f` the Lagrangian subspace of the source is carried to the
classes of the target whose pull-back along `f` lies in it. -/
theorem mappingCylinder_pushLagrangian {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.pushLagrangian S.lagrangian =
      S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) :=
  relabelIn_cylinder_pushLagrangian f hf S.lagrangian

/-- The mapping cylinder of the exchange `S ⊔ S' ≃ S' ⊔ S` carries the Lagrangian subspace of
`S ⊔ S'` to the Lagrangian subspace of `S' ⊔ S`: it is the mapping cylinder of an isomorphism of
extended surfaces. -/
theorem mappingCylinder_sumComm_pushLagrangian (S S' : ExtendedSurface) :
    (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)).toBordismB.pushLagrangian
      (S.sum S').lagrangian = (S'.sum S).lagrangian :=
  (mappingCylinder_pushLagrangian (S := S.sum S') (S' := S'.sum S) _ _).trans
    (ExtendedSurface.sum_lagrangian_comap_sumComm S S')

/-- The bordism of the mapping cylinder of the identity is the cylinder. -/
theorem mappingCylinder_refl_toBordism (S : ExtendedSurface)
    (h : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    (ExtendedBordismB.mappingCylinder (S := S) (S' := S)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) h).toBordismB = BordismB.cylinder S.surface :=
  rfl

/-- The mapping cylinders of the four canonical diffeomorphisms of disjoint unions, the
associativity, unit and symmetry isomorphisms of the category of extended surfaces, carry
Lagrangian subspace to Lagrangian subspace: here the one that removes an empty surface on the
left. -/
theorem mappingCylinder_emptySum_pushLagrangian (S : ExtendedSurface) :
    (ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
        (ClosedOrientedManifold.emptySum S.surface)
        (ClosedOrientedManifold.preserves_emptySum S.surface)).toBordismB.pushLagrangian
      (ExtendedSurface.empty.sum S).lagrangian = S.lagrangian :=
  (mappingCylinder_pushLagrangian (S := ExtendedSurface.empty.sum S) (S' := S) _ _).trans
    (ExtendedSurface.empty_sum_lagrangian_comap_emptySum S)

/-- Gluing the mapping cylinder of a diffeomorphism that carries Lagrangian subspace to
Lagrangian subspace does not change the weight: if `f` carries the Lagrangian subspace of `S`
onto that of `S'`, a gluing of the mapping cylinder of `f` with an extended bordism `W` from `S'`
has the weight of `W`. -/
theorem weight_eq_of_isGluing_mappingCylinder {S S' P : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian)
    {W : ExtendedBordismB S' P} {X : ExtendedBordismB S P}
    {j₁ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.mappingCylinder f hf).IsGluing W X j₁ j₂) : X.weight = W.weight := by
  have h' := h.weight_eq_add_of_pushLagrangian_eq
    ((mappingCylinder_pushLagrangian f hf).trans hL)
  rw [h', mappingCylinder_weight, zero_add]

/-! ### The trivial theory -/

/-- The trivial theory: the line `ℂ` for every extended surface, the identity for every
extended bordism, the multiplication `ℂ ⊗ ℂ ≃ ℂ` for disjoint unions. -/
noncomputable def trivial : ExtendedTQFTB fun _ : ExtendedSurface => ℂ where
  map _ := LinearMap.id
  tensor _ _ := TensorProduct.lid ℂ ℂ
  unit := LinearEquiv.refl ℂ ℂ
  map_congr _ _ _ _ _ _ _ := rfl
  map_gluing _ _ _ _ _ _ := rfl
  map_cylinder _ := rfl
  map_sum _ _ _ _ := rfl
  map_associator _ _ _ x y z := by
    simp [mul_assoc]
  map_leftUnitor _ _ _ := by
    simp
  map_rightUnitor _ x v := by
    simp [mul_comm]
  map_braiding _ _ x y := by
    simp [mul_comm]

/-- There is a topological quantum field theory on extended surfaces whose spaces are lines. -/
theorem nonempty_extendedTQFT_line : Nonempty (ExtendedTQFTB fun _ : ExtendedSurface => ℂ) :=
  ⟨trivial⟩

/-- In the trivial theory every extended bordism acts as the identity. -/
theorem trivial_map_apply {S S' : ExtendedSurface} (W : ExtendedBordismB S S') (z : ℂ) :
    trivial.map W z = z :=
  rfl

/-- In the trivial theory the isomorphism of a disjoint union is the multiplication. -/
theorem trivial_tensor_tmul (S S' : ExtendedSurface) (z w : ℂ) :
    trivial.tensor S S' (z ⊗ₜ[ℂ] w) = z * w := by
  simp [trivial]

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-! ### The spaces of the empty surface and of disjoint unions -/

/-- The space of the empty extended surface is a line. -/
theorem finrank_empty (Z : ExtendedTQFTB V) :
    Module.finrank ℂ (V ExtendedSurface.empty) = 1 := by
  rw [Z.unit.finrank_eq, Module.finrank_self]

/-- The dimension of the space of a disjoint union is the product of the dimensions of the
spaces of the two surfaces. -/
theorem finrank_sum (Z : ExtendedTQFTB V) (S S' : ExtendedSurface) :
    Module.finrank ℂ (V (S.sum S')) = Module.finrank ℂ (V S) * Module.finrank ℂ (V S') := by
  rw [← (Z.tensor S S').finrank_eq, Module.finrank_tensorProduct]

/-- A linear map on the space of a disjoint union is determined by its values on the images of
the pure tensors. -/
theorem hom_ext_sum (Z : ExtendedTQFTB V) {S S' : ExtendedSurface} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {f g : V (S.sum S') →ₗ[ℂ] M}
    (h : ∀ (x : V S) (y : V S'), f (Z.tensor S S' (x ⊗ₜ[ℂ] y)) = g (Z.tensor S S' (x ⊗ₜ[ℂ] y))) :
    f = g := by
  have h' : f ∘ₗ (Z.tensor S S').toLinearMap = g ∘ₗ (Z.tensor S S').toLinearMap :=
    TensorProduct.ext' h
  ext w
  obtain ⟨t, rfl⟩ := (Z.tensor S S').surjective w
  exact LinearMap.congr_fun h' t

/-- The map of a disjoint union of two extended bordisms is the tensor product of their maps,
carried over by the isomorphisms of the disjoint unions of the ends. -/
theorem map_sum_eq (Z : ExtendedTQFTB V) {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') :
    Z.map (W.sum W') = (Z.tensor T T').toLinearMap ∘ₗ
      TensorProduct.map (Z.map W) (Z.map W') ∘ₗ (Z.tensor S S').symm.toLinearMap := by
  refine hom_ext_sum Z fun x y => ?_
  simp [Z.map_sum W W']

/-- Equivalent bordisms with equal weights have one map: the law for diffeomorphic extended
bordisms is a law about the equivalence `BordismB.Equiv` of bordisms. -/
theorem map_eq_of_equiv (Z : ExtendedTQFTB V) {S S' : ExtendedSurface}
    {W W' : ExtendedBordismB S S'} (h : W.toBordismB.Equiv W'.toBordismB)
    (hw : W.weight = W'.weight) : Z.map W = Z.map W' := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact Z.map_congr W W' ψ hψ hin hout hw

/-! ### The number of a closed extended 3-manifold -/

/-- The number that a theory gives to a closed extended 3-manifold `X`, an extended bordism from
the empty surface to itself: the map of `X` is an endomorphism of the line of the empty surface,
and the number is its value at the vector that the unit isomorphism sends to `1`. -/
noncomputable def zOf (Z : ExtendedTQFTB V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) : ℂ :=
  Z.unit (Z.map X (Z.unit.symm 1))

/-- A closed extended 3-manifold acts on the line of the empty surface by its number. -/
theorem map_closed_apply (Z : ExtendedTQFTB V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (v : V ExtendedSurface.empty) : Z.map X v = zOf Z X • v := by
  have hv : v = Z.unit v • Z.unit.symm 1 := by
    apply Z.unit.injective
    simp
  have hw : Z.map X (Z.unit.symm 1) = zOf Z X • Z.unit.symm 1 := by
    apply Z.unit.injective
    simp [zOf]
  calc Z.map X v = Z.map X (Z.unit v • Z.unit.symm 1) := by rw [← hv]
    _ = Z.unit v • Z.map X (Z.unit.symm 1) := by rw [map_smul]
    _ = Z.unit v • zOf Z X • Z.unit.symm 1 := by rw [hw]
    _ = zOf Z X • Z.unit v • Z.unit.symm 1 := by rw [smul_comm]
    _ = zOf Z X • v := by rw [← hv]

/-- The number of a closed extended 3-manifold which is a gluing, along an extended surface `S`,
of an extended bordism `W₁` from the empty surface to `S` and an extended bordism `W₂` from `S`
to the empty surface, is the pairing of the vector of `W₁` with the functional of `W₂`. -/
theorem zOf_eq_of_isGluing (Z : ExtendedTQFTB V) {S : ExtendedSurface}
    {W₁ : ExtendedBordismB ExtendedSurface.empty S} {W₂ : ExtendedBordismB S ExtendedSurface.empty}
    {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    zOf Z X = Z.unit (Z.map W₂ (Z.map W₁ (Z.unit.symm 1))) := by
  rw [zOf, Z.map_gluing W₁ W₂ X j₁ j₂ h]
  rfl

/-- The number of a gluing of two closed extended 3-manifolds is the product of their
numbers. -/
theorem zOf_eq_mul_of_isGluing (Z : ExtendedTQFTB V)
    {X₁ X₂ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    {j₁ : X₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : X₂.toBordismB.carrier → X.toBordismB.carrier} (h : X₁.IsGluing X₂ X j₁ j₂) :
    zOf Z X = zOf Z X₂ * zOf Z X₁ := by
  rw [zOf_eq_of_isGluing Z h, map_closed_apply Z X₁, map_smul, map_closed_apply Z X₂,
    map_smul, map_smul]
  simp [mul_comm]

/-- The cylinder over the empty surface has the number `1`. -/
theorem zOf_cylinder_empty (Z : ExtendedTQFTB V) :
    zOf Z (ExtendedBordismB.cylinder ExtendedSurface.empty.surface
      ExtendedSurface.empty.isLagrangian ExtendedSurface.empty.isLagrangian) = 1 := by
  have h := Z.map_cylinder ExtendedSurface.empty
  rw [zOf, h]
  simp

/-- In the trivial theory every closed extended 3-manifold has the number `1`. -/
theorem zOf_trivial (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    zOf trivial X = 1 :=
  rfl

/-- The disjoint union of two closed extended 3-manifolds acts on the image of a pure tensor by
the product of their numbers. -/
theorem map_sum_closed_apply (Z : ExtendedTQFTB V)
    (X X' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (u u' : V ExtendedSurface.empty) :
    Z.map (X.sum X') (Z.tensor ExtendedSurface.empty ExtendedSurface.empty (u ⊗ₜ[ℂ] u')) =
      (zOf Z X * zOf Z X') •
        Z.tensor ExtendedSurface.empty ExtendedSurface.empty (u ⊗ₜ[ℂ] u') := by
  rw [Z.map_sum X X', map_closed_apply Z X, map_closed_apply Z X',
    TensorProduct.smul_tmul_smul, map_smul]

/-- The number of a disjoint union of two closed extended 3-manifolds, read off after the
disjoint union of two empty surfaces is identified with the empty surface, is the product of
their numbers. -/
theorem unit_map_leftUnitor_map_sum (Z : ExtendedTQFTB V)
    (X X' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    Z.unit (Z.map (ExtendedBordismB.mappingCylinder
        (S := ExtendedSurface.empty.sum ExtendedSurface.empty) (S' := ExtendedSurface.empty)
        (ClosedOrientedManifold.emptySum ExtendedSurface.empty.surface)
        (ClosedOrientedManifold.preserves_emptySum ExtendedSurface.empty.surface))
      (Z.map (X.sum X') (Z.tensor ExtendedSurface.empty ExtendedSurface.empty
        (Z.unit.symm 1 ⊗ₜ[ℂ] Z.unit.symm 1)))) = zOf Z X * zOf Z X' := by
  rw [map_sum_closed_apply Z X X', map_smul, Z.map_leftUnitor]
  simp

/-! ### The structure isomorphisms -/

/-- The mapping cylinder of `∅ ⊔ S ≃ S` goes to an isomorphism of vector spaces. -/
theorem bijective_map_leftUnitor (Z : ExtendedTQFTB V) (S : ExtendedSurface) :
    Function.Bijective (Z.map (ExtendedBordismB.mappingCylinder
      (S := ExtendedSurface.empty.sum S) (S' := S)
      (ClosedOrientedManifold.emptySum S.surface)
      (ClosedOrientedManifold.preserves_emptySum S.surface))) := by
  let e : V ExtendedSurface.empty ⊗[ℂ] V S ≃ₗ[ℂ] V S :=
    (TensorProduct.congr Z.unit (LinearEquiv.refl ℂ (V S))).trans (TensorProduct.lid ℂ (V S))
  have h : Z.map (ExtendedBordismB.mappingCylinder
      (S := ExtendedSurface.empty.sum S) (S' := S)
      (ClosedOrientedManifold.emptySum S.surface)
      (ClosedOrientedManifold.preserves_emptySum S.surface)) =
      e.toLinearMap ∘ₗ (Z.tensor ExtendedSurface.empty S).symm.toLinearMap := by
    refine hom_ext_sum Z fun v x => ?_
    simp [e, Z.map_leftUnitor]
  rw [h]
  exact e.bijective.comp (Z.tensor ExtendedSurface.empty S).symm.bijective

/-- The mapping cylinder of `S ⊔ ∅ ≃ S` goes to an isomorphism of vector spaces. -/
theorem bijective_map_rightUnitor (Z : ExtendedTQFTB V) (S : ExtendedSurface) :
    Function.Bijective (Z.map (ExtendedBordismB.mappingCylinder
      (S := S.sum ExtendedSurface.empty) (S' := S)
      (ClosedOrientedManifold.sumEmpty S.surface)
      (ClosedOrientedManifold.preserves_sumEmpty S.surface))) := by
  let e : V S ⊗[ℂ] V ExtendedSurface.empty ≃ₗ[ℂ] V S :=
    (TensorProduct.congr (LinearEquiv.refl ℂ (V S)) Z.unit).trans (TensorProduct.rid ℂ (V S))
  have h : Z.map (ExtendedBordismB.mappingCylinder
      (S := S.sum ExtendedSurface.empty) (S' := S)
      (ClosedOrientedManifold.sumEmpty S.surface)
      (ClosedOrientedManifold.preserves_sumEmpty S.surface)) =
      e.toLinearMap ∘ₗ (Z.tensor S ExtendedSurface.empty).symm.toLinearMap := by
    refine hom_ext_sum Z fun x v => ?_
    simp [e, Z.map_rightUnitor]
  rw [h]
  exact e.bijective.comp (Z.tensor S ExtendedSurface.empty).symm.bijective

/-- Exchanging two extended surfaces twice is the identity on the space of their disjoint
union: the mapping cylinders of `S ⊔ S' ≃ S' ⊔ S` and of `S' ⊔ S ≃ S ⊔ S'` go to inverse maps. -/
theorem map_braiding_map_braiding (Z : ExtendedTQFTB V) (S S' : ExtendedSurface)
    (w : V (S.sum S')) :
    Z.map (ExtendedBordismB.mappingCylinder (S := S'.sum S) (S' := S.sum S')
        (ClosedOrientedManifold.sumComm S'.surface S.surface)
        (ClosedOrientedManifold.preserves_sumComm S'.surface S.surface))
      (Z.map (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)) w) = w := by
  have h : Z.map (ExtendedBordismB.mappingCylinder (S := S'.sum S) (S' := S.sum S')
        (ClosedOrientedManifold.sumComm S'.surface S.surface)
        (ClosedOrientedManifold.preserves_sumComm S'.surface S.surface)) ∘ₗ
      Z.map (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)) = LinearMap.id := by
    refine hom_ext_sum Z fun x y => ?_
    simp [Z.map_braiding]
  exact LinearMap.congr_fun h w

/-- The mapping cylinder of `(S ⊔ S') ⊔ S'' ≃ S ⊔ (S' ⊔ S'')` goes to a surjective map: every
vector of the space of `S ⊔ (S' ⊔ S'')` comes from the space of `(S ⊔ S') ⊔ S''`. -/
theorem surjective_map_associator (Z : ExtendedTQFTB V) (S S' S'' : ExtendedSurface) :
    Function.Surjective (Z.map (ExtendedBordismB.mappingCylinder
      (S := (S.sum S').sum S'') (S' := S.sum (S'.sum S''))
      (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
      (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface))) := by
  intro w
  obtain ⟨t, rfl⟩ := (Z.tensor S (S'.sum S'')).surjective w
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x u =>
    obtain ⟨t', rfl⟩ := (Z.tensor S' S'').surjective u
    induction t' using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul y z => exact ⟨_, Z.map_associator S S' S'' x y z⟩
    | add a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by simp [ha', hb', TensorProduct.tmul_add]⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by simp [ha', hb']⟩

/-- The rotation of three copies of a surface fixes the cubes `x ⊗ x ⊗ x`. -/
theorem map_rotation_cube (Z : ExtendedTQFTB V) (S : ExtendedSurface) (x : V S) :
    Z.map (ExtendedBordismB.mappingCylinder (S := S.sum (S.sum S)) (S' := (S.sum S).sum S)
        (ClosedOrientedManifold.sumComm S.surface (S.sum S).surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface (S.sum S).surface))
      (Z.map (ExtendedBordismB.mappingCylinder (S := (S.sum S).sum S) (S' := S.sum (S.sum S))
          (ClosedOrientedManifold.sumAssoc S.surface S.surface S.surface)
          (ClosedOrientedManifold.preserves_sumAssoc S.surface S.surface S.surface))
        (Z.tensor (S.sum S) S (Z.tensor S S (x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x))) =
      Z.tensor (S.sum S) S (Z.tensor S S (x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x) := by
  rw [Z.map_associator, Z.map_braiding]

/-! ### The theories of `BordismB.TQFT`

A topological quantum field theory in the sense of `BordismB.TQFT`, a symmetric monoidal functor
on the bordism category, gives a theory on extended surfaces which forgets the Lagrangian
subspaces and the weights. -/

section OfTQFT

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold

/-- The class of the bordism of a mapping cylinder is the morphism of the bordism category
attached to the diffeomorphism. -/
theorem mk_mappingCylinder {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (Hom.mk (ExtendedBordismB.mappingCylinder f hf).toBordismB : S.surface ⟶ S'.surface) =
      Hom.ofDiffeo f hf :=
  (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm

/-- The theory on extended surfaces given by a topological quantum field theory in the sense of
`BordismB.TQFT`, in dimension three and with values in complex vector spaces: the Lagrangian
subspaces and the weights are forgotten. -/
noncomputable def ofTQFT (Z : TQFT 2 (ModuleCat.{0} ℂ)) :
    ExtendedTQFTB fun S : ExtendedSurface => Z.obj S.surface where
  map {S S'} W := (Z.map (Hom.mk W.toBordismB : S.surface ⟶ S'.surface)).hom
  tensor S S' := (Functor.Monoidal.μIso Z.toFunctor S.surface S'.surface).toLinearEquiv
  unit := (Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv
  map_congr {S S'} W W' ψ hψ hin hout _ := by
    rw [Hom.mk_eq_mk (⟨ψ, hψ, hin, hout⟩ : W.toBordismB.Equiv W'.toBordismB)]
  map_gluing {S S' S''} W₁ W₂ X j₁ j₂ h := by
    have hg := h.1
    have e : Z.map (Hom.mk X.toBordismB : S.surface ⟶ S''.surface) =
        Z.map (Hom.mk W₁.toBordismB : S.surface ⟶ S'.surface) ≫
          Z.map (Hom.mk W₂.toBordismB : S'.surface ⟶ S''.surface) := by
      rw [← Z.map_comp]
      exact congrArg Z.map (Hom.mk_comp_mk_eq_of_isGluing hg).symm
    rw [e, ModuleCat.hom_comp]
  map_cylinder S := by
    have e : Z.map (Hom.mk (cylinder S.surface) : S.surface ⟶ S.surface) = 𝟙 (Z.obj S.surface) :=
      Z.map_id S.surface
    exact congrArg ModuleCat.Hom.hom e
  map_sum {S S' T T'} W W' x y := by
    have e := μ_natural Z.toFunctor (Hom.mk W.toBordismB : S.surface ⟶ T.surface)
      (Hom.mk W'.toBordismB : S'.surface ⟶ T'.surface)
    have e' := congrArg (fun φ => φ.hom (x ⊗ₜ[ℂ] y)) e
    exact e'.symm
  map_associator S S' S'' x y z := by
    have e := Functor.LaxMonoidal.associativity Z.toFunctor S.surface S'.surface S''.surface
    have e' := congrArg (fun φ => φ.hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) e
    have hm := mk_mappingCylinder (S := (S.sum S').sum S'') (S' := S.sum (S'.sum S''))
      (sumAssoc S.surface S'.surface S''.surface)
      (preserves_sumAssoc S.surface S'.surface S''.surface)
    exact (congrArg (fun f => (Z.map f).hom _) hm).trans e'
  map_leftUnitor S v x := by
    have e := Functor.LaxMonoidal.left_unitality Z.toFunctor S.surface
    have hm := mk_mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
      (emptySum S.surface) (preserves_emptySum S.surface)
    have hv : (ε Z.toFunctor).hom ((Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv v) = v :=
      (Functor.Monoidal.εIso Z.toFunctor).toLinearEquiv.apply_symm_apply v
    have e' := congrArg (fun φ =>
      φ.hom ((Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv v ⊗ₜ[ℂ] x)) e
    refine Eq.trans ?_ e'.symm
    conv_lhs => rw [← hv]
    exact congrArg (fun f => (Z.map f).hom _) hm
  map_rightUnitor S x v := by
    have e := Functor.LaxMonoidal.right_unitality Z.toFunctor S.surface
    have hm := mk_mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
      (sumEmpty S.surface) (preserves_sumEmpty S.surface)
    have hv : (ε Z.toFunctor).hom ((Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv v) = v :=
      (Functor.Monoidal.εIso Z.toFunctor).toLinearEquiv.apply_symm_apply v
    have e' := congrArg (fun φ =>
      φ.hom (x ⊗ₜ[ℂ] (Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv v)) e
    refine Eq.trans ?_ e'.symm
    conv_lhs => rw [← hv]
    exact congrArg (fun f => (Z.map f).hom _) hm
  map_braiding S S' x y := by
    have e := Functor.LaxBraided.braided (F := Z.toFunctor) S.surface S'.surface
    have e' := congrArg (fun φ => φ.hom (x ⊗ₜ[ℂ] y)) e
    have hm := mk_mappingCylinder (S := S.sum S') (S' := S'.sum S)
      (sumComm S.surface S'.surface) (preserves_sumComm S.surface S'.surface)
    exact (congrArg (fun f => (Z.map f).hom _) hm).trans e'

/-- The theory given by a topological quantum field theory has its maps on the classes of the
underlying bordisms. -/
theorem ofTQFT_map (Z : TQFT 2 (ModuleCat.{0} ℂ)) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') :
    (ofTQFT Z).map W = (Z.map (Hom.mk W.toBordismB : S.surface ⟶ S'.surface)).hom :=
  rfl

/-- Every topological quantum field theory in dimension three with values in complex vector
spaces, in the sense of `BordismB.TQFT`, is a theory on extended surfaces: on its spaces there is
a structure of `BordismB.ExtendedTQFTB` whose maps are its values on the classes of the underlying
bordisms. -/
theorem exists_extendedTQFT_of_tqft (Z : TQFT 2 (ModuleCat.{0} ℂ)) :
    ∃ E : ExtendedTQFTB fun S : ExtendedSurface => Z.obj S.surface,
      ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S'),
        E.map W = (Z.map (Hom.mk W.toBordismB : S.surface ⟶ S'.surface)).hom :=
  ⟨ofTQFT Z, fun _ _ _ => rfl⟩

/-- The theory given by a topological quantum field theory does not see the weight of an
extended bordism: extended bordisms with equivalent underlying bordisms have one map. -/
theorem ofTQFT_map_eq_of_equiv (Z : TQFT 2 (ModuleCat.{0} ℂ)) {S S' : ExtendedSurface}
    {W W' : ExtendedBordismB S S'} (h : W.toBordismB.Equiv W'.toBordismB) :
    (ofTQFT Z).map W = (ofTQFT Z).map W' := by
  rw [ofTQFT_map, ofTQFT_map, Hom.mk_eq_mk h]

/-! ### A theory that counts colourings -/

/-- The 3-sphere is connected. -/
theorem connectedSpace_sphere : ConnectedSpace (BordismB.sphere 2).carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

/-- The 3-sphere with the weight `n`, a closed extended 3-manifold. -/
noncomputable def sphereBordism (n : ℤ) :
    ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty where
  toBordismB := BordismB.sphere 2
  weight := n

/-- The theory that counts the colourings with two colours gives the 3-sphere the number `2`,
the number of its colourings, whatever the weight. -/
theorem zOf_ofTQFT_colouringTQFT_sphereBordism (n : ℤ) :
    zOf (ofTQFT (colouringTQFT ℂ (Fin 2) 2)) (sphereBordism n) = 2 := by
  have hc := connectedSpace_sphere
  have hmap : ∀ f, (ofTQFT (colouringTQFT ℂ (Fin 2) 2)).map (sphereBordism n) f =
      (2 : ℂ) • f := by
    intro f
    funext ψ
    refine (Colouring.colourMap_apply_of_isEmpty (BordismB.sphere 2) f ψ).trans ?_
    have h : ∀ a : Fin 2, f (LocallyConstant.const (empty 2).carrier a) = f ψ := fun a =>
      congrArg f (LocallyConstant.ext fun x => isEmptyElim x)
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change ((2 : ℕ) : ℂ) * f ψ = (2 : ℂ) * f ψ
    norm_num
  rw [zOf, hmap, map_smul, LinearEquiv.apply_symm_apply]
  simp

/-- Not every theory gives every closed extended 3-manifold the number `1`. -/
theorem exists_zOf_ne_one :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Z : ExtendedTQFTB V) (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty),
      zOf Z X ≠ 1 :=
  ⟨_, _, _, ofTQFT (colouringTQFT ℂ (Fin 2) 2), sphereBordism 0, by
    rw [zOf_ofTQFT_colouringTQFT_sphereBordism]
    norm_num⟩

end OfTQFT

/-- The symmetry of a theory need not be trivial: in the theory of the colourings with two
colours there are functions `x` and `y` on the colourings of the 2-sphere for which `x ⊗ y` and
`y ⊗ x` have different images in the space of the disjoint union of two spheres.  So the mapping
cylinder of the exchange of the two spheres does not act as the cylinder does, although the two
extended bordisms differ only in the collar of the incoming end. -/
theorem exists_tensor_tmul_ne :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Z : ExtendedTQFTB V) (S : ExtendedSurface) (x y : V S),
      Z.tensor S S (x ⊗ₜ[ℂ] y) ≠ Z.tensor S S (y ⊗ₜ[ℂ] x) := by
  classical
  obtain ⟨p⟩ := nonempty_extendedTwoSphere_carrier
  let c₀ : LocallyConstant extendedTwoSphere.surface.carrier (Fin 2) := LocallyConstant.const _ 0
  let c₁ : LocallyConstant extendedTwoSphere.surface.carrier (Fin 2) := LocallyConstant.const _ 1
  have h01 : c₀ ≠ c₁ := fun h => by
    have h' : (0 : Fin 2) = 1 := LocallyConstant.congr_fun h p
    exact absurd h' (by decide)
  refine ⟨_, _, _, Colouring.extendedTQFT (Fin 2), extendedTwoSphere,
    fun c => if c = c₀ then 1 else 0, fun c => if c = c₁ then 1 else 0, fun h => ?_⟩
  have h' := congrFun h ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
    extendedTwoSphere.surface).symm (c₀, c₁))
  have hl : (Colouring.extendedTQFT (Fin 2)).tensor extendedTwoSphere extendedTwoSphere
      ((fun c => if c = c₀ then (1 : ℂ) else 0) ⊗ₜ[ℂ] fun c => if c = c₁ then (1 : ℂ) else 0)
      ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface extendedTwoSphere.surface).symm
        (c₀, c₁)) = 1 := by
    change (if ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
      extendedTwoSphere.surface) ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
        extendedTwoSphere.surface).symm (c₀, c₁))).1 = c₀ then (1 : ℂ) else 0) *
      (if ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
      extendedTwoSphere.surface) ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
        extendedTwoSphere.surface).symm (c₀, c₁))).2 = c₁ then (1 : ℂ) else 0) = 1
    rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl, mul_one]
  have hr : (Colouring.extendedTQFT (Fin 2)).tensor extendedTwoSphere extendedTwoSphere
      ((fun c => if c = c₁ then (1 : ℂ) else 0) ⊗ₜ[ℂ] fun c => if c = c₀ then (1 : ℂ) else 0)
      ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface extendedTwoSphere.surface).symm
        (c₀, c₁)) = 0 := by
    change (if ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
      extendedTwoSphere.surface) ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
        extendedTwoSphere.surface).symm (c₀, c₁))).1 = c₁ then (1 : ℂ) else 0) *
      (if ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
      extendedTwoSphere.surface) ((Colouring.sumEquiv (Fin 2) extendedTwoSphere.surface
        extendedTwoSphere.surface).symm (c₀, c₁))).2 = c₀ then (1 : ℂ) else 0) = 0
    rw [Equiv.apply_symm_apply, if_neg h01, zero_mul]
  rw [hl, hr] at h'
  exact one_ne_zero h'

/-! ### A theory that sees the weight -/

/-- The theory that lives on the empty 3-manifold gives the empty 3-manifold with the weight `n`
the number `κ ^ n`. -/
theorem zOf_anomaly_emptyBordism (κ : ℂˣ) (n : ℤ) :
    zOf (anomaly κ)
      (⟨emptyBordism _ _, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) =
      ((κ ^ n : ℂˣ) : ℂ) := by
  have he : IsEmpty (⟨emptyBordism _ _, n⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  have h := anomalyMap_apply_of_isEmpty κ (⟨emptyBordism _ _, n⟩ :
    ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) he (anomalyUnit.symm 1)
    ⟨inferInstance⟩ ⟨inferInstance⟩
  have h1 : (anomalyUnit.symm 1 : AnomalySpace ExtendedSurface.empty) ⟨inferInstance⟩ = 1 := rfl
  rw [h1, mul_one] at h
  exact h

/-- The theory that lives on the empty 3-manifold gives the 3-sphere, with any weight, the
number `0`. -/
theorem zOf_anomaly_sphereBordism (κ : ℂˣ) (n : ℤ) : zOf (anomaly κ) (sphereBordism n) = 0 := by
  have hne : ¬ IsEmpty (sphereBordism n).toBordismB.carrier := fun h =>
    h.false (Classical.arbitrary (BordismB.sphere 2).carrier)
  exact anomalyMap_apply_of_not_isEmpty κ (sphereBordism n) hne (anomalyUnit.symm 1)
    ⟨inferInstance⟩

/-- A theory can see the weight: two extended bordisms with the same bordism and different
weights can have different maps.  In the theory that lives on the empty 3-manifold, for `κ = 2`,
the empty 3-manifold has the number `1` with the weight `0` and the number `2` with the weight
`1`. -/
theorem exists_map_ne_of_toBordism_eq :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Z : ExtendedTQFTB V) (S S' : ExtendedSurface) (W W' : ExtendedBordismB S S'),
      W.toBordismB = W'.toBordismB ∧ Z.map W ≠ Z.map W' := by
  have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.2 two_ne_zero
  refine ⟨AnomalySpace, inferInstance, inferInstance, anomaly h2.unit, ExtendedSurface.empty,
    ExtendedSurface.empty, ⟨emptyBordism _ _, 0⟩, ⟨emptyBordism _ _, 1⟩, rfl, fun h => ?_⟩
  have h0 := zOf_anomaly_emptyBordism h2.unit 0
  have h1 := zOf_anomaly_emptyBordism h2.unit 1
  rw [zOf] at h0 h1
  rw [h] at h0
  rw [h0] at h1
  simp at h1

/-! ### What is not a theory -/

/-- No theory sends every extended bordism to the zero map: the cylinder over the empty surface
acts as the identity on a line. -/
theorem not_forall_map_eq_zero (Z : ExtendedTQFTB V) :
    ¬ ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S'), Z.map W = 0 := by
  intro h
  have h1 := Z.map_cylinder ExtendedSurface.empty
  rw [h] at h1
  have h2 := LinearMap.congr_fun h1 (Z.unit.symm 1)
  have h3 : Z.unit.symm (1 : ℂ) = 0 := h2.symm
  have h4 : (1 : ℂ) = 0 := by
    rw [← Z.unit.apply_symm_apply 1, h3, map_zero]
  exact one_ne_zero h4

/-- No theory on lines sends every extended bordism to twice the identity. -/
theorem not_forall_map_eq_two_smul (Z : ExtendedTQFTB fun _ : ExtendedSurface => ℂ) :
    ¬ ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S'),
      Z.map W = (2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  intro h
  have h1 := Z.map_cylinder ExtendedSurface.empty
  rw [h] at h1
  have h2 := LinearMap.congr_fun h1 1
  norm_num at h2

/-- The zero spaces carry no theory: the space of the empty surface is a line. -/
theorem isEmpty_extendedTQFT_punit : IsEmpty (ExtendedTQFTB fun _ : ExtendedSurface => PUnit) :=
  ⟨fun Z => by
    have h := finrank_empty Z
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h⟩

/-- The family with a plane for every extended surface carries no theory. -/
theorem isEmpty_extendedTQFT_plane :
    IsEmpty (ExtendedTQFTB fun _ : ExtendedSurface => ℂ × ℂ) :=
  ⟨fun Z => by
    have h := finrank_empty Z
    simp at h⟩

/-! ### Theories with framed links -/

/-- Two framed links in two extended bordisms have a union in the disjoint union of the
bordisms, each link in its own summand, and only one. -/
theorem existsUnique_link_sum {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (W' : ExtendedBordismB S' T')
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier) :
    ∃! L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier,
      (L'' : Set (W.sum W').toBordismB.carrier) =
        Sum.inl '' (L : Set W.toBordismB.carrier) ∪ Sum.inr '' (L' : Set W'.toBordismB.carrier) := by
  obtain ⟨L'', hL''⟩ := Skein.FramedLink.exists_coe_eq_image_union_image
    (o' := (W.toBordismB.sum W'.toBordismB).orientation) ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl W.toBordismB.orientation W'.toBordismB.orientation)
    ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr W.toBordismB.orientation W'.toBordismB.orientation)
    (Set.disjoint_left.2 (by rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; exact Sum.inr_ne_inl hy)) L L'
  exact ⟨L'', hL'', fun _ hK => SetLike.coe_injective (hK.trans hL''.symm)⟩

/-- A framed link in an extended bordism has an image under an orientation-preserving
diffeomorphism onto another extended bordism, and only one. -/
theorem existsUnique_link_image {S S' : ExtendedSurface} (W W' : ExtendedBordismB S S')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hψ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ) :
    ∃! L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier,
      (L' : Set W'.toBordismB.carrier) = ψ '' (L : Set W.toBordismB.carrier) :=
  ⟨_, Skein.FramedLink.coe_map ψ.contMDiff ψ.injective hψ L,
    fun _ hK => SetLike.coe_injective
      (hK.trans (Skein.FramedLink.coe_map ψ.contMDiff ψ.injective hψ L).symm)⟩

/-- The empty link of a disjoint union is the union of the empty links. -/
theorem coe_empty_sum {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') :
    ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier) :
        Set (W.sum W').toBordismB.carrier) =
      Sum.inl '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
          Set W.toBordismB.carrier) ∪
        Sum.inr '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier) :
          Set W'.toBordismB.carrier) := by
  have h1 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
      Set W.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
  have h2 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier) :
      Set W'.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
  rw [h1, h2, Set.image_empty, Set.image_empty, Set.union_empty]
  exact Skein.FramedLink.coe_empty

/-- A framed link is the empty link exactly when it has no points. -/
theorem link_eq_empty_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [T2Space M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M} :
    L = ∅ ↔ (L : Set M) = ∅ :=
  ⟨fun h => by rw [h]; exact Skein.FramedLink.coe_empty,
    fun h => SetLike.coe_injective (h.trans Skein.FramedLink.coe_empty.symm)⟩

/-- Every theory is a theory with framed links which does not see the links: an extended bordism
with a framed link has the map of the extended bordism. -/
noncomputable def ignoreLinks (Z : ExtendedTQFTB V) : ExtendedLinkTQFT V where
  toExtendedTQFTB := Z
  linkMap W _ := Z.map W
  linkMap_empty _ := rfl
  linkMap_congr W W' _ _ ψ hψ hin hout hw _ := Z.map_congr W W' ψ hψ hin hout hw
  linkMap_gluing W₁ _ W₂ _ X _ j₁ j₂ h _ := Z.map_gluing W₁ W₂ X j₁ j₂ h
  linkMap_sum W _ W' _ _ _ x y := Z.map_sum W W' x y

open Classical in
/-- Every theory is also a theory with framed links in which every extended bordism with a
non-empty framed link has the zero map. -/
noncomputable def killLinks (Z : ExtendedTQFTB V) : ExtendedLinkTQFT V where
  toExtendedTQFTB := Z
  linkMap W L := if L = ∅ then Z.map W else 0
  linkMap_empty _ := if_pos rfl
  linkMap_congr W W' L L' ψ hψ hin hout hw hL := by
    have h : L = ∅ ↔ L' = ∅ := by
      rw [link_eq_empty_iff, link_eq_empty_iff, hL, Set.image_eq_empty]
    by_cases h0 : L = ∅
    · rw [if_pos h0, if_pos (h.1 h0)]
      exact Z.map_congr W W' ψ hψ hin hout hw
    · rw [if_neg h0, if_neg fun h1 => h0 (h.2 h1)]
  linkMap_gluing W₁ L₁ W₂ L₂ X L j₁ j₂ hg hL := by
    have h : L = ∅ ↔ L₁ = ∅ ∧ L₂ = ∅ := by
      rw [link_eq_empty_iff, link_eq_empty_iff, link_eq_empty_iff, hL, Set.union_empty_iff,
        Set.image_eq_empty, Set.image_eq_empty]
    by_cases h1 : L₁ = ∅
    · by_cases h2 : L₂ = ∅
      · rw [if_pos (h.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
        exact Z.map_gluing W₁ W₂ X j₁ j₂ hg
      · rw [if_neg fun h0 => h2 (h.1 h0).2, if_neg h2, LinearMap.zero_comp]
    · rw [if_neg fun h0 => h1 (h.1 h0).1, if_neg h1, LinearMap.comp_zero]
  linkMap_sum W L W' L' L'' hL'' x y := by
    have h : L'' = ∅ ↔ L = ∅ ∧ L' = ∅ := by
      rw [link_eq_empty_iff, link_eq_empty_iff, link_eq_empty_iff, hL'']
      exact (Set.union_empty_iff (s := Sum.inl '' (L : Set W.toBordismB.carrier))
        (t := Sum.inr '' (L' : Set W'.toBordismB.carrier))).trans
        (by rw [Set.image_eq_empty, Set.image_eq_empty])
    by_cases h1 : L = ∅
    · by_cases h2 : L' = ∅
      · rw [if_pos (h.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
        exact Z.map_sum W W' x y
      · rw [if_neg fun h0 => h2 (h.1 h0).2, if_neg h2, LinearMap.zero_apply,
          LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero]
    · rw [if_neg fun h0 => h1 (h.1 h0).1, if_neg h1, LinearMap.zero_apply, LinearMap.zero_apply,
        TensorProduct.zero_tmul, map_zero]

/-- Every theory is, for every complex number `c`, a theory with framed links in which each
component of the framed link multiplies the map of the extended bordism by `c`: an extended
bordism with a framed link of `n` components has the map `c ^ n • map W`.  The number of
components is the number of connected components of the link; it is additive for the unions of
links in gluings and in disjoint unions, since framed links avoid the boundary. -/
noncomputable def countLinks (Z : ExtendedTQFTB V) (c : ℂ) : ExtendedLinkTQFT V where
  toExtendedTQFTB := Z
  linkMap W L := c ^ L.numComponentsB • Z.map W
  linkMap_empty W := by
    rw [Skein.FramedLink.numComponents_empty, pow_zero, one_smul]
  linkMap_congr W W' L L' ψ hψ hin hout hw hL := by
    rw [Skein.FramedLink.numComponents_eq_of_image_of_injective ψ.continuous ψ.injective hL,
      Z.map_congr W W' ψ hψ hin hout hw]
  linkMap_gluing W₁ L₁ W₂ L₂ X L j₁ j₂ hg hL := by
    rw [Skein.FramedLink.numComponents_eq_add hg.1.1.1 hg.1.1.2 hg.1.2.1.1 hg.1.2.1.2
      (hg.1.disjoint_image_framedLink L₁ L₂) hL, Z.map_gluing W₁ W₂ X j₁ j₂ hg, pow_add,
      LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
  linkMap_sum W L W' L' L'' hL'' x y := by
    have hd : Disjoint (Sum.inl '' (L : Set W.toBordismB.carrier))
        (Sum.inr '' (L' : Set W'.toBordismB.carrier)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, -, rfl⟩ ⟨b, -, hab⟩
      exact Sum.inr_ne_inl hab
    have hn : L''.numComponentsB = L.numComponentsB + L'.numComponentsB :=
      Skein.FramedLink.numComponents_eq_add (L := L'') (L₁ := L) (L₂ := L')
        (j₁ := Sum.inl) (j₂ := Sum.inr) continuous_inl continuous_inr Sum.inl_injective
        Sum.inr_injective hd hL''
    rw [hn, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Z.map_sum W W' x y,
      TensorProduct.smul_tmul_smul, map_smul, pow_add]

/-- The theory with framed links that does not see the links restricts to the theory that it
comes from. -/
theorem ignoreLinks_toExtendedTQFT (Z : ExtendedTQFTB V) : (ignoreLinks Z).toExtendedTQFTB = Z :=
  rfl

/-- The theory with framed links that sends the non-empty links to zero restricts to the theory
that it comes from. -/
theorem killLinks_toExtendedTQFT (Z : ExtendedTQFTB V) : (killLinks Z).toExtendedTQFTB = Z :=
  rfl

/-- The theory with framed links in which every component of the link multiplies by `c`
restricts to the theory that it comes from. -/
theorem countLinks_toExtendedTQFT (Z : ExtendedTQFTB V) (c : ℂ) :
    (countLinks Z c).toExtendedTQFTB = Z :=
  rfl

/-- Every theory is the restriction of a theory with framed links. -/
theorem exists_toExtendedTQFT_eq (Z : ExtendedTQFTB V) :
    ∃ Y : ExtendedLinkTQFT V, Y.toExtendedTQFTB = Z :=
  ⟨ignoreLinks Z, rfl⟩

/-- There is a topological quantum field theory with framed links whose spaces are lines: the
spaces have finite dimension, as those of the theories of the sources do. -/
theorem nonempty_extendedLinkTQFT_line :
    Nonempty (ExtendedLinkTQFT fun _ : ExtendedSurface => ℂ) :=
  ⟨ignoreLinks trivial⟩

/-- The theory that does not see the links gives an extended bordism with a framed link the map
of the extended bordism. -/
theorem ignoreLinks_linkMap (Z : ExtendedTQFTB V) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    (ignoreLinks Z).linkMap W L = Z.map W :=
  rfl

/-- The theory that sends the non-empty links to zero gives an extended bordism with a non-empty
framed link the zero map. -/
theorem killLinks_linkMap_of_ne (Z : ExtendedTQFTB V) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') {L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    (hL : L ≠ ∅) : (killLinks Z).linkMap W L = 0 :=
  if_neg hL

/-- The maps of the framed links are not determined by the theory without links: the two
theories with framed links over a theory `Z` differ as soon as some extended bordism with
non-zero map contains a non-empty framed link. -/
theorem ignoreLinks_ne_killLinks (Z : ExtendedTQFTB V) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') {L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    (hL : L ≠ ∅) (hW : Z.map W ≠ 0) : ignoreLinks Z ≠ killLinks Z := fun h =>
  hW (by
    rw [← ignoreLinks_linkMap Z W L, h]
    exact killLinks_linkMap_of_ne Z W hL)

/-- In a theory with framed links the cylinder over an extended surface, with the empty link,
goes to the identity. -/
theorem linkMap_cylinder (Y : ExtendedLinkTQFT V) (S : ExtendedSurface) :
    Y.linkMap (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) ∅ =
      LinearMap.id :=
  (Y.linkMap_empty _).trans (Y.map_cylinder S)

/-- The map of a disjoint union of two extended bordisms with framed links is the tensor product
of their maps, carried over by the isomorphisms of the disjoint unions of the ends. -/
theorem linkMap_sum_eq (Y : ExtendedLinkTQFT V) {S S' T T' : ExtendedSurface}
    (W : ExtendedBordismB S T) (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (W' : ExtendedBordismB S' T') (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier)
    (hL'' : (L'' : Set (W.sum W').toBordismB.carrier) =
      Sum.inl '' (L : Set W.toBordismB.carrier) ∪ Sum.inr '' (L' : Set W'.toBordismB.carrier)) :
    Y.linkMap (W.sum W') L'' = (Y.tensor T T').toLinearMap ∘ₗ
      TensorProduct.map (Y.linkMap W L) (Y.linkMap W' L') ∘ₗ (Y.tensor S S').symm.toLinearMap := by
  refine hom_ext_sum Y.toExtendedTQFTB fun x y => ?_
  simp [Y.linkMap_sum W L W' L' L'' hL'']

/-- The number that a theory with framed links gives to a closed extended 3-manifold `X` with a
framed link `L`: the map of `(X, L)` is an endomorphism of the line of the empty surface, and
the number is its value at the vector that the unit isomorphism sends to `1`. -/
noncomputable def zOfLink (Y : ExtendedLinkTQFT V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) : ℂ :=
  Y.unit (Y.linkMap X L (Y.unit.symm 1))

/-- At the empty link the number of a closed extended 3-manifold is its number in the theory
without links. -/
theorem zOfLink_empty (Y : ExtendedLinkTQFT V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) :
    zOfLink Y X ∅ = zOf Y.toExtendedTQFTB X := by
  rw [zOfLink, Y.linkMap_empty, zOf]

/-- A closed extended 3-manifold with a framed link acts on the line of the empty surface by its
number. -/
theorem linkMap_closed_apply (Y : ExtendedLinkTQFT V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (v : V ExtendedSurface.empty) : Y.linkMap X L v = zOfLink Y X L • v := by
  have hv : v = Y.unit v • Y.unit.symm 1 := by
    apply Y.unit.injective
    simp
  have hw : Y.linkMap X L (Y.unit.symm 1) = zOfLink Y X L • Y.unit.symm 1 := by
    apply Y.unit.injective
    simp [zOfLink]
  calc Y.linkMap X L v = Y.linkMap X L (Y.unit v • Y.unit.symm 1) := by rw [← hv]
    _ = Y.unit v • Y.linkMap X L (Y.unit.symm 1) := by rw [map_smul]
    _ = Y.unit v • zOfLink Y X L • Y.unit.symm 1 := by rw [hw]
    _ = zOfLink Y X L • Y.unit v • Y.unit.symm 1 := by rw [smul_comm]
    _ = zOfLink Y X L • v := by rw [← hv]

/-- The number of a closed extended 3-manifold with a framed link which is a gluing, along an
extended surface `S`, of an extended bordism `W₁` from the empty surface to `S` and an extended
bordism `W₂` from `S` to the empty surface, with the union of their framed links, is the pairing
of the vector of `(W₁, L₁)` with the functional of `(W₂, L₂)`. -/
theorem zOfLink_eq_of_isGluing (Y : ExtendedLinkTQFT V) {S : ExtendedSurface}
    {W₁ : ExtendedBordismB ExtendedSurface.empty S} {W₂ : ExtendedBordismB S ExtendedSurface.empty}
    {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    {L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier}
    {L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (hL : (L : Set X.toBordismB.carrier) =
      j₁ '' (L₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set W₂.toBordismB.carrier)) :
    zOfLink Y X L = Y.unit (Y.linkMap W₂ L₂ (Y.linkMap W₁ L₁ (Y.unit.symm 1))) := by
  rw [zOfLink, Y.linkMap_gluing W₁ L₁ W₂ L₂ X L j₁ j₂ h hL]
  rfl

/-- The number of a gluing of two closed extended 3-manifolds with framed links is the product
of their numbers. -/
theorem zOfLink_eq_mul_of_isGluing (Y : ExtendedLinkTQFT V)
    {X₁ X₂ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    {L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) X₁.toBordismB.carrier}
    {L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) X₂.toBordismB.carrier}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {j₁ : X₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : X₂.toBordismB.carrier → X.toBordismB.carrier} (h : X₁.IsGluing X₂ X j₁ j₂)
    (hL : (L : Set X.toBordismB.carrier) =
      j₁ '' (L₁ : Set X₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set X₂.toBordismB.carrier)) :
    zOfLink Y X L = zOfLink Y X₂ L₂ * zOfLink Y X₁ L₁ := by
  rw [zOfLink_eq_of_isGluing Y h hL, linkMap_closed_apply Y X₁, map_smul,
    linkMap_closed_apply Y X₂, map_smul, map_smul]
  simp [mul_comm]

/-- The disjoint union of two closed extended 3-manifolds with framed links acts on the image of
a pure tensor by the product of their numbers. -/
theorem linkMap_sum_closed_apply (Y : ExtendedLinkTQFT V)
    (X X' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier)
    (hL'' : (L'' : Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' (L : Set X.toBordismB.carrier) ∪ Sum.inr '' (L' : Set X'.toBordismB.carrier))
    (u u' : V ExtendedSurface.empty) :
    Y.linkMap (X.sum X') L'' (Y.tensor ExtendedSurface.empty ExtendedSurface.empty (u ⊗ₜ[ℂ] u')) =
      (zOfLink Y X L * zOfLink Y X' L') •
        Y.tensor ExtendedSurface.empty ExtendedSurface.empty (u ⊗ₜ[ℂ] u') := by
  rw [Y.linkMap_sum X L X' L' L'' hL'', linkMap_closed_apply Y X, linkMap_closed_apply Y X',
    TensorProduct.smul_tmul_smul, map_smul]

/-- The number of a disjoint union of two closed extended 3-manifolds with framed links, read
off after the disjoint union of two empty surfaces is identified with the empty surface, is the
product of their numbers. -/
theorem unit_map_leftUnitor_linkMap_sum (Y : ExtendedLinkTQFT V)
    (X X' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier)
    (hL'' : (L'' : Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' (L : Set X.toBordismB.carrier) ∪ Sum.inr '' (L' : Set X'.toBordismB.carrier)) :
    Y.unit (Y.map (ExtendedBordismB.mappingCylinder
        (S := ExtendedSurface.empty.sum ExtendedSurface.empty) (S' := ExtendedSurface.empty)
        (ClosedOrientedManifold.emptySum ExtendedSurface.empty.surface)
        (ClosedOrientedManifold.preserves_emptySum ExtendedSurface.empty.surface))
      (Y.linkMap (X.sum X') L'' (Y.tensor ExtendedSurface.empty ExtendedSurface.empty
        (Y.unit.symm 1 ⊗ₜ[ℂ] Y.unit.symm 1)))) = zOfLink Y X L * zOfLink Y X' L' := by
  rw [linkMap_sum_closed_apply Y X X' L L' L'' hL'', map_smul, Y.map_leftUnitor]
  simp

/-- In the theory that does not see the links a closed extended 3-manifold with a framed link
has the number of the closed extended 3-manifold. -/
theorem zOfLink_ignoreLinks (Z : ExtendedTQFTB V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    zOfLink (ignoreLinks Z) X L = zOf Z X :=
  rfl

/-- In the theory that sends the non-empty links to zero a closed extended 3-manifold with a
non-empty framed link has the number `0`. -/
theorem zOfLink_killLinks_of_ne (Z : ExtendedTQFTB V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} (hL : L ≠ ∅) :
    zOfLink (killLinks Z) X L = 0 := by
  rw [zOfLink, killLinks_linkMap_of_ne Z X hL, LinearMap.zero_apply, map_zero]

/-- In the theory in which every component of the link multiplies by `c`, a closed extended
3-manifold with a framed link of `n` components has `c ^ n` times the number of the closed
extended 3-manifold. -/
theorem zOfLink_countLinks (Z : ExtendedTQFTB V) (c : ℂ)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    zOfLink (countLinks Z c) X L = c ^ L.numComponentsB * zOf Z X := by
  change Z.unit ((c ^ L.numComponentsB • Z.map X) (Z.unit.symm 1)) = _
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
  rfl

/-- The theory with framed links that counts the colourings with two colours and does not see
the links gives the 3-sphere with any framed link the number `2`. -/
theorem zOfLink_ignoreLinks_ofTQFT_colouringTQFT_sphereBordism (n : ℤ)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier) :
    zOfLink (ignoreLinks (ofTQFT (colouringTQFT ℂ (Fin 2) 2))) (sphereBordism n) L = 2 :=
  zOf_ofTQFT_colouringTQFT_sphereBordism n

/-- No theory with framed links sends every extended bordism with a framed link to the zero
map: the cylinder over the empty surface, with the empty link, acts as the identity on a
line. -/
theorem not_forall_linkMap_eq_zero (Y : ExtendedLinkTQFT V) :
    ¬ ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier), Y.linkMap W L = 0 := fun h =>
  not_forall_map_eq_zero Y.toExtendedTQFTB fun S S' W => by
    rw [← Y.linkMap_empty W]
    exact h S S' W ∅

/-! ### The vector of a 3-manifold with a framed link -/

/-- The vector that a theory with framed links gives to an extended 3-manifold `M` with boundary
`S`, an extended bordism from the empty surface to `S`, with a framed link `L` in it: the image
under the map of `(M, L)` of the vector of the line of the empty surface that the unit
isomorphism sends to `1`. -/
noncomputable def vecOfLink (Y : ExtendedLinkTQFT V) {S : ExtendedSurface}
    (M : ExtendedBordismB ExtendedSurface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : V S :=
  Y.linkMap M L (Y.unit.symm 1)

/-- The map of an extended bordism `W` with a framed link sends the vector of a 3-manifold `M`
with a framed link to the vector of the gluing of `M` and `W` with the union of the two
links. -/
theorem linkMap_vecOfLink (Y : ExtendedLinkTQFT V) {S S' : ExtendedSurface}
    {M : ExtendedBordismB ExtendedSurface.empty S} {W : ExtendedBordismB S S'}
    {X : ExtendedBordismB ExtendedSurface.empty S'}
    {LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    {LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing W X j₁ j₂)
    (hL : (LX : Set X.toBordismB.carrier) =
      j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier)) :
    Y.linkMap W LW (vecOfLink Y M LM) = vecOfLink Y X LX := by
  rw [vecOfLink, vecOfLink, Y.linkMap_gluing M LM W LW X LX j₁ j₂ h hL]
  rfl

/-- The unit isomorphism sends the vector of a closed extended 3-manifold with a framed link to
its number. -/
theorem unit_vecOfLink (Y : ExtendedLinkTQFT V)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    Y.unit (vecOfLink Y X L) = zOfLink Y X L :=
  rfl

/-- The isomorphism of a disjoint union sends the tensor product of the vectors of two
3-manifolds with framed links to the image, under the disjoint union of the two with the union
of the two links, of the tensor product of the two unit vectors. -/
theorem tensor_vecOfLink_tmul (Y : ExtendedLinkTQFT V) {S S' : ExtendedSurface}
    (M : ExtendedBordismB ExtendedSurface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (M' : ExtendedBordismB ExtendedSurface.empty S')
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier)
    (hL'' : (L'' : Set (M.sum M').toBordismB.carrier) =
      Sum.inl '' (L : Set M.toBordismB.carrier) ∪ Sum.inr '' (L' : Set M'.toBordismB.carrier)) :
    Y.tensor S S' (vecOfLink Y M L ⊗ₜ[ℂ] vecOfLink Y M' L') =
      Y.linkMap (M.sum M') L'' (Y.tensor ExtendedSurface.empty ExtendedSurface.empty
        (Y.unit.symm 1 ⊗ₜ[ℂ] Y.unit.symm 1)) :=
  (Y.linkMap_sum M L M' L' L'' hL'' _ _).symm

/-! ### Framed links that are not empty -/

/-- The 3-sphere contains a framed link which is not empty. -/
theorem exists_link_ne_empty_sphereBordism (n : ℤ) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier, L ≠ ∅ :=
  haveI : BoundarylessManifold (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
  Skein.FramedLink.exists_ne_empty (sphereBordism n).toBordismB.orientation
    finrank_euclideanSpace_fin
    (x := Classical.arbitrary (BordismB.sphere 2).carrier)
    BoundarylessManifold.isInteriorPoint

/-- The two theories with framed links over the trivial theory are different: the maps of the
framed links are not determined by the theory without links. -/
theorem ignoreLinks_trivial_ne_killLinks_trivial : ignoreLinks trivial ≠ killLinks trivial := by
  obtain ⟨L, hL⟩ := exists_link_ne_empty_sphereBordism 0
  exact ignoreLinks_ne_killLinks trivial (sphereBordism 0) hL
    (fun h => one_ne_zero (LinearMap.congr_fun h 1))

/-- A number that depends on the link: in the theory with framed links over the trivial theory
that sends the non-empty links to zero, the 3-sphere has the number `1` with the empty link and
the number `0` with some framed link. -/
theorem exists_zOfLink_killLinks_trivial_eq_zero :
    zOfLink (killLinks trivial) (sphereBordism 0) ∅ = 1 ∧
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier,
        zOfLink (killLinks trivial) (sphereBordism 0) L = 0 := by
  obtain ⟨L, hL⟩ := exists_link_ne_empty_sphereBordism 0
  exact ⟨(zOfLink_empty (killLinks trivial) (sphereBordism 0)).trans (zOf_trivial _),
    L, zOfLink_killLinks_of_ne trivial (sphereBordism 0) hL⟩

/-- The map of an extended bordism with a framed link need not be the map of the extended
bordism: the law for diffeomorphic extended bordisms with framed links is about pairs with
corresponding links. -/
theorem exists_linkMap_ne_map :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Y : ExtendedLinkTQFT V) (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier), Y.linkMap W L ≠ Y.map W := by
  obtain ⟨L, hL⟩ := exists_link_ne_empty_sphereBordism 0
  refine ⟨fun _ => ℂ, inferInstance, inferInstance, killLinks trivial, ExtendedSurface.empty,
    ExtendedSurface.empty, sphereBordism 0, L, fun h => ?_⟩
  rw [killLinks_linkMap_of_ne trivial (sphereBordism 0) hL] at h
  exact zero_ne_one (LinearMap.congr_fun h 1)

/-- A framed link in one piece of a gluing can change the composite: the law for gluings is
about the union of the links of the two pieces. -/
theorem exists_linkMap_comp_ne :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Y : ExtendedLinkTQFT V) (S S' S'' : ExtendedSurface) (W₁ : ExtendedBordismB S S')
      (W₂ : ExtendedBordismB S' S'') (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier),
      (∃ (X : ExtendedBordismB S S'') (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂) ∧
      Y.linkMap W₂ L₂ ∘ₗ Y.linkMap W₁ ∅ ≠ Y.linkMap W₂ ∅ ∘ₗ Y.linkMap W₁ ∅ := by
  obtain ⟨L, hL⟩ := exists_link_ne_empty_sphereBordism 0
  refine ⟨fun _ => ℂ, inferInstance, inferInstance, killLinks trivial, ExtendedSurface.empty,
    ExtendedSurface.empty, ExtendedSurface.empty, sphereBordism 0, sphereBordism 0, L,
    ExtendedBordismB.exists_isGluing _ _, fun h => ?_⟩
  rw [killLinks_linkMap_of_ne trivial (sphereBordism 0) hL, LinearMap.zero_comp,
    (killLinks trivial).linkMap_empty] at h
  exact zero_ne_one (LinearMap.congr_fun h 1)

/-- The 3-sphere contains a framed link with exactly one component. -/
theorem exists_link_numComponents_eq_one_sphereBordism (n : ℤ) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier,
      L.numComponentsB = 1 :=
  haveI : BoundarylessManifold (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
  Skein.FramedLink.exists_numComponents_eq_one (sphereBordism n).toBordismB.orientation
    finrank_euclideanSpace_fin
    (x := Classical.arbitrary (BordismB.sphere 2).carrier)
    BoundarylessManifold.isInteriorPoint

/-- A number that depends on the link without vanishing: in the theory with framed links over
the trivial theory in which every component of the link multiplies by `2`, the 3-sphere has the
number `1` with the empty link and the number `2` with some framed link. -/
theorem exists_zOfLink_countLinks_trivial_eq_two :
    zOfLink (countLinks trivial 2) (sphereBordism 0) ∅ = 1 ∧
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier,
        zOfLink (countLinks trivial 2) (sphereBordism 0) L = 2 := by
  obtain ⟨L, hL⟩ := exists_link_numComponents_eq_one_sphereBordism 0
  refine ⟨(zOfLink_empty (countLinks trivial 2) (sphereBordism 0)).trans (zOf_trivial _), L, ?_⟩
  rw [zOfLink_countLinks, hL, zOf_trivial, pow_one, mul_one]

/-- A theory with framed links need neither ignore the links nor send them to zero: there are a
theory, an extended bordism and a framed link in it whose map is not zero and is not the map of
the extended bordism. -/
theorem exists_linkMap_ne_zero_and_ne_map :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Y : ExtendedLinkTQFT V) (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
      Y.linkMap W L ≠ 0 ∧ Y.linkMap W L ≠ Y.map W := by
  obtain ⟨L, hL⟩ := exists_link_numComponents_eq_one_sphereBordism 0
  have h2 : (countLinks trivial 2).linkMap (sphereBordism 0) L =
      (2 : ℂ) • trivial.map (sphereBordism 0) := by
    change (2 : ℂ) ^ L.numComponentsB • trivial.map (sphereBordism 0) = _
    rw [hL, pow_one]
  refine ⟨fun _ => ℂ, inferInstance, inferInstance, countLinks trivial 2, ExtendedSurface.empty,
    ExtendedSurface.empty, sphereBordism 0, L, fun h => ?_, fun h => ?_⟩
  · rw [h2] at h
    have h1 : (2 : ℂ) • (1 : ℂ) = 0 := LinearMap.congr_fun h 1
    norm_num at h1
  · rw [h2] at h
    have h1 : (2 : ℂ) • (1 : ℂ) = 1 := LinearMap.congr_fun h 1
    norm_num at h1

/-- The space of the empty surface has finite dimension in every theory with framed links, and
the space of a disjoint union has finite dimension if the spaces of the two surfaces have. -/
theorem finiteDimensional_empty_and_sum (Y : ExtendedLinkTQFT V) :
    FiniteDimensional ℂ (V ExtendedSurface.empty) ∧
      ∀ S S' : ExtendedSurface, FiniteDimensional ℂ (V S) → FiniteDimensional ℂ (V S') →
        FiniteDimensional ℂ (V (S.sum S')) :=
  ⟨Module.Finite.equiv Y.unit.symm, fun S S' _ _ => Module.Finite.equiv (Y.tensor S S')⟩

/-! ### Colourings with a constraint along the link -/

/-- The colouring theory with framed links restricts to the colouring theory on extended
surfaces, whatever the set of allowed colours. -/
theorem linkTQFT_toExtendedTQFT (κ : Type) [Finite κ] (A : Set κ) :
    (Colouring.linkTQFT κ A).toExtendedTQFTB = Colouring.extendedTQFT κ :=
  rfl

/-- The colouring theory gives a connected closed extended 3-manifold the number of colours. -/
theorem zOf_extendedTQFT (κ : Type) [Finite κ]
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [ConnectedSpace X.toBordismB.carrier] :
    zOf (Colouring.extendedTQFT κ) X = Nat.card κ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hmap : (Colouring.extendedTQFT κ).map X (Colouring.unitMap ℂ κ 2 1) =
      Colouring.unitMap ℂ κ 2 (Nat.card κ : ℂ) := by
    funext ψ
    refine (Colouring.colourMap_apply_of_isEmpty X.toBordismB _ ψ).trans ?_
    change ∑ _a : κ, (1 : ℂ) = (Nat.card κ : ℂ)
    simp [Nat.card_eq_fintype_card]
  exact (LinearEquiv.symm_apply_eq _).2 hmap

/-- In the colouring theory with framed links a connected closed extended 3-manifold with a
framed link which is not empty has the number of allowed colours. -/
theorem zOfLink_linkTQFT (κ : Type) [Finite κ] (A : Set κ)
    (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [ConnectedSpace X.toBordismB.carrier]
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} (hL : L ≠ ∅) :
    zOfLink (Colouring.linkTQFT κ A) X L = Nat.card A := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hne : (L : Set X.toBordismB.carrier).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hL (link_eq_empty_iff.2 h)
  have hmap : (Colouring.linkTQFT κ A).linkMap X L (Colouring.unitMap ℂ κ 2 1) =
      Colouring.unitMap ℂ κ 2 (Nat.card A : ℂ) := by
    funext ψ
    refine (Colouring.constrainedMap_apply_of_isEmpty A X.toBordismB hne _ ψ).trans ?_
    change ∑ _a : A, (1 : ℂ) = (Nat.card A : ℂ)
    simp [Nat.card_eq_fintype_card]
  exact (LinearEquiv.symm_apply_eq _).2 hmap

/-- Two colours, one of them allowed along the links: the 3-sphere has the number `2` with the
empty link and the number `1` with every other framed link. -/
theorem zOfLink_linkTQFT_sphereBordism (n : ℤ) :
    zOfLink (Colouring.linkTQFT (Fin 2) {0}) (sphereBordism n) ∅ = 2 ∧
      ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier, L ≠ ∅ →
        zOfLink (Colouring.linkTQFT (Fin 2) {0}) (sphereBordism n) L = 1 := by
  have : ConnectedSpace (sphereBordism n).toBordismB.carrier := connectedSpace_sphere
  refine ⟨?_, fun L hL => ?_⟩
  · rw [zOfLink_empty, linkTQFT_toExtendedTQFT, zOf_extendedTQFT]
    simp
  · rw [zOfLink_linkTQFT (Fin 2) {0} (sphereBordism n) hL]
    simp

/-- The colouring theory with framed links does not see the framing: two framings of one link
have the same map. -/
theorem linkTQFT_linkMap_eq_of_isFramingOf (κ : Type) [Finite κ] (A : Set κ)
    {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    {L L' : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier} {K : Set W.toBordismB.carrier}
    (h : L.IsFramingOf K) (h' : L'.IsFramingOf K) :
    (Colouring.linkTQFT κ A).linkMap W L = (Colouring.linkTQFT κ A).linkMap W L' :=
  Colouring.constrainedMap_eq_of_isFramingOf A W.toBordismB h h'

/-- The 3-sphere contains a framed link with exactly two components. -/
theorem exists_link_numComponents_eq_two_sphereBordism (n : ℤ) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier,
      L.numComponentsB = 2 := by
  have : BoundarylessManifold (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
  obtain ⟨L, hL⟩ := exists_link_numComponents_eq_one_sphereBordism n
  obtain ⟨L', hL'⟩ := Skein.exists_isTrivialUnion (sphereBordism n).toBordismB.orientation
    finrank_euclideanSpace_fin L (x := Classical.arbitrary (BordismB.sphere 2).carrier)
    BoundarylessManifold.isInteriorPoint
  exact ⟨L', by rw [hL'.numComponentsB, hL]⟩

/-- The map of an extended bordism with a framed link is not a function of the extended bordism
and of the number of components of the link: it depends on where the link lies.  In the
disjoint union of two 3-spheres, with two colours of which one is allowed along the links, a
framed link with two components in the first sphere and a framed link with one component in
each sphere have different maps: the first leaves both colours to the second sphere. -/
theorem exists_linkMap_ne_of_numComponents_eq :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Y : ExtendedLinkTQFT V) (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
      (L L' : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
      L.numComponentsB = L'.numComponentsB ∧ Y.linkMap W L ≠ Y.linkMap W L' := by
  obtain ⟨L₁, hL₁⟩ := exists_link_numComponents_eq_one_sphereBordism 0
  obtain ⟨L₂, hL₂⟩ := exists_link_numComponents_eq_two_sphereBordism 0
  have hne₁ : L₁ ≠ ∅ := fun h => by
    rw [h, Skein.FramedLink.numComponents_empty] at hL₁
    exact zero_ne_one hL₁
  have hne₂ : L₂ ≠ ∅ := fun h => by
    rw [h, Skein.FramedLink.numComponents_empty] at hL₂
    exact absurd hL₂ (by norm_num)
  obtain ⟨La, hLa, -⟩ := existsUnique_link_sum (sphereBordism 0) L₂ (sphereBordism 0) ∅
  obtain ⟨Lb, hLb, -⟩ := existsUnique_link_sum (sphereBordism 0) L₁ (sphereBordism 0) L₁
  have hd : ∀ K K' : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier,
      Disjoint (Sum.inl '' (K : Set (sphereBordism 0).toBordismB.carrier))
        (Sum.inr '' (K' : Set (sphereBordism 0).toBordismB.carrier)) := fun K K' => by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hab⟩
    exact Sum.inr_ne_inl hab
  have hna : La.numComponentsB = L₂.numComponentsB +
      (∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier).numComponentsB :=
    Skein.FramedLink.numComponents_eq_add (L := La) (L₁ := L₂)
      (L₂ := (∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier))
      (j₁ := Sum.inl) (j₂ := Sum.inr) continuous_inl continuous_inr Sum.inl_injective
      Sum.inr_injective (hd _ _) hLa
  have hnb : Lb.numComponentsB = L₁.numComponentsB + L₁.numComponentsB :=
    Skein.FramedLink.numComponents_eq_add (L := Lb) (L₁ := L₁) (L₂ := L₁)
      (j₁ := Sum.inl) (j₂ := Sum.inr) continuous_inl continuous_inr Sum.inl_injective
      Sum.inr_injective (hd _ _) hLb
  rw [hL₂, Skein.FramedLink.numComponents_empty] at hna
  rw [hL₁] at hnb
  refine ⟨_, _, _, Colouring.linkTQFT (Fin 2) {0}, _, _,
    (sphereBordism 0).sum (sphereBordism 0), La, Lb, hna.trans hnb.symm, fun h => ?_⟩
  have ha := unit_map_leftUnitor_linkMap_sum (Colouring.linkTQFT (Fin 2) {0}) (sphereBordism 0)
    (sphereBordism 0) L₂ ∅ La hLa
  have hb := unit_map_leftUnitor_linkMap_sum (Colouring.linkTQFT (Fin 2) {0}) (sphereBordism 0)
    (sphereBordism 0) L₁ L₁ Lb hLb
  rw [h, hb, (zOfLink_linkTQFT_sphereBordism 0).1, (zOfLink_linkTQFT_sphereBordism 0).2 L₁ hne₁,
    (zOfLink_linkTQFT_sphereBordism 0).2 L₂ hne₂] at ha
  norm_num at ha

/-- A theory with framed links can see the weight of an extended bordism with a framed link:
over the theory that lives on the empty 3-manifold, for `κ = 2`, the bordism without points has
different maps with the weights `0` and `1`, with one and the same link. -/
theorem exists_linkMap_ne_of_toBordism_eq :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Y : ExtendedLinkTQFT V) (S S' : ExtendedSurface) (B : BordismB S.surface S'.surface)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) B.carrier) (n n' : ℤ),
      Y.linkMap (⟨B, n⟩ : ExtendedBordismB S S') L ≠
        Y.linkMap (⟨B, n'⟩ : ExtendedBordismB S S') L := by
  have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.2 two_ne_zero
  refine ⟨AnomalySpace, inferInstance, inferInstance, ignoreLinks (anomaly h2.unit),
    ExtendedSurface.empty, ExtendedSurface.empty, emptyBordism _ _, ∅, 0, 1, fun h => ?_⟩
  have h0 := zOf_anomaly_emptyBordism h2.unit 0
  have h1 := zOf_anomaly_emptyBordism h2.unit 1
  rw [zOf] at h0 h1
  rw [ignoreLinks_linkMap, ignoreLinks_linkMap] at h
  rw [h] at h0
  rw [h0] at h1
  simp at h1

/-! ### The framing -/

/-- The 3-sphere contains a knot `K`, a great circle, which has for every integer `m` a framing
`Λ`, an annulus around `K` whose edge links `K` exactly `m` times, such that the 3-sphere with
`Λ` has the value `η (-A³) ^ m (-A² - A⁻²)` of the invariant of Reshetikhin and Turaev, for every
`p` and every unit `A`. -/
theorem exists_isFramingOf_isPairValue_sphere :
    ∃ K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ m : ℤ,
      ∃ Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Λ.IsFramingOf K ∧ ∀ (p : ℕ) (A : ℂˣ),
          WRT.IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) Λ
            (WRT.eta p A *
              ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  refine ⟨⋃ j, Set.range ((Knot.unlink 1).toSphere (Fin.natAddEmb 0 (m := 1) j)), fun m => ?_⟩
  let o : WRT.PairSanity.circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  have key : ∀ K₁ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K₁ = Knot.SphereTube.greatCircle →
        ∃ T : Knot.Tube K₁, ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = m := by
    rintro K₁ rfl
    exact ⟨Knot.SphereTube.tube m, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube m⟩
  obtain ⟨T, hT⟩ := key _ Kirby.greatCircle_eq_unlink_one_toSphere.symm
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot m o
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hdiag : WRT.IsPairDiagram WRT.PairSanity.circle o (fun _ => m) (fun _ => false)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := 1))) :=
    ⟨0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => m⟩, T, e, id, hT,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩
  refine ⟨T.band (Fin.natAddEmb 0 (m := 1)), T.isFramingOf_band _, fun p A => ?_⟩
  refine ⟨WRT.PairSanity.circle, o, fun _ => m, fun _ => false, hdiag, ?_⟩
  have hcard : Fintype.card WRT.PairSanity.circle.Component = 1 :=
    Diagram.PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hE : IsEmpty {a : WRT.PairSanity.circle.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  rw [WRT.PairSanity.pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy]
  simp

/-- The 3-sphere of weight `n` contains a knot `K` which has for every integer `m` a framing
`Λ`, whose edge links `K` exactly `m` times, such that the 3-sphere with `Λ` has the value
`κ ^ n η (-A³) ^ m (-A² - A⁻²)` of the invariant `θ_p`, for every `p` and every unit `A`. -/
theorem exists_isFramingOf_isExtendedValue_sphereBordism (n : ℤ) :
    ∃ K : Set (sphereBordism n).toBordismB.carrier, ∀ m : ℤ,
      ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism n).toBordismB.carrier,
        Λ.IsFramingOf K ∧ ∀ (p : ℕ) (A : ℂˣ), WRT.IsExtendedValue p A (sphereBordism n) Λ
          (WRT.kappa p A ^ n * (WRT.eta p A *
            ((((-A ^ 3) ^ m : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have : ConnectedSpace (sphereBordism n).toBordismB.carrier := connectedSpace_sphere
  obtain ⟨K, hK⟩ := exists_isFramingOf_isPairValue_sphere
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine ⟨ψ '' K, fun m => ?_⟩
  obtain ⟨Λ, ⟨-, -, k, b, hb, hΛ, rfl⟩, hval⟩ := hK m
  have hcoe : ((Λ.map ψ : Skein.FramedLink (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1))) : Set _) =
      Skein.bandSet fun i q => ψ (b i q) := by
    rw [Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ, hΛ, Skein.bandSet_comp]
  have hcore : ψ '' {x | ∃ i s, b i (s, 0) = x} = {y | ∃ i s, ψ (b i (s, 0)) = y} := by
    ext y
    constructor
    · rintro ⟨-, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, rfl⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, rfl⟩
  exact ⟨Λ.map ψ, ⟨inferInstance, inferInstance, k, fun i q => ψ (b i q),
    hb.comp_of_preserves ψ.contMDiff ψ.injective ho, hcoe, hcore⟩,
    fun p A => WRT.IsExtendedValue.of_isPairValue (X := sphereBordism n) (hval p A).overHalfSpace⟩

/-- A theory with framed links which gives the 3-sphere with a framed link its value `θ_p`, as
the theories of Blanchet, Habegger, Masbaum and Vogel do, sees the framing: for `p = 2r` with
`r ≥ 3` and a primitive `4r`-th root of unity `A`, the 3-sphere contains a knot `K` and two
framings `Λ`, `Λ'` of `K` with different maps.  The numbers of `Λ` and `Λ'` are
`η (-A² - A⁻²)` and `η (-A³) (-A² - A⁻²)`, the edge of `Λ'` winding once around `K`. -/
theorem exists_linkMap_ne_of_isFramingOf (r : ℕ) (hr : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (Y : ExtendedLinkTQFT V)
    (hY : ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier) (z : ℂ),
      WRT.IsExtendedValue (2 * r) A (sphereBordism 0) L z → zOfLink Y (sphereBordism 0) L = z) :
    ∃ (K : Set (sphereBordism 0).toBordismB.carrier)
      (Λ Λ' : Skein.FramedLink (𝓡∂ (2 + 1)) (sphereBordism 0).toBordismB.carrier),
      Λ.IsFramingOf K ∧ Λ'.IsFramingOf K ∧
        Y.linkMap (sphereBordism 0) Λ ≠ Y.linkMap (sphereBordism 0) Λ' := by
  obtain ⟨K, hK⟩ := exists_isFramingOf_isExtendedValue_sphereBordism 0
  obtain ⟨Λ, hΛ, hval⟩ := hK 0
  obtain ⟨Λ', hΛ', hval'⟩ := hK 1
  refine ⟨K, Λ, Λ', hΛ, hΛ', fun h => ?_⟩
  have hz := hY Λ _ (hval (2 * r) A)
  have hz' := hY Λ' _ (hval' (2 * r) A)
  rw [zOfLink, h, ← zOfLink, hz'] at hz
  obtain ⟨hη, -, -⟩ := WRT.PairSanity.eta_sq_mul_colouredStabilizer r A (by omega) hA
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ)⁻¹ := Units.val_inv_eq_inv_val A
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  simp only [zpow_zero, one_mul, zpow_one, Units.val_one, Units.val_neg, Units.val_pow_eq_pow_val,
    hinv] at hz
  have h8 : (A : ℂ) ^ 8 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 8 h1)
    omega
  have h6 : (A : ℂ) ^ 6 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 6 h1)
    omega
  have hδ : -(A : ℂ) ^ 2 - ((A : ℂ)⁻¹) ^ 2 ≠ 0 := fun h0 => by
    apply h8
    have h4 : (A : ℂ) ^ 4 = -1 := by
      field_simp at h0
      linear_combination -h0
    calc (A : ℂ) ^ 8 = ((A : ℂ) ^ 4) ^ 2 := by ring
      _ = 1 := by rw [h4]; norm_num
  have h3 : (A : ℂ) ^ 3 = -1 := by
    have hc := mul_left_cancel₀ hη hz
    have hc' : (1 : ℂ) * (-(A : ℂ) ^ 2 - ((A : ℂ)⁻¹) ^ 2) =
        -(A : ℂ) ^ 3 * (-(A : ℂ) ^ 2 - ((A : ℂ)⁻¹) ^ 2) := by
      rw [one_mul]
      exact hc.symm
    have := mul_right_cancel₀ hδ hc'
    linear_combination this
  exact h6 (by
    calc (A : ℂ) ^ 6 = ((A : ℂ) ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; norm_num)

end BordismB.ExtendedTQFTSanity
