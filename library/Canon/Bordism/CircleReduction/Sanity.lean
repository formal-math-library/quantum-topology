/-
Tests for products with the circle and for the reduction along the circle.
-/
import Canon.Bordism.CircleReduction
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.ExtendedTQFT.Witnesses.Anomaly
import Canon.Bordism.TQFT.Sanity
import Canon.Bordism.Witnesses.ThreeTorus
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.CircleCollar
import Canon.Lemmas.Bordism.CircleCylinder
import Canon.Lemmas.Bordism.CircleGluing
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CircleReductionTheory
import Canon.Lemmas.Bordism.CircleSlice
import Canon.Lemmas.Bordism.CircleSum
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Bordism.TorusValue
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tests for products with the circle and for the reduction along the circle

* The torus is the product of the circle with the circle, with the line of classes pulled back
  from the second circle; no other subspace will do, and the exchange of the two circles is not
  an identification with the product.  The choice of the point `1` of the circle does not matter.
  The flat torus `ℝ² / ℤ²` is the product of the circle with the circle with the line of the
  second winding class, and not with the line of the first.  The disjoint union of two products
  with the circle is a product with the circle, with the direct sum of the two subspaces, and the
  first factor may be replaced by a diffeomorphic one.
* The 3-torus with the weight `0` is the product of the torus with the circle; with another
  weight it is not, and the 3-sphere is not a product with the circle.  The bordism without
  points is the product of the surface without points with the circle exactly when its weight
  is `0`.  The cylinder over a product `M × S¹` is the product of the cylinder over `M` with the
  circle, as is the cylinder over the flat torus; it is not when the two circles of an end are
  exchanged, since the identifications of the ends of a product preserve orientation, and they
  are injective.  The product with the circle is compatible with disjoint unions and with the
  reversal of orientation: the disjoint union of two products is the product of the disjoint
  union, and the reverse of a product is the product of the reverse.  It is a property of the
  classes of the 3-manifold and of the surface under equivalence of bordisms, and it is
  compatible with gluing: a gluing of `Y₁ × S¹` and `Y₂ × S¹` of weight `0` is the product of a
  gluing of `Y₁` and `Y₂` with the circle, as is every gluing of two cylinders over the flat
  torus.
* Products with the circle exist for every 1-manifold and every surface, and a gluing of two of
  them as extended bordisms has weight `0`.  Every theory on extended surfaces has a reduction
  along the circle, unique up to isomorphism; it takes the torus to the dimension of the state
  space of the torus, which is the number of the 3-torus.  A theory which sees the weight has a
  reduction.
* The colouring theory of dimension two is the reduction along the circle of the colouring
  theory of dimension three; the trivial theory is not, nor is the colouring theory with another
  number of colours.  A reduction has the state spaces and the numbers of closed surfaces that
  the products with the circle give, its space for the circle has the dimension of the space of
  the flat torus, and a theory with a morphism to a reduction is a reduction.  Every reduction
  of the colouring theory with `n` colours takes the torus to the multiplication by `n`.
-/

namespace BordismB

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology CategoryTheory MonoidalCategory Module
open CircleWitness Manifold.FlatTorus

/-! ### Products of a closed 1-manifold with the circle -/

section Surface

variable {S : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 1}
  {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
  {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}

/-- The subspace of a product with the circle is determined by the identification. -/
theorem ClosedOrientedManifold.IsCircleProduct.unique (h : S.IsCircleProduct L M e)
    (h' : S.IsCircleProduct L' M e) : L = L' :=
  h.2.trans h'.2.symm

/-- The choice of the point `1` of the circle is harmless: the subspace of a product with the
circle consists of the classes that vanish on `M × {z}`, for every point `z` of the circle. -/
theorem ClosedOrientedManifold.IsCircleProduct.eq_ker_slice (h : S.IsCircleProduct L M e)
    (z : Circle) :
    L = LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (e.toHomeomorph.sliceMap z)) := by
  rw [h.2]
  congr 1
  exact singularCohomologyB.map_slice_eq ℝ ℝ e.toHomeomorph 1 (fun _ => rfl) (fun _ => rfl) 1

/-- The classes pulled back from the circle lie in the subspace of a product with the circle. -/
theorem ClosedOrientedManifold.IsCircleProduct.map_snd_mem (h : S.IsCircleProduct L M e)
    (b : singularCohomologyB ℝ Circle ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 e.toHomeomorph.sndMap b ∈ L := by
  rw [h.2, LinearMap.mem_ker]
  exact singularCohomologyB.map_slice_map_snd ℝ ℝ e.toHomeomorph 1 (fun _ => rfl) (fun _ => rfl)
    one_ne_zero b

/-- A class pulled back from `M` lies in the subspace of the product `M × S¹` only if it is
zero: the subspace meets the classes which come from `M` in zero. -/
theorem ClosedOrientedManifold.IsCircleProduct.map_fst_mem_iff (h : S.IsCircleProduct L M e)
    (a : singularCohomologyB ℝ M.carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 e.toHomeomorph.fstMap a ∈ L ↔ a = 0 := by
  rw [h.2, LinearMap.mem_ker,
    singularCohomologyB.map_slice_map_fst ℝ ℝ e.toHomeomorph 1 (fun _ => rfl) (fun _ => rfl)]

/-- For the product of one circle with the circle, a torus, the subspace consists of the classes
pulled back from the second factor. -/
theorem ClosedOrientedManifold.IsCircleProduct.eq_range_snd
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle}
    (h : S.IsCircleProduct L circle e) :
    L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 e.toHomeomorph.sndMap) := by
  have := pathConnectedSpace_circle
  rw [h.2]
  exact singularCohomologyB.ker_map_slice ℝ ℝ e.toHomeomorph 1 (fun _ => rfl) (fun _ => rfl)

/-- For the product of one circle with the circle, a torus, the subspace is a line in the plane
of first cohomology classes. -/
theorem ClosedOrientedManifold.IsCircleProduct.finrank_eq_one
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle}
    (h : S.IsCircleProduct L circle e) : finrank ℝ L = 1 := by
  have := pathConnectedSpace_circle
  rw [h.eq_range_snd, LinearMap.finrank_range_of_inj
    (singularCohomologyB.map_snd_injective ℝ ℝ e.toHomeomorph (fun _ => rfl) 1)]
  exact finrank_singularCohomology_one_circle

/-- The torus, with the classes pulled back from the second circle, is the product of the circle
with the circle. -/
theorem isCircleProduct_torus :
    torus.IsCircleProduct
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 torusProd.toHomeomorph.sndMap)) circle
      torusProd :=
  have := pathConnectedSpace_circle
  ⟨preserves_torusProd,
    (singularCohomologyB.ker_map_slice ℝ ℝ torusProd.toHomeomorph 1 (fun _ => rfl)
      (fun _ => rfl)).symm⟩

/-- There is a class of the circle which is not zero. -/
theorem exists_singularCohomology_one_circle_ne_zero :
    ∃ a : singularCohomologyB ℝ circle.carrier ℝ 1, a ≠ 0 := by
  have h : 0 < finrank ℝ (singularCohomologyB ℝ Circle ℝ 1) := by
    rw [finrank_singularCohomology_one_circle]
    exact one_pos
  have := Module.nontrivial_of_finrank_pos h
  exact exists_ne (0 : singularCohomologyB ℝ Circle ℝ 1)

/-- The torus with all its classes is not the product of the circle with the circle. -/
theorem not_isCircleProduct_torus_top : ¬ torus.IsCircleProduct ⊤ circle torusProd := by
  intro h
  obtain ⟨a, ha⟩ := exists_singularCohomology_one_circle_ne_zero
  exact ha ((h.map_fst_mem_iff a).1 Submodule.mem_top)

/-- The torus with the zero subspace is not the product of the circle with the circle. -/
theorem not_isCircleProduct_torus_bot : ¬ torus.IsCircleProduct ⊥ circle torusProd := by
  intro h
  have h1 := h.finrank_eq_one
  rw [finrank_bot] at h1
  exact zero_ne_one h1

/-- The torus with the classes pulled back from the first circle, those which vanish on the
circles `{x} × S¹`, is not the product of the circle with the circle. -/
theorem not_isCircleProduct_torus_range_fst :
    ¬ torus.IsCircleProduct
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 torusProd.toHomeomorph.fstMap)) circle
      torusProd := by
  intro h
  obtain ⟨a, ha⟩ := exists_singularCohomology_one_circle_ne_zero
  exact ha ((h.map_fst_mem_iff a).1 (LinearMap.mem_range_self _ a))

/-- The identification of the torus with `S¹ × S¹` followed by the exchange of the two circles
reverses orientation: with no subspace is it an identification of the torus with the product of
the circle with the circle. -/
theorem not_isCircleProduct_torus_swap
    (L : Submodule ℝ (singularCohomologyB ℝ torus.carrier ℝ 1)) :
    ¬ torus.IsCircleProduct L circle
      (torusProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)) := by
  intro h
  have h1 : torus.orientation.Preserves
      (-(Surface.circleOrientation.prod Surface.circleOrientation))
      (torusProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)) :=
    Manifold.Orientation.Preserves.diffeomorph_trans preserves_torusProd
      Surface.reverses_torusOrientation_swap
  obtain ⟨x⟩ : Nonempty torus.carrier := inferInstance
  exact (h.1 x).not_neg (h1 x)

/-- The flat torus `ℝ² / ℤ²`, with the line of the second winding class, is the product of the
circle with the circle, by `[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))`. -/
theorem isCircleProduct_flatTorusExtended :
    flatTorusExtended.surface.IsCircleProduct flatTorusExtended.lagrangian circle circleProd :=
  ⟨preserves_circleProd, (ker_map_circleSlice ℝ).symm⟩

/-- The flat torus with the line of the first winding class is not the product of the circle with
the circle by `[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))`: the first winding class has the period
`1` along the first circle. -/
theorem not_isCircleProduct_flatTorus_windingClassOne :
    ¬ flatTorus.IsCircleProduct (Submodule.span ℝ {windingClassOne ℝ}) circle circleProd := by
  intro h
  have h1 : windingClassOne ℝ ∈ Submodule.span ℝ {windingClassOne ℝ} :=
    Submodule.mem_span_singleton_self _
  exact windingClassOne_notMem_ker_map_circleSlice ℝ ((SetLike.ext_iff.1 h.2 _).1 h1)

/-- The disjoint union of two products with the circle is a product with the circle: if `S` with
`L` is `M × S¹` and `S'` with `L'` is `N × S¹`, then `S ⊔ S'` with the direct sum of `L` and `L'`
is `(M ⊔ N) × S¹`, by the disjoint union of the two identifications. -/
theorem ClosedOrientedManifold.IsCircleProduct.sum {S S' : ClosedOrientedManifold 2}
    {M N : ClosedOrientedManifold 1}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    {e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    (h : S.IsCircleProduct L M e) (h' : S'.IsCircleProduct L' N e') :
    (S.sum S').IsCircleProduct (sumLagrangian L L') (M.sum N) (sumCircleProd e e') := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h1', rfl⟩ := h'
  exact ⟨preserves_sumCircleProd h1 h1', (ker_map_slice_sumCircleProd e e').symm⟩

/-- The first factor may be replaced by a diffeomorphic one: if `S` with `L` is `M × S¹` by `e`
and `σ` is a diffeomorphism from `M` onto `M'` that preserves orientation, then `S` with the same
`L` is `M' × S¹`, by `e` followed by `σ` times the identity of the circle. -/
theorem ClosedOrientedManifold.IsCircleProduct.relabel {S : ClosedOrientedManifold 2}
    {M M' : ClosedOrientedManifold 1} {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) (hσ : M.orientation.Preserves M'.orientation σ)
    (h : S.IsCircleProduct L M e) :
    S.IsCircleProduct L M'
      (e.trans (Manifold.prodCongrDiffeomorph σ (Diffeomorph.refl (𝓡 1) Circle ∞))) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨Manifold.Orientation.Preserves.diffeomorph_trans h1
    (Manifold.Orientation.Preserves.prodMap hσ
      (Manifold.Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (σ.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))),
    (ker_map_slice_trans_prodCongr e σ).symm⟩

/-- Two copies of the flat torus, with the lines of their second winding classes, form the
product of two circles with the circle. -/
theorem isCircleProduct_sum_flatTorusExtended :
    (flatTorusExtended.sum flatTorusExtended).surface.IsCircleProduct
      (flatTorusExtended.sum flatTorusExtended).lagrangian (circle.sum circle)
      (sumCircleProd circleProd circleProd) :=
  isCircleProduct_flatTorusExtended.sum isCircleProduct_flatTorusExtended

/-- **The products exist**: every closed oriented 1-manifold `M` has an extended surface which is
`M × S¹` with the Lagrangian subspace of the product. -/
theorem exists_isCircleProduct_surface (M : ClosedOrientedManifold 1) :
    ∃ (T : ExtendedSurface) (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle),
      T.surface.IsCircleProduct T.lagrangian M e :=
  ⟨_, _, (circleChart M).isProd⟩

/-- The empty surface, with the zero subspace, is the product of the empty 1-manifold with the
circle. -/
theorem isCircleProduct_empty :
    ExtendedSurface.empty.surface.IsCircleProduct ExtendedSurface.empty.lagrangian
      (ClosedOrientedManifold.empty 1) emptyProd :=
  CircleChart.empty.isProd

end Surface

/-! ### Products of a surface with the circle -/

section Threefold

variable {M N : ClosedOrientedManifold 1} {T T' : ExtendedSurface} {W : ExtendedBordismB T T'}
  {Y : BordismB M N} {e : T.surface.carrier → M.carrier × Circle}
  {e' : T'.surface.carrier → N.carrier × Circle}

/-- The 3-manifold of a product with the circle is homeomorphic to the product of the surface
with the circle. -/
theorem ExtendedBordismB.IsCircleProduct.nonempty_homeomorph (h : W.IsCircleProduct Y e e') :
    Nonempty (W.toBordismB.carrier ≃ₜ Y.carrier × Circle) := by
  obtain ⟨-, ψ, -⟩ := h
  exact ⟨ψ.toHomeomorph⟩

/-- The identification of the incoming end of a product with the circle is injective. -/
theorem ExtendedBordismB.IsCircleProduct.injective (h : W.IsCircleProduct Y e e') :
    Function.Injective e := by
  obtain ⟨-, ψ, -, ⟨ε, hε, hin⟩, -⟩ := h
  intro p q hpq
  have h1 : ψ (W.toBordismB.inCollar (Manifold.halfLineMk 0, p)) =
      ψ (W.toBordismB.inCollar (Manifold.halfLineMk 0, q)) := by
    rw [hin _ _ (halfLineMk_zero_lt hε), hin _ _ (halfLineMk_zero_lt hε), hpq]
  exact (Prod.ext_iff.1 (W.toBordismB.injective_inCollar (ψ.injective h1))).2

/-- The identification of the outgoing end of a product with the circle is injective. -/
theorem ExtendedBordismB.IsCircleProduct.injective' (h : W.IsCircleProduct Y e e') :
    Function.Injective e' := by
  obtain ⟨-, ψ, -, -, ⟨ε, hε, hout⟩⟩ := h
  intro p q hpq
  have h1 : ψ (W.toBordismB.outCollar (Manifold.halfLineMk 0, p)) =
      ψ (W.toBordismB.outCollar (Manifold.halfLineMk 0, q)) := by
    rw [hout _ _ (halfLineMk_zero_lt hε), hout _ _ (halfLineMk_zero_lt hε), hpq]
  exact (Prod.ext_iff.1 (W.toBordismB.injective_outCollar (ψ.injective h1))).2

/-- A product with the circle is determined by its 3-manifold: two extended bordisms with the
same bordism, each a product of a surface with the circle, have the same weight, and so are
equal. -/
theorem ExtendedBordismB.IsCircleProduct.eq_of_toBordism_eq {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 1}
    {S S' : ExtendedSurface} {W₁ W₂ : ExtendedBordismB S S'} {Y₁ : BordismB M₁ N₁}
    {Y₂ : BordismB M₂ N₂} {e₁ : S.surface.carrier → M₁.carrier × Circle}
    {e₁' : S'.surface.carrier → N₁.carrier × Circle}
    {e₂ : S.surface.carrier → M₂.carrier × Circle}
    {e₂' : S'.surface.carrier → N₂.carrier × Circle}
    (h₁ : W₁.IsCircleProduct Y₁ e₁ e₁') (h₂ : W₂.IsCircleProduct Y₂ e₂ e₂')
    (hW : W₁.toBordismB = W₂.toBordismB) : W₁ = W₂ := by
  obtain ⟨B₁, n₁⟩ := W₁
  obtain ⟨B₂, n₂⟩ := W₂
  obtain rfl : B₁ = B₂ := hW
  obtain rfl : n₁ = n₂ := h₁.1.trans h₂.1.symm
  rfl

/-- The exchange of the two factors, from `S¹ × Y` to `Y × S¹`, preserves the product
orientations, for every surface `Y`: the two conventions for the product with the circle give
the same oriented 3-manifold. -/
theorem preserves_swap_circle_prod (Y : BordismB M N) :
    (Surface.circleOrientation.prod Y.orientation).Preserves
      (Y.orientation.prod Surface.circleOrientation) Prod.swap :=
  Manifold.Orientation.preserves_prod_swap_of_even _ _ (by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    decide)

/-- The 3-torus with the weight `0` is the product of the torus with the circle. -/
theorem isCircleProduct_threeTorus :
    (threeTorus 0).IsCircleProduct torusBordism emptyProd emptyProd :=
  ⟨rfl, threeTorusProd, preserves_threeTorusProd, ⟨1, one_pos, fun _ p => isEmptyElim p⟩,
    ⟨1, one_pos, fun _ q => isEmptyElim q⟩⟩

/-- The cylinder over an extended surface identified with `M × S¹` is the product of the cylinder
over `M` with the circle, its two ends being identified with `M × S¹` in the same way. -/
theorem isCircleProduct_cylinder {M : ClosedOrientedManifold 1} {T : ExtendedSurface}
    (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (he : T.surface.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e) :
    (ExtendedBordismB.cylinder T.surface T.isLagrangian T.isLagrangian).IsCircleProduct
      (BordismB.cylinder M) e e :=
  ⟨rfl, cylinderCircleProd e, preserves_cylinderCircleProd he,
    ⟨1, one_pos, fun t p _ => cylinderCircleProd_inCollar e t p⟩,
    ⟨1, one_pos, fun t q _ => cylinderCircleProd_outCollar e t q⟩⟩

/-- The cylinder over the flat torus is the product of the annulus `[0, 1] × S¹` with the circle:
a product with the circle whose ends are not empty. -/
theorem isCircleProduct_cylinder_flatTorusExtended :
    (ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
      flatTorusExtended.isLagrangian).IsCircleProduct (BordismB.cylinder circle) circleProd
      circleProd :=
  isCircleProduct_cylinder (M := circle) (T := flatTorusExtended) circleProd
    isCircleProduct_flatTorusExtended.1

/-- **The products exist**: for every surface `Y` from `M` to `N` and every two extended surfaces
which are `M × S¹` and `N × S¹`, there is an extended bordism between them which is `Y × S¹`. -/
theorem exists_isCircleProduct_bordism {M N : ClosedOrientedManifold 1} {T T' : ExtendedSurface}
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    (h : T.surface.IsCircleProduct T.lagrangian M e)
    (h' : T'.surface.IsCircleProduct T'.lagrangian N e') (Y : BordismB M N) :
    ∃ W : ExtendedBordismB T T', W.IsCircleProduct Y e e' :=
  ⟨_, (⟨T, e, h⟩ : CircleChart M).isCircleProduct_bordism ⟨T', e', h'⟩ Y⟩

/-- The identification of the incoming end of a product with the circle preserves orientation,
if it is a diffeomorphism: at its ends, the orientation of a product `Y × S¹` is that of the
products `M × S¹`. -/
theorem ExtendedBordismB.IsCircleProduct.preserves
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (h : W.IsCircleProduct Y e e') :
    T.surface.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e := by
  obtain ⟨-, ψ, hψ, ⟨ε, hε, hin⟩, -⟩ := h
  intro p
  exact (preservesAt_inCollar_prodCircle_iff W.toBordismB Y ψ e hin (Manifold.halfLineMk 0)
    (halfLineMk_zero_lt hε) p).1 (hψ _)

/-- The cylinder over the flat torus is not the product of the annulus with the circle when its
incoming end is identified with `S¹ × S¹` with the two circles exchanged, whatever the
identification of its outgoing end: the exchange reverses orientation. -/
theorem not_isCircleProduct_cylinder_flatTorusExtended_swap
    (e' : flatTorusExtended.surface.carrier → circle.carrier × Circle) :
    ¬ (ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
      flatTorusExtended.isLagrangian).IsCircleProduct (BordismB.cylinder circle)
      (circleProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)) e' := by
  intro h
  have h1 := ExtendedBordismB.IsCircleProduct.preserves (T := flatTorusExtended) (M := circle) h
  have h2 : flatTorus.orientation.Preserves
      (-(Surface.circleOrientation.prod Surface.circleOrientation))
      (circleProd.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)) :=
    Manifold.Orientation.Preserves.diffeomorph_trans preserves_circleProd
      Surface.reverses_torusOrientation_swap
  exact (h1 (circleProd.symm (1, 1))).not_neg (h2 _)

/-- The product with the circle is compatible with disjoint unions: if `W` is the product
`Y × S¹` and `W₂` is the product `Y₂ × S¹`, then the disjoint union of `W` and `W₂` is the product
`(Y ⊔ Y₂) × S¹`, its ends being identified with `(M ⊔ M₂) × S¹` and `(N ⊔ N₂) × S¹` by the
disjoint unions of the identifications of the ends of `W` and `W₂`. -/
theorem ExtendedBordismB.IsCircleProduct.sum {M N M₂ N₂ : ClosedOrientedManifold 1}
    {T T' T₂ T₂' : ExtendedSurface} {W : ExtendedBordismB T T'} {W₂ : ExtendedBordismB T₂ T₂'}
    {Y : BordismB M N} {Y₂ : BordismB M₂ N₂}
    {e : T.surface.carrier → M.carrier × Circle} {e' : T'.surface.carrier → N.carrier × Circle}
    {e₂ : T₂.surface.carrier → M₂.carrier × Circle}
    {e₂' : T₂'.surface.carrier → N₂.carrier × Circle}
    {f : (T.sum T₂).surface.carrier → (M.sum M₂).carrier × Circle}
    {f' : (T'.sum T₂').surface.carrier → (N.sum N₂).carrier × Circle}
    (h : W.IsCircleProduct Y e e') (h₂ : W₂.IsCircleProduct Y₂ e₂ e₂')
    (hl : ∀ p : T.surface.carrier, f (Sum.inl p) = (Sum.inl (e p).1, (e p).2))
    (hr : ∀ p : T₂.surface.carrier, f (Sum.inr p) = (Sum.inr (e₂ p).1, (e₂ p).2))
    (hl' : ∀ q : T'.surface.carrier, f' (Sum.inl q) = (Sum.inl (e' q).1, (e' q).2))
    (hr' : ∀ q : T₂'.surface.carrier, f' (Sum.inr q) = (Sum.inr (e₂' q).1, (e₂' q).2)) :
    (W.sum W₂).IsCircleProduct (Y.sum Y₂) f f' := by
  obtain ⟨hw, ψ, hψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  obtain ⟨hw₂, ψ₂, hψ₂, ⟨ε₂, hε₂, hin₂⟩, ⟨ε₂', hε₂', hout₂⟩⟩ := h₂
  refine ⟨?_, sumCircleMap ψ ψ₂, preserves_sumCircleMap hψ hψ₂,
    ⟨min ε ε₂, lt_min hε hε₂, ?_⟩, ⟨min ε' ε₂', lt_min hε' hε₂', ?_⟩⟩
  · show W.weight + W₂.weight = 0
    rw [hw, hw₂, add_zero]
  · rintro t (p | p) ht
    · rw [hl p]
      exact congrArg (fun x : Y.carrier × Circle => ((Sum.inl x.1 : Y.carrier ⊕ Y₂.carrier), x.2))
        (hin t p (lt_of_lt_of_le ht (min_le_left _ _)))
    · rw [hr p]
      exact congrArg (fun x : Y₂.carrier × Circle => ((Sum.inr x.1 : Y.carrier ⊕ Y₂.carrier), x.2))
        (hin₂ t p (lt_of_lt_of_le ht (min_le_right _ _)))
  · rintro t (q | q) ht
    · rw [hl' q]
      exact congrArg (fun x : Y.carrier × Circle => ((Sum.inl x.1 : Y.carrier ⊕ Y₂.carrier), x.2))
        (hout t q (lt_of_lt_of_le ht (min_le_left _ _)))
    · rw [hr' q]
      exact congrArg (fun x : Y₂.carrier × Circle => ((Sum.inr x.1 : Y.carrier ⊕ Y₂.carrier), x.2))
        (hout₂ t q (lt_of_lt_of_le ht (min_le_right _ _)))

/-- Two copies of the cylinder over the flat torus form the product of two annuli with the
circle, the ends being identified as in `isCircleProduct_sum_flatTorusExtended`. -/
theorem isCircleProduct_sum_cylinder_flatTorusExtended :
    ((ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
      flatTorusExtended.isLagrangian).sum
      (ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
        flatTorusExtended.isLagrangian)).IsCircleProduct
      ((BordismB.cylinder circle).sum (BordismB.cylinder circle))
      (sumCircleProd circleProd circleProd) (sumCircleProd circleProd circleProd) :=
  isCircleProduct_cylinder_flatTorusExtended.sum isCircleProduct_cylinder_flatTorusExtended
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The product with the circle is compatible with the reversal of orientation: the reverse of a
product `Y × S¹` is the product of the reverse of `Y` with the circle, the two ends and their
identifications being exchanged. -/
theorem ExtendedBordismB.IsCircleProduct.reverse (h : W.IsCircleProduct Y e e') :
    W.reverse.IsCircleProduct Y.reverse e' e := by
  obtain ⟨hw, ψ, hψ, hin, hout⟩ := h
  refine ⟨?_, ψ, ?_, hout, hin⟩
  · show -W.weight = 0
    rw [hw, neg_zero]
  · show (-W.toBordismB.orientation).Preserves
      ((-Y.orientation).prod Surface.circleOrientation) ψ
    rw [Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 hψ

/-- Being a product with the circle is a property of the class of the 3-manifold: an extended
bordism of weight `0` whose bordism is equivalent to that of the product `Y × S¹` is the product
`Y × S¹`, with the same identifications of the ends. -/
theorem ExtendedBordismB.IsCircleProduct.of_equiv {W' : ExtendedBordismB T T'}
    (h : W.IsCircleProduct Y e e') (hW : W.toBordismB.Equiv W'.toBordismB) (hw : W'.weight = 0) :
    W'.IsCircleProduct Y e e' := by
  obtain ⟨-, ψ, hψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  obtain ⟨φ, hφ, ⟨δ, hδ, hφin⟩, ⟨δ', hδ', hφout⟩⟩ := hW
  refine ⟨hw, φ.symm.trans ψ,
    Manifold.Orientation.Preserves.diffeomorph_trans hφ.diffeomorph_symm hψ,
    ⟨min ε δ, lt_min hε hδ, fun t p ht => ?_⟩, ⟨min ε' δ', lt_min hε' hδ', fun t q ht => ?_⟩⟩
  · have h1 : φ.symm (W'.toBordismB.inCollar (t, p)) = W.toBordismB.inCollar (t, p) := by
      rw [← hφin (t, p) (lt_of_lt_of_le ht (min_le_right _ _)), φ.symm_apply_apply]
    change ψ (φ.symm (W'.toBordismB.inCollar (t, p))) = _
    rw [h1, hin t p (lt_of_lt_of_le ht (min_le_left _ _))]
  · have h1 : φ.symm (W'.toBordismB.outCollar (t, q)) = W.toBordismB.outCollar (t, q) := by
      rw [← hφout (t, q) (lt_of_lt_of_le ht (min_le_right _ _)), φ.symm_apply_apply]
    change ψ (φ.symm (W'.toBordismB.outCollar (t, q))) = _
    rw [h1, hout t q (lt_of_lt_of_le ht (min_le_left _ _))]

/-- Being a product with the circle is a property of the class of the surface: the product
`Y × S¹` is also the product `Y' × S¹` for every surface `Y'` equivalent to `Y`, with the same
identifications of the ends. -/
theorem ExtendedBordismB.IsCircleProduct.of_equiv_surface {Y' : BordismB M N}
    (h : W.IsCircleProduct Y e e') (hY : Y.Equiv Y') : W.IsCircleProduct Y' e e' := by
  obtain ⟨hw, ψ, hψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  obtain ⟨φ, hφ, ⟨δ, hδ, hφin⟩, ⟨δ', hδ', hφout⟩⟩ := hY
  have hprod : (Y.orientation.prod Surface.circleOrientation).Preserves
      (Y'.orientation.prod Surface.circleOrientation)
      (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
    Manifold.Orientation.Preserves.prodMap hφ
      (Manifold.Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (φ.mdifferentiable (by simp)) ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
  refine ⟨hw, ψ.trans (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡 1) Circle ∞)),
    Manifold.Orientation.Preserves.diffeomorph_trans hψ hprod,
    ⟨min ε δ, lt_min hε hδ, fun t p ht => ?_⟩, ⟨min ε' δ', lt_min hε' hδ', fun t q ht => ?_⟩⟩
  · change Prod.map φ id (ψ (W.toBordismB.inCollar (t, p))) = _
    rw [hin t p (lt_of_lt_of_le ht (min_le_left _ _))]
    exact Prod.ext (hφin (t, (e p).1) (lt_of_lt_of_le ht (min_le_right _ _))) rfl
  · change Prod.map φ id (ψ (W.toBordismB.outCollar (t, q))) = _
    rw [hout t q (lt_of_lt_of_le ht (min_le_left _ _))]
    exact Prod.ext (hφout (t, (e' q).1) (lt_of_lt_of_le ht (min_le_right _ _))) rfl

/-- The product with the circle is compatible with gluing: let `W₁` be the product `Y₁ × S¹` and
`W₂` the product `Y₂ × S¹`, their common end being identified with `N × S¹` by the same
diffeomorphism.  If the bordism of `X` is a gluing of the bordisms of `W₁` and `W₂`, and the
surface `Y` is a gluing of `Y₁` and `Y₂`, then `X`, if its weight is `0`, is the product
`Y × S¹`.  The weight of a gluing of `W₁` and `W₂` as extended bordisms is minus the Maslov index
of three subspaces of the cohomology of the common end. -/
theorem ExtendedBordismB.IsCircleProduct.gluing {M N P : ClosedOrientedManifold 1}
    {T T' T'' : ExtendedSurface} {W₁ : ExtendedBordismB T T'} {W₂ : ExtendedBordismB T' T''}
    {X : ExtendedBordismB T T''} {Y₁ : BordismB M N} {Y₂ : BordismB N P} {Y : BordismB M P}
    {e : T.surface.carrier → M.carrier × Circle}
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    {e'' : T''.surface.carrier → P.carrier × Circle}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    {k₁ : Y₁.carrier → Y.carrier} {k₂ : Y₂.carrier → Y.carrier}
    (h₁ : W₁.IsCircleProduct Y₁ e e') (h₂ : W₂.IsCircleProduct Y₂ e' e'')
    (hX : BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂)
    (hY : BordismB.IsGluing Y₁ Y₂ Y k₁ k₂) (hw : X.weight = 0) :
    X.IsCircleProduct Y e e'' :=
  h₁.of_isGluing h₂ hX hY hw

/-- The weight clause is consistent with gluing: **every gluing of two products with the circle,
as extended bordisms, has weight `0`**, so it is a product, whatever the two surfaces; the three
subspaces in the Maslov index are invariant under the conjugation of the circle, which changes
the sign of the intersection form. -/
theorem ExtendedBordismB.IsCircleProduct.gluing_of_extended {M N P : ClosedOrientedManifold 1}
    {T T' T'' : ExtendedSurface} {W₁ : ExtendedBordismB T T'} {W₂ : ExtendedBordismB T' T''}
    {X : ExtendedBordismB T T''} {Y₁ : BordismB M N} {Y₂ : BordismB N P} {Y : BordismB M P}
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    {e'' : T''.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ P.carrier × Circle}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    {k₁ : Y₁.carrier → Y.carrier} {k₂ : Y₂.carrier → Y.carrier}
    (hT : T.surface.IsCircleProduct T.lagrangian M e)
    (hT' : T'.surface.IsCircleProduct T'.lagrangian N e')
    (hT'' : T''.surface.IsCircleProduct T''.lagrangian P e'')
    (h₁ : W₁.IsCircleProduct Y₁ e e') (h₂ : W₂.IsCircleProduct Y₂ e' e'')
    (hX : W₁.IsGluing W₂ X j₁ j₂) (hY : BordismB.IsGluing Y₁ Y₂ Y k₁ k₂) :
    X.IsCircleProduct Y e e'' :=
  h₁.gluing h₂ hX.1 hY (h₁.weight_eq_zero_of_isGluing hT hT' hT'' h₂ hX)

/-- Every gluing of two copies of the cylinder over the flat torus, as extended bordisms, is the
product of the annulus with the circle: the annulus is a gluing of two copies of itself, and the
weight of the gluing is `0`, since the cylinder carries the line of the second winding class to
itself and the Maslov index of three subspaces two of which are equal vanishes. -/
theorem isCircleProduct_of_isGluing_cylinder_flatTorusExtended
    {X : ExtendedBordismB flatTorusExtended flatTorusExtended}
    {j₁ j₂ : (BordismB.cylinder flatTorus).carrier → X.toBordismB.carrier}
    (hX : ExtendedBordismB.IsGluing
      (ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
        flatTorusExtended.isLagrangian)
      (ExtendedBordismB.cylinder flatTorusExtended.surface flatTorusExtended.isLagrangian
        flatTorusExtended.isLagrangian) X j₁ j₂) :
    X.IsCircleProduct (BordismB.cylinder circle) circleProd circleProd := by
  obtain ⟨k₁, k₂, hY⟩ := exists_isGluing_cylinder_self (BordismB.cylinder circle)
  have hw : X.weight = 0 := by
    rw [hX.weight_eq_add_of_pushLagrangian_eq (cylinder_pushLagrangian _ _)]
    rfl
  exact isCircleProduct_cylinder_flatTorusExtended.gluing
    isCircleProduct_cylinder_flatTorusExtended hX.1 hY hw

/-- The 3-torus with a weight other than `0` is not a product with the circle. -/
theorem not_isCircleProduct_threeTorus_of_ne_zero {n : ℤ} (hn : n ≠ 0)
    (e e' : ExtendedSurface.empty.surface.carrier →
      (ClosedOrientedManifold.empty 1).carrier × Circle) :
    ¬ (threeTorus n).IsCircleProduct torusBordism e e' :=
  fun h => hn h.1

/-- The bordism without points, with the weight `n`, is the product of the surface without
points with the circle exactly when `n = 0`. -/
theorem isCircleProduct_emptyExtended_iff (n : ℤ) :
    (emptyExtended n).IsCircleProduct
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      emptyProd emptyProd ↔ n = 0 := by
  refine ⟨fun h => h.1, ?_⟩
  rintro rfl
  have hW : IsEmpty (emptyExtended 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  refine ⟨rfl, ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x,
    fun x => isEmptyElim x.1⟩, fun x => isEmptyElim x, ⟨1, one_pos, fun _ p => isEmptyElim p⟩,
    ⟨1, one_pos, fun _ q => isEmptyElim q⟩⟩

/-- The bordism without points is not the product of the torus with the circle. -/
theorem not_isCircleProduct_emptyExtended_torus
    (e e' : ExtendedSurface.empty.surface.carrier →
      (ClosedOrientedManifold.empty 1).carrier × Circle) :
    ¬ (emptyExtended 0).IsCircleProduct torusBordism e e' := by
  rintro ⟨-, ψ, -⟩
  obtain ⟨y⟩ : Nonempty torusBordism.carrier := inferInstance
  have : IsEmpty (emptyExtended 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  exact isEmptyElim (ψ.symm (y, 1))

/-- The 3-sphere is not the product of a surface with the circle: its first cohomology vanishes,
and that of a product with the circle contains the classes of the circle. -/
theorem not_isCircleProduct_threeSphere
    (Y : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    (e e' : ExtendedSurface.empty.surface.carrier →
      (ClosedOrientedManifold.empty 1).carrier × Circle) :
    ¬ threeSphere.IsCircleProduct Y e e' := by
  rintro ⟨-, ψ, -⟩
  have hsub : Subsingleton (singularCohomologyB ℝ threeSphere.toBordismB.carrier ℝ 1) := by
    have : SimplyConnectedSpace (sphere 2).carrier := by
      have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      exact inferInstanceAs (SimplyConnectedSpace (Manifold.OverHalfSpace (2 + 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
    exact subsingleton_singularCohomology_one ℝ (sphere 2).carrier ℝ
  obtain ⟨x₀⟩ : Nonempty (sphere 2).carrier := inferInstance
  have : Nonempty Y.carrier := ⟨(ψ x₀).1⟩
  have hinj := singularCohomologyB.map_snd_injective ℝ ℝ ψ.toHomeomorph
    (g := ψ.toHomeomorph.sndMap) (fun _ => rfl) 1
  have h1 : Subsingleton (singularCohomologyB ℝ Circle ℝ 1) :=
    ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  have h2 : finrank ℝ (singularCohomologyB ℝ Circle ℝ 1) = 0 := finrank_zero_of_subsingleton
  rw [finrank_singularCohomology_one_circle] at h2
  exact one_ne_zero h2

end Threefold

/-! ### Reduction along the circle -/

section Reduction

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  {Z : ExtendedTQFTB V} {R : TQFT 1 (ModuleCat.{0} ℂ)}

/-- The state space of the reduced theory on `M` has the dimension of the state space of `Z` on
`M × S¹`. -/
theorem ExtendedTQFTB.IsCircleReduction.finrank_eq (h : Z.IsCircleReduction R)
    {M : ClosedOrientedManifold 1} {T : ExtendedSurface}
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (hT : T.surface.IsCircleProduct T.lagrangian M e) :
    finrank ℂ (R.obj M) = finrank ℂ (V T) := by
  obtain ⟨ι, -⟩ := h
  exact (ι M T e hT).finrank_eq

/-- The state space of the circle in a reduction of `Z` has the dimension of the state space of
`Z` on the flat torus with the line of the second winding class. -/
theorem ExtendedTQFTB.IsCircleReduction.finrank_circle (h : Z.IsCircleReduction R) :
    finrank ℂ (R.obj circle) = finrank ℂ (V flatTorusExtended) :=
  h.finrank_eq isCircleProduct_flatTorusExtended

/-- The reduced theory on a closed surface `Y` is the number of `Z` on `Y × S¹`: if `R` takes
`Y` to the multiplication by `c`, then `c` is the value of `Z` on the closed 3-manifold
`Y × S¹`. -/
theorem ExtendedTQFTB.IsCircleReduction.closed_value (h : Z.IsCircleReduction R)
    {Y : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    {W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    (hW : W.IsCircleProduct Y emptyProd emptyProd) {c : ℂ}
    (hc : ∀ v : R.obj (ClosedOrientedManifold.empty 1),
      (R.map (Hom.mk Y : ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)).hom v =
        c • v) :
    Z.unit (Z.map W (Z.unit.symm 1)) = c := by
  obtain ⟨ι, hnat, -⟩ := h
  have h1 := hnat _ _ _ _ emptyProd emptyProd isCircleProduct_empty isCircleProduct_empty Y W hW
  generalize ι _ _ emptyProd isCircleProduct_empty = j at h1
  have h2 : Z.map W (j (j.symm (Z.unit.symm 1))) =
      j ((R.map (Hom.mk Y)).hom (j.symm (Z.unit.symm 1))) := LinearMap.congr_fun h1 _
  rw [j.apply_symm_apply, hc, map_smul, j.apply_symm_apply] at h2
  rw [h2, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- A theory of dimension two with a morphism to a reduction of `Z` along the circle is itself a
reduction of `Z`: the reductions of `Z` form an isomorphism class of theories. -/
theorem ExtendedTQFTB.IsCircleReduction.of_hom (h : Z.IsCircleReduction R)
    {R' : TQFT 1 (ModuleCat.{0} ℂ)} (f : R' ⟶ R) : Z.IsCircleReduction R' := by
  obtain ⟨ι, hnat, hmon⟩ := h
  have hiso : ∀ M, IsIso (f.hom.hom.app M) := TQFTSanity.isIso_hom_app f
  refine ⟨fun M T e hT => (asIso (f.hom.hom.app M)).toLinearEquiv ≪≫ₗ ι M T e hT, ?_, ?_⟩
  · intro M N T T' e e' hT hT' Y W hW
    have h1 := hnat M N T T' e e' hT hT' Y W hW
    have h2 : (f.hom.hom.app N).hom ∘ₗ (R'.map (Hom.mk Y : M ⟶ N)).hom =
        (R.map (Hom.mk Y : M ⟶ N)).hom ∘ₗ (f.hom.hom.app M).hom :=
      congrArg ModuleCat.Hom.hom (TQFTSanity.hom_naturality f Y)
    ext v
    have h3 := LinearMap.congr_fun h1 ((f.hom.hom.app M).hom v)
    have h4 := LinearMap.congr_fun h2 v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h3 h4 ⊢
    exact h3.trans (congrArg _ h4.symm)
  · intro M N T T' e e' e'' hT hT' hT'' hl hr
    have h1 := hmon M N T T' e e' e'' hT hT' hT'' hl hr
    have h2 : (f.hom.hom.app (M.sum N)).hom ∘ₗ (Functor.LaxMonoidal.μ R'.toFunctor M N).hom =
        (Functor.LaxMonoidal.μ R.toFunctor M N).hom ∘ₗ
          TensorProduct.map (f.hom.hom.app M).hom (f.hom.hom.app N).hom :=
      congrArg ModuleCat.Hom.hom (TQFTSanity.hom_tensor f M N)
    refine TensorProduct.ext' fun x y => ?_
    have h3 := LinearMap.congr_fun h1 ((f.hom.hom.app M).hom x ⊗ₜ[ℂ] (f.hom.hom.app N).hom y)
    have h4 := LinearMap.congr_fun h2 (x ⊗ₜ[ℂ] y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul] at h3 h4 ⊢
    exact (congrArg _ h4).trans h3

/-- **The reduction always exists** (Carqueville–Runkel, Proposition 2.9): every theory on extended
surfaces has a two-dimensional theory which is its reduction along the circle. -/
theorem exists_isCircleReduction {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] (Z : ExtendedTQFTB V) :
    ∃ R : TQFT 1 (ModuleCat.{0} ℂ), Z.IsCircleReduction R :=
  ⟨_, Z.isCircleReduction_circleReductionTQFT⟩

/-- **The reduction is unique up to isomorphism**: a theory is a reduction of `Z` exactly when it
is isomorphic to a given one as a symmetric monoidal functor. -/
theorem ExtendedTQFTB.IsCircleReduction.iff_nonempty_iso (h : Z.IsCircleReduction R)
    (R' : TQFT 1 (ModuleCat.{0} ℂ)) : Z.IsCircleReduction R' ↔ Nonempty (R' ≅ R) := by
  refine ⟨fun h' => ?_, fun ⟨f⟩ => h.of_hom f.hom⟩
  obtain ⟨f⟩ := ExtendedTQFTB.IsCircleReduction.nonempty_hom h' h
  have := TQFTSanity.isIso_hom f
  exact ⟨asIso f⟩

/-- Any two reductions of a theory are isomorphic. -/
theorem ExtendedTQFTB.IsCircleReduction.nonempty_iso {R' : TQFT 1 (ModuleCat.{0} ℂ)}
    (h : Z.IsCircleReduction R) (h' : Z.IsCircleReduction R') : Nonempty (R ≅ R') :=
  (h'.iff_nonempty_iso R).1 h

/-- Taking the product with the circle computes a dimension (Corollary 2.8) in every theory: the
number of the 3-torus with the weight `0` is the dimension of the state space of the torus, the
value on the torus of the reduced theory. -/
theorem unit_map_threeTorus {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] (Z : ExtendedTQFTB V) :
    Z.unit (Z.map (threeTorus 0) (Z.unit.symm 1)) =
      (finrank ℂ (V flatTorusExtended) : ℂ) := by
  obtain ⟨R, h⟩ := exists_isCircleReduction Z
  have := TQFTSanity.finite_obj R circle
  rw [h.closed_value isCircleProduct_threeTorus (TQFT.hom_map_mk_torusBordism R), h.finrank_circle]

/-- The integrality of the reduced theory on the torus: every reduction of every theory takes the
torus to the multiplication by a natural number, the dimension of the state space of the
torus. -/
theorem ExtendedTQFTB.IsCircleReduction.map_torusBordism (h : Z.IsCircleReduction R)
    (v : R.obj (ClosedOrientedManifold.empty 1)) :
    (R.map (Hom.mk torusBordism :
      ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)).hom v =
      (finrank ℂ (V flatTorusExtended) : ℂ) • v := by
  have := TQFTSanity.finite_obj R circle
  rw [TQFT.hom_map_mk_torusBordism, h.finrank_circle]

/-- The theory on the empty 3-manifold with the factor `κ` sees the weight, and it has a
reduction along the circle: its reduction gives the empty surface the number `κ ^ 0 = 1`,
although the bordism without points has the number `κ ^ n` with the weight `n`. -/
theorem exists_isCircleReduction_anomaly (κ : ℂˣ) :
    ∃ R : TQFT 1 (ModuleCat.{0} ℂ), (ExtendedTQFTSanity.anomaly κ).IsCircleReduction R :=
  exists_isCircleReduction _

/-- A theory which sees the weight: every reduction of the theory on the empty 3-manifold takes
the surface without points to the identity, whatever the factor `κ`. -/
theorem ExtendedTQFTB.IsCircleReduction.map_emptyBordism_anomaly {κ : ℂˣ}
    {R : TQFT 1 (ModuleCat.{0} ℂ)} (h : (ExtendedTQFTSanity.anomaly κ).IsCircleReduction R)
    (v : R.obj (ClosedOrientedManifold.empty 1)) :
    (R.map (Hom.mk (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
      ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)).hom v = v := by
  obtain ⟨ι, hnat, -⟩ := h
  have h1 := hnat _ _ _ _ emptyProd emptyProd isCircleProduct_empty isCircleProduct_empty
    _ (emptyExtended 0) ((isCircleProduct_emptyExtended_iff 0).2 rfl)
  generalize ι _ _ emptyProd isCircleProduct_empty = j at h1
  refine j.injective (Eq.trans (LinearMap.congr_fun h1 v).symm ?_)
  funext ⟨hS⟩
  exact ExtendedTQFTSanity.anomalyMap_apply_of_weight_eq_zero κ (emptyExtended 0)
    (inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)) rfl (j v) ⟨hS⟩ ⟨hS⟩

/-- The colouring theory of dimension two is the reduction along the circle of the colouring
theory of dimension three: a colouring of `M × S¹` is a colouring of `M`. -/
theorem isCircleReduction_colouring (κ : Type) [Finite κ] :
    (Colouring.extendedTQFT κ).IsCircleReduction (colouringTQFT ℂ κ 1) := by
  refine ⟨fun M T e _ =>
    LinearEquiv.funCongrLeft ℂ ℂ (LocallyConstant.prodEquiv e.toHomeomorph 1 κ), ?_, ?_⟩
  · intro M N T T' e e' h h' Y W hW
    obtain ⟨-, ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := hW
    exact Colouring.colourMap_prod ℂ W.toBordismB Y e.toHomeomorph e'.toHomeomorph
      ψ.toHomeomorph 1 (fun p => hin _ p (halfLineMk_zero_lt hε))
      (fun q => hout _ q (halfLineMk_zero_lt hε'))
  · intro M N T T' e e' e'' h h' h'' hl hr
    exact Colouring.tensorMap_prod ℂ e.toHomeomorph e'.toHomeomorph e''.toHomeomorph 1 hl hr

/-- The trivial theory of dimension two is not the reduction along the circle of the colouring
theory of dimension three with two colours: the 3-torus, the product of the torus with the
circle, has the number `2` in the second theory and the torus has the number `1` in the
first. -/
theorem not_isCircleReduction_colouring_trivial :
    ¬ (Colouring.extendedTQFT (Fin 2)).IsCircleReduction
      (TQFTSanity.trivial 1 (ModuleCat.{0} ℂ)) := by
  intro h
  have h1 := h.closed_value isCircleProduct_threeTorus (c := 1) fun v => (one_smul ℂ v).symm
  have h2 : ∀ f : LocallyConstant ExtendedSurface.empty.surface.carrier (Fin 2) → ℂ,
      (Colouring.extendedTQFT (Fin 2)).map (threeTorus 0) f = (2 : ℂ) • f := by
    intro f
    funext ψ
    rw [Colouring.extendedTQFT_map]
    refine (Colouring.colourMap_apply_of_isEmpty threeTorusBordism f ψ).trans ?_
    have h3 : ∀ a : Fin 2,
        f (LocallyConstant.const (ClosedOrientedManifold.empty 2).carrier a) = f ψ :=
      fun a => congrArg f (LocallyConstant.eq_of_isEmpty _ _)
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply,
      nsmul_eq_mul, smul_eq_mul]
    norm_num
  rw [h2, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h1
  norm_num at h1

/-- The colouring theory of dimension two with three colours is not the reduction along the
circle of the colouring theory of dimension three with two colours: its space for the circle has
the dimension `3`, and the space of the torus in the second theory has the dimension `2`. -/
theorem not_isCircleReduction_colouring_two_three :
    ¬ (Colouring.extendedTQFT (Fin 2)).IsCircleReduction (colouringTQFT ℂ (Fin 3) 1) := by
  intro h
  have h1 := h.finrank_circle
  have := pathConnectedSpace_circle
  have hc : ConnectedSpace flatTorus.carrier :=
    circleProd.toHomeomorph.symm.surjective.connectedSpace circleProd.toHomeomorph.symm.continuous
  have h2 : finrank ℂ ((colouringTQFT ℂ (Fin 3) 1).obj circle) = 3 :=
    (LocallyConstant.finrank_fun ℂ circle.carrier (Fin 3)).trans (Fintype.card_fin 3)
  have h3 : finrank ℂ (LocallyConstant flatTorusExtended.surface.carrier (Fin 2) → ℂ) = 2 :=
    (LocallyConstant.finrank_fun ℂ flatTorus.carrier (Fin 2)).trans (Fintype.card_fin 2)
  rw [h2, h3] at h1
  norm_num at h1

/-- The value of a reduction on the torus: every reduction along the circle of the colouring
theory of dimension three with `n` colours takes the torus, a closed surface, to the
multiplication by `n`, the number of the 3-torus in that theory. -/
theorem ExtendedTQFTB.IsCircleReduction.map_torusBordism_colouring {n : ℕ}
    {R : TQFT 1 (ModuleCat.{0} ℂ)} (h : (Colouring.extendedTQFT (Fin n)).IsCircleReduction R)
    (v : R.obj (ClosedOrientedManifold.empty 1)) :
    (R.map (Hom.mk torusBordism :
      ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1)).hom v = (n : ℂ) • v := by
  obtain ⟨ι, hnat, -⟩ := h
  have h1 := hnat _ _ _ _ emptyProd emptyProd isCircleProduct_empty isCircleProduct_empty
    torusBordism (threeTorus 0) isCircleProduct_threeTorus
  generalize ι _ _ emptyProd isCircleProduct_empty = j at h1
  have h2 : ∀ f : LocallyConstant ExtendedSurface.empty.surface.carrier (Fin n) → ℂ,
      (Colouring.extendedTQFT (Fin n)).map (threeTorus 0) f = (n : ℂ) • f := by
    intro f
    funext ψ
    rw [Colouring.extendedTQFT_map]
    refine (Colouring.colourMap_apply_of_isEmpty threeTorusBordism f ψ).trans ?_
    have h3 : ∀ a : Fin n,
        f (LocallyConstant.const (ClosedOrientedManifold.empty 2).carrier a) = f ψ :=
      fun a => congrArg f (LocallyConstant.eq_of_isEmpty _ _)
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply,
      nsmul_eq_mul, smul_eq_mul]
  have h4 : (Colouring.extendedTQFT (Fin n)).map (threeTorus 0) (j v) =
      j ((R.map (Hom.mk torusBordism)).hom v) := LinearMap.congr_fun h1 v
  rw [h2, ← map_smul] at h4
  exact (j.injective h4).symm

end Reduction

end BordismB
