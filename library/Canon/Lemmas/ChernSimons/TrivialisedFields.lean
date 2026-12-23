/-
Bordered fields on trivialised bundles over the cylinder and the torus, for any Lie group.
-/
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.Bordism.CylinderTorus
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Trivialised bordered fields

On a product bundle with the connection of a trivialisation a section `x ↦ (x, c x)` over the
circles gives bordered fields on the cylinder and on the torus. The
one-form `r^*η` of a field `(η, r)` on its circles is carried by isomorphisms.

## Main results

* `ChernSimons.TrivialisedFields.annulus`, `ChernSimons.TrivialisedFields.torus`,
  `ChernSimons.TrivialisedFields.torusCut`: fields on the cylinder and on the torus, and the cut.
* `ChernSimons.TrivialisedFields.gaugeIso`, `ChernSimons.TrivialisedFields.torusTurn`:
  isomorphisms of them.
* `ChernSimons.BorderedField.Iso.isHorizontalSection`: horizontality of the section is invariant.
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

attribute [local instance] PrincipalBundle.rightMulAction

open BordismB.CylinderTorus (cylinderBend)

/-- The two circles of the cylinder. -/
abbrev ends : BordismB.ClosedOrientedManifold 1 := BordismB.circle.sum BordismB.circle.reverse

/-- The field on the cylinder of the connection of `u` with the section `c` over the circles. -/
@[reducible] def annulus (u : cylinderBend.carrier → G) (hu : ContMDiff (𝓡∂ 2) I ∞ u)
    (c : ends.carrier → G) (hc : ContMDiff (𝓡 1) I ∞ c) : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := cylinderBend.carrier
  finrank_eq := finrank_euclideanSpace_fin
  orientation := cylinderBend.orientation
  circles := ends
  incl := cylinderBend.outEnd
  contMDiff_incl := cylinderBend.contMDiff_outEnd
  isBoundary := cylinderBend.isBoundary_outEnd_of_empty
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanHalfSpace 2) H
  IQ := (𝓡∂ 2).prod I
  bundle := product G cylinderBend.carrier
  isSmooth := isSmooth_product I G (𝓡∂ 2)
  connection := form I (𝓡∂ 2) u
  isConnection := isConnection_form I (𝓡∂ 2) hu
  boundarySection x := (cylinderBend.outEnd x, c x)
  contMDiff_boundarySection := cylinderBend.contMDiff_outEnd.prodMk hc
  proj_boundarySection _ := rfl

/-- The field on the torus of the connection of `u`, with no boundary. -/
@[reducible] def torus (u : Circle × Circle → G)
    (hu : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ u) : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  HY := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  IY := (𝓡 1).prod (𝓡 1)
  carrier := Circle × Circle
  finrank_eq := by simp
  orientation := Surface.circleOrientation.prod Surface.circleOrientation
  circles := BordismB.ClosedOrientedManifold.empty 1
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    by rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty],
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  EQ := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × E
  HQ := ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) H
  IQ := ((𝓡 1).prod (𝓡 1)).prod I
  bundle := product G (Circle × Circle)
  isSmooth := isSmooth_product I G ((𝓡 1).prod (𝓡 1))
  connection := form I ((𝓡 1).prod (𝓡 1)) u
  isConnection := isConnection_form I ((𝓡 1).prod (𝓡 1)) hu
  boundarySection x := isEmptyElim x
  contMDiff_boundarySection x := isEmptyElim x
  proj_boundarySection x := isEmptyElim x

/-- The torus cut along `{1} × S¹`, with the section `t` over it. -/
@[reducible] def torusCut (u : Circle × Circle → G)
    (hu : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ u) (t : Circle → G)
    (ht : ContMDiff (𝓡 1) I ∞ t) : (torus I u hu).Cut where
  curve := BordismB.circle
  embedding := BordismB.CylinderTorus.embedding
  curveSection x := (BordismB.CylinderTorus.embedding x, t x)
  contMDiff_curveSection := (contMDiff_const.prodMk contMDiff_id).prodMk ht
  proj_curveSection _ := rfl
  cut := annulus I (u ∘ BordismB.CylinderTorus.glue)
    (hu.comp BordismB.CylinderTorus.contMDiff_glue) (Sum.elim t t) (ht.sumElim ht)
  glue := BordismB.CylinderTorus.glue
  preserves := BordismB.CylinderTorus.preserves_glue
  glueMap := Prod.map BordismB.CylinderTorus.glue id
  glueMap_mem := mem_connectionMaps I ((𝓡 1).prod (𝓡 1)) (𝓡∂ 2) hu
    (BordismB.CylinderTorus.contMDiff_glue.prodMap contMDiff_id) (fun _ _ => rfl) fun _ => rfl
  proj_glueMap _ := rfl
  plus := Sum.inl
  minus := Sum.inr
  preserves_plus := Manifold.Orientation.preserves_inl _ _
  reverses_minus := by
    have h := Manifold.Orientation.preserves_neg_neg_iff.2
      (Manifold.Orientation.preserves_inr BordismB.circle.orientation
        (-BordismB.circle.orientation))
    rwa [Manifold.Orientation.neg_neg] at h
  isCutAlong := BordismB.CylinderTorus.isCutAlong_glue
  glueMap_boundarySection := by
    rintro _ ⟨x | x, rfl⟩
    · exact Or.inr ⟨x, Prod.ext
        ((congrFun BordismB.CylinderTorus.isCutAlong_glue.2.2.2.2.2.2.1.1 x).symm) rfl⟩
    · exact Or.inr ⟨x, Prod.ext
        ((congrFun BordismB.CylinderTorus.isCutAlong_glue.2.2.2.2.2.2.1.2.1 x).symm) rfl⟩

/-- The gauge transformation `(x, g) ↦ (x, w x * g)` from the field of `u * w` with the section
`c` to the field of `u` with the section `w * c`. -/
@[reducible] def gaugeIso {u w : cylinderBend.carrier → G} (hu : ContMDiff (𝓡∂ 2) I ∞ u)
    (hw : ContMDiff (𝓡∂ 2) I ∞ w) {c : ends.carrier → G} (hc : ContMDiff (𝓡 1) I ∞ c) :
    (annulus I (u * w) (hu.mul hw) c hc).Iso (annulus I u hu
      (fun x => w (cylinderBend.outEnd x) * c x)
      ((hw.comp cylinderBend.contMDiff_outEnd).mul hc)) where
  base := Diffeomorph.refl (𝓡∂ 2) cylinderBend.carrier ∞
  preserves := Manifold.Orientation.Preserves.id _
  map q := (q.1, w q.1 * q.2)
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 2) (𝓡∂ 2) hu
    (contMDiff_fst.prodMk ((hw.comp contMDiff_fst).mul contMDiff_snd))
    (fun g q => Prod.ext rfl (mul_assoc (w q.1) q.2 g).symm)
    fun q => (mul_assoc (u q.1) (w q.1) q.2).symm
  proj_map _ := rfl
  image_boundarySection := by
    rw [← range_comp]
    rfl

/-- Multiplication by a constant from the left is an automorphism of the product field on the
torus. -/
@[reducible] def torusTurn (a : G) :
    (torus I (fun _ => (1 : G)) contMDiff_const).Iso (torus I (fun _ => (1 : G)) contMDiff_const)
    where
  base := Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞
  preserves := Manifold.Orientation.Preserves.id _
  map q := (q.1, a * q.2)
  mem_connectionMaps := by
    show _ ∈ PrincipalBundle.connectionMaps _ (form I ((𝓡 1).prod (𝓡 1)) fun _ => (1 : G))
    rw [← form_const I ((𝓡 1).prod (𝓡 1)) a]
    exact mem_connectionMaps I ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) contMDiff_const
      (contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd))
      (fun g q => Prod.ext rfl (mul_assoc a q.2 g).symm) fun q => one_mul (a * q.2)
  proj_map _ := rfl
  image_boundarySection := by simp [range_eq_empty]

end TrivialisedFields

namespace BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The one-form that the connection pulls back to by the section over the circles is zero. -/
def IsHorizontalSection (W : BorderedField I G) : Prop :=
  ∀ x (v : TangentSpace (𝓡 1) x),
    W.connection (W.boundarySection x) (mfderiv (𝓡 1) W.IQ W.boundarySection x v) = 0

/-- Horizontality of the section is carried along isomorphisms. -/
theorem Iso.isHorizontalSection {W' W : BorderedField I G} (h : Iso W' W)
    (hW : W.IsHorizontalSection) : W'.IsHorizontalSection := fun x v => by
  obtain ⟨k, -, hks, -⟩ := h.exists_circleMap
  let w := mfderiv (𝓡 1) W'.IQ W'.boundarySection x v
  have e1 := mfderiv_comp_apply_of_eq (g := h.map) (f := W'.boundarySection) x
    (h.mem_connectionMaps.1.mdifferentiableAt (by simp))
    (W'.contMDiff_boundarySection.mdifferentiableAt (by simp)) rfl v
  have e2 := mfderiv_comp_apply_of_eq (g := W.boundarySection) (f := k) x
    (W.contMDiff_boundarySection.mdifferentiableAt (by simp))
    (k.contMDiff.mdifferentiableAt (by simp)) rfl v
  rw [← hks] at e2
  have e3 : W'.connection (W'.boundarySection x) w =
      W.connection (h.map (W'.boundarySection x))
        (mfderiv W'.IQ W.IQ h.map (W'.boundarySection x) w) := by
    rw [← h.mem_connectionMaps.2.2]
    rfl
  refine e3.trans ((PrincipalBundle.form_apply_congr W.connection (congrFun hks x) _).trans ?_)
  rw [← e1, e2]
  exact hW _ _

end BorderedField

namespace TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

open BordismB.CylinderTorus (cylinderBend)

/-- The section of the field of `u` and `c` is horizontal when `u * c` is constant. -/
theorem isHorizontalSection_annulus {u : cylinderBend.carrier → G}
    (hu : ContMDiff (𝓡∂ 2) I ∞ u) {c : ends.carrier → G} (hc : ContMDiff (𝓡 1) I ∞ c) {a : G}
    (h : ∀ x, u (cylinderBend.outEnd x) * c x = a) :
    (annulus I u hu c hc).IsHorizontalSection := fun x v =>
  PrincipalBundle.trivializationForm_mfderiv_eq_zero (contMDiff_coord I (𝓡∂ 2) hu) (c := a) h
    ((cylinderBend.contMDiff_outEnd.prodMk hc).mdifferentiableAt (by simp)) v

/-- If `u * c` has a derivative at a point where it is one, the section is not horizontal. -/
theorem not_isHorizontalSection_annulus {u : cylinderBend.carrier → G}
    (hu : ContMDiff (𝓡∂ 2) I ∞ u) {c : ends.carrier → G} (hc : ContMDiff (𝓡 1) I ∞ c)
    {x : ends.carrier} (h1 : u (cylinderBend.outEnd x) * c x = 1)
    (hd : mfderiv (𝓡 1) I (fun y => u (cylinderBend.outEnd y) * c y) x ≠ 0) :
    ¬ (annulus I u hu c hc).IsHorizontalSection := fun h => hd <| by
  refine ContinuousLinearMap.ext fun v => ?_
  have hs : ContMDiff (𝓡 1) ((𝓡∂ 2).prod I) ∞
      fun y : ends.carrier => (cylinderBend.outEnd y, c y) :=
    cylinderBend.contMDiff_outEnd.prodMk hc
  have e := mfderiv_comp_apply_of_eq
    (g := fun p : (product G cylinderBend.carrier).E =>
      (u (cylinderBend.outEnd x) * c x)⁻¹ * (u p.1 * p.2))
    (f := fun y : ends.carrier => (cylinderBend.outEnd y, c y)) x
    ((contMDiff_const.mul (contMDiff_coord I (𝓡∂ 2) hu)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) rfl v
  rw [show ((fun p : (product G cylinderBend.carrier).E =>
      (u (cylinderBend.outEnd x) * c x)⁻¹ * (u p.1 * p.2)) ∘
      fun y : ends.carrier => (cylinderBend.outEnd y, c y)) =
      fun y => u (cylinderBend.outEnd y) * c y from
    funext fun y => by simp only [Function.comp_apply, h1, inv_one, one_mul]] at e
  exact e.trans (h x v)

omit [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A smooth function on a disjoint union of two closed curves has a derivative at a point of the
first where its restriction to it has one. -/
theorem mfderiv_inl_ne_zero {M N : BordismB.ClosedOrientedManifold 1} {f : (M.sum N).carrier → G}
    (hf : ContMDiff (𝓡 1) I ∞ f) {x : M.carrier}
    (h : mfderiv (𝓡 1) I (fun y : M.carrier => f (Sum.inl y)) x ≠ 0) :
    mfderiv (𝓡 1) I f (Sum.inl x : (M.sum N).carrier) ≠ 0 := fun h0 => h <| by
  refine ContinuousLinearMap.ext fun v => ?_
  have hi : ContMDiff (𝓡 1) (𝓡 1) ∞ fun y : M.carrier => (Sum.inl y : (M.sum N).carrier) :=
    ContMDiff.inl
  have e := mfderiv_comp_apply_of_eq (M' := (M.sum N).carrier) (g := f)
    (f := fun y : M.carrier => (Sum.inl y : (M.sum N).carrier)) x
    (hf.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)) rfl v
  rw [h0] at e
  exact e

end TrivialisedFields

end ChernSimons

end
