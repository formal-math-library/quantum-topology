import Canon.Geometry.Manifold.Bordism.Halation.OrientedPoint
import Canon.Geometry.Manifold.Bordism.Halation.TwoHalo.Sanity
import Canon.Lemmas.ComplementaryLemmas.Bordism.IntegerPoints

/-!
# Tests for the positive and the negative point

* The halo of an oriented point is the germ of a surface at a point: over a `0`-manifold the
  normal spaces of the halation of dimension `2` are the tangent planes of the halo, and over a
  one-point manifold that halation has exactly two orientations, whatever the 2-halo.
* `pt₊` and `pt₋` are the two orientations of one haloed point, the origin of the line in the
  plane; the first is the coorientation of its 2-halo and the second is not; there is no third.
* The 2-halo of that haloed point coorients the germ of the line by the vector `1`; the germ of
  the `x`-axis in it is the only map induced by the `x`-axis, so nothing in the two points is
  chosen.
* Isomorphisms of halations carry orientations to orientations, and none that keeps the
  coorientation of the 2-halo carries the orientation of `pt₊` to that of `pt₋`; the reflection
  `(x, y) ↦ (x, -y)`, which does not keep it, exchanges the two orientations.
* Over any 2-halo of the point the two orientations are those of `pt₊` and `pt₋`: an isomorphism
  onto the halo of the two points carries them there, the one of the 2-halo to that of `pt₊`.
* A haloed manifold is that of an oriented 0-bordism exactly when its dimension is `0` and it is
  compact: it is a finite set of points, so there is none over the line, and none over the integers,
  although they have a 2-halo.
-/

noncomputable section

namespace OrientedPointChecks

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace Topology SmoothManifoldCat
  ProManifold HalationModels
open scoped ContDiff

variable {X : SmoothManifoldCat}

/-! ### The halo of an oriented 0-bordism -/

/-- The haloed manifold of an oriented 0-bordism. -/
def haloedManifold (B : OrientedZeroBordism) : ProManifold.HaloedManifold :=
  B.1.1

/-- The orientation of the halo of an oriented 0-bordism. -/
def orientation (B : OrientedZeroBordism) :
    TwoHalo.Coorientation (TwoHalo.outer (haloedManifold B).halo).hom :=
  B.2

/-- The coorientation that a 2-halo gives to its halation of dimension `2`. -/
def outerCoorientation : (t : ProManifold.TwoHalo X) → TwoHalo.Coorientation (TwoHalo.outer t).hom
  | .ofLt _ _ _ _ _ _ _ _ _ c₂ => c₂
  | .ofEq _ _ _ _ c₂ => c₂

/-- The smallest halation of a 2-halo: the one of dimension `1` over a manifold of dimension
below `2`, and the one of dimension `2` over a surface. -/
def innerHalation : ProManifold.TwoHalo X → Under (ProManifold.of X)
  | .ofLt _ _ _ i₁ _ _ _ _ _ _ => Under.mk i₁
  | .ofEq _ _ i₂ _ _ => Under.mk i₂

/-- The coorientation that a 2-halo gives to its smallest halation. -/
def innerCoorientation :
    (t : ProManifold.TwoHalo X) → TwoHalo.Coorientation (innerHalation t).hom
  | .ofLt _ _ _ _ _ _ _ _ c₁ _ => c₁
  | .ofEq _ _ _ _ c₂ => c₂

/-- The halation that carries the orientation of an oriented 0-bordism is the largest one of the
2-halo, as the tests of 2-halos name it. -/
theorem outer_eq_outer (t : ProManifold.TwoHalo X) : TwoHalo.outer t = TwoHaloChecks.outer t := by
  cases t <;> rfl

/-- The halation that carries the orientation of an oriented 0-bordism has dimension `2`. -/
theorem isHalationOfDim_outer (t : ProManifold.TwoHalo X) :
    IsHalationOfDim (TwoHalo.outer t).hom 2 := by
  rcases t with ⟨-, -, -, -, -, -, h₂, -, -, -⟩ | ⟨-, -, -, h₂, -⟩
  · exact h₂
  · exact h₂

/-- The halo of the two fixed points is the system of neighbourhoods of the origin in the plane:
topologically a disc around its centre. -/
theorem nonempty_iso_outer_positivePoint :
    Nonempty (TwoHalo.outer (haloedManifold positivePoint).halo ≅ Under.mk originPlane.toNbhd) ∧
      Nonempty
        (TwoHalo.outer (haloedManifold negativePoint).halo ≅ Under.mk originPlane.toNbhd) :=
  ⟨⟨eqToIso (congrArg Under.mk pointToPlane_spec)⟩,
    ⟨eqToIso (congrArg Under.mk pointToPlane_spec)⟩⟩

/-- In the 2-halo of the two fixed points the germ of the line at its origin is cooriented by
the vector `1`. -/
theorem innerCoorientation_positivePoint :
    innerCoorientation (haloedManifold positivePoint).halo =
        Quot.mk _ ⟨line, origin, Iso.refl _, originCoorientation 1 one_ne_zero⟩ ∧
      innerCoorientation (haloedManifold negativePoint).halo =
        Quot.mk _ ⟨line, origin, Iso.refl _, originCoorientation 1 one_ne_zero⟩ :=
  ⟨rfl, rfl⟩

/-- The germ of the line in the 2-halo of the positive point is not cooriented by the vector
`-1`. -/
theorem innerCoorientation_positivePoint_ne :
    innerCoorientation (haloedManifold positivePoint).halo ≠
      Quot.mk _ ⟨line, origin, Iso.refl _, originCoorientation (-1) (by norm_num)⟩ := fun h =>
  originCoorientation_one_ne_neg_one (TwoHaloChecks.coorientationOf_injective _ origin _ h)

/-- The inclusion of the germ of the line into the germ of the plane that the two fixed points use
is the only map of pro-manifolds induced by the `x`-axis: nothing is chosen in it. -/
theorem eq_pointToPlane_of_isInducedBy (ψ : origin.nbhd ⟶ originPlane.nbhd)
    (h : origin.IsInducedBy originPlane ψ origin.interiorNbhd xAxisGerm) : ψ = pointToPlane :=
  InteriorEmbedding.IsInducedBy.hom_ext h isInducedBy_pointToPlane

/-- The 2-halo `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)` over the point, built with a map `ψ` of the germ of the
line into the germ of the plane that is induced by the `x`-axis. -/
def originHaloOf (ψ : origin.nbhd ⟶ originPlane.nbhd)
    (hψ : origin.toNbhd ≫ ψ = originPlane.toNbhd)
    (h : origin.IsInducedBy originPlane ψ origin.interiorNbhd xAxisGerm) :
    ProManifold.TwoHalo point :=
  .ofLt (by simp) origin.nbhd originPlane.nbhd origin.toNbhd ψ isHalationOfDim_toNbhd_origin
    ⟨plane, originPlane, dim_originPlane, ⟨eqToIso (congrArg Under.mk hψ)⟩⟩
    ⟨line, plane, origin, originPlane, Iso.refl _, eqToIso (congrArg Under.mk hψ),
      origin.interiorNbhd, xAxisEmbedding, by
        rw [ProManifold.refl_inv_right_comp_eqToIso_hom_right origin.toNbhd ψ hψ,
          toHom_xAxisEmbedding]
        exact h⟩
    (Quot.mk _ ⟨line, origin, Iso.refl _, originCoorientation 1 one_ne_zero⟩)
    (Quot.mk _ ⟨plane, originPlane, eqToIso (congrArg Under.mk hψ),
      originPlaneCoorientation 1 one_ne_zero⟩)

/-- The oriented point over the 2-halo built with `ψ`, its halo oriented by the frame
`((1, 0), (0, s))`. -/
def orientedOriginOf (ψ : origin.nbhd ⟶ originPlane.nbhd)
    (hψ : origin.toNbhd ≫ ψ = originPlane.toNbhd)
    (h : origin.IsInducedBy originPlane ψ origin.interiorNbhd xAxisGerm) (s : ℝ) (hs : s ≠ 0) :
    OrientedZeroBordism :=
  ⟨⟨⟨point, originHaloOf ψ hψ h⟩, by simp, inferInstance⟩,
    Quot.mk _ ⟨plane, originPlane, eqToIso (congrArg Under.mk hψ),
      originPlaneCoorientation s hs⟩⟩

/-- Nothing is chosen in the two fixed points. The inclusion of the germ of the line into the
germ of the plane in their 2-halo is taken from an existence statement, but it is the only map of
pro-manifolds induced by the `x`-axis: built with any such map, the two points are the same. -/
theorem positivePoint_eq_orientedOriginOf (ψ : origin.nbhd ⟶ originPlane.nbhd)
    (hψ : origin.toNbhd ≫ ψ = originPlane.toNbhd)
    (h : origin.IsInducedBy originPlane ψ origin.interiorNbhd xAxisGerm) :
    ψ = pointToPlane ∧ positivePoint = orientedOriginOf ψ hψ h 1 one_ne_zero ∧
      negativePoint = orientedOriginOf ψ hψ h (-1) (by norm_num) := by
  obtain rfl := eq_pointToPlane_of_isInducedBy ψ h
  exact ⟨rfl, rfl, rfl⟩

/-! ### Two orientations over a point -/

section Card

variable {Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

/-- Over a `0`-manifold the normal space of an embedding at a point is the whole tangent space of
the ambient manifold there: the projection onto the normal space is a bijection. So a
coorientation of the halation of dimension `2` of a haloed `0`-manifold orients the tangent planes
of the halo at the points of the manifold. -/
theorem bijective_mk_normalSpace (h : finrank ℝ X.E = 0) (x : X.M) :
    Function.Bijective
      (Submodule.Quotient.mk : TangentSpace Y.I (e.toFun x) → e.normalSpace x) := by
  have hE : Subsingleton X.E := Module.finrank_zero_iff.1 h
  have : Subsingleton (TangentSpace X.I x) := hE
  refine ⟨fun v w hvw => ?_, Submodule.Quotient.mk_surjective _⟩
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 hvw
  rw [Subsingleton.elim u 0, map_zero] at hu
  exact sub_eq_zero.1 hu.symm

/-- A space whose dimension is the number of vectors of a frame has exactly two orientations. -/
theorem natCard_orientation_eq_two {N : Type*} [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ N] {n : ℕ} (h : finrank ℝ N = n) :
    Nat.card (Orientation ℝ N (Fin n)) = 2 := by
  let b : Basis (Fin n) ℝ N := finBasisOfFinrankEq ℝ N h
  refine Nat.card_eq_two_iff.2 ⟨b.orientation, -b.orientation, Module.Ray.ne_neg_self _, ?_⟩
  refine Set.eq_univ_of_forall fun o => ?_
  rcases o.eq_or_eq_neg b.orientation (by rw [Fintype.card_fin, h]) with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

/-- Over a one-point manifold a coorientation of an embedding is determined by the orientation of
the normal space at the point. -/
theorem coorientation_injective_of_unique [Unique X.M] :
    Function.Injective fun c : e.Coorientation => c.orientation default := by
  intro c c' h
  refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
  obtain rfl : x = default := Subsingleton.elim _ _
  exact h

/-- Over a one-point manifold every orientation of the normal space at the point is that of a
coorientation of the embedding: a constant frame is continuous. -/
theorem coorientation_surjective_of_unique [Unique X.M] (hcodim : 0 < e.codim) :
    Function.Surjective fun c : e.Coorientation => c.orientation default := by
  intro o
  have : FiniteDimensional ℝ (TangentSpace Y.I (e.toFun default)) :=
    inferInstanceAs (FiniteDimensional ℝ Y.E)
  have : Nonempty (Fin e.codim) := ⟨⟨0, hcodim⟩⟩
  let b : Basis (Fin e.codim) ℝ (e.normalSpace default) :=
    (finBasisOfFinrankEq ℝ (e.normalSpace default)
      (HalationChecks.finrank_normalSpace e default)).adjustToOrientation o
  have hb : b.orientation = o := Basis.orientation_adjustToOrientation _ _
  choose w hw using fun k => Submodule.Quotient.mk_surjective _ (b k)
  refine ⟨⟨fun x => (Subsingleton.elim default x : default = x) ▸ o, fun x₀ => ?_⟩, rfl⟩
  refine ⟨Set.univ, Filter.univ_mem,
    fun k x => ⟨e.toFun x, (w k : TangentSpace Y.I (e.toFun x))⟩,
    fun _ => continuous_of_discreteTopology, fun _ _ => rfl, fun x _ => ?_⟩
  obtain rfl : x = default := Subsingleton.elim _ _
  exact ⟨b, fun k => (hw k).symm, hb⟩

/-- Over a one-point manifold an embedding of positive codimension has exactly two
coorientations. -/
theorem natCard_coorientation_of_unique [Unique X.M] (hcodim : 0 < e.codim) :
    Nat.card e.Coorientation = 2 := by
  have : FiniteDimensional ℝ (TangentSpace Y.I (e.toFun default)) :=
    inferInstanceAs (FiniteDimensional ℝ Y.E)
  rw [Nat.card_congr (Equiv.ofBijective _
    ⟨coorientation_injective_of_unique e, coorientation_surjective_of_unique e hcodim⟩)]
  exact natCard_orientation_eq_two (HalationChecks.finrank_normalSpace e default)

end Card

/-- A disc has exactly two orientations: over a one-point manifold the 2-dimensional halo of
every 2-halo has exactly two orientations. So every haloed point is the haloed `0`-manifold of
exactly two oriented 0-bordisms. -/
theorem natCard_coorientation_outer_eq_two [Unique X.M] (h : finrank ℝ X.E = 0)
    (t : ProManifold.TwoHalo X) : Nat.card (TwoHalo.Coorientation (TwoHalo.outer t).hom) = 2 := by
  obtain ⟨Y, e, hdim, ⟨φ⟩⟩ := isHalationOfDim_outer t
  have hcodim : 0 < e.codim := by
    unfold InteriorEmbedding.codim
    omega
  rw [← Nat.card_congr (Equiv.ofBijective _
    (TwoHaloChecks.coorientationOf_bijective (TwoHalo.outer t).hom e φ))]
  exact natCard_coorientation_of_unique e hcodim

/-! ### The two fixed points -/

section Points

/-- The point is a one-point manifold. -/
@[instance_reducible]
def uniquePoint : Unique point.M :=
  ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩

/-- The two fixed points lie over one point. -/
theorem nonempty_unique_positivePoint :
    Nonempty (Unique (haloedManifold positivePoint).X.M) ∧
      Nonempty (Unique (haloedManifold negativePoint).X.M) :=
  ⟨⟨uniquePoint⟩, ⟨uniquePoint⟩⟩

/-- The two fixed points have the same haloed point: they differ in the orientation only. -/
theorem haloedManifold_positivePoint :
    haloedManifold positivePoint = haloedManifold negativePoint :=
  show (⟨point, originHalo⟩ : ProManifold.HaloedManifold) = ⟨point, originHalo⟩ from rfl

/-- A disc has exactly two orientations: so has the halo of the positive point. -/
theorem natCard_orientation_positivePoint :
    Nat.card (TwoHalo.Coorientation (TwoHalo.outer (haloedManifold positivePoint).halo).hom) = 2 :=
  @natCard_coorientation_outer_eq_two point uniquePoint (by simp) originHalo

/-- The frames `((1, 0), (0, 1))` and `((1, 0), (0, -1))` orient the germ of the plane at its
origin differently. -/
theorem originOrientation_one_ne_neg_one :
    originOrientation 1 one_ne_zero ≠ originOrientation (-1) (by norm_num) := fun h =>
  originPlaneCoorientation_one_ne_neg_one
    (TwoHaloChecks.coorientationOf_injective _ originPlane _ h)

/-- The positive and the negative point are different. -/
theorem positivePoint_ne_negativePoint : positivePoint ≠ negativePoint := fun h =>
  originOrientation_one_ne_neg_one (eq_of_heq (Sigma.ext_iff.1 h).2)

/-- The halo of the positive point is oriented as its 2-halo coorients it. -/
theorem orientation_positivePoint :
    orientation positivePoint = outerCoorientation (haloedManifold positivePoint).halo :=
  rfl

/-- The halo of the negative point is not oriented as its 2-halo coorients it. -/
theorem orientation_negativePoint_ne :
    orientation negativePoint ≠ outerCoorientation (haloedManifold negativePoint).halo := fun h =>
  originOrientation_one_ne_neg_one h.symm

/-- The halo of the two fixed points has no third orientation. -/
theorem eq_originOrientation_or (o : TwoHalo.Coorientation (TwoHalo.outer originHalo).hom) :
    o = originOrientation 1 one_ne_zero ∨ o = originOrientation (-1) (by norm_num) := by
  let := uniquePoint
  obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1
    (natCard_coorientation_outer_eq_two (X := point) (by simp) originHalo)
  have h₁ : originOrientation 1 one_ne_zero ∈ ({x, y} : Set _) := hxy ▸ Set.mem_univ _
  have h₂ : originOrientation (-1) (by norm_num) ∈ ({x, y} : Set _) := hxy ▸ Set.mem_univ _
  have h₃ : o ∈ ({x, y} : Set _) := hxy ▸ Set.mem_univ _
  have hne := originOrientation_one_ne_neg_one
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    simp_all

/-- An oriented 0-bordism on the haloed point of the two fixed points is one of them: over that
haloed point there are the positive point, the negative point and nothing else. -/
theorem eq_positivePoint_or_eq_negativePoint (B : OrientedZeroBordism)
    (h : haloedManifold B = haloedManifold positivePoint) :
    B = positivePoint ∨ B = negativePoint := by
  obtain ⟨⟨M, hM⟩, o⟩ := B
  obtain rfl : M = haloedManifold positivePoint := h
  rcases eq_originOrientation_or o with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A haloed manifold is the haloed manifold of an oriented 0-bordism exactly when its dimension
is `0` and it is compact: the coorientation of its 2-halo is then one orientation of its halo. -/
theorem exists_haloedManifold_eq_iff (M : ProManifold.HaloedManifold) :
    (∃ B : OrientedZeroBordism, haloedManifold B = M) ↔
      finrank ℝ M.X.E = 0 ∧ CompactSpace M.X.M :=
  ⟨fun ⟨B, hB⟩ => hB ▸ B.1.2, fun h => ⟨⟨⟨M, h⟩, outerCoorientation M.halo⟩, rfl⟩⟩

/-- Every oriented 0-bordism has a manifold of the dimension of the positive point, which is
`0`. -/
theorem finrank_eq_finrank_positivePoint (B : OrientedZeroBordism) :
    finrank ℝ (haloedManifold B).X.E = finrank ℝ (haloedManifold positivePoint).X.E ∧
      finrank ℝ (haloedManifold positivePoint).X.E = 0 :=
  ⟨B.1.2.1.trans positivePoint.1.2.1.symm, positivePoint.1.2.1⟩

/-- No oriented 0-bordism lies over the line: its manifold has dimension `0`. -/
theorem haloedManifold_X_ne_line (B : OrientedZeroBordism) : (haloedManifold B).X ≠ line :=
    fun h => by
  have h₀ : finrank ℝ (haloedManifold B).X.E = 0 := B.1.2.1
  rw [h] at h₀
  simp at h₀

end Points

/-! ### Isomorphisms of halations and orientations -/

section Iso

/-- An isomorphism of inclusions of pro-manifolds under `X` carries the coorientations of the
first to those of the second: a cooriented presentation of the first, read through the
isomorphism, is a cooriented presentation of the second. -/
def mapCoorientation {A B : Under (ProManifold.of X)} (χ : A ≅ B) :
    TwoHalo.Coorientation A.hom → TwoHalo.Coorientation B.hom :=
  Quot.map (fun p => ⟨p.1, p.2.1, χ.symm ≪≫ p.2.2.1, p.2.2.2⟩) (by
    rintro ⟨Y, e, φ, c⟩ ⟨Y', e', φ', c'⟩ ⟨U, g, hI, hC⟩
    refine ⟨U, g, ?_, hC⟩
    have hχ : χ.hom.right ≫ χ.inv.right = 𝟙 A.right := congrArg CommaMorphism.right χ.hom_inv_id
    have h : (χ.symm ≪≫ φ).inv.right ≫ (χ.symm ≪≫ φ').hom.right =
        φ.inv.right ≫ φ'.hom.right := by
      change (φ.inv.right ≫ χ.hom.right) ≫ χ.inv.right ≫ φ'.hom.right = _
      rw [Category.assoc, ← Category.assoc χ.hom.right, hχ, Category.id_comp]
    change e.IsInducedBy e' ((χ.symm ≪≫ φ).inv.right ≫ (χ.symm ≪≫ φ').hom.right) U g
    rw [h]
    exact hI)

/-- The identity carries every coorientation to itself. -/
theorem mapCoorientation_refl {A : Under (ProManifold.of X)} (γ : TwoHalo.Coorientation A.hom) :
    mapCoorientation (Iso.refl A) γ = γ := by
  obtain ⟨⟨Y, e, φ, c⟩, rfl⟩ := Quot.exists_rep γ
  have h : (Iso.refl A).symm ≪≫ φ = φ := Iso.ext (Category.id_comp _)
  exact congrArg (fun ψ => (Quot.mk _ ⟨Y, e, ψ, c⟩ : TwoHalo.Coorientation A.hom)) h

/-- Carrying coorientations along isomorphisms is compatible with composition. -/
theorem mapCoorientation_trans {A B C : Under (ProManifold.of X)} (χ : A ≅ B) (χ' : B ≅ C)
    (γ : TwoHalo.Coorientation A.hom) :
    mapCoorientation (χ ≪≫ χ') γ = mapCoorientation χ' (mapCoorientation χ γ) := by
  obtain ⟨⟨Y, e, φ, c⟩, rfl⟩ := Quot.exists_rep γ
  have h : (χ ≪≫ χ').symm ≪≫ φ = χ'.symm ≪≫ χ.symm ≪≫ φ := Iso.ext (Category.assoc _ _ _)
  exact congrArg (fun ψ => (Quot.mk _ ⟨Y, e, ψ, c⟩ : TwoHalo.Coorientation C.hom)) h

/-- An isomorphism of halations gives a bijection between their coorientations. -/
theorem mapCoorientation_bijective {A B : Under (ProManifold.of X)} (χ : A ≅ B) :
    Function.Bijective (mapCoorientation χ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mapCoorientation χ.symm, fun γ => ?_, fun γ => ?_⟩
  · rw [← mapCoorientation_trans, Iso.self_symm_id, mapCoorientation_refl]
  · rw [← mapCoorientation_trans, Iso.symm_self_id, mapCoorientation_refl]

/-- The positive and the negative point are not isomorphic: an isomorphism of the halo of the
haloed point that keeps the coorientation of the 2-halo, as an isomorphism of haloed manifolds
does, does not carry the orientation of the positive point to that of the negative point. -/
theorem mapCoorientation_orientation_positivePoint_ne
    (χ : TwoHalo.outer originHalo ≅ TwoHalo.outer originHalo)
    (hχ : mapCoorientation χ (outerCoorientation originHalo) = outerCoorientation originHalo) :
    mapCoorientation χ (orientation positivePoint) ≠ orientation negativePoint := fun h =>
  orientation_negativePoint_ne (h.symm.trans hχ)

end Iso

/-! ### The reflection exchanges the two points -/

section Reflection

/-- The reflection `(x, y) ↦ (x, -y)` of the plane, as a smooth map from the largest
neighbourhood of the origin to the plane. -/
def reflectionAtOrigin : plane.ofOpens originPlane.interiorNbhd.1 ⟶ plane :=
  plane.inclusion originPlane.interiorNbhd.1 ≫ HalationChecks.reflection

/-- The derivative at the origin of the reflection is the reflection. -/
theorem mfderiv_reflectionAtOrigin (x : point.M) (w : ℝ × ℝ) :
    (mfderiv plane.I plane.I reflectionAtOrigin.1
      ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ) w =
      (w.1, -w.2) := by
  let q : (originPlane.interiorNbhd.1 : Opens (ℝ × ℝ)) :=
    ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hval : MDifferentiableAt plane.I plane.I
      (Subtype.val : (originPlane.interiorNbhd.1 : Opens (ℝ × ℝ)) → ℝ × ℝ) q :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hrefl : MDifferentiableAt plane.I plane.I HalationChecks.reflection.1 q.1 :=
    (HalationChecks.reflection.2 q.1).mdifferentiableAt (by simp)
  have hL : mfderiv plane.I plane.I HalationChecks.reflection.1 q.1 = L := by
    rw [mfderiv_eq_fderiv]
    exact (show HasFDerivAt HalationChecks.reflection.1 L q.1 from L.hasFDerivAt).fderiv
  have h := mfderiv_comp q hrefl hval
  rw [Manifold.mfderiv_opens_subtype_val, hL] at h
  exact (DFunLike.congr_fun h w).trans rfl

/-- The reflection fixes the origin and carries the orientation of the plane there by the frame
`((1, 0), (0, 1))` to the one by the frame `((1, 0), (0, -1))`. -/
theorem carriesCoorientation_reflectionAtOrigin :
    originPlane.CarriesCoorientation originPlane originPlane.interiorNbhd reflectionAtOrigin
      (originPlaneCoorientation 1 one_ne_zero) (originPlaneCoorientation (-1) (by norm_num)) := by
  let := uniquePoint
  have hg : ∀ x, reflectionAtOrigin.1
      ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩ = originPlane.toFun x :=
    fun x => Prod.ext rfl neg_zero
  have hinv : ∀ x, (mfderiv plane.I plane.I reflectionAtOrigin.1
      ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp
      (mfderiv plane.I plane.I reflectionAtOrigin.1
        ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun x => ContinuousLinearMap.ext fun w =>
    ((congrArg (mfderiv plane.I plane.I reflectionAtOrigin.1
        ⟨originPlane.toFun x, originPlane.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (mfderiv_reflectionAtOrigin x w)).trans (mfderiv_reflectionAtOrigin x (w.1, -w.2))).trans
        (Prod.ext rfl (neg_neg w.2))
  have h0 : ∀ (s : ℝ) (k : Fin originPlane.codim), (k : ℕ) = 0 →
      originPlaneNormal s k default = ((1, 0) : ℝ × ℝ) := fun s k hk => if_pos hk
  have h1 : ∀ (s : ℝ) (k : Fin originPlane.codim), ¬ (k : ℕ) = 0 →
      originPlaneNormal s k default = ((0, s) : ℝ × ℝ) := fun s k hk => if_neg hk
  obtain ⟨c', hc'⟩ := InteriorEmbedding.exists_carriesCoorientation (e := originPlane)
    (e' := originPlane) (U := originPlane.interiorNbhd) (g := reflectionAtOrigin) hg
    (U' := originPlane.interiorNbhd) (g' := reflectionAtOrigin) hinv hinv
    (originPlaneCoorientation 1 one_ne_zero)
  have hrel : ∀ i j : Fin originPlane.codim, i.val = j.val →
      ∃ v : TangentSpace plane.I (originPlane.toFun default),
        originPlaneBasis 1 one_ne_zero default i = Submodule.Quotient.mk v ∧
          originPlaneBasis (-1) (by norm_num) default j = Submodule.Quotient.mk
            (mfderiv plane.I plane.I reflectionAtOrigin.1
              ⟨originPlane.toFun default, originPlane.interiorNbhd.2.1 ⟨default, rfl⟩⟩ v) := by
    intro i j hij
    refine ⟨originPlaneNormal 1 i default, originPlaneBasis_apply _ _ _ _, ?_⟩
    rw [originPlaneBasis_apply]
    refine congrArg Submodule.Quotient.mk ?_
    refine ((mfderiv_reflectionAtOrigin default (originPlaneNormal 1 i default)).trans ?_).symm
    by_cases hi : (i : ℕ) = 0
    · exact (congrArg (fun w : ℝ × ℝ => (w.1, -w.2)) (h0 1 i hi)).trans
        ((show (((1 : ℝ), (0 : ℝ)).1, -((1 : ℝ), (0 : ℝ)).2) = ((1, 0) : ℝ × ℝ) from
          Prod.ext rfl neg_zero).trans (h0 (-1) j (hij ▸ hi)).symm)
    · exact (congrArg (fun w : ℝ × ℝ => (w.1, -w.2)) (h1 1 i hi)).trans
        (h1 (-1) j (hij ▸ hi)).symm
  have h := (hc' default (originPlaneBasis 1 one_ne_zero default)
    (originPlaneBasis (-1) (by norm_num) default) hrel).1 rfl
  obtain rfl : c' = originPlaneCoorientation (-1) (by norm_num) :=
    coorientation_injective_of_unique originPlane h.symm
  exact hc'

/-- The reflection induces an isomorphism of the halation of the origin in the plane with
itself. -/
theorem exists_iso_isInducedBy_reflectionAtOrigin :
    ∃ θ : Under.mk originPlane.toNbhd ≅ Under.mk originPlane.toNbhd,
      originPlane.IsInducedBy originPlane θ.hom.right originPlane.interiorNbhd
        reflectionAtOrigin := by
  obtain ⟨φ, hφ, hφg⟩ := InteriorEmbedding.exists_hom_isInducedBy originPlane originPlane
    originPlane.interiorNbhd reflectionAtOrigin fun x => Prod.ext rfl neg_zero
  have hid : φ ≫ φ = 𝟙 originPlane.nbhd := by
    obtain ⟨W, hWU, k, hk, hcomp⟩ := hφg.comp hφg
    refine InteriorEmbedding.IsInducedBy.hom_ext (hcomp.trans ?_)
      InteriorEmbedding.isInducedBy_id
    refine (originPlane.germ_eq_germ_iff _ _).2 ⟨W, 𝟙 W, homOfLE W.2.2,
      Subtype.ext (funext fun q => ?_)⟩
    have h1 : ((k.1 q : (originPlane.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ) =
        (q.1.1, -q.1.2) := hk q
    have h2 : ((k.1 q : (originPlane.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).1 = q.1.1 := by
      rw [h1]
    have h3 : -((k.1 q : (originPlane.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).2 = q.1.2 := by
      rw [h1]
      exact neg_neg _
    exact Prod.ext h2 h3
  exact ⟨Under.isoMk ⟨φ, φ, hid, hid⟩ hφ, hφg⟩

/-- The coorientation of the 2-halo is what tells the two points apart: the reflection
`(x, y) ↦ (x, -y)` induces an isomorphism of the halo of their haloed point with itself that
carries the orientation of the positive point to that of the negative point. -/
theorem exists_iso_mapCoorientation_orientation_positivePoint :
    ∃ χ : TwoHalo.outer originHalo ≅ TwoHalo.outer originHalo,
      mapCoorientation χ (orientation positivePoint) = orientation negativePoint := by
  obtain ⟨θ, hθ⟩ := exists_iso_isInducedBy_reflectionAtOrigin
  let φ₀ : TwoHalo.outer originHalo ≅ Under.mk originPlane.toNbhd :=
    eqToIso (congrArg Under.mk pointToPlane_spec)
  refine ⟨φ₀ ≪≫ θ ≪≫ φ₀.symm, ?_⟩
  have h : ((φ₀ ≪≫ θ ≪≫ φ₀.symm).symm ≪≫ φ₀).inv.right ≫ φ₀.hom.right = θ.hom.right :=
    congrArg CommaMorphism.right
      (show ((φ₀ ≪≫ θ ≪≫ φ₀.symm).symm ≪≫ φ₀).inv ≫ φ₀.hom = θ.hom by simp)
  refine (TwoHaloChecks.coorientationOf_eq_iff _ originPlane _ _ originPlane φ₀ _).2
    ⟨originPlane.interiorNbhd, reflectionAtOrigin, ?_, carriesCoorientation_reflectionAtOrigin⟩
  change originPlane.IsInducedBy originPlane
    (((φ₀ ≪≫ θ ≪≫ φ₀.symm).symm ≪≫ φ₀).inv.right ≫ φ₀.hom.right) _ _
  rw [h]
  exact hθ

end Reflection

/-! ### Every halo of the point -/

section Classification

/-- A chart at the centre turns every surface halo of the point into the germ of the plane at its
origin. -/
theorem exists_iso_originPlane {Y : SmoothManifoldCat} (e : point.InteriorEmbedding Y)
    (hdim : e.dim = 2) : Nonempty (Under.mk e.toNbhd ≅ Under.mk originPlane.toNbhd) := by
  let L : Y.E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [show finrank ℝ Y.E = 2 from hdim]; simp)
  let y : Y.M := e.toFun 0
  let ψ := extChartAt Y.I y
  have hyI : Y.I.IsInteriorPoint y := e.range_subset_interior ⟨0, rfl⟩
  have hyT : ψ y ∈ interior ψ.target := ModelWithCorners.isInteriorPoint_iff.1 hyI
  let U : e.NbhdIndex :=
    ⟨⟨(ψ.source ∩ ψ ⁻¹' interior ψ.target) ∩ Y.I.interior Y.M,
      ((continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
        isOpen_interior).inter (Y.I.isOpen_interior (n := ∞) (by simp))⟩,
    fun _ ⟨x, hx⟩ => by
      obtain rfl : x = 0 := Subsingleton.elim _ _
      exact hx ▸ ⟨⟨mem_extChartAt_source y, hyT⟩, hyI⟩,
    fun _ hq => hq.2⟩
  let V : originPlane.NbhdIndex :=
    ⟨⟨(fun p : ℝ × ℝ => ψ y + L.symm p) ⁻¹' interior ψ.target,
      isOpen_interior.preimage (continuous_const.add L.symm.continuous)⟩,
    fun p ⟨_, hp⟩ => by
      obtain rfl : p = (0, 0) := hp.symm
      show ψ y + L.symm (0, 0) ∈ interior ψ.target
      simpa [Prod.mk_zero_zero] using hyT,
    by simp [ModelWithCorners.interior_eq_univ]⟩
  let := (Y.ofOpens U.1).chartedSpace
  have := (Y.ofOpens U.1).isManifold
  let := (plane.ofOpens V.1).chartedSpace
  have := (plane.ofOpens V.1).isManifold
  let g : Y.ofOpens U.1 ⟶ plane :=
    ⟨fun q => L (ψ q.1 - ψ y), by
      have h : ContMDiffOn Y.I 𝓘(ℝ, Y.E) ∞ ψ (chartAt Y.H y).source := contMDiffOn_extChartAt
      have h' : ContMDiff Y.I 𝓘(ℝ, Y.E) ∞ fun q : U.1 => ψ q.1 :=
        h.comp_contMDiff contMDiff_subtype_val fun q => extChartAt_source (I := Y.I) y ▸ q.2.1.1
      exact ((L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff).comp h'⟩
  let g' : plane.ofOpens V.1 ⟶ Y :=
    ⟨fun p => ψ.symm (ψ y + L.symm p.1), by
      exact (contMDiffOn_extChartAt_symm y).comp_contMDiff
        (((contDiff_const.add L.symm.contDiff).contMDiff).comp contMDiff_subtype_val)
        fun p => interior_subset p.2⟩
  have hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = originPlane.toFun x := fun x => by
    obtain rfl : x = 0 := Subsingleton.elim _ _
    exact (congrArg L (sub_self (ψ y))).trans (map_zero L)
  have hg' : ∀ x, g'.1 ⟨originPlane.toFun x, V.2.1 ⟨x, rfl⟩⟩ = e.toFun x := fun x => by
    obtain rfl : x = 0 := Subsingleton.elim _ _
    show ψ.symm (ψ y + L.symm (0, 0)) = y
    simp [Prod.mk_zero_zero, ψ]
  obtain ⟨φ, hφ, hφg⟩ := InteriorEmbedding.exists_hom_isInducedBy e originPlane U g hg
  obtain ⟨φ', hφ', hφg'⟩ := InteriorEmbedding.exists_hom_isInducedBy originPlane e V g' hg'
  have h₁ : φ ≫ φ' = 𝟙 e.nbhd := by
    obtain ⟨W, hWU, k, hk, hcomp⟩ := hφg.comp hφg'
    refine InteriorEmbedding.IsInducedBy.hom_ext (hcomp.trans ?_)
      InteriorEmbedding.isInducedBy_id
    refine (e.germ_eq_germ_iff _ _).2 ⟨W, 𝟙 W, homOfLE W.2.2, Subtype.ext (funext fun q => ?_)⟩
    have h1 : ((k.1 q : V.1) : ℝ × ℝ) = L (ψ q.1 - ψ y) := hk q
    show ψ.symm (ψ y + L.symm ((k.1 q : V.1) : ℝ × ℝ)) = q.1
    rw [h1, L.symm_apply_apply, add_sub_cancel]
    exact ψ.left_inv (hWU q.2).1.1
  have h₂ : φ' ≫ φ = 𝟙 originPlane.nbhd := by
    obtain ⟨W, hWV, k, hk, hcomp⟩ := hφg'.comp hφg
    refine InteriorEmbedding.IsInducedBy.hom_ext (hcomp.trans ?_)
      InteriorEmbedding.isInducedBy_id
    refine (originPlane.germ_eq_germ_iff _ _).2
      ⟨W, 𝟙 W, homOfLE W.2.2, Subtype.ext (funext fun p => ?_)⟩
    have h1 : ((k.1 p : U.1) : Y.M) = ψ.symm (ψ y + L.symm p.1) := hk p
    show L (ψ ((k.1 p : U.1) : Y.M) - ψ y) = p.1
    rw [h1, ψ.right_inv (interior_subset (hWV p.2)), add_sub_cancel_left, L.apply_symm_apply]
  exact ⟨Under.isoMk ⟨φ, φ', h₁, h₂⟩ hφ⟩

/-- Over every 2-halo of the point there are, up to isomorphism of the halo, the orientations of
the positive and of the negative point and no other: some isomorphism onto the halo of the two
fixed points carries the coorientation of the 2-halo to theirs, and then it carries an
orientation to that of `pt₊` when it agrees with the coorientation and to that of `pt₋` when it
does not. -/
theorem exists_iso_outer_positivePoint (t : ProManifold.TwoHalo point) :
    ∃ χ : TwoHalo.outer t ≅ TwoHalo.outer originHalo,
      mapCoorientation χ (outerCoorientation t) = outerCoorientation originHalo ∧
      ∀ o, (mapCoorientation χ o = orientation positivePoint ↔ o = outerCoorientation t) ∧
        (mapCoorientation χ o = orientation negativePoint ↔ o ≠ outerCoorientation t) := by
  obtain ⟨Y, e, hdim, ⟨φ⟩⟩ := isHalationOfDim_outer t
  obtain ⟨θ⟩ := exists_iso_originPlane e hdim
  let χ₀ : TwoHalo.outer t ≅ TwoHalo.outer originHalo :=
    φ ≪≫ θ ≪≫ (eqToIso (congrArg Under.mk pointToPlane_spec)).symm
  obtain ⟨χ, hχ⟩ : ∃ χ : TwoHalo.outer t ≅ TwoHalo.outer originHalo,
      mapCoorientation χ (outerCoorientation t) = outerCoorientation originHalo := by
    rcases eq_originOrientation_or (mapCoorientation χ₀ (outerCoorientation t)) with h | h
    · exact ⟨χ₀, h⟩
    · obtain ⟨ρ, hρ⟩ := exists_iso_mapCoorientation_orientation_positivePoint
      refine ⟨χ₀ ≪≫ ρ, (mapCoorientation_trans χ₀ ρ _).trans ?_⟩
      rw [h]
      rcases eq_originOrientation_or (mapCoorientation ρ (originOrientation (-1) (by norm_num)))
        with h' | h'
      · exact h'
      · exact absurd ((mapCoorientation_bijective ρ).1 (hρ.trans h'.symm))
          originOrientation_one_ne_neg_one
  refine ⟨χ, hχ, fun o => ⟨⟨fun h => (mapCoorientation_bijective χ).1 (h.trans hχ.symm),
    fun h => h ▸ hχ⟩, ⟨fun h ho => orientation_negativePoint_ne ((ho ▸ h).symm.trans hχ),
    fun ho => ?_⟩⟩⟩
  rcases eq_originOrientation_or (mapCoorientation χ o) with h | h
  · exact absurd ((mapCoorientation_bijective χ).1 (h.trans hχ.symm)) ho
  · exact h

end Classification

end OrientedPointChecks

/-! ### Finitely many points -/

namespace ComplementaryLemmas.OrientedZeroBordism

open Module ProManifold IntegerPoints

/-- An oriented 0-bordism has finitely many points: its manifold is compact and discrete. -/
theorem finite (B : OrientedZeroBordism) : Finite B.1.1.X.M := by
  have := B.1.2.2
  have hE : Subsingleton B.1.1.X.E := Module.finrank_zero_iff.1 B.1.2.1
  have : Subsingleton B.1.1.X.H := B.1.1.X.I.injective.subsingleton
  have : DiscreteTopology B.1.1.X.M := ChartedSpace.discreteTopology B.1.1.X.H B.1.1.X.M
  exact finite_of_compact_of_discrete

/-- A discrete set of haloed points need not be an oriented 0-bordism: the integers have a 2-halo,
and with none of them are they the haloed manifold of one. -/
theorem exists_haloedManifold_integers :
    (∃ M : HaloedManifold, M.X = integers) ∧
      ∀ B : OrientedZeroBordism, B.1.1.X ≠ integers :=
  ⟨exists_twoHalo.elim fun t => ⟨⟨integers, t⟩, rfl⟩, fun B h =>
    not_finite_iff_infinite.2 (inferInstance : Infinite integers.M) (h ▸ finite B)⟩

end ComplementaryLemmas.OrientedZeroBordism


end
