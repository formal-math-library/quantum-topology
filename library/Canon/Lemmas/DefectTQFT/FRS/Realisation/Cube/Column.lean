/-
Charts of a surface over the rectangle of a column, and networks that show planar drawings there.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Column charts

A column chart embeds a neighbourhood of the rectangle `[0, 1] × [-1, 2]` of the plane `(y, t)`
positively in the interior of the world sheet.  A network shows a planar drawing in it when over
this rectangle it is planar, its coupons are inside the open unit square or off the rectangle, and
its points there are in the unit square, apart from straight lines going up from given places on
the top edge.

## Main definitions

* `DefectTQFT.FRS.columnRect`: the rectangle.
* `DefectTQFT.FRS.ColumnChart X`: column charts.
* `DefectTQFT.FRS.IsColumnPart Γ N a`: networks with a planar drawing in the chart.
* `DefectTQFT.FRS.IsUprightIn Γ N`: the coupons in the chart are upright rectangles.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The rectangle over which a column stands, in the coordinates `(y, t)`. -/
def columnRect : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 2

/-- The rectangle is compact. -/
theorem isCompact_columnRect : IsCompact columnRect :=
  isCompact_Icc.prod isCompact_Icc

/-- The unit square lies in the rectangle. -/
theorem unitSquare_subset_columnRect : unitSquare ⊆ columnRect :=
  prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))

/-- The open square lies in the rectangle. -/
theorem openSquare_subset_columnRect : openSquare ⊆ columnRect :=
  (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans unitSquare_subset_columnRect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- A positive embedding of a neighbourhood of the rectangle in the interior of the world sheet. -/
structure ColumnChart (X : WorldSheet k A) where
  /-- The embedding. -/
  toFun : ℝ × ℝ → X.carrier
  /-- Its domain. -/
  dom : Set (ℝ × ℝ)
  isOpen_dom : IsOpen dom
  rect_subset : columnRect ⊆ dom
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun dom
  injOn : InjOn toFun dom
  mapsTo_interior : MapsTo toFun dom ((𝓡∂ 2).interior X.carrier)
  positive : ∀ q ∈ dom, IsPositivePair X.orientation (toFun q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun q (0, 1))

namespace ColumnChart

variable (Γ : ColumnChart X)

instance : CoeFun (ColumnChart X) fun _ => ℝ × ℝ → X.carrier :=
  ⟨ColumnChart.toFun⟩

/-- The differential, in the preferred chart at the image. -/
def diff (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ q

omit [RightRigidCategory C] in
/-- The embedding is differentiable. -/
theorem mdifferentiableAt {q : ℝ × ℝ} (hq : q ∈ Γ.dom) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ q :=
  (Γ.contMDiffOn.contMDiffAt (Γ.isOpen_dom.mem_nhds hq)).mdifferentiableAt (by simp)

omit [RightRigidCategory C] in
/-- The differential is bijective. -/
theorem bijective_diff {q : ℝ × ℝ} (hq : q ∈ Γ.dom) : Bijective (Γ.diff q) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (Γ q)
  have h := (hσ _ _).1 (Γ.positive q hq)
  set U : EuclideanSpace ℝ (Fin 2) := Γ.diff q (1, 0) with hU
  set V : EuclideanSpace ℝ (Fin 2) := Γ.diff q (0, 1) with hV
  have h' : area U V ≠ 0 := fun e => (lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq h (by
    show σ * area U V = 0
    rw [e, mul_zero]))
  have hinj : Injective (Γ.diff q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by simp
    rw [e, map_add, map_smul, map_smul, ← hU, ← hV] at hv
    have c0 : v.1 * U 0 + v.2 * V 0 = 0 := by simpa using congrArg (fun w => w 0) hv
    have c1 : v.1 * U 1 + v.2 * V 1 = 0 := by simpa using congrArg (fun w => w 1) hv
    have e1 : v.1 * area U V = 0 := by
      simp only [area]; linear_combination V 1 * c0 - V 0 * c1
    have e2 : v.2 * area U V = 0 := by
      simp only [area]; linear_combination U 0 * c1 - U 1 * c0
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right h') ((mul_eq_zero.1 e2).resolve_right h')
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (Γ.diff q).toLinearMap) ?_).1 hinj⟩
  simp

omit [RightRigidCategory C] in
/-- The domain has no boundary points. -/
theorem dom_subset_interior : Γ.dom ⊆ 𝓘(ℝ, ℝ × ℝ).interior (ℝ × ℝ) := fun _ _ =>
  BoundarylessManifold.isInteriorPoint

omit [RightRigidCategory C] in
/-- Images of open sets of the domain are open. -/
theorem isOpen_image {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOd : O ⊆ Γ.dom) : IsOpen (Γ '' O) :=
  (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv hO
    (hOd.trans Γ.dom_subset_interior) (Γ.contMDiffOn.mono hOd)
    fun _ hx => Γ.bijective_diff (hOd hx)).1

omit [RightRigidCategory C] in
/-- The image of the rectangle is compact. -/
theorem isCompact_image_rect : IsCompact (Γ '' columnRect) :=
  isCompact_columnRect.image_of_continuousOn (Γ.contMDiffOn.continuousOn.mono Γ.rect_subset)

/-- The coordinates of a point of the image. -/
def inv (x : X.carrier) : ℝ × ℝ :=
  invFunOn Γ Γ.dom x

omit [RightRigidCategory C] in
/-- The coordinates of an image point. -/
theorem inv_apply {q : ℝ × ℝ} (hq : q ∈ Γ.dom) : Γ.inv (Γ q) = q :=
  Γ.injOn.leftInvOn_invFunOn hq

omit [RightRigidCategory C] in
/-- The point of given coordinates. -/
theorem apply_inv {x : X.carrier} (hx : x ∈ Γ '' Γ.dom) : Γ (Γ.inv x) = x :=
  invFunOn_eq hx

omit [RightRigidCategory C] in
/-- Coordinates lie in the domain. -/
theorem inv_mem {x : X.carrier} (hx : x ∈ Γ '' Γ.dom) : Γ.inv x ∈ Γ.dom :=
  invFunOn_mem hx

omit [RightRigidCategory C] in
/-- The coordinates are smooth. -/
theorem contMDiffAt_inv {x : X.carrier} (hx : x ∈ Γ '' Γ.dom) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Γ.inv x := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact Clasper.SupportedIsotopy.contMDiffAt_invFunOn Γ.isOpen_dom Γ.dom_subset_interior
    Γ.contMDiffOn Γ.injOn (fun _ h => Γ.bijective_diff h) hq

omit [RightRigidCategory C] in
/-- A point is in the image of a part of the domain exactly when its coordinates are in it. -/
theorem mem_image_iff {S : Set (ℝ × ℝ)} (hS : S ⊆ Γ.dom) {x : X.carrier} :
    x ∈ Γ '' S ↔ x ∈ Γ '' Γ.dom ∧ Γ.inv x ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_image_of_mem _ (hS hq), by rwa [Γ.inv_apply (hS hq)]⟩
  · exact fun ⟨h1, h2⟩ => ⟨_, h2, Γ.apply_inv h1⟩

end ColumnChart

/-- Over the rectangle of the chart the network is a planar drawing in the unit square, linked to
its top edge, with straight lines up from the places `a` there. -/
structure IsColumnPart (Γ : ColumnChart X) (N : Network X) {n : ℕ} (a : Fin n → ℝ) : Prop where
  strictMono : StrictMono a
  mem_Ioo : ∀ i, a i ∈ Ioo (0 : ℝ) 1
  coupon : ∀ c, (N.plaque c '' unitSquare ⊆ Γ '' openSquare ∧ N.IsFanOrEdge c) ∨
    Disjoint (N.plaque c '' unitSquare) (Γ '' columnRect)
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Γ '' columnRect →
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1) ∧ N.colouring.ribbon r = A
  ends : ∀ b, (N.strand b.1 (level b.2)).1 ∈ Γ '' columnRect → ∃ c top, b ∈ N.graph.legs c top
  inside : ∀ q ∈ columnRect, Γ q ∈ N.trace → q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc 0 2
  straight : ∃ ε > 0, ∀ q ∈ columnRect, 1 - ε ≤ q.2 → (Γ q ∈ N.trace ↔ q.1 ∈ range a)
  linked : ∀ x ∈ Γ ⁻¹' N.trace ∩ unitSquare,
    ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1)

/-- The coupons of the network in the chart are upright rectangles. -/
def IsUprightIn (Γ : ColumnChart X) (N : Network X) : Prop :=
  ∀ c, N.plaque c '' unitSquare ⊆ Γ '' openSquare →
    ∃ l r b t : ℝ, l < r ∧ b < t ∧ ∀ q ∈ unitSquare,
      (l + (r - l) * q.1, b + (t - b) * q.2) ∈ openSquare ∧
      N.plaque c q = Γ (l + (r - l) * q.1, b + (t - b) * q.2)

end DefectTQFT.FRS

end
