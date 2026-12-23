/-
The edges of the annuli in a closure that is an exterior with a product attached.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.CentralLoop
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ProductPart
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.SurfaceGroup

/-!
# The edges of the annuli in an attached product

A closure of the exterior of a knot is a thinner exterior with `S × S¹` attached.  The surface of
the closure lies in the product and injects there on fundamental groups, and the sutures are
null-homotopic in `S`.  So the two edges of each annulus are homotopic in the surface, and if the
surface has genus at least two, then they are null-homotopic there.

## Main results

* `ComplementaryLemmas.PreferredClosure.homotopic_edgeLoop`
* `ComplementaryLemmas.PreferredClosure.nullhomotopic_edgeLoop`
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {K : Knot.Link (𝓡 3) Z 1} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o} {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}
  {C : γ.Closure oY} {j : M → Z} {T : Knot.Tube K} {S : Type*} [TopologicalSpace S]
  {δ : Circle → S} {i : T.exterior → Y} {k : S × Circle → Y}

/-- The edges of the annuli lie in the surface of the closure. -/
theorem inclM_collar_mem_surface (C : γ.Closure oY) (n : Fin γ.numAnnuli) (z : Circle) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : C.inclM (γ.collar n (z, s)) ∈ C.surface := by
  rcases hs with rfl | rfl
  · exact .inl ⟨_, (γ.mem_rPlus_iff n _).2 le_rfl, rfl⟩
  · rw [Sutured.SuturedManifold.Closure.surface, C.top_eq_bottom]
    exact .inl ⟨_, (γ.mem_rMinus_iff n _).2 le_rfl, rfl⟩

/-- An edge of an annulus in the surface of the closure. -/
def edgeLoop (C : γ.Closure oY) (n : Fin γ.numAnnuli) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    C(Circle, C.surface) where
  toFun z := ⟨C.inclM (γ.collar n (z, s)), inclM_collar_mem_surface C n z hs⟩
  continuous_toFun := (C.inclM.continuous.comp
    ((γ.collar n).contMDiff.continuous.comp (by fun_prop))).subtype_mk _

variable (h : IsProductAttached T δ i k) (hT : T.exterior ⊆ j '' (𝓡∂ 3).interior M)
  (hi : ∀ x hx, C.inclM x = i ⟨j x, hx⟩) (hj : Injective j)
  (hC : ∀ {y z : C.surface} {p p' : Path y z},
    (p.map continuous_subtype_val).Homotopic (p'.map continuous_subtype_val) → p.Homotopic p')

/-- The coordinates of the product on the part of the exterior in the thick tube. -/
def productCoord : C({x : M // j x ∈ T.closedTube}, S × Circle) where
  toFun x := h.isEmbedding_product.toHomeomorph.symm
    ⟨C.inclM x, inclM_mem_range_product h hT hi x.2⟩
  continuous_toFun := (Homeomorph.continuous _).comp
    ((C.inclM.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The coordinates of the product at the points of the exterior. -/
theorem apply_productCoord (x : {x : M // j x ∈ T.closedTube}) :
    k (productCoord h hT hi x) = C.inclM x :=
  congrArg Subtype.val (h.isEmbedding_product.toHomeomorph.apply_symm_apply _)

/-- The coordinates of the product at the points of the boundary of the thick tube. -/
theorem productCoord_eq {x : {x : M // j x ∈ T.closedTube}} {t : ℝ} {z : Circle}
    (hx : j x = T 0 (t, z)) : productCoord h hT hi x = (δ (Circle.exp t), z) := by
  have h1 : T 0 (t, z) ∈ T.exterior := T.apply_mem_exterior_iff.2 (Circle.norm_coe z).ge
  refine h.isEmbedding_product.injective ?_
  rw [apply_productCoord h hT hi, ← h.attached t z h1, hi x (hx ▸ h1)]
  exact congrArg i (Subtype.ext hx)

/-- The circles of a collar, in the part of the exterior in the thick tube. -/
def collarLoop (n : Fin γ.numAnnuli) (s : ℝ) : C(Circle, {x : M // j x ∈ T.closedTube}) where
  toFun z := ⟨γ.collar n (z, s), mem_closedTube_of_boundary hT hj (γ.collar_subset n ⟨_, rfl⟩)⟩
  continuous_toFun := ((γ.collar n).contMDiff.continuous.comp (by fun_prop)).subtype_mk _

/-- The circles of a collar are homotopic. -/
theorem homotopic_collarLoop (n : Fin γ.numAnnuli) (s s' : ℝ) :
    (collarLoop (γ := γ) hT hj n s).Homotopic (collarLoop hT hj n s') := by
  refine ⟨⟨⟨fun p => ⟨γ.collar n (p.2, s + p.1 * (s' - s)),
    mem_closedTube_of_boundary hT hj (γ.collar_subset n ⟨_, rfl⟩)⟩,
    ((γ.collar n).contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact Subtype.ext (congrArg (γ.collar n) (by simp))
  · exact Subtype.ext (congrArg (γ.collar n) (by simp))

/-- The coordinates of the product on the surface of the closure. -/
def surfaceCoord : C(C.surface, S × Circle) where
  toFun y := h.isEmbedding_product.toHomeomorph.symm
    ⟨y, surface_subset_range_product h hT hi (fun _ => mem_closedTube_of_boundary hT hj) y.2⟩
  continuous_toFun := (Homeomorph.continuous _).comp (continuous_subtype_val.subtype_mk _)

/-- The coordinates of the product at the points of the surface. -/
theorem apply_surfaceCoord (y : C.surface) : k (surfaceCoord h hT hi hj y) = y :=
  congrArg Subtype.val (h.isEmbedding_product.toHomeomorph.apply_symm_apply _)

include hC

/-- The surface injects on fundamental groups into the product. -/
theorem homotopic_of_surfaceCoord {y z : C.surface} {p p' : Path y z}
    (hp : (p.map (surfaceCoord h hT hi hj).continuous).Homotopic
      (p'.map (surfaceCoord h hT hi hj).continuous)) : p.Homotopic p' := by
  have key (v : C(C.surface, Y)) (hv : v = (⟨k, h.isEmbedding_product.continuous⟩ :
      C(S × Circle, Y)).comp (surfaceCoord h hT hi hj)) :
      (p.map v.continuous).Homotopic (p'.map v.continuous) := by
    subst hv
    exact hp.map ⟨k, h.isEmbedding_product.continuous⟩
  exact hC (key ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.ext fun y =>
    (apply_surfaceCoord h hT hi hj y).symm))

variable (n : Fin γ.numAnnuli)
  (hn : (ContinuousMap.fst.comp ((productCoord h hT hi).comp (collarLoop hT hj n 0))).Nullhomotopic)

omit hC
include hn

/-- If a suture is null-homotopic in the surface factor of the product, so are the edges of its
annulus. -/
theorem nullhomotopic_fst_edgeLoop {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (ContinuousMap.fst.comp ((surfaceCoord h hT hi hj).comp (edgeLoop C n hs))).Nullhomotopic := by
  obtain ⟨c, hc⟩ := hn
  exact ⟨c, ((ContinuousMap.Homotopic.refl _).comp ((ContinuousMap.Homotopic.refl
    (productCoord h hT hi)).comp (homotopic_collarLoop hT hj n s 0))).trans hc⟩

include hC

/-- **The edges of the annuli are homotopic** in the surface of a closure that is an exterior with a
product attached. -/
theorem homotopic_edgeLoop [PathConnectedSpace C.surface] :
    (edgeLoop C n (.inl rfl)).Homotopic (edgeLoop C n (.inr rfl)) :=
  homotopic_of_nullhomotopic_fst (E := surfaceCoord h hT hi hj)
    (homotopic_of_surfaceCoord h hT hi hj hC)
    ((ContinuousMap.Homotopic.refl (productCoord h hT hi)).comp
      (homotopic_collarLoop hT hj n 1 (-1)))
    (nullhomotopic_fst_edgeLoop h hT hi hj n hn _)

/-- **The edges of the annuli are null-homotopic** in the surface of a closure that is an exterior
with a product attached, if the surface has genus at least two. -/
theorem nullhomotopic_edgeLoop {g : ℕ} (hg : Surface.IsOfType C.surface g 0 0) (hg1 : 1 < g) :
    (edgeLoop C n (.inl rfl)).Nullhomotopic :=
  nullhomotopic_of_nullhomotopic_fst (E := surfaceCoord h hT hi hj)
    (homotopic_of_surfaceCoord h hT hi hj hC) hg hg1 (nullhomotopic_fst_edgeLoop h hT hi hj n hn _)

end ComplementaryLemmas.PreferredClosure
