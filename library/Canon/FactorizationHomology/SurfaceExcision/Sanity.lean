/-
Tests for manifolds with corners and for collar-gluings of surfaces.
-/
import Canon.FactorizationHomology.CollarGluing.Sanity
import Canon.FactorizationHomology.Surface.Sanity
import Canon.FactorizationHomology.SurfaceExcision
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FactorizationHomology.EmptyTrivialization
import Canon.Lemmas.FactorizationHomology.OrthantModels
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.PruferSurface
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Tests for collar-gluings of surfaces

* Manifolds with corners: the line and the closed half-line are manifolds with corners of
  dimension one, and so is every space homeomorphic to one; the models `ℝ≥0^k × ℝ^l`, among
  them the plane, the half-plane and the quadrant, are manifolds with corners of dimension
  `k + l`; every framed or oriented surface with corners is a manifold with corners of
  dimension two (`isManifoldWithCorners_surface`); the product of a σ-compact manifold with
  corners with the line is one, of the next dimension; the topological manifolds without
  boundary are manifolds with corners; a manifold with corners is locally compact, and in
  positive dimension none of its points is open, so that a point, a non-Hausdorff line and a
  discrete space that is not empty are not manifolds with corners of dimension one or two;
  the manifolds with corners of dimension zero are the discrete spaces; the charts are those of
  Mathlib's quadrant (`isManifoldWithCorners_iff_chartedSpace`).  The circle is a
  manifold with corners of dimension one, and the half-open annulus `S¹ × [0, ∞)`, a surface
  whose boundary is a circle, is one of dimension two (`IsManifoldWithCorners.prod_nnreal`);
  the plane is not one of dimension one, by the invariance of dimension
  (`not_isManifoldWithCorners_one_plane`), and the Prüfer surface, which is locally a half-plane
  but is not paracompact, is not one of dimension two.
* Collar-gluings: a surface homeomorphic to a product `M₀ × ℝ`, with `M₀` a curve that may have
  end points, is cut by the clamped coordinate of the line, as is the plane; a collar-gluing of
  the underlying space in the sense of manifolds without boundary is a collar-gluing of the
  surface; a function with a value outside `[-1, 1]` and a constant function with value in
  `(-1, 1)` on a non-empty surface are not collar-gluings.
* The collar of a collar-gluing is the open subset `f ⁻¹' (-1, 1)`, the overlap of the two
  pieces, and contains the curve `f ⁻¹' {0}`: the collar of the constant function `1` is
  empty, and the collar of the clamped second coordinate of the plane is the strip
  `-1 < y < 1`.  It carries the framing or the orientation of the surface: its inclusion is
  a morphism of surfaces that preserves them on the nose (`exists_hom_collar_isStrict`).
  The homeomorphism of a product collar onto `M₀ × ℝ` that stretches the
  interval is a trivialisation, while its composite with the reflection of the line is not.
  A trivialisation of the collar onto `Y × ℝ` identifies `Y` with the level set over `0`, so
  that `Y` is a manifold with corners of dimension one when the function is a collar-gluing.
  Every collar-gluing has a trivialisation of its collar, onto the product of the level set
  over `0` with the line (`IsCollarGluing.exists_isCollarTrivialization`).
* A collar-gluing that is not a product, with a collar that is not connected: the plane is
  glued from the strip `|y| < 3` and the two half-planes `|y| > 1` along the two strips
  `1 < |y| < 3` (`isCollarGluing_clampAbs`, `isCollarGluing_clampAbs_plane`), and the level
  set over `0`, the pair of lines `|y| = 2`, is not connected
  (`not_isPreconnected_levelSet_clampAbs`).
* The collar-gluing of the circle by its two hemispheres, times a circle: the torus `ℝ² / ℤ²`
  is glued from two open cylinders by the height of its first coordinate
  (`isCollarGluing_torusHeight`); both pieces are connected, while the level set over `0`,
  two circles, is not (`isCollarGluing_torusHeight_isConnected`), and neither is the collar,
  the points whose first coordinate is neither `0` nor `1/2`
  (`mem_range_val_collar_torusHeight_iff`, `not_preconnectedSpace_collar_torusHeight`).  The
  general form is the product of a collar-gluing of a curve with a curve
  (`isCollarGluing_comp_fst`); the collar of a collar-gluing is connected only if the level
  set over `0` is (`IsCollarGluing.isPreconnected_levelSet`).  The circle itself, a manifold of
  dimension one, is glued from its hemispheres by the same height function, in the sense of
  manifolds without boundary (`isCollarGluing_circleHeight_torusHeight`).
-/

namespace FactorizationHomology

namespace SurfaceExcisionSanity

open Set Topology
open scoped NNReal

universe u

/-! ### Manifolds with corners -/

section Manifolds

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The model `ℝ≥0^0 × ℝ^1` is the line. -/
noncomputable def lineModel : ℝ ≃ₜ (Fin 0 → ℝ≥0) × (Fin 1 → ℝ) :=
  ((Homeomorph.uniqueProd (Fin 0 → ℝ≥0) (Fin 1 → ℝ)).trans
    (Homeomorph.funUnique (Fin 1) ℝ)).symm

/-- The model `ℝ≥0^1 × ℝ^0` is the closed half-line. -/
noncomputable def halfLineModel : ℝ≥0 ≃ₜ (Fin 1 → ℝ≥0) × (Fin 0 → ℝ) :=
  ((Homeomorph.prodUnique (Fin 1 → ℝ≥0) (Fin 0 → ℝ)).trans
    (Homeomorph.funUnique (Fin 1) ℝ≥0)).symm

/-- Example: the real line is a manifold with corners of dimension one, without end
points. -/
theorem isManifoldWithCorners_real : IsManifoldWithCorners 1 ℝ :=
  ⟨inferInstance, inferInstance, fun x =>
    ⟨0, 1, lineModel.toOpenPartialHomeomorph, rfl, mem_univ x⟩⟩

/-- Example: the closed half-line is a manifold with corners of dimension one, with one end
point. -/
theorem isManifoldWithCorners_nnreal : IsManifoldWithCorners 1 ℝ≥0 :=
  ⟨inferInstance, inferInstance, fun x =>
    ⟨1, 0, halfLineModel.toOpenPartialHomeomorph, rfl, mem_univ x⟩⟩

/-- Example: the model `ℝ≥0^k × ℝ^l` is a manifold with corners of dimension `k + l`. -/
theorem isManifoldWithCorners_model (k l : ℕ) :
    IsManifoldWithCorners (k + l) ((Fin k → ℝ≥0) × (Fin l → ℝ)) :=
  ⟨inferInstance, inferInstance, fun x => ⟨k, l, OpenPartialHomeomorph.refl _, rfl, mem_univ x⟩⟩

/-- The empty space is a manifold with corners of every dimension. -/
theorem isManifoldWithCorners_of_isEmpty (n : ℕ) (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsManifoldWithCorners n X :=
  ⟨inferInstance, inferInstance, fun x => isEmptyElim x⟩

/-- A space homeomorphic to a manifold with corners of dimension `n` is one. -/
theorem IsManifoldWithCorners.of_homeomorph (h : IsManifoldWithCorners n X) (e : X ≃ₜ Y) :
    IsManifoldWithCorners n Y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨e.t2Space, e.paracompactSpace_iff.1 h2, fun y => ?_⟩
  obtain ⟨k, l, c, hkl, hc⟩ := h3 (e.symm y)
  exact ⟨k, l, e.symm.toOpenPartialHomeomorph.trans c, hkl, by simpa using hc⟩

/-- Example: the plane `ℝ × ℝ` is a manifold with corners of dimension two. -/
theorem isManifoldWithCorners_plane : IsManifoldWithCorners 2 (ℝ × ℝ) :=
  IsManifoldWithCorners.of_homeomorph (isManifoldWithCorners_model 0 2)
    ((Homeomorph.uniqueProd (Fin 0 → ℝ≥0) (Fin 2 → ℝ)).trans (Homeomorph.piFinTwo fun _ => ℝ))

/-- Example: the half-plane `ℝ × ℝ≥0` is a manifold with corners of dimension two. -/
theorem isManifoldWithCorners_halfPlane : IsManifoldWithCorners 2 (ℝ × ℝ≥0) :=
  IsManifoldWithCorners.of_homeomorph (isManifoldWithCorners_model 1 1)
    (((Homeomorph.funUnique (Fin 1) ℝ≥0).prodCongr (Homeomorph.funUnique (Fin 1) ℝ)).trans
      (Homeomorph.prodComm ℝ≥0 ℝ))

/-- Example: the quadrant `ℝ≥0 × ℝ≥0` is a manifold with corners of dimension two. -/
theorem isManifoldWithCorners_quadrant : IsManifoldWithCorners 2 (ℝ≥0 × ℝ≥0) :=
  IsManifoldWithCorners.of_homeomorph (isManifoldWithCorners_model 2 0)
    ((Homeomorph.prodUnique (Fin 2 → ℝ≥0) (Fin 0 → ℝ)).trans (Homeomorph.piFinTwo fun _ => ℝ≥0))

/-- A manifold with corners is locally compact, as its models are. -/
theorem IsManifoldWithCorners.locallyCompactSpace (h : IsManifoldWithCorners n X) :
    LocallyCompactSpace X := by
  choose k l e hkl he using h.2.2
  have hb : ∀ x : X, (𝓝 x).HasBasis
      (fun t => t ∈ 𝓝 (e x x) ∧ IsCompact t ∧ t ⊆ (e x).target) fun t => (e x).symm '' t :=
    fun x => by
      rw [← (e x).symm_map_nhds_eq (he x)]
      exact ((compact_basis_nhds (e x x)).hasBasis_self_subset
        ((e x).open_target.mem_nhds ((e x).map_source (he x)))).map _
  refine .of_hasBasis hb ?_
  rintro x t ⟨-, h₂, h₃⟩
  exact h₂.image_of_continuousOn ((e x).continuousOn_symm.mono h₃)

/-- The products of the source: if `Y` is a σ-compact manifold with corners of dimension `n`,
such as a curve with countably many components, then `Y × ℝ` is a manifold with corners of
dimension `n + 1`. -/
theorem IsManifoldWithCorners.prod_real [SigmaCompactSpace Y] (h : IsManifoldWithCorners n Y) :
    IsManifoldWithCorners (n + 1) (Y × ℝ) := by
  have h1 := h.1
  have h2 := IsManifoldWithCorners.locallyCompactSpace h
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨k, l, e, hkl, he⟩ := h.2.2 p.1
  refine ⟨k, l + 1, (e.prod (OpenPartialHomeomorph.refl ℝ)).trans
    (((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
      (((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm).trans
        (Fin.appendHomeomorph l 1)))).toOpenPartialHomeomorph), by omega, ?_⟩
  simp [he]

/-- Example: the strip `[0, ∞) × ℝ`, the product of the closed half-line with the line, is a
manifold with corners of dimension two. -/
theorem isManifoldWithCorners_nnreal_prod_real : IsManifoldWithCorners 2 (ℝ≥0 × ℝ) :=
  IsManifoldWithCorners.prod_real isManifoldWithCorners_nnreal

/-- A topological manifold without boundary of dimension `n` is a manifold with corners of
dimension `n`, with all charts in the model without corners `ℝ^n`. -/
theorem isManifoldWithCorners_of_isManifold (h : IsCollarGluing.IsManifold n X) :
    IsManifoldWithCorners n X := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := h
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  refine ⟨h1, inferInstance, fun x => ⟨0, n, ?_, zero_add n, ?_⟩⟩
  · exact (c.chartAt x).trans
      (((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.trans
        (Homeomorph.uniqueProd (Fin 0 → ℝ≥0) (Fin n → ℝ)).symm).toOpenPartialHomeomorph)
  · simp

/-- If `Y` is a σ-compact manifold with corners of dimension `n`, then `Y × ℝ≥0` is a manifold
with corners of dimension `n + 1`, with one more nonnegative coordinate: its points over `0`
are new boundary points. -/
theorem IsManifoldWithCorners.prod_nnreal [SigmaCompactSpace Y] (h : IsManifoldWithCorners n Y) :
    IsManifoldWithCorners (n + 1) (Y × ℝ≥0) := by
  have h1 := h.1
  have h2 := IsManifoldWithCorners.locallyCompactSpace h
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨k, l, e, hkl, he⟩ := h.2.2 p.1
  refine ⟨k + 1, l, (e.prod (OpenPartialHomeomorph.refl ℝ≥0)).trans
    (((Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl _).prodCongr
      (Homeomorph.prodComm _ _)).trans ((Homeomorph.prodAssoc _ _ _).symm.trans
        ((((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℝ≥0).symm).trans
          (Fin.appendHomeomorph k 1)).prodCongr (Homeomorph.refl _))))).toOpenPartialHomeomorph),
    by omega, ?_⟩
  simp [he]

/-- Example: the circle `ℝ/ℤ` is a manifold with corners of dimension one, a closed curve. -/
theorem isManifoldWithCorners_addCircle : IsManifoldWithCorners 1 (AddCircle (1 : ℝ)) :=
  isManifoldWithCorners_of_isManifold IsCollarGluing.isManifold_addCircle

/-- Example: the half-open annulus `S¹ × [0, ∞)`, a surface whose boundary is a circle, is a
manifold with corners of dimension two. -/
theorem isManifoldWithCorners_addCircle_prod_nnreal :
    IsManifoldWithCorners 2 (AddCircle (1 : ℝ) × ℝ≥0) :=
  IsManifoldWithCorners.prod_nnreal isManifoldWithCorners_addCircle

/-- In a manifold with corners of positive dimension no point is open: the models are
connected and have more than one point. -/
theorem IsManifoldWithCorners.not_isOpen_singleton (h : IsManifoldWithCorners (n + 1) X)
    (x : X) : ¬ IsOpen ({x} : Set X) := by
  intro hx
  obtain ⟨k, l, e, hkl, he⟩ := h.2.2 x
  have h1 : IsOpen (e '' {x}) := e.isOpen_image_of_subset_source hx (singleton_subset_iff.2 he)
  rw [image_singleton] at h1
  have h2 : IsClopen ({e x} : Set ((Fin k → ℝ≥0) × (Fin l → ℝ))) := ⟨isClosed_singleton, h1⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact singleton_ne_empty _ h3
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hl : 0 < l := by omega
      have h4 : ((e x).1, fun i => (e x).2 i + 1) ∈
          ({e x} : Set ((Fin 0 → ℝ≥0) × (Fin l → ℝ))) := h3 ▸ mem_univ _
      have h5 := congrFun (congrArg Prod.snd (mem_singleton_iff.1 h4)) ⟨0, hl⟩
      simp at h5
    · have h4 : ((fun i => (e x).1 i + 1, (e x).2) : (Fin k → ℝ≥0) × (Fin l → ℝ)) ∈
          ({e x} : Set ((Fin k → ℝ≥0) × (Fin l → ℝ))) := h3 ▸ mem_univ _
      have h5 := congrFun (congrArg Prod.fst (mem_singleton_iff.1 h4)) ⟨0, hk⟩
      simp at h5

/-- Non-example: a point is not a manifold with corners of dimension one. -/
theorem not_isManifoldWithCorners_one_punit : ¬ IsManifoldWithCorners 1 PUnit :=
  fun h => IsManifoldWithCorners.not_isOpen_singleton (n := 0) h PUnit.unit (isOpen_discrete _)

/-- Non-example: a point is not a manifold with corners of dimension two. -/
theorem not_isManifoldWithCorners_two_punit : ¬ IsManifoldWithCorners 2 PUnit :=
  fun h => IsManifoldWithCorners.not_isOpen_singleton (n := 1) h PUnit.unit (isOpen_discrete _)

/-- Non-example: the integers, a discrete space, are not a manifold with corners of dimension
two. -/
theorem not_isManifoldWithCorners_two_int : ¬ IsManifoldWithCorners 2 ℤ :=
  fun h => IsManifoldWithCorners.not_isOpen_singleton (n := 1) h 0 (isOpen_discrete _)

/-- A manifold with corners of dimension zero is a discrete space. -/
theorem IsManifoldWithCorners.discreteTopology (h : IsManifoldWithCorners 0 X) :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨k, l, e, hkl, he⟩ := h.2.2 x
  obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
  have : e.source = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨he, fun y hy => e.injOn hy he (Subsingleton.elim _ _)⟩
  exact this ▸ e.open_source

/-- Non-example: the real line is not a manifold with corners of dimension zero. -/
theorem not_isManifoldWithCorners_zero_real : ¬ IsManifoldWithCorners 0 ℝ := fun h =>
  _root_.not_isOpen_singleton (0 : ℝ)
    (@isOpen_discrete ℝ _ (IsManifoldWithCorners.discreteTopology h) {0})

/-- Non-example: the plane is not a manifold with corners of dimension one.  A chart would be
a continuous injective map from a non-empty open subset of the plane into the line, against
the invariance of dimension; the dimension of a manifold with corners is well defined. -/
theorem not_isManifoldWithCorners_one_plane : ¬ IsManifoldWithCorners 1 (ℝ × ℝ) := fun h => by
  obtain ⟨k, l, e, hkl, he⟩ := h.2.2 (0, 0)
  let ι : (Fin k → ℝ≥0) × (Fin l → ℝ) → (Fin k → ℝ) × (Fin l → ℝ) :=
    fun p => (fun i => (p.1 i : ℝ), p.2)
  have hι : Continuous ι := by fun_prop
  have hinj : Function.Injective ι := fun p q hpq => by
    have h1 : (ι p).1 = (ι q).1 := congrArg Prod.fst hpq
    have h2 : (ι p).2 = (ι q).2 := congrArg Prod.snd hpq
    exact Prod.ext (funext fun i => NNReal.coe_injective (congrFun h1 i)) h2
  have hle := Brouwer.finrank_le_of_continuousOn_injOn e.open_source ⟨_, he⟩
    (hι.comp_continuousOn e.continuousOn) (hinj.comp_injOn e.injOn)
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hle
  omega

/-- Non-example: the real line with the origin doubled is locally modelled on the line, but it
is not Hausdorff, so it is not a manifold with corners. -/
theorem not_isManifoldWithCorners_doubledPoint :
    ¬ IsManifoldWithCorners 1 (DoubledPoint ℝ (0 : ℝ)) :=
  fun h => DoubledPoint.not_t2Space (_root_.not_isOpen_singleton (0 : ℝ)) h.1

/-- Non-example: the Prüfer surface is Hausdorff and locally modelled on the half-plane, but it
is not paracompact, so it is not a manifold with corners. -/
theorem not_isManifoldWithCorners_pruferSurface : ¬ IsManifoldWithCorners 2 PruferSurface :=
  fun h => PruferSurface.not_paracompactSpace h.2.1

/-- Mathlib's quadrant is the product of half-lines. -/
def quadrantHomeo (n : ℕ) : (Fin n → ℝ≥0) ≃ₜ EuclideanQuadrant n where
  toFun x := ⟨WithLp.toLp 2 fun i => x i, fun i => (x i).2⟩
  invFun y i := ⟨y.1 i, y.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exponential places the line in the half-line as an open part. -/
theorem isOpenEmbedding_expNNReal :
    IsOpenEmbedding fun x : ℝ => (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0) := by
  have h : range (fun x : ℝ => (⟨Real.exp x, (Real.exp_pos x).le⟩ : ℝ≥0)) = Ioi 0 :=
    Set.ext fun y => ⟨fun ⟨x, hx⟩ => hx ▸ Real.exp_pos x,
      fun hy => ⟨Real.log y, NNReal.eq (Real.exp_log hy)⟩⟩
  exact ⟨.of_comp (by fun_prop) NNReal.continuous_coe Real.isOpenEmbedding_exp.isEmbedding,
    h ▸ isOpen_Ioi⟩

/-- A manifold with corners is a Hausdorff and paracompact space with an atlas of Mathlib's charts
in the quadrant. -/
theorem isManifoldWithCorners_iff_chartedSpace (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsManifoldWithCorners n X ↔
      T2Space X ∧ ParacompactSpace X ∧ Nonempty (ChartedSpace (EuclideanQuadrant n) X) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨_⟩ x => ?_⟩
  · have h' : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanQuadrant n), x ∈ e.source := by
      intro x
      obtain ⟨k, l, e, rfl, hx⟩ := h x
      have hf := (quadrantHomeo (k + l)).isOpenEmbedding.comp <|
        (Homeomorph.piCongrLeft (Y := fun _ => ℝ≥0) finSumFinEquiv).isOpenEmbedding.comp <|
          Homeomorph.sumArrowHomeomorphProdArrow.symm.isOpenEmbedding.comp <|
            IsOpenEmbedding.id.prodMap
              (IsOpenEmbedding.piMap fun _ : Fin l => isOpenEmbedding_expNNReal)
      exact ⟨e.trans (hf.toOpenPartialHomeomorph _), by simpa using hx⟩
    choose e he using h'
    exact ⟨⟨range e, e, he, fun x => ⟨x, rfl⟩⟩⟩
  · exact ⟨n, 0, (chartAt (EuclideanQuadrant n) x).trans ((quadrantHomeo n).symm.trans
      (Homeomorph.prodUnique _ _).symm).toOpenPartialHomeomorph, rfl, by simp⟩

end Manifolds

/-! ### Collar-gluings -/

section CollarGluings

variable {s : Bool} (M : Surface.{u} s)

/-- Every framed or oriented surface with corners is a manifold with corners of dimension two:
its charts take values in the plane, a half-plane or the quadrant. -/
theorem isManifoldWithCorners_surface : IsManifoldWithCorners 2 M := by
  obtain ⟨σ, hσ⟩ := M.range_corners
  obtain ⟨k, l, hkl, ⟨φ⟩⟩ := exists_orthant_homeomorph_model σ
  have e₁ : M.model ≃ₜ range M.corners := M.corners.isClosedEmbedding.isEmbedding.toHomeomorph
  exact ⟨inferInstance, inferInstance, fun x => ⟨k, l, (chartAt M.model x).trans
    ((e₁.trans ((Homeomorph.setCongr hσ).trans φ)).toOpenPartialHomeomorph), hkl, by simp⟩⟩

/-- A collar-gluing takes its values in `[-1, 1]`. -/
theorem IsCollarGluing.mem_Icc {f : C(M, ℝ)} (h : M.IsCollarGluing f) (x : M) :
    f x ∈ Icc (-1 : ℝ) 1 :=
  h.1 x

/-- The level set over `0` of a collar-gluing of a surface is a manifold with corners of
dimension one. -/
theorem IsCollarGluing.isManifoldWithCorners_levelSet {f : C(M, ℝ)} (h : M.IsCollarGluing f) :
    IsManifoldWithCorners 1 (f ⁻¹' {(0 : ℝ)}) :=
  h.2.1

/-- A function from a surface into `[-1, 1]` whose restriction over `(-1, 1)` is globally a
product with the level set over `0`, that level set being a manifold with corners of dimension
one, is a collar-gluing. -/
theorem isCollarGluing_of_homeomorph (f : C(M, ℝ)) (h1 : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (h2 : IsManifoldWithCorners 1 (f ⁻¹' {(0 : ℝ)}))
    (τ : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × (f ⁻¹' {(0 : ℝ)}))
    (hτ : ∀ x, ((τ x).1 : ℝ) = f x) : M.IsCollarGluing f :=
  ⟨h1, h2, fun _ => ⟨trivializationOfHomeomorph _ τ fun z => Subtype.ext (hτ z), mem_univ _⟩⟩

/-- A collar-gluing of the underlying space of a surface, in the sense of manifolds without
boundary, is a collar-gluing of the surface. -/
theorem isCollarGluing_of_isCollarGluing {f : C(M, ℝ)} (h : IsCollarGluing 2 f) :
    M.IsCollarGluing f :=
  ⟨h.2.1, isManifoldWithCorners_of_isManifold h.2.2.1, h.2.2.2⟩

/-- Example: a surface homeomorphic to the product of a curve `M₀`, with or without end
points, and the real line is cut by the clamped coordinate of the line: it is the
collar-gluing of `M₀ × (-∞, 1)` and `M₀ × (-1, ∞)` along `M₀ × (-1, 1)`. -/
theorem isCollarGluing_clampSnd_comp {M₀ : Type*} [TopologicalSpace M₀]
    (hM₀ : IsManifoldWithCorners 1 M₀) (e : M ≃ₜ M₀ × ℝ) :
    M.IsCollarGluing ((clampSnd M₀).comp e) := by
  have h0 : ∀ x : M, (clampSnd M₀).comp e x = 0 ↔ (e x).2 = 0 := fun x =>
    clamp_eq_zero_iff (e x).2
  have hI : ∀ x : M, (clampSnd M₀).comp e x ∈ Ioo (-1 : ℝ) 1 ↔ (e x).2 ∈ Ioo (-1 : ℝ) 1 :=
    fun x => clamp_mem_Ioo_iff (e x).2
  refine isCollarGluing_of_homeomorph M _ (fun x => clamp_mem_Icc (e x).2) ?_
    { toFun := fun x => (⟨(e x.1).2, (hI x.1).1 x.2⟩,
        ⟨e.symm ((e x.1).1, 0), (h0 _).2 (by simp)⟩)
      invFun := fun q => ⟨e.symm ((e q.2.1).1, q.1.1), (hI _).2 (by simp)⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } ?_
  · refine IsManifoldWithCorners.of_homeomorph hM₀
      { toFun := fun y => ⟨e.symm (y, 0), (h0 _).2 (by simp)⟩
        invFun := fun x => (e x.1).1
        left_inv := fun y => by simp
        right_inv := ?_
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    rintro ⟨x, hx⟩
    have hx' : (e x).2 = 0 := (h0 x).1 hx
    refine Subtype.ext ?_
    change e.symm ((e x).1, 0) = x
    rw [← hx', Prod.mk.eta, e.symm_apply_apply]
  · rintro ⟨x, hx⟩
    refine Subtype.ext ?_
    change e.symm ((e (e.symm ((e x).1, 0))).1, (e x).2) = x
    rw [e.apply_symm_apply]
    exact e.symm_apply_apply x
  · rintro ⟨t, ⟨y, hy⟩⟩
    have hy' : (e y).2 = 0 := (h0 y).1 hy
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (e (e.symm ((e y).1, (t : ℝ)))).2 = t
      rw [e.apply_symm_apply]
    · change e.symm ((e (e.symm ((e y).1, (t : ℝ)))).1, 0) = y
      rw [e.apply_symm_apply, ← hy']
      exact e.symm_apply_apply y
  · rintro ⟨x, hx⟩
    exact (clamp_eq_self ((hI x).1 hx)).symm

/-- Non-example: a function with a value outside `[-1, 1]` is not a collar-gluing. -/
theorem not_isCollarGluing_of_lt {f : C(M, ℝ)} {x : M} (hx : 1 < f x) : ¬ M.IsCollarGluing f :=
  fun h => absurd (h.1 x).2 (not_le.2 hx)

/-- Non-example: the constant function `0` on a non-empty surface is no collar-gluing, since
over `(-1, 1)` it does not project onto the interval. -/
theorem not_isCollarGluing_zero [Nonempty M] : ¬ M.IsCollarGluing (0 : C(M, ℝ)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have h0 : x₀ ∈ (0 : C(M, ℝ)) ⁻¹' {(0 : ℝ)} := by simp
  obtain ⟨e, he⟩ := h ⟨1 / 2, by constructor <;> norm_num⟩
  have hmem : ((⟨1 / 2, by constructor <;> norm_num⟩ : Ioo (-1 : ℝ) 1),
      (⟨x₀, h0⟩ : (0 : C(M, ℝ)) ⁻¹' {(0 : ℝ)})) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨he, mem_univ _⟩
  have h1 := e.proj_symm_apply hmem
  have h2 := congrArg Subtype.val h1
  simp at h2

/-- Example: the constant function `1` is a collar-gluing of every surface, the trivial one:
the piece `f ⁻¹' [-1, 1)` and the collar are empty, and the other piece is the whole
surface. -/
theorem isCollarGluing_const_one : M.IsCollarGluing (ContinuousMap.const M 1) := by
  have h0 : IsEmpty (ContinuousMap.const M (1 : ℝ) ⁻¹' {(0 : ℝ)}) :=
    ⟨fun x => one_ne_zero (α := ℝ) x.2⟩
  have hI : IsEmpty (ContinuousMap.const M (1 : ℝ) ⁻¹' Ioo (-1 : ℝ) 1) :=
    ⟨fun x => lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ Ioo (-1 : ℝ) 1 from x.2).2⟩
  refine ⟨fun _ => right_mem_Icc.2 (by norm_num), isManifoldWithCorners_of_isEmpty 1 _,
    fun t => ?_⟩
  obtain ⟨e, he⟩ := exists_trivialization_of_isEmpty
    (F := ContinuousMap.const M (1 : ℝ) ⁻¹' {(0 : ℝ)})
    ((Ioo (-1 : ℝ) 1).restrictPreimage (ContinuousMap.const M (1 : ℝ)))
  exact ⟨e, he ▸ mem_univ t⟩

/-- Non-example: the constant function `2` on a non-empty surface is no collar-gluing: its
value is outside `[-1, 1]`. -/
theorem not_isCollarGluing_const_two [Nonempty M] :
    ¬ M.IsCollarGluing (ContinuousMap.const M 2) :=
  not_isCollarGluing_of_lt M (x := Classical.arbitrary M) (by norm_num)

/-- Non-example: the constant function `1 / 2` on a non-empty surface is no collar-gluing,
although it has values in `[-1, 1]` and its level set over `0` is empty: it is not a bundle
over `(-1, 1)`, since its level set over `1 / 2` is not empty. -/
theorem not_isCollarGluing_const_half [Nonempty M] :
    ¬ M.IsCollarGluing (ContinuousMap.const M (1 / 2)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨e, -⟩ := h ⟨0, by norm_num⟩
  have h0 : IsEmpty (ContinuousMap.const M (1 / 2 : ℝ) ⁻¹' {(0 : ℝ)}) :=
    ⟨fun x => absurd (show (1 / 2 : ℝ) = 0 from x.2) (by norm_num)⟩
  exact (isEmpty_of_trivialization e).false
    ⟨Classical.arbitrary M, show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num⟩

/-- The collar is an open subset of the surface, with the restricted structure: the subset of
the points at which the function takes a value strictly between `-1` and `1`. -/
theorem collar_eq_restrict {f : C(M, ℝ)} (hf : M.IsCollarGluing f) :
    ∃ U : TopologicalSpace.Opens M, M.collar hf = M.restrict U ∧
      ∀ x : M, x ∈ U ↔ -1 < f x ∧ f x < 1 :=
  ⟨_, rfl, fun _ => Iff.rfl⟩

/-- The points of the collar are the points of the surface where the function takes a value
in the open interval `(-1, 1)`. -/
theorem mem_range_val_collar_iff {f : C(M, ℝ)} (hf : M.IsCollarGluing f) (x : M) :
    x ∈ range (fun y : M.collar hf => (y.1 : M)) ↔ f x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The collar is the overlap of the two pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` of the
collar-gluing, which together cover the surface, and it contains the curve `f ⁻¹' {0}`. -/
theorem range_val_collar_eq_inter {f : C(M, ℝ)} (hf : M.IsCollarGluing f) :
    range (fun y : M.collar hf => (y.1 : M)) = f ⁻¹' Ico (-1) 1 ∩ f ⁻¹' Ioc (-1) 1 ∧
      f ⁻¹' Ico (-1) 1 ∪ f ⁻¹' Ioc (-1) 1 = univ ∧
      f ⁻¹' {(0 : ℝ)} ⊆ range (fun y : M.collar hf => (y.1 : M)) := by
  refine ⟨Set.ext fun x => ?_, eq_univ_of_forall fun x => ?_, fun x hx => ?_⟩
  · rw [mem_range_val_collar_iff M hf]
    exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1, h.2.le⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
  · rcases lt_or_eq_of_le (hf.1 x).2 with h | h
    · exact Or.inl ⟨(hf.1 x).1, h⟩
    · exact Or.inr ⟨show (-1 : ℝ) < f x by linarith, h.le⟩
  · rw [mem_range_val_collar_iff M hf, show f x = 0 from hx]
    norm_num

/-- The collar carries the framing or the orientation of the surface.  Its inclusion into the
surface is a morphism of surfaces that preserves the structure on the nose: an embedding that
preserves the orientations of oriented surfaces, and whose differential carries the framing
of the collar to the framing of a framed surface, with the constant homotopy. -/
theorem exists_hom_collar_isStrict {f : C(M, ℝ)} (hf : M.IsCollarGluing f) :
    ∃ ι : M.collar hf ⟶ M, Surface.Hom.IsStrict ι ∧
      ∀ x : M.collar hf, Surface.Hom.toContinuousMap ι x = x.1 := by
  refine ⟨M.ofRestrict _, ?_, fun x => Surface.toContinuousMap_ofRestrict M _ x⟩
  cases s
  · trivial
  · exact fun _ => rfl

/-- Value: at each point of the collar of a framed surface, the framing of the collar is the
framing of the surface. -/
theorem framing_collar (M : Surface.{u} true) {f : C(M, ℝ)} (hf : M.IsCollarGluing f)
    (x : M.collar hf)
    (v : EuclideanSpace ℝ (Fin 2)) : (M.collar hf).framing x v = M.framing x.1 v :=
  rfl

/-- Value: the inclusion of the collar of an oriented surface preserves the orientations. -/
theorem orientation_collar_preserves (M : Surface.{u} false) {f : C(M, ℝ)}
    (hf : M.IsCollarGluing f) :
    (M.collar hf).orientation.Preserves M.orientation (fun x : M.collar hf => x.1) :=
  Surface.OrientedEmbedding.preserves_ofOpens M _

/-- Value: the collar of the constant function `1`, the trivial collar-gluing, is empty. -/
theorem isEmpty_collar_const_one (h : M.IsCollarGluing (ContinuousMap.const M 1)) :
    IsEmpty (M.collar h) :=
  ⟨fun x => lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ Ioo (-1 : ℝ) 1 from x.2).2⟩

/-- Value: the collar of the clamped second coordinate of the plane is the strip
`-1 < y < 1`. -/
theorem mem_range_val_collar_plane_iff (s : Bool)
    (h : (Surface.plane.{u} s).IsCollarGluing ((clampSnd ℝ).comp (Surface.planeHomeo s)))
    (p : Surface.plane.{u} s) :
    p ∈ range (fun y : (Surface.plane.{u} s).collar h => (y.1 : Surface.plane.{u} s)) ↔
      (Surface.planeHomeo s p).2 ∈ Ioo (-1 : ℝ) 1 :=
  (mem_range_val_collar_iff _ h p).trans (clamp_mem_Ioo_iff _)

/-! ### Trivialisations of the collar -/

/-- A trivialisation of the collar carries the level sets of the function to the slices
`Y × {t}`: two points of the collar have the same value exactly when they have the same
coordinate in the line. -/
theorem IsCollarTrivialization.apply_eq_iff {f : C(M, ℝ)} {Y : Type*} [TopologicalSpace Y]
    {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ} (h : M.IsCollarTrivialization f g)
    (x x' : ↥(f ⁻¹' Ioo (-1 : ℝ) 1)) :
    f x.1 = f x'.1 ↔ (g x).2 = (g x').2 := by
  obtain ⟨ψ, hψ⟩ := h
  rw [hψ x, hψ x']
  exact ⟨fun h => ψ.injective (Subtype.ext h), fun h => by rw [h]⟩

/-- A trivialisation of the collar is increasing along the line: the function is larger at
the point of the collar with the larger coordinate. -/
theorem IsCollarTrivialization.apply_lt_iff {f : C(M, ℝ)} {Y : Type*} [TopologicalSpace Y]
    {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ} (h : M.IsCollarTrivialization f g)
    (x x' : ↥(f ⁻¹' Ioo (-1 : ℝ) 1)) :
    f x.1 < f x'.1 ↔ (g x).2 < (g x').2 := by
  obtain ⟨ψ, hψ⟩ := h
  rw [hψ x, hψ x']
  exact ψ.lt_iff_lt

/-- A trivialisation of the collar identifies the space `Y` with the level set of the function
over `0`: the slice of the collar at the coordinate that the bijection sends to `0`. -/
theorem IsCollarTrivialization.nonempty_homeomorph_levelSet {f : C(M, ℝ)} {Y : Type*}
    [TopologicalSpace Y] {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ}
    (h : M.IsCollarTrivialization f g) :
    Nonempty (Y ≃ₜ f ⁻¹' {(0 : ℝ)}) := by
  obtain ⟨ψ, hψ⟩ := h
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have ht : ∀ x : ↥(f ⁻¹' Ioo (-1 : ℝ) 1), f x.1 = 0 ↔ (g x).2 = ψ.symm ⟨0, h0⟩ := fun x => by
    rw [hψ x]
    constructor
    · intro hx
      rw [← ψ.symm_apply_apply (g x).2]
      exact congrArg ψ.symm (Subtype.ext hx)
    · intro hx
      rw [hx, ψ.apply_symm_apply]
  have hmem : ∀ x : f ⁻¹' {(0 : ℝ)}, f x.1 ∈ Ioo (-1 : ℝ) 1 := fun x => by
    rw [show f x.1 = 0 from x.2]
    exact h0
  refine ⟨
    { toFun := fun y => ⟨(g.symm (y, ψ.symm ⟨0, h0⟩)).1,
        (ht _).2 (by rw [g.apply_symm_apply])⟩
      invFun := fun x => (g ⟨x.1, hmem x⟩).1
      left_inv := fun y => congrArg Prod.fst (g.apply_symm_apply (y, ψ.symm ⟨0, h0⟩))
      right_inv := fun x => by
        refine Subtype.ext ?_
        have h1 : ((g ⟨x.1, hmem x⟩).1, ψ.symm ⟨0, h0⟩) = g ⟨x.1, hmem x⟩ :=
          Prod.ext rfl ((ht ⟨x.1, hmem x⟩).1 x.2).symm
        exact (congrArg (fun z => (g.symm z).1) h1).trans
          (congrArg Subtype.val (g.symm_apply_apply ⟨x.1, hmem x⟩))
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · exact Continuous.subtype_mk (continuous_subtype_val.comp
      (g.symm.continuous.comp (continuous_id.prodMk continuous_const))) _
  · exact continuous_fst.comp (g.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))

/-- In a collar-gluing with a trivialised collar the space `Y` is a manifold with corners of
dimension one: it is the level set over `0`. -/
theorem IsCollarTrivialization.isManifoldWithCorners {f : C(M, ℝ)} {Y : Type*}
    [TopologicalSpace Y] {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ} (hf : M.IsCollarGluing f)
    (h : M.IsCollarTrivialization f g) : IsManifoldWithCorners 1 Y := by
  obtain ⟨e⟩ := IsCollarTrivialization.nonempty_homeomorph_levelSet M h
  exact IsManifoldWithCorners.of_homeomorph hf.2.1 e.symm

/-- The notion of the source is given back: a function with values in `[-1, 1]` that has a
trivialisation of its collar along a manifold with corners of dimension one is a collar-gluing,
along a copy of that manifold. -/
theorem IsCollarTrivialization.isCollarGluing {f : C(M, ℝ)} {Y : Type*} [TopologicalSpace Y]
    {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ} (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (hY : IsManifoldWithCorners 1 Y) (h : M.IsCollarTrivialization f g) :
    M.IsCollarGluing f := by
  obtain ⟨e⟩ := IsCollarTrivialization.nonempty_homeomorph_levelSet M h
  obtain ⟨ψ, hψ⟩ := h
  refine isCollarGluing_of_homeomorph M f hf (IsManifoldWithCorners.of_homeomorph hY e)
    (g.trans ((Homeomorph.prodComm _ _).trans (ψ.toHomeomorph.prodCongr e))) fun x => ?_
  exact (hψ x).symm

/-- Non-example: the composite of a trivialisation of a non-empty collar with the reflection of
the line is not a trivialisation: the two sides of the collar may not be exchanged. -/
theorem IsCollarTrivialization.not_isCollarTrivialization_neg {f : C(M, ℝ)} {Y : Type*}
    [TopologicalSpace Y] [Nonempty Y] {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ}
    (h : M.IsCollarTrivialization f g) :
    ¬ M.IsCollarTrivialization f
      (g.trans ((Homeomorph.refl Y).prodCongr (Homeomorph.neg ℝ))) := by
  intro h'
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h0 := (IsCollarTrivialization.apply_lt_iff M h (g.symm (y, 0)) (g.symm (y, 1))).2
    (by rw [g.apply_symm_apply, g.apply_symm_apply]; exact zero_lt_one)
  have h1 := (IsCollarTrivialization.apply_lt_iff M h' (g.symm (y, 0)) (g.symm (y, 1))).1 h0
  have h2 : -(0 : ℝ) < -1 := by
    simpa [Homeomorph.trans_apply, g.apply_symm_apply] using h1
  norm_num at h2

/-- The coordinate of the line may be changed by any increasing bijection, such as a translation:
the collar keeps its trivialisation. -/
theorem IsCollarTrivialization.trans_orderIso {f : C(M, ℝ)} {Y : Type*} [TopologicalSpace Y]
    {g : ↥(f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ} (h : M.IsCollarTrivialization f g) (e : ℝ ≃o ℝ) :
    M.IsCollarTrivialization f (g.trans ((Homeomorph.refl Y).prodCongr e.toHomeomorph)) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨e.symm.trans ψ, fun x => (hψ x).trans ?_⟩
  change (ψ (g x).2 : ℝ) = ψ (e.symm (e (g x).2))
  rw [OrderIso.symm_apply_apply]

/-- The homeomorphism from the collar of the clamped coordinate of a product `M₀ × ℝ` onto
`M₀ × ℝ` that stretches the open interval `(-1, 1)` to the line. -/
noncomputable def collarHomeo {M₀ : Type*} [TopologicalSpace M₀] (e : M ≃ₜ M₀ × ℝ) :
    ↥((clampSnd M₀).comp (e : C(M, M₀ × ℝ)) ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ M₀ × ℝ where
  toFun x := ((e x.1).1, (orderIsoIooNegOneOne ℝ).symm ⟨(e x.1).2, (clamp_mem_Ioo_iff _).1 x.2⟩)
  invFun q := ⟨e.symm (q.1, (orderIsoIooNegOneOne ℝ q.2 : ℝ)), (clamp_mem_Ioo_iff _).2 (by
    change (e (e.symm (q.1, (orderIsoIooNegOneOne ℝ q.2 : ℝ)))).2 ∈ Ioo (-1 : ℝ) 1
    rw [e.apply_symm_apply]
    exact (orderIsoIooNegOneOne ℝ q.2).2)⟩
  left_inv x := by
    refine Subtype.ext ?_
    change e.symm ((e x.1).1, ((orderIsoIooNegOneOne ℝ) ((orderIsoIooNegOneOne ℝ).symm
      ⟨(e x.1).2, (clamp_mem_Ioo_iff _).1 x.2⟩) : ℝ)) = x.1
    rw [OrderIso.apply_symm_apply]
    exact e.symm_apply_apply x.1
  right_inv q := by
    refine Prod.ext ?_ ?_
    · change (e (e.symm (q.1, (orderIsoIooNegOneOne ℝ q.2 : ℝ)))).1 = q.1
      rw [e.apply_symm_apply]
    · change (orderIsoIooNegOneOne ℝ).symm
        ⟨(e (e.symm (q.1, (orderIsoIooNegOneOne ℝ q.2 : ℝ)))).2, _⟩ = q.2
      simp only [e.apply_symm_apply, Subtype.coe_eta, OrderIso.symm_apply_apply]
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact (orderIsoIooNegOneOne ℝ).symm.continuous.comp
      (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp (Continuous.prodMk (by fun_prop) ?_)) _
    exact continuous_subtype_val.comp ((orderIsoIooNegOneOne ℝ).continuous.comp continuous_snd)

/-- Example: for a surface homeomorphic to a product `M₀ × ℝ`, cut by the clamped coordinate
of the line, the homeomorphism of the collar onto `M₀ × ℝ` that stretches the interval is a
trivialisation of the collar. -/
theorem isCollarTrivialization_collarHomeo {M₀ : Type*} [TopologicalSpace M₀]
    (e : M ≃ₜ M₀ × ℝ) :
    M.IsCollarTrivialization ((clampSnd M₀).comp e) (collarHomeo M e) :=
  ⟨orderIsoIooNegOneOne ℝ, fun x => by
    change max (-1 : ℝ) (min (e x.1).2 1) = ((orderIsoIooNegOneOne ℝ)
      ((orderIsoIooNegOneOne ℝ).symm ⟨(e x.1).2, (clamp_mem_Ioo_iff _).1 x.2⟩) : ℝ)
    rw [OrderIso.apply_symm_apply]
    exact clamp_eq_self ((clamp_mem_Ioo_iff _).1 x.2)⟩

/-! ### The plane -/

/-- Every collar-gluing has a trivialisation of its collar: the bundle over the open interval
is trivial, since a locally trivial map to the line is a trivial bundle, so that the collar is
the product of the level set over `0` with the line, the function increasing along the
line. -/
theorem IsCollarGluing.exists_isCollarTrivialization {f : C(M, ℝ)} (h : M.IsCollarGluing f) :
    ∃ g : M.collar h ≃ₜ (f ⁻¹' {(0 : ℝ)}) × ℝ, M.IsCollarTrivialization f g := by
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let σ : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := ψ.symm.toHomeomorph
  have hloc : ∀ b : ℝ, ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)})
      (σ ∘ (Ioo (-1 : ℝ) 1).restrictPreimage f), b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := h.2.2 (σ.symm b)
    exact ⟨e.homeomorphComp σ, he⟩
  obtain ⟨φ, hφ⟩ := Bundle.Trivialization.exists_homeomorph_of_forall_exists_mem_baseSet hloc
  refine ⟨φ.trans (Homeomorph.prodComm _ _), ψ, fun x => ?_⟩
  change f x.1 = ψ (φ x).1
  rw [hφ x]
  change f x.1 = ψ (ψ.symm ((Ioo (-1 : ℝ) 1).restrictPreimage f x))
  rw [OrderIso.apply_symm_apply]
  rfl

/-- There are finitely many real numbers of absolute value `2`. -/
theorem finite_abs_eq_two : Finite {t : ℝ // |t| = 2} := by
  have h : {t : ℝ | |t| = 2} ⊆ ({2, -2} : Set ℝ) := fun t ht => by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ht with h | h <;> simp [h]
  exact (Set.Finite.subset (by simp) h).to_subtype

/-- The two-point space of the real numbers of absolute value `2` is a manifold with corners
of dimension zero. -/
theorem isManifoldWithCorners_abs_eq_two : IsManifoldWithCorners 0 {t : ℝ // |t| = 2} :=
  haveI := finite_abs_eq_two
  isManifoldWithCorners_of_isManifold
    (IsCollarGluing.isManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩)

/-- The function `max (-1) (min (|t| - 2) 1)` of the second coordinate `t` of a surface with
coordinates in the plane: it is `-1` on the strip `|t| ≤ 1` and `1` where `|t| ≥ 3`. -/
noncomputable def clampAbs (e : M ≃ₜ ℝ × ℝ) : C(M, ℝ) :=
  ⟨fun x => max (-1) (min (|(e x).2| - 2) 1), by fun_prop⟩

/-- Example with a disconnected collar.  A surface with coordinates `(a, t)` in the plane is
the collar-gluing of the strip `|t| < 3` and of the two half-planes `|t| > 1` along the two
strips `1 < |t| < 3`: the function `max (-1) (min (|t| - 2) 1)` is a collar-gluing, whose
level set over `0` is the pair of lines `|t| = 2`.  This gluing is not a product with the
line. -/
theorem isCollarGluing_clampAbs (e : M ≃ₜ ℝ × ℝ) : M.IsCollarGluing (clampAbs M e) := by
  have h0 : ∀ x : M, clampAbs M e x = 0 ↔ |(e x).2| = 2 := fun x =>
    (clamp_eq_zero_iff _).trans sub_eq_zero
  have hI : ∀ x : M, clampAbs M e x ∈ Ioo (-1 : ℝ) 1 ↔ |(e x).2| - 2 ∈ Ioo (-1 : ℝ) 1 :=
    fun x => clamp_mem_Ioo_iff _
  have hpos : ∀ x : clampAbs M e ⁻¹' Ioo (-1 : ℝ) 1, 0 < |(e x.1).2| := fun x => by
    have := ((hI x.1).1 x.2).1
    linarith
  refine isCollarGluing_of_homeomorph M _ (fun x => clamp_mem_Icc _) ?_
    { toFun := fun x => (⟨|(e x.1).2| - 2, (hI x.1).1 x.2⟩,
        ⟨e.symm ((e x.1).1, 2 * (e x.1).2 / |(e x.1).2|), (h0 _).2 (by
          rw [e.apply_symm_apply, abs_div, abs_mul, abs_abs, abs_two,
            mul_div_assoc, div_self (hpos x).ne', mul_one])⟩)
      invFun := fun q => ⟨e.symm ((e q.2.1).1, (e q.2.1).2 / 2 * (q.1.1 + 2)), (hI _).2 (by
        have hq := (h0 q.2.1).1 q.2.2
        have h2 : (0 : ℝ) < q.1.1 + 2 := by linarith [q.1.2.1]
        rw [e.apply_symm_apply, abs_mul, abs_div, hq, abs_two, div_self (by norm_num), one_mul,
          abs_of_pos h2, add_sub_cancel_right]
        exact q.1.2)⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := by fun_prop } ?_
  · have := finite_abs_eq_two
    refine IsManifoldWithCorners.of_homeomorph
      (IsManifoldWithCorners.prod_real isManifoldWithCorners_abs_eq_two)
      { toFun := fun p => ⟨e.symm (p.2, p.1.1), (h0 _).2 (by rw [e.apply_symm_apply]; exact p.1.2)⟩
        invFun := fun x => (⟨(e x.1).2, (h0 x.1).1 x.2⟩, (e x.1).1)
        left_inv := fun p => by simp
        right_inv := fun x => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · rintro ⟨x, hx⟩
    refine Subtype.ext ?_
    have hp : 0 < |(e x).2| := hpos ⟨x, hx⟩
    change e.symm ((e (e.symm ((e x).1, 2 * (e x).2 / |(e x).2|))).1,
      (e (e.symm ((e x).1, 2 * (e x).2 / |(e x).2|))).2 / 2 * (|(e x).2| - 2 + 2)) = x
    rw [e.apply_symm_apply]
    have h : 2 * (e x).2 / |(e x).2| / 2 * (|(e x).2| - 2 + 2) = (e x).2 := by
      field_simp
      ring
    rw [h]
    exact e.symm_apply_apply x
  · rintro ⟨r, ⟨y, hy⟩⟩
    have hq : |(e y).2| = 2 := (h0 y).1 hy
    have h2 : (0 : ℝ) < r.1 + 2 := by linarith [r.2.1]
    have habs : |(e y).2 / 2 * (r.1 + 2)| = r.1 + 2 := by
      rw [abs_mul, abs_div, hq, abs_two, div_self (by norm_num), one_mul, abs_of_pos h2]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change |(e (e.symm ((e y).1, (e y).2 / 2 * (r.1 + 2)))).2| - 2 = r.1
      rw [e.apply_symm_apply, habs, add_sub_cancel_right]
    · change e.symm ((e (e.symm ((e y).1, (e y).2 / 2 * (r.1 + 2)))).1,
        2 * (e (e.symm ((e y).1, (e y).2 / 2 * (r.1 + 2)))).2 /
          |(e (e.symm ((e y).1, (e y).2 / 2 * (r.1 + 2)))).2|) = y
      rw [e.apply_symm_apply, habs]
      have h : 2 * ((e y).2 / 2 * (r.1 + 2)) / (r.1 + 2) = (e y).2 := by
        field_simp
      rw [h]
      exact e.symm_apply_apply y
  · refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (e.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
        fun x => (hpos x).ne'))) _)
  · rintro ⟨x, hx⟩
    exact (clamp_eq_self ((hI x).1 hx)).symm

/-- The level set over `0` of this collar-gluing is not connected: it is the pair of lines
`|t| = 2`, so that the collar, its product with the line, consists of two strips. -/
theorem not_isPreconnected_levelSet_clampAbs (e : M ≃ₜ ℝ × ℝ) :
    ¬ IsPreconnected (clampAbs M e ⁻¹' {(0 : ℝ)}) := by
  intro h
  have h0 : ∀ x : M, clampAbs M e x = 0 ↔ |(e x).2| = 2 := fun x =>
    (clamp_eq_zero_iff _).trans sub_eq_zero
  have himg := h.image (fun x => (e x).2)
    (by fun_prop : Continuous fun x : M => (e x).2).continuousOn
  have hmem : ∀ t : ℝ, |t| = 2 →
      t ∈ (fun x => (e x).2) '' (clampAbs M e ⁻¹' {(0 : ℝ)}) := fun t ht =>
    ⟨e.symm (0, t), (h0 _).2 (by rw [e.apply_symm_apply]; exact ht),
      congrArg Prod.snd (e.apply_symm_apply (0, t))⟩
  obtain ⟨x, hx, hx0⟩ := himg.Icc_subset (hmem (-2) (by norm_num)) (hmem 2 (by norm_num))
    (show (0 : ℝ) ∈ Icc (-2 : ℝ) 2 by constructor <;> norm_num)
  have h2 := (h0 x).1 hx
  rw [show (e x).2 = 0 from hx0] at h2
  norm_num at h2

/-- Example: the plane is the collar-gluing of the strip `|y| < 3` and of the two half-planes
`|y| > 1` along the two strips `1 < |y| < 3`. -/
theorem isCollarGluing_clampAbs_plane (s : Bool) :
    (Surface.plane.{u} s).IsCollarGluing (clampAbs _ (Surface.planeHomeo s)) :=
  isCollarGluing_clampAbs _ _

/-- Example: the plane is the collar-gluing of the half-planes `y < 1` and `y > -1` along the
strip `-1 < y < 1`, by the clamped second coordinate. -/
theorem isCollarGluing_plane (s : Bool) :
    (Surface.plane.{u} s).IsCollarGluing ((clampSnd ℝ).comp (Surface.planeHomeo s)) :=
  isCollarGluing_clampSnd_comp _ isManifoldWithCorners_real (Surface.planeHomeo s)

/-- Example: the strip `-1 < y < 1` of the plane is trivialised by stretching the interval. -/
theorem isCollarTrivialization_plane (s : Bool) :
    (Surface.plane.{u} s).IsCollarTrivialization ((clampSnd ℝ).comp (Surface.planeHomeo s))
      (collarHomeo _ (Surface.planeHomeo s)) :=
  isCollarTrivialization_collarHomeo _ (Surface.planeHomeo s)

/-- Non-example: the second coordinate of the plane is not a collar-gluing: it leaves
`[-1, 1]`. -/
theorem not_isCollarGluing_plane_snd (s : Bool) :
    ¬ (Surface.plane.{u} s).IsCollarGluing
      (ContinuousMap.snd.comp (Surface.planeHomeo s : C(Surface.plane.{u} s, ℝ × ℝ))) :=
  not_isCollarGluing_of_lt (x := (Surface.planeHomeo.{u} s).symm (0, 2)) _ (by
    change 1 < ((Surface.planeHomeo.{u} s) ((Surface.planeHomeo.{u} s).symm ((0 : ℝ), (2 : ℝ)))).2
    rw [Homeomorph.apply_symm_apply]
    norm_num)

/-! ### The torus, glued from two cylinders -/

/-- The product of a finite discrete space with a manifold with corners is a manifold with
corners of the same dimension: finitely many disjoint copies of it. -/
theorem IsManifoldWithCorners.discrete_prod {n : ℕ} {Y : Type*} [TopologicalSpace Y] (D : Type*)
    [TopologicalSpace D] [DiscreteTopology D] [Finite D] (h : IsManifoldWithCorners n Y) :
    IsManifoldWithCorners n (D × Y) := by
  have := h.1
  have := h.2.1
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨k, l, φ, hkl, hp⟩ := h.2.2 p.2
  exact ⟨k, l,
    { toFun := fun q => φ q.2
      invFun := fun z => (p.1, φ.symm z)
      source := {p.1} ×ˢ φ.source
      target := φ.target
      map_source' := fun q hq => φ.map_source hq.2
      map_target' := fun z hz => ⟨rfl, φ.map_target hz⟩
      left_inv' := fun q hq => Prod.ext (Eq.symm hq.1) (φ.left_inv hq.2)
      right_inv' := fun z hz => φ.right_inv hz
      open_source := (isOpen_discrete _).prod φ.open_source
      open_target := φ.open_target
      continuousOn_toFun := φ.continuousOn.comp continuousOn_snd fun q hq => hq.2
      continuousOn_invFun := continuousOn_const.prodMk φ.continuousOn_symm },
    hkl, ⟨rfl, hp⟩⟩

/-- The preimage of a set of values under a function of the first coordinate of a surface
with coordinates in a product `N × L` is the product of its preimage in `N` with `L`. -/
def preimageFstHomeo {N L : Type*} [TopologicalSpace N] [TopologicalSpace L] (g : C(N, ℝ))
    (e : M ≃ₜ N × L) (S : Set ℝ) :
    ((g.comp (ContinuousMap.fst.comp (e : C(M, N × L)))) ⁻¹' S) ≃ₜ (g ⁻¹' S) × L where
  toFun x := (⟨(e x.1).1, x.2⟩, (e x.1).2)
  invFun q := ⟨e.symm (q.1.1, q.2), by
    change g (e (e.symm (q.1.1, q.2))).1 ∈ S
    rw [e.apply_symm_apply]
    exact q.1.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (e (e.symm (q.1.1, q.2))).1 = q.1.1
      rw [e.apply_symm_apply]
    · change (e (e.symm (q.1.1, q.2))).2 = q.2
      rw [e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product of a collar-gluing of a curve with a curve.  Let `g` be a function on a space
`N` with values in `[-1, 1]` whose restriction over `(-1, 1)` is globally the product with its
level set over `0`, and let `L` be a space whose product with that level set is a manifold
with corners of dimension one.  On a surface with coordinates in `N × L`, the function `g` of
the first coordinate is a collar-gluing. -/
theorem isCollarGluing_comp_fst {N L : Type*} [TopologicalSpace N] [TopologicalSpace L]
    (g : C(N, ℝ)) (hg : ∀ y, g y ∈ Icc (-1 : ℝ) 1)
    (τ : (g ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × (g ⁻¹' {(0 : ℝ)}))
    (hτ : ∀ y, ((τ y).1 : ℝ) = g y)
    (hL : IsManifoldWithCorners 1 ((g ⁻¹' {(0 : ℝ)}) × L)) (e : M ≃ₜ N × L) :
    M.IsCollarGluing (g.comp (ContinuousMap.fst.comp (e : C(M, N × L)))) :=
  isCollarGluing_of_homeomorph M _ (fun x => hg (e x).1)
    (IsManifoldWithCorners.of_homeomorph hL (preimageFstHomeo M g e {0}).symm)
    ((preimageFstHomeo M g e (Ioo (-1 : ℝ) 1)).trans
      ((τ.prodCongr (Homeomorph.refl L)).trans
        ((Homeomorph.prodAssoc _ _ _).trans
          ((Homeomorph.refl _).prodCongr (preimageFstHomeo M g e {0}).symm))))
    fun x => hτ ⟨(e x.1).1, x.2⟩

/-- The torus `ℝ² / ℤ²`, as a surface, is homeomorphic to the product of two circles by its
two coordinates. -/
noncomputable def torusHomeo :
    (s : Bool) → (Surface.torus s ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
  | true => Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)
  | false => Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)

/-- The height of the first coordinate of the torus: the function `4 ‖θ₁‖ - 1` of the point
`(θ₁, θ₂)` of `ℝ² / ℤ²`. -/
noncomputable def torusHeight (s : Bool) : C(Surface.torus s, ℝ) :=
  circleHeight.comp (ContinuousMap.fst.comp
    (torusHomeo s : C(Surface.torus s, AddCircle (1 : ℝ) × AddCircle (1 : ℝ))))

/-- The level set over `0` of the height of the circle consists of two points. -/
theorem finite_circleHeight_zero : Finite (circleHeight ⁻¹' {(0 : ℝ)}) := by
  rw [circleHeight_preimage_zero]
  infer_instance

/-- Example (the collar-gluing of the circle by its two hemispheres, times a circle).  The
torus is the collar-gluing of two open cylinders along two open cylinders: the height of its
first coordinate is a collar-gluing. -/
theorem isCollarGluing_torusHeight (s : Bool) :
    (Surface.torus s).IsCollarGluing (torusHeight s) :=
  have := finite_circleHeight_zero
  isCollarGluing_comp_fst _ circleHeight circleHeight_mem_Icc circleHeightHomeomorph
    circleHeightHomeomorph_fst
    (IsManifoldWithCorners.discrete_prod _ isManifoldWithCorners_addCircle) (torusHomeo s)

/-- The two pieces of this gluing are the complements of the circles `θ₁ = 1/2` and `θ₁ = 0`,
two open cylinders, and the level set over `0` consists of the two circles `θ₁ = 1/4` and
`θ₁ = -1/4`. -/
theorem torusHeight_preimage (s : Bool) :
    torusHeight s ⁻¹' Ico (-1 : ℝ) 1 =
        {x | (torusHomeo s x).1 ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} ∧
      torusHeight s ⁻¹' Ioc (-1 : ℝ) 1 = {x | (torusHomeo s x).1 ≠ 0} ∧
      torusHeight s ⁻¹' {(0 : ℝ)} =
        {x | (torusHomeo s x).1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∨
          (torusHomeo s x).1 = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ))} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact Set.ext_iff.1 circleHeight_preimage_Ico (torusHomeo s x).1
  · ext x
    exact Set.ext_iff.1 circleHeight_preimage_Ioc (torusHomeo s x).1
  · ext x
    exact Set.ext_iff.1 circleHeight_preimage_zero (torusHomeo s x).1

/-- The complement of a point of the circle `ℝ / ℤ` is connected: an open arc. -/
theorem isConnected_compl_singleton_addCircle (y : AddCircle (1 : ℝ)) :
    IsConnected ({y}ᶜ : Set (AddCircle (1 : ℝ))) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h : ({((a : ℝ) : AddCircle (1 : ℝ))}ᶜ : Set (AddCircle (1 : ℝ))) =
      (fun r : ℝ => (r : AddCircle (1 : ℝ))) '' Ioo a (a + 1) := by
    ext z
    constructor
    · intro hz
      obtain ⟨r, hr, rfl⟩ : z ∈ (fun r : ℝ => (r : AddCircle (1 : ℝ))) '' Ico a (a + 1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ z
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hz (by rw [h]; rfl), hr.2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩ h
      have h' : r = a := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨hr.1.le, hr.2⟩ ⟨le_refl a, by linarith⟩).1 h
      exact hr.1.ne' h'
  rw [h]
  exact (isConnected_Ioo (by linarith)).image _
    (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- The two pieces of the collar-gluing of the torus by the height of its first coordinate
are connected. -/
theorem isConnected_torusHeight_preimage (s : Bool) :
    IsConnected (torusHeight s ⁻¹' Ico (-1 : ℝ) 1) ∧
      IsConnected (torusHeight s ⁻¹' Ioc (-1 : ℝ) 1) := by
  have h : ∀ y : AddCircle (1 : ℝ),
      IsConnected {x : Surface.torus s | (torusHomeo s x).1 ≠ y} := fun y => by
    have h' : {x : Surface.torus s | (torusHomeo s x).1 ≠ y} = torusHomeo s ⁻¹'
        (({y}ᶜ : Set (AddCircle (1 : ℝ))) ×ˢ (univ : Set (AddCircle (1 : ℝ)))) := by
      ext x
      simp
    rw [h', Homeomorph.isConnected_preimage]
    have : ConnectedSpace (AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.mk_surjective).connectedSpace continuous_quotient_mk'
    exact (isConnected_compl_singleton_addCircle y).prod isConnected_univ
  rw [(torusHeight_preimage s).1, (torusHeight_preimage s).2.1]
  exact ⟨h _, h _⟩

/-- The level set over `0` of this collar-gluing, the two circles `θ₁ = 1/4` and `θ₁ = -1/4`,
is not connected, and neither is the collar, its product with the line: unlike the plane, the
torus is glued from two connected pieces along an overlap with two components, as the circle
is from its two hemispheres. -/
theorem not_isPreconnected_levelSet_torusHeight (s : Bool) :
    ¬ IsPreconnected (torusHeight s ⁻¹' {(0 : ℝ)}) := by
  rw [(torusHeight_preimage s).2.2]
  intro h
  have hne : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠ ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
      (by constructor <;> norm_num) (by constructor <;> norm_num)]
    norm_num
  have hc : Continuous fun x : Surface.torus s => (torusHomeo s x).1 := by fun_prop
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h
      {x | (torusHomeo s x).1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))}
      {x | (torusHomeo s x).1 = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ))}
      (isClosed_singleton.preimage hc) (isClosed_singleton.preimage hc) (fun x hx => hx)
      (by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun _ h1 h2 => hne (h1.symm.trans h2)) with h' | h'
  · have := h' (a := (torusHomeo s).symm (((-1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0))
      (Or.inr (by rw [Homeomorph.apply_symm_apply]))
    rw [mem_ofPred_eq, Homeomorph.apply_symm_apply] at this
    exact hne this.symm
  · have := h' (a := (torusHomeo s).symm (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0))
      (Or.inl (by rw [Homeomorph.apply_symm_apply]))
    rw [mem_ofPred_eq, Homeomorph.apply_symm_apply] at this
    exact hne this

/-- The collar of a collar-gluing is connected only if the level set over `0` is: the collar
is the product of the level set with the line. -/
theorem IsCollarGluing.isPreconnected_levelSet {f : C(M, ℝ)} (h : M.IsCollarGluing f)
    (hc : PreconnectedSpace (M.collar h)) : IsPreconnected (f ⁻¹' {(0 : ℝ)}) := by
  obtain ⟨g, -⟩ := IsCollarGluing.exists_isCollarTrivialization M h
  have hsurj : Function.Surjective fun x : M.collar h => (g x).1 := fun y =>
    ⟨g.symm (y, 0), congrArg Prod.fst (g.apply_symm_apply (y, 0))⟩
  have hcont : Continuous fun x : M.collar h => (g x).1 := by fun_prop
  have := isPreconnected_univ.image _ hcont.continuousOn
  rw [image_univ, hsurj.range_eq] at this
  exact isPreconnected_iff_preconnectedSpace.2 ⟨this⟩

/-- The collar-gluing of the plane by the function `max (-1) (min (|y| - 2) 1)` has a level set
over `0` that is not connected, and so its collar is not connected either: the two strips
`1 < |y| < 3`. -/
theorem not_preconnectedSpace_collar_clampAbs (e : M ≃ₜ ℝ × ℝ) :
    M.IsCollarGluing (clampAbs M e) ∧ ¬ IsPreconnected (clampAbs M e ⁻¹' {(0 : ℝ)}) ∧
      ¬ PreconnectedSpace (M.collar (isCollarGluing_clampAbs M e)) :=
  ⟨isCollarGluing_clampAbs M e, not_isPreconnected_levelSet_clampAbs M e, fun hc =>
    not_isPreconnected_levelSet_clampAbs M e
      (IsCollarGluing.isPreconnected_levelSet M (isCollarGluing_clampAbs M e) hc)⟩

/-- Example (the source's collar-gluing of the circle by its two hemispheres, in the form it
takes on a surface).  The torus `ℝ² / ℤ²` is the collar-gluing of two connected pieces, the
open cylinders where the first coordinate is not `1/2` and where it is not `0`, and the level
set over `0`, the two circles where the first coordinate is `1/4` or `-1/4`, is not
connected. -/
theorem isCollarGluing_torusHeight_isConnected (s : Bool) :
    (Surface.torus s).IsCollarGluing (torusHeight s) ∧
      IsConnected (torusHeight s ⁻¹' Ico (-1 : ℝ) 1) ∧
      IsConnected (torusHeight s ⁻¹' Ioc (-1 : ℝ) 1) ∧
      ¬ IsPreconnected (torusHeight s ⁻¹' {(0 : ℝ)}) :=
  ⟨isCollarGluing_torusHeight s, (isConnected_torusHeight_preimage s).1,
    (isConnected_torusHeight_preimage s).2, not_isPreconnected_levelSet_torusHeight s⟩

/-- The collar of this gluing of the torus consists of the points whose first coordinate is
neither `0` nor `1/2`: two open cylinders. -/
theorem mem_range_val_collar_torusHeight_iff (s : Bool) (x : Surface.torus s) :
    x ∈ range (fun y : (Surface.torus s).collar (isCollarGluing_torusHeight s) =>
        (y.1 : Surface.torus s)) ↔
      (torusHomeo s x).1 ≠ 0 ∧ (torusHomeo s x).1 ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  (mem_range_val_collar_iff _ (isCollarGluing_torusHeight s) x).trans
    ((neg_one_lt_circleHeight_iff _).and (circleHeight_lt_one_iff _))

/-- The collar of this gluing of the torus is not connected, although both pieces are: it is
the product of two circles with the line. -/
theorem not_preconnectedSpace_collar_torusHeight (s : Bool) :
    ¬ PreconnectedSpace ((Surface.torus s).collar (isCollarGluing_torusHeight s)) := fun hc =>
  not_isPreconnected_levelSet_torusHeight s
    (IsCollarGluing.isPreconnected_levelSet _ (isCollarGluing_torusHeight s) hc)

/-- The source's example and its surface form, side by side.  The height function `4 ‖θ‖ - 1`
is a collar-gluing of the circle `ℝ / ℤ`, a manifold of dimension one: the circle glued from
its two hemispheres.  A circle is not a surface; on the torus, the same function of the first
coordinate is a collar-gluing of the surface. -/
theorem isCollarGluing_circleHeight_torusHeight (s : Bool) :
    FactorizationHomology.IsCollarGluing 1 circleHeight ∧
      (Surface.torus s).IsCollarGluing (torusHeight s) ∧
      ∀ x : Surface.torus s, torusHeight s x = circleHeight (torusHomeo s x).1 :=
  ⟨isCollarGluing_circleHeight.1, isCollarGluing_torusHeight s, fun _ => rfl⟩

end CollarGluings

end SurfaceExcisionSanity

end FactorizationHomology
