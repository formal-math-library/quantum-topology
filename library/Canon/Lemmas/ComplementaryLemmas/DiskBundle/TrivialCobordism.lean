import Canon.Lemmas.ComplementaryLemmas.BallTimesFaces
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TrivialMetric

/-!
# The manifold between two trivial disk bundles

For a closed manifold `B` and a manifold `S` diffeomorphic to `B`, the manifold `B × [0, 1] × D⁴`
has three faces: the trivial disk bundle over `B`, the product of the sphere `∂D⁴` with
`B × [0, 1]`, and the product of the disk with `S`.

## Main definitions and results

* `ComplementaryLemmas.TrivialCobordism.Filling`: the manifold `B × [0, 1] × D⁴`.
* `ComplementaryLemmas.TrivialCobordism.range_union`: the three faces make up the boundary.
-/

open Function Manifold Module Set Metric Topology FoamCat
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

namespace BallTimes

variable (m : ℕ) {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanQuadrant m) C]

/-- The coordinates of a point of the product are determined by the point. -/
theorem mk_inj {y y' : C} {x x' : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    mk m y x = mk m y' x' ↔ y = y' ∧ x = x' := by
  refine ⟨fun h ↦ ⟨congrArg (QuadrantProduct.fst m 4) h, ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  exact UnitBall.injOn_retract (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hx')
    (congrArg (QuadrantProduct.snd m 4) h)

/-- Every point of the product has coordinates. -/
theorem exists_mk_eq (p : BallTimes m C) :
    ∃ (y : C) (x : EuclideanSpace ℝ (Fin 4)), ‖x‖ ≤ 1 ∧ mk m y x = p := by
  obtain ⟨x, hx, h⟩ := UnitBall.image_retract.ge (mem_univ (show UnitBall.Pt from
    (ModelChange.equiv _ UnitBall.Pt (chartAt_mem_source_halfSpaceQuadrant 4 _)).symm
      (QuadrantProduct.snd m 4 p)))
  refine ⟨QuadrantProduct.fst m 4 p, x, mem_closedBall_zero_iff.1 hx, ?_⟩
  rw [mk, h]
  rfl

/-- The point of the product depends continuously on its coordinates. -/
theorem continuous_mk [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ C] :
    Continuous fun p : C × EuclideanSpace ℝ (Fin 4) ↦ mk m p.1 p.2 :=
  (diffeomorph m C).continuous.comp (continuous_id.prodMap UnitBall.continuous_retract)

end BallTimes

namespace TrivialCobordism

variable (k : ℕ) (B : Type*) [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

/-- The manifold `B × [0, 1] × D⁴`. -/
def Filling : Type _ :=
  BallTimes (k + 1) (Cylinder k B)

instance : TopologicalSpace (Filling k B) :=
  inferInstanceAs (TopologicalSpace (BallTimes (k + 1) (Cylinder k B)))

instance : ChartedSpace (EuclideanQuadrant (k + 5)) (Filling k B) :=
  inferInstanceAs (ChartedSpace (EuclideanQuadrant (k + 1 + 4)) (BallTimes (k + 1) (Cylinder k B)))

instance [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ B] :
    IsManifold (modelWithCornersEuclideanQuadrant (k + 5)) ∞ (Filling k B) :=
  inferInstanceAs (IsManifold (modelWithCornersEuclideanQuadrant (k + 1 + 4)) ∞
    (BallTimes (k + 1) (Cylinder k B)))

instance [CompactSpace B] : CompactSpace (Filling k B) :=
  inferInstanceAs (CompactSpace (BallTimes (k + 1) (Cylinder k B)))

instance [T2Space B] : T2Space (Filling k B) :=
  inferInstanceAs (T2Space (BallTimes (k + 1) (Cylinder k B)))

/-- The trivial disk bundle over `B`. -/
abbrev bundle : _root_.DiskBundle (modelWithCornersEuclideanQuadrant k) B 4 :=
  DiskBundle.trivial (modelWithCornersEuclideanQuadrant k) B 4

variable {B}

/-- The trivial disk bundle over `B`, in the manifold `B × [0, 1] × D⁴`. -/
def bundleFace (x : (bundle k B).toFiberBundleCore.TotalSpace) : Filling k B :=
  BallTimes.mk (k + 1) (Cylinder.mk k x.proj 1) x.2

/-- The product of the sphere `∂D⁴` with `B × [0, 1]`, in the manifold `B × [0, 1] × D⁴`. -/
def sideFace (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Cylinder k B) : Filling k B :=
  BallTimes.mk (k + 1) p.2 p.1

variable {S : Type*} (ψ : S → B)

/-- The product of the disk with the manifold `S`, in the manifold `B × [0, 1] × D⁴`. -/
def ballFace (p : EuclideanSpace ℝ (Fin 4) × S) : Filling k B :=
  BallTimes.mk (k + 1) (Cylinder.mk k (ψ p.2) 0) p.1

/-- The disk bundle meets the product of the sphere with `B × [0, 1]` in `∂D⁴ × B`. -/
theorem bundleFace_eq_sideFace_iff {x : (bundle k B).toFiberBundleCore.TotalSpace}
    (hx : ‖(show EuclideanSpace ℝ (Fin 4) from x.2)‖ ≤ 1)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {y : Cylinder k B} :
    bundleFace k x = sideFace k (u, y) ↔
      (show EuclideanSpace ℝ (Fin 4) from x.2) = u ∧ Cylinder.mk k x.proj 1 = y :=
  (BallTimes.mk_inj (k + 1) hx (mem_sphere_zero_iff_norm.1 u.2).le).trans and_comm

/-- The product of the disk with `S` meets the product of the sphere with `B × [0, 1]` in
`∂D⁴ × S`. -/
theorem ballFace_eq_sideFace_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) {s : S}
    {u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {y : Cylinder k B} :
    ballFace k ψ (x, s) = sideFace k (u, y) ↔ x = u ∧ Cylinder.mk k (ψ s) 0 = y :=
  (BallTimes.mk_inj (k + 1) hx (mem_sphere_zero_iff_norm.1 u.2).le).trans and_comm

/-- The disk bundle does not meet the product of the disk with `S`. -/
theorem disjoint_range : Disjoint (range fun x : (bundle k B).totalSpace ↦ bundleFace k x.1)
    (range fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × S ↦ ballFace k ψ (p.1, p.2)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  exact zero_ne_one ((Cylinder.mk_inj k).1 ((BallTimes.mk_inj (k + 1)
    (mem_closedBall_zero_iff.1 p.1.2) x.2).1 hp).1).2

/-- The total space of the trivial disk bundle over a compact manifold is compact. -/
theorem isCompact_totalSpace [CompactSpace B] : IsCompact (bundle k B).totalSpace := by
  convert (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).image
    (DiskBundle.trivialDiffeomorph (modelWithCornersEuclideanQuadrant k) B 4).continuous
  ext x
  refine ⟨fun hx ↦ ⟨(x.proj, x.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 hx⟩, rfl⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact mem_closedBall_zero_iff.1 hp.2

/-- Derivatives within the total space of the trivial disk bundle are unique. -/
theorem uniqueMDiffOn_totalSpace :
    UniqueMDiffOn ((modelWithCornersEuclideanQuadrant k).prod (𝓡 4)) (bundle k B).totalSpace := by
  convert (DiskBundle.trivialDiffeomorph (modelWithCornersEuclideanQuadrant k) B 4).symm
    |>.uniqueMDiffOn_preimage (by simp)
    |>.2 (uniqueMDiffOn_univ.prod BallTimes.uniqueMDiffOn_closedBall)
  ext x
  exact ⟨fun h ↦ ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, fun h ↦ mem_closedBall_zero_iff.1 h.2⟩

variable [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ B]

/-- The product orientation. -/
def orientation (oB : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) B) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant (k + 5)) (Filling k B) :=
  BallTimes.orientation (k + 1) (Cylinder.orientation k oB)

/-- The three faces make up the boundary of `B × [0, 1] × D⁴`. -/
theorem range_union [BoundarylessManifold (modelWithCornersEuclideanQuadrant k) B]
    (hψ : Surjective ψ) :
    (range fun x : (bundle k B).totalSpace ↦ bundleFace k x.1) ∪ range (sideFace k (B := B)) ∪
        (range fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × S ↦ ballFace k ψ (p.1, p.2)) =
      (modelWithCornersEuclideanQuadrant (k + 5)).boundary (Filling k B) := by
  ext p
  obtain ⟨y, x, hx, rfl⟩ := BallTimes.exists_mk_eq (k + 1) p
  obtain ⟨b, t, rfl⟩ := Cylinder.exists_mk_eq k y
  refine Iff.trans ?_ (BallTimes.mk_mem_boundary_iff (k + 1) _ hx).symm
  rw [Cylinder.mk_mem_boundary_iff]
  constructor
  · rintro ((⟨⟨q, hq⟩, h⟩ | ⟨⟨u, y⟩, h⟩) | ⟨⟨v, s⟩, h⟩)
    · exact .inl (.inr ((Cylinder.mk_inj k).1 ((BallTimes.mk_inj (k + 1) hq hx).1 h).1).2.symm)
    · have hu := mem_sphere_zero_iff_norm.1 u.2
      exact .inr (((BallTimes.mk_inj (k + 1) hu.le hx).1 h).2 ▸ hu)
    · exact .inl (.inl ((Cylinder.mk_inj k).1
        ((BallTimes.mk_inj (k + 1) (mem_closedBall_zero_iff.1 v.2) hx).1 h).1).2.symm)
  · rintro ((rfl | rfl) | h)
    · obtain ⟨s, rfl⟩ := hψ b
      exact .inr ⟨(⟨x, mem_closedBall_zero_iff.2 hx⟩, s), rfl⟩
    · exact .inl (.inl ⟨⟨⟨b, x⟩, hx⟩, rfl⟩)
    · exact .inl (.inr ⟨(⟨x, mem_sphere_zero_iff_norm.2 h⟩, Cylinder.mk k b t), rfl⟩)

/-- The trivial disk bundle is embedded in `B × [0, 1] × D⁴`. -/
theorem isEmbedding_bundleFace [CompactSpace B] [T2Space B] :
    IsEmbedding fun x : (bundle k B).totalSpace ↦ bundleFace k x.1 := by
  have : CompactSpace (bundle k B).totalSpace :=
    isCompact_iff_compactSpace.1 (isCompact_totalSpace k)
  have h : Continuous fun x : B × EuclideanSpace ℝ (Fin 4) ↦ (Cylinder.mk k x.1 1, x.2) :=
    ((Cylinder.diffeomorph k B).continuous.comp (by fun_prop : Continuous fun b : B ↦
      ((1 : Icc (0 : ℝ) 1), b))).prodMap continuous_id
  refine (((BallTimes.continuous_mk (k + 1)).comp (h.comp (DiskBundle.trivialDiffeomorph
    (modelWithCornersEuclideanQuadrant k) B 4).symm.continuous)).comp
      continuous_subtype_val).isClosedEmbedding ?_ |>.isEmbedding
  intro p q h
  obtain ⟨h1, h2⟩ := (BallTimes.mk_inj (k + 1) p.2 q.2).1 h
  exact Subtype.ext (DiskBundle.ext_totalSpace ((Cylinder.mk_inj k).1 h1).1 h2)

/-- The product of the sphere with `B × [0, 1]` is embedded. -/
theorem isEmbedding_sideFace [CompactSpace B] [T2Space B] : IsEmbedding (sideFace k (B := B)) := by
  refine (((BallTimes.continuous_mk (k + 1)).comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).isClosedEmbedding
      fun p q h ↦ ?_).isEmbedding
  obtain ⟨h1, h2⟩ := (BallTimes.mk_inj (k + 1) (mem_sphere_zero_iff_norm.1 p.1.2).le
    (mem_sphere_zero_iff_norm.1 q.1.2).le).1 h
  exact Prod.ext (Subtype.ext h2) h1

/-- The product of the disk with a compact manifold is embedded. -/
theorem isEmbedding_ballFace [TopologicalSpace S] [CompactSpace S] [T2Space B]
    (hψ : Continuous ψ) (hi : Injective ψ) : IsEmbedding
      fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × S ↦ ballFace k ψ (p.1, p.2) := by
  have h : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × S ↦
      (Cylinder.mk k (ψ p.2) 0, (p.1 : EuclideanSpace ℝ (Fin 4))) :=
    ((Cylinder.diffeomorph k B).continuous.comp (by fun_prop : Continuous fun p :
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 × S ↦ ((0 : Icc (0 : ℝ) 1), ψ p.2))).prodMk
        (continuous_subtype_val.comp continuous_fst)
  refine (((BallTimes.continuous_mk (k + 1)).comp h).isClosedEmbedding
    fun p q h ↦ ?_).isEmbedding
  obtain ⟨h1, h2⟩ := (BallTimes.mk_inj (k + 1) (mem_closedBall_zero_iff.1 p.1.2)
    (mem_closedBall_zero_iff.1 q.1.2)).1 h
  exact Prod.ext (Subtype.ext h2) (hi ((Cylinder.mk_inj k).1 h1).1)

/-- The trivial disk bundle is an oriented face of `B × [0, 1] × D⁴`. -/
theorem isOrientedFace_bundleFace
    (oB : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) B) :
    IsOrientedFace ((modelWithCornersEuclideanQuadrant k).prod (𝓡 4))
      (fun x : (bundle k B).toFiberBundleCore.TotalSpace ↦
        (oB.prod (.euclidean 4)).toFun (x.proj, x.2))
      (bundle k B).totalSpace (bundleFace k) (orientation k oB) := by
  have hA := uniqueMDiffOn_totalSpace k (B := B)
  refine OrientedFace.comp
    (BallTimes.isOrientedFace_ball (k + 1) (Cylinder.isOrientedFace_one k oB))
    (DiskBundle.trivialDiffeomorph _ B 4).symm.contMDiff.contMDiffOn hA
    (fun x hx ↦ ⟨mem_univ _, mem_closedBall_zero_iff.2 hx⟩) rfl fun x hx ↦
      ⟨.refl ℝ _, fun v ↦ ?_, ?_⟩
  · rw [(DiskBundle.hasMFDerivAt_trivialDiffeomorph_symm x).hasMFDerivWithinAt.mfderivWithin
      (hA x hx)]
    rfl
  · rw [finCongr_refl, Orientation.reindex_refl]
    exact DFunLike.congr_fun (Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4))))) _

/-- The product of the sphere with `B × [0, 1]` is an oriented face of `B × [0, 1] × D⁴`. -/
theorem isOrientedFace_sideFace
    (oB : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) B) :
    IsOrientedFace ((𝓡 3).prod (modelWithCornersEuclideanQuadrant (k + 1)))
      ((sphereOrientation 3).prod (Cylinder.orientation k oB)).toFun univ (sideFace k)
      (orientation k oB) :=
  BallTimes.isOrientedFace_side (k + 1) (Cylinder.orientation k oB)

/-- The product of the disk with a manifold diffeomorphic to `B` is an oriented face of
`B × [0, 1] × D⁴`, with the opposite orientation. -/
theorem isOrientedFace_ballFace {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J 1 S]
    {oB : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) B}
    {oS : Manifold.Orientation J S} (hdim : finrank ℝ E' = finrank ℝ (EuclideanSpace ℝ (Fin k)))
    (ψ : S ≃ₘ^∞⟮J, modelWithCornersEuclideanQuadrant k⟯ B) (hψ : oS.Preserves oB ψ) :
    IsOrientedFace ((𝓡 4).prod J) (-(Orientation.euclidean 4).prod oS).toFun
      (closedBall 0 1 ×ˢ univ) (ballFace k ψ) (orientation k oB) := by
  rw [← Orientation.prod_neg]
  exact BallTimes.isOrientedFace_ball_swap (k + 1) (Cylinder.isOrientedFace_zero_comp k hdim ψ hψ)

end TrivialCobordism

end ComplementaryLemmas
