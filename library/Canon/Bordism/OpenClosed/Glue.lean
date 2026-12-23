/-
Gluing of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SeamGluing
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Lemmas.Topology.GluedSpace

/-!
# Gluing of open-closed cobordisms

Two open-closed cobordisms with a common end are glued along it: the surfaces are identified
along the common circles and intervals, and the two collars fit together to a bicollar.

## Main definitions

* `OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂`: the maps `j₁`, `j₂` present `V` as a gluing.
* `OpenClosedBordism.glue W₁ W₂`: the glued cobordism.

## Main results

* `OpenClosedBordism.isGluing_glue`: the glued cobordism is a gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- The map `c` is a collar of the end `e : N → W` of a surface: an injective local diffeomorphism
of `[0, ∞) × N` into `W` which is `e` at height zero. -/
def IsEndCollar {N : CompactOrientedCurve} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    (e : N.carrier → W) (c : EuclideanHalfSpace 1 × N.carrier → W) : Prop :=
  IsLocalDiffeomorph quarterPlane quarterPlane ∞ c ∧ Injective c ∧
    ∀ y, c (halfLineMk 0, y) = e y

/-- The chosen collar of the outgoing end is a collar of it. -/
theorem isEndCollar_outCollar (W : OpenClosedBordism X Y) : IsEndCollar W.outEnd W.outCollar :=
  ⟨W.isLocalDiffeomorph_outCollar, W.injective_outCollar, W.outCollar_zero⟩

/-- The chosen collar of the incoming end is a collar of it. -/
theorem isEndCollar_inCollar (W : OpenClosedBordism X Y) : IsEndCollar W.inEnd W.inCollar :=
  ⟨W.isLocalDiffeomorph_inCollar, W.injective_inCollar, W.inCollar_zero⟩

/-- The cobordism `V` with the maps `j₁ : W₁ → V` and `j₂ : W₂ → V` is a gluing of `W₁` and `W₂`
along their common end `Y`: for some collars of the two copies of `Y` the maps present the
oriented surface `V` as the two surfaces glued along `Y`, with the two collars making a bicollar,
and the incoming end of `V` is that of `W₁`, the outgoing end that of `W₂`.

See more: lauda-pfeiffer-open-closed-strings p.15, lauda-pfeiffer-open-closed-strings p.16
Convention: a single boundary label, as in `2Cob^ext`, so glued intervals always have matching colours; a gluing may use any collars of the common end, and all gluings of two cobordisms are equivalent. -/
def IsGluing (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z)
    (V : OpenClosedBordism X Z) (j₁ : W₁.carrier → V.carrier) (j₂ : W₂.carrier → V.carrier) :
    Prop :=
  (∃ (c₁ : EuclideanHalfSpace 1 × Y.carrier → W₁.carrier)
      (c₂ : EuclideanHalfSpace 1 × Y.carrier → W₂.carrier),
    IsEndCollar W₁.outEnd c₁ ∧ IsEndCollar W₂.inEnd c₂ ∧
      BordismB.IsSeamGluing quarterPlane (𝓡∂ 1) c₁ c₂
        W₁.orientation W₂.orientation V.orientation j₁ j₂) ∧
    (∀ x, j₁ (W₁.inEnd x) = V.inEnd x) ∧ ∀ z, j₂ (W₂.outEnd z) = V.outEnd z

/-- The space underlying the gluing of two cobordisms: their disjoint union with the outgoing end
of the first identified with the incoming end of the second. -/
def GlueCarrier (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) : Type :=
  GluedSpace W₁.outEnd W₂.inEnd

variable (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z)

/-- The inclusion of the first cobordism into the glued space. -/
def glueInl (w : W₁.carrier) : GlueCarrier W₁ W₂ := GluedSpace.inl _ _ w

/-- The inclusion of the second cobordism into the glued space. -/
def glueInr (w : W₂.carrier) : GlueCarrier W₁ W₂ := GluedSpace.inr _ _ w

/-- The outgoing end is a closed embedding. -/
theorem isClosedEmbedding_outEnd : Topology.IsClosedEmbedding W₁.outEnd :=
  isClosedEmbedding_of_collar W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous
    W₁.injective_outCollar W₁.outCollar_zero

/-- The incoming end is a closed embedding. -/
theorem isClosedEmbedding_inEnd : Topology.IsClosedEmbedding W₁.inEnd :=
  isClosedEmbedding_of_collar W₁.isLocalDiffeomorph_inCollar.contMDiff.continuous
    W₁.injective_inCollar W₁.inCollar_zero

/-- The glued space has the quotient topology. -/
instance : TopologicalSpace (GlueCarrier W₁ W₂) :=
  inferInstanceAs (TopologicalSpace (GluedSpace _ _))

instance : CompactSpace (GlueCarrier W₁ W₂) := inferInstanceAs (CompactSpace (GluedSpace _ _))

instance : T2Space (GlueCarrier W₁ W₂) :=
  GluedSpace.t2Space W₁.isClosedEmbedding_outEnd W₂.isClosedEmbedding_inEnd

/-- The smooth atlas of the glued space: the charts of the two surfaces off the seam, and those of
the bicollar. -/
instance GlueCarrier.instChartedSpace :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (GlueCarrier W₁ W₂) :=
  Manifold.gluedChartedSpace W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₁.outCollar_zero W₂.inCollar_zero

instance : IsManifold quarterPlane ∞ (GlueCarrier W₁ W₂) :=
  Manifold.isManifold_gluedChartedSpace W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₁.outCollar_zero W₂.inCollar_zero

/-- A point is on the seam exactly when it is a value of the end. -/
theorem image_zero_eq_range {N : CompactOrientedCurve} {W : Type*}
    (c : EuclideanHalfSpace 1 × N.carrier → W) :
    c '' {p | p.1.1 0 = 0} = range fun y => c (halfLineMk 0, y) := by
  ext w
  rw [mem_image_halfLine_zero_iff c w]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-- The inclusions of the two surfaces meet exactly along the common end. -/
theorem glueInl_eq_glueInr_iff (a : W₁.carrier) (b : W₂.carrier) :
    glueInl W₁ W₂ a = glueInr W₁ W₂ b ↔
      ∃ y, a = W₁.outCollar (halfLineMk 0, y) ∧ b = W₂.inCollar (halfLineMk 0, y) := by
  simp only [outCollar_zero, inCollar_zero]
  exact GluedSpace.inl_eq_inr_iff W₁.isClosedEmbedding_outEnd.injective
    W₂.isClosedEmbedding_inEnd.injective

/-- The inclusion of the first surface is injective. -/
theorem injective_glueInl : Injective (glueInl W₁ W₂) :=
  GluedSpace.inl_injective W₁.isClosedEmbedding_outEnd.injective
    W₂.isClosedEmbedding_inEnd.injective

/-- The inclusion of the second surface is injective. -/
theorem injective_glueInr : Injective (glueInr W₁ W₂) :=
  GluedSpace.inr_injective W₁.isClosedEmbedding_outEnd.injective
    W₂.isClosedEmbedding_inEnd.injective

/-- The two surfaces cover the glued space. -/
theorem range_glueInl_union : range (glueInl W₁ W₂) ∪ range (glueInr W₁ W₂) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- Off the seam the inclusion of the first surface is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glueInl (w : W₁.carrier)
    (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (glueInl W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inl W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₁.outCollar_zero W₂.inCollar_zero
    (by simpa only [image_zero_eq_range, outCollar_zero] using hw)

/-- Off the seam the inclusion of the second surface is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glueInr (w : W₂.carrier)
    (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (glueInr W₁ W₂) w :=
  Manifold.isLocalDiffeomorphAt_glue_inr W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₁.outCollar_zero W₂.inCollar_zero
    (by simpa only [image_zero_eq_range, inCollar_zero] using hw)

/-- The bicollar of the seam is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_seamBicollar (p : ℝ × Y.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) quarterPlane ∞
      (BordismB.seamBicollar W₁.outCollar W₂.inCollar (glueInl W₁ W₂) (glueInr W₁ W₂)) p :=
  Manifold.isLocalDiffeomorphAt_glueBicollar W₁.isLocalDiffeomorph_outCollar
    W₁.injective_outCollar W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₁.outCollar_zero
    W₂.inCollar_zero p

/-- Exactly one orientation of the glued space restricts to those of the two surfaces. -/
theorem existsUnique_glueOrientation :
    ∃! o : Manifold.Orientation quarterPlane (GlueCarrier W₁ W₂),
      (∀ a, a ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
        W₁.orientation.PreservesAt o (glueInl W₁ W₂) a) ∧
      ∀ b, b ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
        W₂.orientation.PreservesAt o (glueInr W₁ W₂) b :=
  Manifold.Orientation.existsUnique_of_seamGluing W₁.orientation W₂.orientation Y.orientation
    W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar W₁.reverses_outCollar
    W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar W₂.preserves_inCollar
    (injective_glueInl W₁ W₂) (injective_glueInr W₁ W₂) (range_glueInl_union W₁ W₂)
    (glueInl_eq_glueInr_iff W₁ W₂) (isLocalDiffeomorphAt_glueInl W₁ W₂)
    (isLocalDiffeomorphAt_glueInr W₁ W₂) fun y => isLocalDiffeomorphAt_seamBicollar W₁ W₂ (0, y)

/-- The orientation of the glued space which restricts to those of the two surfaces. -/
def glueOrientation : Manifold.Orientation quarterPlane (GlueCarrier W₁ W₂) :=
  Classical.choose (existsUnique_glueOrientation W₁ W₂)

/-- The point of an incoming collar is not on the outgoing end. -/
theorem inCollar_notMem_outSeam (p : EuclideanHalfSpace 1 × X.carrier) :
    W₁.inCollar p ∉ W₁.outCollar '' {p | p.1.1 0 = 0} :=
  fun ⟨q, _, hq⟩ => Set.disjoint_left.1 W₁.disjoint_range ⟨p, rfl⟩ ⟨q, hq⟩

/-- The point of an outgoing collar is not on the incoming end. -/
theorem outCollar_notMem_inSeam (q : EuclideanHalfSpace 1 × Z.carrier) :
    W₂.outCollar q ∉ W₂.inCollar '' {p | p.1.1 0 = 0} :=
  fun ⟨p, _, hp⟩ => Set.disjoint_left.1 W₂.disjoint_range ⟨p, hp⟩ ⟨q, rfl⟩

/-- The only corners of the glued space are end points of its two ends. -/
theorem corner_mem_glue (v : GlueCarrier W₁ W₂) (hv : IsCornerPoint v) :
    (∃ x ∈ (𝓡∂ 1).boundary X.carrier, glueInl W₁ W₂ (W₁.inEnd x) = v) ∨
      ∃ z ∈ (𝓡∂ 1).boundary Z.carrier, glueInr W₁ W₂ (W₂.outEnd z) = v := by
  have hseam : ∀ y, ¬ IsCornerPoint (glueInl W₁ W₂ (W₁.outCollar (halfLineMk 0, y))) := fun y => by
    have h := not_isCornerPoint_of_isLocalDiffeomorphAt
      (isLocalDiffeomorphAt_seamBicollar W₁ W₂ (0, y))
    simpa [BordismB.seamBicollar] using h
  rcases GluedSpace.exists_inl_or_inr v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · rw [image_zero_eq_range] at hw
      obtain ⟨y, rfl⟩ := hw
      exact absurd hv (hseam y)
    · rcases W₁.corner_mem w ((isLocalDiffeomorphAt_glueInl W₁ W₂ w hw).isCornerPoint_iff.1 hv)
        with ⟨x, hx, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact absurd (by rw [image_zero_eq_range]; exact ⟨y, W₁.outCollar_zero y⟩) hw
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · rw [image_zero_eq_range] at hw
      obtain ⟨y, rfl⟩ := hw
      refine absurd ?_ (hseam y)
      rw [(glueInl_eq_glueInr_iff W₁ W₂ _ _).2 ⟨y, rfl, rfl⟩]
      exact hv
    · rcases W₂.corner_mem w ((isLocalDiffeomorphAt_glueInr W₁ W₂ w hw).isCornerPoint_iff.1 hv)
        with ⟨y, -, rfl⟩ | ⟨z, hz, rfl⟩
      · exact absurd (by rw [image_zero_eq_range]; exact ⟨y, W₂.inCollar_zero y⟩) hw
      · exact Or.inr ⟨z, hz, rfl⟩

/-- The gluing of the cobordisms `W₁` from `X` to `Y` and `W₂` from `Y` to `Z` along `Y`: the
union of the two surfaces with the common circles and intervals identified, smooth through the
bicollar and oriented compatibly, with the incoming collar of `W₁` and the outgoing collar of
`W₂`.

Convention: gluing is in the order of composition, `W₁` first. -/
def glue : OpenClosedBordism X Z where
  carrier := GlueCarrier W₁ W₂
  orientation := glueOrientation W₁ W₂
  inEnd x := glueInl W₁ W₂ (W₁.inEnd x)
  outEnd z := glueInr W₁ W₂ (W₂.outEnd z)
  exists_collars :=
    ⟨fun p => glueInl W₁ W₂ (W₁.inCollar p), fun q => glueInr W₁ W₂ (W₂.outCollar q),
      ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (W₁.isLocalDiffeomorph_inCollar p)
          (isLocalDiffeomorphAt_glueInl W₁ W₂ _ (W₁.inCollar_notMem_outSeam p)),
        (injective_glueInl W₁ W₂).comp W₁.injective_inCollar,
        fun p => Manifold.Orientation.PreservesAt.comp
          ((Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1.1 _
            (W₁.inCollar_notMem_outSeam p)) (W₁.preserves_inCollar p)
          ((isLocalDiffeomorphAt_glueInl W₁ W₂ _
            (W₁.inCollar_notMem_outSeam p)).mdifferentiableAt (by simp))
          ((W₁.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp)),
        fun x => congrArg (glueInl W₁ W₂) (W₁.inCollar_zero x)⟩,
      ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (W₂.isLocalDiffeomorph_outCollar q)
          (isLocalDiffeomorphAt_glueInr W₁ W₂ _ (W₂.outCollar_notMem_inSeam q)),
        (injective_glueInr W₁ W₂).comp W₂.injective_outCollar,
        fun q => Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preservesAt_neg_neg_iff.2 ((Classical.choose_spec
            (existsUnique_glueOrientation W₁ W₂)).1.2 _ (W₂.outCollar_notMem_inSeam q)))
          (W₂.reverses_outCollar q)
          ((isLocalDiffeomorphAt_glueInr W₁ W₂ _
            (W₂.outCollar_notMem_inSeam q)).mdifferentiableAt (by simp))
          ((W₂.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp)),
        fun z => congrArg (glueInr W₁ W₂) (W₂.outCollar_zero z)⟩,
      by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        obtain ⟨y, hy, -⟩ := (glueInl_eq_glueInr_iff W₁ W₂ _ _).1 hq.symm
        exact Set.disjoint_left.1 W₁.disjoint_range ⟨p, rfl⟩ ⟨_, hy.symm⟩⟩
  corner_mem := corner_mem_glue W₁ W₂

/-- The glued cobordism is a gluing of the two cobordisms. -/
theorem isGluing_glue : IsGluing W₁ W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) :=
  have ho := (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1
  ⟨⟨W₁.outCollar, W₂.inCollar, W₁.isEndCollar_outCollar, W₂.isEndCollar_inCollar,
    ⟨⟨GluedSpace.continuous_inl, GluedSpace.continuous_inr⟩,
      ⟨injective_glueInl W₁ W₂, injective_glueInr W₁ W₂⟩,
      ⟨range_glueInl_union W₁ W₂, glueInl_eq_glueInr_iff W₁ W₂⟩,
      fun a ha => ⟨isLocalDiffeomorphAt_glueInl W₁ W₂ a ha, ho.1 a ha⟩,
      fun b hb => ⟨isLocalDiffeomorphAt_glueInr W₁ W₂ b hb, ho.2 b hb⟩,
      fun y => isLocalDiffeomorphAt_seamBicollar W₁ W₂ (0, y),
      BordismB.isFaceCollar_of_compactSpace W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar,
      BordismB.isFaceCollar_of_compactSpace W₂.isLocalDiffeomorph_inCollar
        W₂.injective_inCollar⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

end OpenClosedBordism
