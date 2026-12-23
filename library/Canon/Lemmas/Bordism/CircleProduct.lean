/-
The product of the circle with a surface bounded by one circle, and its gluing to the solid torus.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The product of the circle with a surface bounded by one circle

Let `W` be a compact oriented surface whose boundary is one circle, given as a bordism from the
empty 1-manifold to the circle.  The product `S¹ × W` is a compact oriented 3-manifold whose
boundary is the torus.  If `W` and the disc, glued along the circle, make the closed surface
`T`, then `S¹ × W` and the solid torus `S¹ × D²`, glued along the torus, make `S¹ × T`.

One dimension higher, the products of the circle with `S¹ × W` and with `S¹ × D²` are compact
oriented 4-manifolds whose boundary is the 3-torus; when `T` is the torus, the two of them,
glued along the 3-torus, make the 4-torus, which is the boundary of `S¹ × (S¹ × (S¹ × D²))`.

## Main definitions

* `BordismB.CircleProduct.collar W`: the collar `[0, ∞) × T² → S¹ × W` of the boundary of
  `S¹ × W`.
* `BordismB.CircleProduct.circleProd S W`: the product `S¹ × W`, as a bordism with corners from
  a surface `S` without points to the torus.
* `BordismB.CircleProduct.circleCollar' W`: the collar `[0, ∞) × T³ → S¹ × (S¹ × W)`.
* `BordismB.CircleProduct.fourTorusCollar`: the collar `[0, ∞) × T⁴ → S¹ × (S¹ × (S¹ × D²))`.

## Main results

* `BordismB.CircleProduct.isSeamGluing_prodMap`: if `T`, with the maps `j₁` and `j₂`, is a
  gluing of `W` and the reversed disc, then `S¹ × T`, with the maps `id × j₁` and `id × j₂`, is
  a gluing of `S¹ × W` and the solid torus with the opposite orientation along the torus.
* `BordismB.CircleProduct.isSeamGluing_prodCollar`: the product of a gluing along a face with
  the circle is a gluing along the product of the face with the circle, for the opposites of
  the product orientations.
* `BordismB.CircleProduct.isSeamGluing_circleCollar`: if the torus is a gluing of `W` and the
  reversed disc, the 4-torus is a gluing of `S¹ × (S¹ × W)` and of `S¹ × (S¹ × D²)` with the
  opposite orientation along the 3-torus.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

namespace CircleProduct

open ClosedOrientedManifold (empty)
open SolidTorus (Core coreOrientation torusDiffeomorph reverses_torusDiffeomorph torus ThreeTorus
  threeTorusOrientation CircleSolidTorus circleSolidTorusOrientation circleCollar)

variable (W : BordismB (empty 1) circle)

/-- The collar of the boundary of the product `S¹ × W` of the circle with a surface `W` bounded
by one circle: the point at height `t` over the point of the torus with coordinates `(a, b)` is
the point `b` of the circle and the point at height `t` over `a` in the collar of `W`. -/
def collar (p : EuclideanHalfSpace 1 × Manifold.TorusOverHalfSpace) : Core × W.carrier :=
  prodCollar Core W.outCollar (p.1, torusDiffeomorph p.2)

/-- The collar of `S¹ × W` is the collar of the product, after the identification of the torus
with the product of two circles. -/
theorem collar_eq_comp :
    collar W = prodCollar Core W.outCollar ∘
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph) :=
  rfl

/-- The collar of `S¹ × W` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (collar W) := by
  rw [collar_eq_comp]
  exact (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff _).2
    (isLocalDiffeomorph_prodCollar W.isLocalDiffeomorph_outCollar)

/-- The collar of `S¹ × W` is injective. -/
theorem injective_collar : Injective (collar W) :=
  (injective_prodCollar W.injective_outCollar).comp
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph).injective

/-- The collar of `S¹ × W` reverses the product orientation of `[0, ∞) × T²`, for the product
orientation of `S¹ × W`. -/
theorem reverses_collar :
    (BordismB.halfLine.prod Manifold.TorusOverHalfSpace.orientation).Reverses
      (coreOrientation.prod W.orientation) (collar W) := by
  have hodd : Odd (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := by
    rw [finrank_euclideanSpace_fin]
    exact odd_one
  have h1 : (BordismB.halfLine.prod Manifold.TorusOverHalfSpace.orientation).Preserves
      (-(BordismB.halfLine.prod (coreOrientation.prod circle.orientation)))
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph) := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _) reverses_torusDiffeomorph
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp))
      (torusDiffeomorph.mdifferentiable (by simp))
  have h2 : (-(BordismB.halfLine.prod (coreOrientation.prod circle.orientation))).Preserves
      (-(coreOrientation.prod W.orientation)) (prodCollar Core W.outCollar) :=
    Manifold.Orientation.preserves_neg_neg_iff.2
      (preserves_prodCollar_of_odd coreOrientation circle.orientation W.orientation
        W.isLocalDiffeomorph_outCollar W.reverses_outCollar hodd)
  intro x
  rw [collar_eq_comp]
  exact Manifold.Orientation.PreservesAt.comp (h2 _) (h1 x)
    ((isLocalDiffeomorph_prodCollar W.isLocalDiffeomorph_outCollar).contMDiff.mdifferentiable
      (by simp) _)
    ((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
      torusDiffeomorph).mdifferentiable (by simp) _)

/-- The boundary of `S¹ × W` consists of the points of the collar at half-line coordinate
`0`. -/
theorem boundary_eq :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Core × W.carrier) =
      collar W '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, W.boundary_eq]
  have h0 : W.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h0, empty_union]
  change (univ : Set Core) ×ˢ (W.outCollar '' {p | p.1.1 0 = 0}) = _
  rw [← image_prodCollar]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, torusDiffeomorph.symm p.2), hp, by
      change prodCollar Core W.outCollar (p.1, torusDiffeomorph (torusDiffeomorph.symm p.2)) = _
      rw [torusDiffeomorph.apply_symm_apply]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, torusDiffeomorph p.2), hp, rfl⟩

/-- The product `S¹ × W` of the circle with a surface `W` bounded by one circle, as a bordism
with corners from a surface `S` without points to the torus: a compact oriented 3-manifold
whose boundary is the torus. -/
def circleProd (S : BordismB (empty 1) (empty 1)) [IsEmpty S.carrier] :
    TwoBordism S torus :=
  haveI := isEmpty_cylinder_empty 1
  { carrier := Core × W.carrier
    orientation := coreOrientation.prod W.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := collar W
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_collar W
    injective_targetCollar := injective_collar W
    reverses_targetCollar := reverses_collar W
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [boundary_eq]
      have h1 : (fun p : EuclideanHalfSpace 1 × S.carrier =>
          (isEmptyElim p.2 : Core × W.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      have h2 : (fun p : EuclideanHalfSpace 1 × (cylinder (empty 1)).carrier =>
          (isEmptyElim p.2 : Core × W.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [h1, h2, empty_union, union_empty, union_empty]
      rfl }

/-- The product of the circle with a connected surface is connected. -/
instance connectedSpace_circleProd (S : BordismB (empty 1) (empty 1)) [IsEmpty S.carrier]
    [ConnectedSpace W.carrier] : ConnectedSpace (circleProd W S).carrier :=
  inferInstanceAs (ConnectedSpace (Core × W.carrier))

variable {W} {T : BordismB (empty 1) (empty 1)} {j₁ : W.carrier → T.carrier}
  {j₂ : cap.carrier → T.carrier}

/-- The two-sided collar of the torus in `S¹ × T` is the product of the identity of the circle
with the two-sided collar of the circle in `T`, after the identification of the torus with the
product of two circles and the rearrangement of the factors. -/
theorem seamBicollar_eq_comp (j₁ : W.carrier → T.carrier) (j₂ : cap.carrier → T.carrier) :
    seamBicollar (collar W) SolidTorus.collar (Prod.map (id : Core → Core) j₁)
        (Prod.map (id : Core → Core) j₂) =
      Prod.map (id : Core → Core) (bicollar W cap j₁ j₂) ∘
        prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core (𝓡 1) circle.carrier ∘
          Manifold.prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) torusDiffeomorph := by
  funext p
  by_cases hp : p.1 ≤ 0
  · have h1 : seamBicollar (collar W) SolidTorus.collar (Prod.map (id : Core → Core) j₁)
        (Prod.map (id : Core → Core) j₂) p =
        Prod.map (id : Core → Core) j₁ (collar W (Manifold.halfLineMk (-p.1), p.2)) :=
      if_pos hp
    have h2 : bicollar W cap j₁ j₂ (p.1, (torusDiffeomorph p.2).2) =
        j₁ (W.outCollar (Manifold.halfLineMk (-p.1), (torusDiffeomorph p.2).2)) :=
      if_pos hp
    rw [h1]
    exact Prod.ext rfl h2.symm
  · have h1 : seamBicollar (collar W) SolidTorus.collar (Prod.map (id : Core → Core) j₁)
        (Prod.map (id : Core → Core) j₂) p =
        Prod.map (id : Core → Core) j₂ (SolidTorus.collar (Manifold.halfLineMk p.1, p.2)) :=
      if_neg hp
    have h2 : bicollar W cap j₁ j₂ (p.1, (torusDiffeomorph p.2).2) =
        j₂ (cap.inCollar (Manifold.halfLineMk p.1, (torusDiffeomorph p.2).2)) :=
      if_neg hp
    rw [h1]
    exact Prod.ext rfl h2.symm

/-- **Gluing of products with the circle along the torus.**  If the closed surface `T`, with
the maps `j₁` and `j₂`, is a gluing of the surface `W` and the reversed disc along the circle,
then `S¹ × T`, with the maps `id × j₁` and `id × j₂`, is a gluing of `S¹ × W` and the solid
torus `S¹ × D²` with the opposite orientation along the torus. -/
theorem isSeamGluing_prodMap (h : IsGluing W cap T j₁ j₂) :
    IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) (collar W) SolidTorus.collar
      (coreOrientation.prod W.orientation) (-(coreOrientation.prod disc.orientation))
      (coreOrientation.prod T.orientation) (Prod.map (id : Core → Core) j₁)
      (Prod.map (id : Core → Core) j₂) := by
  refine ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
    ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_,
    isFaceCollar_of_compactSpace (isLocalDiffeomorph_collar W) (injective_collar W),
    isFaceCollar_of_compactSpace SolidTorus.isLocalDiffeomorph_collar
      SolidTorus.injective_collar⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases (h.range_union ▸ mem_univ x.2 : x.2 ∈ range j₁ ∪ range j₂) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨(x.1, w), Prod.ext rfl hw⟩
    · exact Or.inr ⟨(x.1, w), Prod.ext rfl hw⟩
  · rintro ⟨k, w⟩ ⟨k', d⟩
    constructor
    · intro hk
      have hk1 : k = k' := congrArg Prod.fst hk
      obtain ⟨z, hz1, hz2⟩ := (h.eq_iff w d).1 (congrArg Prod.snd hk)
      refine ⟨torusDiffeomorph.symm (k, z), ?_, ?_⟩
      · change (k, w) = prodCollar Core W.outCollar
          (Manifold.halfLineMk 0, torusDiffeomorph (torusDiffeomorph.symm (k, z)))
        rw [torusDiffeomorph.apply_symm_apply, hz1]
        rfl
      · change (k', d) = prodCollar Core disc.outCollar
          (Manifold.halfLineMk 0, torusDiffeomorph (torusDiffeomorph.symm (k, z)))
        rw [torusDiffeomorph.apply_symm_apply, hz2, hk1]
        rfl
    · rintro ⟨y, hy1, hy2⟩
      have h1 : k = (torusDiffeomorph y).1 := congrArg Prod.fst hy1
      have h2 : w = W.outCollar (Manifold.halfLineMk 0, (torusDiffeomorph y).2) :=
        congrArg Prod.snd hy1
      have h3 : k' = (torusDiffeomorph y).1 := congrArg Prod.fst hy2
      have h4 : d = cap.inCollar (Manifold.halfLineMk 0, (torusDiffeomorph y).2) :=
        congrArg Prod.snd hy2
      exact Prod.ext (h1.trans h3.symm) ((h.eq_iff w d).2 ⟨_, h2, h4⟩)
  · rintro ⟨k, w⟩ hkw
    have hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, rfl⟩
      refine hkw ⟨(p.1, torusDiffeomorph.symm (k, p.2)), hp, ?_⟩
      change prodCollar Core W.outCollar
          (p.1, torusDiffeomorph (torusDiffeomorph.symm (k, p.2))) = _
      rw [torusDiffeomorph.apply_symm_apply]
      rfl
    have hd := h.isLocalDiffeomorphAt_left w hw
    exact ⟨((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph k).prodMap hd,
      Manifold.Orientation.PreservesAt.prodMap (coreOrientation.preservesAt_id k)
        (h.preservesAt_left w hw) mdifferentiableAt_id (hd.mdifferentiableAt (by simp))⟩
  · rintro ⟨k, d⟩ hkd
    have hd' : d ∉ cap.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, rfl⟩
      refine hkd ⟨(p.1, torusDiffeomorph.symm (k, p.2)), hp, ?_⟩
      change prodCollar Core disc.outCollar
          (p.1, torusDiffeomorph (torusDiffeomorph.symm (k, p.2))) = _
      rw [torusDiffeomorph.apply_symm_apply]
      rfl
    have hd := h.isLocalDiffeomorphAt_right d hd'
    refine ⟨((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph k).prodMap hd, ?_⟩
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.PreservesAt.prodMap (coreOrientation.preservesAt_id k)
      (h.preservesAt_right d hd') mdifferentiableAt_id (hd.mdifferentiableAt (by simp))
  · intro y
    rw [seamBicollar_eq_comp]
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
        ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (Prod.map (id : Core → Core) (bicollar W cap j₁ j₂))
        ((torusDiffeomorph y).1, ((0 : ℝ), (torusDiffeomorph y).2)) :=
      ((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph _).prodMap
        (h.isLocalDiffeomorphAt_bicollar _)
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1)))
        ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ∞
        (prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core (𝓡 1) circle.carrier)
        ((0 : ℝ), torusDiffeomorph y) :=
      (prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core (𝓡 1) circle.carrier).isLocalDiffeomorph _
    have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1)))
        (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ∞
        (Manifold.prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) torusDiffeomorph)
        ((0 : ℝ), y) :=
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
        torusDiffeomorph).isLocalDiffeomorph _
    exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (Core × T.carrier)
      (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
        (Core × (ℝ × circle.carrier)) h3 h2) h1

section ProdCore

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {j₁ : A → X} {j₂ : B → X}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace X] [ChartedSpace H X] in
/-- The two-sided collar of the face `S¹ × F` in `S¹ × X` is the product of the identity of the
circle with the two-sided collar of `F` in `X`, after the rearrangement of the factors. -/
theorem seamBicollar_prodCollar (J : ModelWithCorners ℝ E' H')
    (c₁ : EuclideanHalfSpace 1 × F → A) (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → X)
    (j₂ : B → X) :
    seamBicollar (prodCollar Core c₁) (prodCollar Core c₂) (Prod.map (id : Core → Core) j₁)
        (Prod.map (id : Core → Core) j₂) =
      Prod.map (id : Core → Core) (seamBicollar c₁ c₂ j₁ j₂) ∘
        prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core J F := by
  funext p
  by_cases hp : p.1 ≤ 0
  · have h1 : seamBicollar (prodCollar Core c₁) (prodCollar Core c₂)
        (Prod.map (id : Core → Core) j₁) (Prod.map (id : Core → Core) j₂) p =
        Prod.map (id : Core → Core) j₁ (prodCollar Core c₁ (Manifold.halfLineMk (-p.1), p.2)) :=
      if_pos hp
    have h2 : seamBicollar c₁ c₂ j₁ j₂ (p.1, p.2.2) =
        j₁ (c₁ (Manifold.halfLineMk (-p.1), p.2.2)) :=
      if_pos hp
    rw [h1]
    exact Prod.ext rfl h2.symm
  · have h1 : seamBicollar (prodCollar Core c₁) (prodCollar Core c₂)
        (Prod.map (id : Core → Core) j₁) (Prod.map (id : Core → Core) j₂) p =
        Prod.map (id : Core → Core) j₂ (prodCollar Core c₂ (Manifold.halfLineMk p.1, p.2)) :=
      if_neg hp
    have h2 : seamBicollar c₁ c₂ j₁ j₂ (p.1, p.2.2) =
        j₂ (c₂ (Manifold.halfLineMk p.1, p.2.2)) :=
      if_neg hp
    rw [h1]
    exact Prod.ext rfl h2.symm

variable [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B]
    [IsManifold I ∞ X]
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A] in
/-- The product of the circle with a collar of a face is a collar of the product face. -/
theorem isFaceCollar_prodCollar {c : EuclideanHalfSpace 1 × F → A} (hc : IsFaceCollar I J c) :
    IsFaceCollar ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod J) (prodCollar Core c) := by
  obtain ⟨U, hUo, hU, hi, hl⟩ := hc.2
  refine ⟨Topology.IsClosedEmbedding.id.prodMap hc.1, (fun p => (p.1, p.2.2)) ⁻¹' U,
    hUo.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)), fun y => hU y.2,
    fun p hp q hq h => ?_, fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := hi hp hq h2
    exact Prod.ext (congrArg Prod.fst h3 :) (Prod.ext h1 (congrArg Prod.snd h3 :))
  · rw [prodCollar_eq_prodMap_comp (IK := 𝓡∂ 1) (J := J) (K := Core),
      Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
    exact ((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph _).prodMap (hl ⟨_, p.2⟩)

/-- **Gluing of products with the circle.**  If `X` is a gluing of `A` and `B` along the face
`F`, then `S¹ × X` is a gluing of `S¹ × A` and `S¹ × B` along `S¹ × F`, for the opposites of the
product orientations: the orientations for which the collars of the products reverse the
product orientation of `[0, ∞) × (S¹ × F)` when the collars of `A` and `B` reverse that of
`[0, ∞) × F`. -/
theorem isSeamGluing_prodCollar (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsSeamGluing ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod J) (prodCollar Core c₁) (prodCollar Core c₂)
      (-(coreOrientation.prod oA)) (-(coreOrientation.prod oB)) (-(coreOrientation.prod oX))
      (Prod.map (id : Core → Core) j₁) (Prod.map (id : Core → Core) j₂) := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hu, he⟩, hl, hr, hb, hcol₁, hcol₂⟩ := h
  refine ⟨⟨continuous_id.prodMap hc1, continuous_id.prodMap hc2⟩,
    ⟨injective_id.prodMap hi1, injective_id.prodMap hi2⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    isFaceCollar_prodCollar hcol₁, isFaceCollar_prodCollar hcol₂⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases (hu ▸ mem_univ x.2 : x.2 ∈ range j₁ ∪ range j₂) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨(x.1, w), Prod.ext rfl hw⟩
    · exact Or.inr ⟨(x.1, w), Prod.ext rfl hw⟩
  · rintro ⟨k, a⟩ ⟨k', b⟩
    constructor
    · intro hk
      have hk1 : k = k' := congrArg Prod.fst hk
      obtain ⟨y, hy1, hy2⟩ := (he a b).1 (congrArg Prod.snd hk)
      exact ⟨(k, y), Prod.ext rfl hy1, Prod.ext hk1.symm hy2⟩
    · rintro ⟨y, hy1, hy2⟩
      have h1 : k = y.1 := congrArg Prod.fst hy1
      have h2 : a = c₁ (Manifold.halfLineMk 0, y.2) := congrArg Prod.snd hy1
      have h3 : k' = y.1 := congrArg Prod.fst hy2
      have h4 : b = c₂ (Manifold.halfLineMk 0, y.2) := congrArg Prod.snd hy2
      exact Prod.ext (h1.trans h3.symm) ((he a b).2 ⟨_, h2, h4⟩)
  · rintro ⟨k, a⟩ hka
    have ha : a ∉ c₁ '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, rfl⟩
      exact hka ⟨(p.1, (k, p.2)), hp, rfl⟩
    obtain ⟨hd, ho⟩ := hl a ha
    exact ⟨((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph k).prodMap hd,
      Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.PreservesAt.prodMap (coreOrientation.preservesAt_id k) ho
          mdifferentiableAt_id (hd.mdifferentiableAt (by simp)))⟩
  · rintro ⟨k, b⟩ hkb
    have hb' : b ∉ c₂ '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, rfl⟩
      exact hkb ⟨(p.1, (k, p.2)), hp, rfl⟩
    obtain ⟨hd, ho⟩ := hr b hb'
    exact ⟨((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph k).prodMap hd,
      Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.PreservesAt.prodMap (coreOrientation.preservesAt_id k) ho
          mdifferentiableAt_id (hd.mdifferentiableAt (by simp)))⟩
  · rintro ⟨k, y⟩
    rw [seamBicollar_prodCollar J]
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod I) ∞
        (Prod.map (id : Core → Core) (seamBicollar c₁ c₂ j₁ j₂)) (k, ((0 : ℝ), y)) :=
      ((Diffeomorph.refl (𝓡∂ 1) Core ∞).isLocalDiffeomorph _).prodMap (hb y)
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J))
        ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod J)) ∞ (prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core J F)
        ((0 : ℝ), (k, y)) :=
      (prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) Core J F).isLocalDiffeomorph _
    exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) (Core × X) h2 h1

end ProdCore

variable (W)

/-- The collar of the boundary of `S¹ × (S¹ × W)`, for a surface `W` bounded by one circle: the
product of the circle with the collar of `S¹ × W`.  Its boundary is the 3-torus. -/
def circleCollar' : EuclideanHalfSpace 1 × ThreeTorus → Core × (Core × W.carrier) :=
  prodCollar Core (collar W)

/-- The collar of `S¹ × (S¹ × W)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleCollar' :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ (circleCollar' W) :=
  isLocalDiffeomorph_prodCollar (isLocalDiffeomorph_collar W)

/-- The collar of `S¹ × (S¹ × W)` is injective. -/
theorem injective_circleCollar' : Injective (circleCollar' W) :=
  injective_prodCollar (injective_collar W)

/-- The collar of `S¹ × (S¹ × W)` reverses the product orientation of `[0, ∞) × (S¹ × T²)`,
for the opposite of the product orientation of `S¹ × (S¹ × W)`. -/
theorem reverses_circleCollar' :
    (BordismB.halfLine.prod threeTorusOrientation).Reverses
      (-(coreOrientation.prod (coreOrientation.prod W.orientation))) (circleCollar' W) :=
  reverses_prodCollar_of_odd coreOrientation Manifold.TorusOverHalfSpace.orientation
    (coreOrientation.prod W.orientation) (isLocalDiffeomorph_collar W) (reverses_collar W) (by
      rw [finrank_euclideanSpace_fin]
      exact odd_one)

/-- The boundary of `S¹ × (S¹ × W)` consists of the points of the collar at half-line
coordinate `0`. -/
theorem boundary_circleProd :
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary (Core × (Core × W.carrier)) =
      circleCollar' W '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_eq, circleCollar',
    image_prodCollar]
  rfl

/-- The collar of the boundary of the 5-manifold `S¹ × (S¹ × (S¹ × D²))`: the product of the
circle with the collar of `S¹ × (S¹ × D²)`.  Its boundary is the 4-torus `S¹ × (S¹ × T²)`. -/
def fourTorusCollar : EuclideanHalfSpace 1 × (Core × ThreeTorus) → Core × CircleSolidTorus :=
  prodCollar Core circleCollar

/-- The collar of `S¹ × (S¹ × (S¹ × D²))` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fourTorusCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))) ∞ fourTorusCollar :=
  isLocalDiffeomorph_prodCollar SolidTorus.isLocalDiffeomorph_circleCollar

/-- The collar of `S¹ × (S¹ × (S¹ × D²))` is injective. -/
theorem injective_fourTorusCollar : Injective fourTorusCollar :=
  injective_prodCollar SolidTorus.injective_circleCollar

/-- The collar of `S¹ × (S¹ × (S¹ × D²))` reverses the product orientation of
`[0, ∞) × (S¹ × (S¹ × T²))`, the 4-torus carrying the opposite of its product orientation, for
the product orientation of the circle and of `S¹ × (S¹ × D²)`. -/
theorem reverses_fourTorusCollar :
    (BordismB.halfLine.prod (-(coreOrientation.prod threeTorusOrientation))).Reverses
      (coreOrientation.prod circleSolidTorusOrientation) fourTorusCollar := by
  rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_reverses_iff]
  exact preserves_prodCollar_of_odd coreOrientation threeTorusOrientation
    circleSolidTorusOrientation SolidTorus.isLocalDiffeomorph_circleCollar
    SolidTorus.reverses_circleCollar (by
      rw [finrank_euclideanSpace_fin]
      exact odd_one)

/-- The boundary of `S¹ × (S¹ × (S¹ × D²))` consists of the points of the collar at half-line
coordinate `0`. -/
theorem boundary_circleCircleSolidTorus :
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))).boundary (Core × CircleSolidTorus) =
      fourTorusCollar '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, SolidTorus.boundary_circleSolidTorus,
    fourTorusCollar, image_prodCollar]
  rfl

variable {W}

/-- If the torus is a gluing of the surface `W` and the reversed disc along the circle, then the
4-torus `S¹ × (S¹ × T²)`, with the opposite of its product orientation, is a gluing of
`S¹ × (S¹ × W)` and of `S¹ × (S¹ × D²)` with the opposite orientation along the 3-torus: the
closed 4-manifold made of these two bounding manifolds of the 3-torus is the 4-torus. -/
theorem isSeamGluing_circleCollar {j₁ : W.carrier → torus.carrier}
    {j₂ : cap.carrier → torus.carrier} (h : IsGluing W cap torus j₁ j₂) :
    IsSeamGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      (circleCollar' W) circleCollar
      (-(coreOrientation.prod (coreOrientation.prod W.orientation)))
      (-circleSolidTorusOrientation) (-(coreOrientation.prod threeTorusOrientation))
      (Prod.map (id : Core → Core) (Prod.map (id : Core → Core) j₁))
      (Prod.map (id : Core → Core) (Prod.map (id : Core → Core) j₂)) := by
  have h1 := isSeamGluing_prodCollar (isSeamGluing_prodMap h)
  rw [Manifold.Orientation.prod_neg] at h1
  exact h1

end CircleProduct

end BordismB
