/-
Collars in subsets of the plane, and the surface with boundary they define.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Planar collars

A *planar collar* of a subset `S` of the complex plane is an open embedding
`c : [0, ∞) × B → S` of a half-infinite cylinder over a closed 1-manifold `B` which is smooth as
a map into the plane and has local inverses which are smooth on `S`
(`BordismB.IsPlanarCollar`).  When `S` is the union of its interior and of the image of such a
collar, it is a smooth oriented surface with boundary, through
`Canon.Lemmas.Manifold.CollaredDomain`:

* `BordismB.IsPlanarCollar.chartedSpace`, `BordismB.IsPlanarCollar.isManifold`: the smooth
  structure;
* `BordismB.IsPlanarCollar.isLocalDiffeomorph`: the collar is a local diffeomorphism;
* `BordismB.IsPlanarCollar.boundary_eq`: the boundary is the image of `{0} × B`;
* `BordismB.IsPlanarCollar.orientation`: the orientation for which the inclusion into the plane
  preserves orientation, with `BordismB.IsPlanarCollar.preservesAt_of_coe` to compare the collar
  with it;
* `BordismB.IsPlanarCollar.elim`: two collars with disjoint images make up a collar.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map which preserves orientation at a point has bijective differential there. -/
theorem Orientation.PreservesAt.bijective_mfderiv {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt o' f x) : Bijective (mfderiv I I' f x) := by
  obtain ⟨A, hA, -⟩ := h
  have e : (mfderiv I I' f x : TangentSpace I x → TangentSpace I' (f x)) = A :=
    funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

end Manifold

namespace BordismB

section Collar

/-- The map `[0, ∞) × (B ⊕ B') → Y` which is `c` on `[0, ∞) × B` and `c'` on `[0, ∞) × B'`. -/
def elimCollar {B B' Y : Type*} (c : EuclideanHalfSpace 1 × B → Y)
    (c' : EuclideanHalfSpace 1 × B' → Y) (p : EuclideanHalfSpace 1 × (B ⊕ B')) : Y :=
  Sum.elim (fun b => c (p.1, b)) (fun b => c' (p.1, b)) p.2

theorem elimCollar_eq {B B' Y : Type*} (c : EuclideanHalfSpace 1 × B → Y)
    (c' : EuclideanHalfSpace 1 × B' → Y) :
    elimCollar c c' = Sum.elim c c' ∘ Equiv.prodSumDistrib (EuclideanHalfSpace 1) B B' := by
  funext p
  rcases p with ⟨t, b | b⟩ <;> rfl

/-- The image of the map made of two collars is the union of their images. -/
theorem range_elimCollar {B B' Y : Type*} (c : EuclideanHalfSpace 1 × B → Y)
    (c' : EuclideanHalfSpace 1 × B' → Y) : range (elimCollar c c') = range c ∪ range c' := by
  rw [elimCollar_eq, (Equiv.prodSumDistrib (EuclideanHalfSpace 1) B B').surjective.range_comp,
    Set.Sum.elim_range]

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  {B' : Type} [TopologicalSpace B'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B'] {S : Set ℂ}

/-- The map `c : [0, ∞) × B → S` is a collar in the subset `S` of the plane: an open embedding
which is smooth as a map into the plane and has, at every point, a local inverse defined on the
plane which is smooth on `S`. -/
def IsPlanarCollar (S : Set ℂ) (c : EuclideanHalfSpace 1 × B → S) : Prop :=
  IsOpenEmbedding c ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p => (c p : ℂ)) ∧
    ∀ p, ∃ φ : ℂ → EuclideanHalfSpace 1 × B,
      ContMDiffWithinAt 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ∞ φ S (c p) ∧ φ (c p) = p ∧
        ∀ᶠ z in 𝓝[S] (c p : ℂ), (c (φ z) : ℂ) = z

/-- A map from the half-infinite cylinder over the empty manifold is a collar. -/
theorem IsPlanarCollar.of_isEmpty [IsEmpty B] (c : EuclideanHalfSpace 1 × B → S) :
    IsPlanarCollar S c :=
  ⟨IsOpenEmbedding.of_isEmpty c, fun p => isEmptyElim p, fun p => isEmptyElim p⟩

/-- Two collars in `S` with disjoint images make up a collar. -/
theorem IsPlanarCollar.elim {c : EuclideanHalfSpace 1 × B → S}
    {c' : EuclideanHalfSpace 1 × B' → S} (h : IsPlanarCollar S c) (h' : IsPlanarCollar S c')
    (hd : Disjoint (range c) (range c')) : IsPlanarCollar S (elimCollar c c') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [elimCollar_eq]
    have hinj : Injective (Sum.elim c c') :=
      Sum.elim_injective.2 ⟨h.1.injective, h'.1.injective, fun a b hab =>
        Set.disjoint_left.1 hd (mem_range_self a) (hab ▸ mem_range_self b)⟩
    exact (IsOpenEmbedding.sumElim h.1 h'.1 hinj).comp
      (Homeomorph.prodSumDistrib (X := EuclideanHalfSpace 1) (Y := B) (Z := B')).isOpenEmbedding
  · have e : (fun p => ((elimCollar c c' p : S) : ℂ)) =
        Sum.elim (fun p => (c p : ℂ)) (fun p => (c' p : ℂ)) ∘
          Diffeomorph.prodSumDistrib (𝓡 1) (𝓡∂ 1) B B' (EuclideanHalfSpace 1) ∞ := by
      funext p
      rcases p with ⟨t, b | b⟩ <;> rfl
    rw [e]
    exact (ContMDiff.sumElim h.2.1 h'.2.1).comp (Diffeomorph.contMDiff _)
  · rintro ⟨t, b | b⟩
    · obtain ⟨φ, hφ, hφp, hφc⟩ := h.2.2 (t, b)
      refine ⟨Prod.map id Sum.inl ∘ φ, ?_, ?_, ?_⟩
      · have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
            (Prod.map id Sum.inl : EuclideanHalfSpace 1 × B → EuclideanHalfSpace 1 × (B ⊕ B')) :=
          contMDiff_id.prodMap ContMDiff.inl
        exact h1.contMDiffAt.comp_contMDiffWithinAt _ hφ
      · change Prod.map id Sum.inl (φ (c (t, b))) = (t, Sum.inl b)
        rw [hφp]
        rfl
      · exact hφc
    · obtain ⟨φ, hφ, hφp, hφc⟩ := h'.2.2 (t, b)
      refine ⟨Prod.map id Sum.inr ∘ φ, ?_, ?_, ?_⟩
      · have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
            (Prod.map id Sum.inr : EuclideanHalfSpace 1 × B' → EuclideanHalfSpace 1 × (B ⊕ B')) :=
          contMDiff_id.prodMap ContMDiff.inr
        exact h1.contMDiffAt.comp_contMDiffWithinAt _ hφ
      · change Prod.map id Sum.inr (φ (c' (t, b))) = (t, Sum.inr b)
        rw [hφp]
        rfl
      · exact hφc

end Collar

section Structure

open Manifold

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  [IsManifold (𝓡 1) ∞ B] {S : Set ℂ} {c : EuclideanHalfSpace 1 × B → S}

/-- A collar `c : [0, ∞) × B → S`, read on the cylinder `[0, ∞) × B` charted over the
half-plane. -/
def planarCollarMap (c : EuclideanHalfSpace 1 × B → S)
    (x : ProdOverHalfSpace 1 (EuclideanHalfSpace 1 × B)) : S :=
  c ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x)

theorem planarCollarMap_apply (c : EuclideanHalfSpace 1 × B → S)
    (p : EuclideanHalfSpace 1 × B) :
    planarCollarMap c (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞ p) = c p := by
  rw [planarCollarMap, Diffeomorph.symm_apply_apply]

namespace IsPlanarCollar

variable (h : IsPlanarCollar S c)
include h

theorem isLocalHomeomorph_map : IsLocalHomeomorph (planarCollarMap c) :=
  (h.1.comp (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B)
    ∞).symm.toHomeomorph.isOpenEmbedding).isLocalHomeomorph

theorem injective_map : Injective (planarCollarMap c) :=
  h.1.injective.comp (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm.injective

theorem contMDiff_map :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun x => (planarCollarMap c x : ℂ) :=
  h.2.1.comp (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm.contMDiff

theorem exists_inverse_map (x : ProdOverHalfSpace 1 (EuclideanHalfSpace 1 × B)) :
    ∃ φ : ℂ → ProdOverHalfSpace 1 (EuclideanHalfSpace 1 × B),
      ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ S (planarCollarMap c x) ∧
        φ (planarCollarMap c x) = x ∧
          ∀ᶠ z in 𝓝[S] (planarCollarMap c x : ℂ), (planarCollarMap c (φ z) : ℂ) = z := by
  obtain ⟨φ, hφ, hφp, hφc⟩ :=
    h.2.2 ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x)
  refine ⟨fun z => ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞ (φ z), ?_, ?_, ?_⟩
  · exact (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B)
      ∞).contMDiff.contMDiffAt.comp_contMDiffWithinAt _ hφ
  · change ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞
      (φ (c ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x))) = x
    rw [hφp, Diffeomorph.apply_symm_apply]
  · filter_upwards [hφc] with z hz
    rw [planarCollarMap_apply]
    exact hz

omit h in
theorem range_map : range (planarCollarMap c) = range c := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, planarCollarMap_apply c p⟩

variable (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c)
include hcover

omit h in
theorem cover_map (z : S) : (z : ℂ) ∈ interior S ∨ z ∈ range (planarCollarMap c) := by
  rw [range_map]
  exact hcover z

/-- The charts of a subset `S` of the plane which is the union of its interior and of a
collar. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) S :=
  CollaredDomain.chartedSpace h.isLocalHomeomorph_map (cover_map hcover)

theorem isManifold :
    letI := h.chartedSpace hcover
    IsManifold (𝓡∂ 2) ∞ S :=
  CollaredDomain.isManifold h.isLocalHomeomorph_map (cover_map hcover) h.injective_map
    h.contMDiff_map h.exists_inverse_map

/-- The collar is a local diffeomorphism from the cylinder `[0, ∞) × B`. -/
theorem isLocalDiffeomorph :
    letI := h.chartedSpace hcover
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c := by
  let _ := h.chartedSpace hcover
  have h1 := CollaredDomain.isLocalDiffeomorph_collar h.isLocalHomeomorph_map (cover_map hcover)
    h.injective_map h.contMDiff_map h.exists_inverse_map
  intro p
  exact ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).isLocalDiffeomorph p).comp
    (𝓡∂ 2) S (h1 _)

/-- The inclusion of `S` into the plane is smooth. -/
theorem contMDiff_subtypeVal :
    letI := h.chartedSpace hcover
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : S → ℂ) :=
  CollaredDomain.contMDiff_subtypeVal h.isLocalHomeomorph_map (cover_map hcover) h.injective_map
    h.contMDiff_map h.exists_inverse_map

/-- A map into `S` is smooth at a point as soon as it is smooth there as a map into the
plane. -/
theorem contMDiffAt_of_coe {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {J : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace HZ Z] {f : Z → S} {z₀ : Z}
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun z => (f z : ℂ)) z₀) :
    letI := h.chartedSpace hcover
    ContMDiffAt J (𝓡∂ 2) ∞ f z₀ :=
  CollaredDomain.contMDiffAt_of_coe h.isLocalHomeomorph_map (cover_map hcover) h.injective_map
    h.contMDiff_map h.exists_inverse_map hf

/-- The boundary of `S` is the image of the end `{0} × B` of the collar. -/
theorem boundary_eq :
    letI := h.chartedSpace hcover
    (𝓡∂ 2).boundary S = c '' {p | p.1.1 0 = 0} := by
  let _ := h.chartedSpace hcover
  have h1 := CollaredDomain.boundary_eq h.isLocalHomeomorph_map (cover_map hcover)
    h.injective_map h.contMDiff_map h.exists_inverse_map
  rw [h1, ProdOverHalfSpace.boundary_eq, ModelWithCorners.boundary_of_boundaryless_right,
    DoubleModels.boundary_euclideanHalfSpace, image_image]
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp, mem_univ _⟩, rfl⟩

/-- The differential of the inclusion of `S` into the plane is bijective at every point, as soon
as the differential of the collar, as a map into the plane, is. -/
theorem bijective_mfderiv_subtypeVal
    (himm : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => (c p : ℂ)) p))
    (z : S) :
    letI := h.chartedSpace hcover
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) z) := by
  refine CollaredDomain.bijective_mfderiv_subtypeVal h.isLocalHomeomorph_map (cover_map hcover)
    h.injective_map h.contMDiff_map h.exists_inverse_map (fun x => ?_) z
  have hg : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => (c p : ℂ))
      ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x) :=
    (h.2.1 _).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1))
      (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x :=
    ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm.contMDiff
      x).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x => (planarCollarMap c x : ℂ)) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => (c p : ℂ))
        ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x)).comp
        (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1))
          (ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x) :=
    mfderiv_comp x hg hf
  have h2 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x => (planarCollarMap c x : ℂ)) x :
        EuclideanSpace ℝ (Fin 2) → ℂ) =
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => (c p : ℂ))
        ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B) ∞).symm x)) ∘
        ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B)
          ∞).symm.mfderivToContinuousLinearEquiv (by simp) x) := by
    rw [h1]
    rfl
  rw [h2]
  exact (himm _).comp ((ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × B)
    ∞).symm.mfderivToContinuousLinearEquiv (by simp) x).bijective

variable (himm : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => (c p : ℂ)) p))

/-- The orientation of a subset `S` of the plane which is the union of its interior and of a
collar: the one for which the inclusion into the plane preserves orientation, the plane having
its standard orientation. -/
def orientation :
    letI := h.chartedSpace hcover
    haveI := h.isManifold hcover
    Manifold.Orientation (𝓡∂ 2) S :=
  letI := h.chartedSpace hcover
  haveI := h.isManifold hcover
  PlanarDomain.planeOrientation.comap Subtype.val
    ((h.contMDiff_subtypeVal hcover).of_le (by simp)) (h.bijective_mfderiv_subtypeVal hcover himm)

/-- The inclusion of `S` into the plane preserves orientation. -/
theorem preserves_subtypeVal :
    letI := h.chartedSpace hcover
    haveI := h.isManifold hcover
    (h.orientation hcover himm).Preserves PlanarDomain.planeOrientation (Subtype.val : S → ℂ) :=
  letI := h.chartedSpace hcover
  haveI := h.isManifold hcover
  Manifold.Orientation.preserves_comap _ _ _ _

/-- A differentiable map into `S` preserves orientation at a point as soon as it does so as a
map into the plane. -/
theorem preservesAt_of_coe {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {J : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace HZ Z] [IsManifold J 1 Z] {oZ : Manifold.Orientation J Z} {f : Z → S} {z₀ : Z}
    (hf : oZ.PreservesAt PlanarDomain.planeOrientation (fun z => (f z : ℂ)) z₀) :
    letI := h.chartedSpace hcover
    haveI := h.isManifold hcover
    MDifferentiableAt J (𝓡∂ 2) f z₀ → oZ.PreservesAt (h.orientation hcover himm) f z₀ := by
  let _ := h.chartedSpace hcover
  have := h.isManifold hcover
  intro hfd
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (h.preserves_subtypeVal hcover himm (f z₀)) hf
    (((h.contMDiff_subtypeVal hcover) (f z₀)).mdifferentiableAt (by simp)) hfd

/-- A differentiable map into `S` reverses orientation at a point as soon as it does so as a
map into the plane. -/
theorem preservesAt_neg_of_coe {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {J : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace HZ Z] [IsManifold J 1 Z] {oZ : Manifold.Orientation J Z} {f : Z → S} {z₀ : Z}
    (hf : oZ.PreservesAt (-PlanarDomain.planeOrientation) (fun z => (f z : ℂ)) z₀) :
    letI := h.chartedSpace hcover
    haveI := h.isManifold hcover
    MDifferentiableAt J (𝓡∂ 2) f z₀ → oZ.PreservesAt (-h.orientation hcover himm) f z₀ := by
  let _ := h.chartedSpace hcover
  have := h.isManifold hcover
  intro hfd
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves_subtypeVal hcover himm (f z₀))) hf
    (((h.contMDiff_subtypeVal hcover) (f z₀)).mdifferentiableAt (by simp)) hfd

end IsPlanarCollar

end Structure

section Ends

open Manifold

variable {B₁ : Type} [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₁]
  [IsManifold (𝓡 1) ∞ B₁]
  {B₂ : Type} [TopologicalSpace B₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₂]
  [IsManifold (𝓡 1) ∞ B₂] {S : Set ℂ} {c : EuclideanHalfSpace 1 × (B₁ ⊕ B₂) → S}

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] in
/-- The inclusion `[0, ∞) × B₁ → [0, ∞) × (B₁ ⊕ B₂)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_id_inl :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map id Sum.inl : EuclideanHalfSpace 1 × B₁ → EuclideanHalfSpace 1 × (B₁ ⊕ B₂)) :=
  fun q => (isLocalDiffeomorphAt_inl q).comp ((𝓡∂ 1).prod (𝓡 1)) _
    ((Diffeomorph.prodSumDistrib (𝓡 1) (𝓡∂ 1) B₁ B₂ (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph _)

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] in
/-- The inclusion `[0, ∞) × B₂ → [0, ∞) × (B₁ ⊕ B₂)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_id_inr :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map id Sum.inr : EuclideanHalfSpace 1 × B₂ → EuclideanHalfSpace 1 × (B₁ ⊕ B₂)) :=
  fun q => (isLocalDiffeomorphAt_inr q).comp ((𝓡∂ 1).prod (𝓡 1)) _
    ((Diffeomorph.prodSumDistrib (𝓡 1) (𝓡∂ 1) B₁ B₂ (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph _)

namespace IsPlanarCollar

variable (h : IsPlanarCollar S c) (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c)
include h hcover

/-- The part of a collar over the first summand of `B₁ ⊕ B₂` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl :
    letI := h.chartedSpace hcover
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun p : EuclideanHalfSpace 1 × B₁ => c (p.1, Sum.inl p.2)) := by
  let _ := h.chartedSpace hcover
  intro q
  exact (isLocalDiffeomorph_prodMap_id_inl q).comp (𝓡∂ 2) S (h.isLocalDiffeomorph hcover _)

/-- The part of a collar over the second summand of `B₁ ⊕ B₂` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr :
    letI := h.chartedSpace hcover
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun p : EuclideanHalfSpace 1 × B₂ => c (p.1, Sum.inr p.2)) := by
  let _ := h.chartedSpace hcover
  intro q
  exact (isLocalDiffeomorph_prodMap_id_inr q).comp (𝓡∂ 2) S (h.isLocalDiffeomorph hcover _)

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] hcover in
theorem injective_inl :
    Injective (fun p : EuclideanHalfSpace 1 × B₁ => c (p.1, Sum.inl p.2)) := by
  intro p q hpq
  have h1 := h.1.injective hpq
  exact Prod.ext (Prod.mk.inj h1).1 (Sum.inl_injective (Prod.mk.inj h1).2)

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] hcover in
theorem injective_inr :
    Injective (fun p : EuclideanHalfSpace 1 × B₂ => c (p.1, Sum.inr p.2)) := by
  intro p q hpq
  have h1 := h.1.injective hpq
  exact Prod.ext (Prod.mk.inj h1).1 (Sum.inr_injective (Prod.mk.inj h1).2)

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] hcover in
theorem disjoint_range_inl_inr :
    Disjoint (range fun p : EuclideanHalfSpace 1 × B₁ => c (p.1, Sum.inl p.2))
      (range fun p : EuclideanHalfSpace 1 × B₂ => c (p.1, Sum.inr p.2)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  exact Sum.inr_ne_inl (congrArg Prod.snd (h.1.injective hq))

/-- The boundary of `S` is the union of the images of the two ends `{0} × B₁` and `{0} × B₂` of
a collar over `B₁ ⊕ B₂`. -/
theorem boundary_eq_union :
    letI := h.chartedSpace hcover
    (𝓡∂ 2).boundary S =
      (fun p : EuclideanHalfSpace 1 × B₁ => c (p.1, Sum.inl p.2)) '' {p | p.1.1 0 = 0} ∪
        (fun p : EuclideanHalfSpace 1 × B₂ => c (p.1, Sum.inr p.2)) '' {p | p.1.1 0 = 0} := by
  let _ := h.chartedSpace hcover
  rw [h.boundary_eq hcover]
  ext z
  constructor
  · rintro ⟨⟨t, b | b⟩, hp, rfl⟩
    · exact Or.inl ⟨(t, b), hp, rfl⟩
    · exact Or.inr ⟨(t, b), hp, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨(p.1, Sum.inl p.2), hp, rfl⟩
    · exact ⟨(p.1, Sum.inr p.2), hp, rfl⟩

end IsPlanarCollar

omit [IsManifold (𝓡 1) ∞ B₁] [IsManifold (𝓡 1) ∞ B₂] in
/-- A map out of `[0, ∞) × (B₁ ⊕ B₂)` whose two restrictions have bijective differentials has
bijective differentials. -/
theorem bijective_mfderiv_of_inl_of_inr {F : EuclideanHalfSpace 1 × (B₁ ⊕ B₂) → ℂ}
    (h₁ : ∀ p : EuclideanHalfSpace 1 × B₁, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun p : EuclideanHalfSpace 1 × B₁ => F (p.1, Sum.inl p.2)) p))
    (h₂ : ∀ p : EuclideanHalfSpace 1 × B₂, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun p : EuclideanHalfSpace 1 × B₂ => F (p.1, Sum.inr p.2)) p))
    (p : EuclideanHalfSpace 1 × (B₁ ⊕ B₂)) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) F p) := by
  rcases p with ⟨t, b | b⟩
  · rw [← mfderiv_comp_prodMap_id_inl F t b]
    exact h₁ (t, b)
  · rw [← mfderiv_comp_prodMap_id_inr F t b]
    exact h₂ (t, b)

end Ends

end BordismB
