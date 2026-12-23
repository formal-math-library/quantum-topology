/-
Ends glued of balls along several discs have the extension property.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BallEnds
import Canon.Lemmas.BordismPresentation.Signature.UnitObject

/-!
# Trees of balls

A space glued of a piece with the extension property and finitely many separate pieces with it,
each meeting the first in a part with it, has the extension property.  So a composite in which a
tensor product of balls or a product over several discs is followed by a ball has it: these are the
ends of the associator, the unitors and the braiding of the circle.

## Main definitions

* `IsTietzePartition D`: finitely many separate closed parts with the extension property.

## Main results

* `tietzeExtension_of_isGluing_partition`.
* `tietzeExtension_hom_tensor_comp`, `tietzeExtension_hom_assocApp_comp`,
  `tietzeExtension_hom_bApp_comp`.
* `tietzeExtension_hom_lApp`, `tietzeExtension_hom_rApp`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology CategoryTheory Bicategory BordismB BordismB.CSig Bordism
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid

noncomputable section

namespace BordismPresentation.Signature

/-- The space is the union of finitely many separate closed parts with the extension property. -/
structure IsTietzePartition {Y ι : Type} [TopologicalSpace Y] (D : ι → Set Y) : Prop where
  finite : Finite ι
  isClosed : ∀ i, IsClosed (D i)
  disjoint : Pairwise (Disjoint on D)
  cover : ∀ y, ∃ i, y ∈ D i
  tietze : ∀ i, TietzeExtension.{0, 0} (D i)

/-- The range of a closed embedding of a space with the extension property has it. -/
theorem tietzeExtension_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : X → Y}
    (hk : IsClosedEmbedding k) [TietzeExtension.{0, 0} X] : TietzeExtension.{0, 0} (range k) :=
  TietzeExtension.of_homeo hk.isEmbedding.toHomeomorph.symm

/-- The image of a part with the extension property by a closed embedding has it. -/
theorem tietzeExtension_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : X → Y}
    (hk : IsClosedEmbedding k) {D : Set X} (hD : IsClosed D) (h : TietzeExtension.{0, 0} D) :
    TietzeExtension.{0, 0} (k '' D) := by
  have := tietzeExtension_range (hk.comp hD.isClosedEmbedding_subtypeVal)
  exact TietzeExtension.of_homeo (Homeomorph.setCongr
    (show k '' D = range (k ∘ ((↑) : D → X)) by rw [range_comp, Subtype.range_coe]))

/-- The union of two closed parts with the extension property which meet in a part with it. -/
theorem tietzeExtension_union {Y : Type} [MetricSpace Y] {P Q : Set Y} (hP : IsClosed P)
    (hQ : IsClosed Q) [TietzeExtension.{0, 0} P] [TietzeExtension.{0, 0} Q]
    (h : TietzeExtension.{0, 0} ↥(P ∩ Q)) : TietzeExtension.{0, 0} ↥(P ∪ Q) := by
  have nP : P.Nonempty := nonempty_coe_sort.1 (nonempty_of_tietzeExtension P)
  have nQ : Q.Nonempty := nonempty_coe_sort.1 (nonempty_of_tietzeExtension Q)
  let d : C(↥(P ∪ Q), ℝ) := ⟨fun z => Metric.infDist (z : Y) P - Metric.infDist (z : Y) Q,
    ((Metric.continuous_infDist_pt _).comp continuous_subtype_val).sub
      ((Metric.continuous_infDist_pt _).comp continuous_subtype_val)⟩
  have hd : ∀ z : ↥(P ∪ Q), ((z : Y) ∈ P ↔ d z ≤ 0) ∧ ((z : Y) ∈ Q ↔ 0 ≤ d z) := fun z => by
    have h₁ := hP.mem_iff_infDist_zero nP (x := (z : Y))
    have h₂ := hQ.mem_iff_infDist_zero nQ (x := (z : Y))
    have n₁ : 0 ≤ Metric.infDist (z : Y) P := Metric.infDist_nonneg
    have n₂ : 0 ≤ Metric.infDist (z : Y) Q := Metric.infDist_nonneg
    show (_ ↔ Metric.infDist (z : Y) P - Metric.infDist (z : Y) Q ≤ 0) ∧
      (_ ↔ 0 ≤ Metric.infDist (z : Y) P - Metric.infDist (z : Y) Q)
    rcases z.2 with hz | hz
    · have hz' := h₁.1 hz
      exact ⟨iff_of_true hz (by linarith),
        h₂.trans ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · have hz' := h₂.1 hz
      exact ⟨h₁.trans ⟨fun h => by linarith, fun h => by linarith⟩,
        iff_of_true hz (by linarith)⟩
  have e : ∀ R : Set Y, R ⊆ P ∪ Q → TietzeExtension.{0, 0} R →
      TietzeExtension.{0, 0} ↥((↑) ⁻¹' R : Set ↥(P ∪ Q)) := fun R hR hT =>
    TietzeExtension.of_homeo
      ((IsEmbedding.subtypeVal.homeomorphImage ((↑) ⁻¹' R : Set ↥(P ∪ Q))).trans
        (Homeomorph.setCongr (by rwa [Subtype.image_preimage_coe, inter_eq_right])))
  have := e P subset_union_left ‹_›
  have := e Q subset_union_right ‹_›
  have : TietzeExtension.{0, 0}
      ↥(((↑) ⁻¹' P : Set ↥(P ∪ Q)) ∩ (↑) ⁻¹' Q) :=
    e (P ∩ Q) (inter_subset_left.trans subset_union_left) h
  exact tietzeExtension_of_union (P := ((↑) : ↥(P ∪ Q) → Y) ⁻¹' P)
    (Q := ((↑) : ↥(P ∪ Q) → Y) ⁻¹' Q) d
    (Set.ext fun z => (hd z).1) (Set.ext fun z => (hd z).2)

variable {A B C : Obj}

/-- **Several balls on one.**  A partition of the first bounding 3-manifold which cuts the seam in
parts with the extension property gives the gluing the extension property. -/
theorem tietzeExtension_of_isGluing_partition {f : CSig.Hom A B} {g : CSig.Hom B C}
    {h : CSig.Hom A C} {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂) {ι : Type}
    {P : ι → Set f.bounding.carrier} (hP : IsTietzePartition P)
    (hseam : ∀ i, TietzeExtension.{0, 0}
      ↥{y : B.bounding.carrier | f.boundaryIncl (f.inclOut y) ∈ P i})
    [TietzeExtension.{0, 0} g.bounding.carrier] : TietzeExtension.{0, 0} h.bounding.carrier := by
  obtain ⟨-, hl, -, -, -, -⟩ := hh
  let _ : TopologicalSpace.MetrizableSpace h.bounding.carrier :=
    Manifold.metrizableSpace ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) h.bounding.carrier
  let _ : MetricSpace h.bounding.carrier :=
    TopologicalSpace.metrizableSpaceMetric h.bounding.carrier
  have := hP.finite
  let _ := Fintype.ofFinite ι
  have e₁ : IsClosedEmbedding k₁ := hl.1.1.isClosedEmbedding hl.2.1.1
  have e₂ : IsClosedEmbedding k₂ := hl.1.2.isClosedEmbedding hl.2.1.2
  have e₀ := isClosedEmbedding_boundaryIncl_inclOut f
  suffices H : ∀ s : Finset ι, IsClosed (range k₂ ∪ ⋃ i ∈ s, k₁ '' P i) ∧
      TietzeExtension.{0, 0} ↥(range k₂ ∪ ⋃ i ∈ s, k₁ '' P i) by
    have := (H Finset.univ).2
    have hu : range k₂ ∪ ⋃ i ∈ Finset.univ, k₁ '' P i = univ := eq_univ_of_forall fun z => by
      rcases hl.2.2.1.1.ge (mem_univ z) with ⟨a, rfl⟩ | hz
      · obtain ⟨i, hi⟩ := hP.cover a
        exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, mem_image_of_mem k₁ hi⟩)
      · exact Or.inl hz
    exact TietzeExtension.of_homeo
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hu.symm))
  intro s
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simpa using e₂.isClosed_range, ?_⟩
    have := tietzeExtension_range e₂
    exact TietzeExtension.of_homeo (Homeomorph.setCongr
      (show (range k₂ ∪ ⋃ i ∈ (∅ : Finset ι), k₁ '' P i) = range k₂ by simp))
  | insert j s hj ih =>
    obtain ⟨hc, hT⟩ := ih
    have hcj : IsClosed (k₁ '' P j) := e₁.isClosedMap _ (hP.isClosed j)
    have := tietzeExtension_image e₁ (hP.isClosed j) (hP.tietze j)
    have hmeet : k₁ '' P j ∩ (range k₂ ∪ ⋃ i ∈ s, k₁ '' P i) =
        k₁ '' ((fun y => f.boundaryIncl (f.inclOut y)) ''
          {y | f.boundaryIncl (f.inclOut y) ∈ P j}) := by
      ext z
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb⟩ | hz⟩
        · obtain ⟨y, hy, -⟩ := (hl.2.2.1.2 a b).1 hb.symm
          exact ⟨_, ⟨y, (congrArg (· ∈ P j) hy).mp ha, rfl⟩, congrArg k₁ hy.symm⟩
        · obtain ⟨i, hi, a', ha', e⟩ := mem_iUnion₂.1 hz
          obtain rfl := hl.2.1.1 e
          exact (Set.disjoint_left.1 (hP.disjoint (fun h => hj (h ▸ hi) : i ≠ j)) ha' ha).elim
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨mem_image_of_mem k₁ hy, Or.inl ⟨_, ((hl.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩⟩
    have e : range k₂ ∪ ⋃ i ∈ insert j s, k₁ '' P i =
        k₁ '' P j ∪ (range k₂ ∪ ⋃ i ∈ s, k₁ '' P i) := by
      rw [Finset.set_biUnion_insert, union_left_comm]
    have hS : IsClosed {y | f.boundaryIncl (f.inclOut y) ∈ P j} :=
      (hP.isClosed j).preimage e₀.continuous
    have hI : TietzeExtension.{0, 0} ↥(k₁ '' ((fun y => f.boundaryIncl (f.inclOut y)) ''
        {y | f.boundaryIncl (f.inclOut y) ∈ P j})) :=
      tietzeExtension_image e₁ (e₀.isClosedMap _ hS) (tietzeExtension_image e₀ hS (hseam j))
    have hJ : TietzeExtension.{0, 0} ↥(k₁ '' P j ∩ (range k₂ ∪ ⋃ i ∈ s, k₁ '' P i)) :=
      @TietzeExtension.of_homeo _ _ _ _ hI (Homeomorph.setCongr hmeet)
    have := tietzeExtension_union hcj hc hJ
    rw [e]
    exact ⟨hcj.union hc, this⟩

/-- Partitions of the two summands give a partition of a disjoint union. -/
theorem IsTietzePartition.sum {X₁ X₂ Y ι₁ ι₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y] {D₁ : ι₁ → Set X₁} {D₂ : ι₂ → Set X₂} (h₁ : IsTietzePartition D₁)
    (h₂ : IsTietzePartition D₂) {s₁ : X₁ → Y} {s₂ : X₂ → Y} (e₁ : IsClosedEmbedding s₁)
    (e₂ : IsClosedEmbedding s₂) (hs : IsCompl (range s₁) (range s₂)) :
    IsTietzePartition (Sum.elim (fun i => s₁ '' D₁ i) fun i => s₂ '' D₂ i) where
  finite := have := h₁.finite; have := h₂.finite; inferInstance
  isClosed := Sum.rec (fun i => e₁.isClosedMap _ (h₁.isClosed i))
    fun i => e₂.isClosedMap _ (h₂.isClosed i)
  disjoint := by
    rintro (i | i) (j | j) hij
    · exact disjoint_image_of_injective e₁.injective
        (h₁.disjoint fun h => hij (congrArg Sum.inl h))
    · exact hs.disjoint.mono (image_subset_range _ _) (image_subset_range _ _)
    · exact hs.disjoint.symm.mono (image_subset_range _ _) (image_subset_range _ _)
    · exact disjoint_image_of_injective e₂.injective
        (h₂.disjoint fun h => hij (congrArg Sum.inr h))
  cover y := by
    rcases (hs.sup_eq_top.ge (Set.mem_univ y) : y ∈ range s₁ ∪ range s₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨i, hi⟩ := h₁.cover x
      exact ⟨Sum.inl i, mem_image_of_mem s₁ hi⟩
    · obtain ⟨i, hi⟩ := h₂.cover x
      exact ⟨Sum.inr i, mem_image_of_mem s₂ hi⟩
  tietze := Sum.rec (fun i => tietzeExtension_image e₁ (h₁.isClosed i) (h₁.tietze i))
    fun i => tietzeExtension_image e₂ (h₂.isClosed i) (h₂.tietze i)

/-- A space with the extension property is one part. -/
theorem isTietzePartition_univ (Y : Type) [TopologicalSpace Y] [TietzeExtension.{0, 0} Y] :
    IsTietzePartition fun _ : PUnit.{1} => (univ : Set Y) where
  finite := inferInstance
  isClosed _ := isClosed_univ
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim
  cover y := ⟨PUnit.unit, mem_univ y⟩
  tietze _ := TietzeExtension.of_homeo (Homeomorph.Set.univ Y)

/-- A product over several discs, followed by a ball, has the extension property. -/
theorem tietzeExtension_of_product_gluing {f : CSig.Hom A B} {g : CSig.Hom B C}
    {h : CSig.Hom A C} {a₁ : f.bordism.carrier → h.bordism.carrier}
    {a₂ : g.bordism.carrier → h.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} (hh : f.IsGluing g h a₁ a₂ k₁ k₂)
    {Φ : A.bounding.carrier → B.bounding.carrier} (hf : f.IsProductOver Φ) (hΦ : Surjective Φ)
    {ι : Type} {D : ι → Set A.bounding.carrier} (hD : IsTietzePartition D)
    [TietzeExtension.{0, 0} g.bounding.carrier] : TietzeExtension.{0, 0} h.bounding.carrier := by
  obtain ⟨φ, c, e, -, -, -, h₁, -⟩ := hf
  refine tietzeExtension_of_isGluing_partition hh (P := fun i => e '' (univ ×ˢ D i))
    ⟨hD.finite, fun i => e.isClosedMap _ (isClosed_univ.prod (hD.isClosed i)),
      fun i j hij => disjoint_image_of_injective e.injective
        (Set.disjoint_prod.2 (Or.inr (hD.disjoint hij))),
      fun z => ?_, fun i => ?_⟩ fun i => ?_
  · obtain ⟨i, hi⟩ := hD.cover (e.symm z).2
    exact ⟨i, e.symm z, ⟨mem_univ _, hi⟩, e.apply_symm_apply z⟩
  · have := hD.tietze i
    have : TietzeExtension.{0, 0} (Icc (0 : ℝ) 1) := unitInterval.instTietzeExtension
    exact TietzeExtension.of_homeo
      ((e.image (univ ×ˢ D i)).symm.trans ((Homeomorph.Set.prod _ _).trans
        ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))))
  · have e₀ := isClosedEmbedding_boundaryIncl_inclOut f
    have hinj : IsClosedEmbedding fun p : A.bounding.carrier => e (1, p) :=
      e.isClosedEmbedding.comp ((Continuous.prodMk_right (1 : Icc (0 : ℝ) 1)).isClosedEmbedding
        fun _ _ h => (Prod.ext_iff.1 h).2)
    have hS : (fun y => f.boundaryIncl (f.inclOut y)) ''
        {y | f.boundaryIncl (f.inclOut y) ∈ e '' (univ ×ˢ D i)} =
          (fun p => e (1, p)) '' D i := by
      ext z
      constructor
      · rintro ⟨y, ⟨⟨u, p⟩, ⟨-, hp⟩, hup⟩, rfl⟩
        obtain ⟨p', rfl⟩ := hΦ y
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (e.injective (hup.trans (h₁ p').symm))
        exact ⟨p, hp, h₁ p⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Φ p, ⟨(1, p), ⟨mem_univ _, hp⟩, h₁ p⟩, (h₁ p).symm⟩
    have := tietzeExtension_image hinj (hD.isClosed i) (hD.tietze i)
    exact TietzeExtension.of_homeo ((e₀.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr hS))

section Cells

variable {M : ComponentwiseSignatureBordismBicategory} {a a' b b' c : M.toSymMonBicat.carrier}

/-- The two bounding surfaces of the summands of an object, as closed embeddings. -/
theorem isClosedEmbedding_boundSum (a b : M.toSymMonBicat.carrier) :
    IsClosedEmbedding (M.boundSumInl a b) ∧ IsClosedEmbedding (M.boundSumInr a b) ∧
      IsCompl (range (M.boundSumInl a b)) (range (M.boundSumInr a b)) := by
  obtain ⟨⟨⟨hi, hi'⟩, hc, ⟨hd, -⟩, hd', -⟩, -⟩ := M.obj_tensor a b
  exact ⟨hd.contMDiff.continuous.isClosedEmbedding hi,
    hd'.contMDiff.continuous.isClosedEmbedding hi', hc⟩

/-- The partition of the bounding surface of a tensor product. -/
theorem isTietzePartition_tensorObj {ι₁ ι₂ : Type} {D₁ : ι₁ → Set (M.obj a).bounding.carrier}
    {D₂ : ι₂ → Set (M.obj b).bounding.carrier} (h₁ : IsTietzePartition D₁)
    (h₂ : IsTietzePartition D₂) :
    IsTietzePartition
      (Sum.elim (fun i => M.boundSumInl a b '' D₁ i) fun i => M.boundSumInr a b '' D₂ i) :=
  h₁.sum h₂ (isClosedEmbedding_boundSum a b).1 (isClosedEmbedding_boundSum a b).2.1
    (isClosedEmbedding_boundSum a b).2.2

/-- A tensor product of two balls followed by a ball has the extension property. -/
theorem tietzeExtension_hom_tensor_comp (f : a ⟶ b) (f' : a' ⟶ b')
    (g : M.toSymMonBicat.monoidal.tensorObj b b' ⟶ c)
    [TietzeExtension.{0, 0} (M.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom f').bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj b).bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj b').bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom g).bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (M.toSymMonBicat.monoidal.tensorHom f f' ≫ g)).bounding.carrier := by
  obtain ⟨-, -, ⟨⟨hk, hk'⟩, hc, ⟨hd, -⟩, hd', -⟩, -, -, -, -, ho, ho', -⟩ :=
    M.isTensorUnion.1 f f'
  obtain ⟨et, et', hct⟩ := isClosedEmbedding_boundSum b b'
  have ek := hd.contMDiff.continuous.isClosedEmbedding hk
  have ek' := hd'.contMDiff.continuous.isClosedEmbedding hk'
  have hmem : ∀ y, ((M.hom (M.toSymMonBicat.monoidal.tensorHom f f')).boundaryIncl
      ((M.hom (M.toSymMonBicat.monoidal.tensorHom f f')).inclOut y) ∈
        range (M.boundTensorInl f f') ↔ y ∈ range (M.boundSumInl b b')) ∧
    ((M.hom (M.toSymMonBicat.monoidal.tensorHom f f')).boundaryIncl
      ((M.hom (M.toSymMonBicat.monoidal.tensorHom f f')).inclOut y) ∈
        range (M.boundTensorInr f f') ↔ y ∈ range (M.boundSumInr b b')) := fun y => by
    rcases (hct.sup_eq_top.ge (Set.mem_univ y) :
        y ∈ range (M.boundSumInl b b') ∪ range (M.boundSumInr b b')) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨iff_of_true ⟨_, (ho _ p).symm⟩ (mem_range_self p),
        iff_of_false (Set.disjoint_left.1 hc.disjoint ⟨_, (ho _ p).symm⟩)
          (Set.disjoint_left.1 hct.disjoint (mem_range_self p))⟩
    · exact ⟨iff_of_false (Set.disjoint_right.1 hc.disjoint ⟨_, (ho' _ p).symm⟩)
          (Set.disjoint_right.1 hct.disjoint (mem_range_self p)),
        iff_of_true ⟨_, (ho' _ p).symm⟩ (mem_range_self p)⟩
  refine tietzeExtension_of_isGluing_partition (M.bicategoryCells.isGluing _ g)
    ((isTietzePartition_univ _).sum (isTietzePartition_univ _) ek ek' hc) ?_
  have := tietzeExtension_range et
  have := tietzeExtension_range et'
  rintro (i | i)
  · exact TietzeExtension.of_homeo (Homeomorph.setCongr (Set.ext fun y => by
      simpa using (hmem y).1) : _ ≃ₜ range (M.boundSumInl b b'))
  · exact TietzeExtension.of_homeo (Homeomorph.setCongr (Set.ext fun y => by
      simpa using (hmem y).2) : _ ≃ₜ range (M.boundSumInr b b'))

/-- The associator followed by a ball has the extension property. -/
theorem tietzeExtension_hom_assocApp_comp {d : M.toSymMonBicat.carrier}
    (g : M.toSymMonBicat.monoidal.tensorObj a (M.toSymMonBicat.monoidal.tensorObj b c) ⟶ d)
    [TietzeExtension.{0, 0} (M.obj a).bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj b).bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj c).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom g).bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (M.toSymMonBicat.monoidal.assocApp a b c ≫ g)).bounding.carrier := by
  obtain ⟨⟨Φ, ⟨m₁, m₂, m₃⟩, hΦ⟩, -⟩ := M.productCells.1 a b c
  refine tietzeExtension_of_product_gluing (M.bicategoryCells.isGluing _ g) hΦ (fun y => ?_)
    (isTietzePartition_tensorObj (isTietzePartition_tensorObj (isTietzePartition_univ _)
      (isTietzePartition_univ _)) (isTietzePartition_univ _))
  rcases ((isClosedEmbedding_boundSum a _).2.2.sup_eq_top.ge (Set.mem_univ y) : y ∈ _ ∪ _)
    with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, m₁ p⟩
  · rcases ((isClosedEmbedding_boundSum b c).2.2.sup_eq_top.ge (Set.mem_univ p) : p ∈ _ ∪ _)
      with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨_, m₂ q⟩
    · exact ⟨_, m₃ q⟩

/-- The braiding followed by a ball has the extension property. -/
theorem tietzeExtension_hom_bApp_comp (g : M.toSymMonBicat.monoidal.tensorObj b a ⟶ c)
    [TietzeExtension.{0, 0} (M.obj a).bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj b).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom g).bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (M.toSymMonBicat.symmetric.braiding.bApp a b ≫ g)).bounding.carrier := by
  obtain ⟨⟨Φ, ⟨s₁, s₂⟩, hΦ⟩, -⟩ := M.productCells.2.2.2 a b
  refine tietzeExtension_of_product_gluing (M.bicategoryCells.isGluing _ g) hΦ (fun y => ?_)
    (isTietzePartition_tensorObj (isTietzePartition_univ _) (isTietzePartition_univ _))
  rcases ((isClosedEmbedding_boundSum b a).2.2.sup_eq_top.ge (Set.mem_univ y) : y ∈ _ ∪ _)
    with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, s₂ p⟩
  · exact ⟨_, s₁ p⟩

/-- The left unitor of a disc bounded object has the extension property. -/
theorem tietzeExtension_hom_lApp [TietzeExtension.{0, 0} (M.obj a).bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (M.toSymMonBicat.monoidal.tensorUnit.lApp a)).bounding.carrier := by
  obtain ⟨⟨Φ, -, hΦ⟩, -⟩ := M.productCells.2.1 a
  obtain ⟨-, e₂, hc⟩ := isClosedEmbedding_boundSum M.toSymMonBicat.monoidal.tensorUnit.unit a
  have := isEmpty_bounding_unit M
  have h := tietzeExtension_range e₂
  have : TietzeExtension.{0, 0} (M.obj (M.toSymMonBicat.monoidal.tensorObj
      M.toSymMonBicat.monoidal.tensorUnit.unit a)).bounding.carrier :=
    TietzeExtension.of_homeo ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
      (by simpa [range_eq_empty] using hc.sup_eq_top.symm : univ = range (M.boundSumInr _ a))))
  exact tietzeExtension_of_isProductOver hΦ

/-- The right unitor of a disc bounded object has the extension property. -/
theorem tietzeExtension_hom_rApp [TietzeExtension.{0, 0} (M.obj a).bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (M.toSymMonBicat.monoidal.tensorUnit.rApp a)).bounding.carrier := by
  obtain ⟨⟨Φ, -, hΦ⟩, -⟩ := M.productCells.2.2.1 a
  obtain ⟨e₁, -, hc⟩ := isClosedEmbedding_boundSum a M.toSymMonBicat.monoidal.tensorUnit.unit
  have := isEmpty_bounding_unit M
  have h := tietzeExtension_range e₁
  have : TietzeExtension.{0, 0} (M.obj (M.toSymMonBicat.monoidal.tensorObj a
      M.toSymMonBicat.monoidal.tensorUnit.unit)).bounding.carrier :=
    TietzeExtension.of_homeo ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
      (by simpa [range_eq_empty] using hc.sup_eq_top.symm : univ = range (M.boundSumInl a _))))
  exact tietzeExtension_of_isProductOver hΦ

end Cells

end BordismPresentation.Signature
