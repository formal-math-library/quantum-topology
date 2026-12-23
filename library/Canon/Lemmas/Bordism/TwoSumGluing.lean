/-
The disjoint union of two gluings along a face is a gluing along the disjoint union of the faces.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoSum
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Disjoint unions of gluings

Let `X` be a gluing of `A` and `B` along a face `F`, by maps `j₁ : A → X` and `j₂ : B → X`, and
let `X'` be a gluing of `A'` and `B'` along `F'`, by `j₁'` and `j₂'`.  Then `X ⊔ X'` is a gluing
of `A ⊔ A'` and `B ⊔ B'` along `F ⊔ F'`, by the disjoint unions of the maps
(`BordismB.IsSeamGluing.sum`), and conversely (`BordismB.isSeamGluing_sum_iff`).

For bordisms between bordisms this is the interchange of the disjoint union with the vertical
composition.  A vertical gluing also identifies the sides of the two pieces, stacked, with the
sides of the whole, through two maps of the segment `[0, 1]`.  A disjoint union of two vertical
gluings is a vertical gluing when both stack their sides by the same pair of maps
(`BordismB.TwoBordism.IsVerticalGluing.sum_of_sides`), in particular when one of the two has no
sides (`BordismB.TwoBordism.IsVerticalGluing.sum_of_isEmpty`), and a vertical gluing of
disjoint unions by disjoint unions of maps restricts to vertical gluings of the summands
(`BordismB.TwoBordism.IsVerticalGluing.of_sum`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

section Maps

variable {F A B X F' A' B' X' : Type*}
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {c₁' : EuclideanHalfSpace 1 × F' → A'} {c₂' : EuclideanHalfSpace 1 × F' → B'}
  {j₁ : A → X} {j₂ : B → X} {j₁' : A' → X'} {j₂' : B' → X'}

/-- Over the first summand of the face, the two-sided collar of a disjoint union of maps is the
two-sided collar of the first maps. -/
theorem seamBicollar_sum_inl (p : ℝ × F) :
    seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁')
        (Sum.map j₂ j₂') (p.1, Sum.inl p.2) = Sum.inl (seamBicollar c₁ c₂ j₁ j₂ p) := by
  unfold seamBicollar
  split_ifs <;> rfl

/-- Over the second summand of the face, the two-sided collar of a disjoint union of maps is the
two-sided collar of the second maps. -/
theorem seamBicollar_sum_inr (p : ℝ × F') :
    seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁')
        (Sum.map j₂ j₂') (p.1, Sum.inr p.2) = Sum.inr (seamBicollar c₁' c₂' j₁' j₂' p) := by
  unfold seamBicollar
  split_ifs <;> rfl

/-- A point of the first summand lies on the face of a disjoint union exactly when it lies on
the face of the first summand. -/
theorem inl_mem_image_sumCollar_iff {P : Type*} (f : P × F → A) (g : P × F' → A') (s : Set P)
    (a : A) :
    Sum.inl a ∈ Manifold.sumCollar f g '' {q | q.1 ∈ s} ↔ a ∈ f '' {q | q.1 ∈ s} := by
  rw [Manifold.image_sumCollar]
  constructor
  · rintro (⟨_, h, e⟩ | ⟨_, -, e⟩)
    · exact Sum.inl_injective e ▸ h
    · exact absurd e Sum.inr_ne_inl
  · exact fun h => Or.inl ⟨a, h, rfl⟩

/-- A point of the second summand lies on the face of a disjoint union exactly when it lies on
the face of the second summand. -/
theorem inr_mem_image_sumCollar_iff {P : Type*} (f : P × F → A) (g : P × F' → A') (s : Set P)
    (a : A') :
    Sum.inr a ∈ Manifold.sumCollar f g '' {q | q.1 ∈ s} ↔ a ∈ g '' {q | q.1 ∈ s} := by
  rw [Manifold.image_sumCollar]
  constructor
  · rintro (⟨_, -, e⟩ | ⟨_, h, e⟩)
    · exact absurd e Sum.inl_ne_inr
    · exact Sum.inr_injective e ▸ h
  · exact fun h => Or.inr ⟨a, h, rfl⟩

end Maps

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [T2Space A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {A' : Type} [TopologicalSpace A'] [ChartedSpace H A'] [IsManifold I ∞ A'] [T2Space A']
  {B' : Type} [TopologicalSpace B'] [ChartedSpace H B'] [IsManifold I ∞ B'] [T2Space B']
  {X' : Type} [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {c₁' : EuclideanHalfSpace 1 × F' → A'} {c₂' : EuclideanHalfSpace 1 × F' → B'}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {oA' : Manifold.Orientation I A'} {oB' : Manifold.Orientation I B'}
  {oX' : Manifold.Orientation I X'}
  {j₁ : A → X} {j₂ : B → X} {j₁' : A' → X'} {j₂' : B' → X'}

/-- **A disjoint union of gluings is a gluing.**  If `X` is a gluing of `A` and `B` along `F`
and `X'` is a gluing of `A'` and `B'` along `F'`, then `X ⊔ X'` is a gluing of `A ⊔ A'` and
`B ⊔ B'` along `F ⊔ F'`, by the disjoint unions of the maps. -/
theorem IsSeamGluing.sum (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (h' : IsSeamGluing I J c₁' c₂' oA' oB' oX' j₁' j₂') :
    IsSeamGluing I J (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (oA.sum oA')
      (oB.sum oB') (oX.sum oX') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  obtain ⟨⟨hc₁', hc₂'⟩, ⟨hi₁', hi₂'⟩, ⟨hr', he'⟩, hl₁', hl₂', hb', hcol₁', hcol₂'⟩ := h'
  refine ⟨⟨hc₁.sumMap hc₁', hc₂.sumMap hc₂'⟩,
    ⟨Sum.map_injective.2 ⟨hi₁, hi₁'⟩, Sum.map_injective.2 ⟨hi₂, hi₂'⟩⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    isFaceCollar_sumCollar_iff.2 ⟨hcol₁, hcol₁'⟩, isFaceCollar_sumCollar_iff.2 ⟨hcol₂, hcol₂'⟩⟩
  · rw [eq_univ_iff_forall]
    rintro (x | x)
    · rcases (eq_univ_iff_forall.1 hr x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inl a, rfl⟩
      · exact Or.inr ⟨Sum.inl b, rfl⟩
    · rcases (eq_univ_iff_forall.1 hr' x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inr a, rfl⟩
      · exact Or.inr ⟨Sum.inr b, rfl⟩
  · rintro (a | a) (b | b)
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (he a b).1 (Sum.inl_injective hab)
        exact ⟨Sum.inl y, rfl, rfl⟩
      · rintro ⟨y | y, ha, hb⟩
        · exact congrArg Sum.inl ((he a b).2 ⟨y, Sum.inl_injective ha, Sum.inl_injective hb⟩)
        · exact absurd ha Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inl_ne_inr
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd hb Sum.inr_ne_inl
        · exact absurd ha Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inr_ne_inl
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd ha Sum.inr_ne_inl
        · exact absurd hb Sum.inl_ne_inr
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (he' a b).1 (Sum.inr_injective hab)
        exact ⟨Sum.inr y, rfl, rfl⟩
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd ha Sum.inr_ne_inl
        · exact congrArg Sum.inr ((he' a b).2 ⟨y, Sum.inr_injective ha, Sum.inr_injective hb⟩)
  · rintro (a | a) ha
    · have ha' : a ∉ c₁ '' {p | p.1.1 0 = 0} := fun h =>
        ha ((inl_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl₁ a ha').1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff oA oA' oX oX' j₁ j₁' a).2 (hl₁ a ha').2⟩
    · have ha' : a ∉ c₁' '' {p | p.1.1 0 = 0} := fun h =>
        ha ((inr_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl₁' a ha').1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff oA oA' oX oX' j₁ j₁' a).2 (hl₁' a ha').2⟩
  · rintro (b | b) hb₀
    · have hb' : b ∉ c₂ '' {p | p.1.1 0 = 0} := fun h =>
        hb₀ ((inl_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl₂ b hb').1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff oB oB' oX oX' j₂ j₂' b).2 (hl₂ b hb').2⟩
    · have hb' : b ∉ c₂' '' {p | p.1.1 0 = 0} := fun h =>
        hb₀ ((inr_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl₂' b hb').1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff oB oB' oX oX' j₂ j₂' b).2 (hl₂' b hb').2⟩
  · rintro (y | y)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hfun : (fun q : ℝ × F => seamBicollar (Manifold.sumCollar c₁ c₁')
          (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂') (q.1, Sum.inl q.2)) =
          Sum.inl ∘ seamBicollar c₁ c₂ j₁ j₂ := funext fun q => seamBicollar_sum_inl q
      rw [hfun]
      exact isLocalDiffeomorphAt_inl_comp_iff.2 (hb y)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      have hfun : (fun q : ℝ × F' => seamBicollar (Manifold.sumCollar c₁ c₁')
          (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂') (q.1, Sum.inr q.2)) =
          Sum.inr ∘ seamBicollar c₁' c₂' j₁' j₂' := funext fun q => seamBicollar_sum_inr q
      rw [hfun]
      exact isLocalDiffeomorphAt_inr_comp_iff.2 (hb' y)

/-- A gluing of disjoint unions by disjoint unions of maps restricts to a gluing of the first
summands. -/
theorem IsSeamGluing.of_sum_left
    (h : IsSeamGluing I J (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (oA.sum oA')
      (oB.sum oB') (oX.sum oX') (Sum.map j₁ j₁') (Sum.map j₂ j₂')) :
    IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  refine ⟨⟨(continuous_sumMap.1 hc₁).1, (continuous_sumMap.1 hc₂).1⟩,
    ⟨(Sum.map_injective.1 hi₁).1, (Sum.map_injective.1 hi₂).1⟩, ⟨?_, fun a b => ?_⟩,
    fun a ha => ?_, fun b hb₀ => ?_, fun y => ?_,
    (isFaceCollar_sumCollar_iff.1 hcol₁).1, (isFaceCollar_sumCollar_iff.1 hcol₂).1⟩
  · rw [eq_univ_iff_forall]
    intro x
    rcases (eq_univ_iff_forall.1 hr (Sum.inl x)) with ⟨a | a, ha⟩ | ⟨b | b, hb₀⟩
    · exact Or.inl ⟨a, Sum.inl_injective ha⟩
    · exact absurd ha Sum.inr_ne_inl
    · exact Or.inr ⟨b, Sum.inl_injective hb₀⟩
    · exact absurd hb₀ Sum.inr_ne_inl
  · constructor
    · intro hab
      obtain ⟨y | y, ha, hb₀⟩ := (he (Sum.inl a) (Sum.inl b)).1 (congrArg Sum.inl hab)
      · exact ⟨y, Sum.inl_injective ha, Sum.inl_injective hb₀⟩
      · exact absurd ha Sum.inl_ne_inr
    · rintro ⟨y, rfl, rfl⟩
      exact Sum.inl_injective ((he (Sum.inl _) (Sum.inl _)).2 ⟨Sum.inl y, rfl, rfl⟩)
  · have ha' : Sum.inl a ∉ Manifold.sumCollar c₁ c₁' '' {p | p.1.1 0 = 0} := fun h =>
      ha ((inl_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).1 h)
    exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.1 (hl₁ _ ha').1,
      (Manifold.Orientation.preservesAt_sumMap_inl_iff oA oA' oX oX' j₁ j₁' a).1 (hl₁ _ ha').2⟩
  · have hb' : Sum.inl b ∉ Manifold.sumCollar c₂ c₂' '' {p | p.1.1 0 = 0} := fun h =>
      hb₀ ((inl_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).1 h)
    exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.1 (hl₂ _ hb').1,
      (Manifold.Orientation.preservesAt_sumMap_inl_iff oB oB' oX oX' j₂ j₂' b).1 (hl₂ _ hb').2⟩
  · have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
        (Prod.map id Sum.inl : ℝ × F → ℝ × (F ⊕ F')) (0, y) :=
      (isLocalDiffeomorphAt_inl (0, y)).comp (𝓘(ℝ, ℝ).prod J) _
        ((Diffeomorph.prodSumDistrib J 𝓘(ℝ, ℝ) F F' ℝ ∞).symm.isLocalDiffeomorph _)
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
        (seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁')
          (Sum.map j₂ j₂') ∘ (Prod.map id Sum.inl : ℝ × F → ℝ × (F ⊕ F'))) (0, y) :=
      hj.comp I _ (hb (Sum.inl y))
    have hfun : seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂')
        (Sum.map j₁ j₁') (Sum.map j₂ j₂') ∘ (Prod.map id Sum.inl : ℝ × F → ℝ × (F ⊕ F')) =
        Sum.inl ∘ seamBicollar c₁ c₂ j₁ j₂ := funext fun q => seamBicollar_sum_inl q
    rw [hfun] at h1
    exact isLocalDiffeomorphAt_inl_comp_iff.1 h1

/-- A gluing of disjoint unions by disjoint unions of maps restricts to a gluing of the second
summands. -/
theorem IsSeamGluing.of_sum_right
    (h : IsSeamGluing I J (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (oA.sum oA')
      (oB.sum oB') (oX.sum oX') (Sum.map j₁ j₁') (Sum.map j₂ j₂')) :
    IsSeamGluing I J c₁' c₂' oA' oB' oX' j₁' j₂' := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  refine ⟨⟨(continuous_sumMap.1 hc₁).2, (continuous_sumMap.1 hc₂).2⟩,
    ⟨(Sum.map_injective.1 hi₁).2, (Sum.map_injective.1 hi₂).2⟩, ⟨?_, fun a b => ?_⟩,
    fun a ha => ?_, fun b hb₀ => ?_, fun y => ?_,
    (isFaceCollar_sumCollar_iff.1 hcol₁).2, (isFaceCollar_sumCollar_iff.1 hcol₂).2⟩
  · rw [eq_univ_iff_forall]
    intro x
    rcases (eq_univ_iff_forall.1 hr (Sum.inr x)) with ⟨a | a, ha⟩ | ⟨b | b, hb₀⟩
    · exact absurd ha Sum.inl_ne_inr
    · exact Or.inl ⟨a, Sum.inr_injective ha⟩
    · exact absurd hb₀ Sum.inl_ne_inr
    · exact Or.inr ⟨b, Sum.inr_injective hb₀⟩
  · constructor
    · intro hab
      obtain ⟨y | y, ha, hb₀⟩ := (he (Sum.inr a) (Sum.inr b)).1 (congrArg Sum.inr hab)
      · exact absurd ha Sum.inr_ne_inl
      · exact ⟨y, Sum.inr_injective ha, Sum.inr_injective hb₀⟩
    · rintro ⟨y, rfl, rfl⟩
      exact Sum.inr_injective ((he (Sum.inr _) (Sum.inr _)).2 ⟨Sum.inr y, rfl, rfl⟩)
  · have ha' : Sum.inr a ∉ Manifold.sumCollar c₁ c₁' '' {p | p.1.1 0 = 0} := fun h =>
      ha ((inr_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).1 h)
    exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.1 (hl₁ _ ha').1,
      (Manifold.Orientation.preservesAt_sumMap_inr_iff oA oA' oX oX' j₁ j₁' a).1 (hl₁ _ ha').2⟩
  · have hb' : Sum.inr b ∉ Manifold.sumCollar c₂ c₂' '' {p | p.1.1 0 = 0} := fun h =>
      hb₀ ((inr_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).1 h)
    exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.1 (hl₂ _ hb').1,
      (Manifold.Orientation.preservesAt_sumMap_inr_iff oB oB' oX oX' j₂ j₂' b).1 (hl₂ _ hb').2⟩
  · have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
        (Prod.map id Sum.inr : ℝ × F' → ℝ × (F ⊕ F')) (0, y) :=
      (isLocalDiffeomorphAt_inr (0, y)).comp (𝓘(ℝ, ℝ).prod J) _
        ((Diffeomorph.prodSumDistrib J 𝓘(ℝ, ℝ) F F' ℝ ∞).symm.isLocalDiffeomorph _)
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
        (seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁')
          (Sum.map j₂ j₂') ∘ (Prod.map id Sum.inr : ℝ × F' → ℝ × (F ⊕ F'))) (0, y) :=
      hj.comp I _ (hb (Sum.inr y))
    have hfun : seamBicollar (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂')
        (Sum.map j₁ j₁') (Sum.map j₂ j₂') ∘ (Prod.map id Sum.inr : ℝ × F' → ℝ × (F ⊕ F')) =
        Sum.inr ∘ seamBicollar c₁' c₂' j₁' j₂' := funext fun q => seamBicollar_sum_inr q
    rw [hfun] at h1
    exact isLocalDiffeomorphAt_inr_comp_iff.1 h1

/-- The disjoint union `X ⊔ X'`, with the disjoint unions of the maps, is a gluing of `A ⊔ A'`
and `B ⊔ B'` along `F ⊔ F'` exactly when `X` is a gluing of `A` and `B` along `F` and `X'` is a
gluing of `A'` and `B'` along `F'`. -/
theorem isSeamGluing_sum_iff :
    IsSeamGluing I J (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (oA.sum oA')
        (oB.sum oB') (oX.sum oX') (Sum.map j₁ j₁') (Sum.map j₂ j₂') ↔
      IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ ∧ IsSeamGluing I J c₁' c₂' oA' oB' oX' j₁' j₂' :=
  ⟨fun h => ⟨h.of_sum_left, h.of_sum_right⟩, fun h => h.1.sum h.2⟩

end Seam

namespace TwoBordism

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}
  {S T U : BordismB M N} {S' T' U' : BordismB M' N'}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
  {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'} {X' : TwoBordism S' U'}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}

/-- A vertical gluing of disjoint unions by disjoint unions of maps restricts to vertical
gluings of the summands. -/
theorem IsVerticalGluing.of_sum
    (h : IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
      (Sum.map j₂ j₂')) :
    IsVerticalGluing W₁ W₂ X j₁ j₂ ∧ IsVerticalGluing W₁' W₂' X' j₁' j₂' := by
  obtain ⟨hs, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, κ₁, κ₂, ε, hε, hM, hN⟩ := h
  have hs' := isSeamGluing_sum_iff.1 hs
  exact ⟨⟨hs'.1, ⟨ε₁, hε₁, fun p hp => Sum.inl_injective (hsrc (p.1, Sum.inl p.2) hp)⟩,
      ⟨ε₂, hε₂, fun p hp => Sum.inl_injective (htgt (p.1, Sum.inl p.2) hp)⟩, κ₁, κ₂, ε, hε,
      fun t u x ht => ⟨Sum.inl_injective (hM t u (Sum.inl x) ht).1,
        Sum.inl_injective (hM t u (Sum.inl x) ht).2⟩,
      fun t u y ht => ⟨Sum.inl_injective (hN t u (Sum.inl y) ht).1,
        Sum.inl_injective (hN t u (Sum.inl y) ht).2⟩⟩,
    ⟨hs'.2, ⟨ε₁, hε₁, fun p hp => Sum.inr_injective (hsrc (p.1, Sum.inr p.2) hp)⟩,
      ⟨ε₂, hε₂, fun p hp => Sum.inr_injective (htgt (p.1, Sum.inr p.2) hp)⟩, κ₁, κ₂, ε, hε,
      fun t u x ht => ⟨Sum.inr_injective (hM t u (Sum.inr x) ht).1,
        Sum.inr_injective (hM t u (Sum.inr x) ht).2⟩,
      fun t u y ht => ⟨Sum.inr_injective (hN t u (Sum.inr y) ht).1,
        Sum.inr_injective (hN t u (Sum.inr y) ht).2⟩⟩⟩

/-- **Interchange of the disjoint union with the vertical gluing.**  Let `X` be a vertical
gluing of `W₁` and `W₂`, and `X'` a vertical gluing of `W₁'` and `W₂'`, such that both stack
the sides of their pieces into the sides of the whole by the same maps `κ₁`, `κ₂` of the
segment.  Then `X ⊔ X'` is a vertical gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`, by the disjoint
unions of the maps. -/
theorem IsVerticalGluing.sum_of_sides (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : IsVerticalGluing W₁' W₂' X' j₁' j₂') (κ₁ κ₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (hκ : ∃ ε : ℝ, 0 < ε ∧
      (∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
        j₁ (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
            X.inCollar (t, (cylinderDiffeomorph M).symm (κ₁ u, x)) ∧
          j₂ (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
            X.inCollar (t, (cylinderDiffeomorph M).symm (κ₂ u, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
        j₁ (W₁.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
            X.outCollar (t, (cylinderDiffeomorph N).symm (κ₁ u, y)) ∧
          j₂ (W₂.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
            X.outCollar (t, (cylinderDiffeomorph N).symm (κ₂ u, y)))
    (hκ' : ∃ ε : ℝ, 0 < ε ∧
      (∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M'.carrier), t.1 0 < ε →
        j₁' (W₁'.inCollar (t, (cylinderDiffeomorph M').symm (u, x))) =
            X'.inCollar (t, (cylinderDiffeomorph M').symm (κ₁ u, x)) ∧
          j₂' (W₂'.inCollar (t, (cylinderDiffeomorph M').symm (u, x))) =
            X'.inCollar (t, (cylinderDiffeomorph M').symm (κ₂ u, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N'.carrier), t.1 0 < ε →
        j₁' (W₁'.outCollar (t, (cylinderDiffeomorph N').symm (u, y))) =
            X'.outCollar (t, (cylinderDiffeomorph N').symm (κ₁ u, y)) ∧
          j₂' (W₂'.outCollar (t, (cylinderDiffeomorph N').symm (u, y))) =
            X'.outCollar (t, (cylinderDiffeomorph N').symm (κ₂ u, y))) :
    IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨hs, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, -⟩ := h
  obtain ⟨hs', ⟨ε₁', hε₁', hsrc'⟩, ⟨ε₂', hε₂', htgt'⟩, -⟩ := h'
  obtain ⟨ε, hε, hM, hN⟩ := hκ
  obtain ⟨ε', hε', hM', hN'⟩ := hκ'
  refine ⟨hs.sum hs', ⟨min ε₁ ε₁', lt_min hε₁ hε₁', ?_⟩, ⟨min ε₂ ε₂', lt_min hε₂ hε₂', ?_⟩,
    κ₁, κ₂, min ε ε', lt_min hε hε', ?_, ?_⟩
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hsrc (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hsrc' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (htgt (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (htgt' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro t u (x | x) ht
    · exact ⟨congrArg Sum.inl (hM t u x (lt_of_lt_of_le ht (min_le_left _ _))).1,
        congrArg Sum.inl (hM t u x (lt_of_lt_of_le ht (min_le_left _ _))).2⟩
    · exact ⟨congrArg Sum.inr (hM' t u x (lt_of_lt_of_le ht (min_le_right _ _))).1,
        congrArg Sum.inr (hM' t u x (lt_of_lt_of_le ht (min_le_right _ _))).2⟩
  · rintro t u (y | y) ht
    · exact ⟨congrArg Sum.inl (hN t u y (lt_of_lt_of_le ht (min_le_left _ _))).1,
        congrArg Sum.inl (hN t u y (lt_of_lt_of_le ht (min_le_left _ _))).2⟩
    · exact ⟨congrArg Sum.inr (hN' t u y (lt_of_lt_of_le ht (min_le_right _ _))).1,
        congrArg Sum.inr (hN' t u y (lt_of_lt_of_le ht (min_le_right _ _))).2⟩

/-- Interchange of the disjoint union with the vertical gluing, when the second summands have
no sides: if `X` is a vertical gluing of `W₁` and `W₂`, and `X'` is a vertical gluing of
bordisms `W₁'` and `W₂'` between closed bordisms, then `X ⊔ X'` is a vertical gluing of
`W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`, by the disjoint unions of the maps. -/
theorem IsVerticalGluing.sum_of_isEmpty [IsEmpty M'.carrier] [IsEmpty N'.carrier]
    (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (h' : IsVerticalGluing W₁' W₂' X' j₁' j₂') :
    IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨κ₁, κ₂, hκ⟩ := h.2.2.2
  exact h.sum_of_sides h' κ₁ κ₂ hκ
    ⟨1, one_pos, fun _ _ x _ => isEmptyElim x, fun _ _ y _ => isEmptyElim y⟩

/-- When the second summands have no sides, the disjoint union `X ⊔ X'`, with the disjoint
unions of the maps, is a vertical gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` exactly when `X` is a
vertical gluing of `W₁` and `W₂` and `X'` is a vertical gluing of `W₁'` and `W₂'`. -/
theorem isVerticalGluing_sum_iff_of_isEmpty [IsEmpty M'.carrier] [IsEmpty N'.carrier] :
    IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') ↔
      IsVerticalGluing W₁ W₂ X j₁ j₂ ∧ IsVerticalGluing W₁' W₂' X' j₁' j₂' :=
  ⟨IsVerticalGluing.of_sum, fun h => h.1.sum_of_isEmpty h.2⟩

end TwoBordism

end BordismB
