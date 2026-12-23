import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Separation.Hausdorff

/-!
# Labels of curves in a space

The points of finitely many curves in a space carry labels below given bounds, one label for every
curve.  Sums over these labels are multiplied when sets of curves are glued at points.

## Main definitions

* `DefectTQFT.labels F`: the labels of a set of points with bounds.
* `DefectTQFT.labelSum F w P`: the sum of a function over the labels with a property.
* `DefectTQFT.IsGlued`: a set of points is glued from two others.

## Main results

* `DefectTQFT.IsGlued.labelSum_eq`: the sum over the labels of a glued set.
-/

open Set Topology

namespace DefectTQFT

section Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- On a union of finitely many closed connected sets the locally constant functions are those that
are constant on each of them. -/
theorem continuousOn_iUnion_iff_of_isPreconnected [DiscreteTopology Z] {ι : Type*} [Finite ι]
    {A : ι → Set X} (hcl : ∀ i, IsClosed (A i)) (hA : ∀ i, IsPreconnected (A i)) {c : X → Z} :
    ContinuousOn c (⋃ i, A i) ↔ ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, c x = c y := by
  refine ⟨fun h i x hx y hy => (hA i).constant (h.mono (subset_iUnion A i)) hx hy, fun h => ?_⟩
  refine (locallyFinite_of_finite A).continuousOn_iUnion hcl fun i => ?_
  obtain he | ⟨x, hx⟩ := (A i).eq_empty_or_nonempty
  · rw [he]
    exact continuousOn_empty c
  · exact continuousOn_const.congr fun y hy => h i y hy x hx

/-- A function is continuous on the image of a compact set exactly if its composite with the map is
continuous on the set. -/
theorem continuousOn_image_iff_of_isCompact [T2Space X] {j : Y → X} {R : Set Y} (hR : IsCompact R)
    (hj : ContinuousOn j R) {c : X → Z} : ContinuousOn c (j '' R) ↔ ContinuousOn (c ∘ j) R := by
  refine ⟨fun h => h.comp hj (mapsTo_image j R),
    fun h => continuousOn_iff_isClosed.2 fun t ht => ?_⟩
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 h t ht
  refine ⟨j '' (u ∩ R), ((hR.inter_left hu).image_of_continuousOn
    (hj.mono inter_subset_right)).isClosed, ?_⟩
  rw [← e]
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨⟨y, ⟨hx, hy⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hx, hy⟩, rfl⟩, hx'⟩
    exact ⟨hx, hx'⟩

end Topology

variable {X X₁ X₂ M : Type*}

open Classical in
/-- The part of a function on the points in `F`. -/
noncomputable def onPoints (F : Set (X × ℕ)) (c : X → ℕ) (x : X) : ℕ :=
  if x ∈ Prod.fst '' F then c x else 0

theorem onPoints_apply {F : Set (X × ℕ)} {x : X} (hx : x ∈ Prod.fst '' F) (c : X → ℕ) :
    onPoints F c x = c x :=
  if_pos hx

variable [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The labels of the points in `F` with bounds: locally constant functions below these bounds, and
zero at the other points. -/
def labels (F : Set (X × ℕ)) : Set (X → ℕ) :=
  {c | ContinuousOn c (Prod.fst '' F) ∧ (∀ x ∉ Prod.fst '' F, c x = 0) ∧ ∀ z ∈ F, c z.1 < z.2}

variable {k : Type*} [CommSemiring k]

/-- The sum of the function `w` over the labels of `F` with the property `P`. -/
noncomputable def labelSum (F : Set (X × ℕ)) (w : (X → ℕ) → k) (P : (X → ℕ) → Prop) : k :=
  ∑ᶠ c ∈ {c | c ∈ labels F ∧ P c}, w c

open Classical in
theorem labelSum_eq_sum {F : Set (X × ℕ)} (hF : (labels F).Finite) (w : (X → ℕ) → k)
    (P : (X → ℕ) → Prop) : labelSum F w P = ∑ c ∈ hF.toFinset with P c, w c := by
  rw [labelSum, ← finsum_mem_coe_finset]
  refine finsum_mem_congr ?_ fun _ _ => rfl
  ext c
  simp

section Sets

variable {ι : Type*} [Finite ι] {A : ι → Set X} {V : ι → ℕ} {x : ι → X}

omit [TopologicalSpace X] [Finite ι] in
theorem image_fst_iUnion_prod (A : ι → Set X) (V : ι → ℕ) :
    Prod.fst '' (⋃ i, A i ×ˢ ({V i} : Set ℕ)) = ⋃ i, A i := by
  simp only [image_iUnion]
  exact iUnion_congr fun i => fst_image_prod _ (singleton_nonempty _)

/-- **The labels of finitely many disjoint curves**: one label for every curve. -/
theorem bijOn_labels_iUnion (hcl : ∀ i, IsClosed (A i)) (hA : ∀ i, IsPreconnected (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hx : ∀ i, x i ∈ A i) :
    BijOn (fun c i => c (x i)) (labels (⋃ i, A i ×ˢ ({V i} : Set ℕ))) {l | ∀ i, l i < V i} := by
  classical
  have hlc := fun c : X → ℕ => continuousOn_iUnion_iff_of_isPreconnected hcl hA (c := c)
  have hmem : ∀ i, ∀ y ∈ A i, ((y, V i) : X × ℕ) ∈ ⋃ i, A i ×ˢ ({V i} : Set ℕ) := fun i y hy =>
    mem_iUnion.2 ⟨i, hy, rfl⟩
  refine ⟨fun c hc i => hc.2.2 _ (hmem i _ (hx i)), fun c hc c' hc' e => funext fun y => ?_,
    fun l hl => ?_⟩
  · have h₁ := hc.1
    have h₂ := hc'.1
    rw [image_fst_iUnion_prod, hlc] at h₁ h₂
    by_cases hy : y ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [h₁ i y hi _ (hx i), h₂ i y hi _ (hx i)]
      exact congrFun e i
    · rw [← image_fst_iUnion_prod A V] at hy
      rw [hc.2.1 y hy, hc'.2.1 y hy]
  · let c : X → ℕ := fun y => if h : ∃ i, y ∈ A i then l h.choose else 0
    have hc : ∀ i, ∀ y ∈ A i, c y = l i := fun i y hy => by
      have h : ∃ i, y ∈ A i := ⟨i, hy⟩
      refine (dif_pos h).trans (congrArg l ?_)
      by_contra hne
      exact disjoint_left.1 (hd hne) h.choose_spec hy
    refine ⟨c, ⟨?_, fun y hy => ?_, fun z hz => ?_⟩, funext fun i => hc i _ (hx i)⟩
    · rw [image_fst_iUnion_prod, hlc]
      exact fun i y hy z hz => (hc i y hy).trans (hc i z hz).symm
    · rw [image_fst_iUnion_prod, mem_iUnion] at hy
      exact dif_neg hy
    · obtain ⟨i, hz, e⟩ := mem_iUnion.1 hz
      rw [hc i z.1 hz, e]
      exact hl i

theorem finite_labels_iUnion (hcl : ∀ i, IsClosed (A i)) (hA : ∀ i, IsPreconnected (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hx : ∀ i, x i ∈ A i) :
    (labels (⋃ i, A i ×ˢ ({V i} : Set ℕ))).Finite :=
  (bijOn_labels_iUnion hcl hA hd hx).finite_iff_finite.2 (Finite.pi' fun i => finite_lt_nat (V i))

theorem labelSum_iUnion (hcl : ∀ i, IsClosed (A i)) (hA : ∀ i, IsPreconnected (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hx : ∀ i, x i ∈ A i) {w : (X → ℕ) → k}
    {P : (X → ℕ) → Prop} {w' : (ι → ℕ) → k} {P' : (ι → ℕ) → Prop}
    (hP : ∀ c ∈ labels (⋃ i, A i ×ˢ ({V i} : Set ℕ)), P c ↔ P' fun i => c (x i))
    (hw : ∀ c ∈ labels (⋃ i, A i ×ˢ ({V i} : Set ℕ)), w c = w' fun i => c (x i)) :
    labelSum (⋃ i, A i ×ˢ ({V i} : Set ℕ)) w P =
      ∑ᶠ l ∈ {l : ι → ℕ | (∀ i, l i < V i) ∧ P' l}, w' l := by
  have h := bijOn_labels_iUnion (V := V) hcl hA hd hx
  refine finsum_mem_eq_of_bijOn (fun c i => c (x i)) ⟨fun c hc => ⟨h.mapsTo hc.1,
    (hP c hc.1).1 hc.2⟩, h.injOn.mono fun _ hc => hc.1, fun l hl => ?_⟩ fun c hc => hw c hc.1
  obtain ⟨c, hc, rfl⟩ := h.surjOn hl.1
  exact ⟨c, ⟨hc, (hP c hc).2 hl.2⟩, rfl⟩

end Sets

/-- The set of points `F` is glued from `F₁` and `F₂`, which lie in it by `j₁` and `j₂`, along the
points `m₁` and `m₂`. -/
structure IsGlued (F : Set (X × ℕ)) (F₁ : Set (X₁ × ℕ)) (F₂ : Set (X₂ × ℕ)) (j₁ : X₁ → X)
    (j₂ : X₂ → X) (m₁ : M → X₁) (m₂ : M → X₂) : Prop where
  eq : F = Prod.map j₁ id '' F₁ ∪ Prod.map j₂ id '' F₂
  isCompact₁ : IsCompact (Prod.fst '' F₁)
  isCompact₂ : IsCompact (Prod.fst '' F₂)
  continuousOn₁ : ContinuousOn j₁ (Prod.fst '' F₁)
  continuousOn₂ : ContinuousOn j₂ (Prod.fst '' F₂)
  injOn₁ : InjOn j₁ (Prod.fst '' F₁)
  injOn₂ : InjOn j₂ (Prod.fst '' F₂)
  mem₁ : ∀ m, m₁ m ∈ Prod.fst '' F₁
  mem₂ : ∀ m, m₂ m ∈ Prod.fst '' F₂
  comm : ∀ m, j₁ (m₁ m) = j₂ (m₂ m)
  exists_eq : ∀ x₁ ∈ Prod.fst '' F₁, ∀ x₂ ∈ Prod.fst '' F₂, j₁ x₁ = j₂ x₂ →
    ∃ m, m₁ m = x₁ ∧ m₂ m = x₂

namespace IsGlued

variable {F : Set (X × ℕ)} {F₁ : Set (X₁ × ℕ)} {F₂ : Set (X₂ × ℕ)} {j₁ : X₁ → X} {j₂ : X₂ → X}
  {m₁ : M → X₁} {m₂ : M → X₂} (h : IsGlued F F₁ F₂ j₁ j₂ m₁ m₂)

include h

theorem image_fst : Prod.fst '' F = j₁ '' (Prod.fst '' F₁) ∪ j₂ '' (Prod.fst '' F₂) := by
  rw [h.eq, image_union]
  simp only [image_image, Prod.map_fst]

/-- **The labels of a glued set of points** are the pairs of labels of the parts that agree at the
common points. -/
theorem bijOn_labels [T2Space X] :
    BijOn (fun c => (onPoints F₁ (c ∘ j₁), onPoints F₂ (c ∘ j₂))) (labels F)
      {x | x.1 ∈ labels F₁ ∧ x.2 ∈ labels F₂ ∧ x.1 ∘ m₁ = x.2 ∘ m₂} := by
  classical
  have hcl₁ := (h.isCompact₁.image_of_continuousOn h.continuousOn₁).isClosed
  have hcl₂ := (h.isCompact₂.image_of_continuousOn h.continuousOn₂).isClosed
  refine ⟨fun c hc => ⟨⟨?_, fun x hx => if_neg hx, fun z hz => ?_⟩,
    ⟨?_, fun x hx => if_neg hx, fun z hz => ?_⟩, funext fun m => ?_⟩, fun c hc c' hc' e => ?_,
    fun ⟨c₁, c₂⟩ ⟨h₁, h₂, hm⟩ => ?_⟩
  · refine ((continuousOn_image_iff_of_isCompact h.isCompact₁ h.continuousOn₁).1
      (hc.1.mono (h.image_fst ▸ subset_union_left))).congr fun x hx => onPoints_apply hx _
  · exact (onPoints_apply ⟨z, hz, rfl⟩ _).trans_lt
      (hc.2.2 (j₁ z.1, z.2) (h.eq ▸ .inl ⟨z, hz, rfl⟩))
  · refine ((continuousOn_image_iff_of_isCompact h.isCompact₂ h.continuousOn₂).1
      (hc.1.mono (h.image_fst ▸ subset_union_right))).congr fun x hx => onPoints_apply hx _
  · exact (onPoints_apply ⟨z, hz, rfl⟩ _).trans_lt
      (hc.2.2 (j₂ z.1, z.2) (h.eq ▸ .inr ⟨z, hz, rfl⟩))
  · simp only [Function.comp_apply, onPoints_apply (h.mem₁ m), onPoints_apply (h.mem₂ m), h.comm]
  · have e₁ := fun x (hx : x ∈ Prod.fst '' F₁) => congrFun (congrArg Prod.fst e) x
    have e₂ := fun x (hx : x ∈ Prod.fst '' F₂) => congrFun (congrArg Prod.snd e) x
    funext x
    by_cases hx : x ∈ Prod.fst '' F
    · rw [h.image_fst] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact (onPoints_apply hy _).symm.trans ((e₁ y hy).trans (onPoints_apply hy _))
      · exact (onPoints_apply hy _).symm.trans ((e₂ y hy).trans (onPoints_apply hy _))
    · rw [hc.2.1 x hx, hc'.2.1 x hx]
  · let c : X → ℕ := fun x =>
      if hx : x ∈ j₁ '' (Prod.fst '' F₁) then c₁ hx.choose
      else if hx : x ∈ j₂ '' (Prod.fst '' F₂) then c₂ hx.choose else 0
    have e₁ : ∀ x ∈ Prod.fst '' F₁, c (j₁ x) = c₁ x := fun x hx => by
      have hx' : j₁ x ∈ j₁ '' (Prod.fst '' F₁) := mem_image_of_mem j₁ hx
      exact (dif_pos hx').trans
        (congrArg c₁ (h.injOn₁ hx'.choose_spec.1 hx hx'.choose_spec.2))
    have e₂ : ∀ x ∈ Prod.fst '' F₂, c (j₂ x) = c₂ x := fun x hx => by
      by_cases hx' : j₂ x ∈ j₁ '' (Prod.fst '' F₁)
      · obtain ⟨y, hy, e⟩ := hx'
        obtain ⟨m, rfl, rfl⟩ := h.exists_eq y hy x hx e
        rw [← e, e₁ _ hy]
        exact congrFun hm m
      · have hx'' : j₂ x ∈ j₂ '' (Prod.fst '' F₂) := mem_image_of_mem j₂ hx
        exact (dif_neg hx').trans ((dif_pos hx'').trans
          (congrArg c₂ (h.injOn₂ hx''.choose_spec.1 hx hx''.choose_spec.2)))
    refine ⟨c, ⟨?_, fun x hx => ?_, fun z hz => ?_⟩, Prod.ext (funext fun x => ?_)
      (funext fun x => ?_)⟩
    · rw [h.image_fst]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hcl₁ hcl₂
      · exact (continuousOn_image_iff_of_isCompact h.isCompact₁ h.continuousOn₁).2
          (ContinuousOn.congr h₁.1 e₁)
      · exact (continuousOn_image_iff_of_isCompact h.isCompact₂ h.continuousOn₂).2
          (ContinuousOn.congr h₂.1 e₂)
    · rw [h.image_fst, mem_union, not_or] at hx
      exact (dif_neg hx.1).trans (dif_neg hx.2)
    · rw [h.eq] at hz
      rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact (e₁ z.1 ⟨z, hz, rfl⟩).trans_lt (h₁.2.2 z hz)
      · exact (e₂ z.1 ⟨z, hz, rfl⟩).trans_lt (h₂.2.2 z hz)
    · by_cases hx : x ∈ Prod.fst '' F₁
      · exact (onPoints_apply hx _).trans (e₁ x hx)
      · exact (if_neg hx).trans (h₁.2.1 x hx).symm
    · by_cases hx : x ∈ Prod.fst '' F₂
      · exact (onPoints_apply hx _).trans (e₂ x hx)
      · exact (if_neg hx).trans (h₂.2.1 x hx).symm

theorem finite_labels [T2Space X] (h₁ : (labels F₁).Finite) (h₂ : (labels F₂).Finite) :
    (labels F).Finite :=
  h.bijOn_labels.finite_iff_finite.2 ((h₁.prod h₂).subset fun _ hx => ⟨hx.1, hx.2.1⟩)

/-- **Sums over the labels of a glued set of points**: the labels of the common points are summed
over. -/
theorem labelSum_eq [T2Space X] (h₁ : (labels F₁).Finite) (h₂ : (labels F₂).Finite)
    {w : (X → ℕ) → k} {w₁ : (X₁ → ℕ) → k} {w₂ : (X₂ → ℕ) → k} {P : (X → ℕ) → Prop}
    {P₁ : (X₁ → ℕ) → Prop} {P₂ : (X₂ → ℕ) → Prop}
    (hP : ∀ c ∈ labels F, P c ↔ P₁ (onPoints F₁ (c ∘ j₁)) ∧ P₂ (onPoints F₂ (c ∘ j₂)))
    (hw : ∀ c ∈ labels F, w c = w₁ (onPoints F₁ (c ∘ j₁)) * w₂ (onPoints F₂ (c ∘ j₂))) :
    labelSum F w P = ∑ᶠ m : M → ℕ, labelSum F₁ w₁ (fun c => P₁ c ∧ c ∘ m₁ = m) *
      labelSum F₂ w₂ fun c => P₂ c ∧ c ∘ m₂ = m := by
  classical
  have e : labelSum F w P = ∑ x ∈ h₁.toFinset ×ˢ h₂.toFinset with
      (P₁ x.1 ∧ P₂ x.2) ∧ x.1 ∘ m₁ = x.2 ∘ m₂, w₁ x.1 * w₂ x.2 := by
    rw [labelSum, ← finsum_mem_coe_finset]
    refine finsum_mem_eq_of_bijOn (fun c => (onPoints F₁ (c ∘ j₁), onPoints F₂ (c ∘ j₂)))
      ⟨fun c hc => ?_, h.bijOn_labels.injOn.mono fun _ hc => hc.1, fun x hx => ?_⟩
      fun c hc => hw c hc.1
    · obtain ⟨h₁', h₂', hm⟩ := h.bijOn_labels.mapsTo hc.1
      simpa using ⟨⟨h₁', h₂'⟩, (hP c hc.1).1 hc.2, hm⟩
    · simp only [Finset.coe_filter, Finset.mem_product, Finite.mem_toFinset, mem_ofPred_eq] at hx
      obtain ⟨c, hc, rfl⟩ := h.bijOn_labels.surjOn ⟨hx.1.1, hx.1.2, hx.2.2⟩
      exact ⟨c, ⟨hc, (hP c hc).2 hx.2.1⟩, rfl⟩
  rw [e, finsum_eq_sum_of_support_subset (s := h₁.toFinset.image fun c => c ∘ m₁),
    ← Finset.sum_fiberwise_of_maps_to (t := h₁.toFinset.image fun c => c ∘ m₁)
      (g := fun x => x.1 ∘ m₁)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [labelSum_eq_sum h₁, labelSum_eq_sum h₂, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, ⟨p₁, p₂⟩, e⟩, rfl⟩
      exact ⟨⟨h₁, p₁, rfl⟩, h₂, p₂, e.symm⟩
    · rintro ⟨⟨h₁, p₁, rfl⟩, h₂, p₂, e⟩
      exact ⟨⟨⟨h₁, h₂⟩, ⟨p₁, p₂⟩, e.symm⟩, rfl⟩
  · intro x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
  · intro m hm
    by_contra hn
    refine hm ((congrArg (· * _) ?_).trans (zero_mul _))
    rw [labelSum_eq_sum h₁]
    refine Finset.sum_eq_zero fun c hc => (hn ?_).elim
    simp only [Finset.mem_filter] at hc
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, hc.1, hc.2.2⟩)

end IsGlued

end DefectTQFT
