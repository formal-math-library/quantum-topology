/-
Two spaces glued along homeomorphic open sets.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable

/-!
# Gluing along open sets

Gluing a space `B` to a space `A` along an open set of `B`, openly embedded in `A`, gives a space
in which both are open, and an orientation of the pieces which can be signed to agree on the
overlaps orients the interior of a glued manifold.

## Main results

* `FiniteTypeFoundations.exists_openGluing`: the glued space.
* `FiniteTypeFoundations.nonempty_orientation_of_openCover`: the orientation.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- Only the class at the source matters. -/
theorem LocalDegree.Carries.congr_source {n : ℕ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {μ μ' : ClassFamily n X} {ν : ClassFamily n Y} {f : X → Y} {x : X}
    (h : Carries μ ν f x) (hμ : μ x = μ' x) : Carries μ' ν f x := by
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := h
  exact ⟨U, hU, p, rfl, hc, hi, α, hα.trans hμ, hfα⟩

/-- **Gluing along open sets.** -/
theorem exists_openGluing {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {V : Set B}
    (hV : IsOpen V) {G : V → A} (hG : IsOpenEmbedding G) :
    ∃ (X : Type) (_ : TopologicalSpace X) (a : A → X) (b : B → X), IsOpenEmbedding a ∧
      IsOpenEmbedding b ∧ range a ∪ range b = univ ∧
      ∀ x y, a x = b y ↔ ∃ h : y ∈ V, G ⟨y, h⟩ = x := by
  classical
  let c : A ⊕ B → A ⊕ B := Sum.elim Sum.inl fun y =>
    if h : y ∈ V then Sum.inl (G ⟨y, h⟩) else Sum.inr y
  let X := Quotient (Setoid.ker c)
  let q : A ⊕ B → X := Quotient.mk _
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have heq : ∀ p p', q p = q p' ↔ c p = c p' := fun p p' => Quotient.eq
  have hab : ∀ x y, q (Sum.inl x) = q (Sum.inr y) ↔ ∃ h : y ∈ V, G ⟨y, h⟩ = x := fun x y => by
    rw [heq]
    by_cases hy : y ∈ V
    · simp [c, hy, eq_comm]
    · simp [c, hy]
  have hai : Function.Injective (q ∘ Sum.inl) := fun x x' e => Sum.inl_injective ((heq _ _).1 e)
  have hbi : Function.Injective (q ∘ Sum.inr) := fun y y' e => by
    have e' := (heq _ _).1 e
    simp only [c, Sum.elim_inr] at e'
    split_ifs at e' with h h'
    · exact congrArg Subtype.val (hG.injective (Sum.inl_injective e'))
    · exact Sum.inr_injective e'
  refine ⟨X, inferInstance, q ∘ Sum.inl, q ∘ Sum.inr,
    .of_continuous_injective_isOpenMap (hq.continuous.comp continuous_inl) hai fun U hU => ?_,
    .of_continuous_injective_isOpenMap (hq.continuous.comp continuous_inr) hbi fun W hW => ?_,
    eq_univ_of_forall fun z => ?_, hab⟩
  · rw [← hq.isOpen_preimage, isOpen_sum_iff]
    constructor
    · convert hU using 1
      exact hai.preimage_image U
    · convert hV.isOpenMap_subtype_val _ (hU.preimage hG.continuous) using 1
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        obtain ⟨h, rfl⟩ := (hab x y).1 e
        exact ⟨⟨y, h⟩, hx, rfl⟩
      · rintro ⟨⟨y, h⟩, hx, rfl⟩
        exact ⟨_, hx, (hab _ y).2 ⟨h, rfl⟩⟩
  · rw [← hq.isOpen_preimage, isOpen_sum_iff]
    constructor
    · convert hG.isOpenMap _ (hW.preimage continuous_subtype_val) using 1
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨h, rfl⟩ := (hab x y).1 e.symm
        exact ⟨⟨y, h⟩, hy, rfl⟩
      · rintro ⟨⟨y, h⟩, hy, rfl⟩
        exact ⟨y, hy, ((hab _ y).2 ⟨h, rfl⟩).symm⟩
    · convert hW using 1
      exact hbi.preimage_image W
  · obtain ⟨p | p, rfl⟩ := hq.surjective z
    exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]

/-- **Orienting a glued manifold**: its interior is covered by the image of an oriented open
set and by oriented pieces, each meeting that image in a preconnected set. -/
theorem nonempty_orientation_of_openCover {M B X : Type} [TopologicalSpace M] [TopologicalSpace B]
    [TopologicalSpace X] [T2Space M] [RegularSpace M] [T2Space B] [RegularSpace B]
    (hX : IsTopologicalManifold 3 X) {μ : ClassFamily 3 M} {μB : ClassFamily 3 B} {U : Set M}
    (hμ : IsFamilyOn μ U) (hμB : IsFamilyOn μB univ) {φ : M → X}
    (hφ : IsOpenEmbedding (U.domRestrict φ)) {b : B → X} (hb : IsOpenEmbedding b)
    {ι : Type*} {C : ι → Set B} (hC : ∀ i, IsOpen (C i)) (hcov : ∀ y, ∃ i, y ∈ C i)
    (hdisj : ∀ i j y, y ∈ C i → y ∈ C j → i = j)
    (hCc : ∀ i, IsPreconnected (C i ∩ b ⁻¹' (φ '' U)))
    (hint : manifoldInterior 3 X = φ '' U ∪ range b) :
    Nonempty (TopManifold.Orientation 3 X) := by
  classical
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  obtain ⟨νA, hνA⟩ := exists_carries hμ.1 hφ μ
  have hA := hμ.image hφ hνA
  have hU' : IsOpen (φ '' U) := hA.1
  have hUb : ∀ {S : Set B}, IsOpen S → IsOpenEmbedding (S.domRestrict b) := fun hS =>
    hb.comp hS.isOpenEmbedding_subtypeVal
  -- the signs of the pieces
  let W : ι → Set B := fun i => C i ∩ b ⁻¹' (φ '' U)
  have hW : ∀ i, IsOpen (W i) := fun i => (hC i).inter (hU'.preimage hb.continuous)
  let good : ι → Prop := fun i => ∀ y ∈ W i, Carries μB νA b y
  let μB' : ClassFamily 3 B := fun y => if good (hcov y).choose then μB y else -μB y
  have hμB'eq : ∀ i, ∀ y ∈ C i, μB' y = if good i then μB y else -μB y := fun i y hy => by
    obtain rfl := hdisj _ i y (hcov y).choose_spec hy
    rfl
  have hpiece : ∀ i, IsFamilyOn μB' (C i) := fun i => by
    by_cases hg : good i
    · exact (hμB.mono (hC i) (subset_univ _)).congr fun y hy => by rw [hμB'eq i y hy, if_pos hg]
    · exact ((hμB.neg).mono (hC i) (subset_univ _)).congr fun y hy => by
        rw [hμB'eq i y hy, if_neg hg]; rfl
  have hμB' : IsFamilyOn μB' univ := IsFamilyOn.of_local fun y _ => by
    obtain ⟨i, hi⟩ := hcov y
    exact ⟨C i, hi, subset_univ _, hpiece i⟩
  obtain ⟨νB, hνB⟩ := exists_carries isOpen_univ (hUb isOpen_univ) μB'
  have hB := hμB'.image (hUb isOpen_univ) hνB
  rw [image_univ] at hB
  -- agreement on the overlaps
  have hagree : ∀ y, b y ∈ φ '' U → νB (b y) = νA (b y) := fun y hy => by
    obtain ⟨i, hi⟩ := hcov y
    have hyW : y ∈ W i := ⟨hi, hy⟩
    have h1 := hνB y (mem_univ y)
    by_cases hg : good i
    · refine h1.unique ((hg y hyW).congr_source ?_)
      rw [hμB'eq i y hi, if_pos hg]
    · rcases carries_or_carries_neg (hμB.mono (hW i) (subset_univ _)) hA (hCc i) (hUb (hW i))
        (fun z hz => hz.2) with hc | hc
      · exact absurd hc hg
      · have hn := (hc y hyW).neg
        rw [neg_neg] at hn
        exact h1.unique (hn.congr_source (by rw [hμB'eq i y hi, if_neg hg]; rfl))
  let ν : ClassFamily 3 X := fun z => if z ∈ φ '' U then νA z else νB z
  have hfA : IsFamilyOn ν (φ '' U) := hA.congr fun z hz => (if_pos hz).symm
  have hfB : IsFamilyOn ν (range b) := hB.congr fun z hz => by
    obtain ⟨y, rfl⟩ := hz
    by_cases hy : b y ∈ φ '' U
    · exact (hagree y hy).trans (if_pos hy).symm
    · exact (if_neg hy).symm
  obtain ⟨o, -⟩ := exists_orientation hX (μ := ν) (IsFamilyOn.of_local fun z hz => by
    rcases hint.subset hz with h | h
    · exact ⟨_, h, hint.symm.subset.trans' subset_union_left, hfA⟩
    · exact ⟨_, h, hint.symm.subset.trans' subset_union_right, hfB⟩)
  exact ⟨o⟩

end FiniteTypeFoundations

end
