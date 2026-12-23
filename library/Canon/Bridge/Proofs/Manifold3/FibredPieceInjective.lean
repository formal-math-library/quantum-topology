/-
Fibred submanifolds and their components are injective on fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold3.SaturatedPart
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Fibred submanifolds are injective on fundamental groups

A piece with collared frontier is pushed along the collar into its interior, which is open and
closed in the complement of the frontier.  That complement is injective on fundamental groups
when the frontier is, and so is then the piece, with each of its components.

## Main results

* `SkeinStructure.Guts.IsCollaredPiece.isPi1Injective`: pieces with injective collared frontier.
* `SkeinStructure.Guts.isPi1Injective_component_of_isFibredSubmanifold`: the components of a
  fibred submanifold.
-/

open Set Topology Manifold3
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X]

/-- Finitely many disjoint closed injective sets have an injective union. -/
theorem isPi1Injective_iUnion {ι : Type} [Finite ι] {A : ι → Set X} (hcl : ∀ i, IsClosed (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hA : ∀ i, IsPi1Injective (A i)) :
    IsPi1Injective (⋃ i, A i) := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hsat : ∀ S, IsPreconnected S → S ⊆ ⋃ i, A i → (S ∩ A i).Nonempty → S ⊆ A i := by
    intro S hS hsub hne
    by_contra hnot
    obtain ⟨y, hyS, hy⟩ := not_subset.1 hnot
    obtain ⟨z, -, hzi, hzR⟩ := isPreconnected_closed_iff.1 hS _
      (⋃ j ∈ {j | j ≠ i}, A j) (hcl i) ((toFinite _).isClosed_biUnion fun j _ => hcl j)
      (fun w hw => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hw)
        rcases eq_or_ne j i with rfl | hji
        · exact Or.inl hj
        · exact Or.inr (mem_biUnion hji hj))
      hne ⟨y, hyS, by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hyS)
        exact mem_biUnion (fun e => hy (e ▸ hj)) hj⟩
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzR
    exact disjoint_left.1 (hd hj) hzj hzi
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨δ, hδ⟩ := exists_path_of_saturated (a := ⟨x, hi⟩) (b := ⟨x, hi⟩)
    (subset_iUnion A i) hsat γ
  have hnull : Path.Homotopic.Quotient.mk δ = .refl _ :=
    (Canon.fundamentalGroup_map_injective_iff _ _).1 (hA i _) _ (by rw [← hδ] at hq; exact hq)
  rw [← hδ]
  exact congrArg (fun u => Path.Homotopic.Quotient.map u
    ⟨Set.inclusion (subset_iUnion A i), continuous_inclusion _⟩) hnull

namespace IsCollaredPiece

variable [T2Space X] {K : Type} [TopologicalSpace K] [CompactSpace K] {Y : Set X}
  {c : K × ℝ → X} (h : IsCollaredPiece Y c)
include h

/-- A piece is pushed along the collar into its interior. -/
theorem exists_push : ∃ H : C(I × ↥Y, ↥Y),
    (∀ y, H (0, y) = y) ∧ ∀ y, (H (1, y) : X) ∈ interior Y := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · refine ⟨⟨Prod.snd, continuous_snd⟩, fun y => rfl, fun y => by_contra fun hy => ?_⟩
    obtain ⟨k, -⟩ := h.frontier_eq.subset ⟨subset_closure y.2, hy⟩
    exact isEmptyElim k
  let g : X → K × ℝ := Function.invFun c
  have hg : ∀ p, g (c p) = p := Function.leftInverse_invFun h.isOpenEmbedding.injective
  have hgc : ContinuousOn g (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine h.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨_, p, rfl⟩ := x
    rw [Set.domRestrict_apply, hg]
    exact h.isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  let f : I × ↥Y → X := fun q =>
    if (q.2 : X) ∈ range c then c ((g q.2).1, (g q.2).2 - (q.1 : ℝ) * max ((g q.2).2 + 1) 0)
    else q.2
  have hfc : ∀ s k t, ∀ hx : c (k, t) ∈ Y,
      f (s, ⟨c (k, t), hx⟩) = c (k, t - (s : ℝ) * max (t + 1) 0) := fun s k t hx => by
    simp only [f, if_pos (show c (k, t) ∈ range c from mem_range_self _), hg]
  have hfY : ∀ q, f q ∈ Y := by
    rintro ⟨s, x, hx⟩
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      rw [hfc, h.mem_iff]
      nlinarith [(h.mem_iff k t).1 hx, s.2.1, le_max_right (t + 1) 0]
    · simpa only [f, if_neg hr] using hx
  let A : Set (I × ↥Y) := {q | (q.2 : X) ∉ c '' (univ ×ˢ Ioi (-1))}
  let B : Set (I × ↥Y) := {q | (q.2 : X) ∈ c '' (univ ×ˢ Icc (-1) 0)}
  have hA : IsClosed A :=
    ((h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).preimage
      (continuous_subtype_val.comp continuous_snd)).isClosed_compl
  have hB : IsClosed B :=
    (((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous).isClosed).preimage
      (continuous_subtype_val.comp continuous_snd)
  have hfA : ∀ q ∈ A, f q = (q.2 : X) := by
    rintro ⟨s, x, hx⟩ hq
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      have ht : t ≤ -1 := not_lt.1 fun ht => hq ⟨(k, t), ⟨trivial, ht⟩, rfl⟩
      rw [hfc, max_eq_right (by linarith : t + 1 ≤ 0), mul_zero, sub_zero]
    · simp only [f, if_neg hr]
  have hcont : Continuous f := by
    rw [← continuousOn_univ, show (univ : Set (I × ↥Y)) = A ∪ B from (eq_univ_of_forall ?_).symm]
    · refine ContinuousOn.union_of_isClosed
        ((continuous_subtype_val.comp continuous_snd).continuousOn.congr hfA) ?_ hA hB
      have hmaps : MapsTo (fun q : I × ↥Y => (q.2 : X)) B (range c) :=
        fun q hq => image_subset_range _ _ hq
      have h1 : ContinuousOn (fun q : I × ↥Y => g q.2) B :=
        hgc.comp (continuous_subtype_val.comp continuous_snd).continuousOn hmaps
      have hF : Continuous fun u : (K × ℝ) × ℝ => c (u.1.1, u.1.2 - u.2 * max (u.1.2 + 1) 0) :=
        h.isOpenEmbedding.continuous.comp (by fun_prop)
      refine ContinuousOn.congr (hF.comp_continuousOn
        (h1.prodMk (continuous_subtype_val.comp continuous_fst).continuousOn)) fun q hq => ?_
      simp only [f, if_pos (hmaps hq)]
      rfl
    · rintro ⟨s, x, hx⟩
      by_cases hq : x ∈ c '' (univ ×ˢ Ioi (-1))
      · obtain ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩ := hq
        exact Or.inr ⟨(k, t), ⟨trivial, (le_of_lt ht), (h.mem_iff k t).1 hx⟩, rfl⟩
      · exact Or.inl hq
  refine ⟨⟨fun q => ⟨f q, hfY q⟩, hcont.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => ?_⟩
  · obtain ⟨x, hx⟩ := y
    show f (0, ⟨x, hx⟩) = x
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      simp [hfc]
    · simp only [f, if_neg hr]
  · obtain ⟨x, hx⟩ := y
    show f (1, ⟨x, hx⟩) ∈ interior Y
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      rw [hfc]
      refine interior_maximal (s := Y) (t := c '' (univ ×ˢ Iio 0)) ?_
        (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
        ⟨_, ⟨trivial, ?_⟩, rfl⟩
      · rintro _ ⟨⟨k', t'⟩, ⟨-, ht'⟩, rfl⟩
        exact (h.mem_iff k' t').2 (le_of_lt ht')
      · show t - ((1 : I) : ℝ) * max (t + 1) 0 < 0
        have := le_max_left (t + 1) 0
        simp only [Icc.coe_one, one_mul]
        linarith
    · simp only [f, if_neg hr]
      refine by_contra fun hy => hr ?_
      obtain ⟨k, hk⟩ := h.frontier_eq.subset ⟨subset_closure hx, hy⟩
      exact ⟨_, hk⟩

/-- **A piece with collared injective frontier is injective on fundamental groups.** -/
theorem isPi1Injective
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : IsPi1Injective (frontier Y)) : IsPi1Injective Y := by
  -- the middle is the first factor
  let mid : K → ↥(frontier Y) := fun k => ⟨c (k, 0), h.frontier_eq ▸ mem_range_self k⟩
  have hmid : Function.Bijective mid :=
    ⟨fun k l e => (Prod.ext_iff.1 (h.isOpenEmbedding.injective (congrArg Subtype.val e))).1,
      fun ⟨x, hx⟩ => by
        obtain ⟨k, hk⟩ := h.frontier_eq.subset hx
        exact ⟨k, Subtype.ext hk⟩⟩
  let ψ : K ≃ₜ ↥(frontier Y) := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective mid hmid)
    ((h.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _)
  have hcompl := Canon.injective_map_compl_of_collar (L := frontier Y) isClosed_frontier hnice
    hinj isOpen_univ (fun _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
    (k := fun q => c (ψ.symm q.1.1, q.1.2))
    (h.isOpenEmbedding.comp ((ψ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding.comp
      isOpen_univ.isOpenEmbedding_subtypeVal))
    (fun s => congrArg Subtype.val (ψ.apply_symm_apply s))
  have hsub : interior Y ⊆ (frontier Y)ᶜ := fun x hx hf => hf.2 hx
  have hint : IsPi1Injective (interior Y) := by
    refine isPi1Injective_of_saturated hcompl hsub fun S hS hsubS hne => ?_
    refine hS.subset_left_of_subset_union isOpen_interior h.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun x hx => ?_) hne
    by_cases hxY : x ∈ Y
    · exact Or.inl (by_contra fun hi => hsubS hx ⟨subset_closure hxY, hi⟩)
    · exact Or.inr hxY
  intro y
  obtain ⟨H, h0, h1⟩ := h.exists_push
  let j : C(↥(interior Y), ↥Y) := ⟨Set.inclusion interior_subset, continuous_inclusion _⟩
  let r : C(↥Y, ↥(interior Y)) := ⟨fun z => ⟨H (1, z), h1 z⟩, by fun_prop⟩
  let i : C(↥Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hhom : (ContinuousMap.id ↥Y).Homotopic (j.comp r) := ⟨⟨H, h0, fun z => rfl⟩⟩
  have hr : Function.Injective (FundamentalGroup.map r y) :=
    Canon.fundamentalGroup_map_injective_of_comp
      (Canon.fundamentalGroup_map_injective_of_homotopic hhom
        (Canon.fundamentalGroup_map_id_injective y))
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  refine (Canon.fundamentalGroup_map_injective_iff _ _).1 hr q ?_
  refine (Canon.fundamentalGroup_map_injective_iff _ _).1 (hint _) _ ?_
  rw [← Path.Homotopic.Quotient.map_comp]
  exact Canon.map_eq_refl_of_homotopic
    ((ContinuousMap.Homotopic.refl i).comp hhom).symm q hq

end IsCollaredPiece

/-- **The components of a fibred submanifold are injective on fundamental groups.** -/
theorem isPi1Injective_component_of_isFibredSubmanifold {P C : Set X}
    (hX : TopManifold.IsTopologicalManifold 3 X) (hC : IsFibredSubmanifold P C) (x : X) :
    IsPi1Injective (connectedComponentIn C x) := by
  have := hX.t2Space
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hX
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hfr : frontier C = ⋃ i, range fun p => c ((i, p), 0) := by
    rw [hc.frontier_eq]
    ext z
    simp
  refine isPi1Injective_of_saturated (hc.isPi1Injective (fun y O hO => ?_) ?_)
    (connectedComponentIn_subset C x) fun S hS hsub ⟨z, hzS, hz⟩ =>
      connectedComponentIn_eq hz ▸ hS.subset_connectedComponentIn hzS hsub
  · obtain ⟨U, hUO, hU, hyU, hs⟩ := Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) y O hO
    exact ⟨U, hU, hyU, hUO, hs.simplyConnectedSpace⟩
  · rw [hfr]
    refine isPi1Injective_iUnion (fun i => ?_) (fun i j hij => ?_) hinj
    · exact (isCompact_range (hc.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨p', he⟩
      exact hij (congrArg (fun q => q.1.1) (hc.isOpenEmbedding.injective he)).symm

end SkeinStructure.Guts

end
