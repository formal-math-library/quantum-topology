/-
The closed sides of a node are smooth handlebodies.
-/
import Canon.Bridge.Proofs.Heegaard.HandlebodyBicollar
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Manifold3.HeegaardSplitting
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# The sides of a node as smooth handlebodies

A homeomorphism of two sides with bicollars which carries frontier to frontier extends, by the
bicollars, to open neighbourhoods. So a side homeomorphic to the standard smooth handlebody has a
homeomorphism of neighbourhoods onto it which is smooth on the side: it is a smooth handlebody.

## Main results

* `Bridge.exists_homeomorph_neighbourhoods`: the extension to neighbourhoods.
* `Bridge.isSmoothHandlebody_of_isSideBicollar`: sides which are handlebodies are smooth ones.
* `Bridge.isSmoothHeegaardSplitting_node`: the sides of a node are a smooth splitting.
-/

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace E2 S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace E2 S'] [IsManifold (𝓡 2) ∞ S']
  {P P' : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P]
  [TopologicalSpace P'] [T2Space P'] [ChartedSpace E3 P'] [IsManifold (𝓡 3) ∞ P']
  {A : Set P} {A' : Set P'} {u : S × ℝ → P} {u' : S' × ℝ → P'}

open Classical in
/-- The map given by `e` on a side and by `σ` on the heights of the bicollar. -/
private def extendAlong [Nonempty P'] (u : S × ℝ → P) (u' : S' × ℝ → P') (e : A → A')
    (σ : S → S') (x : P) : P' :=
  if h : x ∈ A then e ⟨x, h⟩
  else if h' : x ∈ range u then u' (σ h'.choose.1, h'.choose.2) else Classical.arbitrary P'

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space S'] [CompactSpace S']
  [IsManifold (𝓡 2) ∞ S'] [T2Space P] [IsManifold (𝓡 3) ∞ P] [T2Space P']
  [IsManifold (𝓡 3) ∞ P'] in
/-- The extended map is continuous at the points of the side and of the bicollar, where it has
values in their images, and inverse data give an inverse. -/
private theorem extendAlong_spec [Nonempty P] [Nonempty P'] (hu : IsSideBicollar A u)
    (hu' : IsSideBicollar A' u') (e : A ≃ₜ A') (σ : S ≃ₜ S')
    (hσ : ∀ p (h : u (p, 0) ∈ A), (e ⟨u (p, 0), h⟩ : P') = u' (σ p, 0))
    {x : P} (hx : x ∈ A ∪ range u) :
    ContinuousAt (extendAlong u u' e σ) x ∧ extendAlong u u' e σ x ∈ A' ∪ range u' ∧
      (x ∈ A ↔ extendAlong u u' e σ x ∈ A') ∧
      extendAlong u' u e.symm σ.symm (extendAlong u u' e σ x) = x := by
  set G := extendAlong u u' e σ
  have hA : ∀ y (h : y ∈ A), G y = e ⟨y, h⟩ := fun y h => dif_pos h
  have hB : ∀ p t, 0 < t → G (u (p, t)) = u' (σ p, t) := fun p t ht => by
    have h' : u (p, t) ∈ range u := mem_range_self _
    show extendAlong u u' e σ _ = _
    rw [extendAlong, dif_neg (fun h => ((hu.mem_iff p t).1 h).not_gt ht), dif_pos h',
      hu.injective h'.choose_spec]
  refine ⟨?_, ?_⟩
  · by_cases hxu : x ∈ range u
    · obtain ⟨z, rfl⟩ := hxu
      rw [← hu.isOpenEmbedding.continuousAt_iff]
      have hmin : ∀ w : S × ℝ, u (w.1, min w.2 0) ∈ A := fun w =>
        (hu.mem_iff _ _).2 (min_le_right _ _)
      have hlow : Continuous fun w : S × ℝ => (e ⟨u (w.1, min w.2 0), hmin w⟩ : P') :=
        continuous_subtype_val.comp (e.continuous.comp ((hu.isOpenEmbedding.continuous.comp
          (continuous_fst.prodMk (continuous_snd.min continuous_const))).subtype_mk hmin))
      have hhigh : Continuous fun w : S × ℝ => u' (σ w.1, w.2) :=
        hu'.isOpenEmbedding.continuous.comp
          ((σ.continuous.comp continuous_fst).prodMk continuous_snd)
      have heq : G ∘ u = fun w => if w.2 ≤ 0 then (e ⟨u (w.1, min w.2 0), hmin w⟩ : P')
          else u' (σ w.1, w.2) := by
        funext ⟨p, t⟩
        by_cases ht : t ≤ 0
        · simp only [comp_apply, if_pos ht]
          rw [hA _ ((hu.mem_iff p t).2 ht)]
          simp only [min_eq_left ht]
        · simp only [comp_apply, if_neg ht]
          exact hB p t (not_le.1 ht)
      rw [heq]
      refine (Continuous.if_le hlow hhigh continuous_snd continuous_const fun w hw => ?_).continuousAt
      obtain ⟨p, t⟩ := w
      obtain rfl : t = 0 := hw
      simp only [min_self]
      exact hσ p _
    · have hxA : x ∈ A := hx.resolve_right hxu
      have hint : x ∈ interior A := by
        by_contra h
        have hx' : x ∈ frontier A := ⟨subset_closure hxA, h⟩
        rw [hu.frontier_eq] at hx'
        obtain ⟨p, hp⟩ := hx'
        exact hxu ⟨(p, 0), hp⟩
      refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        (mem_interior_iff_mem_nhds.1 hint))
      rw [show A.domRestrict G = fun y : A => (e y : P') from funext fun y => hA y y.2]
      exact continuous_subtype_val.comp e.continuous
  by_cases hxA : x ∈ A
  · rw [hA x hxA]
    refine ⟨.inl (e ⟨x, hxA⟩).2, iff_of_true hxA (e ⟨x, hxA⟩).2, ?_⟩
    rw [extendAlong, dif_pos (e ⟨x, hxA⟩).2, Subtype.coe_eta, e.symm_apply_apply]
  · obtain ⟨⟨p, t⟩, rfl⟩ := hx.resolve_left hxA
    have ht : 0 < t := not_le.1 fun h => hxA ((hu.mem_iff p t).2 h)
    have hn : u' (σ p, t) ∉ A' := fun h => ((hu'.mem_iff _ _).1 h).not_gt ht
    have hr : u' (σ p, t) ∈ range u' := mem_range_self _
    rw [hB p t ht]
    refine ⟨.inr hr, iff_of_false hxA hn, ?_⟩
    rw [extendAlong, dif_neg hn, dif_pos hr, hu'.injective hr.choose_spec]
    simp only [σ.symm_apply_apply]

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- The side and its bicollar make up an open set. -/
theorem IsSideBicollar.isOpen_union_range (h : IsSideBicollar A u) : IsOpen (A ∪ range u) := by
  rw [show A ∪ range u = interior A ∪ range u from subset_antisymm
    (fun x hx => hx.elim (fun hA => by
      by_cases hi : x ∈ interior A
      · exact .inl hi
      · have hx' : x ∈ frontier A := ⟨subset_closure hA, hi⟩
        rw [h.frontier_eq] at hx'
        obtain ⟨p, hp⟩ := hx'
        exact .inr ⟨(p, 0), hp⟩) .inr)
    (union_subset_union_left _ interior_subset)]
  exact isOpen_interior.union h.isOpenEmbedding.isOpen_range

/-- The neighbourhood of a side made up of the side and its bicollar. -/
def IsSideBicollar.nhd (h : IsSideBicollar A u) : Opens P := ⟨A ∪ range u, h.isOpen_union_range⟩

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S'] [IsManifold (𝓡 2) ∞ S'] [T2Space P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P'] [IsManifold (𝓡 3) ∞ P'] in
/-- A homeomorphism of sides with bicollars, frontier to frontier, extends to their
neighbourhoods. -/
theorem exists_homeomorph_neighbourhoods (hu : IsSideBicollar A u) (hu' : IsSideBicollar A' u')
    (hA : A.Nonempty) (e : A ≃ₜ A')
    (he : ∀ x : A, (x : P) ∈ frontier A ↔ (e x : P') ∈ frontier A') :
    ∃ F : hu.nhd ≃ₜ hu'.nhd, ∀ x : hu.nhd, (x : P) ∈ A ↔ (F x : P') ∈ A' := by
  have : Nonempty P := ⟨hA.some⟩
  have : Nonempty P' := ⟨e ⟨hA.some, hA.some_mem⟩⟩
  have hs : ∀ p, ∃ q, u' (q, 0) = e ⟨u (p, 0), (hu.mem_iff p 0).2 le_rfl⟩ := fun p => by
    have h := (he ⟨_, (hu.mem_iff p 0).2 le_rfl⟩).1 (hu.frontier_eq ▸ mem_range_self p)
    rw [hu'.frontier_eq] at h
    exact h
  choose s hs using hs
  have hemb : IsEmbedding fun q : S' => u' (q, 0) :=
    hu'.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hsc : Continuous s := by
    rw [hemb.continuous_iff]
    refine (continuous_subtype_val.comp (e.continuous.comp ((hu.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk fun p => (hu.mem_iff p 0).2 le_rfl))).congr
      fun p => (hs p).symm
  have hbij : Bijective s := by
    refine ⟨fun p p' h => ?_, fun q => ?_⟩
    · have h1 := e.injective (Subtype.ext ((hs p).symm.trans (h ▸ hs p')))
      exact congrArg Prod.fst (hu.injective (congrArg Subtype.val h1))
    · obtain ⟨⟨y, hyA⟩, hy⟩ := e.surjective ⟨u' (q, 0), (hu'.mem_iff q 0).2 le_rfl⟩
      have hfr : y ∈ frontier A := (he ⟨y, hyA⟩).2 (by
        rw [hy, hu'.frontier_eq]; exact mem_range_self q)
      rw [hu.frontier_eq] at hfr
      obtain ⟨p, rfl⟩ := hfr
      exact ⟨p, hemb.injective ((hs p).trans (congrArg Subtype.val hy))⟩
  let σ : S ≃ₜ S' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s hbij) hsc
  have hσ : ∀ p (h : u (p, 0) ∈ A), (e ⟨u (p, 0), h⟩ : P') = u' (σ p, 0) :=
    fun p _ => (hs p).symm
  have hσ' : ∀ q (h : u' (q, 0) ∈ A'), (e.symm ⟨u' (q, 0), h⟩ : P) = u (σ.symm q, 0) := by
    intro q h
    have h1 := hσ (σ.symm q) ((hu.mem_iff _ _).2 le_rfl)
    rw [σ.apply_symm_apply] at h1
    rw [← show e ⟨_, (hu.mem_iff (σ.symm q) 0).2 le_rfl⟩ = ⟨_, h⟩ from Subtype.ext h1,
      e.symm_apply_apply]
  let G := extendAlong u u' e σ
  let G' := extendAlong u' u e.symm σ.symm
  have hG := fun (x : hu.nhd) => extendAlong_spec hu hu' e σ hσ x.2
  have hG' := fun (y : hu'.nhd) => extendAlong_spec hu' hu e.symm σ.symm hσ' y.2
  refine ⟨{ toFun := fun x => ⟨G x, (hG x).2.1⟩
            invFun := fun y => ⟨G' y, (hG' y).2.1⟩
            left_inv := fun x => Subtype.ext (hG x).2.2.2
            right_inv := fun y => Subtype.ext (by simpa using (hG' y).2.2.2)
            continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2
              fun x => (hG x).1.comp continuous_subtype_val.continuousAt) _
            continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2
              fun y => (hG' y).1.comp continuous_subtype_val.continuousAt) _ },
    fun x => (hG x).2.2.1⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- A bicollar in an open set containing it is one of the trace of the side. -/
theorem IsSideBicollar.restrict (h : IsSideBicollar A u) (W : Opens P) (hW : ∀ z, u z ∈ W) :
    IsSideBicollar (Subtype.val ⁻¹' A : Set W) fun z => (⟨u z, hW z⟩ : W) where
  isClosed := h.isClosed.preimage continuous_subtype_val
  isLocalDiffeomorph z := (W.isLocalDiffeomorph_val _).of_comp
    (h.isOpenEmbedding.continuous.subtype_mk hW).continuousAt (h.isLocalDiffeomorph z)
  injective z w e := h.injective (congrArg Subtype.val e)
  mem_iff p t := h.mem_iff p t
  frontier_eq := by
    rw [← W.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, h.frontier_eq]
    ext x
    simp [Subtype.ext_iff]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A side with a bicollar which is a handlebody, boundary to boundary, is a smooth
handlebody. -/
theorem isSmoothHandlebody_of_isSideBicollar {g : ℕ} {A' : Set M} {u' : S' × ℝ → M}
    (hu' : IsSideBicollar A' u') (e' : A' ≃ₜ handlebody g)
    (he' : ∀ x : A', (x : M) ∈ frontier A' ↔ (e' x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    IsSmoothHandlebody g A' := by
  have hmodel : IsSmoothHandlebody g (smoothHandlebody g) :=
    ⟨id, fun q => (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph q, injOn_id _, image_id _⟩
  obtain ⟨u, hu⟩ := exists_isSideBicollar_of_isSmoothHandlebody hmodel
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have hne : (smoothHandlebody g).Nonempty := (isPathConnected_smoothHandlebody g).nonempty
  set W := hu.nhd
  obtain ⟨F, hF⟩ : ∃ F : W ≃ₜ hu'.nhd, ∀ x : W, (x : E3) ∈ smoothHandlebody g ↔ (F x : M) ∈ A' :=
    exists_homeomorph_neighbourhoods hu hu' hne (e.trans e'.symm) fun x => by
    rw [he, he', Homeomorph.trans_apply, e'.apply_symm_apply]
  have hsW : smoothHandlebody g ⊆ W := subset_union_left
  have hC : IsCompact (Subtype.val ⁻¹' smoothHandlebody g : Set W) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, inter_eq_left.2]
    swap
    · exact fun q hq => ⟨⟨q, hsW hq⟩, rfl⟩
    exact isCompact_smoothHandlebody g
  obtain ⟨F', hF', hreg⟩ := exists_homeomorph_regular_of_sides
    (hu.restrict W fun z => .inr (mem_range_self z))
    (hu'.restrict hu'.nhd fun z => .inr (mem_range_self z)) F (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hF x).1 hx
      · exact fun hy => ⟨F.symm y, (hF _).2 (by rwa [F.apply_symm_apply]), F.apply_symm_apply y⟩)
    hC
  have : Nonempty M := ⟨(F ⟨hne.some, hsW hne.some_mem⟩ : M)⟩
  set f : E3 → M := extend Subtype.val (fun x : W => (F' x : M)) fun _ => Classical.arbitrary M
  have hf : ∀ x : W, f x = F' x := fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨f, fun q => ?_, fun a ha b hb h => ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val) (⟨q, hsW q.2⟩ : W) := by
      rw [show f ∘ Subtype.val = fun x : W => (F' x : M) from funext hf]
      exact (hreg (show (⟨q, hsW q.2⟩ : W) ∈ _ from q.2)).comp (𝓡 3) M
        (hu'.nhd.isLocalDiffeomorph_val _)
    exact (W.isLocalDiffeomorph_val _).of_comp_right h1
  · rw [hf ⟨a, hsW ha⟩, hf ⟨b, hsW hb⟩] at h
    exact congrArg Subtype.val (F'.injective (Subtype.ext h))
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hf ⟨q, hsW hq⟩]
      have : F' ⟨q, hsW hq⟩ ∈ (Subtype.val ⁻¹' A' : Set hu'.nhd) := hF' ▸ mem_image_of_mem F' hq
      exact this
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hF'.ge (show (⟨y, .inl hy⟩ : hu'.nhd) ∈ Subtype.val ⁻¹' A' from hy)
      exact ⟨x, hx, by rw [hf, hxy]⟩

/-- The closed sides of a node are a smooth Heegaard splitting of its genus. -/
theorem isSmoothHeegaardSplitting_node {M : ClosedOrientedManifold 3} (N : SplittingNode M) :
    IsSmoothHeegaardSplitting N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ := by
  have h := isHeegaardSplitting_iff_other.2 N.isHeegaardSplitting_lowSide
  have hmid := closure_lowSide_inter_compl N.middle
  have hfr := frontier_closure_lowSide N.middle
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  refine ⟨isSmoothHandlebody_of_isSideBicollar (isSideBicollar_closure_lowSide N.middle) e₁
      fun x => ?_,
    isSmoothHandlebody_of_isSideBicollar (isSideBicollar_compl_lowSide N.middle) e₂ fun x => ?_,
    h.union_eq_univ, hmid.trans hfr.symm, hmid.trans (frontier_compl _).symm⟩
  · rw [← he₁, hfr, ← hmid]
    exact and_iff_right x.2
  · rw [← he₂, frontier_compl, ← hmid]
    exact and_iff_left x.2

end Bridge

end
