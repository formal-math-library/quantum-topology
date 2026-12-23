/-
The components of a two-coloured surface which do not separate.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.ComponentSides
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Two-coloured surfaces

Let the complement of a proper surface have two colours.  Along a component the colour changes
everywhere or nowhere.  Adding, modulo two, the colourings of the separating components across
which it changes leaves a colour that changes across one given component alone.  So if the others
separate, that one does too: the components across which the colour changes never have exactly
one that does not separate.

## Main results

* `CyclicSurgery.mem_closure_colours_of_component`: the colour changes everywhere or nowhere
  along a component.
* `CyclicSurgery.not_isPreconnected_compl_of_colouring`: if the other components where the
  colour changes separate, so does the given one.
* `CyclicSurgery.exists_nonseparating_component_notMem`: a non-separating component on the set
  where colours change is never the only one.
-/

open Set Topology TopManifold
open Finset (sum_congr)

noncomputable section

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M] {T U V : Set M}

/-- Each half is of one colour, and a point of the surface is in the closure of both colours
exactly if the halves at it differ. -/
theorem HalvesAt.colour_cases {x : M} (D : HalvesAt T x) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcov : U ∪ V = Tᶜ) :
    ((D.nhd ∩ {y | 0 < D.height y} ⊆ U ∧ D.nhd ∩ {y | D.height y < 0} ⊆ V ∨
        D.nhd ∩ {y | 0 < D.height y} ⊆ V ∧ D.nhd ∩ {y | D.height y < 0} ⊆ U) ∧
      ∀ z ∈ D.nhd ∩ T, z ∈ closure U ∩ closure V) ∨
    ((D.nhd ∩ {y | 0 < D.height y} ⊆ U ∧ D.nhd ∩ {y | D.height y < 0} ⊆ U ∨
        D.nhd ∩ {y | 0 < D.height y} ⊆ V ∧ D.nhd ∩ {y | D.height y < 0} ⊆ V) ∧
      ∀ z ∈ D.nhd ∩ T, z ∉ closure U ∩ closure V) := by
  have hpos : D.nhd ∩ {y | 0 < D.height y} ⊆ U ∪ V := fun y hy => hcov.ge fun h =>
    (show (0 : ℝ) < D.height y from hy.2).ne' ((D.mem_iff y hy.1).1 h)
  have hneg : D.nhd ∩ {y | D.height y < 0} ⊆ U ∪ V := fun y hy => hcov.ge fun h =>
    (show D.height y < (0 : ℝ) from hy.2).ne ((D.mem_iff y hy.1).1 h)
  have hsame : ∀ {O O' : Set M}, O ∪ O' = Tᶜ → Disjoint O O' →
      D.nhd ∩ {y | 0 < D.height y} ⊆ O → D.nhd ∩ {y | D.height y < 0} ⊆ O →
      ∀ z ∈ D.nhd ∩ T, z ∉ closure O' := by
    intro O O' hc hd h1 h2 z hz hzO
    obtain ⟨w, hw, hwO⟩ := mem_closure_iff.1 hzO D.nhd D.isOpen_nhd hz.1
    rcases lt_trichotomy (D.height w) 0 with h | h | h
    · exact disjoint_left.1 hd (h2 ⟨hw, h⟩) hwO
    · exact hc.le (.inr hwO) ((D.mem_iff w hw).2 h)
    · exact disjoint_left.1 hd (h1 ⟨hw, h⟩) hwO
  rcases D.isPreconnected_pos.subset_or_subset hU hV hUV hpos with h1 | h1 <;>
    rcases D.isPreconnected_neg.subset_or_subset hU hV hUV hneg with h2 | h2
  · exact .inr ⟨.inl ⟨h1, h2⟩, fun z hz h => hsame hcov hUV h1 h2 z hz h.2⟩
  · exact .inl ⟨.inl ⟨h1, h2⟩, fun z hz =>
      ⟨closure_mono h1 (D.mem_closure_halves z hz).1, closure_mono h2 (D.mem_closure_halves z hz).2⟩⟩
  · exact .inl ⟨.inr ⟨h1, h2⟩, fun z hz =>
      ⟨closure_mono h2 (D.mem_closure_halves z hz).2, closure_mono h1 (D.mem_closure_halves z hz).1⟩⟩
  · exact .inr ⟨.inr ⟨h1, h2⟩, fun z hz h =>
      hsame ((union_comm V U).trans hcov) hUV.symm h1 h2 z hz h.1⟩

/-- Along a component the colour changes everywhere or nowhere. -/
theorem mem_closure_colours_of_component (hT : IsProperSubmanifold 3 2 T) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hcov : U ∪ V = Tᶜ) {y z : M} (hy : y ∈ T)
    (hz : z ∈ connectedComponentIn T y) (h : y ∈ closure U ∩ closure V) :
    z ∈ closure U ∩ closure V := by
  have : PreconnectedSpace (connectedComponentIn T y) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  let f : connectedComponentIn T y → Prop := fun w => (w : M) ∈ closure U ∩ closure V
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).2 fun w => by
    have hwT := connectedComponentIn_subset _ _ w.2
    obtain ⟨D⟩ := nonempty_halvesAt hT hwT
    refine ⟨Subtype.val ⁻¹' D.nhd, D.isOpen_nhd.preimage continuous_subtype_val, D.mem_nhd,
      fun v hv => propext ?_⟩
    have hvT := connectedComponentIn_subset _ _ v.2
    rcases D.colour_cases hU hV hUV hcov with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact iff_of_true (h' v ⟨hv, hvT⟩) (h' w ⟨D.mem_nhd, hwT⟩)
    · exact iff_of_false (h' v ⟨hv, hvT⟩) (h' w ⟨D.mem_nhd, hwT⟩)
  have h' : f ⟨y, mem_connectedComponentIn hy⟩ := h
  rwa [hf.apply_eq_of_preconnectedSpace _ ⟨z, hz⟩] at h'

/-- A compact proper surface has finitely many components. -/
theorem finite_components [CompactSpace M] (hT : IsProperSubmanifold 3 2 T) :
    (connectedComponentIn T '' T).Finite := by
  let D : ∀ y ∈ T, HalvesAt T y := fun y hy => (nonempty_halvesAt hT hy).some
  obtain ⟨t, ht⟩ := hT.2.1.isCompact.elim_finite_subcover (fun y : T => (D y y.2).nhd)
    (fun y => (D y y.2).isOpen_nhd) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, (D y hy).mem_nhd⟩
  refine (t.finite_toSet.image fun y : T => connectedComponentIn T y).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht hz)
  exact ⟨y, hyt, connectedComponentIn_eq ((D y y.2).subset_component ⟨hzy, hz⟩)⟩

/-- **Separating by colours.** If the colour changes at a point of a component and every other
component across which it changes separates, that component separates. -/
theorem not_isPreconnected_compl_of_colouring [CompactSpace M] [PreconnectedSpace M]
    (hT : IsProperSubmanifold 3 2 T) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcov : U ∪ V = Tᶜ) {p : M} (hp : p ∈ T) (hpc : p ∈ closure U ∩ closure V)
    (hsep : ∀ q ∈ T, q ∉ connectedComponentIn T p → q ∈ closure U ∩ closure V →
      ¬ IsPreconnected (connectedComponentIn T q)ᶜ) :
    ¬ IsPreconnected (connectedComponentIn T p)ᶜ := by
  classical
  set F₀ := connectedComponentIn T p with hF₀
  have hclosed : ∀ y, IsClosed (connectedComponentIn T y) := fun y => by
    by_cases hy : y ∈ T
    · rw [connectedComponentIn_eq_image hy]
      exact hT.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    · rw [connectedComponentIn_eq_empty hy]; exact isClosed_empty
  have heq : ∀ {y z : M}, z ∈ connectedComponentIn T y →
      connectedComponentIn T z = connectedComponentIn T y := fun h => (connectedComponentIn_eq h).symm
  set 𝓕 : Set (Set M) :=
    connectedComponentIn T '' {q ∈ T | q ∉ F₀ ∧ q ∈ closure U ∩ closure V} with h𝓕
  have hfin : 𝓕.Finite := (finite_components hT).subset (image_mono fun q hq => hq.1)
  have hsplit : ∀ G ∈ 𝓕, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = Gᶜ := by
    rintro _ ⟨q, ⟨hqT, hqF, hqc⟩, rfl⟩
    have hs := hsep q hqT hqF hqc
    unfold IsPreconnected at hs
    push Not at hs
    obtain ⟨u, v, hu, hv, hsub, hu', hv', hne⟩ := hs
    refine ⟨(connectedComponentIn T q)ᶜ ∩ u, (connectedComponentIn T q)ᶜ ∩ v,
      (hclosed q).isOpen_compl.inter hu, (hclosed q).isOpen_compl.inter hv, hu', hv', ?_, ?_⟩
    · rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hne]
    · rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  choose! A B hA hB hAne hBne hAB hABG using hsplit
  let s : Set M → M → ZMod 2 := fun O z => if z ∈ O then 1 else 0
  let c : M → ZMod 2 := fun z => s U z + ∑ G ∈ hfin.toFinset, s (A G) z
  have hconst : ∀ {O O' X : Set M} {z z' : M}, Disjoint O O' → X ⊆ O ∨ X ⊆ O' → z ∈ X → z' ∈ X →
      s O z = s O z' := by
    rintro O O' X z z' hd (h | h) hz hz'
    · simp [s, h hz, h hz']
    · simp only [s, if_neg fun hzO => disjoint_left.1 hd hzO (h hz),
        if_neg fun hzO => disjoint_left.1 hd hzO (h hz')]
  -- near a point the terms of the components that miss it are constant
  have hrest : ∀ (y : M) (t : Finset (Set M)), (∀ G ∈ t, G ∈ 𝓕 ∧ y ∉ G) →
      ∃ W : Set M, IsOpen W ∧ y ∈ W ∧
        ∀ z ∈ W, ∑ G ∈ t, s (A G) z = ∑ G ∈ t, s (A G) y := by
    intro y t ht
    let O : Set M → Set M := fun G => if y ∈ A G then A G else B G
    refine ⟨⋂ G ∈ t, O G, isOpen_biInter_finset fun G hG => ?_, mem_iInter₂.2 fun G hG => ?_,
      fun z hz => sum_congr rfl fun G hG => ?_⟩
    · simp only [O]; split_ifs
      exacts [hA G (ht G hG).1, hB G (ht G hG).1]
    · simp only [O]; split_ifs with h
      exacts [h, ((hABG G (ht G hG).1).ge (ht G hG).2).resolve_left h]
    · have hz' := mem_iInter₂.1 hz G hG
      simp only [O] at hz'
      split_ifs at hz' with h
      · exact hconst (hAB G (ht G hG).1) (.inl subset_rfl) hz' h
      · exact hconst (hAB G (ht G hG).1) (.inr subset_rfl) hz'
          (((hABG G (ht G hG).1).ge (ht G hG).2).resolve_left h)
  let side : ZMod 2 → Set M := fun a =>
    {y | y ∉ F₀ ∧ ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∀ z ∈ W, z ∉ T → c z = a}
  have hopen : ∀ a, IsOpen (side a) := fun a => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨hy, W, hW, hyW, hc⟩ => ?_
    exact ⟨W ∩ F₀ᶜ, fun z hz => ⟨hz.2, W, hW, hz.1, hc⟩, hW.inter (hclosed p).isOpen_compl,
      hyW, hy⟩
  have hdisj : ∀ {a b : ZMod 2}, a ≠ b → Disjoint (side a) (side b) := fun {a b} hab => by
    refine disjoint_left.2 ?_
    rintro y ⟨-, W, hW, hyW, hc⟩ ⟨-, W', hW', hyW', hc'⟩
    refine hab ?_
    suffices h : ∃ z ∈ W ∩ W', z ∉ T by
      obtain ⟨z, hz, hzT⟩ := h
      exact (hc z hz.1 hzT).symm.trans (hc' z hz.2 hzT)
    by_cases hyT : y ∈ T
    · obtain ⟨D⟩ := nonempty_halvesAt hT hyT
      obtain ⟨z, hz, hzD, hzh⟩ := mem_closure_iff.1
        (D.mem_closure_halves y ⟨D.mem_nhd, hyT⟩).1 _ (hW.inter hW') ⟨hyW, hyW'⟩
      exact ⟨z, hz, fun h => (show (0 : ℝ) < D.height z from hzh).ne' ((D.mem_iff z hzD).1 h)⟩
    · exact ⟨y, ⟨hyW, hyW'⟩, hyT⟩
  have hcomp : ∀ G ∈ 𝓕, G ⊆ T := by
    rintro _ ⟨q, -, rfl⟩
    exact connectedComponentIn_subset _ _
  have hcover : F₀ᶜ ⊆ side 0 ∪ side 1 := fun y hy => by
    suffices h : ∃ a, y ∈ side a by
      obtain ⟨a, ha⟩ := h
      fin_cases a
      exacts [.inl ha, .inr ha]
    by_cases hyT : y ∈ T
    swap
    · obtain ⟨W, hW, hyW, hc⟩ := hrest y hfin.toFinset fun G hG =>
        ⟨hfin.mem_toFinset.1 hG, fun h => hyT (hcomp G (hfin.mem_toFinset.1 hG) h)⟩
      rcases hcov.ge hyT with h | h
      · exact ⟨c y, hy, W ∩ U, hW.inter hU, ⟨hyW, h⟩, fun z hz _ => by
          simp only [c, hc z hz.1, hconst hUV (.inl subset_rfl) hz.2 h]⟩
      · exact ⟨c y, hy, W ∩ V, hW.inter hV, ⟨hyW, h⟩, fun z hz _ => by
          simp only [c, hc z hz.1, hconst hUV (.inr subset_rfl) hz.2 h]⟩
    · set G₀ := connectedComponentIn T y with hG₀
      obtain ⟨W, hW, hyW, hc⟩ := hrest y (hfin.toFinset.erase G₀) fun G hG => by
        obtain ⟨hne, hG'⟩ := Finset.mem_erase.1 hG
        refine ⟨hfin.mem_toFinset.1 hG', fun h => hne ?_⟩
        obtain ⟨q, -, rfl⟩ := hfin.mem_toFinset.1 hG'
        exact (heq h).symm
      obtain ⟨D⟩ := nonempty_halvesAt hT hyT
      obtain ⟨zp, hzp⟩ := D.pos_nonempty hyT
      obtain ⟨zn, hzn⟩ := D.neg_nonempty hyT
      have hsplit : ∀ z, c z = (s U z + if G₀ ∈ 𝓕 then s (A G₀) z else 0) +
          ∑ G ∈ hfin.toFinset.erase G₀, s (A G) z := fun z => by
        simp only [c, add_assoc]
        split_ifs with hG
        · rw [Finset.add_sum_erase _ (fun G => s (A G) z) (hfin.mem_toFinset.2 hG)]
        · rw [Finset.erase_eq_of_notMem (mt hfin.mem_toFinset.1 hG), zero_add]
      let r : M → ZMod 2 := fun z => s U z + if G₀ ∈ 𝓕 then s (A G₀) z else 0
      have hy0 := mem_connectedComponentIn (F := T) hyT
      have hflip : G₀ ∈ 𝓕 ↔ y ∈ closure U ∩ closure V := by
        refine ⟨?_, fun h => ⟨y, ⟨hyT, hy, h⟩, rfl⟩⟩
        rintro ⟨q, ⟨hqT, -, hqc⟩, hq⟩
        exact mem_closure_colours_of_component hT hU hV hUV hcov hqT (hq.symm ▸ hy0) hqc
      have hr : ∀ z ∈ D.nhd, z ∉ T → r z = r zp := by
        intro z hz hzT
        have hsU : ∀ {X : Set M}, X ⊆ U ∨ X ⊆ V → ∀ {a b}, a ∈ X → b ∈ X → s U a = s U b :=
          fun h _ _ ha hb => hconst hUV h ha hb
        rcases lt_trichotomy (D.height z) 0 with h | h | h
        rotate_left
        · exact absurd ((D.mem_iff z hz).2 h) hzT
        · have hz' : z ∈ D.nhd ∩ {w | 0 < D.height w} := ⟨hz, h⟩
          simp only [r]
          congr 1
          · rcases D.colour_cases hU hV hUV hcov with ⟨(h' | h'), -⟩ | ⟨(h' | h'), -⟩
            exacts [hsU (.inl h'.1) hz' hzp, hsU (.inr h'.1) hz' hzp, hsU (.inl h'.1) hz' hzp,
              hsU (.inr h'.1) hz' hzp]
          · split_ifs with hG
            · rcases halves_separated (S := T) (p := y) hT (hA _ hG) (hB _ hG) (hAB _ hG)
                (hABG _ hG) (hAne _ hG) (hBne _ hG) hy0 D with h' | h'
              exacts [hconst (hAB _ hG) (.inl h'.1) hz' hzp, hconst (hAB _ hG) (.inr h'.1) hz' hzp]
            · rfl
        · have hz' : z ∈ D.nhd ∩ {w | D.height w < 0} := ⟨hz, h⟩
          simp only [r]
          rcases D.colour_cases hU hV hUV hcov with ⟨h', hflipT⟩ | ⟨h', hflipT⟩
          · have hG : G₀ ∈ 𝓕 := hflip.2 (hflipT y ⟨D.mem_nhd, hyT⟩)
            have hne : ∀ {O O' : Set M}, Disjoint O O' → z ∈ O' → zp ∈ O →
                s O z = 0 ∧ s O zp = 1 := fun hd h1 h2 =>
              ⟨if_neg fun h => disjoint_left.1 hd h h1, if_pos h2⟩
            have hne' : ∀ {O O' : Set M}, Disjoint O O' → z ∈ O → zp ∈ O' →
                s O z = 1 ∧ s O zp = 0 := fun hd h1 h2 =>
              ⟨if_pos h1, if_neg fun h => disjoint_left.1 hd h h2⟩
            simp only [if_pos hG]
            rcases h' with h' | h' <;>
              rcases halves_separated (S := T) (p := y) hT (hA _ hG) (hB _ hG) (hAB _ hG)
                (hABG _ hG) (hAne _ hG) (hBne _ hG) hy0 D with g | g
            · rw [(hne hUV (h'.2 hz') (h'.1 hzp)).1, (hne hUV (h'.2 hz') (h'.1 hzp)).2,
                (hne (hAB _ hG) (g.2 hz') (g.1 hzp)).1, (hne (hAB _ hG) (g.2 hz') (g.1 hzp)).2]
              decide
            · rw [(hne hUV (h'.2 hz') (h'.1 hzp)).1, (hne hUV (h'.2 hz') (h'.1 hzp)).2,
                (hne' (hAB _ hG) (g.2 hz') (g.1 hzp)).1, (hne' (hAB _ hG) (g.2 hz') (g.1 hzp)).2]
              decide
            · rw [(hne' hUV (h'.2 hz') (h'.1 hzp)).1, (hne' hUV (h'.2 hz') (h'.1 hzp)).2,
                (hne (hAB _ hG) (g.2 hz') (g.1 hzp)).1, (hne (hAB _ hG) (g.2 hz') (g.1 hzp)).2]
              decide
            · rw [(hne' hUV (h'.2 hz') (h'.1 hzp)).1, (hne' hUV (h'.2 hz') (h'.1 hzp)).2,
                (hne' (hAB _ hG) (g.2 hz') (g.1 hzp)).1, (hne' (hAB _ hG) (g.2 hz') (g.1 hzp)).2]
              decide
          · have hG : G₀ ∉ 𝓕 := fun hG => hflipT y ⟨D.mem_nhd, hyT⟩ (hflip.1 hG)
            simp only [if_neg hG, add_zero]
            rcases h' with h' | h'
            · simp [s, h'.2 hz', h'.1 hzp]
            · exact (if_neg fun h => disjoint_left.1 hUV h (h'.2 hz')).trans
                (if_neg fun h => disjoint_left.1 hUV h (h'.1 hzp)).symm
      exact ⟨r zp + ∑ G ∈ hfin.toFinset.erase G₀, s (A G) y, hy, W ∩ D.nhd,
        hW.inter D.isOpen_nhd, ⟨hyW, D.mem_nhd⟩, fun z hz hzT => by
          rw [hsplit z, hc z hz.1, show _ + (if G₀ ∈ 𝓕 then s (A G₀) z else 0) = r z from rfl,
            hr z hz.2 hzT]⟩
  -- at `p` the colour takes both values
  obtain ⟨D⟩ := nonempty_halvesAt hT hp
  have hpF : p ∈ F₀ := mem_connectedComponentIn hp
  obtain ⟨W, hW, hpW, hcW⟩ := hrest p hfin.toFinset fun G hG => by
    obtain ⟨q, ⟨hqT, hqF, -⟩, rfl⟩ := hfin.mem_toFinset.1 hG
    refine ⟨hfin.mem_toFinset.1 hG, fun h => hqF ?_⟩
    rw [hF₀, heq h]
    exact mem_connectedComponentIn ‹q ∈ T›
  obtain ⟨z₁, hz₁W, hz₁U⟩ := mem_closure_iff.1 hpc.1 W hW hpW
  obtain ⟨z₂, hz₂W, hz₂V⟩ := mem_closure_iff.1 hpc.2 W hW hpW
  have hz₁T : z₁ ∉ T := hcov.le (.inl hz₁U)
  have hz₂T : z₂ ∉ T := hcov.le (.inr hz₂V)
  have hne : c z₁ ≠ c z₂ := by
    have h2 : z₂ ∉ U := fun h => disjoint_left.1 hUV h hz₂V
    simp only [c, hcW z₁ hz₁W, hcW z₂ hz₂W, s, if_pos hz₁U, if_neg h2]
    intro h
    exact one_ne_zero (add_right_cancel (h.trans (by rw [zero_add])))
  have hval : ∀ z, z ∉ T → ∀ {a}, z ∈ side a → c z = a := fun z hz a ⟨_, _, _, hzW, h⟩ =>
    h z hzW hz
  intro hpre
  have hnot : ∀ z, z ∉ T → z ∈ F₀ᶜ := fun z hz h => hz (connectedComponentIn_subset _ _ h)
  rcases hpre.subset_or_subset (hopen 0) (hopen 1) (hdisj zero_ne_one) hcover with h | h
  · exact hne ((hval z₁ hz₁T (h (hnot z₁ hz₁T))).trans (hval z₂ hz₂T (h (hnot z₂ hz₂T))).symm)
  · exact hne ((hval z₁ hz₁T (h (hnot z₁ hz₁T))).trans (hval z₂ hz₂T (h (hnot z₂ hz₂T))).symm)

/-- **Never exactly one.** Let colours change where the surface meets `R`, and let its components
off `R` separate.  Beside a component on `R` which does not separate there is another. -/
theorem exists_nonseparating_component_notMem [CompactSpace M] [PreconnectedSpace M]
    (hT : IsProperSubmanifold 3 2 T) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcov : U ∪ V = Tᶜ) {R : Set M} (hR : T ∩ R ⊆ closure U ∩ closure V)
    (hoff : ∀ q ∈ T, Disjoint (connectedComponentIn T q) R →
      ¬ IsPreconnected (connectedComponentIn T q)ᶜ)
    {p : M} (hp : p ∈ T ∩ R) (hpsep : IsPreconnected (connectedComponentIn T p)ᶜ) :
    ∃ q ∈ T ∩ R, q ∉ connectedComponentIn T p ∧
      IsPreconnected (connectedComponentIn T q)ᶜ := by
  by_contra! h
  refine not_isPreconnected_compl_of_colouring hT hU hV hUV hcov hp.1 (hR hp)
    (fun q hq hqp _ => ?_) hpsep
  by_cases hd : Disjoint (connectedComponentIn T q) R
  · exact hoff q hq hd
  · obtain ⟨r, hrq, hrR⟩ := not_disjoint_iff.1 hd
    rw [connectedComponentIn_eq hrq]
    refine h r ⟨connectedComponentIn_subset _ _ hrq, hrR⟩ fun hrp => hqp ?_
    rw [connectedComponentIn_eq hrp, ← connectedComponentIn_eq hrq]
    exact mem_connectedComponentIn hq

end CyclicSurgery

end
