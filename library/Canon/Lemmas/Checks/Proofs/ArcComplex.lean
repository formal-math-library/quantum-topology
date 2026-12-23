/-
The arc complex of a bordered surface is a pseudomanifold, and flips connect it.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.MarkedSurface.TaggedArc.Proofs.FlipTheorems
import Canon.MarkedSurface.TaggedArc.Proofs.IdealTriangulationExists

/-!
# Arc complexes and flips of bordered surfaces

The arc complex of a bordered surface with marked points is pure. A simplex that misses one arc of
a maximal simplex lies in one or two maximal simplices: in one when it has a loop, but not the arc
which that loop encloses, and in two otherwise. The graph of the maximal simplices and of these
common faces, the flip graph, is connected.

## Main results

* `isPseudomanifold`, `connected_flipGraph`.
-/

open Set Relation
open scoped Manifold ContDiff

namespace Checks.ArcComplex

open MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- Compatibility of arcs is symmetric. -/
theorem compatible_symm {a b : Arc (𝓡∂ 2) M} (h : a.Compatible b) : b.Compatible a :=
  h.imp Eq.symm fun ⟨C, C', h1, h2, h3⟩ => ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩

/-- Pairwise compatible arcs lie in an ideal triangulation. -/
theorem exists_isIdealTriangulation {T : Set (Arc (𝓡∂ 2) M)} (hT : T.Pairwise Arc.Compatible) :
    ∃ U, T ⊆ U ∧ IsIdealTriangulation U := by
  obtain ⟨U, hTU, hU⟩ := zorn_subset_nonempty {U | U.Pairwise Arc.Compatible} (fun c hc hchain _ =>
    ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2 fun s hs => hc hs,
      fun s hs => subset_sUnion_of_mem hs⟩) T hT
  exact ⟨U, hTU, hU.prop, fun a ha => hU.mem_of_prop_insert
    (hU.prop.insert fun b hb _ => ⟨ha b hb, compatible_symm (ha b hb)⟩)⟩

/-- The simplices of the arc complex that lie in no other are the finite ideal triangulations. -/
theorem maximal_mem_arcComplex_iff {s : Finset (Arc (𝓡∂ 2) M)} (hs : s.Nonempty) :
    Maximal (· ∈ arcComplex (𝓡∂ 2) M) s ↔ IsIdealTriangulation (s : Set (Arc (𝓡∂ 2) M)) := by
  classical
  refine ⟨fun h => ⟨h.prop.2, fun a ha => ?_⟩, fun h => ⟨⟨hs, h.1⟩, fun t ht hst a ha =>
    h.2 a fun b hb => ?_⟩⟩
  · refine h.2 (y := insert a s) ⟨Finset.insert_nonempty a s, ?_⟩ (Finset.subset_insert a s)
      (Finset.mem_insert_self a s)
    rw [Finset.coe_insert]
    exact h.prop.2.insert fun b hb _ => ⟨ha b hb, compatible_symm (ha b hb)⟩
  · exact or_iff_not_imp_left.2 fun hab => (ht.2 ha (hst hb) hab).resolve_left hab

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {T : Set (Arc (𝓡∂ 2) M)} {l a : Arc (𝓡∂ 2) M}

/-- The arc which a loop of an ideal triangulation encloses is in the triangulation. -/
theorem mem_of_isEnclosingLoop (hS : IsBordered o M) (hT : IsIdealTriangulation T) {b : S}
    (hl : l ∈ T) (h : l.IsEnclosingLoop a b) : a ∈ T := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  obtain ⟨q, -, hq⟩ := (isEnclosingLoop_iff L).1 h
  exact (arcOrbit_injective L).mem_set_image.1
    (((isTriangulation_arcOrbit_iff L hι T).2 hT).enclosed hq (mem_image_of_mem _ hl)).1

/-- An arc of an ideal triangulation which no other arc of it encloses has exactly one flip. -/
theorem existsUnique_flip (hS : IsBordered o M) (ha : a ∉ T)
    (hT : IsIdealTriangulation (insert a T)) (h : ∀ l ∈ T, ∀ b, ¬ l.IsEnclosingLoop a b) :
    ∃! c, c ≠ a ∧ IsIdealTriangulation (insert c T) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hiff (c) : (L.arcSystem hι).IsTriangulation (insert (arcOrbit L c) (arcOrbit L '' T)) ↔
      IsIdealTriangulation (insert c T) := by
    rw [← isTriangulation_arcOrbit_iff L hι, image_insert_eq]
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (L.hasFlips_arcSystem hι).existsUnique_flip ((hiff a).2 hT) _
    (mem_insert _ _) (by
      rintro _ (rfl | ⟨l, hl, rfl⟩) q hq
      · exact (L.arcSystem hι).ne_of_isLoop hq rfl
      · exact h l hl _ ((isEnclosingLoop_iff L).2 ⟨q, rfl, hq⟩))
  rw [insert_sdiff_self_of_notMem fun h => ha ((arcOrbit_injective L).mem_set_image.1 h)] at hx' hu
  obtain ⟨c, rfl⟩ := arcOrbit_surjective L x
  exact ⟨c, ⟨fun e => hx (e ▸ rfl), (hiff c).1 hx'⟩, fun d hd => arcOrbit_injective L
    (hu _ ⟨fun e => hd.1 (arcOrbit_injective L e), (hiff d).2 hd.2⟩)⟩

open Classical in
/-- **The arc complex is a pseudomanifold with boundary** (Lemma 3.6 of Fomin, Shapiro and
Thurston): its maximal simplices have one dimension, every simplex lies in one of them, and one of
codimension one lies in at most two. The boundary consists of the simplices which have a loop, but
not the arc enclosed by the loop. -/
theorem isPseudomanifold (hS : IsBordered o M) : ∃ n,
    (∀ t, Maximal (· ∈ arcComplex (𝓡∂ 2) M) t → t.card = n) ∧
    ∀ s ∈ arcComplex (𝓡∂ 2) M, (∃ t, Maximal (· ∈ arcComplex (𝓡∂ 2) M) t ∧ s ⊆ t) ∧
      (s.card + 1 = n → {t | Maximal (· ∈ arcComplex (𝓡∂ 2) M) t ∧ s ⊆ t}.ncard =
        if ∃ l ∈ s, ∃ a ∉ s, ∃ b, l.IsEnclosingLoop a b then 1 else 2) := by
  obtain ⟨n, hn⟩ := (signedAdjacency_sameExchangeType_proved.{0, 0} hS).1
  have hmax {t : Finset (Arc (𝓡∂ 2) M)} (ht : Maximal (· ∈ arcComplex (𝓡∂ 2) M) t) :
      IsIdealTriangulation (t : Set (Arc (𝓡∂ 2) M)) :=
    (maximal_mem_arcComplex_iff ht.prop.1).1 ht
  have hcard {t : Finset (Arc (𝓡∂ 2) M)} (ht : Maximal (· ∈ arcComplex (𝓡∂ 2) M) t) :
      t.card = n := by
    rw [← (hn _ (hmax ht)).2, ncard_coe_finset]
  have hex (s) (hs : s ∈ arcComplex (𝓡∂ 2) M) :
      ∃ t, Maximal (· ∈ arcComplex (𝓡∂ 2) M) t ∧ s ⊆ t := by
    obtain ⟨U, hsU, hU⟩ := exists_isIdealTriangulation hs.2
    lift U to Finset (Arc (𝓡∂ 2) M) using (hn U hU).1
    exact ⟨U, (maximal_mem_arcComplex_iff (hs.1.mono (Finset.coe_subset.1 hsU))).2 hU,
      Finset.coe_subset.1 hsU⟩
  refine ⟨n, fun t => hcard, fun s hs => ⟨hex s hs, fun hsn => ?_⟩⟩
  -- a maximal simplex over `s` has one more arc
  have hins {t} (ht : Maximal (· ∈ arcComplex (𝓡∂ 2) M) t ∧ s ⊆ t) : ∃ c ∉ s, insert c s = t :=
    (Finset.covBy_iff_exists_insert.1 (Finset.covBy_iff_card_sdiff_eq_one.2 ⟨ht.2, by
      rw [Finset.card_sdiff_of_subset ht.2, hcard ht.1]; omega⟩))
  obtain ⟨t₀, ht₀⟩ := hex s hs
  obtain ⟨a, ha, rfl⟩ := hins ht₀
  split_ifs with h
  · obtain ⟨l, hl, c, hc, b, hlc⟩ := h
    have hmem {t} (ht : Maximal (· ∈ arcComplex (𝓡∂ 2) M) t ∧ s ⊆ t) : t = insert c s := by
      have := mem_of_isEnclosingLoop hS (hmax ht.1) (ht.2 hl) hlc
      obtain ⟨d, -, rfl⟩ := hins ht
      simp_all
    exact ncard_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2 ⟨ht₀, fun t ht =>
      (hmem ht).trans (hmem ht₀).symm⟩⟩
  · push Not at h
    have hco (c) : ((insert c s : Finset _) : Set (Arc (𝓡∂ 2) M)) = insert c (s : Set _) := by simp
    obtain ⟨c, ⟨hca, hc⟩, hu⟩ := existsUnique_flip hS (mt Finset.mem_coe.1 ha)
      (hco a ▸ hmax ht₀.1) fun l hl => h l hl a ha
    have hct := (maximal_mem_arcComplex_iff (Finset.insert_nonempty c s)).2 (hco c ▸ hc)
    refine ncard_eq_two.2 ⟨insert a s, insert c s, fun e => ?_, subset_antisymm (fun t ht => ?_)
      (pair_subset ht₀ ⟨hct, Finset.subset_insert _ _⟩)⟩
    · exact hca ((Finset.insert_inj ha).1 e).symm
    · obtain ⟨d, hd, rfl⟩ := hins ht
      by_cases hda : d = a
      · exact Or.inl (by rw [hda])
      · exact Or.inr (by rw [hu d ⟨hda, hco d ▸ hmax ht.1⟩]; rfl)

/-- **Any two ideal triangulations are related by a sequence of flips** (Proposition 3.8 of Fomin,
Shapiro and Thurston). -/
theorem connected_flipGraph (hS : IsBordered o M) : (flipGraph (𝓡∂ 2) M).Connected := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hreach (T : {T : Set (Arc (𝓡∂ 2) M) // IsIdealTriangulation T}) {Y}
      (h : ReflTransGen (L.arcSystem hι).IsFlipStep (arcOrbit L '' T.1) Y) :
      ∀ U : {T : Set (Arc (𝓡∂ 2) M) // IsIdealTriangulation T}, arcOrbit L '' U.1 = Y →
        (flipGraph (𝓡∂ 2) M).Reachable T U := by
    induction h with
    | refl => exact fun U hU => Subtype.ext ((arcOrbit_injective L).image_injective hU) ▸ .refl _
    | @tail Y Z _ hYZ ih =>
      intro U hU
      obtain ⟨Y, rfl⟩ := (arcOrbit_surjective L).image_surjective Y
      refine (ih ⟨Y, (isTriangulation_arcOrbit_iff L hι Y).1 hYZ.1⟩ rfl).trans
        (SimpleGraph.Adj.reachable ?_)
      obtain ⟨-, -, _, ⟨a, ha, rfl⟩, y, hy, rfl⟩ := hYZ
      obtain ⟨b, rfl⟩ := arcOrbit_surjective L y
      have hb : b ∉ Y := fun h => hy (mem_image_of_mem _ h)
      have hU : U.1 = insert b (Y \ {a}) := (arcOrbit_injective L).image_injective (by
        rw [hU, image_insert_eq, image_sdiff (arcOrbit_injective L), image_singleton])
      have hab : a ≠ b := fun e => hb (e ▸ ha)
      have e1 : Y \ U.1 = {a} := by rw [hU]; ext; simp; aesop
      have e2 : U.1 \ Y = {b} := by rw [hU]; ext; simp; aesop
      exact ⟨e1 ▸ ncard_singleton a, e2 ▸ ncard_singleton b⟩
  obtain ⟨_, T, -, hT, -⟩ := hS.exists_isIdealTriangulation
  exact { preconnected := fun T U => hreach T (L.reflTransGen_isFlipStep hι
            ((isTriangulation_arcOrbit_iff L hι _).2 T.2)
            ((isTriangulation_arcOrbit_iff L hι _).2 U.2)) U rfl
          nonempty := ⟨⟨_, hT⟩⟩ }

end Checks.ArcComplex
