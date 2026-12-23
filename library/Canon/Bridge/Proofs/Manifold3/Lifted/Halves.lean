/-
The half of a lifted face in a lifted piece.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Vertices

/-!
# The halves of a connected set

A connected set of the universal cover that meets each lifted piece of the cut set in a connected
set meets each closed region in a connected set: what lies beyond an edge at a vertex is attached
through one connected piece.  This is why a lifted face that crosses each lifted surface in at
most one arc leaves at most one half in each lifted piece of the cut manifold.

## Main results

* `Canon.TwoSidedCut.adj_of_mem_region`: two regions at one point are adjacent.
* `Canon.TwoSidedCut.inter_region_eq_pieceSet`: adjacent regions meet in the piece of their edge.
* `Canon.TwoSidedCut.isPreconnected_inter_region`: one half in each region.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter

namespace Canon.TwoSidedCut

open TreeSplitting

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- A point of two regions lies on the piece of an edge between their vertices. -/
theorem adj_of_mem_region {w : W} {a b : Piece (p w₀) C.surfaceᶜ}
    (ha : w ∈ C.region hp w₀ a) (hb : w ∈ C.region hp w₀ b) (hne : a ≠ b) :
    (C.graph (p w₀)).Adj a b := by
  rcases ha with ⟨h, rfl⟩ | ⟨h, ha⟩ <;> rcases hb with ⟨h', hb⟩ | ⟨h', hb⟩
  · exact absurd hb hne
  · exact absurd h' h
  · exact absurd h h'
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.symm.trans hb) hne
  · exact ha ▸ hb ▸ C.adj_ends hloc _
  · exact ha ▸ hb ▸ (C.adj_ends hloc _).symm
  · exact absurd (ha.symm.trans hb) hne

/-- The regions of the ends of an edge meet in its piece alone. -/
theorem inter_region_eq_pieceSet (e : Piece (p w₀) C.surface) :
    C.region hp w₀ (C.minus e) ∩ C.region hp w₀ (C.plus e) = hp.pieceSet w₀ e := by
  refine Subset.antisymm ?_ fun w hw => ⟨C.pieceSet_subset_region hp w₀ (.inl rfl) hw,
    C.pieceSet_subset_region hp w₀ (.inr rfl) hw⟩
  rintro w ⟨⟨h, ha⟩ | ⟨h, ha⟩, ⟨h', hb⟩ | ⟨h', hb⟩⟩
  · exact absurd (ha.symm.trans hb) (C.minus_ne_plus_self hloc e)
  · exact absurd h' h
  · exact absurd h h'
  refine ⟨h, ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.symm.trans hb) (C.minus_ne_plus_self hloc e)
  · exact C.ends_injective hloc ha hb
  · exact absurd ⟨hb, ha⟩ (C.minus_ne_plus hloc _ e)
  · exact absurd (ha.symm.trans hb) (C.minus_ne_plus_self hloc e)

variable [LocallyPathConnectedSpace W]

/-- **One half in each region**: a preconnected set that meets the piece of each edge in a
preconnected set meets each closed region in a preconnected set. -/
theorem isPreconnected_inter_region {U : Set W} (hU : IsPreconnected U)
    (hcut : ∀ e : Piece (p w₀) C.surface, IsPreconnected (U ∩ hp.pieceSet w₀ e))
    (v : Piece (p w₀) C.surfaceᶜ) : IsPreconnected (U ∩ C.region hp w₀ v) := by
  classical
  set T := C.graph (p w₀)
  have hT : T.IsTree := C.isTree_graph hloc
  choose reg hreg using C.exists_mem_region hp w₀
  choose s hsv hs using fun (a : Piece (p w₀) C.surfaceᶜ) (h : a ≠ v) =>
    exists_adj_mem_half hT h
  let Z : Piece (p w₀) C.surfaceᶜ → Set W := fun b => U ∩ C.region hp w₀ v ∩ C.region hp w₀ b
  have hZ : ∀ b, T.Adj v b → IsPreconnected (Z b) := fun b hb => by
    obtain ⟨e, h⟩ : ∃ e, C.minus e = v ∧ C.plus e = b ∨ C.minus e = b ∧ C.plus e = v := by
      rcases (C.graph_adj_iff hloc).1 hb with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      exacts [⟨e, .inl ⟨h1, h2⟩⟩, ⟨e, .inr ⟨h1, h2⟩⟩]
    have : C.region hp w₀ v ∩ C.region hp w₀ b = hp.pieceSet w₀ e := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.inter_region_eq_pieceSet hp w₀ hloc e
      · rw [inter_comm]; exact C.inter_region_eq_pieceSet hp w₀ hloc e
    simp only [Z, inter_assoc, this]
    exact hcut e
  -- adjacent vertices other than `v` lie beyond one neighbour of `v`
  have hsame : ∀ {w a b} (ha : a ≠ v) (hb : b ≠ v), w ∈ C.region hp w₀ a →
      w ∈ C.region hp w₀ b → s a ha = s b hb := fun {w a b} ha hb hwa hwb => by
    by_cases hab : a = b
    · subst hab; rfl
    refine eq_of_mem_half hT (hsv a ha) (hsv b hb) ?_ (hs b hb)
    exact half_step (hs a ha) (C.adj_of_mem_region hp w₀ hloc hwa hwb hab) fun h =>
      (Sym2.eq_iff.1 h).elim (fun h => hb h.2) fun h => ha h.1
  refine isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_clopen.2 fun K hK => ?_)
  let f : W → Prop := fun z =>
    ∃ h : z ∈ U ∩ C.region hp w₀ v, (⟨z, h⟩ : ↥(U ∩ C.region hp w₀ v)) ∈ K
  -- on what lies beyond an edge at `v` the value is that on the piece of the edge
  let val : Piece (p w₀) C.surfaceᶜ → Prop := fun b => ∀ z ∈ Z b, f z
  have hval : ∀ {b}, T.Adj v b → ∀ z ∈ Z b, (val b ↔ f z) := fun {b} hb z hz =>
    ⟨fun h => h z hz, fun hfz y hy => by
      have := isPreconnected_iff_preconnectedSpace.1 (hZ b hb)
      let ι : Z b → ↥(U ∩ C.region hp w₀ v) := fun y => ⟨y.1, y.2.1⟩
      have hcl : IsClopen (ι ⁻¹' K) := hK.preimage (by fun_prop)
      obtain ⟨h, hzK⟩ := hfz
      exact ⟨hy.1, (hcl.eq_univ ⟨⟨z, hz⟩, hzK⟩).ge (mem_univ (⟨y, hy⟩ : Z b))⟩⟩
  let F : U → Prop := fun z =>
    if hz : z.1 ∈ C.region hp w₀ v then f z
    else val (s (reg z) fun h => hz (h ▸ hreg z.1))
  have hF : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    by_cases hw : w.1 ∈ C.region hp w₀ v
    · have hfK : ∀ᶠ z : U in 𝓝 w, z.1 ∈ C.region hp w₀ v → (f z.1 ↔ f w.1) := by
        have hloc' : ∀ᶠ z in 𝓝 (⟨w.1, w.2, hw⟩ : ↥(U ∩ C.region hp w₀ v)),
            z ∈ K ↔ (⟨w.1, w.2, hw⟩ : ↥(U ∩ C.region hp w₀ v)) ∈ K := by
          by_cases hwK : (⟨w.1, w.2, hw⟩ : ↥(U ∩ C.region hp w₀ v)) ∈ K
          · exact (hK.isOpen.eventually_mem hwK).mono fun z hz => iff_of_true hz hwK
          · exact (hK.compl.isOpen.eventually_mem hwK).mono fun z hz => iff_of_false hz hwK
        rw [nhds_subtype, eventually_comap] at hloc' ⊢
        filter_upwards [hloc'] with y hy z hzy hz
        exact ⟨fun ⟨h, hzK⟩ => ⟨⟨w.2, hw⟩, (hy ⟨z.1, h⟩ hzy).1 hzK⟩,
          fun ⟨h, hwK⟩ => ⟨⟨z.2, hz⟩, (hy ⟨z.1, z.2, hz⟩ hzy).2 hwK⟩⟩
      filter_upwards [hfK, continuous_subtype_val.continuousAt.eventually
        (C.eventually_mem_region hp w₀ w)] with z hz hreg'
      refine propext ?_
      by_cases hzv : z.1 ∈ C.region hp w₀ v
      · simp only [F, dif_pos hzv, dif_pos hw]
        exact hz hzv
      · simp only [F, dif_neg hzv, dif_pos hw]
        have ha : reg z.1 ≠ v := fun h => hzv (h ▸ hreg z.1)
        have hwa : w.1 ∈ C.region hp w₀ (reg z.1) := hreg' _ (hreg z.1)
        have hadj := C.adj_of_mem_region hp w₀ hloc hw hwa (Ne.symm ha)
        rw [eq_of_mem_half hT (hsv _ ha) hadj (hs _ ha) (self_mem_half _ _)]
        exact hval hadj w ⟨⟨w.2, hw⟩, hwa⟩
    · filter_upwards [continuous_subtype_val.continuousAt.eventually
        (C.eventually_mem_region hp w₀ w)] with z hreg'
      have hzv : z.1 ∉ C.region hp w₀ v := fun h => hw (hreg' _ h)
      simp only [F, dif_neg hzv, dif_neg hw]
      exact congrArg val (hsame _ _ (hreg' _ (hreg z.1)) (hreg w.1))
  by_contra hcon
  rw [not_or, ← ne_eq, ← nonempty_iff_ne_empty] at hcon
  obtain ⟨⟨⟨x, hx⟩, hxK⟩, hne⟩ := hcon
  obtain ⟨⟨y, hy⟩, hyK⟩ := (ne_univ_iff_exists_notMem K).1 hne
  have := isPreconnected_iff_preconnectedSpace.1 hU
  have h := hF.apply_eq_of_preconnectedSpace ⟨x, hx.1⟩ ⟨y, hy.1⟩
  simp only [F, dif_pos hx.2, dif_pos hy.2] at h
  obtain ⟨_, h'⟩ := h.mp ⟨hx, hxK⟩
  exact hyK h'

end Canon.TwoSidedCut

end
