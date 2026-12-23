import Canon.Lemmas.DecompositionSpace.BingWhitehead.Shrink
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bing–Whitehead decompositions at a closed set of levels

Let a tower of tori in `X` exhaust and let `C` be a closed set in a compact space of levels `L`.
The decomposition of `X × L` whose nondegenerate elements are those of the tower at the levels in
`C` shrinks: the homeomorphisms that shrink the tower come with isotopies from the identity,
which are run up to time one on `C` and stopped away from it.
-/

open Set Function Metric Topology DecompositionSpace
open scoped unitInterval

namespace BingWhitehead

attribute [local instance] Tower.finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {X : Type*} [MetricSpace X] [CompactSpace X] {L : Type*} [MetricSpace L] [CompactSpace L]
  {Y : Type*} [MetricSpace Y] [CompactSpace Y]

/-- A surjection of `X × L` which identifies exactly the points of a level in `C` staying in one
torus at every stage of an exhausting tower is approximated by homeomorphisms, which agree with
it off the interiors of the first stage. -/
theorem exists_homeomorph_near_levels (T : Tower E) (hT : T.Exhausts)
    {e : T.Index 0 → C(SolidTorus E, X)} (he : Tower.IsEmbeddedFamily e) {C : Set L}
    (hC : IsClosed C) {f : X × L → Y} (hf : Continuous f) (hs : Surjective f)
    (hfib : ∀ n p q, f p = f q → p = q ∨ (p.2 = q.2 ∧ p.2 ∈ C ∧
      ∃ j, p.1 ∈ range (T.torus e n j) ∧ q.1 ∈ range (T.torus e n j)))
    (hcollapse : ∀ x y, ∀ r ∈ C,
      (∀ n, ∃ j, x ∈ range (T.torus e n j) ∧ y ∈ range (T.torus e n j)) → f (x, r) = f (y, r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X × L ≃ₜ Y, (∀ p, dist (f p) (g p) < ε) ∧
      EqOn g f ((⋃ i, e i '' torusInterior E)ᶜ ×ˢ univ) := by
  refine ShrinkingCriterion.exists_homeomorph_near_eqOn hf hs (fun δ hδ => ?_) hε
  -- deep tori at levels near `C` have small images
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ r ∈ cthickening (1 / (n + 1 : ℝ)) C, ∀ j,
      ∀ x ∈ range (T.torus e n j), ∀ y ∈ range (T.torus e n j),
        dist (f (x, r)) (f (y, r)) < δ := by
    by_contra hne
    simp only [not_exists, not_forall, not_lt] at hne
    let K : ℕ → Set ((X × X) × L) := fun n =>
      {p | δ ≤ dist (f (p.1.1, p.2)) (f (p.1.2, p.2))} ∩
        (⋃ j, range (T.torus e n j) ×ˢ range (T.torus e n j)) ×ˢ cthickening (1 / (n + 1 : ℝ)) C
    have hcl : IsClosed {p : (X × X) × L | δ ≤ dist (f (p.1.1, p.2)) (f (p.1.2, p.2))} :=
      isClosed_le continuous_const
        ((hf.comp (continuous_fst.fst.prodMk continuous_snd)).dist
          (hf.comp (continuous_fst.snd.prodMk continuous_snd)))
    have hKc : ∀ n, IsClosed (K n) := fun n => hcl.inter (IsClosed.prod
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (T.torus e n j).continuous).isClosed.prod
          (isCompact_range (T.torus e n j).continuous).isClosed) isClosed_cthickening)
    have hanti : ∀ n, K (n + 1) ⊆ K n := by
      rintro n ⟨p, r⟩ ⟨hp, hp', hr⟩
      obtain ⟨j, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_iUnion.1 hp'
      refine ⟨hp, mem_iUnion.2 ⟨T.parent n j, ⟨T.map n j a, ha⟩, ⟨T.map n j b, hb⟩⟩, ?_⟩
      refine cthickening_mono ?_ _ hr
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hne' : ∀ n, (K n).Nonempty := fun n => by
      obtain ⟨r, hr, j, x, hx, y, hy, hxy⟩ := hne n
      exact ⟨((x, y), r), hxy, mem_iUnion.2 ⟨j, hx, hy⟩, hr⟩
    obtain ⟨⟨⟨x, y⟩, r⟩, hp⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti hne'
        (hKc 0).isCompact hKc
    rw [mem_iInter] at hp
    have hr : r ∈ C := by
      rw [← hC.closure_eq, closure_eq_iInter_cthickening, mem_iInter₂]
      intro s hs
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs
      exact cthickening_mono hm.le _ (hp m).2.2
    have h1 : δ ≤ dist (f (x, r)) (f (y, r)) := (hp 0).1
    rw [hcollapse x y r hr fun n => mem_iUnion.1 (hp n).2.1, dist_self] at h1
    linarith
  obtain ⟨G, N, hsmall, hG⟩ := exists_isotopy_small (half_pos hδ) n T e he hT
  -- the time to which the isotopy is run at each level
  obtain ⟨μ, hμ0, hμ1, hμI⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_thickening (δ := 1 / (n + 1 : ℝ)) (E := C)).isClosed_compl hC
    (disjoint_left.2 fun r h h' => h (self_subset_thickening (by positivity) C h'))
  let τ : L → I := fun r => ⟨μ r, hμI r⟩
  have hτ : Continuous τ := μ.continuous.subtype_mk _
  have hτ0 : ∀ r ∉ thickening (1 / (n + 1 : ℝ)) C, τ r = 0 := fun r hr => Subtype.ext (hμ0 hr)
  have hτ1 : ∀ r ∈ C, τ r = 1 := fun r hr => Subtype.ext (hμ1 hr)
  let H : X × L ≃ₜ X × L :=
    { toFun := fun p => ((G.slice (τ p.2)) p.1, p.2)
      invFun := fun p => ((G.slice (τ p.2)).symm p.1, p.2)
      left_inv := fun p => Prod.ext ((G.slice (τ p.2)).symm_apply_apply p.1) rfl
      right_inv := fun p => Prod.ext ((G.slice (τ p.2)).apply_symm_apply p.1) rfl
      continuous_toFun :=
        (G.track.continuous.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).snd.prodMk
          continuous_snd
      continuous_invFun :=
        (G.track.symm.continuous.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).snd.prodMk
          continuous_snd }
  refine ⟨H, fun p => ?_, fun y => ?_, ?_⟩
  · obtain ⟨x, r⟩ := p
    show dist (f (G.slice (τ r) x, r)) (f (x, r)) < δ
    by_cases hr : r ∈ thickening (1 / (n + 1 : ℝ)) C
    · rcases hG (τ r) x with h | ⟨j, hj, hj'⟩
      · rw [h, dist_self]
        exact hδ
      · exact hn r (thickening_subset_cthickening _ _ hr) j _ hj' _ hj
    · rw [hτ0 r hr, G.slice_zero, dist_self]
      exact hδ
  · refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hδ).le ?_) (half_lt_self hδ)
    rintro _ ⟨⟨a, r⟩, ha, rfl⟩ _ ⟨⟨b, r'⟩, hb, rfl⟩
    rcases hfib N (a, r) (b, r') ((ha : f _ = y).trans (hb : f _ = y).symm) with
      h | ⟨rfl, hrC, j, hja, hjb⟩
    · rw [h, dist_self]
      exact (half_pos hδ).le
    · show dist (G.slice (τ r) a, r) (G.slice (τ r) b, r) ≤ δ / 2
      rw [hτ1 r hrC, dist_prod_same_right]
      exact (dist_le_diam_of_mem ((isCompact_range (T.torus e N j).continuous).image
        (G.slice 1).continuous).isBounded ⟨a, hja, rfl⟩ ⟨b, hjb, rfl⟩).trans (hsmall j).le
  · rintro ⟨x, r⟩ ⟨hx, -⟩
    exact Prod.ext (G.slice_of_notMem (τ r) hx) rfl

end BingWhitehead
