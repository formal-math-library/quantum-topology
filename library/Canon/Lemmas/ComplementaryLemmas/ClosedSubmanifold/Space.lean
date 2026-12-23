import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.PullBack
import Mathlib.Geometry.Diffeology.Basic

/-!
# The diffeological space of closed submanifolds

For subsets `X` and `Y` of `ℝ^B`, this file makes the set of the smooth submanifolds of `ℝ^B` of
dimension `d` that are contained in `X` and closed in `Y` a diffeological space.  A map `p` from
`ℝ^k` is a plot if the set of the points `(s, x)` with `x ∈ p s` is closed in `ℝ^k × Y` and is a
smooth family of submanifolds.  Taking preimages under a smooth family of open embeddings of `ℝ^B`
is smooth.
-/

open CoordinateSpace Set Filter Diffeology
open scoped ContDiff Topology

namespace ComplementaryLemmas.ClosedSubmanifold

variable {B : Type*} {X Y : Set (B → ℝ)} {d : ℕ} {P : Type*}

/-- The smooth submanifolds of `ℝ^B` of dimension `d` that are contained in `X` and closed in
`Y`. -/
def Space (X Y : Set (B → ℝ)) (d : ℕ) : Type _ :=
  {W : Set (B → ℝ) // IsSmoothManifold W d ∧ W ⊆ X ∧ ∃ C, IsClosed C ∧ W = C ∩ Y}

/-- The total space of a family of submanifolds: the points `(s, x)` with `x ∈ p s`. -/
def total (p : P → Space X Y d) : Set (P × (B → ℝ)) := {z | z.2 ∈ (p z.1).1}

/-- The maps from an open subset `u` of a Euclidean space that are smooth families of
submanifolds of dimension `d` contained in `X` and closed in `Y`. -/
def plotsOn (X Y : Set (B → ℝ)) (d : ℕ) : DiffeologicalSpace.CorePlotsOn (Space X Y d) where
  isPlotOn {_ u} _ p := ∀ s ∈ u, (∀ x ∈ Y, (s, x) ∈ closure (total p) → (s, x) ∈ total p) ∧
    ∀ x, (s, x) ∈ total p → IsFamilyAt d (total p) (s, x)
  isPlotOn_congr {k u} hu p q h := by
    have key : ∀ p q : EuclideanSpace ℝ (Fin k) → Space X Y d, EqOn p q u →
        (∀ s ∈ u, (∀ x ∈ Y, (s, x) ∈ closure (total p) → (s, x) ∈ total p) ∧
          ∀ x, (s, x) ∈ total p → IsFamilyAt d (total p) (s, x)) →
        ∀ s ∈ u, (∀ x ∈ Y, (s, x) ∈ closure (total q) → (s, x) ∈ total q) ∧
          ∀ x, (s, x) ∈ total q → IsFamilyAt d (total q) (s, x) := by
      intro p q h hp s hs
      have hev : ∀ x, ∀ᶠ z in 𝓝 (s, x), z ∈ total p ↔ z ∈ total q := fun x =>
        (continuous_fst.continuousAt.eventually_mem (hu.mem_nhds hs)).mono fun z hz => by
          show z.2 ∈ (p z.1).1 ↔ z.2 ∈ (q z.1).1
          rw [h hz]
      refine ⟨fun x hx hq => (hev x).self_of_nhds.1 ((hp s hs).1 x hx ?_), fun x hx =>
        ((hp s hs).2 x ((hev x).self_of_nhds.2 hx)).congr (hev x)⟩
      rw [mem_closure_iff_frequently] at hq ⊢
      exact (hq.and_eventually (hev x)).mono fun z hz => hz.2.2 hz.1
    exact ⟨key p q h, key q p h.symm⟩
  isPlot_const {k} W := fun s _ => by
    refine ⟨fun x hx h => ?_, fun x hx => isFamilyAt_const W.2.1 s hx⟩
    obtain ⟨C, hC, hW⟩ := W.2.2.2
    have hsub : total (fun _ : EuclideanSpace ℝ (Fin k) => W) ⊆ Prod.snd ⁻¹' C := fun z hz =>
      (hW.subset hz).1
    exact hW.superset ⟨closure_minimal hsub (hC.preimage continuous_snd) h, hx⟩
  isPlotOn_reparam {_ _ u v} _ hv p f h hp hf := fun s hs => by
    refine ⟨fun x hx h' => (hp (f s) (h hs)).1 x hx ?_, fun x hx =>
      ((hp (f s) (h hs)).2 x hx).comp hv hs hf⟩
    have hc : ContinuousAt (fun z : _ × (B → ℝ) => (f z.1, z.2)) (s, x) :=
      ((hf.continuousOn.continuousAt (hv.mem_nhds hs)).comp continuousAt_fst).prodMk
        continuousAt_snd
    rw [mem_closure_iff_frequently] at h' ⊢
    exact hc.tendsto.frequently h'
  locality _ p h := fun s hs => by
    obtain ⟨v, hv, hsv, hp⟩ := h s hs
    exact hp s hsv

instance : DiffeologicalSpace (Space X Y d) := .ofCorePlotsOn (plotsOn X Y d)

/-- A family of submanifolds of `ℝ^B` contained in `X` and closed in `Y` is a plot if and only if
its total space is closed in `ℝ^k × Y` and is a smooth family near each of its points. -/
theorem isPlot_iff {k : ℕ} {p : EuclideanSpace ℝ (Fin k) → Space X Y d} :
    IsPlot p ↔ (∃ C, IsClosed C ∧ total p = C ∩ univ ×ˢ Y) ∧
      ∀ z ∈ total p, IsFamilyAt d (total p) z := by
  have hY : ∀ z ∈ total p, z.2 ∈ Y := fun z hz => by
    obtain ⟨C, -, hW⟩ := (p z.1).2.2.2
    exact (hW.subset hz).2
  constructor
  · intro h
    refine ⟨⟨closure (total p), isClosed_closure, Subset.antisymm (fun z hz =>
      ⟨subset_closure hz, trivial, hY z hz⟩) fun z hz => (h z.1 trivial).1 z.2 hz.2.2 hz.1⟩,
      fun z hz => (h z.1 trivial).2 z.2 hz⟩
  · rintro ⟨⟨C, hC, hT⟩, h⟩ s -
    refine ⟨fun x hx hcl => ?_, fun x hx => h _ hx⟩
    rw [hT]
    exact ⟨closure_minimal (hT.trans_subset inter_subset_left) hC hcl, trivial, hx⟩

section PullBack

variable [Fintype B] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family of open embeddings of `ℝ^B`, reparametrized by a smooth map. -/
def OpenEmbeddingFamily.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (c : OpenEmbeddingFamily P B) {r : P' → P} (hr : ContDiff ℝ ∞ r) :
    OpenEmbeddingFamily P' B where
  toFun z := c.toFun (r z.1, z.2)
  inv z := c.inv (r z.1, z.2)
  range := (fun z => (r z.1, z.2)) ⁻¹' c.range
  contDiff := c.contDiff.comp ((hr.comp contDiff_fst).prodMk contDiff_snd)
  isOpen_range := c.isOpen_range.preimage
    ((hr.continuous.comp continuous_fst).prodMk continuous_snd)
  mem_range z := c.mem_range (r z.1, z.2)
  contDiffOn_inv := c.contDiffOn_inv.comp
    ((hr.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hz => hz
  left_inv z := c.left_inv (r z.1, z.2)
  right_inv z hz := c.right_inv (r z.1, z.2) hz

/-- The preimage of a submanifold under an open embedding of a smooth family. -/
def pullBack (c : OpenEmbeddingFamily P B) (hX : ∀ z, c.toFun z ∈ X → z.2 ∈ X)
    (hY : ∀ z, c.toFun z ∈ Y ↔ z.2 ∈ Y) (s : P) (W : Space X Y d) : Space X Y d :=
  ⟨{x | c.toFun (s, x) ∈ W.1},
    isSmoothManifold_fibre (T := {z : P × (B → ℝ) | c.toFun z ∈ W.1}) fun x hx =>
      (isFamilyAt_const (P := P) W.2.1 s hx).preimage c (z := (s, x)),
    fun x hx => hX (s, x) (W.2.2.1 hx), by
      obtain ⟨C, hC, hW⟩ := W.2.2.2
      have hc : Continuous fun x : B → ℝ => c.toFun (s, x) := by
        have := c.contDiff.continuous
        fun_prop
      refine ⟨_, hC.preimage hc, ?_⟩
      ext x
      show c.toFun (s, x) ∈ W.1 ↔ _
      rw [hW]
      exact and_congr_right' (hY (s, x))⟩

/-- Taking preimages under a smooth family of open embeddings of `ℝ^B` is smooth: it maps a plot of
submanifolds and a smooth family of parameters to a plot. -/
theorem isPlot_pullBack (c : OpenEmbeddingFamily P B) (hX : ∀ z, c.toFun z ∈ X → z.2 ∈ X)
    (hY : ∀ z, c.toFun z ∈ Y ↔ z.2 ∈ Y) {k : ℕ} {r : EuclideanSpace ℝ (Fin k) → P}
    (hr : ContDiff ℝ ∞ r) {p : EuclideanSpace ℝ (Fin k) → Space X Y d} (hp : IsPlot p) :
    IsPlot fun s => pullBack c hX hY (r s) (p s) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin k) × (B → ℝ) =>
      (z.1, (c.comp hr).toFun z) := continuous_fst.prodMk (c.comp hr).contDiff.continuous
  exact fun s hs => ⟨fun x hx h => (hp s hs).1 (c.toFun (r s, x)) ((hY (r s, x)).2 hx)
    (hc.closure_preimage_subset (total p) h), fun x hx =>
      ((hp s hs).2 (c.toFun (r s, x)) hx).preimage (c.comp hr) (z := (s, x))⟩

end PullBack

end ComplementaryLemmas.ClosedSubmanifold
