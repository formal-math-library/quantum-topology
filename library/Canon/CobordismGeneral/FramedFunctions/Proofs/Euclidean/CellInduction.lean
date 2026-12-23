import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Persistence
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.UniformlyRegular
import Mathlib.Data.Finset.Max

/-!
# Processing cells one after another

A cell is a product of an open set of variables, whose frontier the critical points avoid, with an
open set of parameters, together with a convex set around it on which the block of the first `m`
coordinates is uniformly regular, the first `m` levels being in position at its critical points.
The step in one cell puts its critical points in position and changes nothing that the first `m`
coordinates can see at a critical point.  So cells processed by decreasing `m` stay cells for the
families that follow, and a finite induction puts all of them in position.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsCell`: a cell of a family.
* `CobordismGeneral.FramedFunctions.Euclidean.BoxStage`: the step in one cell.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_change_cells`: the induction.
-/

open Set Filter Metric Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n m l : ℕ}

/-- Two jets agree on the arguments in the first `m` coordinates. -/
def AgreesOnFlag (m : ℕ) (z z' : FlagJet n) : Prop :=
  (∀ y ∈ flag n m, ∀ v ∈ flag n m, z'.1 y v = z.1 y v) ∧
    (∀ y ∈ flag n m, z'.2.1 y y y = z.2.1 y y y) ∧ ∀ y ∈ flag n m, z'.2.2 y = z.2.2 y

/-- Position up to a level reads only the arguments in its coordinates. -/
theorem AgreesOnFlag.isInPosition {j : ℕ} (hj : j ≤ m) {z z' : FlagJet n}
    (h : AgreesOnFlag m z z') (hz : IsInPosition z.1 z.2.1 z.2.2 j) :
    IsInPosition z'.1 z'.2.1 z'.2.2 j := by
  intro i hi
  have hsub : flag n (i + 1) ≤ flag n m := flag_mono (by omega)
  have hpiv : ∀ u, IsPivot z'.1 i u → IsPivot z.1 i u := fun u hu ↦
    ⟨hu.1, fun v hv ↦ by
      rw [← h.1 u (hsub hu.1) v (flag_mono (by omega) hv)]
      exact hu.2 v hv⟩
  refine ⟨fun u hu hp hle ↦ ?_, fun u hu hp hk ↦ ?_⟩
  · rw [h.2.2 u (hsub hp.1)]
    exact (hz i hi).1 u hu (hpiv u hp) (by rwa [← h.1 u (hsub hp.1) u (hsub hp.1)])
  · rw [h.2.2 u (hsub hp.1), h.2.1 u (hsub hp.1)]
    exact (hz i hi).2 u hu (hpiv u hp) fun v hv ↦ by
      rw [← h.1 u (hsub hp.1) v (hsub hv)]
      exact hk v hv

/-- A cell of a family for the block of the first `m` coordinates. -/
structure IsCell (f : Point n l → ℝ) (ω : Label n l) (U : Set (Point n l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))) (m : ℕ) (A C : Set (Fin n → ℝ))
    (B L : Set (stdSimplex ℝ (Fin (l + 1)))) : Prop where
  /-- The set of variables is open. -/
  isOpen_vars : IsOpen A
  /-- Its closure is compact. -/
  isCompact_closure_vars : IsCompact (closure A)
  /-- The set around it is open. -/
  isOpen_hull : IsOpen C
  /-- The set around it is convex. -/
  convex_hull : Convex ℝ C
  /-- The set around it has compact closure. -/
  isCompact_closure_hull : IsCompact (closure C)
  /-- It contains the closure of the cell. -/
  closure_subset_hull : closure A ⊆ C
  /-- The set of parameters is open. -/
  isOpen_params : IsOpen B
  /-- The parameters to be handled form a compact set. -/
  isCompact_core : IsCompact L
  /-- They lie in the parameters of the cell. -/
  core_subset : L ⊆ B
  /-- The parameters of the cell lie well inside the given ones. -/
  closure_subset_params : closure B ⊆ O
  /-- The set around the cell lies in the domain. -/
  subset_domain : closure C ×ˢ closure B ⊆ U
  /-- The block is uniformly regular there. -/
  regular : IsUniformlyRegular f m (closure C ×ˢ closure B)
  /-- The critical points avoid the frontier. -/
  disjoint_frontier : Disjoint (criticalOn f U) (frontier A ×ˢ closure B)
  /-- The first `m` levels are in position at the critical points of the cell. -/
  positioned : ∀ q ∈ criticalOn f U, q ∈ closure A ×ˢ closure B → IsPositionedAt f ω m q

/-- **The step in one cell.** A small change supported in the cell puts its critical points over
the handled parameters in position and keeps those of a closed set; at every critical point it
changes nothing that the first `m` coordinates can see, and nowhere much of their block. -/
def BoxStage (n m : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Point n l → ℝ) (ω : Label n l) (U : Set (Point n l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))), IsSetting f ω U O →
    ∀ (A C : Set (Fin n → ℝ)) (B L : Set (stdSimplex ℝ (Fin (l + 1)))), IsCell f ω U O m A C B L →
    ∀ T : Set (Point n l), IsClosed T →
    (∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω n q) → ∀ ε > 0,
    ∃ (h : Point n l → ℝ) (dω : Label n l), IsSmallChange (A ×ˢ univ) B h dω ε ∧
      (∀ q, ∀ y ∈ flag n m, ∀ v ∈ flag n m,
        |fibreDeriv (fibreDeriv h) q y v| ≤ ε * ‖y‖ * ‖v‖) ∧
      (∀ q ∈ criticalOn (f + h) U, AgreesOnFlag m (jetAt f ω q) (jetAt (f + h) (ω + dω) q)) ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T ∨ q ∈ A ×ˢ L → IsPositionedAt (f + h) (ω + dω) n q

variable {f : Point n l → ℝ} {ω : Label n l} {U : Set (Point n l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

set_option maxSynthPendingDepth 3 in
/-- An open condition on the jets holds on an open part of the domain. -/
theorem isOpen_setOf_isPositionedAt (hs : IsSetting f ω U O) (m : ℕ) :
    IsOpen {q | q ∈ U ∧ IsPositionedAt f ω m q} :=
  hs.continuousOn_jetAt.isOpen_inter_preimage hs.isOpen (isOpen_setOf_isInPosition m)

/-- The frontier of a cell keeps off the critical points and, at those in the cell, position of
its levels holds near the old ones, for changes with small derivative and block. -/
theorem IsCell.eventually_persist {A C : Set (Fin n → ℝ)}
    {B L : Set (stdSimplex ℝ (Fin (l + 1)))} (hs : IsSetting f ω U O)
    (hc : IsCell f ω U O m A C B L) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (h : Point n l → ℝ) (dω : Label n l),
      IsSmallChange U O h dω η →
      (∀ q, ∀ y ∈ flag n m, ∀ v ∈ flag n m,
        |fibreDeriv (fibreDeriv h) q y v| ≤ η * ‖y‖ * ‖v‖) →
      (∀ q ∈ criticalOn (f + h) U, AgreesOnFlag m (jetAt f ω q) (jetAt (f + h) (ω + dω) q)) →
      IsCell (f + h) (ω + dω) U O m A C B L := by
  have hsub : closure A ×ˢ closure B ⊆ U :=
    (Set.prod_mono (hc.closure_subset_hull.trans subset_closure) subset_rfl).trans hc.subset_domain
  have hcl : IsCompact (closure B) := isClosed_closure.isCompact
  have hX₁ : IsCompact (frontier A ×ˢ closure B) :=
    (hc.isCompact_closure_vars.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      hcl
  have hX₁U : frontier A ×ˢ closure B ⊆ U :=
    (Set.prod_mono frontier_subset_closure subset_rfl).trans hsub
  have hX₂ : IsCompact (closure A ×ˢ closure B \ {q | q ∈ U ∧ IsPositionedAt f ω m q}) :=
    (hc.isCompact_closure_vars.prod hcl).diff (isOpen_setOf_isPositionedAt hs m)
  obtain ⟨δ, hδ, hstab⟩ := hc.regular.exists_stable hs.isOpen hs.smooth
    (hc.isCompact_closure_hull.prod hcl) hc.subset_domain
  obtain ⟨ε₁, hε₁, h₁⟩ := hs.exists_disjoint_criticalOn hX₁ hX₁U hc.disjoint_frontier
  obtain ⟨ε₂, hε₂, h₂⟩ := hs.exists_disjoint_criticalOn hX₂ (sdiff_subset.trans hsub)
    (disjoint_left.2 fun q hq hq' ↦ hq'.2 ⟨hq.1, hc.positioned q hq hq'.1⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₁),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₂),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with η hη₁ hη₂ hηδ h dω hch hblock hagree
  exact { hc with
    regular := hstab h (hch.smooth.mono (subset_univ _)) fun q _ y hy v hv ↦
      (hblock q y hy v hv).trans <| by
        have : η ≤ δ := le_of_lt hηδ
        gcongr
    disjoint_frontier := h₁ U O h dω (hch.mono inter_subset_left subset_rfl (le_of_lt hη₁))
    positioned := fun q hq hq' ↦ (hagree q hq).isInPosition le_rfl <| by
      by_contra hpos
      exact disjoint_left.1 (h₂ U O h dω (hch.mono inter_subset_left subset_rfl (le_of_lt hη₂)))
        hq ⟨hq', fun h' ↦ hpos h'.2⟩ }

/-- **Cells are put in position one after another**, by decreasing block. -/
theorem exists_change_cells {ι : Type*} (m : ι → ℕ) (A C : ι → Set (Fin n → ℝ))
    (B L : ι → Set (stdSimplex ℝ (Fin (l + 1)))) (s : Finset ι)
    (hbox : ∀ i ∈ s, BoxStage n (m i)) (hs : IsSetting f ω U O)
    (hcells : ∀ i ∈ s, IsCell f ω U O (m i) (A i) (C i) (B i) (L i)) {T : Set (Point n l)}
    (hT : IsClosed T) (hpos : ∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω n q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (h : Point n l → ℝ) (dω : Label n l), IsSmallChange U O h dω ε ∧
      ∀ q ∈ criticalOn (f + h) U, (q ∈ T ∨ ∃ i ∈ s, q ∈ A i ×ˢ L i) →
        IsPositionedAt (f + h) (ω + dω) n q := by
  classical
  induction s using Finset.induction_on_max_value m generalizing f ω T ε with
  | empty =>
    refine ⟨0, 0, IsSmallChange.zero hε.le, fun q hq hqT ↦ ?_⟩
    rw [add_zero] at hq ⊢
    rw [add_zero]
    exact hpos q hq (hqT.resolve_right (by simp))
  | @insert a s ha hmax ih =>
    have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i ∈ insert a s, ∀ (h : Point n l → ℝ) (dω : Label n l),
        IsSmallChange U O h dω η →
        (∀ q, ∀ y ∈ flag n (m i), ∀ v ∈ flag n (m i),
          |fibreDeriv (fibreDeriv h) q y v| ≤ η * ‖y‖ * ‖v‖) →
        (∀ q ∈ criticalOn (f + h) U,
          AgreesOnFlag (m i) (jetAt f ω q) (jetAt (f + h) (ω + dω) q)) →
        IsCell (f + h) (ω + dω) U O (m i) (A i) (C i) (B i) (L i) :=
      ((insert a s).eventually_all).2 fun i hi ↦ (hcells i hi).eventually_persist hs
    obtain ⟨η, hkeep, hηε, hη⟩ := (hall.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (half_pos hε))).and eventually_mem_nhdsWithin)).exists
    have hca := hcells a (Finset.mem_insert_self a s)
    obtain ⟨h, dω, hch, hblock, hagree, hdone⟩ :=
      hbox a (Finset.mem_insert_self a s) l f ω U O hs (A a) (C a) (B a) (L a) hca T hT hpos η hη
    have hchη : IsSmallChange U O h dω η := hch.mono
      (fun q hq ↦ hca.subset_domain
        ⟨subset_closure (hca.closure_subset_hull (subset_closure hq.1.1)), subset_closure hq.2⟩)
      (subset_closure.trans hca.closure_subset_params) le_rfl
    have hch' : IsSmallChange U O h dω (ε / 2) := hchη.mono inter_subset_left subset_rfl hηε
    have hle : ∀ i ∈ insert a s, m i ≤ m a := fun i hi ↦
      (Finset.mem_insert.1 hi).elim (fun e ↦ e ▸ le_rfl) (hmax i)
    have hnew : ∀ i ∈ insert a s,
        IsCell (f + h) (ω + dω) U O (m i) (A i) (C i) (B i) (L i) := fun i hi ↦
      hkeep i hi h dω hchη
        (fun q y hy v hv ↦ hblock q y (flag_mono (hle i hi) hy) v (flag_mono (hle i hi) hv))
        fun q hq ↦ ⟨fun y hy v hv ↦
          (hagree q hq).1 y (flag_mono (hle i hi) hy) v (flag_mono (hle i hi) hv),
          fun y hy ↦ (hagree q hq).2.1 y (flag_mono (hle i hi) hy),
          fun y hy ↦ (hagree q hq).2.2 y (flag_mono (hle i hi) hy)⟩
    obtain ⟨h', dω', hch'', hdone'⟩ := ih (fun i hi ↦ hbox i (Finset.mem_insert_of_mem hi))
      (hs.change hch') (fun i hi ↦ hnew i (Finset.mem_insert_of_mem hi))
      (T := T ∪ closure (A a) ×ˢ L a)
      (hT.union (isClosed_closure.prod hca.isCompact_core.isClosed))
      (fun q hq hqT ↦ hdone q hq (hqT.imp_right fun hqA ↦ ⟨by
        by_contra hn
        refine (hnew a (Finset.mem_insert_self a s)).disjoint_frontier.le_bot
          ⟨hq, ⟨hqA.1, ?_⟩, subset_closure (hca.core_subset hqA.2)⟩
        rwa [hca.isOpen_vars.interior_eq], hqA.2⟩))
      (half_pos hε)
    refine ⟨h + h', dω + dω', (hch'.trans hch'').mono inter_subset_left subset_rfl
      (add_halves ε).le, fun q hq hqT ↦ ?_⟩
    rw [← add_assoc] at hq ⊢
    rw [← add_assoc]
    refine hdone' q hq ?_
    rcases hqT with hqT | ⟨i, hi, hqi⟩
    · exact .inl (.inl hqT)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [.inl (.inr ⟨subset_closure hqi.1, hqi.2⟩), .inr ⟨i, hi, hqi⟩]

end CobordismGeneral.FramedFunctions.Euclidean
