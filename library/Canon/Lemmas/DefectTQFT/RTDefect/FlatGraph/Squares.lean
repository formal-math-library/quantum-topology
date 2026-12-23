/-
Smooth functions on disjoint squares of a surface.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic
import Canon.RibbonGraph.Boundary
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Disjoint squares on a surface

Disjoint embedded squares of a surface have disjoint neighbourhoods, and smooth functions near them
extend to the surface.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_extension`
-/

open Set Filter Topology Module Function
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect.FlatGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] {N : Type*} [Finite N] {κ : N → ℝ × ℝ → M}

/-- The unit square is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

/-- Disjoint squares on a surface extend to disjoint larger squares. -/
theorem exists_larger_squares (hκ : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n))
    (hinj : ∀ n n', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ n q = κ n' q' → n = n' ∧ q = q')
    (hbij : ∀ n, ∀ q ∈ unitSquare, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (κ n) q)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ unitSquare ⊆ U ∧
      (∀ n n', ∀ q ∈ U, ∀ q' ∈ U, κ n q = κ n' q' → n = n' ∧ q = q') ∧
      ∀ n, ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n) q := by
  let _ : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  have hloc : ∀ n, ∀ q ∈ unitSquare, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n) q :=
    fun n q hq => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (hκ n).contMDiffAt)
      (hbij n q hq)
  obtain ⟨t, ht, hti⟩ := InjOn.exists_mem_nhdsSet (f := fun p : N × (ℝ × ℝ) => κ p.1 p.2)
    (s := univ ×ˢ unitSquare) (fun p hp p' hp' h => by
      obtain ⟨h1, h2⟩ := hinj _ _ _ hp.2 _ hp'.2 h
      exact Prod.ext h1 h2) (isCompact_univ.prod isCompact_unitSquare)
    (fun p _ => (continuous_prod_of_discrete_left.2 fun n => (hκ n).continuous).continuousAt)
    fun p hp => by
      obtain ⟨Φ, hΦ, he⟩ := hloc p.1 p.2 hp.2
      refine ⟨{p.1} ×ˢ Φ.source, prod_mem_nhds (mem_nhds_discrete.2 rfl)
        (Φ.open_source.mem_nhds hΦ), ?_⟩
      rintro ⟨_, a⟩ ⟨rfl, ha⟩ ⟨_, b⟩ ⟨h1, hb⟩ h
      obtain rfl : _ = p.1 := h1
      exact Prod.ext rfl (Φ.injOn ha hb ((he ha).symm.trans (h.trans (he hb))))
  have hopen : ∀ n, IsOpen {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n) q} := fun n =>
    isOpen_iff_mem_nhds.2 fun q ⟨Φ, hΦ, he⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hΦ) fun q' hq' => ⟨Φ, hq', he⟩
  refine ⟨⋂ n, {q | (n, q) ∈ interior t} ∩ {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n) q},
    isOpen_iInter_of_finite fun n => (isOpen_interior.preimage (by fun_prop)).inter (hopen n),
    fun q hq => mem_iInter.2 fun n => ⟨subset_interior_iff_mem_nhdsSet.2 ht ⟨mem_univ _, hq⟩,
      hloc n q hq⟩, fun n n' q hq q' hq' h => ?_, fun n q hq => (mem_iInter.1 hq n).2⟩
  have := hti (interior_subset (mem_iInter.1 hq n).1) (interior_subset (mem_iInter.1 hq' n').1) h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Smooth functions on disjoint squares of a surface extend to the surface. -/
theorem exists_extension [CompactSpace M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hκ : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (κ n))
    (hinj : ∀ n n', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ n q = κ n' q' → n = n' ∧ q = q')
    (hbij : ∀ n, ∀ q ∈ unitSquare, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (κ n) q))
    {g : N → ℝ × ℝ → V} (hg : ∀ n, ContDiff ℝ ∞ (g n)) :
    ∃ f : M → V, ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ f ∧
      ∀ n, ∀ᶠ q in 𝓝ˢ unitSquare, f (κ n q) = g n q := by
  obtain ⟨U, hU, hsub, hUi, hUd⟩ := exists_larger_squares hκ hinj hbij
  obtain ⟨Q, hQ, hQ1, hQU⟩ := exists_compact_between isCompact_unitSquare hU hsub
  have hinjU : ∀ n, InjOn (κ n) U := fun n q hq q' hq' h => (hUi n n q hq q' hq' h).2
  have hV : ∀ n, IsOpen (κ n '' U) := fun n =>
    Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hU (hUd n)
  have hclosed : ∀ n, IsClosed (κ n '' Q) := fun n => (hQ.image (hκ n).continuous).isClosed
  let u : N → M → ℝ × ℝ := fun n => invFunOn (κ n) U
  have hu : ∀ n, ∀ q ∈ U, u n (κ n q) = q := fun n q hq => (hinjU n).leftInvOn_invFunOn hq
  have hus : ∀ n, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (u n) (κ n '' U) := by
    rintro n _ ⟨q, hq, rfl⟩
    exact (Skein.contMDiffAt_invFunOn hU (hinjU n) hq (hUd n q hq)).contMDiffWithinAt
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 2) (n := ⊤)
    (t := fun x : M => {y : V | ∀ n, ∀ q ∈ Q, κ n q = x → y = g n q}) (fun x => by
      have : {y : V | ∀ n, ∀ q ∈ Q, κ n q = x → y = g n q} =
          ⋂ n, ⋂ q ∈ Q, ⋂ _ : κ n q = x, {g n q} := by ext; simp
      rw [this]
      exact convex_iInter fun n => convex_iInter₂ fun q _ => convex_iInter fun _ =>
        convex_singleton _) fun x => by
    by_cases hx : ∃ n, x ∈ κ n '' Q
    · obtain ⟨n, hn⟩ := hx
      refine ⟨κ n '' U, (hV n).mem_nhds (image_mono hQU hn), fun y => g n (u n y),
        (hg n).contMDiff.comp_contMDiffOn (hus n), ?_⟩
      rintro _ ⟨q, hq, rfl⟩ n' q' hq' h
      obtain ⟨rfl, rfl⟩ := hUi n' n q' (hQU hq') q hq h
      exact congrArg _ (hu _ _ hq)
    · refine ⟨(⋃ n, κ n '' Q)ᶜ, (isClosed_iUnion_of_finite hclosed).isOpen_compl.mem_nhds
        fun h => hx (mem_iUnion.1 h), 0, contMDiffOn_const, fun y hy n q hq h => ?_⟩
      exact (hy (mem_iUnion.2 ⟨n, q, hq, h⟩)).elim
  exact ⟨f, f.contMDiff, fun n => mem_of_superset (isOpen_interior.mem_nhdsSet.2 hQ1)
    fun q hq => hf _ n q (interior_subset hq) rfl⟩

end FieldTheoryResults.RTDefect.FlatGraph
