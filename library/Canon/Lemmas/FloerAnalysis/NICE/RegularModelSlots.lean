/-
Local slots of the tuples of a model disc.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelChart
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.ProductCoordinates
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Local slots of the tuples of a model disc

Near a tuple of distinct points, made of points `C.param (r k)` for `k ∈ I` and of points `c k`
otherwise, the tuples are given by smooth slots.  On the tuples that consist of points of the
closed chart and of the constants `c k` the slots outside `I` are the constants and the others
lie in the chart.

## Main results

* `FloerAnalysis.NICE.exists_isSlotSection`: the slots.
* `FloerAnalysis.NICE.IsSlotSection.apply_eq`: the slots of such tuples.
-/

open Set Metric Filter Topology SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

open Classical in
/-- The points of a tuple, those of the indices in a set first. -/
theorem points_mk_split (p : Fin d → S) (I : Finset (Fin d)) :
    points (mk p) = I.val.map p + Iᶜ.val.map p := by
  rw [← Multiset.map_add, points_mk, ← Fin.univ_val_map]
  congr 1
  rw [← Finset.union_compl I, ← Finset.disjUnion_eq_union I Iᶜ disjoint_compl_right]
  rfl

variable [ChartedSpace ℂ S]

/-- Bookkeeping for this folder: smooth slots `σ` of the tuples in a neighbourhood `Ω` of the
image of `p₀`, avoiding the constants of the other indices and, off `I`, the closed chart. -/
structure IsSlotSection [RiemannSurface S] [Nonempty S] (C : DiscChart S) (I : Finset (Fin d))
    (c p₀ : Fin d → S) (Ω : Set (SymmetricProductSpace S d))
    (σ : SymmetricProductSpace S d → Fin d → S) : Prop where
  isOpen : IsOpen Ω
  mem : mk p₀ ∈ Ω
  apply_mk : σ (mk p₀) = p₀
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun X => σ X k) Ω
  mk_apply : ∀ X ∈ Ω, mk (σ X) = X
  injective : ∀ X ∈ Ω, Function.Injective (σ X)
  mem_source : ∀ X ∈ Ω, ∀ k, σ X k ∈ (chartAt ℂ (p₀ k)).source
  ne : ∀ X ∈ Ω, ∀ k, ∀ l ∉ I, l ≠ k → σ X k ≠ c l
  notMem : ∀ X ∈ Ω, ∀ k ∉ I, σ X k ∉ C.param '' closedBall 0 1

variable [RiemannSurface S] [Nonempty S] {C : DiscChart S} {I : Finset (Fin d)}
  {c p₀ : Fin d → S} {r : Fin d → ℂ}

open Classical in
/-- **The slots near a tuple of the model.** -/
theorem exists_isSlotSection (hr : ∀ k ∈ I, ‖r k‖ ≤ 1) (hri : InjOn r I) (hc : InjOn c ↑Iᶜ)
    (hout : ∀ k ∉ I, c k ∉ C.param '' closedBall 0 1) :
    Function.Injective (I.piecewise (C.param ∘ r) c) ∧
      ∃ Ω σ, IsSlotSection C I c (I.piecewise (C.param ∘ r) c) Ω σ := by
  set p := I.piecewise (C.param ∘ r) c
  have hpI : ∀ k ∈ I, p k = C.param (r k) := fun k hk => Finset.piecewise_eq_of_mem _ _ _ hk
  have hpc : ∀ k ∉ I, p k = c k := fun k hk => Finset.piecewise_eq_of_notMem _ _ _ hk
  have him : ∀ k ∈ I, p k ∈ C.param '' closedBall 0 1 := fun k hk =>
    ⟨r k, mem_closedBall_zero_iff.2 (hr k hk), (hpI k hk).symm⟩
  have hp : Function.Injective p := by
    intro k l h
    by_cases hk : k ∈ I <;> by_cases hl : l ∈ I
    · rw [hpI k hk, hpI l hl] at h
      exact hri hk hl (C.injOn (mem_closedBall_zero_iff.2 (hr k hk))
        (mem_closedBall_zero_iff.2 (hr l hl)) h)
    · exact absurd (hpc l hl ▸ h ▸ him k hk) (hout l hl)
    · exact absurd (hpc k hk ▸ h.symm ▸ him l hl) (hout k hk)
    · rw [hpc k hk, hpc l hl] at h
      exact hc (Finset.mem_compl.2 hk) (Finset.mem_compl.2 hl) h
  refine ⟨hp, ?_⟩
  set A : Fin d → Set S := fun k => c '' ↑(Iᶜ.erase k)
  set O : Fin d → Set S := fun k => (chartAt ℂ (p k)).source ∩ (A k)ᶜ ∩
    if k ∈ I then univ else (C.param '' closedBall 0 1)ᶜ with hO
  have hOo : ∀ k, IsOpen (O k) := fun k => by
    refine ((chartAt ℂ (p k)).open_source.inter
      ((Finset.finite_toSet _).image c).isClosed.isOpen_compl).inter ?_
    split_ifs
    exacts [isOpen_univ, C.isClosed_image.isOpen_compl]
  have hpO : ∀ k, p k ∈ O k := fun k => by
    refine ⟨⟨mem_chart_source ℂ _, ?_⟩, ?_⟩
    · rintro ⟨l, hl, he⟩
      have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
      exact hl'.1 (hp ((hpc l (Finset.mem_compl.1 hl'.2)).trans he))
    · split_ifs with hk
      exacts [mem_univ _, hpc k hk ▸ hout k hk]
  set L : Fin d → OpenPartialHomeomorph ℂ ℂ := fun k =>
    (Homeomorph.addLeft (chartAt ℂ (p k) (p k))).toOpenPartialHomeomorph.restrOpen
      ((fun z => chartAt ℂ (p k) (p k) + z) ⁻¹' (chartAt ℂ (p k)).target)
      ((chartAt ℂ (p k)).open_target.preimage (continuous_const.add continuous_id))
  obtain ⟨G, hG0, hGe, -, -, hGs', hGO, hGmk, -⟩ :=
    TorusChart.exists_productCoordinates hp (L := L)
      (fun k => ⟨mem_univ _, by simp⟩)
      (fun k => by simp [L]) (fun k => (contDiff_const.add contDiff_id).contDiffOn)
      (fun k => (contDiff_const.add contDiff_id).contDiffOn) hOo hpO
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p : SymmetricProductSpace S d)
  refine ⟨(e.source ∩ e ⁻¹' G.target) ∩ {X | (points X).Nodup},
    fun X k => (chartAt ℂ (p k)).symm (L k (G.symm (e X) k)), ?_⟩
  have hmk : ∀ X ∈ e.source ∩ e ⁻¹' G.target,
      mk (fun k => (chartAt ℂ (p k)).symm (L k (G.symm (e X) k))) = X := fun X hX => by
    rw [← hGmk _ (G.map_target hX.2), G.right_inv hX.2, e.left_inv hX.1]
  have hG0' : G.symm (e (mk p)) = 0 := by rw [← hGe, G.left_inv hG0]
  have hOk : ∀ X ∈ e.source ∩ e ⁻¹' G.target, ∀ k,
      (chartAt ℂ (p k)).symm (L k (G.symm (e X) k)) ∈ O k := fun X hX k =>
    (hGO _ (G.map_target hX.2) k).2
  refine
    { isOpen := (isOpen_extChartAt_preimage' _ G.open_target).inter isOpen_setOf_nodup
      mem := ⟨⟨mem_extChartAt_source _, ?_⟩, nodup_points_mk.2 hp⟩
      apply_mk := funext fun k => ?_
      smooth := fun k => ?_
      mk_apply := fun X hX => hmk X hX.1
      injective := fun X hX => nodup_points_mk.1 (by rw [hmk X hX.1]; exact hX.2)
      mem_source := fun X hX k => (hOk X hX.1 k).1.1
      ne := fun X hX k l hl hne he => (hOk X hX.1 k).1.2
        ⟨l, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, Finset.mem_compl.2 hl⟩), he.symm⟩
      notMem := fun X hX k hk => by simpa [hO, hk] using (hOk X hX.1 k).2 }
  · rw [mem_preimage, ← hGe]
    exact G.map_source hG0
  · simp [L, hG0', (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  · have hz : ∀ X ∈ e.source ∩ e ⁻¹' G.target,
        L k (G.symm (e X) k) ∈ (chartAt ℂ (p k)).target := fun X hX =>
      (hGO _ (G.map_target hX.2) k).1.2
    have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun X => G.symm (e X))
        (e.source ∩ e ⁻¹' G.target) :=
      hGs'.contMDiffOn.comp (contMDiffOn_extChartAt.mono
        (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact inter_subset_left))
        fun X hX => hX.2
    have h2 : ContDiff ℝ ∞ (fun z : Fin d → ℂ => chartAt ℂ (p k) (p k) + z k) :=
      contDiff_const.add (contDiff_apply ℝ ℂ k)
    exact (contMDiffOn_chart_symm.comp (h2.contMDiff.comp_contMDiffOn h1)
      fun X hX => hz X hX).mono inter_subset_left

/-- **The slots of a tuple of the model**: off `I` they are the constants, on `I` points of the
chart, at distinct places. -/
theorem IsSlotSection.apply_eq {Ω : Set (SymmetricProductSpace S d)}
    {σ : SymmetricProductSpace S d → Fin d → S} (h : IsSlotSection C I c p₀ Ω σ)
    {X : SymmetricProductSpace S d} (hX : X ∈ Ω) {M : Multiset ℂ} (hM : ∀ m ∈ M, ‖m‖ ≤ 1)
    (hpts : points X = M.map C.param + Iᶜ.val.map c) :
    M.Nodup ∧ (∀ k ∉ I, σ X k = c k) ∧ ∀ k ∈ I, ∃ m ∈ M, σ X k = C.param m := by
  classical
  have hk : ∀ k, σ X k ∈ M.map C.param + Iᶜ.val.map c := fun k => by
    rw [← hpts, ← congrArg points (h.mk_apply X hX)]
    exact mem_points_mk.2 ⟨k, rfl⟩
  have hnd : (M.map C.param + Iᶜ.val.map c).Nodup := ?_
  refine ⟨Multiset.Nodup.of_map C.param (Multiset.nodup_add.1 hnd).1, fun k hki => ?_,
    fun k hki => ?_⟩
  rotate_right
  · rw [← hpts, ← congrArg points (h.mk_apply X hX)]
    exact nodup_points_mk.2 (h.injective X hX)
  · rcases Multiset.mem_add.1 (hk k) with hm | hm
    · obtain ⟨m, hm, he⟩ := Multiset.mem_map.1 hm
      exact absurd ⟨m, mem_closedBall_zero_iff.2 (hM m hm), he⟩ (h.notMem X hX k hki)
    · obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 hm
      obtain rfl : l = k := by_contra fun hne =>
        h.ne X hX k l (Finset.mem_compl.1 (Finset.mem_def.2 hl)) hne he.symm
      exact he.symm
  · rcases Multiset.mem_add.1 (hk k) with hm | hm
    · obtain ⟨m, hm, he⟩ := Multiset.mem_map.1 hm
      exact ⟨m, hm, he.symm⟩
    · obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 hm
      have hlI := Finset.mem_compl.1 (Finset.mem_def.2 hl)
      exact absurd he.symm (h.ne X hX k l hlI fun e => hlI (e ▸ hki))

end NICE

end FloerAnalysis
