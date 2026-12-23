/-
The dichotomy of subgroups of a fibred hyperbolic 3-manifold group from its two geometric parts.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.AscendingPeriod
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.FibredSubgroup
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.SurfaceCoHopf
import Canon.Lemmas.LowDimensionalTopology.Lerf.CharacteristicKernel
import Canon.Lemmas.LowDimensionalTopology.Lerf.CyclicQuasiconvex
import Canon.Lemmas.LowDimensionalTopology.Lerf.Periodic
import Canon.Lemmas.LowDimensionalTopology.Lerf.ShiftedGenerators
import Canon.Lemmas.LowDimensionalTopology.Lerf.Transfer
import Canon.Lemmas.Hyperbolic.VirtualProperties.Separability.Assembly

/-!
# The dichotomy in a fibred group

Let `K` be the group of a closed oriented hyperbolic 3-manifold with an epimorphism onto `ℤ`.
Given that the finitely generated subgroups of infinite index in the kernel are quasiconvex and
that a finitely generated subgroup with nonzero values that is not quasiconvex has a periodic
side, every finitely generated subgroup that is not quasiconvex contains with finite index the
kernel of a character of a subgroup of finite index.

## Main results

* `LowDimensionalTopology.hasKernelDichotomy_of_parts`
* `LowDimensionalTopology.hasKernelDichotomy_of_fibredSubgroup`
* `LowDimensionalTopology.isLERF_fundamentalGroup_of_dichotomy`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace LowDimensionalTopology

variable {N : Type} [TopologicalSpace N] [CompactSpace N]

/-- Centralisers of nontrivial elements of a closed hyperbolic 3-manifold group are cyclic. -/
theorem exists_zpowers_of_commute (S : CompleteStructure N) (x : N)
    {a : FundamentalGroup N x} (ha : a ≠ 1) :
    ∃ p, ∀ h, Commute a h → h ∈ Subgroup.zpowers p := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  obtain ⟨p, hp⟩ := S.exists_centralizer_le_zpowers
    (fun h => ha (e.injective (h.trans e.map_one.symm)))
  refine ⟨e.symm p, fun h hh => ?_⟩
  obtain ⟨m, hm⟩ := hp (Subgroup.mem_centralizer_singleton_iff.2
    (by rw [← map_mul, ← map_mul, hh.eq]) : e h ∈ Subgroup.centralizer {e a})
  exact ⟨m, e.injective (by simpa using hm)⟩

variable [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The dichotomy from its parts.**  The finitely generated subgroups of infinite index in the
kernel are quasiconvex, and a subgroup `⟨B, t⟩` with nonzero value at `t` that is not quasiconvex
has a periodic side. -/
theorem hasKernelDichotomy_of_parts (S : CompleteStructure N)
    (o : Manifold.Orientation (𝓡∂ 3) N) {x : N} (ε : FundamentalGroup N x ≃* S.Γ)
    (χ : FundamentalGroup N x →* Multiplicative ℤ) (hχ : Surjective χ) (hfg : χ.ker.FG)
    (hSS : ∀ (T : Set (FundamentalGroup N x)), T.Finite → Subgroup.closure T = ⊤ →
      ∀ B : Subgroup (FundamentalGroup N x), B.FG → B ≤ χ.ker → B.relIndex χ.ker = 0 →
        B.IsQuasiconvex T)
    (hSel : ∀ T : Finset (FundamentalGroup N x), (∀ s ∈ T, s⁻¹ ∈ T) →
      Subgroup.closure (T : Set (FundamentalGroup N x)) = ⊤ →
      ∀ (H : Subgroup (FundamentalGroup N x)) (t : FundamentalGroup N x)
        (B : Finset (FundamentalGroup N x)),
        (B : Set (FundamentalGroup N x)) ⊆ H ⊓ χ.ker →
        H = Subgroup.closure (insert t (B : Set (FundamentalGroup N x))) → χ t ≠ 1 →
        (∀ n, (shifted (B : Set (FundamentalGroup N x)) t n).relIndex χ.ker = 0) →
        ∀ a ∈ H ⊓ χ.ker, a ≠ 1 → ¬ H.IsQuasiconvex (T : Set (FundamentalGroup N x)) →
        ∃ U, U ≤ H ∧ U.FG ∧ ∃ k E, IsPeriodicSide T U k E) :
    HasKernelDichotomy (FundamentalGroup N x) := by
  classical
  intro T₀ H hT₀ hT₀gen hH hq
  set φ := S.Γ.subtype.comp ε.toMonoidHom
  set p₀ := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le p₀
  have hD' : ∀ p, ∃ g, dist p (φ g p₀) ≤ D := fun p => by
    obtain ⟨g, hg⟩ := hD p
    exact ⟨ε.symm g, by simpa [φ] using hg⟩
  have hfin : ∀ r : ℝ, {g | dist p₀ (φ g p₀) ≤ r}.Finite := fun r =>
    ((S.finite_dist_orbit_le p₀ r).preimage ε.injective.injOn).subset fun g hg => hg
  have hfree : ∀ g, ∀ p, φ g p = p → g = 1 := fun g p hp =>
    ε.map_eq_one_iff.1 (Subtype.ext (S.free _ (ε g).2 p hp))
  have hseg : ∀ a b : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t| :=
    fun a b => (exists_segment a b).imp fun f hf => ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩
  -- the failure of quasiconvexity for a symmetric generating set
  let F := hT₀.toFinset
  set T : Finset (FundamentalGroup N x) := F ∪ F.image (·⁻¹)
  have hTsymm : ∀ s ∈ T, s⁻¹ ∈ T := fun s hs => by
    simp only [T, Finset.mem_union, Finset.mem_image] at hs ⊢
    rcases hs with hs | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
    · exact Or.inl (by simpa using hu)
  have hTgen : Subgroup.closure (T : Set (FundamentalGroup N x)) = ⊤ :=
    top_unique (hT₀gen ▸ Subgroup.closure_mono fun s hs =>
      Finset.mem_union_left _ (hT₀.mem_toFinset.2 hs))
  have hq' : ¬ H.IsQuasiconvex (T : Set (FundamentalGroup N x)) := fun h => hq <| by
    have := (isQuasiconvex_map_iff (φ := φ) (ι := MonoidHom.id _) dist_add_dist_le_max
      (by norm_num) hseg hD' hfin injective_id
      (by rw [MonoidHom.range_eq_top.2 surjective_id]; infer_instance) T.finite_toSet hTgen
      hT₀ hT₀gen (H := H)).2 h
    rwa [Subgroup.map_id] at this
  have hnfin : ¬ H.FiniteIndex := fun hfi => hq <| isQuasiconvex_of_finiteIndex
    dist_add_dist_le_max (by norm_num) hseg hD' hfin hT₀ hT₀gen H
  by_cases hker : H ≤ χ.ker
  · by_cases hidx : H.relIndex χ.ker = 0
    · exact absurd (hSS T₀ hT₀ hT₀gen H hH hker hidx) hq
    · exact exists_ker_le_of_relIndex_ker hχ hfg hker hidx
  -- an element of least positive value
  have := Int.subgroup_cyclic (Subgroup.toAddSubgroup' (H.map χ))
  obtain ⟨m, hm⟩ := this
  have hmmem : Multiplicative.ofAdd m ∈ H.map χ := by
    change m ∈ Subgroup.toAddSubgroup' (H.map χ)
    rw [hm]; exact AddSubgroup.subset_closure rfl
  obtain ⟨t, ht, hχt⟩ := hmmem
  have himage : ∀ h ∈ H, χ h ∈ Subgroup.zpowers (χ t) := fun h hh => by
    have h1 : (χ h).toAdd ∈ Subgroup.toAddSubgroup' (H.map χ) := ⟨h, hh, rfl⟩
    rw [hm, AddSubgroup.mem_closure_singleton] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, Multiplicative.toAdd.injective (by simpa [hχt] using hn)⟩
  have hχt1 : χ t ≠ 1 := fun h1 => hker fun h hh => by
    obtain ⟨n, hn⟩ := himage h hh
    simpa [h1] using hn.symm
  obtain ⟨B, hB, hHB⟩ := exists_shift_generators hH χ ht himage
  have hshift : ∀ n, (shifted (B : Set _) t n).relIndex χ.ker = 0 := fun n => by
    by_contra hne
    refine hnfin (finiteIndex_of_relIndex_ker ht hχt1 fun h0 => hne ?_)
    exact Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left _
      ((shifted_le χ hB ht n).trans inf_le_left))
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ H ⊓ χ.ker, a ≠ 1 := by
    by_contra hne
    push Not at hne
    have hHt : H = Subgroup.zpowers t := by
      refine le_antisymm ?_ (Subgroup.zpowers_le.2 ht)
      rw [hHB, Subgroup.closure_le, Set.insert_subset_iff]
      exact ⟨Subgroup.mem_zpowers t, fun b hb => by rw [hne b (hB hb)]; exact one_mem _⟩
    exact hq (hHt ▸ isQuasiconvex_zpowers φ hD' hfin hfree hT₀ hT₀gen t)
  obtain ⟨U, hUH, hUfg, k, E, P⟩ := hSel T hTsymm hTgen H t B hB hHB hχt1 hshift a ha ha1 hq'
  have := P.finiteIndex
  obtain ⟨M, _, _, _, _, _, _, y, hor, hbd, ⟨e⟩⟩ :=
    exists_orientableManifold_of_finiteIndex S o x (periodGroup U k)
  exact P.exists_ker_le (P.fg_ascendingUnion_of_manifold hUfg hor hbd e
    (forall_surjective_of_injective_orientableWord fun b hb => exists_zpowers_of_commute S x hb))
    hUH hnfin

/-- The dichotomy in the group of a closed hyperbolic 3-manifold follows from that in the group
of a finite covering. -/
theorem hasKernelDichotomy_of_fibredSubgroup {M N : Type} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace N] (S : CompleteStructure M) (S' : CompleteStructure N) (m : M) (x : N)
    (hle : S'.Γ ≤ S.Γ) (hfi : (S'.Γ.subgroupOf S.Γ).FiniteIndex)
    (h : HasKernelDichotomy (FundamentalGroup N x)) :
    HasKernelDichotomy (FundamentalGroup M m) := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup m
  obtain ⟨e'⟩ := S'.nonempty_mulEquiv_fundamentalGroup x
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le (UpperHalfSpace.mk 0 1 one_pos)
  let ι : FundamentalGroup N x →* FundamentalGroup M m :=
    e.symm.toMonoidHom.comp ((Subgroup.inclusion hle).comp e'.toMonoidHom)
  refine h.of_finiteIndex_range (φ := S.Γ.subtype.comp e.toMonoidHom) (ι := ι)
    dist_add_dist_le_max (by norm_num)
    (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    (D₀ := D) (o := UpperHalfSpace.mk 0 1 one_pos) (fun p => ?_) (fun r => ?_)
    (e.symm.injective.comp ((Subgroup.inclusion_injective hle).comp e'.injective)) ⟨?_⟩
  · obtain ⟨g, hg⟩ := hD p
    exact ⟨e.symm g, by simpa using hg⟩
  · exact ((S.finite_dist_orbit_le _ r).preimage e.injective.injOn).subset fun g hg => hg
  · rw [show ι.range = ((Subgroup.inclusion hle).range).map e.symm.toMonoidHom by
      rw [MonoidHom.map_range, MonoidHom.range_comp, MonoidHom.range_comp,
        MonoidHom.range_comp, MonoidHom.range_eq_top.2 e'.surjective, ← MonoidHom.range_eq_map],
      show e.symm.toMonoidHom = (e.symm : S.Γ →* FundamentalGroup M m) from rfl,
      Subgroup.index_map_equiv, Subgroup.inclusion_range]
    exact hfi.index_ne_zero

/-- The group of a closed hyperbolic 3-manifold is LERF when it has the kernel dichotomy. -/
theorem isLERF_fundamentalGroup_of_dichotomy {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (S : CompleteStructure M) (m : M)
    (h : LowDimensionalTopology.HasKernelDichotomy (FundamentalGroup M m)) :
    Group.IsLERF (FundamentalGroup M m) := by
  have := S.residuallyFinite_fundamentalGroup m
  obtain ⟨X, _, K, y, hXc, hXfin, hK, H₀, hH₀, ⟨e⟩⟩ :=
    exists_isSpecial_mulEquiv_fundamentalGroup_proved M ⟨S⟩ m
  have := K.compactSpace_of_finite_cells
  obtain ⟨ε⟩ := S.nonempty_mulEquiv_fundamentalGroup m
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le (UpperHalfSpace.mk 0 1 one_pos)
  have hX : LowDimensionalTopology.HasKernelDichotomy (FundamentalGroup X y) := by
    refine h.comap_finiteIndex_range (φ := S.Γ.subtype.comp ε.toMonoidHom)
      (ι := H₀.subtype.comp e.symm.toMonoidHom) dist_add_dist_le_max (by norm_num)
      (fun a b => (exists_segment a b).imp fun f hf =>
        ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
      (D₀ := D) (o := UpperHalfSpace.mk 0 1 one_pos) (fun p => ?_) (fun r => ?_)
      (H₀.subtype_injective.comp e.symm.injective) ?_
    · obtain ⟨g, hg⟩ := hD p
      exact ⟨ε.symm g, by simpa using hg⟩
    · exact ((S.finite_dist_orbit_le _ r).preimage ε.injective.injOn).subset fun g hg => hg
    · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.symm.surjective,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hH₀
  exact isLERF_fundamentalGroup_of_special ⟨S⟩ m y e
    (CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved
      hK y).2 hX

end LowDimensionalTopology
