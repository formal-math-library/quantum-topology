/-
The Schwartz–Bruhat space of a totally disconnected group.
-/
import Canon.NumberTheory.Automorphic.SchwartzBruhat
import Canon.RepresentationTheory.Smooth.Measure
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Separation.Profinite

/-!
# Schwartz–Bruhat functions on totally disconnected groups

On a totally disconnected locally compact group the Schwartz–Bruhat functions are the locally
constant functions with compact support.

## Main results

* `ComplementaryLemmas.exists_isCompact_isOpen_addSubgroup`: van Dantzig's theorem.
* `ComplementaryLemmas.schwartzBruhat_eq_smoothCompactSupportVec`
-/

open Set
open scoped SchwartzMap Pointwise Topology

noncomputable section

namespace ComplementaryLemmas

/-- For a compact open set `W` there is an open subgroup `V` with `x + v ∈ W` if and only if
`x ∈ W`, for all `v ∈ V`. -/
theorem exists_isOpen_addSubgroup_add_mem_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {W : Set G} (hW : IsOpen W) (hc : IsCompact W) :
    ∃ V : AddSubgroup G, IsOpen (V : Set G) ∧ ∀ v ∈ V, ∀ x, x + v ∈ W ↔ x ∈ W := by
  obtain ⟨T, hT, h⟩ := compact_open_separated_add_right hc hW subset_rfl
  have hT' : T ∩ -T ∈ 𝓝 (0 : G) := Filter.inter_mem hT (neg_mem_nhds_zero G hT)
  have hV : (AddSubgroup.closure (T ∩ -T) : Set G) ∈ 𝓝 (0 : G) :=
    Filter.mem_of_superset hT' AddSubgroup.subset_closure
  refine ⟨AddSubgroup.closure (T ∩ -T), AddSubgroup.isOpen_of_mem_nhds _ hV, fun v hv => ?_⟩
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    exact fun x => ⟨fun hx => by simpa using h (add_mem_add hx hv.2),
      fun hx => h (add_mem_add hx hv.1)⟩
  | zero => simp
  | add v w _ _ hv hw => exact fun x => by rw [← add_assoc, hw, hv]
  | neg v _ hv => exact fun x => by rw [← hv, neg_add_cancel_right]

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- **Van Dantzig's theorem**: in a totally disconnected locally compact group the compact open
subgroups are a basis of neighbourhoods of zero. -/
theorem exists_isCompact_isOpen_addSubgroup {N : Set G} (hN : N ∈ 𝓝 0) :
    ∃ V : AddSubgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧ (V : Set G) ⊆ N := by
  obtain ⟨C, hC, h0⟩ := exists_compact_mem_nhds (0 : G)
  obtain ⟨W, hW, h0W, hWC⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := G)).mem_nhds_iff.1 (Filter.inter_mem hN h0)
  have hWc : IsCompact W := hC.of_isClosed_subset hW.1 (hWC.trans inter_subset_right)
  obtain ⟨V, hV, h⟩ := exists_isOpen_addSubgroup_add_mem_iff hW.2 hWc
  have hVW : (V : Set G) ⊆ W := fun v hv => by simpa using (h v hv 0).2 h0W
  exact ⟨V, hV, hWc.of_isClosed_subset (OpenAddSubgroup.isClosed ⟨V, hV⟩) hVW,
    hVW.trans (hWC.trans inter_subset_left)⟩

/-- On a totally disconnected group an open continuous homomorphism onto `ℝⁿ` with compact kernel
is zero. -/
theorem eq_zero_of_totallyDisconnected {H : AddSubgroup G} (hH : IsOpen (H : Set G)) {n : ℕ}
    {π : H →+ EuclideanSpace ℝ (Fin n)} (hπ : IsOpenQuotientMap π) (x : H) : π x = 0 := by
  obtain ⟨V, hV, hc, -⟩ := exists_isCompact_isOpen_addSubgroup (G := G) Filter.univ_mem
  have hVH : IsCompact (Subtype.val ⁻¹' (V : Set G) : Set H) :=
    (OpenAddSubgroup.isClosed ⟨H, hH⟩).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hker : ∀ v : H, (v : G) ∈ V → π v = 0 := fun v hv => by_contra fun hv0 => by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 (hVH.image hπ.continuous).isBounded
    obtain ⟨k, hk⟩ := exists_nat_gt (r / ‖π v‖)
    have hkv := hr _ ⟨k • v, V.nsmul_mem hv k, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
      ← le_div_iff₀ (norm_pos_iff.2 hv0)] at hkv
    exact hk.not_ge hkv
  have hopen : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
    convert hπ.isOpenMap _ (hV.preimage continuous_subtype_val) using 1
    exact Subset.antisymm (singleton_subset_iff.2 ⟨0, V.zero_mem, map_zero π⟩)
      (image_subset_iff.2 hker)
  exact eq_univ_iff_forall.1
    (IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ (singleton_nonempty 0)) (π x)

/-- The function `c` on a coset `a + V` of a compact open subgroup and `0` elsewhere is a
Schwartz–Bruhat function. -/
theorem indicator_mem_schwartzBruhat {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {V : AddSubgroup G} (hV : IsOpen (V : Set G)) (hc : IsCompact (V : Set G)) (a : G) (c : ℂ) :
    indicator {x | x - a ∈ V} (fun _ => c) ∈ schwartzBruhat G := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) :=
    (HasCompactSupport.of_compactSpace fun _ => c).toSchwartzMap contDiff_const
  have hd : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) := Subsingleton.discreteTopology
  have h0 : IsOpenQuotientMap (0 : V →+ EuclideanSpace ℝ (Fin 0)) :=
    ⟨fun y => ⟨0, Subsingleton.elim _ _⟩, continuous_const, fun s _ => isOpen_discrete _⟩
  have hk : IsCompact ((0 : V →+ EuclideanSpace ℝ (Fin 0)).ker : Set V) := by
    have : CompactSpace V := isCompact_iff_compactSpace.1 hc
    convert isCompact_univ (X := V)
    exact eq_univ_iff_forall.2 fun x => rfl
  refine Submodule.subset_span ?_
  refine ⟨a, V, 0, 0, φ, hV, ?_⟩
  exact ⟨h0, hk, fun x => indicator_of_mem (s := {x | x - a ∈ V})
    (by rw [mem_ofPred_eq, add_sub_cancel_left]; exact x.2) _,
    fun x hx => indicator_of_notMem (s := {x | x - a ∈ V}) hx _⟩

/-- A locally constant function with compact support is invariant under a compact open subgroup. -/
theorem exists_addSubgroup_forall_add_eq {f : G → ℂ} (hl : IsLocallyConstant f)
    (hs : HasCompactSupport f) :
    ∃ V : AddSubgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧
      ∀ x, ∀ v ∈ V, f (x + v) = f x := by
  let p (S : Set G) : Prop := ∃ V : AddSubgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧
    ∀ x ∈ S, ∀ v ∈ V, f (x + v) = f x
  have h0 : p ∅ := by
    obtain ⟨V, hV, hc, -⟩ := exists_isCompact_isOpen_addSubgroup (G := G) Filter.univ_mem
    exact ⟨V, hV, hc, fun x hx => hx.elim⟩
  have hmono (S T : Set G) (hST : S ⊆ T) : p T → p S := fun ⟨V, hV, hc, h⟩ =>
    ⟨V, hV, hc, fun x hx => h x (hST hx)⟩
  have hunion (S T : Set G) : p S → p T → p (S ∪ T) := fun ⟨V, hV, hc, h⟩ ⟨V', hV', hc', h'⟩ =>
    ⟨V ⊓ V', hV.inter hV', hc.inter hc', fun x hx v hv =>
      hx.elim (fun hx => h x hx v hv.1) fun hx => h' x hx v hv.2⟩
  have hnhds (x : G) : ∃ A ∈ 𝓝 x, p A := by
    obtain ⟨A, B, hA, hB, hxA, h0B, hAB⟩ := isOpen_prod_iff.1
      ((hl.isOpen_fiber (f x)).preimage continuous_add) x 0 (show f (x + 0) = f x by rw [add_zero])
    obtain ⟨V, hV, hc, hVB⟩ := exists_isCompact_isOpen_addSubgroup (hB.mem_nhds h0B)
    refine ⟨A, hA.mem_nhds hxA, V, hV, hc, fun y hy v hv => ?_⟩
    have h1 : f (y + v) = f x := hAB (mk_mem_prod hy (hVB hv))
    have h2 : f (y + 0) = f x := hAB (mk_mem_prod hy h0B)
    rw [h1, ← h2, add_zero]
  obtain ⟨V, hV, hc, h⟩ : p (tsupport f) :=
    IsCompact.induction_on hs.isCompact h0 hmono hunion fun x _ =>
      (hnhds x).imp fun A hA => ⟨mem_nhdsWithin_of_mem_nhds hA.1, hA.2⟩
  refine ⟨V, hV, hc, fun x v hv => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact h x hx v hv
  by_cases hxv : x + v ∈ tsupport f
  · rw [← h _ hxv _ (V.neg_mem hv), add_neg_cancel_right]
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxv]

/-- **On a totally disconnected group the Schwartz–Bruhat functions are the locally constant
functions with compact support.** -/
theorem schwartzBruhat_eq_smoothCompactSupportVec :
    schwartzBruhat G = smoothCompactSupportVec ℂ G ℂ := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro f ⟨a, H, n, π, φ, hH, hπ, hc, hf, h0⟩
    have hK : IsCompact (H : Set G) := by
      have : (π.ker : Set H) = univ :=
        eq_univ_iff_forall.2 (eq_zero_of_totallyDisconnected hH hπ)
      rw [this, ← isCompact_iff_isCompact_univ] at hc
      exact hc
    have hclopen : IsClopen {x | x - a ∈ H} :=
      ⟨(OpenAddSubgroup.isClosed ⟨H, hH⟩).preimage (continuous_sub_right a),
        hH.preimage (continuous_sub_right a)⟩
    have hfa : f = indicator {x | x - a ∈ H} fun _ => φ 0 := funext fun x => by
      by_cases hx : x - a ∈ H
      · rw [indicator_of_mem (by exact hx), ← eq_zero_of_totallyDisconnected hH hπ ⟨_, hx⟩,
          ← hf, add_sub_cancel]
      · rw [indicator_of_notMem (by exact hx), h0 x hx]
    refine ⟨?_, HasCompactSupport.intro (hK.image (continuous_add_const a))
      fun x hx => h0 x fun h => hx ⟨_, h, sub_add_cancel x a⟩⟩
    rw [hfa]
    exact (LocallyConstant.indicator (LocallyConstant.const G (φ 0)) hclopen).isLocallyConstant
  · rintro f ⟨hl, hs⟩
    obtain ⟨V, hV, hc, h⟩ := exists_addSubgroup_forall_add_eq hl hs
    have : DiscreteTopology (G ⧸ V) := QuotientAddGroup.discreteTopology hV
    have hfin : ((QuotientAddGroup.mk : G → G ⧸ V) '' tsupport f).Finite :=
      (hs.isCompact.image QuotientAddGroup.continuous_mk).finite_of_discrete
    have hx (x : G) (q : G ⧸ V) : x - q.out ∈ V ↔ q = QuotientAddGroup.mk x := by
      rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq', eq_comm]
    have hsum : f = ∑ q ∈ hfin.toFinset, indicator {x | x - q.out ∈ V} fun _ => f q.out :=
      funext fun x => by
        rw [Finset.sum_apply]
        by_cases hxs : x ∈ tsupport f
        · rw [Finset.sum_eq_single (QuotientAddGroup.mk x : G ⧸ V), indicator_of_mem]
          · have := h (QuotientAddGroup.mk x : G ⧸ V).out _ ((hx x _).2 rfl)
            rwa [add_sub_cancel] at this
          · exact (hx x _).2 rfl
          · exact fun q _ hq => indicator_of_notMem (s := {x | x - q.out ∈ V})
              (fun h => hq ((hx x q).1 h)) _
          · exact fun h => absurd (hfin.mem_toFinset.2 ⟨x, hxs, rfl⟩) h
        · rw [image_eq_zero_of_notMem_tsupport hxs]
          refine (Finset.sum_eq_zero fun q _ => ?_).symm
          by_cases hq : x - q.out ∈ V
          · rw [indicator_of_mem (by exact hq)]
            have := h q.out _ hq
            rw [add_sub_cancel, image_eq_zero_of_notMem_tsupport hxs] at this
            exact this.symm
          · exact indicator_of_notMem (by exact hq) _
    rw [hsum]
    exact Submodule.sum_mem _ fun q _ => indicator_mem_schwartzBruhat hV hc _ _

end ComplementaryLemmas

end
