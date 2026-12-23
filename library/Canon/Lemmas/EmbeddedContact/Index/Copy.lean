/-
Transverse pushed copies of surfaces in the symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.EndEstimate
import Canon.Lemmas.EmbeddedContact.Index.EndFamily
import Canon.Lemmas.EmbeddedContact.Index.Finite
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Index.Transverse

/-!
# Transverse pushed copies

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.tendsToEnd`: a surface near an end, as a constant family.
* `EmbeddedContact.exists_isPushed_near`, `EmbeddedContact.exists_isPushed`: if a motion takes the
  orbits at the ends of `v` away from those at the ends of `u`, a copy of `v` pushed by it is
  transverse to `u`, as close to the moved surface as we like.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M}
  {u v : Parametrisation M} {σ : ℤˣ} {C : Set M} {m : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of a family near a puncture after a family of maps of the manifold. -/
theorem TendsToEnd.map {D : Type*} [TopologicalSpace D] {F : ℝ → D → ℝ × M} {p : D}
    (hF : TendsToEnd F p σ C) {Q : ℝ → M → M} (hQ : Continuous fun q : ℝ × M => Q q.1 q.2) :
    TendsToEnd (fun t z => ((F t z).1, Q t (F t z).2)) p σ
      ((fun q : ℝ × M => Q q.1 q.2) '' (Icc 0 1 ×ˢ C)) where
  height := hF.height
  near {N} hN := by
    have h1 : {x | ∀ t ∈ Icc (0 : ℝ) 1, Q t x ∈ N} ∈ 𝓝ˢ C :=
      mem_nhdsSet_iff_forall.2 fun x hx =>
        isCompact_Icc.eventually_forall_of_forall_eventually (P := fun x t => Q t x ∈ N)
          fun t ht => (hQ.comp continuous_swap).continuousAt.preimage_mem_nhds
            (mem_nhdsSet_iff_forall.1 hN _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
    filter_upwards [hF.near h1] with z hz t ht using hz t ht t ht

/-- A surface near an end. -/
theorem Parametrisation.IsEnd.tendsToEnd [T2Space M] (hα : IsContactForm o α) {p : u.Domain}
    (h : u.IsEnd α p σ C m) : TendsToEnd (fun _ => u.map) p σ C where
  height R := eventually_nhdsWithin_iff.2 ((h.eventually_height R).mono fun z hz hzp _ _ => hz hzp)
  near {N} hN := by
    obtain ⟨-, γ, T, c, hγ, rfl, -, hW⟩ := h
    have hC : IsClosed (range γ) := (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩).isClosed
    have h1 : {q : M × M | q.1 ∈ _root_.interior N ∨ q.2 ∉ range γ} ∈ 𝓝ˢ (diagonal M) :=
      ((isOpen_interior.preimage continuous_fst).union
        (hC.isOpen_compl.preimage continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) =>
          or_iff_not_imp_right.2 fun h => subset_interior_iff_mem_nhdsSet.2 hN
            (hq ▸ not_not.1 h)
    refine eventually_nhdsWithin_iff.2 ((Parametrisation.eventually_of_endPoint σ
      ((hW _ h1).mono fun r hr t => ?_)).mono fun z hz hzp _ _ => hz hzp)
    exact interior_subset ((hr t).resolve_right (not_not.2 (mem_range_self _)))

/-- The punctured surface is open. -/
theorem Parametrisation.isOpen_interior {M : Type*} (u : Parametrisation M) [T1Space u.Domain] :
    IsOpen u.interior :=
  u.punctures.finite_toSet.isClosed.isOpen_compl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of bounded height of a punctured surface form a compact set. -/
theorem isCompact_setOf_abs_height_le [CompactSpace u.Domain] [T1Space u.Domain]
    (hu : ContinuousOn u.map u.interior) {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    (hend : ∀ p ∈ u.punctures, TendsToEnd (fun _ => u.map) p (σ p) (C p)) (R : ℝ) :
    IsCompact {z | z ∈ u.interior ∧ |(u.map z).1| ≤ R} := by
  refine (isClosed_of_closure_subset fun z hz => ?_).isCompact
  have hf := mem_closure_iff_frequently.1 hz
  by_cases hzi : z ∈ u.interior
  · have h1 : ContinuousAt (fun z => |(u.map z).1|) z :=
      (continuous_fst.abs.continuousAt.comp (hu.continuousAt (u.isOpen_interior.mem_nhds hzi)))
    exact ⟨hzi, isClosed_Iic.mem_of_frequently_of_tendsto (hf.mono fun y hy => hy.2) h1⟩
  · have hp : z ∈ u.punctures := not_not.1 hzi
    refine absurd ?_ hf
    filter_upwards [eventually_nhdsWithin_iff.1 ((hend z hp).height R)] with y hy hyL
    have h1 := hy (fun e => hyL.1 (e ▸ hp)) 0 ⟨le_rfl, zero_le_one⟩
    have h2 := le_abs_self (((σ z : ℤ) : ℝ) * (u.map y).1)
    have h3 : |((σ z : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (σ z) with h | h <;> simp [h]
    rw [abs_mul, h3, one_mul] at h2
    exact absurd hyL.2 (not_le.2 (h1.trans_le h2))

section Copies

variable [T2Space M] (hα : IsContactForm o α) [IsManifold 𝓘(ℂ) ω u.Domain]
  [CompactSpace u.Domain] [T2Space u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v.Domain]
  [T2Space v.Domain] (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {σ : u.Domain → ℤˣ}
  {C : u.Domain → Set M} {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M}
  (hC : ∀ p ∈ u.punctures, TendsToEnd (fun _ => u.map) p (σ p) (C p) ∧ IsCompact (C p))
  (hC' : ∀ p ∈ v.punctures, TendsToEnd (fun _ => v.map) p (σ' p) (C' p) ∧ IsCompact (C' p))
  {Q : M → M} (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q)
  (hd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' → ∀ x ∈ C' p', Q x ∉ C p)
include hα hu hv hC hC' hQ hd

/-- **Close transverse copies.** A surface that is pushed off the orbits at the ends of another one
has a copy, equal to it near the punctures and as close to it as we like, that meets the other one
transversally in finitely many points. -/
theorem exists_isPushed_near {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∃ (g : v.Domain → ℝ × M) (S : Finset (u.Domain × v.Domain)), IsPushed v Q g ∧
      (∀ w ∈ v.interior, (Q (v.map w).2, (g w).2) ∈ W) ∧
      (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} ∧
      ∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0 := by
  let f : v.Domain → ℝ × M := fun w => ((v.map w).1, Q (v.map w).2)
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f v.interior :=
    (contMDiff_fst.comp_contMDiffOn hv).prodMk (hQ.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn hv))
  have hU := u.isOpen_interior
  have hV := v.isOpen_interior
  have hZ := isCompact_setOf_eq (A := u.punctures) (A' := v.punctures) (G := fun _ => u.map)
    (H := fun _ => f) (hu.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    (hf.continuousOn.comp continuousOn_snd fun q hq => hq.2) hC (σ' := σ')
    (C' := fun p => (fun q : ℝ × M => Q q.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
      ⟨(hC' p hp).1.map (Q := fun _ => Q) (hQ.continuous.comp continuous_snd),
        (isCompact_Icc.prod (hC' p hp).2).image (hQ.continuous.comp continuous_snd)⟩)
    fun p hp p' hp' hσ => disjoint_left.2 (by
      rintro _ hx ⟨q, hq, rfl⟩
      exact hd p hp p' hp' hσ q.2 hq.2 hx)
  -- the common points of the surface and the pushed one
  let Z : Set (u.Domain × v.Domain) := {r ∈ u.interior ×ˢ v.interior | u.map r.1 = f r.2}
  have hZc : IsCompact Z := by
    convert hZ.image continuous_snd using 1
    ext r
    exact ⟨fun hr => ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, hr.1.1, hr.1.2, hr.2⟩, rfl⟩, by
      rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩⟩
  obtain ⟨C₀, hC₀, hZC₀, hC₀U⟩ := exists_compact_between hZc (hU.prod hV) fun r hr => hr.1
  obtain ⟨K, hK, hC₀K, hKV⟩ := exists_compact_between (hC₀.image continuous_snd) hV
    (image_subset_iff.2 fun r hr => (hC₀U hr).2)
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn (continuous_fst.comp_continuousOn
    (hf.continuousOn.mono hKV))).isBounded.exists_norm_le
  let L : Set u.Domain := {z | z ∈ u.interior ∧ |(u.map z).1| ≤ R + 1}
  have hL : IsCompact L :=
    isCompact_setOf_abs_height_le hu.continuousOn (fun p hp => (hC p hp).1) (R + 1)
  -- maps close to the pushed surface have no further common points
  let B : Set ((ℝ × M) × ℝ × M) :=
    (fun r : u.Domain × v.Domain => (f r.2, u.map r.1)) '' ((L ×ˢ K) \ _root_.interior C₀)
  have hB : IsClosed B := (((hL.prod hK).diff isOpen_interior).image_of_continuousOn
    ((hf.continuousOn.comp continuousOn_snd fun r hr => hKV hr.1.2).prodMk
      (hu.continuousOn.comp continuousOn_fst fun r hr => hr.1.1.1))).isClosed
  have hW : Bᶜ ∩ {q : (ℝ × M) × ℝ × M | |q.1.1 - q.2.1| < 1} ∩
      (fun q => (q.1.2, q.2.2)) ⁻¹' W ∈ 𝓝ˢ (diagonal (ℝ × M)) := by
    refine inter_mem ((hB.isOpen_compl.inter (isOpen_lt (by fun_prop)
      continuous_const)).mem_nhdsSet.2 ?_) (mem_nhdsSet_iff_forall.2 fun q hq => ?_)
    swap
    · exact (show Continuous fun q : (ℝ × M) × ℝ × M => (q.1.2, q.2.2) by
        fun_prop).continuousAt.preimage_mem_nhds
          (mem_nhdsSet_iff_forall.1 hW _ (congrArg Prod.snd (mem_diagonal_iff.1 hq)))
    rintro ⟨a, b⟩ (rfl : a = b)
    refine ⟨?_, by simp⟩
    rintro ⟨r, hr, he⟩
    refine hr.2 (hZC₀ ⟨⟨hr.1.1.1, hKV hr.1.2⟩, ?_⟩)
    exact (congrArg Prod.snd he).trans (congrArg Prod.fst he).symm
  obtain ⟨H, hHs, hH0, hHK, hHW, hHt⟩ := exists_transverseOn hα hU hV hu hf hC₀ hC₀U
    (fun r hr => hC₀K ⟨r, hr, rfl⟩) hW
  have hmem : ∀ r ∈ u.interior ×ˢ v.interior, u.map r.1 = H 1 r.2 → r ∈ C₀ := fun r hr he => by
    by_cases hrK : r.2 ∈ K
    · have h1 := hHW 1 ⟨zero_le_one, le_rfl⟩ r.2 hr.2
      have h2 : ‖(f r.2).1‖ ≤ R := hR _ ⟨r.2, hrK, rfl⟩
      have h3 : |(u.map r.1).1| ≤ R + 1 := by
        have h4 : |(f r.2).1 - (u.map r.1).1| < 1 := he ▸ h1.1.2
        have h5 := abs_sub_abs_le_abs_sub (u.map r.1).1 (f r.2).1
        rw [abs_sub_comm] at h5
        rw [Real.norm_eq_abs] at h2
        linarith
      by_contra hrC
      exact h1.1.1 ⟨r, ⟨⟨⟨hr.1, h3⟩, hrK⟩, fun h => hrC (interior_subset h)⟩, Prod.ext rfl he⟩
    · exact interior_subset (hZC₀ ⟨hr, he.trans (hHK 1 r.2 hrK)⟩)
  have h1s : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (H 1) v.interior :=
    hHs.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun w hw => ⟨mem_univ _, hw⟩
  have hfin := TransverseOn.finite hα hU hV (hu.of_le (by simp)) (h1s.of_le (by simp)) hC₀ hC₀U hHt
  refine ⟨H 1, hfin.toFinset, ⟨h1s, K, H, hK, hKV, hHs.continuousOn.mono
    (prod_mono (subset_univ _) subset_rfl), fun w _ => ⟨hH0 w, rfl⟩, fun t _ w hw => hHK t w hw.2⟩,
    fun w hw => (hHW 1 ⟨zero_le_one, le_rfl⟩ w hw).2, ?_, fun r hr => ?_⟩
  · rw [Finite.coe_toFinset]
    exact Subset.antisymm (fun r hr => ⟨hC₀U hr.1, hr.2⟩) fun r hr => ⟨hmem r hr.1 hr.2, hr.2⟩
  · exact hHt r (hfin.mem_toFinset.1 hr).1 (hfin.mem_toFinset.1 hr).2

/-- **Transverse copies.** A surface that is pushed off the orbits at the ends of another one has a
copy, equal to it near the punctures, that meets the other one transversally in finitely many
points. -/
theorem exists_isPushed :
    ∃ (g : v.Domain → ℝ × M) (S : Finset (u.Domain × v.Domain)), IsPushed v Q g ∧
      (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} ∧
      ∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0 := by
  obtain ⟨g, S, hg, -, hS, hS0⟩ := exists_isPushed_near hα hu hv hC hC' hQ hd univ_mem
  exact ⟨g, S, hg, hS, hS0⟩

end Copies

end EmbeddedContact
