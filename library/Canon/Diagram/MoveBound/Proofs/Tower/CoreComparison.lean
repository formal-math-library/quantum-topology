/-
Two compactifications of a cusped hyperbolic manifold compared.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEmbedding
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.CoreHomeomorph
import Mathlib.Analysis.Complex.Basic

/-!
# Compactifications of a cusped hyperbolic manifold

A compact set of a manifold with cusp coordinates misses the cusps above some height.  Two
compactifications by collared tori are therefore homeomorphic by a map which carries the added
tori to the added tori and is the identity on a given compact set of the manifold: both are the
truncation at a large height, by maps that are the inclusion below it.

## Main results

* `LowDimensionalTopology.Tower.exists_forall_notMem_deep`
* `LowDimensionalTopology.Tower.exists_homeomorph_compactifications`
-/

noncomputable section

open Set Function Topology Hyperbolic
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {α β : Fin k → ℂ} {m l : Fin k → S.Γ}

/-- A compact set misses the cusps above some height. -/
theorem exists_forall_notMem_deep (hc : S.IsCuspCoordinates m l g α β) {K : Set X}
    (hK : IsCompact K) :
    ∃ T : ℝ, 1 < T ∧ ∀ i (p : UpperHalfSpace), T < p.t → S.proj (g i • p) ∉ K := by
  obtain ⟨M₀, e, H, -, -, -⟩ := hc.exists_isHoroballTruncationBy (fun _ => 2) fun _ => one_lt_two
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  have hdeep : ∀ i (n : ℝ) (p : UpperHalfSpace), η i < n → n ≤ p.t →
      S.otherHomeomorph (S.proj (g i • p)) ∈ E i '' {q | n ≤ q.2} := by
    intro i n p hn hp
    have hli : LinearIndependent ℝ ![β i, α i] :=
      LinearIndependent.pair_symm_iff.1 (hc.linearIndependent i)
    have hmem : (p.z : ℂ) ∈ Submodule.span ℝ ({β i, α i} : Set ℂ) := by
      have := hli.span_eq_top_of_card_eq_finrank (by simp)
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        singleton_union] at this
      rw [this]
      exact Submodule.mem_top
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
    refine ⟨_, show n ≤ ((Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)),
      (UpperHalfSpace.toOther p).height).2 from hp, ?_⟩
    rw [hE.apply_eq i s t (UpperHalfSpace.toOther p) (hn.trans_le hp) (by
      show (p.z : ℂ) = _
      rw [← hst]
      simp [Complex.real_smul]), S.otherHomeomorph_proj, UpperHalfSpace.toOther_smul]
  have hex : ∀ i, ∃ n : ℝ, η i < n ∧ ∀ y ∈ K, S.otherHomeomorph y ∉ E i '' {q | n ≤ q.2} := by
    intro i
    have hcl : ∀ n : ℕ, IsClosed (E i '' {q | η i + 1 + (n : ℝ) ≤ q.2}) := fun n =>
      hE.isClosed_image i _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨u, hu⟩ := hK.elim_finite_subfamily_closed
      (fun n : ℕ => S.otherHomeomorph ⁻¹' (E i '' {q | η i + 1 + (n : ℝ) ≤ q.2}))
      (fun n : ℕ => (hcl n).preimage S.otherHomeomorph.continuous)
      (eq_empty_iff_forall_notMem.2 <| by
        rintro y ⟨-, hy⟩
        obtain ⟨q, hq, hqy⟩ := mem_iInter.1 hy 0
        obtain ⟨n, hn⟩ := exists_nat_gt (q.2 - (η i + 1))
        obtain ⟨q', hq', hq'y⟩ := mem_iInter.1 hy n
        have hlt : η i < η i + 1 := lt_add_one _
        have hqge : η i + 1 ≤ q.2 := by simpa using hq
        have hq'ge : η i + 1 + (n : ℝ) ≤ q'.2 := hq'
        have h := hE.isOpenEmbedding.injective (a₁ := ⟨i, q, hlt.trans_le hqge⟩)
          (a₂ := ⟨i, q', hlt.trans_le ((le_add_of_nonneg_right n.cast_nonneg).trans hq'ge)⟩)
          (hqy.trans hq'y.symm)
        have h2 : q = q' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        rw [← h2] at hq'ge
        linarith)
    refine ⟨η i + 1 + (u.sup id : ℕ), by
      have : (0 : ℝ) ≤ (u.sup id : ℕ) := Nat.cast_nonneg _
      linarith, fun y hy hmem => ?_⟩
    refine (eq_empty_iff_forall_notMem.1 hu) y ⟨hy, mem_iInter₂.2 fun n hn => ?_⟩
    refine image_mono (fun q hq => ?_) hmem
    have h1 : ((id n : ℕ) : ℝ) ≤ (u.sup id : ℕ) := Nat.cast_le.2 (Finset.le_sup (f := id) hn)
    have h2 : η i + 1 + ((u.sup id : ℕ) : ℝ) ≤ q.2 := hq
    show η i + 1 + (n : ℝ) ≤ q.2
    simp only [id_eq] at h1
    linarith
  choose n hn hK' using hex
  refine ⟨2 + ∑ i, max (n i) 0, by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => le_max_right (n i) 0
    linarith, fun i p hp hy => ?_⟩
  refine hK' i _ hy (hdeep i _ p (hn i) ?_)
  have := Finset.single_le_sum (f := fun i => max (n i) 0) (fun i _ => le_max_right (n i) 0)
    (Finset.mem_univ i)
  linarith [le_max_left (n i) 0]

variable {N N' κ κ' : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [Finite κ]
  [TopologicalSpace N'] [T2Space N'] [CompactSpace N'] [Finite κ']

/-- A compactification by collared tori is the truncation at a height above a compact set, by a
map which is the inclusion on that set and carries the horospherical tori to the added tori. -/
theorem exists_homeomorph_core {M₀ : Set (MulAction.orbitRel.Quotient (otherGroup S.Γ)
      Canon.UpperHalfSpace3)} {e : Fin k → Canon.Torus → M₀} {h η c : Fin k → ℝ}
    {va vb : Fin k → ℂ} {E : Fin k → Canon.Torus × ℝ →
      MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h va vb Subtype.val e)
    (hE : Canon.IsCuspEnds g h va vb Subtype.val e η E)
    (hc : ∀ i, η i < c i) (hch : ∀ i, c i < h i)
    {K : Set X} (hlowK : ∀ y ∈ K, S.otherHomeomorph y ∉ ⋃ i, E i '' {q | c i < q.2})
    {f : X → N} (hf : IsOpenEmbedding f) {col : κ → Canon.Torus × Ico (0 : ℝ) 1 → N}
    (hcol : ∀ l, IsOpenEmbedding (col l))
    (hdisj : Pairwise fun l l' => Disjoint (range (col l)) (range (col l')))
    (hrange : range f = (⋃ l, range fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ) :
    ∃ Φ : M₀ ≃ₜ N, (∀ x : M₀, ∀ y ∈ K, x.1 = S.otherHomeomorph y → Φ x = f y) ∧
      ∀ x : M₀, Φ x ∈ range f ↔ ∀ i z, x.1 ≠ E i (z, h i) := by
  have := H.compactSpace
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have hu' : IsOpenEmbedding fun x => f (S.otherHomeomorph.symm x) :=
    hf.comp S.otherHomeomorph.symm.isOpenEmbedding
  have hr' : range (fun x => f (S.otherHomeomorph.symm x)) = range f :=
    S.otherHomeomorph.symm.surjective.range_comp f
  obtain ⟨Φ, σ, hlow, htor, hband, -⟩ := SpineCalculus.exists_homeomorph_truncation hu' hcol hdisj
    (hr'.trans hrange) hE H.isEmbedding hc hch
  refine ⟨Φ, fun x y hy hxy => ?_, fun x => ⟨fun hx i z hxz => ?_, fun hx => ?_⟩⟩
  · rw [hlow x (by rw [hxy]; exact hlowK y hy), hxy, S.otherHomeomorph.symm_apply_apply]
  · obtain ⟨l, rfl⟩ := σ.surjective i
    have hxe : x = e (σ l) z :=
      H.isEmbedding.injective (hxz.trans (hE.apply_torus (σ l) z).symm)
    obtain ⟨w, hw⟩ := htor l z
    rw [hrange, hxe] at hx
    exact hx (mem_iUnion.2 ⟨l, w, hw⟩)
  · rw [← hr']
    by_cases hdeep : x.1 ∈ ⋃ i, E i '' {q | c i < q.2}
    · obtain ⟨i, q, hq, hqx⟩ := mem_iUnion.1 hdeep
      have hle : q.2 ≤ h i := (hE.mem_range_iff ((hc i).trans hq)).1 ⟨x, hqx.symm⟩
      have hne : q.2 ≠ h i := fun h' => hx i q.1 (hqx.symm.trans (by rw [← h']))
      obtain ⟨z, -, hz⟩ := hband i x q hqx.symm hq.le (lt_of_le_of_ne hle hne)
      exact ⟨z, hz⟩
    · exact ⟨x.1, (hlow x hdeep).symm⟩

/-- **Compactifications by collared tori are homeomorphic** by a map which carries the added tori
to the added tori and is the identity on a given compact set. -/
theorem exists_homeomorph_compactifications (hc : S.IsCuspCoordinates m l g α β)
    {f : X → N} (hf : IsOpenEmbedding f) {col : κ → Canon.Torus × Ico (0 : ℝ) 1 → N}
    (hcol : ∀ l, IsOpenEmbedding (col l))
    (hdisj : Pairwise fun l l' => Disjoint (range (col l)) (range (col l')))
    (hrange : range f = (⋃ l, range fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ)
    {f' : X → N'} (hf' : IsOpenEmbedding f') {col' : κ' → Canon.Torus × Ico (0 : ℝ) 1 → N'}
    (hcol' : ∀ l, IsOpenEmbedding (col' l))
    (hdisj' : Pairwise fun l l' => Disjoint (range (col' l)) (range (col' l')))
    (hrange' : range f' = (⋃ l, range fun z => col' l (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ)
    {K : Set X} (hK : IsCompact K) :
    ∃ Φ : N ≃ₜ N', (∀ y ∈ K, Φ (f y) = f' y) ∧ Φ '' (range f)ᶜ = (range f')ᶜ := by
  obtain ⟨T, hT, hKT⟩ := exists_forall_notMem_deep hc hK
  obtain ⟨M₀, e, H, -, -, -⟩ :=
    hc.exists_isHoroballTruncationBy (fun _ => T + 2) fun _ => by linarith
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  have := H.compactSpace
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  let c : Fin k → ℝ := fun i => max (η i) (T + 1) + (T + 2 - max (η i) (T + 1)) / 2
  have hc₁ : ∀ i, η i < c i ∧ T < c i ∧ c i < T + 2 := fun i => by
    have h1 : max (η i) (T + 1) < T + 2 := max_lt (hE.eta_lt i) (by linarith)
    have h2 := le_max_left (η i) (T + 1)
    have h3 := le_max_right (η i) (T + 1)
    exact ⟨by simp only [c]; linarith, by simp only [c]; linarith, by simp only [c]; linarith⟩
  -- the compact set is below the heights
  have hlowK : ∀ y ∈ K, S.otherHomeomorph y ∉ ⋃ i, E i '' {q | c i < q.2} := by
    intro y hy hmem
    obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 hmem
    obtain ⟨v, hv⟩ := Canon.UpperHalfSpace3.Gaussian.isOpenQuotientMap_torusExp.surjective q.1
    let p : UpperHalfSpace := UpperHalfSpace.mk ((v.1 : ℂ) * β i + (v.2 : ℂ) * α i) q.2
      ((hE.eta_pos i).trans ((hc₁ i).1.trans hq))
    have hE' := hE.apply_eq i v.1 v.2 (UpperHalfSpace.toOther p) ((hc₁ i).1.trans hq) rfl
    rw [← UpperHalfSpace.toOther_smul, ← S.otherHomeomorph_proj] at hE'
    have hq' : q = ((Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2)), q.2) :=
      Prod.ext hv.symm rfl
    have : S.proj (g i • p) = y :=
      S.otherHomeomorph.injective (hE'.symm.trans ((congrArg (E i) hq'.symm).trans hqy))
    exact hKT i p ((hc₁ i).2.1.trans hq) (this ▸ hy)
  have hrangeK : ∀ y ∈ K, S.otherHomeomorph y ∈ range (Subtype.val : M₀ → _) := fun y hy => by
    rw [hE.range_eq]
    exact fun hm => hlowK y hy (iUnion_mono (fun i => image_mono fun q hq =>
      lt_trans (hc₁ i).2.2 hq) hm)
  -- the truncation maps to both
  obtain ⟨Φ, hΦK, hΦr⟩ := exists_homeomorph_core H hE (fun i => (hc₁ i).1)
    (fun i => (hc₁ i).2.2) hlowK hf hcol hdisj hrange
  obtain ⟨Φ', hΦK', hΦr'⟩ := exists_homeomorph_core H hE (fun i => (hc₁ i).1)
    (fun i => (hc₁ i).2.2) hlowK hf' hcol' hdisj' hrange'
  refine ⟨Φ.symm.trans Φ', fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hrangeK y hy
    rw [← hΦK x y hy hx]
    exact (congrArg Φ' (Φ.symm_apply_apply x)).trans (hΦK' x y hy hx)
  · ext z
    obtain ⟨x, rfl⟩ := (Φ.symm.trans Φ').surjective z
    rw [(Φ.symm.trans Φ').injective.mem_set_image, mem_compl_iff, mem_compl_iff]
    show ¬x ∈ range f ↔ ¬Φ' (Φ.symm x) ∈ range f'
    rw [hΦr', ← hΦr, Φ.apply_symm_apply]

end LowDimensionalTopology.Tower
