/-
Isotopic slab tangles are carried onto one another by motions supported in the open slab.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Main
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopy extension for slab tangles

A family of tangles, uniformly vertical near the ends, moves only a compact part of the open slab
off the fixed lines.  A field of displacements cut off outside a slightly larger compact part
carries each member onto the nearby ones, so a compactly supported isotopy of the open slab off
the fixed lines carries the first tangle onto the last.

## Main results

* `Canon.SlabTangle.IsIsotopic.exists_supportedIsotopy`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology NNReal

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- A displacement that is small, zero at time zero and zero outside a compact set is a supported
isotopy. -/
theorem exists_supportedIsotopy_of_displacement {X : ℝ × V → V} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ s x, ‖fderiv ℝ (fun y => X (s, y)) x‖ ≤ 1 / 2) (h0 : ∀ x, X (0, x) = 0)
    {C : Set V} (hC : IsCompact C) (hXC : ∀ s, ∀ x ∉ C, X (s, x) = 0) :
    ∃ ψ : _root_.Clasper.SupportedIsotopy (𝓡 3) V, ψ.support = C ∧
      ∀ s x, ψ.toFun s x = x + X (s, x) := by
  obtain ⟨T, hT⟩ := exists_motion_of_displacement hX hsmall h0
  exact ⟨{
    toFun := T.toFun
    invFun := T.invFun
    support := C
    left_inv := T.left_inv
    right_inv := T.right_inv
    contMDiff_toFun := T.contMDiff_toFun
    contMDiff_invFun := T.contMDiff_invFun
    map_zero := T.zero
    isCompact_support := hC
    support_subset_interior := fun _ _ => BoundarylessManifold.isInteriorPoint
    fixed := fun s x hx => by rw [hT, hXC s x hx, add_zero] }, rfl, hT⟩

/-- A smooth function on space is one on a compact part of an open set and zero off a larger
compact part. -/
theorem exists_cutoff {K O : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (φ : V → ℝ) (C : Set V), ContDiff ℝ ∞ φ ∧ IsCompact C ∧ C ⊆ O ∧
      (∀ x ∉ C, φ x = 0) ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, V)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_left.2 fun x hx hxK => hx (hKC hxK))
  exact ⟨f, C, f.contMDiff.contDiff, hC, hCO, fun x hx => h0 fun hi => hx (interior_subset hi),
    fun x hx => h1 hx⟩

/-- **Isotopy extension.**  An isotopy of tangles is the effect of an isotopy of space supported
in a compact part of the open slab off the fixed lines. -/
theorem IsIsotopic.exists_supportedIsotopy {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') :
    ∃ ψ : _root_.Clasper.SupportedIsotopy (𝓡 3) V, ψ.support ⊆ slabDomain n h ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ψ.toFun 1 (γ.toFun i t) = γ'.toFun i t := by
  obtain ⟨Ψ, hΨ, ⟨δ₀, hδ₀, hv₀⟩, hends⟩ := hi.joined
  obtain ⟨δ, hδ, hδ2, hv⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
      ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t] :=
    ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), min_le_right _ _, fun u i t ht =>
      hv₀ u i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
        fun h => by linarith [min_le_left δ₀ (1 / 2)])⟩
  set σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set c : Fin n → ℝ → ℝ → V := fun i s t => (Ψ (σ s)).toFun i t
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c i p.1 p.2 := fun i =>
    (hΨ i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  -- the part of the slab that moves
  set K : Set V := ⋃ i : Fin n,
    (fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) '' (Icc 0 1 ×ˢ Icc (δ / 2) (1 - δ / 2))
  have hKc : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hΨ i).continuous
  have hKO : K ⊆ slabDomain n h := iUnion_subset fun i => by
    rintro _ ⟨q, hq, rfl⟩
    exact (Ψ q.1).mem_slabDomain i ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨φ, C, hφ, hC, hCO, hφ0, hφ1⟩ := exists_cutoff hKc (isOpen_slabDomain n h) hKO
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : V)
  let Rel : ℝ → ℝ → Prop := fun s s' => ∃ ψ : _root_.Clasper.SupportedIsotopy (𝓡 3) V,
    ψ.support ⊆ slabDomain n h ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ψ.toFun 1 (c i s t) = c i s' t
  have hlocal : ∀ s₀, ∃ ε > 0, ∀ s', |s' - s₀| < ε → Rel s₀ s' := by
    intro s₀
    have hsep : ∀ i, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ Icc (0 : ℝ) 1,
        c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t := by
      intro i t₁ ht₁ ε hε
      set A : Set V := ⋃ i', c i' s₀ '' {t' ∈ Icc (0 : ℝ) 1 | i' = i → ε ≤ |t' - t₁|}
      have hA : IsClosed A := by
        refine (isCompact_iUnion fun i' => ?_).isClosed
        refine IsCompact.image (isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _))
          ((Ψ (σ s₀)).smooth i').continuous
        by_cases hii : i' = i
        · simp only [hii, true_imp_iff]
          exact isClosed_Icc.inter
            (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
        · simp only [hii, false_imp_iff, and_true]
          exact isClosed_Icc
      have hnot : c i s₀ t₁ ∉ A := by
        intro hm
        obtain ⟨i', t', ⟨ht', himp⟩, e⟩ := mem_iUnion.1 hm
        obtain ⟨rfl, rfl⟩ := (Ψ (σ s₀)).injective i' i t' ht' t₁ ht₁ e
        have := himp rfl
        simp at this
        linarith
      refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hnot, fun i' t' ht' hm => ?_⟩
      by_cases hii : i' = i ∧ |t' - t₁| < ε
      · exact ⟨t', hii.2, fun s => by rw [hii.1]⟩
      · have : c i' s₀ t' ∈ A := mem_iUnion.2 ⟨i', t', ⟨ht', fun h => not_lt.1 fun hlt =>
          hii ⟨h, hlt⟩⟩, rfl⟩
        exact absurd this hm
    obtain ⟨g, hg, hg0, -, hgc, -⟩ := IsotopyExtension.exists_displacement_field (∅ : Set V)
      (fun _ : Fin n => Icc (0 : ℝ) 1) c s₀ hc
      (isCompact_iUnion fun i => isCompact_Icc.image ((Ψ (σ s₀)).smooth i).continuous) hsep
      fun i t ht => .inl ⟨(Ψ (σ s₀)).deriv_ne_zero i t ht, by simp⟩
    set g' : ℝ × V → V := fun p => φ p.2 • g p with hg'
    have hg's : ContDiff ℝ ∞ g' := (hφ.comp contDiff_snd).smul hg
    have hg'C : ∀ s, ∀ x ∉ C, g' (s, x) = 0 := fun s x hx => by simp [hg', hφ0 x hx]
    obtain ⟨ε, hε, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg's
      (s₀ := s₀) (fun x => by simp [hg', hg0]) (R := R) (fun s x hx => hg'C s x fun hm => by
        have := hR hm
        rw [Metric.mem_ball, dist_zero_right] at this
        linarith) (η := 1 / 2) (by norm_num)
    refine ⟨ε, hε, fun s' hs' => ?_⟩
    set τ : ℝ → ℝ := fun u => s₀ + σ u * (s' - s₀)
    have hτε : ∀ u, |τ u - s₀| < ε := fun u => by
      rw [show τ u - s₀ = σ u * (s' - s₀) by simp [τ], abs_mul, abs_of_nonneg (hσ u).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hσ u).2) hs'
    obtain ⟨ψ, hψC, hψ⟩ := exists_supportedIsotopy_of_displacement
      (X := fun p => g' (τ p.1, p.2))
      (hg's.comp (((contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).comp
        contDiff_fst).prodMk contDiff_snd))
      (fun u x => by simpa using NNReal.coe_le_coe.2 (hsmall (τ u) (hτε u) x))
      (fun x => by simp [hg', τ, σ, hg0, Real.smoothTransition.zero]) hC fun u => hg'C (τ u)
    refine ⟨ψ, hψC ▸ hCO, fun i t ht => ?_⟩
    rw [hψ]
    show _ + φ _ • g (τ 1, _) = _
    rw [show τ 1 = s' by simp [τ, σ, Real.smoothTransition.one], hgc s' i t ht]
    by_cases hm : t < δ ∨ 1 - δ < t
    · simp [c, hv _ i t hm]
    · rw [not_or, not_lt, not_lt] at hm
      rw [hφ1 _ (mem_iUnion.2 ⟨i, (σ s₀, t), ⟨hσ s₀, by linarith [hm.1], by linarith [hm.2]⟩, rfl⟩),
        one_smul, add_sub_cancel]
  have hrefl : ∀ s, Rel s s := fun s =>
    ⟨_root_.Clasper.SupportedIsotopy.refl, empty_subset _, fun _ _ _ => rfl⟩
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨ψ, hψ, h1⟩
    exact ⟨ψ.symm, hψ, fun i t ht => by rw [← h1 i t ht]; exact ψ.left_inv 1 _⟩
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨ψ, hψ, h1⟩ ⟨φ, hφ, h2⟩
    exact ⟨ψ.trans φ, union_subset hψ hφ, fun i t ht => by
      simp only [_root_.Clasper.SupportedIsotopy.trans_toFun, h1 i t ht, h2 i t ht]⟩
  have hloc : IsLocallyConstant fun s => Rel 0 s := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    obtain ⟨ε, hε, hl⟩ := hlocal s₀
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact propext ⟨fun h => htrans _ _ _ h (hsymm _ _ (hl s hs)),
      fun h => htrans _ _ _ h (hl s hs)⟩
  obtain ⟨ψ, hψ, h1⟩ := (hloc.apply_eq_of_preconnectedSpace 0 1).mp (hrefl 0)
  refine ⟨ψ, hψ, fun i t ht => ?_⟩
  have := h1 i t ht
  simp only [c, σ, Real.smoothTransition.zero, Real.smoothTransition.one] at this
  rwa [(hends i t ht).1, (hends i t ht).2] at this

end Canon.SlabTangle
