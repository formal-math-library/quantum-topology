/-
Small regular perturbations without parameters exist.
-/
import Canon.Lemmas.BareCurves.LimitComponents
import Canon.Lemmas.BareCurves.PathRoom
import Canon.Lemmas.BareCurves.Static.RegularLevel

/-!
# Small regular perturbations exist

The solutions of a perturbation become regular level by level, from the largest Euler characteristic
on.

## Main results

* `BareCurves.exists_notMem_range`: holomorphic curves leave the threefold.
* `BareCurves.exists_isRegularNear`: **small regular perturbations exist**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Holomorphic curves leave the threefold** in each open set. -/
theorem exists_notMem_range (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {u : BareMap (range i)} (hu : u.IsHolomorphic fun _ => J)
    {U : Set u.carrier} (hU : IsOpen U) (hne : U.Nonempty) : ∃ q ∈ U, u.toFun q ∉ range i := by
  by_contra! h
  obtain ⟨p, hpU, hp⟩ := ((𝓡∂ 2).dense_interior (M := u.carrier)).inter_open_nonempty U hU hne
  have := u.neBot_punctured p
  obtain ⟨q, hq, hqU⟩ := ((eventually_injective_curveDeriv_of_isHolomorphic (J' := fun _ => J)
    (fun p a => DFunLike.congr_fun (hJ.comp_self _) a) (hJ.contMDiff.comp hu.1) hu hp).and
      (nhdsWithin_le_nhds (hU.mem_nhds hpU))).exists
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)) ≠ 0 := fun h1 => by
    have h2 := hq (h1.trans (map_zero _).symm)
    simpa using congrArg (· 1) h2
  have h2 := hσ _ _ h1
  rw [← hu.2 q] at h2
  exact h2.ne' (apply_mfderiv_of_eventually_mem_range hi hu.1
    (mem_of_superset (hU.mem_nhds hqU) h) _ _)

variable {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {w : X → V'}
  {K : Set X} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {a ε₀ : ℝ}

/-- **Small regular perturbations exist**, with support in an open set that all components of the
holomorphic curves meet. -/
theorem exists_isRegularNear (hcl : IsSpinTest closes) {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ w) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : IsConfined σ J 𝒜 n K a ε₀) {O : Set X} (hO : IsOpen O)
    (hO' : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) →
        ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ O, IsCompact C ∧ ∀ t u k p, ∀ x ∉ C, Λ.branch t u k p x = J x) ∧
      ∀ u ∈ Λ.solutions 𝒜 n (), IsClean E u ∧ IsRegularNear closes Λ u := by
  have := hw.isEmbedding.t2Space
  have := hw.isEmbedding.secondCountableTopology
  have := ChartedSpace.locallyCompactSpace E X
  -- a compact part of `O` off the threefold
  obtain ⟨C, hCO, hC, ε₁, hε₁, h₁⟩ := exists_isClosed_forall_exists_mem hw hJ hσ hi hc hK hε₀ hA
    (hO.sdiff hc) fun u hu hn hcl p => by
      obtain ⟨q, hq, hqO⟩ := hO' u hu hn hcl p
      obtain ⟨r, ⟨hr, hrO⟩, hri⟩ := exists_notMem_range hJ hσ hi hu
        ((BorderedRiemannSurface.isOpen_connectedComponent p).inter
          (hO.preimage u.continuous_toFun)) ⟨q, hq, hqO⟩
      exact ⟨r, hr, hrO, hri⟩
  obtain ⟨g, hgC, hgO, hg, hg01⟩ := exists_continuous_one_zero_of_isCompact (hK.inter_left hC)
    (hO.sdiff hc).isClosed_compl (disjoint_compl_right_iff_subset.2 (inter_subset_left.trans hCO))
  have hgK {s : ℝ} (hs : 0 < s) : IsCompact (g ⁻¹' Ici s) := hg.isCompact.of_isClosed_subset
    (isClosed_Ici.preimage g.continuous) fun x hx => subset_tsupport _ (hs.trans_le hx).ne'
  have hgi {s : ℝ} (hs : 0 < s) : g ⁻¹' Ici s ⊆ O \ range i := fun x hx =>
    by_contra fun h => (hs.trans_le hx).ne' (hgO h)
  have hgm (s : ℝ) : g ⁻¹' Ioi s ⊆ g ⁻¹' Ici s := preimage_mono Ioi_subset_Ici_self
  -- the Euler characteristics of the curves are bounded
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_exists_le_nearby hw hJ hσ hi hc hK hε₀ hA
  let Λ₀ := constFamily (range i) hJ hσ
  have hΛ₀ (δ : ℝ) : Λ₀.IsSmall δ := fun _ _ _ _ x => isWithin_self hσ δ x (J x)
  have hfin : ((fun u : BareMap (range i) => eulerCharacteristic u.carrier) ''
      Λ₀.solutions 𝒜 n ()).Finite := by
    by_contra hfin
    obtain ⟨l, hlS, hl⟩ := exists_ultrafilter_of_infinite hfin
    obtain ⟨u, -, hlu⟩ := h₂ Λ₀ (hΛ₀ _) l hlS
    obtain ⟨v, hv, ⟨⟨k, hk⟩, hn, hcl⟩, hv'⟩ := l.nonempty_of_mem
      (inter_mem (hlu (eventually_eulerCharacteristic_le hw hJ hσ hi hc hK u)) (inter_mem hlS
        ((eventually_all_finite (finite_Icc n (eulerCharacteristic u.carrier))).2 fun y _ => hl y)))
    exact hv' _ ⟨hn, hv (hA v _ (fun p => hΛ₀ ε₀ () v k p _) hk hn hcl).1⟩ rfl
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have key (k : ℕ) : ∀ m, n ≤ m → N < m + k → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ ε > 0,
      ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
        (∀ t u k p, ∀ x ∉ g ⁻¹' Ioi s, Λ.branch t u k p x = J x) ∧
        ∀ u ∈ Λ.solutions 𝒜 m (), IsClean E u ∧ IsRegularNear closes Λ u := by
    induction k with
    | zero =>
      refine fun m hm hNm s _ ε _ => ⟨Λ₀, hΛ₀ ε, fun _ _ _ _ _ _ => rfl, fun u hu => ?_⟩
      have h3 := hN (mem_image_of_mem _ ⟨hu.1, hm.trans hu.2.1, hu.2.2⟩)
      have h4 := hu.2.1
      omega
    | succ k ih =>
      intro m hm hNm s hs ε hε
      have hOu (u : BareMap (range i)) (J' : u.carrier → EndoField E X)
          (hu : IsCurveWithin (fun _ : Unit => σ) (fun _ => J) 𝒜 n univ (min ε₀ ε₁) () u J') (p) :
          ∃ q ∈ connectedComponent p, u.toFun q ∈ g ⁻¹' Ioi s := by
        obtain ⟨q, hq, hqC⟩ := h₁ u J' hu.comp_self (fun p => isWithin_mono hσ
          (lt_min hε₀ hε₁).le (min_le_right _ _) (hu.isWithin p)) hu.isHolomorphic
          hu.le_eulerCharacteristic hu.exists_hasClass p
        have hqK := (hA u J' (fun p => isWithin_mono hσ (lt_min hε₀ hε₁).le (min_le_left _ _)
          (hu.isWithin p)) hu.isHolomorphic hu.le_eulerCharacteristic hu.exists_hasClass).1 q
        exact ⟨q, hq, hs.2.trans_eq (hgC ⟨interior_subset hqC, hqK⟩).symm⟩
      obtain ⟨δ, hδ, h⟩ := exists_forall_isRegularLevel hcl hw hJ hσ hi hc hΩ hK hε₀ hA
        (isOpen_Ioi.preimage g.continuous)
        (disjoint_sdiff_left.mono_left ((hgm s).trans (hgi hs.1))) (lt_min hε₀ hε₁) hOu hε
      obtain ⟨Λ, hΛ, hΛO, hsol⟩ := ih (m + 1) (by omega) (by push_cast at hNm; omega) ((s + 1) / 2)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ δ hδ
      exact h Λ hΛ (g ⁻¹' Ici ((s + 1) / 2)) (preimage_mono (Ici_subset_Ioi.2 (by linarith [hs.2])))
        (isClosed_Ici.preimage g.continuous) (fun t u k p x hx => hΛO t u k p x fun h =>
          hx (hgm _ h)) m hm hsol
  obtain ⟨Λ, hΛ, hΛg, hsol⟩ := key (N - n + 1).toNat n le_rfl (by omega) (1 / 2) (by norm_num) ε hε
  exact ⟨Λ, hΛ, ⟨_, (hgi one_half_pos).trans sdiff_subset, hgK one_half_pos, fun t u k p x hx =>
    hΛg t u k p x fun h => hx (hgm _ h)⟩, hsol⟩

end BareCurves
