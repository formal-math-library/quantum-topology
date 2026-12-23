/-
A Seifert fibred piece at the boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertFarSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertInjective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertOneTorus
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertProduct

/-!
# A Seifert fibred piece at the boundary torus

A manifold which is not Seifert fibred, whose piece at the boundary torus is Seifert fibred and
whose far sides bound their cyclic slopes, has no two cyclic fillings at distance at least two.
Along a band to another torus of the piece both slopes cross the band once, since a slope which
crosses more often leaves every torus injective, and then there is no further torus, since a
second band would do the same.  With one far side the compressing slopes are too far apart.

## Main results

* `Manifold3.CyclicSurgery.false_of_seifertPiece`
-/

noncomputable section

open Set Topology Function Multiplicative
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {TM : BoundaryTori M 1}
  {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [CompactSpace P]
  [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P]
  {k : ℕ} {T : BoundaryTori P (k + 1)}

omit [CompactSpace P] [IsManifold (𝓡∂ 3) ∞ P] in
/-- **A Seifert fibred piece at the boundary torus** allows no two cyclic slopes at distance at
least two. -/
theorem false_of_seifertPiece (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hM : IsEmpty (SeifertFibration M)) (hP : IsToralPiece P) (SP : SeifertFibration P)
    (S : TorusSplit TM T) (hk : 1 ≤ k)
    (hfar : ∀ i, IsToralPiece (S.far i) ∧
      Canon.manifoldBoundary 3 (S.far i) = range (S.farTorus i) ∧
      BoundsCyclicSlopes (S.far i) (S.farTorus i))
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (hΔ : 2 ≤ slopeDistance r₁ r₂) {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (TM.torus 0))
      (fun _ => TM.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (TM.torus 0))
      (fun _ => TM.curve 0 r₂.1 r₂.2) W₂)
    (w₁ : W₁) (w₂ : W₂) (hc₁ : IsCyclic (FundamentalGroup W₁ w₁))
    (hc₂ : IsCyclic (FundamentalGroup W₂ w₂)) : False := by
  obtain ⟨v₀, -, hbands⟩ := exists_bandSplittings hP SP T
  choose GA hGA ι t h g w₀ v w γ hs hb₀ hb hU₀v hU₀w hUv hUw hothers using hbands
  set U₀ := torusClassHom (boundaryTorusMap T 0)
  have hfill : ∀ r, r = r₁ ∨ r = r₂ → IsCoprime r.1 r.2 ∧
      ∃ (W : Type) (_ : TopologicalSpace W) (w : W),
        IsDehnFilling M (fun _ : Unit => range (TM.torus 0)) (fun _ => TM.curve 0 r.1 r.2) W ∧
          IsCyclic (FundamentalGroup W w) := by
    rintro r (rfl | rfl)
    exacts [⟨h₁, W₁, inferInstance, w₁, hW₁, hc₁⟩, ⟨h₂, W₂, inferInstance, w₂, hW₂, hc₂⟩]
  have hinjfar : ∀ i x, Injective (FundamentalGroup.map (S.farTorus i) x) := fun i =>
    injective_map_of_isToralPiece (hfar i).1 (.of_comp (S.farTorus i).continuous
      continuous_subtype_val ((S.isOpenEmbedding_collar i).isEmbedding.comp
        (isEmbedding_prodMkLeft (0 : ℝ)))) (hfar i).2.1
  -- no torus stays injective
  have hnot : ∀ r, r = r₁ ∨ r = r₂ → ¬ ∀ j : Fin k,
      ∃ (K : Type) (_ : Group K) (Φ : FundamentalGroup P (boundaryTorusMap T 0 (1, 1)) →* K),
        Φ (U₀ (ofAdd r)) = 1 ∧ Injective (Φ.comp (boundaryClassHom T j.succ (γ j))) := by
    intro r hr hall
    obtain ⟨hr', W, _, w', hW, hWc⟩ := hfill r hr
    exact S.not_isCyclic_filling_of_injective hk hinjfar hr' (fun j => by
      obtain ⟨K, _, Φ, h₀, hinj⟩ := hall j
      exact ⟨K, inferInstance, Φ, γ j, h₀, hinj⟩) hW w' hWc
  -- the complement adds to the tori
  have hg : ∀ j, g j ∉ Subgroup.zpowers (h j) := fun j hgj => by
    rcases S.boundsCyclicSlopes_of_boundary_groups hor hP (fun i => (hfar i).2.2) j (γ j)
      (range_eq_range_of_mem_zpowers hgj (hb₀ j) (hU₀v j) (hU₀w j) (hb j) (hUv j) (hUw j))
      r₁ r₂ h₁ h₂ W₁ W₂ hW₁ hW₂ w₁ w₂ hc₁ hc₂ with hle | hS
    · omega
    · exact not_isEmpty_iff.2 hS hM
  -- both slopes cross once
  have hle : ∀ r, r = r₁ ∨ r = r₂ → slopeDistance v₀ r ≤ 1 := fun r hr => by
    by_contra hlt
    exact hnot r hr fun j => (hs j).exists_injective_of_two_le (hg j) (hb₀ j) (hU₀v j) (hU₀w j)
      (hb j) (hUv j) (hUw j) (hfill r hr).1 (by omega)
  let j₀ : Fin k := ⟨0, hk⟩
  have hone : ∀ r r', IsCoprime r.1 r.2 → slopeDistance v₀ r = 0 →
      slopeDistance r r' = slopeDistance v₀ r' := fun r r' hr h0 => by
    obtain ⟨a, n, hn, -, rfl⟩ := exists_zpow_mul_zpow_eq U₀ (hb₀ j₀) r
    obtain rfl : n = 0 := Int.natAbs_eq_zero.1 (hn.trans h0)
    simp only [zero_smul, add_zero] at hr ⊢
    have ha : a.natAbs = 1 := Int.natAbs_of_isUnit (hr.isUnit_of_dvd'
      ⟨v₀.1, by simp⟩ ⟨v₀.2, by simp⟩)
    show (a • v₀.1 * r'.2 - a • v₀.2 * r'.1).natAbs = (v₀.1 * r'.2 - v₀.2 * r'.1).natAbs
    rw [smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, ← mul_sub, Int.natAbs_mul, ha, one_mul]
  have hd : ∀ r, r = r₁ ∨ r = r₂ → slopeDistance v₀ r = 1 := fun r hr => by
    have hcomm : slopeDistance r₂ r₁ = slopeDistance r₁ r₂ := by
      show Int.natAbs _ = Int.natAbs _
      rw [← Int.natAbs_neg]
      congr 1
      ring
    have h' := hle r hr
    by_contra hne
    rcases hr with rfl | rfl
    · have := hone r r₂ h₁ (by omega)
      have := hle r₂ (.inr rfl)
      omega
    · have := hone r r₁ h₂ (by omega)
      have := hle r₁ (.inl rfl)
      omega
  choose cr hcr hcrt using fun j => (hs j).exists_crossing
  have hcrι : ∀ j a, cr j (ι j a) = 1 := fun j a => DFunLike.congr_fun (hcr j) a
  -- there is no further torus
  have hsingle : ∀ l, l = j₀ := by
    by_contra hne
    obtain ⟨l₁, hl₁⟩ := not_forall.1 hne
    refine hnot r₁ (.inl rfl) fun j => ?_
    obtain ⟨l, hl⟩ : ∃ l, l ≠ j := by
      by_cases hj : j = j₀
      · exact ⟨l₁, hj ▸ hl₁⟩
      · exact ⟨j₀, Ne.symm hj⟩
    have hd₁ := hd r₁ (.inl rfl)
    obtain ⟨a, d, hd', hU, -⟩ := exists_zpow_mul_zpow_eq U₀ (hb₀ j) r₁
    obtain ⟨a', d', hdl, hU', -⟩ := exists_zpow_mul_zpow_eq U₀ (hb₀ l) r₁
    let ζ := ((zpowGroupHom d').comp (cr j)) * ((zpowGroupHom (-d)).comp (cr l))
    have hζ : ∀ z, ζ z = cr j z ^ d' * cr l z ^ (-d) := fun z => rfl
    have hlh : cr l (ι j (h j)) = 1 := by rw [← hU₀v j, hU₀v l, hcrι]
    refine (hs j).exists_injective_of_hom (hb₀ j) (hU₀v j) (hU₀w j) (hb j) (hUv j) (hUw j) hd₁ ζ
      ?_ ?_ ?_
    · rw [hζ, hcrι, hlh, one_zpow, one_zpow, one_mul]
    · rw [hζ]
      conv_lhs => arg 2; rw [hU', hU₀v l, hU₀w l]
      rw [hU, hU₀v j, hU₀w j]
      simp only [map_mul, map_zpow, hcrι, hcrt, one_zpow, one_mul]
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show d * d' + d' * -d = 0 by ring, zpow_zero]
    · obtain ⟨δ, hδ⟩ := hothers l j.succ (Fin.succ_ne_zero j)
        fun e => hl (Fin.succ_injective _ e).symm
      obtain ⟨b, hb'⟩ := hδ (ofAdd (w j))
      have hw' : cr l (ι j (g j) * t j) = 1 := by
        rw [← hUw j, map_boundaryClassHom_eq T j.succ (γ j) δ (cr l), ← hb', hcrι]
      rw [hζ, hw', map_mul, hcrι, hcrt, one_mul, one_zpow, mul_one]
      intro h0
      have h0' := congrArg Multiplicative.toAdd h0
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at h0'
      have := hdl.trans hd₁
      omega
  -- one far side
  have hr : ∀ i : Fin 2, ![r₁, r₂] i = r₁ ∨ ![r₁, r₂] i = r₂ := fun i => by
    fin_cases i <;> simp
  refine S.false_of_one_far_side hor j₀ hsingle (hfar j₀).1 (hfar j₀).2.1 (hfar j₀).2.2
    (fun SX => by
      obtain ⟨_, _, -, horX, _, _, -⟩ :=
        (S.isTorusCut_near j₀).exists_boundaryTori_right hor TM (S.range_torus_subset_near j₀)
      exact exists_slope_cyclic_dist_le horX (hfar j₀).1 SX _
        (.of_comp (S.farTorus j₀).continuous continuous_subtype_val
          ((S.isOpenEmbedding_collar j₀).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))))
        (hfar j₀).2.1) (γ j₀)
    (cr j₀) (hb₀ j₀) (hb j₀) (by rw [hU₀v j₀, hcrι]) (by rw [hU₀w j₀, hcrt])
    (by rw [hUv j₀, hcrι]) (by rw [hUw j₀, map_mul, hcrι, hcrt, one_mul]) (r := ![r₁, r₂])
    (fun i => (hfill _ (hr i)).1) (fun i => hd _ (hr i)) hΔ (fun i => ?_)
    fun i => (hfill _ (hr i)).2
  obtain ⟨Φ, hΦr, hΦv, hΦc⟩ := (hs j₀).two_le_slopeDistance_of_retraction (hg j₀) (hb₀ j₀)
    (hU₀v j₀) (hU₀w j₀) (hb j₀) (hUv j₀) (hUw j₀) (hd _ (hr i))
  exact ⟨GA j₀, hGA j₀, Φ, hΦr, hΦv, hΦc⟩

end Manifold3.CyclicSurgery
