/-
A surface in normal position moved along the field of a diagram.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Crossings
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Diagram

/-!
# Moving a surface in normal position along the field

A diffeomorphism that fixes the boundary carries a product neighbourhood of a decomposing surface
to one, and one that moves points along the field of a diagram carries a surface in normal
position over a region to one in normal position over the same region.

## Main results

* `Sutured.Nice.isDecomposingTube_comp`: the moved product neighbourhood.
* `Sutured.Nice.MovesAlong.isAdaptedTo`: the moved surface is in normal position.
* `Sutured.Nice.crossedOnce_of_isAdaptedTo`: normal position gives single crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} {S : DecomposingSurface γ}

/-- The image of the product neighbourhood of a surface by a diffeomorphism that fixes the
boundary is one. -/
theorem isDecomposingTube_comp (hT : γ.tori = ∅)
    (hg : ∀ z ∈ (𝓡∂ 3).boundary M, g z = z) :
    IsDecomposingTube γ fun p => g (S.tube p) := by
  obtain ⟨hs, ho, hd, hb, -, hfib, harc⟩ := S.isDecomposingTube
  have hiff : ∀ z, g z ∈ (𝓡∂ 3).boundary M ↔ z ∈ (𝓡∂ 3).boundary M := fun z =>
    ⟨fun h => (g.injective (hg _ h) : g z = z) ▸ h, fun h => (hg z h).symm ▸ h⟩
  have htrace : ∀ A ⊆ (𝓡∂ 3).boundary M,
      (fun p => g (S.tube p)) '' {p | p.2 = 0} ∩ A = S.tube '' {p | p.2 = 0} ∩ A := fun A hA => by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      beta_reduce at hy ⊢
      have hfix : g (S.tube p) = S.tube p := hg _ ((hiff _).1 (hA hy))
      rw [hfix] at hy ⊢
      exact ⟨⟨p, hp, rfl⟩, hy⟩
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      exact ⟨⟨p, hp, hg _ (hA hy)⟩, hy⟩
  refine ⟨g.contMDiff.comp hs, g.toHomeomorph.isOpenEmbedding.comp ho, fun p => ?_,
    fun p => (hiff _).trans (hb p), ?_, fun x hx t ht => ?_, fun i y hy => ?_⟩
  · rw [show (fun p => g (S.tube p)) = g ∘ S.tube from rfl,
      mfderiv_comp p (g.mdifferentiable (by simp) _) ((hs p).mdifferentiableAt (by simp))]
    exact ((g.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hd p)
  · rw [hT]
    intro y hy
    exact absurd hy.2 (notMem_empty y)
  · beta_reduce
    rw [hg _ ((hb (x, t)).2 hx), hg _ ((hb (x, 0)).2 hx)]
    exact hfib x hx t ht
  · have hA : γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ⊆ (𝓡∂ 3).boundary M :=
      (image_subset_range _ _).trans (γ.collar_subset i)
    rw [htrace _ hA] at hy ⊢
    refine (harc i y hy).imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x z hx => ?_⟩
    obtain ⟨⟨p, hp, hpe⟩, hpA⟩ := connectedComponentIn_subset _ _ hx
    have hxb : g (S.tube (x, 0)) ∈ (𝓡∂ 3).boundary M := hA hpA
    have hxb' : x ∈ (𝓡∂ 2).boundary S.Surface := (hb (x, 0)).1 ((hiff _).1 hxb)
    beta_reduce at hx ⊢
    rw [hg _ ((hb (x, 0)).2 hxb')] at hx
    obtain ⟨ε, hε, hε'⟩ := h3 x z hx
    exact ⟨ε, hε, fun t ht => by rw [hg _ ((hb (x, t)).2 hxb')]; exact hε' t ht⟩

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}

/-- A surface in normal position is crossed once by the trajectories through the interior of its
region. -/
theorem crossedOnce_of_isAdaptedTo (ha : D.IsAdaptedTo C S) :
    CrossedOnce D.field D.height D.inclusion S (interior C.region) where
  field := isHeightField_diagram D
  level := isLevel_diagram D
  isOpen := isOpen_interior
  exists_path := ha.exists_trajectory
  existsUnique := ha.existsUnique_crossing
  eq_of_mem := ha.eq_of_mem_carrier

/-- **Moved along the field a surface stays in normal position.** -/
theorem MovesAlong.isAdaptedTo (hg : MovesAlong D.field g) (ha : D.IsAdaptedTo C S)
    (h : IsDecomposingTube γ fun p => g (S.tube p)) :
    D.IsAdaptedTo C (S.withTube _ h) := by
  have hfield := isHeightField_diagram D
  have hlev := isLevel_diagram D
  have hcar : ∀ {q}, q ∈ (S.withTube _ h).carrier ↔ g.symm q ∈ S.carrier := fun {q} => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      show g.symm (g (S.tube p)) ∈ S.carrier
      rw [g.symm_apply_apply]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, by show g (S.tube p) = q; rw [he, g.apply_symm_apply]⟩
  have hint : ∀ {q}, g.symm q ∈ (𝓡∂ 3).interior M ↔ q ∈ (𝓡∂ 3).interior M := fun {q} =>
    hg.symm.mem_interior_iff q
  have hbdry : ∀ {q}, q ∈ S.carrier → q ∈ (𝓡∂ 3).boundary M → q ∈ (S.withTube _ h).carrier :=
    fun {q} hq hb => hcar.2 (by rwa [hg.symm.eq_of_boundary q hb])
  refine ⟨ha.frontier_eq, ha.closure_interior, ha.disjoint_lower, ha.disjoint_upper,
    ha.nonempty_boundary, fun q hq => ?_, fun p hp => ?_, fun x p hp t ht hx => ?_,
    fun p hp => ?_, fun p hp => ?_, fun c a b hab hc hca hcb => ?_, ha.edge_reaches,
    ha.edge_smooth⟩
  · obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory _ ⟨hcar.1 hq.1, hint.2 hq.2⟩
    obtain ⟨t', ht'⟩ := hg.mem_path_image hfield (ι := D.inclusion) ht
    rw [g.apply_symm_apply] at ht'
    exact ⟨p, hp, t', ht'⟩
  · obtain ⟨⟨t, q⟩, ⟨ht, hq⟩, hu⟩ := ha.existsUnique_crossing p hp
    obtain ⟨t', ht'⟩ := hg.mem_path_image hfield (ι := D.inclusion) ht
    refine ⟨(t', g q), ⟨ht', hcar.2 (by rw [g.symm_apply_apply]; exact hq.1),
      (hg.mem_interior_iff q).2 hq.2⟩, ?_⟩
    rintro ⟨t₁, q₁⟩ ⟨h₁, hq₁⟩
    obtain ⟨t₂, h₂⟩ := hg.symm.mem_path_image hfield (ι := D.inclusion) h₁
    have hqq : g.symm q₁ = q := congrArg Prod.snd
      (hu (t₂, g.symm q₁) ⟨h₂, hcar.1 hq₁.1, hint.2 hq₁.2⟩)
    obtain rfl : q₁ = g q := by rw [← hqq, g.apply_symm_apply]
    rw [(hlev.path_unique hfield h₁ ht').1]
  · change g (S.tube (x, 0)) ∈ (𝓡∂ 3).interior M at hx
    rw [hg.mem_interior_iff] at hx
    obtain ⟨t', ht'⟩ := hg.symm.mem_path_image hfield (ι := D.inclusion) ht
    rw [show g.symm ((S.withTube _ h).tube (x, 0)) = S.tube (x, 0) from g.symm_apply_apply _] at ht'
    obtain ⟨a, ha0, hav⟩ := ha.positive x p hp t' ht' hx
    obtain ⟨r, hr, hgr⟩ := hg.exists_smul _ hx
    refine ⟨r⁻¹ • a, ?_, ?_⟩
    · show 0 < (r⁻¹ • (show EuclideanSpace ℝ (Fin 2) × ℝ from a)).2
      exact mul_pos (inv_pos.2 hr) ha0
    · show mfderiv _ _ (g ∘ S.tube) (x, 0) (r⁻¹ • a) = D.field (g (S.tube (x, 0)))
      rw [mfderiv_comp _ (g.mdifferentiable (by simp) _)
        ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp))]
      show mfderiv (𝓡∂ 3) (𝓡∂ 3) g (S.tube (x, 0))
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (r⁻¹ • a)) = _
      rw [map_smul, hav, map_smul, hgr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · obtain ⟨a, hat, hpos, haS, haR⟩ := ha.ends_edgeA p hp
    exact ⟨a, hat, hpos, hbdry haS (γ.boundary_eq ▸ .inl (.inl (.inl haR))), haR⟩
  · obtain ⟨a, hat, hneg, haS, haR⟩ := ha.begins_edgeB p hp
    exact ⟨a, hat, hneg, hbdry haS (γ.boundary_eq ▸ .inl (.inl (.inr haR))), haR⟩
  · -- two meetings would pull back to two meetings
    obtain ⟨t₁, h₁⟩ := hg.symm.mem_path (c a)
    obtain ⟨t₂, h₂⟩ := hg.symm.mem_path (c b)
    have hcab : (b - a, c b) ∈ path D.field id (c a) :=
      mem_path_of_curve hc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) rfl
    have h₃ : (-t₁ + (b - a) + t₂, g.symm (c b)) ∈ path D.field id (g.symm (c a)) :=
      mem_path_trans hfield (mem_path_trans hfield (mem_path_symm h₁) hcab) h₂
    obtain ⟨d, hd, hd0, hd1⟩ := id h₃
    change IsMIntegralCurveOn d D.field (uIcc 0 (-t₁ + (b - a) + t₂)) at hd
    change d (-t₁ + (b - a) + t₂) = g.symm (c b) at hd1
    have hT : -t₁ + (b - a) + t₂ = 0 := by
      rcases le_total 0 (-t₁ + (b - a) + t₂) with hle | hle
      · rw [uIcc_of_le hle] at hd
        exact (ha.eq_of_mem_carrier d _ _ hle hd (by rw [hd0]; exact hcar.1 hca)
          (by rw [hd1]; exact hcar.1 hcb)).symm
      · rw [uIcc_of_ge hle] at hd
        exact ha.eq_of_mem_carrier d _ _ hle hd (by rw [hd1]; exact hcar.1 hcb)
          (by rw [hd0]; exact hcar.1 hca)
    have heq : c b = c a := g.symm.injective (hd1.symm.trans (by rw [hT]; exact hd0))
    by_contra hne
    have hlt := lt_of_le_of_ne hab hne
    -- a curve that returns stays at one height
    have hmono := hfield.monotoneOn hc
    have hconst : ∀ r ∈ Icc a b, D.height (c r) = D.height (c a) := fun r hr =>
      le_antisymm ((hmono hr (right_mem_Icc.2 hab) hr.2).trans (congrArg D.height heq).le)
        (hmono (left_mem_Icc.2 hab) hr hr.1)
    obtain ⟨r, hr, hrlt⟩ := hfield.exists_abs_lt c a b hlt hc
    obtain ⟨v, Θ, s, hΘ, -, -, -, hv, hbd, he⟩ := hfield.exists_flow_curve (s := 0) one_pos hc
      fun u hu => by rw [hconst u hu, ← hconst r hr]; exact hrlt
    have h0 : Θ (b - a) (c a) = c a := by
      rw [← he b (right_mem_Icc.2 hab) a (left_mem_Icc.2 hab), heq]
    have hv0 : v (c a) = 0 := by
      by_contra hva
      have h1 := hΘ.strictMono_height hva (sub_pos.2 hlt)
      simp only [h0, hΘ.map_zero] at h1
      exact lt_irrefl _ h1
    have hw0 : D.field (c a) = 0 := by rw [← hv _ (hbd a (left_mem_Icc.2 hab))]; exact hv0
    have hgs : g.symm (c a) = c a := by
      obtain ⟨t, d', hd', hd'0, hd'1⟩ := hg.symm.mem_path (c a)
      have h2 : IsMIntegralCurveOn (fun _ => c a) D.field (uIcc 0 t) :=
        (isMIntegralCurve_const hw0).isMIntegralCurveOn _
      have h3 := hfield.eqOn_of_eq hd' h2 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 t) hd'0
      exact hd'1.symm.trans (h3 right_mem_uIcc)
    exact ha.notMem_carrier_of_field_eq_zero hw0 (hgs ▸ hcar.1 hca)

end Sutured.Nice
