import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DualSurgery
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeToCore

/-!
# Reading framed points through two gluings

Two gluings of links in space onto one manifold compare the exteriors. The cores of the first may
be moved off the second by an isotopy that changes nothing near a framed link read through the
first. The comparison then carries framed points read alike onto one another, small meridians of
the duals onto straight parallels of the components, and nothing off the duals into the tubes.

## Main results

* `Canon.RibbonValue.exists_position`
* `Canon.RibbonValue.tangentMap_reading`
* `Canon.RibbonValue.tangentMap_meridian`
* `Canon.RibbonValue.exists_mem_tube_of_exchange`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.RibbonValue

open SphereThree (northPole)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Maps that agree near a point carry its tangent vectors alike. -/
lemma tangentMap_congr_nhds {f g : M → N} {u : TangentBundle I M}
    (h : f =ᶠ[𝓝 u.proj] g) : tangentMap I J f u = tangentMap I J g u :=
  Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq u.2))

/-- Equal images of two vectors stay equal when both are stretched alike. -/
private lemma tangentMap_stretch {f : M → N} {g : P → N} {x : M} {v : E} {y : P} {w : E''}
    (h : tangentMap I J f ⟨x, v⟩ = tangentMap K J g ⟨y, w⟩) (c : ℝ) :
    tangentMap I J f ⟨x, (c • v : E)⟩ = tangentMap K J g ⟨y, (c • w : E'')⟩ := by
  obtain ⟨h₁, h₂⟩ := Bundle.TotalSpace.mk.inj h
  refine Bundle.TotalSpace.ext h₁ (heq_of_eq ?_)
  exact ((mfderiv I J f x).map_smul c v).trans
    ((congrArg (fun u : E' => c • u) (eq_of_heq h₂)).trans ((mfderiv K J g y).map_smul c w).symm)

/-- A map with injective differential at a point separates the vectors there. -/
private lemma tangentMap_injective_at {f : M → N} {u u' : TangentBundle I M}
    (hp : u.proj = u'.proj) (hf : Injective (mfderiv I J f u.proj))
    (h : tangentMap I J f u = tangentMap I J f u') : u = u' := by
  obtain ⟨x, v⟩ := u
  obtain ⟨x', v'⟩ := u'
  obtain rfl : x = x' := hp
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hf (eq_of_heq (Bundle.TotalSpace.mk.inj h).2)))

end Tangent

variable {M : ClosedOrientedManifold 3} {L L' : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}
  {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → M.carrier}

/-- The cores of the first gluing are moved off the second link by an isotopy that changes nothing
near a compact set off the first link, read through the first gluing. -/
theorem exists_position (g : L.IsSurgeryGluing M.orientation τ ψ σ)
    (g' : L'.IsSurgeryGluing M.orientation τ' ψ' σ') {K : Set E3} (hK : IsCompact K)
    (hKL : Disjoint K L.image) :
    ∃ (ψ₁ : SphereThree → M.carrier) (σ₁ : Fin L.numComponents → ℝ × ℂ → M.carrier),
      L.IsSurgeryGluing M.orientation τ ψ₁ σ₁ ∧
      (∀ i t, ∃ x ∉ L'.image, ψ' (toSphereThree x) = σ₁ i (t, 0)) ∧
      ∀ x ∈ K, ψ₁ ∘ toSphereThree =ᶠ[𝓝 x] ψ ∘ toSphereThree := by
  have hd : ∀ x ∈ K, x ∉ L.image := fun x hx => disjoint_left.1 hKL hx
  have hsph : ∀ x ∈ K, toSphereThree x ∉ L.sphereImage := fun x hx hm =>
    hd x hx (toSphereThree_injective.mem_set_image.1 hm)
  set S := (ψ ∘ toSphereThree) '' K
  have hS : IsClosed S := (hK.image_of_continuousOn fun x hx =>
    (g.isLocalDiffeomorphAt_comp_toSphereThree
      (hd x hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  let k : Option (Fin L'.numComponents) → ℝ → M.carrier := fun a =>
    a.elim (fun _ => ψ' northPole) fun i t => σ' i (t, 0)
  let γ : Option (Fin L.numComponents) → ℝ → M.carrier := fun a =>
    a.elim (fun _ => ψ northPole) fun i t => σ i (t, 0)
  have hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a) := by
    rintro (_ | i)
    · exact contMDiff_const
    · exact (g'.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)
  have hX : IsCompact (⋃ a, range (k a)) := by
    refine isCompact_iUnion fun a => Periodic.compact_of_continuous ?_ one_ne_zero (hk a).continuous
    rcases a with _ | i
    · exact fun _ => rfl
    · exact fun t => g'.solid_periodic i t 0
  have hγ : ∀ a, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ a) (Icc 0 1) := by
    rintro (_ | i)
    · exact contMDiffOn_const
    · exact ((g.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn
  obtain ⟨h, hh, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hX.isClosed subset_rfl
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1) hγ
    (B := ∅) isCompact_empty (empty_disjoint _) (V := Sᶜ) hS.isOpen_compl (by
      rintro (_ | i) <;> rintro _ ⟨t, -, rfl⟩ ⟨x, hx, e⟩
      · exact toSphereThree_ne_northPole x
          (g.exterior_injective (hsph x hx) L.northPole_notMem_sphereImage e)
      · exact g.core_notMem i t ⟨_, hsph x hx, e⟩)
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have key : ∀ a t b s, k a t ≠ D (γ b s) := by
    intro a t b s e
    have hs : γ b s ∈ γ b '' Icc 0 1 := by
      cases b with
      | none => exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      | some i =>
        obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀
          (f := fun t => σ i (t, 0)) (fun t => g.solid_periodic i t 0) one_pos s
        exact ⟨u, Ico_subset_Icc_self hu, e.symm⟩
    exact disjoint_left.1 hdis ⟨γ b s, .inr (mem_iUnion.2 ⟨b, hs⟩), e.symm⟩
      (mem_iUnion.2 ⟨a, t, rfl⟩)
  refine ⟨D ∘ ψ, fun i => D ∘ σ i,
    g.comp_orientationPreserving D (hh.isOrientationPreserving M.orientation),
    fun i t => g'.exists_spatial_eq (fun e => key none 0 (some i) t e.symm)
      fun j s e => key (some j) s (some i) t e, fun x hx => ?_⟩
  exact (g.isLocalDiffeomorphAt_comp_toSphereThree
    (hd _ hx)).contMDiffAt.continuousAt.eventually
      (hh.eventually_eq_self (not_not.2 ⟨x, hx, rfl⟩))

/-- A vector that two gluings read at one place is carried by the comparison of their exteriors. -/
theorem tangentMap_reading (g : L.IsSurgeryGluing M.orientation τ ψ σ) {T : Link}
    {τT : Fin T.numComponents → ℝ × ℂ → E3} {χ : SphereThree → SphereThree}
    {σT : Fin T.numComponents → ℝ × ℂ → SphereThree}
    (gT : T.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT)
    (hχ : ∀ q ∉ T.sphereImage, χ q ∉ L.sphereImage ∧ ψ (χ q) = ψ' q)
    {u u₀ : TangentBundle (𝓡 3) E3} (hu : u.proj ∉ T.image) (hu₀ : u₀.proj ∉ L.image)
    (h : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) u₀ =
      tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) u) :
    tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) u = tangentMap (𝓡 3) (𝓡 3) toSphereThree u₀ := by
  have hs : toSphereThree u.proj ∉ T.sphereImage := fun hm =>
    hu (toSphereThree_injective.mem_set_image.1 hm)
  have hs₀ : toSphereThree u₀.proj ∉ L.sphereImage := fun hm =>
    hu₀ (toSphereThree_injective.mem_set_image.1 hm)
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have hψd := (g.exterior_localDiffeomorph _ hs₀).mdifferentiableAt (by simp)
  have hχd := (gT.exterior_localDiffeomorph _ hs).mdifferentiableAt (by simp)
  have he : χ (toSphereThree u.proj) = toSphereThree u₀.proj :=
    g.exterior_injective (hχ _ hs).1 hs₀
      ((hχ _ hs).2.trans (congrArg Bundle.TotalSpace.proj h).symm)
  refine tangentMap_injective_at (I := 𝓡 3) (J := 𝓡 3) (f := ψ) he ?_ ?_
  · show Injective (mfderiv (𝓡 3) (𝓡 3) ψ (χ (toSphereThree u.proj)))
    rw [he]
    exact (bijective_differential (g.exterior_localDiffeomorph _ hs₀) (by simp)).1
  · rw [← tangentMap_comp_at (f := χ ∘ toSphereThree) (g := ψ) u
        (by show MDifferentiableAt _ _ ψ (χ (toSphereThree u.proj)); rw [he]; exact hψd)
        (hχd.comp _ (hd₀ _)),
      ← tangentMap_comp_at (f := toSphereThree) (g := ψ) u₀ hψd (hd₀ _), h]
    refine tangentMap_congr_nhds ?_
    filter_upwards [T.isCompact_image.isClosed.isOpen_compl.mem_nhds hu] with y hy
    exact (hχ _ fun hm => hy (toSphereThree_injective.mem_set_image.1 hm)).2

/-- The exchange carries a small meridian, framed along the core, to a straight parallel with a
horizontal field. -/
theorem tangentMap_meridian {n : ℕ} {τ' : Fin n → ℝ × ℂ → E3}
    {σ' : Fin n → ℝ × ℂ → SphereThree} {χ : SphereThree → SphereThree}
    {o o' : ManifoldOrientation (𝓡 3) SphereThree}
    (G : IsSurgeryExchange o o' (fun i q => toSphereThree (τ' i q)) σ' χ) (c : Fin n)
    {θ : ℝ × ℂ → E3} (hσ : σ' c = toSphereThree ∘ θ)
    (hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ' c))
    (hθ : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) θ) (t : ℝ)
    (hχ : MDifferentiableAt (𝓡 3) (𝓡 3) χ (toSphereThree (τ' c (0, unitPoint t)))) :
    tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ' c)
        ⟨(0, unitPoint t), ((2 * π)⁻¹, (0 : ℂ))⟩) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) θ
        ⟨(t, 1), ((0 : ℝ), Complex.I)⟩) := by
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have h := G.tangentMap_exchange c one_pos t 0
  have h1 : ((1 : ℝ) : ℂ) * unitPoint t = unitPoint t := by simp
  have h2 : ((1 : ℝ) : ℂ) * unitPoint 0 = 1 := by simp [unitPoint]
  rw [h1, h2, hσ] at h
  have h := (tangentMap_comp_at (f := toSphereThree ∘ τ' c) (g := χ)
    (⟨(0, unitPoint t), ((1 : ℝ), (0 : ℂ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) hχ
    ((hd₀ _).comp _ (hd _))).trans h
  have e₁ : ((2 * π)⁻¹ • ((1 : ℝ), (0 : ℂ)) : ℝ × ℂ) = ((2 * π)⁻¹, 0) := by simp
  have e₂ : ((2 * π)⁻¹ • ((0 : ℝ), 2 * π * Complex.I * 1) : ℝ × ℂ) = (0, Complex.I) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.smul_snd, Complex.real_smul]
    push_cast
    field_simp
  have h3 := tangentMap_stretch h (2 * π)⁻¹
  rw [e₁, e₂] at h3
  rw [← tangentMap_comp_at (f := τ' c) (g := χ ∘ toSphereThree) _ (hχ.comp _ (hd₀ _)) (hd _),
    ← tangentMap_comp_at (f := θ) (g := toSphereThree) _ (hd₀ _) (hθ _)]
  exact h3

/-- A point that the comparison of exteriors carries into a tube off its core lies in the dual
tube. -/
theorem exists_mem_tube_of_exchange {T : Link}
    {τT τ' : Fin T.numComponents → ℝ × ℂ → E3}
    {σT σ' : Fin T.numComponents → ℝ × ℂ → SphereThree} {χ : SphereThree → SphereThree}
    {o o' : ManifoldOrientation (𝓡 3) SphereThree}
    (gT : T.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT) (h : T.IsOpenTubeFamily τ')
    (G : IsSurgeryExchange o o' (fun i q => toSphereThree (τ' i q)) σ' χ) {c : Fin T.numComponents}
    {θ : ℝ × ℂ → E3} (hσ : σ' c = toSphereThree ∘ θ) {q : ℝ × ℂ}
    (hq : q.2 ≠ 0) {x : E3} (hx : x ∉ T.image)
    (hχ : χ (toSphereThree x) = toSphereThree (θ q)) : ∃ z, τ' c z = x := by
  obtain ⟨r, u, hr, hru⟩ := exists_eq_mul_unitPoint hq
  have he := G.exchange c q.1 u r hr
  rw [← hru, congrFun hσ q, comp_apply, ← hχ] at he
  have hT' : τ' c (u, r * unitPoint q.1) ∉ T.image := fun hm => by
    obtain ⟨d, v, hv⟩ := mem_iUnion.1 hm
    rw [← h.core] at hv
    have h0 := (h.eq_imp _ _ _ _ hv).2.1
    simp [hr.ne', unitPoint] at h0
  exact ⟨_, (toSphereThree_injective (gT.exterior_injective
    (fun hm => hx (toSphereThree_injective.mem_set_image.1 hm))
    (fun hm => hT' (toSphereThree_injective.mem_set_image.1 hm)) he)).symm⟩

end Canon.RibbonValue

end
