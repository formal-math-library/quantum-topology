/-
Relative intersection numbers exist.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.Homotopy
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Relative intersection numbers exist

The flow of a section `ψ` that trivialises the contact planes over the orbits at the ends of two
surfaces moves these orbits off each other for small times.  So the surface moved along the flow has
an intersection number with the other one, the same for all small times, and transverse copies count
it.

## Main definitions

* `EmbeddedContact.Parametrisation.moved v Q`: the surface `v` after the map `Q` of the manifold.

## Main results

* `EmbeddedContact.HasIntersectionNumber.of_tendsToEnd`: intersection numbers of punctured surfaces
  do not change along families with disjoint limits at the punctures.
* `EmbeddedContact.IsPushed.hasIntersectionNumber`: a pushed copy counts the intersections with the
  moved surface.
* `EmbeddedContact.exists_hasRelativeIntersection`: relative intersection numbers exist.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {σ : u.Domain → ℤˣ}
  {C : u.Domain → Set M} {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M} {Q : ℝ → M → M} {n : ℤ}

/-- **Homotopy invariance** for punctured surfaces: the intersection number does not change along
families which near the punctures tend to disjoint compact sets. -/
theorem HasIntersectionNumber.of_tendsToEnd [T2Space M] {D D' : Type*} [TopologicalSpace D]
    [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D'] [IsManifold 𝓘(ℂ) ω D]
    [CompactSpace D] [T2Space D] [IsManifold 𝓘(ℂ) ω D'] [CompactSpace D'] [T2Space D']
    {G : ℝ → D → ℝ × M} {H : ℝ → D' → ℝ × M} {A : Finset D} {A' : Finset D'}
    (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ (A : Set D)ᶜ))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ (A' : Set D')ᶜ))
    {σ : D → ℤˣ} {C : D → Set M} {σ' : D' → ℤˣ} {C' : D' → Set M}
    (hA : ∀ p ∈ A, TendsToEnd G p (σ p) (C p) ∧ IsCompact (C p))
    (hA' : ∀ p ∈ A', TendsToEnd H p (σ' p) (C' p) ∧ IsCompact (C' p))
    (hd : ∀ p ∈ A, ∀ p' ∈ A', σ p = σ' p' → Disjoint (C p) (C' p'))
    (h : HasIntersectionNumber α ((A : Set D)ᶜ ×ˢ (A' : Set D')ᶜ) (G 0) (H 0) n) :
    HasIntersectionNumber α ((A : Set D)ᶜ ×ˢ (A' : Set D')ᶜ) (G 1) (H 1) n := by
  refine h.of_homotopy (A.finite_toSet.isClosed.isOpen_compl.prod
    A'.finite_toSet.isClosed.isOpen_compl) subset_rfl hG hH ?_
  convert isCompact_setOf_eq hG hH hA hA' hd using 1
  ext x
  exact ⟨fun h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩, fun h => ⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The limits at a puncture depend on the maps near it only. -/
theorem TendsToEnd.congr {D : Type*} [TopologicalSpace D] {F G : ℝ → D → ℝ × M} {p : D} {σ : ℤˣ}
    {C : Set M} (h : TendsToEnd F p σ C)
    (hG : ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, G t z = F t z) : TendsToEnd G p σ C where
  height R := by
    filter_upwards [h.height R, hG] with z hz hz' t ht
    rw [hz' t ht]
    exact hz t ht
  near hN := by
    filter_upwards [h.near hN, hG] with z hz hz' t ht
    rw [hz' t ht]
    exact hz t ht

/-- The surface `v` after a map of `M`. -/
def Parametrisation.moved {M : Type*} (v : Parametrisation M) (Q : M → M) (w : v.Domain) : ℝ × M :=
  ((v.map w).1, Q (v.map w).2)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A surface moved by a continuous map is continuous. -/
theorem continuousOn_moved {Q : M → M} (hv : ContinuousOn v.map v.interior) (hQ : Continuous Q) :
    ContinuousOn (v.moved Q) v.interior :=
  hv.fst.prodMk (hQ.comp_continuousOn hv.snd)

section Moved

variable [T2Space M] [IsManifold 𝓘(ℂ) ω u.Domain] [CompactSpace u.Domain] [T2Space u.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v.Domain] [T2Space v.Domain]
  (hC : ∀ p ∈ u.punctures, TendsToEnd (fun _ => u.map) p (σ p) (C p) ∧ IsCompact (C p))
  (hC' : ∀ p ∈ v.punctures, TendsToEnd (fun _ => v.map) p (σ' p) (C' p) ∧ IsCompact (C' p))
include hC hC'

/-- The intersection number of two surfaces, one of them moved, does not change as long as the moved
orbits at the punctures avoid the others. -/
theorem HasIntersectionNumber.moved
    (hu : ContinuousOn u.map u.interior) (hv : ContinuousOn v.map v.interior)
    (hQ : Continuous fun q : ℝ × M => Q q.1 q.2)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' →
      ∀ x ∈ C' p', Q t x ∉ C p)
    (h : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (Q 0)) n) :
    HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (Q 1)) n := by
  refine h.of_tendsToEnd (G := fun _ => u.map) (H := fun t => v.moved (Q t))
    (hu.comp continuousOn_snd fun q hq => hq.2) ?_ hC (σ' := σ')
    (C' := fun p => (fun q : ℝ × M => Q q.1 q.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
      ⟨(hC' p hp).1.map hQ, (isCompact_Icc.prod (hC' p hp).2).image hQ⟩)
    fun p hp p' hp' hσ => disjoint_left.2 (by
      rintro _ hx ⟨q, hq, rfl⟩
      exact hd q.1 hq.1 p hp p' hp' hσ q.2 hq.2 hx)
  have h1 := hv.comp (f := fun q : ℝ × v.Domain => q.2) (s := Icc 0 1 ×ˢ v.interior)
    continuousOn_snd fun q hq => hq.2
  exact h1.fst.prodMk (hQ.comp_continuousOn (continuousOn_fst.prodMk h1.snd))

/-- The intersections with a pushed copy give the intersection number with the moved surface. -/
theorem IsPushed.hasIntersectionNumber
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior) {Q : M → M}
    (hQ : Continuous Q) (hd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' →
      ∀ x ∈ C' p', Q x ∉ C p) {g : v.Domain → ℝ × M} (hg : IsPushed v Q g)
    {S : Finset (u.Domain × v.Domain)}
    (hS : (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2})
    (hS0 : ∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0) :
    HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved Q)
      (∑ r ∈ S, intersectionSign α u.map g r.1 r.2) := by
  obtain ⟨hgs, K, H, hK, hKv, hH, hH01, hHK⟩ := hg
  have hU := u.isOpen_interior
  have hV := v.isOpen_interior
  have h1 : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map g
      (∑ r ∈ S, intersectionSign α u.map g r.1 r.2) := by
    have h2 := hasIntersectionNumber_of_transverse (α := α) (hU.prod hV)
      ((hu.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
        (hgs.continuousOn.comp continuousOn_snd fun r hr => hr.2))
      (hS ▸ S.finite_toSet.isCompact) (fun r hr _ => ⟨?_, ?_⟩)
      fun r hr he => hS0 r (Finset.mem_coe.1 (hS ▸ ⟨hr, he⟩))
    · convert h2 using 1
      rw [← finsum_mem_coe_finset, hS]
      rfl
    · filter_upwards [hU.mem_nhds hr.1] with z hz using hu.contMDiffAt (hU.mem_nhds hz)
    · filter_upwards [hV.mem_nhds hr.2] with z hz using hgs.contMDiffAt (hV.mem_nhds hz)
  have h2 : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (H (1 - 0))
      (∑ r ∈ S, intersectionSign α u.map g r.1 r.2) :=
    h1.congr (fun _ _ => rfl) fun r hr => by rw [sub_zero, (hH01 _ hr.2).2]
  have h3 := h2.of_tendsToEnd (G := fun _ => u.map) (H := fun t => H (1 - t))
    (hu.continuousOn.comp continuousOn_snd fun q hq => hq.2) ?_ hC (σ' := σ')
    (C' := fun p => (fun q : ℝ × M => Q q.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
      ⟨?_, (isCompact_Icc.prod (hC' p hp).2).image (hQ.comp continuous_snd)⟩)
    fun p hp p' hp' hσ => disjoint_left.2 (by
      rintro _ hx ⟨q, hq, rfl⟩
      exact hd p hp p' hp' hσ q.2 hq.2 hx)
  · exact h3.congr (fun _ _ => rfl) fun r hr => by rw [sub_self, (hH01 _ hr.2).1]; rfl
  · exact hH.comp (f := fun q : ℝ × v.Domain => (1 - q.1, q.2)) (by fun_prop) fun q hq =>
      ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hq.2⟩
  · refine ((hC' p hp).1.map (Q := fun _ => Q) (hQ.comp continuous_snd)).congr ?_
    filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKv h hp),
      nhdsNE_le_cofinite p v.punctures.finite_toSet.compl_mem_cofinite] with z hz hz' t ht
    exact hHK _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ z ⟨hz', hz⟩

end Moved

/-- The ends of a framed surface. -/
theorem IsFramedSurface.exists_ends [T2Space M] (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) : ∃ (σ : u.Domain → ℤˣ) (C : u.Domain → Set M),
      ∀ p ∈ u.punctures, (TendsToEnd (fun _ => u.map) p (σ p) (C p) ∧ IsCompact (C p)) ∧
        C p ∈ reebOrbits α ∧ IsFrameOn α ψ (C p) := by
  obtain ⟨-, -, -, -, h⟩ := hu
  choose! σ C m h using h
  refine ⟨σ, C, fun p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := h p hp
  have h3 : C p ∈ reebOrbits α := by
    obtain ⟨-, γ, T, c, hγ, hC, -⟩ := h1
    exact ⟨γ, T, hγ, hC⟩
  exact ⟨⟨h1.tendsToEnd hα, isCompact_of_mem_reebOrbits hα h3⟩, h3, h2⟩

/-- **Relative intersection numbers exist.** -/
theorem exists_hasRelativeIntersection [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃ q, HasRelativeIntersection α ψ u v q := by
  obtain ⟨P, hP, hP0, hPc, -⟩ := Manifold.exists_contMDiff_flow hψ (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hM : IsMotion P ψ := ⟨hP, hP0, fun x => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (show EuclideanSpace ℝ (Fin 3) from ψ (P 0 x))) := hPc x 0
    rwa [hP0] at h1⟩
  obtain ⟨σ, C, hC⟩ := hu.exists_ends hα
  obtain ⟨σ', C', hC'⟩ := hv.exists_ends hα
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
  -- for small positive times the orbits are moved off each other
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∀ x ∈ C' p',
      P ε x ∉ C p :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' =>
      hM.eventually_notMem hα (hC p hp).2.1 (hC' p' hp').2.1 (hC' p' hp').2.2
  obtain ⟨ε₀, hε₀, hev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  have hnum : ∀ ε ∈ Ioo 0 ε₀, ∃ (g : v.Domain → ℝ × M) (S : Finset (u.Domain × v.Domain)),
      IsPushed v (P ε) g ∧
      (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} ∧
      (∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0) ∧
      HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε))
        (∑ r ∈ S, intersectionSign α u.map g r.1 r.2) := fun ε hε => by
    have hPs : ContMDiff (𝓡 3) (𝓡 3) ∞ (P ε) := hP.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨g, S, hg, hS, hS0⟩ := exists_isPushed hα hus hvs (fun p hp => (hC p hp).1)
      (fun p hp => (hC' p hp).1) hPs fun p hp p' hp' _ => hev hε p hp p' hp'
    exact ⟨g, S, hg, hS, hS0, hg.hasIntersectionNumber (fun p hp => (hC p hp).1)
      (fun p hp => (hC' p hp).1) hus hPs.continuous (fun p hp p' hp' _ => hev hε p hp p' hp') hS
      hS0⟩
  have h1 : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨half_pos hε₀, half_lt_self hε₀⟩
  obtain ⟨g₁, S₁, -, -, -, hn₁⟩ := hnum _ h1
  refine ⟨∑ r ∈ S₁, intersectionSign α u.map g₁ r.1 r.2, hu, hv, P, hP, hP0, hM.hasMFDerivAt,
    (nhdsGT_basis (0 : ℝ)).eventually_iff.2 ⟨ε₀, hε₀, fun ε hε => ?_⟩⟩
  obtain ⟨g, S, hg, hS, hS0, hn⟩ := hnum ε hε
  have h2 := HasIntersectionNumber.moved (α := α) (Q := fun t => P ((1 - t) * (ε₀ / 2) + t * ε))
    (n := ∑ r ∈ S₁, intersectionSign α u.map g₁ r.1 r.2) (fun p hp => (hC p hp).1)
    (fun p hp => (hC' p hp).1) hus.continuousOn hvs.continuousOn
    (hP.continuous.comp (f := fun q : ℝ × M => ((1 - q.1) * (ε₀ / 2) + q.1 * ε, q.2)) (by fun_prop))
    (fun t ht p hp p' hp' _ => hev ((convex_Ioo 0 ε₀) h1 hε (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel _ _))
      p hp p' hp') (by simpa using hn₁)
  simp only [sub_self, zero_mul, one_mul, zero_add] at h2
  exact ⟨g, S, hg, hS, hS0, HasIntersectionNumber.unique hα he
    (u.isOpen_interior.prod v.isOpen_interior) ((hus.continuousOn.comp continuousOn_fst
      fun r hr => hr.1).prodMk (continuousOn_moved hvs.continuousOn (hP.continuous.comp
        (f := fun x : M => (ε, x)) (by fun_prop)) |>.comp continuousOn_snd fun r hr => hr.2)) hn h2⟩

end EmbeddedContact
