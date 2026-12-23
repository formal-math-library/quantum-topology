/-
Local diffeomorphisms of products given by maps of the plane.
-/
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# Maps of the plane on products of two curves and a manifold

A map of the plane with a smooth inverse between open sets, which respects the ranges of real
coordinates on two curves, induces a local diffeomorphism of their products with a manifold.

## Main results

* `Manifold.IsRealCoord.isLocalDiffeomorphAt_plane`: this local diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {ET₁ : Type} [NormedAddCommGroup ET₁] [NormedSpace ℝ ET₁] {HT₁ : Type}
  [TopologicalSpace HT₁] {IT₁ : ModelWithCorners ℝ ET₁ HT₁} {T₁ : Type} [TopologicalSpace T₁]
  [ChartedSpace HT₁ T₁]
  {ET₂ : Type} [NormedAddCommGroup ET₂] [NormedSpace ℝ ET₂] {HT₂ : Type}
  [TopologicalSpace HT₂] {IT₂ : ModelWithCorners ℝ ET₂ HT₂} {T₂ : Type} [TopologicalSpace T₂]
  [ChartedSpace HT₂ T₂]
  {ET₁' : Type} [NormedAddCommGroup ET₁'] [NormedSpace ℝ ET₁'] {HT₁' : Type}
  [TopologicalSpace HT₁'] {IT₁' : ModelWithCorners ℝ ET₁' HT₁'} {T₁' : Type}
  [TopologicalSpace T₁'] [ChartedSpace HT₁' T₁']
  {ET₂' : Type} [NormedAddCommGroup ET₂'] [NormedSpace ℝ ET₂'] {HT₂' : Type}
  [TopologicalSpace HT₂'] {IT₂' : ModelWithCorners ℝ ET₂' HT₂'} {T₂' : Type}
  [TopologicalSpace T₂'] [ChartedSpace HT₂' T₂']
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {x₁ : T₁ → ℝ} {m₁ : ℝ → T₁} {J₁ : Set ℝ} {x₂ : T₂ → ℝ} {m₂ : ℝ → T₂} {J₂ : Set ℝ}
  {x₁' : T₁' → ℝ} {m₁' : ℝ → T₁'} {J₁' : Set ℝ} {x₂' : T₂' → ℝ} {m₂' : ℝ → T₂'} {J₂' : Set ℝ}

/-- The map of the products induced by a smooth map of the plane is smooth. -/
theorem IsRealCoord.contMDiffOn_plane (h₁ : IsRealCoord IT₁ x₁ m₁ J₁)
    (h₂ : IsRealCoord IT₂ x₂ m₂ J₂) (h₁' : IsRealCoord IT₁' x₁' m₁' J₁')
    (h₂' : IsRealCoord IT₂' x₂' m₂' J₂') {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    (hφJ : ∀ z ∈ U, z ∈ J₁ ×ˢ J₂ → φ z ∈ J₁' ×ˢ J₂') :
    ContMDiffOn (IT₁.prod (IT₂.prod I)) (IT₁'.prod (IT₂'.prod I)) ∞
      (fun p : T₁ × (T₂ × N) => (m₁' (φ (x₁ p.1, x₂ p.2.1)).1,
        (m₂' (φ (x₁ p.1, x₂ p.2.1)).2, p.2.2)))
      {p | (x₁ p.1, x₂ p.2.1) ∈ U} := by
  set X : T₁ × (T₂ × N) → ℝ × ℝ := fun p => (x₁ p.1, x₂ p.2.1)
  have hX : ContMDiff (IT₁.prod (IT₂.prod I)) 𝓘(ℝ, ℝ × ℝ) ∞ X :=
    (h₁.contMDiff_coord.comp contMDiff_fst).prodMk_space
      (h₂.contMDiff_coord.comp (contMDiff_fst.comp contMDiff_snd))
  intro p hp
  have hφX : ContMDiffAt (IT₁.prod (IT₂.prod I)) 𝓘(ℝ, ℝ × ℝ) ∞ (φ ∘ X) p :=
    (hφ.contDiffAt (hU.mem_nhds hp)).contMDiffAt.comp p hX.contMDiffAt
  have hφ₁ : ContMDiffAt (IT₁.prod (IT₂.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q => (φ (X q)).1) p :=
    contDiff_fst.contMDiff.contMDiffAt.comp p hφX
  have hφ₂ : ContMDiffAt (IT₁.prod (IT₂.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q => (φ (X q)).2) p :=
    contDiff_snd.contMDiff.contMDiffAt.comp p hφX
  have hnear : ∀ᶠ q in 𝓝 p, φ (X q) ∈ J₁' ×ˢ J₂' := by
    filter_upwards [(hU.preimage hX.continuous).mem_nhds hp] with q hq
    exact hφJ _ hq ⟨h₁.coord_mem _, h₂.coord_mem _⟩
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_
    (contMDiff_snd.comp contMDiff_snd).contMDiffAt))
  · refine h₁'.contMDiffAt_of_coord _ _ p
      (h₁'.continuous_mk.continuousAt.comp hφ₁.continuousAt) (hφ₁.congr_of_eventuallyEq ?_)
    filter_upwards [hnear] with q hq
    exact h₁'.coord_mk _ hq.1
  · refine h₂'.contMDiffAt_of_coord _ _ p
      (h₂'.continuous_mk.continuousAt.comp hφ₂.continuousAt) (hφ₂.congr_of_eventuallyEq ?_)
    filter_upwards [hnear] with q hq
    exact h₂'.coord_mk _ hq.2

/-- A map of the plane with a smooth inverse between open sets, respecting the ranges of the
coordinates, induces a local diffeomorphism of the products. -/
theorem IsRealCoord.isLocalDiffeomorphAt_plane (h₁ : IsRealCoord IT₁ x₁ m₁ J₁)
    (h₂ : IsRealCoord IT₂ x₂ m₂ J₂) (h₁' : IsRealCoord IT₁' x₁' m₁' J₁')
    (h₂' : IsRealCoord IT₂' x₂' m₂' J₂') {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hφm : ∀ z ∈ U, z ∈ J₁ ×ˢ J₂ → φ z ∈ V ∧ φ z ∈ J₁' ×ˢ J₂')
    (hψm : ∀ z ∈ V, z ∈ J₁' ×ˢ J₂' → ψ z ∈ U ∧ ψ z ∈ J₁ ×ˢ J₂)
    (hψφ : ∀ z ∈ U, z ∈ J₁ ×ˢ J₂ → ψ (φ z) = z) (hφψ : ∀ z ∈ V, z ∈ J₁' ×ˢ J₂' → φ (ψ z) = z)
    {p : T₁ × (T₂ × N)} (hp : (x₁ p.1, x₂ p.2.1) ∈ U) :
    IsLocalDiffeomorphAt (IT₁.prod (IT₂.prod I)) (IT₁'.prod (IT₂'.prod I)) ∞
      (fun p : T₁ × (T₂ × N) => (m₁' (φ (x₁ p.1, x₂ p.2.1)).1,
        (m₂' (φ (x₁ p.1, x₂ p.2.1)).2, p.2.2))) p := by
  set X : T₁ × (T₂ × N) → ℝ × ℝ := fun p => (x₁ p.1, x₂ p.2.1) with hXdef
  set X' : T₁' × (T₂' × N) → ℝ × ℝ := fun p => (x₁' p.1, x₂' p.2.1) with hX'def
  have hm : ∀ p, X p ∈ J₁ ×ˢ J₂ := fun p => ⟨h₁.coord_mem _, h₂.coord_mem _⟩
  have hm' : ∀ p, X' p ∈ J₁' ×ˢ J₂' := fun p => ⟨h₁'.coord_mem _, h₂'.coord_mem _⟩
  set F : T₁ × (T₂ × N) → T₁' × (T₂' × N) :=
    fun p => (m₁' (φ (X p)).1, (m₂' (φ (X p)).2, p.2.2))
  set G : T₁' × (T₂' × N) → T₁ × (T₂ × N) :=
    fun p => (m₁ (ψ (X' p)).1, (m₂ (ψ (X' p)).2, p.2.2))
  have hXF : ∀ p, X p ∈ U → X' (F p) = φ (X p) := fun p hp =>
    Prod.ext (h₁'.coord_mk _ (hφm _ hp (hm p)).2.1) (h₂'.coord_mk _ (hφm _ hp (hm p)).2.2)
  have hXG : ∀ q, X' q ∈ V → X (G q) = ψ (X' q) := fun q hq =>
    Prod.ext (h₁.coord_mk _ (hψm _ hq (hm' q)).2.1) (h₂.coord_mk _ (hψm _ hq (hm' q)).2.2)
  have hcX : Continuous X := (h₁.contMDiff_coord.continuous.comp continuous_fst).prodMk
    (h₂.contMDiff_coord.continuous.comp (continuous_fst.comp continuous_snd))
  have hcX' : Continuous X' := (h₁'.contMDiff_coord.continuous.comp continuous_fst).prodMk
    (h₂'.contMDiff_coord.continuous.comp (continuous_fst.comp continuous_snd))
  exact ⟨{
    toFun := F
    invFun := G
    source := X ⁻¹' U
    target := X' ⁻¹' V
    map_source' := fun p hp => by
      show X' (F p) ∈ V
      rw [hXF p hp]
      exact (hφm _ hp (hm p)).1
    map_target' := fun q hq => by
      show X (G q) ∈ U
      rw [hXG q hq]
      exact (hψm _ hq (hm' q)).1
    left_inv' := fun p hp => by
      show (m₁ (ψ (X' (F p))).1, (m₂ (ψ (X' (F p))).2, p.2.2)) = p
      rw [hXF p hp, hψφ _ hp (hm p), h₁.mk_coord, h₂.mk_coord]
    right_inv' := fun q hq => by
      show (m₁' (φ (X (G q))).1, (m₂' (φ (X (G q))).2, q.2.2)) = q
      rw [hXG q hq, hφψ _ hq (hm' q), h₁'.mk_coord, h₂'.mk_coord]
    open_source := hU.preimage hcX
    open_target := hV.preimage hcX'
    contMDiffOn_toFun := h₁.contMDiffOn_plane h₂ h₁' h₂' hU hφ fun z hz hzJ => (hφm z hz hzJ).2
    contMDiffOn_invFun :=
      h₁'.contMDiffOn_plane h₂' h₁ h₂ hV hψ fun z hz hzJ => (hψm z hz hzJ).2 },
    hp, fun _ _ => rfl⟩

end Manifold
