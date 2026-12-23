/-
Lemmas only: the points in which surfaces near a curve meet each other.
-/
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Node.NearSheets

/-!
# Points of nearby surfaces

Where two surfaces near a curve meet, the curve nearly meets itself.  In a compact set of pairs of
points this is uniform.

## Main results

* `BareCurves.eventually_of_apply_eq`, `BareCurves.HasSheets.eventually_of_apply_eq`: the pairs of
  points are close to pairs of points with the same image.
* `BareCurves.finite_apply_eq`: an immersed compact surface passes through a point finitely often.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}

/-- An immersed compact surface passes through a point finitely often. -/
theorem finite_apply_eq [FiniteDimensional ℝ E] (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u)
    (hi : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p)) (x : X) : {p | u p = x}.Finite := by
  have h1 (p : S) : {q | u q = x → q = p} ∈ 𝓝 p := by
    by_cases hp : u p = x
    · refine eventually_eq_of_mfderiv_eq (hu p) (b := fun _ => x) mdifferentiableAt_const hp
        fun v hv => hi p (hv.trans ?_)
      rw [mfderiv_const]
      exact (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p)).symm
    · filter_upwards [(hu p).continuousAt.eventually_ne hp] with q hq hq'
      exact absurd hq' hq
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ h1
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 (ht.ge (mem_univ q))
  exact hq' hq ▸ hp

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Where a surface near `u` meets the points of a convergent family, which are parametrised by a
compact set, the surface `u` meets the limit. -/
theorem eventually_of_apply_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {α : Type*} {l : Filter α}
    {Y : Type*} [TopologicalSpace Y] {C : Set Y} (hC : IsCompact C) {z : α → Y → X} {x : Y → X}
    (hz : ∀ a ∈ C, Tendsto (fun q : α × Y => z q.1 q.2) (l ×ˢ 𝓝[C] a) (𝓝 (x a)))
    {R : S → α → Y → Prop} (hR : ∀ a ∈ C, ∀ p, u p = x a →
      ∀ᶠ q in 𝓝 p ×ˢ (l ×ˢ 𝓝[C] a), R q.1 q.2.1 q.2.2) :
    ∀ᶠ q in nearTangent E u ×ˢ l, ∀ p, ∀ a ∈ C, q.1 p = z q.2 a → R p q.2 a := by
  have h1 : {q : ((S → X) × α) × (S × Y) | q.2.2 ∈ C → q.1.1 q.2.1 = z q.1.2 q.2.2 →
      R q.2.1 q.1.2 q.2.2} ∈ (nearTangent E u ×ˢ l) ×ˢ 𝓝ˢ (univ ×ˢ C) := by
    refine (isCompact_univ.prod hC).mem_prod_nhdsSet_of_forall fun y hy => ?_
    let G : Filter (((S → X) × α) × (S × Y)) :=
      (nearTangent E u ×ˢ l) ×ˢ 𝓝 y ⊓ 𝓟 {q | q.2.2 ∈ C}
    refine eventually_inf_principal.1 (?_ : ∀ᶠ q in G, _)
    have h2 : Tendsto Prod.fst G (nearTangent E u ×ˢ l) := tendsto_fst.mono_left inf_le_left
    have h3 : Tendsto Prod.snd G (𝓝 y) := tendsto_snd.mono_left inf_le_left
    have h4 : Tendsto (fun q : ((S → X) × α) × (S × Y) => (q.1.2, q.2.2)) G (l ×ˢ 𝓝[C] y.2) :=
      (tendsto_snd.comp h2).prodMk (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto y).comp h3,
        mem_inf_of_right (mem_principal_self _)⟩)
    have h5 := (continuous_fst.tendsto y).comp h3
    by_cases h : u y.1 = x y.2
    · exact ((h5.prodMk h4).eventually (hR _ hy.2 _ h)).mono fun q hq _ => hq
    · have h6 := (TendsC1.tendsto ((tendsto_nearTangent_iff hu).1 tendsto_id) (mem_univ y.1)).comp
        ((tendsto_fst.comp h2).prodMk h5)
      exact ((h6.prodMk_nhds ((hz _ hy.2).comp h4)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono fun q hq hq' => absurd hq' hq
  have h2 := eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet h1)
  exact h2.mono fun q hq p a ha => hq (p, a) ⟨mem_univ _, ha⟩ ha

variable {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- Where surfaces near `u` meet the sheets of each other. -/
theorem HasSheets.eventually_of_apply_eq (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {α : Type*} {l : Filter α} {w : α → S → X}
    (hw : Tendsto w l (nearTangent E u)) {C : Set ℂ} (hC : IsCompact C) {k : Fin n} {b : α → ℂ → ℂ}
    (hCΩ : C ⊆ Ω) (hb : ∀ a ∈ C, Tendsto (fun q : α × ℂ => b q.1 q.2) (l ×ˢ 𝓝[C] a) (𝓝[Ω] a))
    {R : S → α → ℂ → Prop} (hR : ∀ a ∈ C, ∀ p, u p = u (κ k a) →
      ∀ᶠ q in 𝓝 p ×ˢ (l ×ˢ 𝓝[C] a), R q.1 q.2.1 q.2.2) :
    ∀ᶠ q in nearTangent E u ×ˢ l, ∀ p, ∀ a ∈ C, q.1 p = w q.2 (κ k (b q.2 a)) → R p q.2 a :=
  BareCurves.eventually_of_apply_eq hu hC (z := fun r a => w r (κ k (b r a)))
    (x := fun a => u (κ k a)) (fun a ha => (TendsC1.tendsto
      ((tendsto_nearTangent_iff hu).1 hw) (mem_univ (κ k a))).comp (tendsto_fst.prodMk
        (((h.contMDiffOn k).continuousOn a (hCΩ ha)).tendsto.comp (hb a ha)))) hR

omit [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
theorem HasSheets.isOpen_image (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) {B : Set ℂ}
    (hB : IsOpen B) : IsOpen (κ k '' (Ω ∩ B)) := by
  have := (h.isOpenEmbedding k).isOpenMap _ (hB.preimage continuous_subtype_val)
  rwa [← image_image (κ k) Subtype.val, Subtype.image_preimage_coe] at this

end BareCurves
