/-
Lemmas only: the curves near a curve with a node.
-/
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.Node.OuterCurves

/-!
# The curves near a curve with a node

A holomorphic curve near a curve with a node is a small motion of it, or a surface near it with
tails and a neck.

## Main results

* `BareCurves.eventually_exists_isOuterPart`: off small discs the curve is a near surface.
* `BareCurves.exists_isTailed_of_around`: small motions, and surfaces with tails and a neck.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

theorem tendsto_fst_around {X : Type} [TopologicalSpace X] {L : Set X} (t : ℝ) (u : BareMap L) :
    Tendsto Prod.fst (around t u) (𝓝 t) :=
  tendsto_iSup.2 fun _ => tendsto_map'_iff.2 tendsto_fst

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → u.carrier}

/-- **Curves near a curve with sheets**, off small discs. -/
theorem eventually_exists_isOuterPart (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀))
    (hu : u.IsHolomorphic (fun _ => J' t₀))
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i → ∃ k, p = κ k 0)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k l, x = κ k 0 ∧ y = κ l 0) {r : ℝ}
    (hr : 0 < r) (hr2 : r < 2) {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun)
    {V : Set X} (hV : IsOpen V) (hVu : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ r → u.toFun (κ k a) ∈ V) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      ∃ e, ∃ w ∈ 𝒰, IsOuterPart E φ U Ω κ r q.1 q.2 e w ∧
        ∀ y ∉ e '' offNode Ω κ r, q.2.toFun y ∈ V := by
  classical
  have hE : Module.finrank ℝ E = 6 := hi.2.1.trans (by simp)
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := hu.1
  have hΩ0 : (0 : ℂ) ∈ Ω := by rcases h.domain with h0 | h0 <;> simp [h0, halfDisc]
  have hr' : r / 2 < r := half_lt_self hr
  -- small discs round the node
  let Z : Finset u.carrier := Finset.univ.image fun k => κ k 0
  let D (s : ℝ) : Set u.carrier := {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < s ∧ κ k a = p}
  let K (s : ℝ) : Set u.carrier := {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = p}
  have hD (s : ℝ) : IsOpen (D s) := h.isOpen_discs s
  have hDK (s : ℝ) : D s ⊆ K s := fun p ⟨k, a, ha, has, hp⟩ => ⟨k, a, ha, has.le, hp⟩
  have hK {s : ℝ} (hs : s < 2) : IsClosed (K s) := h.isClosed_sheets hs
  have hZ {p : u.carrier} : p ∈ Z ↔ ∃ k, p = κ k 0 := by
    simp only [Z, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  have hoff : offNode Ω κ r = (K r)ᶜ := by
    ext p
    simp only [offNode, K, mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
    exact forall₄_congr fun k a _ _ => ne_comm
  -- the small discs are separated from the rest of the curve
  obtain ⟨V₁, V₂, hV₁, hV₂, hDV₁, hDV₂, hVV⟩ := h.separatedNhds huu (half_pos hr).le hr' hr2
  -- near the discs the first coordinate is small
  obtain ⟨T₀, V₀, hT₀, hV₀, htT, huV, hTV⟩ := generalized_tube_lemma (isCompact_singleton (x := t₀))
    ((hK hr2).isCompact.image hus.continuous)
    (((continuous_norm.comp (continuous_apply 0)).comp_continuousOn
      h.isFlatChart.contMDiffOn.continuousOn).isOpen_inter_preimage h.isFlatChart.isOpen
        (isOpen_Iio (a := 2 * r))) (by
          rintro ⟨_, _⟩ ⟨rfl, _, ⟨k, a, ha, har, rfl⟩, rfl⟩
          refine ⟨(h.mem k a ha).1, ?_⟩
          simp only [mem_preimage, Function.comp_apply, h.apply_zero k a ha, mem_Iio]
          linarith)
  have h1 := h.exists_normalised hE hus (inter_mem h𝒰 (inter_mem
    (eventually_mapsTo_nearTangent hus (hK hr2) (hV.inter hV₀) fun p hp => ⟨by
      obtain ⟨k, a, ha, har, rfl⟩ := hp
      exact hVu k a ha har, huV ⟨p, hp, rfl⟩⟩)
    (eventually_mapsTo_nearTangent hus (hD r).isClosed_compl hV₂ fun p hp => hDV₂ ⟨p, hp, rfl⟩)))
  obtain ⟨T, hT, 𝒲, h𝒲, hTW⟩ := mem_prod_iff.1 h1
  have h2 := exists_map_of_around hi hc hJ hσ hu hu' (Z := Z) (W := D (r / 2))
    (fun x y hxy => (huu x y hxy).imp_right fun ⟨k, l, hk, hl⟩ => ⟨hZ.2 ⟨k, hk⟩, hZ.2 ⟨l, hl⟩⟩)
    (fun p hp hpL => hZ.2 (huL p hp hpL)) (hD _) (fun p hp => by
      obtain ⟨k, rfl⟩ := hZ.1 hp
      exact ⟨k, 0, hΩ0, by rw [norm_zero]; exact half_pos hr, rfl⟩)
    (inter_mem h𝒲 (eventually_mapsTo_nearTangent hus (hK (hr'.trans hr2)) hV₁
      fun p hp => hDV₁ ⟨p, hp, rfl⟩)) (hV.inter hV₀) (by
        refine (image_mono (closure_minimal (hDK _) (hK (hr'.trans hr2)))).trans ?_
        rintro _ ⟨_, ⟨k, a, ha, har, rfl⟩, rfl⟩
        exact ⟨hVu k a ha (har.trans hr'.le), huV ⟨_, ⟨k, a, ha, har.trans hr'.le, rfl⟩, rfl⟩⟩)
  filter_upwards [h2, (tendsto_fst_around t₀ u).eventually hT,
    (tendsto_fst_around t₀ u).eventually (hT₀.mem_nhds (htT rfl))] with q hq hqT hqT₀ hqJ
  obtain ⟨O, e₀, hWO, he₀, he₀s, he₀i, ⟨w₀, hw₀, hw₀s, hw₀b, hw₀e⟩, hqV⟩ := hq hqJ
  obtain ⟨θ, hθ𝒰, hθ⟩ := hTW (mk_mem_prod hqT hw₀.1) hw₀s hw₀b
  have hθW {p : u.carrier} (hp : p ∈ offNode Ω κ r) : θ p ∈ (D (r / 2))ᶜ := fun h3 =>
    disjoint_left.1 hVV (hw₀.2 (hDK _ h3)) (hθ𝒰.2.2 fun h4 => (hoff ▸ hp) (hDK _ h4))
  have hin (y : q.2.carrier) (hy : y ∉ (e₀ ∘ θ) '' offNode Ω κ r) : q.2.toFun y ∈ V ∩ V₀ := by
    by_cases hy' : y ∈ e₀ '' (D (r / 2))ᶜ
    · obtain ⟨p', hp', rfl⟩ := hy'
      obtain ⟨p, rfl⟩ : ∃ p, θ p = p' := θ.surjective p'
      rw [hw₀e (θ p) (hWO hp')]
      refine hθ𝒰.2.1 (?_ : p ∈ K r)
      by_contra hp
      exact hy ⟨p, hoff ▸ hp, rfl⟩
    · exact hqV y hy'
  refine ⟨e₀ ∘ θ, w₀ ∘ θ, hθ𝒰.1, ⟨?_, ?_, ?_, hw₀s.comp θ.contMDiff, ?_,
    fun p hp => hw₀e (θ p) (hWO (hθW hp)), hθ, fun y hy => hTV ⟨hqT₀, (hin y hy).2⟩⟩,
    fun y hy => (hin y hy).1⟩
  · refine he₀.comp (f := fun p : offNode Ω κ r => (⟨θ p, hWO (hθW p.2)⟩ : O))
      (.of_comp _ O.isOpen.isOpenEmbedding_subtypeVal ?_)
    exact θ.toHomeomorph.isOpenEmbedding.comp (h.isOpen_off hr2).isOpenEmbedding_subtypeVal
  · exact he₀s.comp θ.contMDiff.contMDiffOn fun p hp => hWO (hθW hp)
  · intro p hp
    have h3 := he₀i (θ p) (hWO (hθW hp))
    have h4 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e₀ (θ p) :=
      (he₀s.contMDiffAt (O.isOpen.mem_nhds (hWO (hθW hp)))).mdifferentiableAt (by simp)
    rw [mfderiv_comp p h4 (θ.contMDiff.mdifferentiable (by simp) p)]
    exact h3.comp ((θ.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective
      (mem_univ p))
  · intro p hp
    exact hw₀b ((mem_boundary_iff_of_isOpenEmbedding θ.toHomeomorph.isOpenEmbedding p).2 hp)

/-- **The curves near a curve with a node** are small motions of it, and surfaces with tails and a
neck. -/
theorem exists_isTailed_of_around (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀)) (hu : u.IsHolomorphic (fun _ => J' t₀))
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {ε : Fin n → ℂ}
    (hε : IsNodeKind Ω ε) (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i → ∃ k, p = κ k 0)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k l, x = κ k 0 ∧ y = κ l 0)
    {x₀ y₀ : Series × Series} (hxy : HasSheetSeries φ Ω κ ε t₀ u.toFun x₀ y₀)
    (hy1 : ‖y₀.1 - Series.monomial 1‖ ≤ 1 / 8) {𝒰 : Set (u.carrier → X)}
    (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) {𝒯 : Set (Series × Series)} (h𝒯 : 𝒯 ∈ 𝓝 0) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e ∈ 𝒰) ∨
      ∃ T ∈ 𝒯, ∃ w ∈ 𝒰, IsTailed J' i φ U Ω κ ε (q.1, T) w ∧ IsClean E q.2 ∧
        IsNecked φ U Ω κ ε q.1 T w (range q.2.toFun) := by
  obtain ⟨r, hr, hr2, V, hV, hVu, h1⟩ :=
    h.exists_forall_isOuterPart hi hc hJ hσ hu hu' hε huL huu hxy hy1 h𝒰 h𝒯
  obtain ⟨T, hT, 𝒲, h𝒲, hTW⟩ := mem_prod_iff.1 h1
  filter_upwards [eventually_exists_isOuterPart hi hc hJ hσ hu hu' h huL huu hr hr2 h𝒲 hV hVu,
    (tendsto_fst_around t₀ u).eventually hT] with q hq hqT hqJ
  obtain ⟨e, w, hw, ho, hoV⟩ := hq hqJ
  exact hTW (mk_mem_prod hqT hw) q.2 e hqJ ho hoV

end BareCurves
