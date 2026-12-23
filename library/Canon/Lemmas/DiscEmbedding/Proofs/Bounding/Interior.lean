import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.EmbeddedDisc
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Port.Manifold.Recharting

/-!
# Embedded discs on null circles in the interior

The embedded disc of `Proofs.Bounding.EmbeddedDisc` for four-manifolds with any model: a germ of a
tube about a circle which is null-homotopic in an open set of interior points extends, up to one
turn of the second plane, to an open embedding of `ℂ × ℂ` into that set.

## Main results

* `DiscEmbedding.exists_planeChart_in`: the extension.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

@[simp] theorem turnPlane_zero (q : ℂ × ℂ) : turnPlane 0 q = q := by simp [turnPlane]

/-- **Null-homotopic circles in the interior bound embedded discs.** -/
theorem exists_planeChart_in [T2Space M] [SecondCountableTopology M] (hdim : finrank ℝ EM = 4)
    {O : Set M} (hO : IsOpen O) (hOint : O ⊆ J.interior M) {T : ℂ × ℂ → M}
    (hT : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ T (unitLoop θ))
    (hTi : Injective fun θ => T (unitLoop θ)) {γ : C(Circle, ↥O)}
    (hγ : ∀ θ, (γ θ : M) = T (unitLoop θ)) (hnull : γ.Nullhomotopic) :
    ∃ E : ℂ × ℂ → M, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ E ∧ Injective E ∧ range E ⊆ O ∧
      ∃ k : ℤ, (k = 0 ∨ k = 1 ∨ k = -1) ∧
        ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), T q = E (turnPlane k q) := by
  classical
  let U : TopologicalSpace.Opens M := ⟨O, hO⟩
  let N : Type _ := ULift.{0} U
  have hint : ∀ x : U, J.IsInteriorPoint x := fun x =>
    J.isInteriorPoint_iff_isInteriorPoint_val.2 (hOint x.2)
  obtain ⟨L⟩ : Nonempty (EM ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let := Port.rechartedSpace (I := J) (Homeomorph.ulift : N ≃ₜ U) hint L
  have : IsManifold (𝓡 4) ∞ N := Port.isManifold_rechartedSpace (I := J) _ _ L
  have : SecondCountableTopology N := (Homeomorph.ulift : N ≃ₜ U).secondCountableTopology
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) N
  obtain ⟨h₁, h₂⟩ := Port.contMDiff_rechartedSpace (I := J) (Homeomorph.ulift : N ≃ₜ U) hint L
  let e : N ≃ₘ^∞⟮𝓡 4, J⟯ U :=
    { toEquiv := (Homeomorph.ulift : N ≃ₜ U).toEquiv
      contMDiff_toFun := h₁
      contMDiff_invFun := h₂ }
  let κ : N → M := fun x => x.down.1
  have hκ : IsLocalDiffeomorph (𝓡 4) J ∞ κ := fun x =>
    IsLocalDiffeomorphAt.comp (f := e) (g := Subtype.val) _ _ (e.isLocalDiffeomorph x)
      (FactorizationHomology.isLocalDiffeomorph_opens_val U _)
  have hκi : Injective κ := fun a b h => ULift.ext _ _ (Subtype.ext h)
  -- the germ in the copy of `O`
  let T' : ℂ × ℂ → N := fun q => if h : T q ∈ O then ULift.up ⟨T q, h⟩ else ULift.up (γ 1)
  have hTO : ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), κ (T' q) = T q := fun θ => by
    filter_upwards [(hT θ).contMDiffAt.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hγ θ ▸ (γ θ).2))] with q hq
    simp [κ, T', dif_pos (show T q ∈ O from hq)]
  have hT' : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ T' (unitLoop θ) := fun θ => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hκi (hκ _) ?_
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hT θ)
      ((hTO θ).mono fun q hq => hq.symm)
  have hval : ∀ θ, T' (unitLoop θ) = ULift.up (γ θ) := fun θ =>
    hκi ((hTO θ).self_of_nhds.trans (hγ θ).symm)
  let c : C(Circle, N) := ⟨fun θ => ULift.up (γ θ), by fun_prop⟩
  obtain ⟨x₀, ⟨H⟩⟩ := hnull
  obtain ⟨E, hE, hEi, -, hgerm⟩ := exists_planeChart_of_nullHomotopic hT'
    (fun a b h => hTi (by simpa [κ, hγ] using congrArg κ ((hval a).symm.trans (h.trans (hval b)))))
    isOpen_univ (c := c) (fun θ => (hval θ).symm) (x₀ := ULift.up x₀)
    { toFun := fun p => ULift.up (H p)
      continuous_toFun := by fun_prop
      map_zero_left := fun θ => congrArg ULift.up (H.apply_zero θ)
      map_one_left := fun θ => congrArg ULift.up (H.apply_one θ) }
    fun _ => mem_univ _
  refine ⟨fun q => κ (E q), fun q => IsLocalDiffeomorphAt.comp (f := E) (g := κ) _ _ (hE q) (hκ _),
    hκi.comp hEi, range_subset_iff.2 fun q => (E q).down.2, ?_⟩
  obtain ⟨k, hk, h⟩ : ∃ k : ℤ, (k = 0 ∨ k = 1 ∨ k = -1) ∧
      ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), T' q = E (turnPlane k q) := by
    rcases hgerm with h | ⟨k, hk, h⟩
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨k, Or.inr hk, h⟩
  refine ⟨k, hk, fun θ => ?_⟩
  filter_upwards [h θ, hTO θ] with q h1 h2
  rw [← h2, h1]

end DiscEmbedding
