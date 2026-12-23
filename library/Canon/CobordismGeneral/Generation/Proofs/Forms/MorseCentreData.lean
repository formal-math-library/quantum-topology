import Canon.CobordismGeneral.Generation.Proofs.Classes.NegativeSubspace
import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Forms.PatchCharts
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The data at the centres of a Morse form

In a critical frame chart of a family with a Morse form of index `k` the Hessian of the last time
is, through a linear isomorphism, a form negative on the first `k` coordinates.  So the data there
have a negative subspace of dimension `k` and are not among those of the filtration at `k`.

## Main results

* `CobordismGeneral.Generation.IsMorseForm.exists_negative`: the negative subspace.
* `CobordismGeneral.Generation.not_isInFiltration_morseFormPart`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (coordinateFrame)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n k m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}

/-- **The Hessian at a critical point of a Morse form** is negative on a subspace of dimension
`k`. -/
theorem IsMorseForm.exists_negative (hk : k ≤ n + 1) (hform : IsMorseForm k σ.family.total univ)
    {p : σ.family.total} {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ∃ f : (Fin k → ℝ) →ₗ[ℝ] Coord (n + 1), Injective f ∧
      ∀ z, z ≠ 0 → (criticalData c (value σ p).2).hessian (f z) (f z) < 0 := by
  obtain ⟨N, dom, φ, F, hφ, hF, hB, ht⟩ := hform
  obtain ⟨q, hq, hqp⟩ := hφ.image_eq.superset
    (show p.1 ∈ univ ∩ σ.family.total from ⟨trivial, p.2⟩)
  obtain rfl : (⟨_, (hφ.mem_inter hq).2⟩ : σ.family.total) = p := Subtype.ext hqp
  set p : σ.family.total := ⟨_, (hφ.mem_inter hq).2⟩
  set M := coordinateFrame σ φ q
  have hM : ∀ j, inclLinear (n + 1) N (fibreDeriv φ q (M j)) = (value σ p).1 j :=
    fun j ↦ hφ.fibreDeriv_frame hq j
  set c₀ := planeChart φ q M
  obtain ⟨hc₀, hMli⟩ := hφ.isFrameChart_planeChart (x := p) hq rfl hM
  have hcrit₀ := (fderiv_time_eq_zero_iff hc₀ _).2 ((fderiv_time_eq_zero_iff hc _).1 hcrit)
  -- the last time along the chart
  have hA : ∀ ξ, HasFDerivAt (fun ξ ↦ q.1 + frameMap M ξ) (frameMap M) ξ := fun ξ ↦
    (frameMap M).hasFDerivAt.const_add q.1
  have hev : (fun ξ ↦ (c₀ ξ).2 (Fin.last n)) =ᶠ[𝓝 0] fun ξ ↦ F (q.1 + frameMap M ξ, q.2) := by
    filter_upwards [((hA 0).continuousAt.prodMk continuousAt_const).eventually
      (hφ.isOpen.mem_nhds (show (q.1 + frameMap M 0, q.2) ∈ dom by simpa using hq))] with ξ hξ
    exact (ht _ hξ).1
  have hd : fderiv ℝ (fun ξ ↦ F (q.1 + frameMap M ξ, q.2)) =
      fun ξ ↦ (fibreDeriv F (q.1 + frameMap M ξ, q.2)).comp (frameMap M) := funext fun ξ ↦
    (HasFDerivAt.comp (g := fun x ↦ F (x, q.2)) ξ
      (hF.hasFDerivAt (q := (q.1 + frameMap M ξ, q.2)) trivial) (hA ξ)).fderiv
  have h₂ : HasFDerivAt (fun ξ ↦ (fibreDeriv F (q.1 + frameMap M ξ, q.2)).comp (frameMap M))
      ((ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Coord (n + 1)) ℝ).flip (frameMap M) ∘L
        (fibreDeriv (fibreDeriv F) q ∘L frameMap M)) 0 := by
    have h' : HasFDerivAt (fun x ↦ fibreDeriv F (x, q.2)) (fibreDeriv (fibreDeriv F) q)
        (q.1 + frameMap M 0) := by
      rw [map_zero, add_zero]
      exact (hF.fibreDeriv isOpen_univ).hasFDerivAt (q := q) trivial
    exact ((ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Coord (n + 1)) ℝ).flip
      (frameMap M)).hasFDerivAt.comp (0 : Coord (n + 1))
        (HasFDerivAt.comp (g := fun x ↦ fibreDeriv F (x, q.2)) (0 : Coord (n + 1)) h' (hA 0))
  have hH : ∀ v w, (criticalData c₀ (value σ p).2).hessian v w =
      fibreDeriv (fibreDeriv F) q (frameMap M v) (frameMap M w) := fun v w ↦ by
    rw [criticalData_eq_ofJet hc₀.contDiffAt_snd]
    change fderiv ℝ (fderiv ℝ fun η ↦ (c₀ η).2 (Fin.last n)) 0 v w = _
    rw [hev.fderiv.fderiv_eq, hd, h₂.fderiv]
    rfl
  -- the frame is a basis
  have hMinj : Injective (frameMap M) := (bijective_frameMap hMli).1
  let e := LinearEquiv.ofBijective (frameMap M).toLinearMap (bijective_frameMap hMli)
  let f : (Fin k → ℝ) →ₗ[ℝ] Coord (n + 1) := e.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i ↦ if h : i.1 < k then LinearMap.proj ⟨i.1, h⟩ else 0
  have hf : ∀ z i, frameMap M (f z) i = if h : i.1 < k then z ⟨i.1, h⟩ else 0 := fun z i ↦ by
    change e (f z) i = _
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply]
    split_ifs with h <;> rfl
  have hfne : ∀ z, f z = 0 → z = 0 := fun z hz ↦ funext fun i ↦ by
    have := hf z (i.castLE hk)
    simpa [hz] using this.symm
  refine ⟨f, (injective_iff_map_eq_zero f).2 hfne, fun z hz ↦ ?_⟩
  have hQ : IsKernelDetermined fun J : CriticalData (n + 1) ↦ J.hessian (f z) (f z) < 0 :=
    fun z₁ z₂ _ h₁ _ _ h ↦ by simpa [ofJet, h₁] using h
  refine (criticalData_congr hQ p hc hc₀ hcrit hcrit₀).2 ?_
  change (criticalData c₀ (value σ p).2).hessian (f z) (f z) < 0
  rw [hH]
  exact (hB q).1 _ (fun h ↦ hz (hfne z (hMinj (h.trans (map_zero _).symm))))
    fun i hi ↦ by rw [hf, dif_neg hi.not_gt]

/-- **The data at the centres of a Morse form** are not among those of the filtration at its
index. -/
theorem not_isInFiltration_morseFormPart (hk : k ≤ n + 1) (h : morseFormPart n k σ univ)
    (p : σ.family.total) (c : Coord (n + 1) → Ambient (n + 1))
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ¬ CriticalData.IsInFiltration k (criticalData c (value σ p).2) := by
  obtain ⟨f, hf, hneg⟩ := IsMorseForm.exists_negative hk h hc hcrit
  exact CriticalData.not_isInFiltration_of_neg hf hneg

end CobordismGeneral.Generation
