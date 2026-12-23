import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchExtension
import Canon.CobordismLow.Structured.Proofs.Tower.Window

/-!
# Patches carried to nearby parameters

A patch of a window of a family at one parameter extends, around a compact set of its points, to
the parameters nearby: every open part of the extension is a patch of an open part of the family,
and at the parameter the points are those of the patch.

## Main results

* `CobordismLow.Sites.IsPatchOf.exists_near`
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.Sites

variable {D : FieldType 2} {m m' : ℕ} {k k' : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k a} {x : Canon.TopologicalSimplex a.len}
  {c : Tower.Scale 0} {j N : ℕ}
  {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
  {W : Set (Point 2 0)} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex 0)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- A patch of a window carries, around a compact set of its points, to the parameters nearby:
the points at the parameter stay, and every open part parametrises an open part of the family. -/
theorem IsPatchOf.exists_near (h : IsPatchOf ρ.family.total W dom φ)
    (hw : Tower.IsWindowAt σ x c j ρ) (pt : Canon.TopologicalSimplex 0) {K : Set (Point 2 a.len)}
    (hK : IsCompact K)
    (hKW : ∀ z ∈ K, z.2 = x ∧ ((z.1, pt) : Point 2 0) ∈ W ∩ ρ.family.total) :
    ∃ (N' : ℕ) (U : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
      (ψ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × (Fin 2 → ℝ))
      (C : Set (Fin 2 → ℝ)),
      IsOpen U ∧ IsCompact C ∧ (∀ e ∈ C, (e, x) ∈ U) ∧ IsSmoothAlongFibres ψ U ∧
      InjOn (fun q ↦ (ψ q, q.2)) U ∧ (∀ q ∈ U, Function.Injective (fibreDeriv ψ q)) ∧
      (∀ e, (e, x) ∈ U →
        (e, pt) ∈ dom ∧ inclLinear 2 N' (ψ (e, x)) = inclLinear 2 N (φ (e, pt))) ∧
      (∀ z ∈ K, ∃ e ∈ C, inclPoint N' (ψ (e, x), x) = z) ∧
      ∀ D ⊆ U, IsOpen D → ∃ W' : Set (Point 2 a.len), IsOpen W' ∧
        IsPatchOf σ.family.total W' D ψ := by
  obtain ⟨N', hN', hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  -- the patch in the coordinates of the family
  let L := (projLinear 2 N').comp (inclLinear 2 N)
  let dom₀ := {e : Fin 2 → ℝ | (e, pt) ∈ dom}
  let φ₀ := fun e ↦ L (φ (e, pt))
  have hdom₀ : IsOpen dom₀ := h.isOpen.preimage (Continuous.prodMk_left pt)
  have hmem : ∀ e ∈ dom₀, (φ₀ e, x) ∈ inclPoint N' ⁻¹' σ.family.total ∧
      inclLinear 2 N' (φ₀ e) = inclLinear 2 N (φ (e, pt)) := fun e he ↦ by
    have hρ : ((inclLinear 2 N (φ (e, pt)), pt) : Point 2 0) ∈ ρ.family.total := by
      have := h.image_eq.subset (mem_image_of_mem _ he)
      rw [inclPoint_eq] at this
      exact this.2
    have hσ : ((inclLinear 2 N (φ (e, pt)), x) : Point 2 a.len) ∈ σ.family.total :=
      ((hw.mem_iff _).1 hρ).2
    have e₁ := inclPoint_projLinear (hN' _ hσ)
    refine ⟨?_, congrArg Prod.fst ((inclPoint_eq (φ₀ e, x)).symm.trans e₁)⟩
    show inclPoint N' _ ∈ σ.family.total
    exact e₁.symm ▸ hσ
  have hφ₀ : ContDiffOn ℝ ∞ φ₀ dom₀ := fun e he ↦
    ((h.smooth.comp_left L).1 (e, pt) he).contDiffWithinAt
  have hinj : InjOn φ₀ dom₀ := fun e he e' he' hee ↦ by
    have e₂ : inclLinear 2 N (φ (e, pt)) = inclLinear 2 N (φ (e', pt)) := by
      rw [← (hmem e he).2, ← (hmem e' he').2, hee]
    exact congrArg Prod.fst (h.injOn he he'
      (Prod.ext (Function.LeftInverse.injective projLinear_inclLinear e₂) rfl))
  have himm : ∀ e ∈ dom₀, Function.Injective (fderiv ℝ φ₀ e) := fun e he u v huv ↦ by
    refine h.injective_fibreDeriv (e, pt) he ?_
    let M := (projLinear 2 N).comp (inclLinear 2 N')
    have hev : (fun e ↦ M (φ₀ e)) =ᶠ[𝓝 e] fun e ↦ φ (e, pt) :=
      eventually_of_mem (hdom₀.mem_nhds he) fun e' he' ↦ by
        show projLinear 2 N (inclLinear 2 N' (φ₀ e')) = φ (e', pt)
        rw [(hmem e' he').2, projLinear_inclLinear]
    have hd := ((M.hasFDerivAt.comp e ((hφ₀.contDiffAt (hdom₀.mem_nhds he)).differentiableAt
      (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
        (h.smooth.hasFDerivAt (q := (e, pt)) he)
    exact (DFunLike.congr_fun hd u).symm.trans ((congrArg M huv).trans (DFunLike.congr_fun hd v))
  -- compact coordinates of the compact set
  have hKσ : ∀ z ∈ K, z ∈ σ.family.total := fun z hz ↦ by
    have := ((hw.mem_iff _).1 (hKW z hz).2.2).2
    rwa [← (hKW z hz).1] at this
  obtain ⟨C, hC, hC₀, hKC⟩ := exists_compact_preimage hfam (Module.finrank_fin_fun ℝ) hdom₀ hφ₀
    (x := x) (fun e he ↦ (hmem e he).1) himm
    (hK.image (by fun_prop : Continuous fun z : Point 2 a.len ↦ projLinear 2 N' z.1))
    (by
      rintro _ ⟨z, hz, rfl⟩
      show inclPoint N' _ ∈ σ.family.total
      rw [← (hKW z hz).1, inclPoint_projLinear (hN' z (hKσ z hz))]
      exact hKσ z hz)
    (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨e, s⟩, he, hez⟩ := h.image_eq.superset (hKW z hz).2
      obtain rfl : s = pt := congrArg Prod.snd hez
      refine ⟨e, he, ?_⟩
      have hz₁ := congrArg Prod.fst hez
      simp only [inclPoint_eq] at hz₁
      show projLinear 2 N' (inclLinear 2 N (φ (e, s))) = _
      rw [hz₁])
  -- the extension
  obtain ⟨U, ψ, hU, hCU, hψ, hψinj, hψimm, hψS, hψx⟩ :=
    exists_immersion_extension hfam hdom₀ hφ₀ (fun e he ↦ (hmem e he).1) hinj himm hC hC₀
  refine ⟨N', U, ψ, C, hU, hC, fun e he ↦ hCU ⟨he, rfl⟩, hψ, hψinj, hψimm,
    fun e he ↦ ⟨(hψx e he).1, ?_⟩, fun z hz ↦ ?_, fun D hD hDo ↦
      exists_isPatchOf_of_immersion hN' hfam hDo (hψ.mono hD) (hψinj.mono hD)
        (fun q hq ↦ hψimm q (hD hq)) fun q hq ↦ hψS q (hD hq)⟩
  · rw [(hψx e he).2]
    exact (hmem e (hψx e he).1).2
  · obtain ⟨e, he, hez⟩ := hKC (mem_image_of_mem _ hz)
    refine ⟨e, he, ?_⟩
    rw [(hψx e (hCU ⟨he, rfl⟩)).2, hez, ← (hKW z hz).1]
    exact inclPoint_projLinear (hN' z (hKσ z hz))

end CobordismLow.Sites
