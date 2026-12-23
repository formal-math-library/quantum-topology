/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineComplement
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopSweep

/-!
# The complement of the loops in the handlebody

Off the circles of the loops and the sector of their coupon the handlebody of positive genus is
the product of its surface and a half-open interval: collapse the sector and use the sweep.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_homeomorph_loop_compl`: the product structure.
-/

open Set Function SkeinStructure.GraphBasis

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The surface of the handlebody is off the loops. -/
theorem notMem_loopSupport {g : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ surfaceInSpace g) :
    p ∉ loopSupport g := fun h => by
  obtain ⟨hz, hr⟩ := h
  have hflat : (p.1, p.2.1) ∈ Model.flat g := by
    rcases hr with ⟨i, hi, he⟩ | ⟨hr, ha⟩
    · have h := planePoint_mem_flat_of_near (g := g) hi (w := planeCoord (p.1, p.2.1))
        (by rw [he, sub_self, abs_zero]; norm_num)
      rwa [planePoint_planeCoord] at h
    · have hne := ne_zero_of_mem_radii g hr
      have hre : (planeCoord (p.1, p.2.1)).re ≤ 0 := by
        have hlt : |Complex.arg (-planeCoord (p.1, p.2.1))| < Real.pi / 2 :=
          ha.trans_lt (by linarith [Real.pi_pos])
        rcases Complex.abs_arg_lt_pi_div_two_iff.1 hlt with h | h
        · simpa using h.le
        · exact absurd (neg_eq_zero.1 h) hne
      have h := planePoint_mem_flat_of_re_nonpos (g := g) hre
        (by have := hr.1; simp only [innerRadius] at this; linarith)
        (by linarith [hr.2])
      rwa [planePoint_planeCoord] at h
  have hp' : p.2.2 ^ 2 = sheetProfile g (p.1, p.2.1) := hp
  rw [sheetProfile_of_mem_flat g hflat, hz, zero_pow two_ne_zero] at hp'
  exact (pow_pos (sheetHeight_pos g) 2).ne hp'

/-- **Off the loops and their coupon the handlebody is its surface times `[0, 1)`.** -/
theorem exists_homeomorph_loop_compl {g : ℕ} (hg : 0 < g) :
    ∃ h : {p : Model.solid g // p.1 ∉ loopSupport g} ≃ₜ surfaceInSpace g × Ico (0 : ℝ) 1,
      ∀ x p, x.1.1 = p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have := isCompact_iff_compactSpace.1 (isCompact_solid g)
  let q : Model.solid g → Model.solid g := fun p =>
    ⟨loopCollapse g p, (loopCollapse_mem_solid_iff g p).2 p.2⟩
  let A : Set (Model.solid g) := {p | (p.1.1, p.1.2.1) ∈ loopCore g ∧ p.1.2.2 = 0}
  have hqA : ∀ p, p ∈ q ⁻¹' A ↔ p.1 ∈ loopSupport g := fun p =>
    loopCollapse_mem_core_iff g p.1
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_compl_preimage (f := q)
    (((continuous_loopCollapse g).comp continuous_subtype_val).subtype_mk _) A
    (fun a ha b hb h => Subtype.ext (loopCollapse_injOn g (fun hh => ha ((hqA a).2 hh))
      (fun hh => hb ((hqA b).2 hh)) (congrArg Subtype.val h)))
    fun y _ => by
      obtain ⟨p, hp, e⟩ := exists_loopCollapse_eq g y.2
      exact ⟨⟨p, hp⟩, Subtype.ext e⟩
  let assoc : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm
  let D : Set (ℝ × ℝ) := {q | 0 ≤ sheetProfile g q}
  have hsolid : ∀ p, p ∈ Model.solid g ↔ assoc p ∈ PlanarSweep.solid (sheetProfile g) D :=
    fun p => (mem_solid_iff g).trans
      ⟨fun h => ⟨(sq_nonneg p.2.2).trans h, h⟩, fun h => h.2⟩
  have hsurf : ∀ p, p ∈ surfaceInSpace g ↔
      assoc p ∈ PlanarSweep.solidSurface (sheetProfile g) D :=
    fun p => ⟨fun h => ⟨(sq_nonneg p.2.2).trans_eq h, h⟩, fun h => h.2⟩
  obtain ⟨e₂, he₂⟩ := (loopSweep hg).exists_homeomorph_solid_compl (continuous_sheetProfile g)
    (fun b => (loopFlow_spec hg b 0).1 rfl) (fun b s hs => (loopFlow_spec hg b s).2.1 hs.ne')
    (empty_subset _)
  let a₁ : {p : Model.solid g // p.1 ∉ loopSupport g} ≃ₜ ((q ⁻¹' A)ᶜ : Set _) :=
    (Homeomorph.refl _).subtype fun p => not_congr (hqA p).symm
  let a₂ : (Aᶜ : Set _) ≃ₜ {p : PlanarSweep.solid (sheetProfile g) D //
        p.1 ∉ PlanarSweep.coreSet (sheetProfile g) (loopCore g) ∅} :=
    (assoc.subtype hsolid).subtype fun p => not_congr
      ⟨fun h => Or.inl h, fun h => h.elim id fun h => absurd h.1 (notMem_empty _)⟩
  let a₃ : {p : PlanarSweep.solidSurface (sheetProfile g) D //
        p.1 ∉ PlanarSweep.feetSet (sheetProfile g) ∅} ≃ₜ surfaceInSpace g :=
    { toFun := fun p => (assoc.subtype hsurf).symm p.1
      invFun := fun p => ⟨assoc.subtype hsurf p, fun h => notMem_empty _ h.1⟩
      left_inv := fun p => Subtype.ext ((assoc.subtype hsurf).apply_symm_apply p.1)
      right_inv := fun p => (assoc.subtype hsurf).symm_apply_apply p
      continuous_toFun := (assoc.subtype hsurf).symm.continuous.comp continuous_subtype_val
      continuous_invFun := (assoc.subtype hsurf).continuous.subtype_mk _ }
  refine ⟨a₁.trans <| e₁.trans <| a₂.trans <| e₂.trans <| a₃.prodCongr (Homeomorph.refl _),
    fun x p hxp => ?_⟩
  have hp : p.1.2.2 ^ 2 = sheetProfile g (p.1.1, p.1.2.1) := p.2
  have h1 : ((e₁ (a₁ x)).1 : ℝ × ℝ × ℝ) = p.1 :=
    (congrArg Subtype.val (he₁ (a₁ x))).trans
      ((congrArg (loopCollapse g) hxp).trans (loopCollapse_of_sq_eq g hp))
  show Prod.map a₃ id (e₂ (a₂ (e₁ (a₁ x)))) = _
  rw [he₂ (a₂ (e₁ (a₁ x))) (a₃.symm p) (congrArg assoc h1)]
  exact Prod.ext (a₃.apply_symm_apply p) rfl

end FieldTheoryResults.SurgeryHQFT

end
