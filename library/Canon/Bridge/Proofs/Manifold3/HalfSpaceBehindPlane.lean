/-
The half-space behind an open plane in the boundary of a 3-manifold exhausted by balls.
-/
import Canon.Bridge.Proofs.Manifold3.HalfSpaceBehindDisc
import Canon.Lemmas.Port.Manifold.Collar

/-!
# The half-space behind a boundary plane

In a 3-manifold with boundary exhausted by closed balls the interior together with any open plane
of the boundary is a half-space: the plane is swept out by discs, and the half-spaces behind the
discs are cells of the monotone union theorem.

## Main results

* `Manifold3.exists_homeomorph_halfSpace`.
-/

noncomputable section

open Set Metric Function Topology TopManifold
open Canon (planeDisc)

namespace Manifold3

/-- **The half-space behind a boundary plane.**  In a 3-manifold exhausted by balls the interior
with a relatively open plane `E` of the boundary is the product of `E` and a half-line. -/
theorem exists_homeomorph_halfSpace {W : Type*} [TopologicalSpace W]
    (hW : IsTopologicalManifold 3 W) (hex : Canon.IsBallExhausted 3 (univ : Set W)) {E : Set W}
    (hE : E ⊆ boundary 3 W) (hEo : ∃ O, IsOpen O ∧ O ∩ boundary 3 W = E)
    (ψ : E ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    ∃ H : E × Ici (0 : ℝ) ≃ₜ ↥((boundary 3 W)ᶜ ∪ E),
      ∀ x : E, (H (x, ⟨0, self_mem_Ici⟩) : W) = x := by
  classical
  obtain ⟨O, hO, hOE⟩ := hEo
  have hbd : IsClosed (boundary 3 W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  set V := (boundary 3 W)ᶜ ∪ E with hV
  -- open parts of the plane give open parts of the half-space
  have hopen : ∀ O', IsOpen O' → IsOpen ((boundary 3 W)ᶜ ∪ O' ∩ E) := fun O' hO' => by
    have h : (boundary 3 W)ᶜ ∪ O' ∩ E = (boundary 3 W)ᶜ ∪ O' ∩ O := by
      rw [← hOE]
      ext x
      by_cases hx : x ∈ boundary 3 W <;> simp [hx]
    rw [h]
    exact hbd.isOpen_compl.union (hO'.inter hO)
  have := hW.t2Space
  have := hW.secondCountableTopology
  have := (⟨hW.t2Space, hW.secondCountableTopology, hW.exists_halfSpace_chart⟩ :
    Port.IsTopologicalManifoldWithBoundary 3 W).locallyCompactSpace
  have : LocallyCompactSpace V := by
    have h := hopen univ isOpen_univ
    rw [univ_inter] at h
    exact h.locallyCompactSpace
  set B : Set V := {z | z.1 ∈ boundary 3 W}
  let φ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  -- compact sets lie in half-spaces behind discs
  have hcell : ∀ C : Set V, IsCompact C → ∃ g : {x // 0 ≤ φ x} → V,
      IsOpenEmbedding g ∧ (∀ x, g x ∈ B ↔ φ x.1 = 0) ∧ C ⊆ range g := by
    intro C hC
    have hCE : IsCompact (Subtype.val ⁻¹' (Subtype.val '' C ∩ boundary 3 W) : Set E) :=
      IsInducing.subtypeVal.isCompact_preimage'
        ((hC.image continuous_subtype_val).inter_right hbd) fun x hx => by
          obtain ⟨⟨z, -, rfl⟩, hz⟩ := hx
          exact ⟨⟨_, z.2.resolve_left fun h => h hz⟩, rfl⟩
    obtain ⟨r, hr, hCr⟩ := (hCE.image ψ.continuous).isBounded.subset_ball_lt 0 0
    let d : planeDisc → W := fun x => (ψ.symm (r • x.1)).1
    have hd : IsEmbedding d := IsEmbedding.subtypeVal.comp (ψ.symm.isEmbedding.comp
      ((Homeomorph.smulOfNeZero r hr.ne').isEmbedding.comp IsEmbedding.subtypeVal))
    obtain ⟨v, hv⟩ := exists_homeomorph_halfSpace_of_isBallExhausted hW hex hd
      (range_subset_iff.2 fun x => hE (ψ.symm _).2)
    -- the disc is an open part of the plane
    obtain ⟨O', hO', hO'r⟩ := isOpen_induced_iff.1 (isOpen_ball.preimage ψ.continuous :
      IsOpen (ψ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r))
    have hdE : d '' {x | ‖x.1‖ < 1} = O' ∩ E := by
      ext x
      constructor
      · rintro ⟨u, hu : ‖u.1‖ < 1, rfl⟩
        refine ⟨hO'r.ge ?_, (ψ.symm _).2⟩
        rw [mem_preimage, ψ.apply_symm_apply, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr hu
      · rintro ⟨hx, hxE⟩
        have hlt : ‖ψ ⟨x, hxE⟩‖ < r := mem_ball_zero_iff.1 (hO'r.le hx)
        have h1 : ‖r⁻¹ • ψ ⟨x, hxE⟩‖ < 1 := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
          exact hlt
        refine ⟨⟨r⁻¹ • ψ ⟨x, hxE⟩, mem_closedBall_zero_iff.2 h1.le⟩, h1, ?_⟩
        simp [d, smul_smul, mul_inv_cancel₀ hr.ne']
    have hsub : (boundary 3 W)ᶜ ∪ d '' {x | ‖x.1‖ < 1} ⊆ V :=
      union_subset_union_right _ (hdE.subset.trans inter_subset_right)
    have hUo : IsOpen ((boundary 3 W)ᶜ ∪ d '' {x | ‖x.1‖ < 1}) := hdE ▸ hopen O' hO'
    let p : EuclideanSpace ℝ (Fin 2) ≃ₜ {x : planeDisc // ‖x.1‖ < 1} :=
      Homeomorph.unitBall.trans
        { toFun := fun u => ⟨⟨u.1, ball_subset_closedBall u.2⟩, mem_ball_zero_iff.1 u.2⟩
          invFun := fun x => ⟨x.1.1, mem_ball_zero_iff.2 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
    let q : {x // 0 ≤ φ x} ≃ₜ {x : planeDisc // ‖x.1‖ < 1} × Ici (0 : ℝ) :=
      { toFun := fun x => (p x.1.1, ⟨x.1.2, x.2⟩)
        invFun := fun z => ⟨(p.symm z.1, z.2.1), z.2.2⟩
        left_inv := fun x => Subtype.ext (Prod.ext (p.symm_apply_apply _) rfl)
        right_inv := fun z => Prod.ext (p.apply_symm_apply _) rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨inclusion hsub ∘ q.trans v,
      ⟨(IsEmbedding.inclusion hsub).comp (q.trans v).isEmbedding, ?_⟩, fun x => ?_, fun z hz => ?_⟩
    · rw [(q.trans v).surjective.range_comp, range_inclusion]
      exact hUo.preimage continuous_subtype_val
    · show (v (q x) : W) ∈ boundary 3 W ↔ x.1.2 = 0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu, hux⟩ := (v (q x)).2.resolve_left fun h' => h' h
        have := v.injective (Subtype.ext (hux.symm.trans (hv ⟨u, hu⟩).symm) :
          v (q x) = v (⟨u, hu⟩, ⟨0, self_mem_Ici⟩))
        exact congrArg (fun a => (a.2 : ℝ)) this
      · rw [show q x = (p x.1.1, ⟨0, self_mem_Ici⟩) from Prod.ext rfl (Subtype.ext h), hv]
        exact hE (ψ.symm _).2
    · rw [(q.trans v).surjective.range_comp, range_inclusion]
      show z.1 ∈ (boundary 3 W)ᶜ ∪ d '' {x | ‖x.1‖ < 1}
      rw [hdE]
      by_cases hzb : z.1 ∈ boundary 3 W
      · refine Or.inr ?_
        have hzE := z.2.resolve_left fun h => h hzb
        exact ⟨hO'r.ge (hCr (mem_image_of_mem ψ (show (⟨z.1, hzE⟩ : E) ∈ _ from
          ⟨mem_image_of_mem _ hz, hzb⟩))), hzE⟩
      · exact Or.inl hzb
  obtain ⟨e, he⟩ := Canon.exists_homeomorph_halfSpace_of_compact_subset_cell (B := B) hcell
  have hplane : ∀ u, (e ⟨(u, 0), le_rfl⟩ : W) ∈ E := fun u =>
    ((e ⟨(u, 0), le_rfl⟩).2).resolve_left fun h => h ((he ⟨(u, 0), le_rfl⟩).2 rfl)
  have hEV : ∀ x : E, (x : W) ∈ V := fun x => Or.inr x.2
  have hback : ∀ x : E,
      (⟨((e.symm ⟨x, hEV x⟩).1.1, 0), le_rfl⟩ : {z // 0 ≤ φ z}) = e.symm ⟨x, hEV x⟩ :=
    fun x => Subtype.ext (Prod.ext rfl ((he _).1 (by rw [e.apply_symm_apply]; exact hE x.2)).symm)
  let h : E ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => (e.symm ⟨x, hEV x⟩).1.1
      invFun := fun u => ⟨(e ⟨(u, 0), le_rfl⟩).1, hplane u⟩
      left_inv := fun x => Subtype.ext (by
        show (e _).1 = x.1
        rw [hback, e.apply_symm_apply])
      right_inv := fun u => by
        show (e.symm (e ⟨(u, 0), _⟩)).1.1 = u
        rw [e.symm_apply_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let w : E × Ici (0 : ℝ) ≃ₜ {x // 0 ≤ φ x} :=
    { toFun := fun q => ⟨(h q.1, q.2.1), q.2.2⟩
      invFun := fun z => (h.symm z.1.1, ⟨z.1.2, z.2⟩)
      left_inv := fun q => Prod.ext (h.symm_apply_apply _) rfl
      right_inv := fun z => Subtype.ext (Prod.ext (h.apply_symm_apply _) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨w.trans e, fun x => ?_⟩
  show (e ⟨((e.symm ⟨x, hEV x⟩).1.1, 0), _⟩).1 = x.1
  rw [hback, e.apply_symm_apply]

end Manifold3

end
