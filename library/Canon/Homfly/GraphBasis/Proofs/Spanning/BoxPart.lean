/-
The part of a diagram in a box as a diagram.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Inner

/-!
# The part of a diagram in a box as a diagram

When the faces of a box are cut and the bases at them end vertically at the points of two
boundaries, the ribbons and coupons in the box are a diagram between these boundaries.

## Main results

* `SkeinStructure.GraphBasis.exists_boxPart`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The inverse of a homothety onto a box is a homothety. -/
theorem boxInv_eq_boxMap (o : ℝ × ℝ × ℝ) (ε : ℝ) : boxInv o ε = boxMap (-(ε⁻¹ • o)) ε⁻¹ :=
  funext fun p => by rw [boxInv, boxMap, smul_sub]; abel

/-- **The part in a box is a diagram.** -/
theorem exists_boxPart (D : Diagram A B) {o : ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    {X Y : Boundary C} (h : HasCutFaces D o ε)
    (hK : ∀ c ∈ innerCoupons D o ε, ∀ q ∈ unitSquare, D.plaque c q ∈ boxMap o ε '' openCube)
    (hend : ∀ r ∈ innerRibbons D o ε, ∀ e, D.graph.annular r = false →
      (∀ c ∈ innerCoupons D o ε, ∀ side, (r, e) ∉ D.graph.legs c side) →
        ∃ top, ∃ a ∈ (if top then Y else X).pts, D.colouring.ribbon r = a.2.2.1 ∧
          a.2.2.2 = D.graph.upward (r, e) top ∧
          IsVerticalEnd (fun s => boxInv o ε (D.strand r s)) (fun s => ε⁻¹ • D.framing r s)
            e top a.1 a.2.1)
    (hcov : ∀ top, ∀ a ∈ (if top then Y else X).pts, ∃ r ∈ innerRibbons D o ε,
      ∃ s ∈ Icc (0 : ℝ) 1, boxInv o ε (D.strand r s) = (a.1.1, a.1.2, level top)) :
    ∃ F : Diagram X Y,
      (∀ z ∈ F.figure.1,
        (boxMap o ε z.1, ε • z.2.1, ε • z.2.2.1, z.2.2.2) ∈ D.figure.1) ∧
      (∀ z ∈ D.figure.1, z.1 ∈ boxMap o ε '' openCube →
        (boxInv o ε z.1, ε⁻¹ • z.2.1, ε⁻¹ • z.2.2.1, z.2.2.2) ∈ F.figure.1) ∧
      F.figure.2 = {w | (boxMap o ε ∘ w.1, w.2) ∈ D.figure.2 ∧ ∀ q, w.1 q ∈ openCube} := by
  classical
  have hε0 : ε ≠ 0 := hε.ne'
  have hinv : ∀ {p : ℝ × ℝ × ℝ}, p ∈ boxMap o ε '' openCube → boxInv o ε p ∈ openCube := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [boxInv_boxMap hε0]
  have hinj : Function.Injective (boxInv o ε) := fun p q e => by
    rw [← boxMap_boxInv (o := o) hε0 p, e, boxMap_boxInv hε0]
  have hcd : ContDiff ℝ ∞ (boxInv o ε) := boxInv_eq_boxMap o ε ▸ contDiff_boxMap
  set R := innerRibbons D o ε
  set K := innerCoupons D o ε
  let eR : Fin (Nat.card R) ≃ R := (Finite.equivFin R).symm
  let eK : Fin (Nat.card K) ≃ K := (Finite.equivFin K).symm
  have hleg : ∀ c : K, ∀ top, ∀ b ∈ D.graph.legs c top, b.1 ∈ R := by
    intro c top b hb
    obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c top
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
    have hb' := (hall.get i.2 hi').1
    rw [show (D.graph.legs c top).get ⟨i.1, i.2⟩ = b from hi] at hb'
    exact ⟨_, level_mem_Icc b.2, hb'.symm ▸ hK c c.2 _
      ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc top⟩⟩
  let G : RibbonGraphB :=
    { ribbons := Nat.card R
      coupons := Nat.card K
      dir := fun i => D.graph.dir (eR i)
      annular := fun i => D.graph.annular (eR i)
      legs := fun c top => (D.graph.legs (eK c) top).pmap
        (fun b hb => (eR.symm ⟨b.1, hb⟩, b.2)) (hleg (eK c) top)
      legs_nodup := fun c top => (D.graph.legs_nodup _ top).pmap fun b _ b' _ e => by
        simp only [Prod.mk.injEq, eR.symm.injective.eq_iff, Subtype.mk.injEq] at e
        exact Prod.ext e.1 e.2
      legs_disjoint := fun c top c' top' hne b hb hb' => by
        obtain ⟨b₁, hb₁, rfl⟩ := List.mem_pmap.1 hb
        obtain ⟨b₂, hb₂, e⟩ := List.mem_pmap.1 hb'
        simp only [Prod.mk.injEq, eR.symm.injective.eq_iff, Subtype.mk.injEq] at e
        obtain rfl : b₂ = b₁ := Prod.ext e.1 e.2
        refine D.graph.legs_disjoint _ top _ top' (fun e => hne ?_) hb₁ hb₂
        simp only [Prod.mk.injEq] at e
        rw [eK.injective (Subtype.ext e.1), e.2]
      annular_not_leg := fun i e c top hi hb => by
        obtain ⟨b, hb', he⟩ := List.mem_pmap.1 hb
        simp only [Prod.mk.injEq, Equiv.symm_apply_eq] at he
        exact D.graph.annular_not_leg _ e _ top hi (by rw [← he.1, ← he.2]; exact hb') }
  have hmem : ∀ i e c top, (i, e) ∈ G.legs c top ↔ ((eR i).1, e) ∈ D.graph.legs (eK c) top := by
    intro i e c top
    refine ⟨fun hb => ?_, fun hb => List.mem_pmap.2
      ⟨_, hb, Prod.ext (eR.symm_apply_apply i) rfl⟩⟩
    obtain ⟨b, hb', he⟩ := List.mem_pmap.1 hb
    simp only [Prod.mk.injEq, Equiv.symm_apply_eq] at he
    rw [← he.1, ← he.2]
    exact hb'
  let col : Fin G.ribbons → C := fun i => D.colouring.ribbon (eR i)
  have hcol : ∀ c top, G.baseColour col c top =
      D.graph.baseColour D.colouring.ribbon (eK c) top := fun c top => by
    simp only [RibbonGraphB.baseColour, G, List.map_pmap]
    rw [← List.pmap_eq_map (f := D.graph.legColour D.colouring.ribbon !top) (hleg (eK c) top)]
    refine congrArg tensorList (List.pmap_congr_left _ fun b _ hb _ => ?_)
    exact congrArg (fun x => D.graph.legColour D.colouring.ribbon (!top) (x, b.2))
      (congrArg Subtype.val (eR.apply_symm_apply ⟨b.1, hb⟩))
  have hfree : ∀ i e, G.IsFree (i, e) ↔
      D.graph.annular (eR i) = false ∧ ∀ c ∈ K, ∀ side, ((eR i).1, e) ∉ D.graph.legs c side := by
    intro i e
    refine and_congr_right fun _ => ⟨fun hb c hc side hl => hb (eK.symm ⟨c, hc⟩) side
      ((hmem _ _ _ _).2 (by rwa [eK.apply_symm_apply])), fun hb c side hl => hb _ (eK c).2 side
        ((hmem _ _ _ _).1 hl)⟩
  let F : Diagram X Y :=
    { graph := G
      colouring := ⟨col, fun c => eqToHom (hcol c false) ≫ D.colouring.coupon (eK c) ≫
        eqToHom (hcol c true).symm⟩
      strand := fun i s => boxInv o ε (D.strand (eR i) s)
      framing := fun i s => ε⁻¹ • D.framing (eR i) s
      plaque := fun c q => boxInv o ε (D.plaque (eK c) q)
      boundary_covered := fun top a ha => by
        obtain ⟨r, hr, s, hs, hrs⟩ := hcov top a ha
        have hc : D.strand r s ∈ boxMap o ε '' closedCube := h.mem_closedCube hε0 hr hs
        have hno : D.strand r s ∉ boxMap o ε '' openCube := fun ho => by
          have := hinv ho
          rw [hrs] at this
          cases top <;> simp [openCube, level] at this
        obtain ⟨e, rfl, c, side, hl⟩ := h.eq_level hε0 hs hc hno
        refine ⟨(eR.symm ⟨r, hr⟩, e), (hfree _ _).2 ⟨?_, fun c' hc' side' hl' => ?_⟩, ?_⟩
        · rw [eR.apply_symm_apply]
          by_contra hann
          exact D.graph.annular_not_leg r e c side (by simpa using hann) hl
        · rw [eR.apply_symm_apply] at hl'
          obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c' side'
          obtain ⟨i, hi⟩ := List.get_of_mem hl'
          have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
          have hb' := (hall.get i.2 hi').1
          rw [show (D.graph.legs c' side').get ⟨i.1, i.2⟩ = (r, e) from hi] at hb'
          exact hno (hb'.symm ▸ hK c' hc' _
            ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side'⟩)
        · show boxInv o ε (D.strand (eR (eR.symm ⟨r, hr⟩)) _) = _
          rw [eR.apply_symm_apply]
          exact hrs
      plaque_upward := fun c q hq => by
        simp only [boxInv_eq_boxMap]
        rw [fderiv_boxMap_comp ((D.plaque_contDiff _).differentiable (by simp) _)]
        exact mul_pos (inv_pos.2 hε) (D.plaque_upward _ q hq)
      strand_contDiff := fun i => hcd.comp (D.strand_contDiff _)
      framing_contDiff := fun i => (D.framing_contDiff _).const_smul ε⁻¹
      plaque_contDiff := fun c => hcd.comp (D.plaque_contDiff _)
      framing_independent := fun i s hs => by
        simp only [boxInv_eq_boxMap]
        rw [deriv_boxMap_comp ((D.strand_contDiff _).differentiable (by simp) _)]
        have := LinearIndependent.pair_iff.1 (D.framing_independent (eR i) s hs)
        refine LinearIndependent.pair_iff.2 fun a b hab => this a b ?_
        rw [smul_comm a, smul_comm b, ← smul_add] at hab
        exact (smul_eq_zero.1 hab).resolve_left (inv_ne_zero hε0)
      plaque_immersion := fun c q hq u v huv => by
        simp only [boxInv_eq_boxMap] at huv
        rw [fderiv_boxMap_comp ((D.plaque_contDiff _).differentiable (by simp) _)] at huv
        exact D.plaque_immersion _ q hq (smul_right_injective _ (inv_ne_zero hε0) huv)
      annular_periodic := fun i hi =>
        ⟨fun s => congrArg (boxInv o ε) ((D.annular_periodic _ hi).1 s),
          fun s => congrArg (ε⁻¹ • ·) ((D.annular_periodic _ hi).2 s)⟩
      strand_injective := fun i i' s s' hs hs' e => by
        obtain ⟨h1, h2⟩ := D.strand_injective _ _ s s' hs hs' (hinj e)
        exact ⟨eR.injective (Subtype.ext h1), h2⟩
      plaque_injective := fun c c' q q' hq hq' e => by
        obtain ⟨h1, h2⟩ := D.plaque_injective _ _ q q' hq hq' (hinj e)
        exact ⟨eK.injective (Subtype.ext h1), h2⟩
      strand_plaque := fun i c s q hs hq e => by
        obtain ⟨e', top, h1, h2, h3⟩ := D.strand_plaque _ _ s q hs hq (hinj e)
        exact ⟨e', top, (hmem i e' c top).2 h1, h2, h3⟩
      legs_attached := fun c top => by
        obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached (eK c) top
        refine ⟨xs, h1, h2, Replace.forall₂_pmap _ (fun b hb x hx => ?_) h3⟩
        simp only [Equiv.apply_symm_apply, boxInv_eq_boxMap]
        exact IsLegAt.boxMap (inv_pos.2 hε) ((D.strand_contDiff _).differentiable (by simp))
          ((D.plaque_contDiff _).differentiable (by simp)) hx
      strand_mem_openCube := fun i s hs hfr => by
        refine hinv (by_contra fun ho => ?_)
        obtain ⟨e, rfl, c, side, hl⟩ :=
          h.eq_level hε0 hs (h.mem_closedCube hε0 (eR i).2 hs) ho
        refine hfr e ((hfree i e).2 ⟨?_, fun c' hc' side' hl' => ho ?_⟩) rfl
        · by_contra hann
          exact D.graph.annular_not_leg _ e c side (by simpa using hann) hl
        · obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c' side'
          obtain ⟨j, hj⟩ := List.get_of_mem hl'
          have hj' : j.1 < xs.length := hall.length_eq ▸ j.2
          have hb' := (hall.get j.2 hj').1
          rw [show (D.graph.legs c' side').get ⟨j.1, j.2⟩ = ((eR i).1, e) from hj] at hb'
          exact hb'.symm ▸ hK c' hc' _
            ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc side'⟩
      plaque_mem_openCube := fun c q hq => hinv (hK _ (eK c).2 q hq)
      free_end := fun b hb => by
        obtain ⟨i, e⟩ := b
        exact hend _ (eR i).2 e ((hfree i e).1 hb).1 ((hfree i e).1 hb).2 }
  refine ⟨F, ?_, ?_, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro _ ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨eR i, s, hs, a, ha, b, hb, c, ?_⟩
    simp only [F, boxMap_boxInv hε0]
    simp only [boxInv_eq_boxMap]
    rw [deriv_boxMap_comp ((D.strand_contDiff _).differentiable (by simp) _)]
    simp only [smul_add, smul_smul, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, rfl⟩
    · congr 1
      field_simp
      rfl
    · congr 2 <;> field_simp
  · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ hin
    refine ⟨eR.symm ⟨r, s, hs, hin⟩, s, hs, a, ha, b, hb, c, ?_⟩
    have hr : eR (eR.symm ⟨r, s, hs, hin⟩) = ⟨r, s, hs, hin⟩ := eR.apply_symm_apply _
    show _ = (boxInv o ε (D.strand (eR (eR.symm ⟨r, s, hs, hin⟩)) s),
      (a * outward (D.graph.dir (eR (eR.symm ⟨r, s, hs, hin⟩)))) •
        deriv (boxInv o ε ∘ D.strand (eR (eR.symm ⟨r, s, hs, hin⟩))) s,
      b • (ε⁻¹ • D.framing (eR (eR.symm ⟨r, s, hs, hin⟩)) s) +
        c • deriv (boxInv o ε ∘ D.strand (eR (eR.symm ⟨r, s, hs, hin⟩))) s,
      D.colouring.ribbon (eR (eR.symm ⟨r, s, hs, hin⟩)))
    rw [hr]
    simp only [boxInv_eq_boxMap, Function.comp_def]
    rw [deriv_boxMap_comp ((D.strand_contDiff _).differentiable (by simp) _)]
    simp only [smul_add, smul_smul, Prod.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · congr 1
      ring
    · congr 2 <;> ring
  · rintro ⟨c, rfl⟩
    refine ⟨⟨(eK c).1, Prod.ext (funext fun q => ?_) ?_⟩, fun q => hinv (hK _ (eK c).2 q q.2)⟩
    · exact (boxMap_boxInv hε0 _).symm
    · exact (Assembly.arrow_mk_eqToHom _ _ _).symm
  · rintro ⟨⟨c, hc⟩, hw⟩
    have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
    have hcK : c ∈ K := ⟨_, hq, by
      rw [show D.plaque c (1 / 2, 1 / 2) = boxMap o ε (w.1 ⟨_, hq⟩) from
        congrFun (congrArg Prod.fst hc) ⟨_, hq⟩]
      exact mem_image_of_mem _ (hw _)⟩
    refine ⟨eK.symm ⟨c, hcK⟩, Prod.ext (funext fun q => ?_) ?_⟩
    · show boxInv o ε (D.plaque _ q) = _
      rw [eK.apply_symm_apply, show D.plaque c q = boxMap o ε (w.1 q) from
        congrFun (congrArg Prod.fst hc) q, boxInv_boxMap hε0]
    · refine (Assembly.arrow_mk_eqToHom _ _ _).trans ?_
      rw [eK.apply_symm_apply]
      exact congrArg Prod.snd hc

end SkeinStructure.GraphBasis

end
