import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Discs
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# A disc of the plane seen from one of its inner points

The inversion about an inner point of a disc carries the rest of the sphere onto the closed
domain of a Jordan curve, the image of the frontier of the disc.  So an injection of a disc is
extended over the sphere by an injection of that domain which agrees with it on the frontier.

## Main results

* `Canon.ShadowRow.IsPlaneDisc.cell_inversion`: the domain;
* `Canon.ShadowRow.IsPlaneDisc.exists_sphereHomeomorph`: the extension.
-/

open Set Metric Topology
open Jordan MarkedSurface OnePoint

noncomputable section

namespace Canon.ShadowRow

/-- The inversion of the plane about `o`. -/
def inversionAt (o z : ℂ) : ℂ := (z - o)⁻¹

/-- The inversion of the sphere about `o`. -/
def sphereInversion (o : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.addRight (-o)).onePointCongr.trans sphereInv

theorem sphereInversion_coe {o z : ℂ} (h : z ≠ o) :
    sphereInversion o z = (inversionAt o z : OnePoint ℂ) := by
  show sphereInv ((z + -o : ℂ) : OnePoint ℂ) = _
  rw [sphereInv_coe (by rwa [← sub_eq_add_neg, sub_ne_zero]), ← sub_eq_add_neg]
  rfl

theorem sphereInversion_infty (o : ℂ) : sphereInversion o ∞ = ((0 : ℂ) : OnePoint ℂ) :=
  sphereInv_infty

theorem inversionAt_symm {o z : ℂ} : o + (inversionAt o z)⁻¹ = z := by
  simp [inversionAt]

theorem injective_inversionAt (o : ℂ) : Function.Injective (inversionAt o) := fun z w h => by
  rw [← inversionAt_symm (o := o) (z := z), h, inversionAt_symm]

theorem continuousOn_inversionAt {o : ℂ} {S : Set ℂ} (h : o ∉ S) :
    ContinuousOn (inversionAt o) S :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
    rw [Pi.sub_apply, sub_ne_zero]
    exact fun e => h (e ▸ hz)

namespace IsPlaneDisc

variable {T : Set ℂ} {o : ℂ}

/-- **The outside of a disc, inverted about an inner point**, is a closed Jordan domain. -/
theorem cell_inversion (hT : IsPlaneDisc T) (ho : o ∈ interior T) :
    IsJordanCurve (inversionAt o '' frontier T) ∧
      cell (inversionAt o '' frontier T) = insert 0 (inversionAt o '' (interior T)ᶜ) := by
  have hof : o ∉ frontier T := fun h => h.2 ho
  set J := inversionAt o '' frontier T
  have hJ : IsJordanCurve J := hT.isJordanCurve_frontier.image_of_injOn
    (continuousOn_inversionAt hof) (injective_inversionAt o).injOn
  refine ⟨hJ, ?_⟩
  set g : ℂ → ℂ := fun w => o + w⁻¹
  have hgc : ContinuousOn g {0}ᶜ := continuousOn_const.add (continuousOn_id.inv₀ fun _ h => h)
  have hgu : ∀ w, inversionAt o (g w) = w := fun w => by simp [g, inversionAt]
  have himg : ∀ S, o ∉ S → ∀ w, w ∈ inversionAt o '' S ↔ w ≠ 0 ∧ g w ∈ S := by
    intro S hS w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, by rwa [show g (inversionAt o z) = z from inversionAt_symm]⟩
      simp only [inversionAt, ne_eq, inv_eq_zero, sub_eq_zero]
      exact fun e => hS (e ▸ hz)
    · rintro ⟨-, h⟩
      exact ⟨g w, h, hgu w⟩
  have hoT : o ∈ T := interior_subset ho
  set U : Set ℂ := insert 0 (inversionAt o '' Tᶜ)
  set V : Set ℂ := inversionAt o '' (interior T \ {o})
  have hTcl : IsClosed T := hT.isCompact.isClosed
  have hUV : ∀ w, w ∉ J → w ∈ U ∪ V := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | h0
    · exact .inl (mem_insert _ _)
    by_cases h1 : g w ∈ T
    · by_cases h2 : g w ∈ interior T
      · refine .inr ⟨g w, ⟨h2, fun e => h0 ?_⟩, hgu w⟩
        have := hgu w
        rw [mem_singleton_iff.1 e, inversionAt, sub_self, inv_zero] at this
        exact this.symm
      · exact absurd ⟨g w, ⟨subset_closure h1, h2⟩, hgu w⟩ hw
    · exact .inl (mem_insert_of_mem _ ⟨g w, h1, hgu w⟩)
  have hdis : Disjoint U V := disjoint_left.2 fun w h1 h2 => by
    obtain ⟨h0, hg1, -⟩ := (himg (interior T \ {o}) (fun h => h.2 rfl) w).1 h2
    rcases h1 with rfl | h1
    · exact h0 rfl
    · exact ((himg Tᶜ (not_not.2 hoT) w).1 h1).2 (interior_subset hg1)
  have hV : IsOpen V := by
    rw [show V = {0}ᶜ ∩ g ⁻¹' (interior T \ {o}) from
      ext (himg _ fun h => h.2 rfl)]
    exact hgc.isOpen_inter_preimage isClosed_singleton.isOpen_compl
      (isOpen_interior.sdiff isClosed_singleton)
  obtain ⟨M, hM, hTM⟩ := hT.isCompact.isBounded.subset_closedBall_lt 0 o
  have hU : IsOpen U := by
    rw [show U = ball 0 M⁻¹ ∪ ({0}ᶜ ∩ g ⁻¹' Tᶜ) from ext fun w => ?_]
    · exact isOpen_ball.union
        (hgc.isOpen_inter_preimage isClosed_singleton.isOpen_compl hTcl.isOpen_compl)
    constructor
    · rintro (rfl | h)
      · exact .inl (mem_ball_self (inv_pos.2 hM))
      · exact .inr ((himg Tᶜ (not_not.2 hoT) w).1 h)
    · rintro (h | h)
      · rcases eq_or_ne w 0 with rfl | h0
        · exact mem_insert _ _
        refine mem_insert_of_mem _ ((himg Tᶜ (not_not.2 hoT) w).2 ⟨h0, fun hg => ?_⟩)
        have := mem_closedBall_iff_norm.1 (hTM hg)
        simp only [g, add_sub_cancel_left, norm_inv] at this
        rw [mem_ball_zero_iff, lt_inv_comm₀ (norm_pos_iff.2 h0) hM] at h
        linarith
      · exact mem_insert_of_mem _ ((himg Tᶜ (not_not.2 hoT) w).2 h)
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 isOpen_interior o ho
  have hUb : Bornology.IsBounded U := by
    refine isBounded_closedBall.subset (insert_subset (mem_closedBall_self (inv_pos.2 hδ).le) ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, inversionAt, norm_inv]
    refine inv_anti₀ hδ (not_lt.1 fun h => hz (interior_subset (hδT ?_)))
    rwa [mem_ball_iff_norm]
  have hout : Disjoint (outside J) U := by
    refine disjoint_left.2 fun w hw hwU => not_isBounded_outside hJ.isCompact (hUb.subset ?_)
    refine hJ.isConnected_outside.isPreconnected.subset_left_of_subset_union hU hV hdis
      (fun v hv => hUV v (outside_subset_compl hv)) ⟨w, hw, hwU⟩
  have hUJ : Disjoint U J := disjoint_left.2 fun w h1 h2 => by
    obtain ⟨h0, h2'⟩ := (himg _ hof w).1 h2
    rcases h1 with rfl | h1
    · exact h0 rfl
    · exact ((himg Tᶜ (not_not.2 hoT) w).1 h1).2 (hTcl.frontier_subset h2')
  have hUin : U ⊆ inside J := fun w hw =>
    (mem_inside_or_mem_outside (disjoint_left.1 hUJ hw)).resolve_right
      fun h => disjoint_left.1 hout h hw
  have hins : inside J = U := Subset.antisymm
    (hJ.isConnected_inside.isPreconnected.subset_left_of_subset_union hU hV hdis
      (fun v hv => hUV v (inside_subset_compl hv))
      ⟨0, hUin (mem_insert _ _), mem_insert _ _⟩) hUin
  rw [cell, hins, insert_union, ← image_union]
  congr 2
  ext z
  simp only [mem_union, mem_compl_iff, frontier, hTcl.closure_eq, mem_sdiff]
  exact ⟨fun h => h.elim (fun h hi => h (interior_subset hi)) fun h => h.2,
    fun h => (em (z ∈ T)).symm.imp id fun hz => ⟨hz, h⟩⟩

/-- **Extending an injection of a disc over the sphere.**  An injection of the disc and one of
the inverted outside, which agree on the frontier, make a homeomorphism of the sphere. -/
theorem exists_sphereHomeomorph (hT : IsPlaneDisc T) (ho : o ∈ interior T) {f K : ℂ → ℂ}
    (hfc : ContinuousOn f T) (hfi : InjOn f T) {o' : ℂ} (ho' : o' ∈ interior (f '' T))
    (hKc : ContinuousOn K (cell (inversionAt o '' frontier T)))
    (hKi : InjOn K (cell (inversionAt o '' frontier T)))
    (hKimg : K '' cell (inversionAt o '' frontier T) = cell (inversionAt o' '' frontier (f '' T)))
    (hK : ∀ z ∈ frontier T, K (inversionAt o z) = inversionAt o' (f z)) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ z ∈ T, H z = (f z : OnePoint ℂ)) ∧
      ∀ z ∉ interior T, sphereInversion o' (H z) = (K (inversionAt o z) : OnePoint ℂ) := by
  classical
  obtain ⟨hT', hfr⟩ := hT.image hfc hfi
  obtain ⟨hJ, hJc⟩ := hT.cell_inversion ho
  obtain ⟨hJ', hJc'⟩ := hT'.cell_inversion ho'
  set J := inversionAt o '' frontier T
  set A : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' T
  set C : Set (OnePoint ℂ) := sphereInversion o ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' cell J)
  have hinf : ∀ {x : OnePoint ℂ}, x ∈ A → ∃ z ∈ T, x = (z : OnePoint ℂ) :=
    fun ⟨z, hz, e⟩ => ⟨z, hz, e.symm⟩
  have hCmem : ∀ z : ℂ, (z : OnePoint ℂ) ∈ C ↔ z ∉ interior T := by
    intro z
    rcases eq_or_ne z o with rfl | hz
    · refine iff_of_false ?_ (not_not.2 ho)
      rintro ⟨w, -, e⟩
      have e2 : sphereInversion z (z : OnePoint ℂ) = ∞ := by
        show sphereInv ((z + -z : ℂ) : OnePoint ℂ) = ∞
        rw [add_neg_cancel, sphereInv_zero]
      rw [e2] at e
      exact coe_ne_infty w e
    · simp only [C, mem_preimage, sphereInversion_coe hz, coe_injective.mem_set_image, hJc,
        mem_insert_iff, (injective_inversionAt o).mem_set_image, mem_compl_iff]
      exact ⟨fun h => h.elim (fun h0 => absurd (sub_eq_zero.1 (inv_eq_zero.1 h0)) hz) id, .inr⟩
  have hCinf : (∞ : OnePoint ℂ) ∈ C :=
    ⟨0, hJc.symm.subset (mem_insert _ _), (sphereInversion_infty o).symm⟩
  let F : OnePoint ℂ → OnePoint ℂ := fun x =>
    if x ∈ A then (f (finiteChart x) : OnePoint ℂ)
    else (sphereInversion o').symm (K (finiteChart (sphereInversion o x)) : OnePoint ℂ)
  have hFA : ∀ z ∈ T, F z = (f z : OnePoint ℂ) := fun z hz => by
    simp only [F, if_pos (show (z : OnePoint ℂ) ∈ A from ⟨z, hz, rfl⟩), finiteChart_coe]
  have hne : ∀ z ∉ interior T, z ≠ o := fun z hz e => hz (e ▸ ho)
  have hFC : ∀ z ∉ interior T,
      sphereInversion o' (F z) = (K (inversionAt o z) : OnePoint ℂ) := by
    intro z hz
    by_cases h : z ∈ T
    · rw [hFA z h, hK z ⟨subset_closure h, hz⟩, sphereInversion_coe]
      intro e
      obtain ⟨w, hw, hfw⟩ := hfr.subset (show f z ∈ frontier (f '' T) from
        hfr.symm.subset ⟨z, ⟨subset_closure h, hz⟩, rfl⟩)
      exact ((hfr.symm.subset ⟨w, hw, hfw⟩ : f z ∈ frontier (f '' T))).2 (e ▸ ho')
    · simp only [F, if_neg (show (z : OnePoint ℂ) ∉ A from fun h' => h
        (coe_injective.mem_set_image.1 h')),
        sphereInversion_coe (hne z hz), finiteChart_coe, Homeomorph.apply_symm_apply]
  have hFinf : sphereInversion o' (F ∞) = (K 0 : OnePoint ℂ) := by
    simp only [F, if_neg (show (∞ : OnePoint ℂ) ∉ A from fun ⟨z, _, e⟩ => coe_ne_infty z e),
      sphereInversion_infty, finiteChart_coe, Homeomorph.apply_symm_apply]
  have hFC' : ∀ x ∈ C, sphereInversion o' (F x) =
      (K (finiteChart (sphereInversion o x)) : OnePoint ℂ) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => rw [hFinf, sphereInversion_infty, finiteChart_coe]
    | coe z =>
      have hz := (hCmem z).1 hx
      rw [hFC z hz, sphereInversion_coe (hne z hz), finiteChart_coe]
  have hcover : ∀ x : OnePoint ℂ, x ∈ A ∪ C := fun x => by
    induction x using OnePoint.rec with
    | infty => exact .inr hCinf
    | coe z =>
      by_cases h : z ∈ interior T
      · exact .inl ⟨z, interior_subset h, rfl⟩
      · exact .inr ((hCmem z).2 h)
  have hAc : IsClosed A := (hT.isCompact.image continuous_coe).isClosed
  have hCc : IsClosed C :=
    ((hJ.isCompact_cell.image continuous_coe).isClosed).preimage (sphereInversion o).continuous
  have hchart : ∀ S : Set ℂ, ContinuousOn finiteChart (((↑) : ℂ → OnePoint ℂ) '' S) := fun S =>
    finiteChart.continuousOn.mono fun x ⟨z, _, e⟩ => e ▸ coe_mem_finiteChart_source z
  have hm : ∀ S : Set ℂ, MapsTo finiteChart (((↑) : ℂ → OnePoint ℂ) '' S) S :=
    fun S x ⟨z, hz, e⟩ => e ▸ by rwa [finiteChart_coe]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← eq_univ_of_forall hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAc hCc
    · refine (continuous_coe.comp_continuousOn (hfc.comp (hchart T) (hm T))).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, finiteChart_coe, hFA z hz]
    · refine ((sphereInversion o').symm.continuous.comp_continuousOn
        (continuous_coe.comp_continuousOn ((hKc.comp (hchart _) (hm _)).comp
          (sphereInversion o).continuous.continuousOn fun _ h => h))).congr fun x hx => ?_
      simp only [Function.comp_apply]
      rw [← hFC' x hx, Homeomorph.symm_apply_apply]
  have hAimg : ∀ x, (F x ∈ ((↑) : ℂ → OnePoint ℂ) '' (f '' T) → x ∈ A) := by
    intro x hx
    by_contra hxA
    have hxC : x ∈ C := (hcover x).resolve_left hxA
    obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ := hx
    obtain ⟨v, hv, hvx⟩ := hxC
    have he : sphereInversion o' (f w : OnePoint ℂ) = (K v : OnePoint ℂ) := by
      rw [hwx, hFC' x ⟨v, hv, hvx⟩, ← hvx, finiteChart_coe]
    have hwf : w ∈ frontier T := by
      refine ⟨subset_closure hw, fun hwi => ?_⟩
      rcases hJc'.subset (hKimg.subset ⟨v, hv, rfl⟩) with h | ⟨y, hy, hy'⟩
      · rw [h, ← sphereInversion_infty o'] at he
        exact coe_ne_infty _ ((sphereInversion o').injective he)
      · have hyo : y ≠ o' := fun e => hy (e ▸ ho')
        rw [← hy', ← sphereInversion_coe hyo] at he
        obtain rfl := coe_injective ((sphereInversion o').injective he)
        have : f w ∈ frontier (f '' T) := ⟨subset_closure ⟨w, hw, rfl⟩, hy⟩
        obtain ⟨w', hw', e⟩ := hfr.subset this
        rw [hfi (hT.frontier_subset hw') hw e] at hw'
        exact hw'.2 hwi
    rw [← hFA w hw, hFC w hwf.2] at he
    have hwv : inversionAt o w = v :=
      hKi (Or.inr ⟨w, hwf, rfl⟩) hv (coe_injective he)
    rw [← hwv, ← sphereInversion_coe (hne w hwf.2)] at hvx
    exact hxA ⟨w, hw, (sphereInversion o).injective hvx⟩
  have hFi : Function.Injective F := by
    intro x y hxy
    by_cases hx : x ∈ A
    · obtain ⟨z, hz, rfl⟩ := hinf hx
      obtain ⟨w, hw, rfl⟩ := hinf (hAimg y ⟨f z, ⟨z, hz, rfl⟩, by rw [← hxy, hFA z hz]⟩)
      rw [hFA z hz, hFA w hw] at hxy
      rw [hfi hz hw (coe_injective hxy)]
    · have hy : y ∉ A := fun hy => hx <| by
        obtain ⟨z, hz, rfl⟩ := hinf hy
        exact hAimg x ⟨f z, ⟨z, hz, rfl⟩, by rw [hxy, hFA z hz]⟩
      obtain ⟨v, hv, hvx⟩ := (hcover x).resolve_left hx
      obtain ⟨v', hv', hvy⟩ := (hcover y).resolve_left hy
      have h := congrArg (sphereInversion o') hxy
      rw [hFC' x ⟨v, hv, hvx⟩, hFC' y ⟨v', hv', hvy⟩, ← hvx, ← hvy, finiteChart_coe,
        finiteChart_coe] at h
      exact (sphereInversion o).injective (by rw [← hvx, ← hvy, hKi hv hv' (coe_injective h)])
  have hFs : Function.Surjective F := by
    intro y
    have key : ∀ v ∈ cell J, sphereInversion o' (F ((sphereInversion o).symm v)) =
        (K v : OnePoint ℂ) := fun v hv => by
      rw [hFC' _ ⟨v, hv, by rw [Homeomorph.apply_symm_apply]⟩, Homeomorph.apply_symm_apply,
        finiteChart_coe]
    by_cases hy : y ∈ ((↑) : ℂ → OnePoint ℂ) '' (f '' T)
    · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
      exact ⟨z, hFA z hz⟩
    · obtain ⟨u, hu, hyu⟩ : ∃ u ∈ cell (inversionAt o' '' frontier (f '' T)),
          sphereInversion o' y = (u : OnePoint ℂ) := by
        induction y using OnePoint.rec with
        | infty => exact ⟨0, hJc'.symm.subset (mem_insert _ _), sphereInversion_infty o'⟩
        | coe z =>
          have hz : z ∉ f '' T := fun h => hy ⟨z, h, rfl⟩
          exact ⟨inversionAt o' z, hJc'.symm.subset (mem_insert_of_mem _
            ⟨z, fun h => hz (interior_subset h), rfl⟩),
            sphereInversion_coe fun e => hz (e ▸ interior_subset ho')⟩
      obtain ⟨v, hv, rfl⟩ := hKimg.symm.subset hu
      exact ⟨_, (sphereInversion o').injective ((key v hv).trans hyu.symm)⟩
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩), hFA, hFC⟩

end IsPlaneDisc

end Canon.ShadowRow

end
