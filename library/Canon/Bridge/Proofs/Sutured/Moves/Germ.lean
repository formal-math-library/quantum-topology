/-
Two balanced diagrams with one height near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Adapter
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Mixture
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Shift
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Lemmas.Sutured.Moves.Joined

/-!
# A common germ of two diagrams at the boundary

Any two balanced diagrams of a sutured manifold are carried by isotopies fixing the boundary to
two whose heights agree near
the boundary.  Each diagram is pushed by an isotopy that fixes the boundary until its surface is,
near the boundary, the middle of a collar, and then its height is replaced, without moving the
surface, by one that is the steep height there; one steepness serves both fields.

## Main results

* `Sutured.IsGradientLike.deriv_height_collar_pos`
* `Sutured.Moves.exists_common_germ`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Across an open annulus the height of a gradient-like pair increases. -/
theorem IsGradientLike.deriv_height_collar_pos {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {f : M → ℝ} {a b : Fin d → M} (h : IsGradientLike γ w f a b) (i : Fin γ.numAnnuli) (z : Circle)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < deriv (fun s => f (γ.collar i (z, s))) t := by
  obtain ⟨-, hf, -, -, -, -, -, hinc, hbv⟩ := h
  obtain ⟨hne, -⟩ := (hbv (γ.collar i (z, t))).collar_ne_zero γ (Ioo_subset_Icc_self ht)
  obtain ⟨c, hc, hwc⟩ := (hbv (γ.collar i (z, t))).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  have hpos := hinc _ (γ.collar_notMem_edges i z ht) hne
  have hcol : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t :=
    ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  refine lt_of_lt_of_eq ?_ (mfderiv_comp_apply t (hf.mdifferentiableAt (by simp)) hcol (1 : ℝ)).symm
  refine pos_of_mul_pos_right (lt_of_lt_of_eq hpos
    ((congrArg (fun a => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, t)) a) hwc).trans
      (map_smul _ _ _))) hc.le

namespace Moves

/-- A diagram is carried, by an isotopy fixing the boundary, to one whose surface is the middle of the collar near the
boundary. -/
theorem exists_straightened_diagram (C : SideCollar γ) (D : BalancedDiagram γ) :
    ∃ D' : BalancedDiagram γ, D.IsCarriedTo D' ∧ (D.IsAdmissible → D'.IsAdmissible) ∧
      ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M),
        (D'.height q < 0 ↔ C.coord q < 0) ∧ (D'.height q = 0 ↔ C.coord q = 0) := by
  have hgl := D.isGradientLike
  obtain ⟨-, hf, -, -, -, -, ⟨-, hm, hp, hs⟩, -, -⟩ := id hgl
  obtain ⟨H, hH, h0, hb, hgood⟩ := C.exists_straightening hf
    (fun i z t ht => hgl.deriv_height_collar_pos i z ht) hs
  have ho : o.Preserves o (H 1) := BalancedDiagram.preserves_of_isotopy H hH h0
  set D' := D.pushforward (H 1) (hb 1) ho
  have hh : D'.height = D.height ∘ (H 1).symm := rfl
  have hD' : D.IsCarriedTo D' := ⟨H, hH, h0, hb, Equiv.refl _, Equiv.refl _,
    range_comp (H 1) D.inclusion,
    fun i => ⟨range_comp (H 1) (D.lowerInM i), range_comp (H 1) (D.upperInM i)⟩⟩
  have hadm : D.IsAdmissible → D'.IsAdmissible :=
    (BalancedDiagram.isAdmissible_pushforward_iff (H 1) (hb 1) D ho).2
  refine ⟨D', hD', hadm, eventually_nhdsSet_iff_forall.2 fun q hq => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 3).boundary M, (y : M) = q := ⟨⟨q, hq⟩, rfl⟩
  have hsym : D'.height y = D.height y := by
    rw [hh, comp_apply]
    exact congrArg D.height (symm_apply_of_mem_boundary (H 1) (hb 1) y.2)
  have hcT := C.contMDiff_coord.continuous
  have hcf : Continuous D'.height := D'.isGradientLike.2.1.continuous
  have key : (C.coord y < 0 ∧ D'.height y < 0) ∨ (0 < C.coord y ∧ 0 < D'.height y) ∨
      ∃ i z, (y : M) = γ.suture i z := by
    rw [hsym, C.coord_boundary]
    rcases C.coord_cases D.tori_eq_empty y with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨i, z, t, ht, rfl, hct⟩
    · exact Or.inr (Or.inl ⟨by linarith, by rw [hp y hy.1]; norm_num⟩)
    · exact Or.inl ⟨by linarith, by rw [hm y hy.1]; norm_num⟩
    · have hmono : StrictMonoOn (fun s => D.height (γ.collar i (z, s))) (Icc (-1) 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.continuous.comp
          ((γ.collar i).contMDiff.continuous.comp
            (continuous_const.prodMk continuous_id))).continuousOn fun s hs' =>
          hgl.deriv_height_collar_pos i z (interior_Icc (a := (-1 : ℝ)) (b := 1) ▸ hs')
      have h00 : D.height (γ.collar i (z, 0)) = 0 := hs i z
      rw [hct]
      rcases lt_trichotomy t 0 with h | rfl | h
      · refine Or.inl ⟨h, ?_⟩
        rw [← h00]
        exact hmono ht ⟨by norm_num, by norm_num⟩ h
      · exact Or.inr (Or.inr ⟨i, z, rfl⟩)
      · refine Or.inr (Or.inl ⟨h, ?_⟩)
        rw [← h00]
        exact hmono ⟨by norm_num, by norm_num⟩ ht h
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, z, h⟩
  · filter_upwards [hcT.continuousAt.eventually (gt_mem_nhds h1),
      hcf.continuousAt.eventually (gt_mem_nhds h2)] with r hr1 hr2
    exact ⟨iff_of_true hr2 hr1, iff_of_false hr2.ne hr1.ne⟩
  · filter_upwards [hcT.continuousAt.eventually (lt_mem_nhds h1),
      hcf.continuousAt.eventually (lt_mem_nhds h2)] with r hr1 hr2
    exact ⟨iff_of_false hr2.asymm hr1.asymm, iff_of_false hr2.ne' hr1.ne'⟩
  · rw [h]
    filter_upwards [hgood i z] with r hr
    rwa [hh]

/-- A diagram whose surface is the middle of the collar near the boundary is carried to one
on the same surface with the same field and the steep height near the boundary. -/
theorem exists_reheighted_diagram (C : SideCollar γ) {κ : ℝ} (D : BalancedDiagram γ)
    (hκ : C.IsSteep D.field κ) (hsgn : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M),
      (D.height q < 0 ↔ C.coord q < 0) ∧ (D.height q = 0 ↔ C.coord q = 0)) :
    ∃ D' : BalancedDiagram γ, (∀ E : BalancedDiagram γ, E.IsCarriedTo D →
        E.IsCarriedTo D') ∧ (D.IsAdmissible → D'.IsAdmissible) ∧ D'.field = D.field ∧
      D'.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] C.height κ ∧
      ∀ q ∈ (𝓡∂ 3).interior M, |D'.height q| < 1 := by
  obtain ⟨hw, hf, hab, hz, hlo, hup, ⟨hI, -, -, -⟩, hinc, hbv⟩ := id D.isGradientLike
  obtain ⟨f₁, hf₁, heq, hle, hlt, hinc₁, hiff⟩ :=
    C.exists_mixture D.tori_eq_empty hbv hw hκ hf (fun q => abs_le.2 (hI q)) hinc hsgn
  obtain ⟨hgm, hgp, hgs⟩ := C.height_values κ
  have hb : ∀ q ∈ (𝓡∂ 3).boundary M, f₁ q = C.height κ q := fun q hq =>
    heq.self_of_nhdsSet hq
  have hgl : IsGradientLike γ D.field f₁ D.lowerZero D.upperZero :=
    ⟨hw, hf₁, hab, hz, fun i => ⟨(hlo i).1, (hiff _).1.2 (hlo i).2⟩,
      fun j => ⟨(hup j).1, lt_of_le_of_ne
        (not_lt.1 fun h => (hup j).2.asymm ((hiff _).1.1 h))
        fun h => (hup j).2.ne' ((hiff _).2.1 h.symm)⟩,
      ⟨fun q => abs_le.1 (hle q), fun q hq => (hb q
          (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq))))).trans (hgm q hq),
        fun q hq => (hb q (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq))))).trans (hgp q hq),
        fun i z => (hb _ (γ.collar_subset i (mem_range_self (z, 0)))).trans (hgs i z)⟩,
      hinc₁, hbv⟩
  let D' : BalancedDiagram γ :=
    { D with
      height := f₁
      isGradientLike := hgl
      range_inclusion := D.range_inclusion.trans
        (Set.ext fun q => and_congr_right fun _ => (hiff q).2.symm) }
  exact ⟨D', fun _ h => h, fun h => h, rfl, heq, hlt⟩

/-- **A common germ.**  Two balanced diagrams are carried to two with one height near the
boundary, which increases there along both fields off the edges of the annuli. -/
theorem exists_common_germ (D D' : BalancedDiagram γ) :
    ∃ (D₁ D₁' : BalancedDiagram γ) (g : M → ℝ) (U : Set M),
      (D.IsCarriedTo D₁ ∧ (D.IsAdmissible → D₁.IsAdmissible)) ∧
      (D'.IsCarriedTo D₁' ∧ (D'.IsAdmissible → D₁'.IsAdmissible)) ∧
      (ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ q, |g q| ≤ 1) ∧
        (∀ q ∈ (𝓡∂ 3).interior M, |g q| < 1) ∧
        (∀ q ∈ γ.rMinus, g q = -1) ∧ (∀ q ∈ γ.rPlus, g q = 1) ∧ ∀ i z, g (γ.suture i z) = 0) ∧
      (IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧ ∀ q ∈ U, q ∉ γ.edges →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (D₁.field q)) ∧
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (D₁'.field q))) ∧
      (D₁.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g ∧ ∀ q ∈ (𝓡∂ 3).interior M, |D₁.height q| < 1) ∧
      D₁'.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g ∧ ∀ q ∈ (𝓡∂ 3).interior M, |D₁'.height q| < 1 := by
  have hT := D.tori_eq_empty
  obtain ⟨C⟩ := exists_sideCollar hT
  obtain ⟨A, hA, hAadm, hAs⟩ := exists_straightened_diagram C D
  obtain ⟨A', hA', hAadm', hAs'⟩ := exists_straightened_diagram C D'
  obtain ⟨κ, hκ, hκ'⟩ := ((C.eventually_isSteep hT A.isGradientLike.2.2.2.2.2.2.2.2
      A.isGradientLike.1).and
    (C.eventually_isSteep hT A'.isGradientLike.2.2.2.2.2.2.2.2 A'.isGradientLike.1)).exists
  obtain ⟨D₁, hd, hadm, hfld, heq, hlt⟩ := exists_reheighted_diagram C A hκ hAs
  obtain ⟨D₁', hd', hadm', hfld', heq', hlt'⟩ := exists_reheighted_diagram C A' hκ' hAs'
  obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1
    ((SideCollar.IsSteep.eventually_rate_height_pos C hT A.isGradientLike.2.2.2.2.2.2.2.2
        A.isGradientLike.1 hκ).and
      (SideCollar.IsSteep.eventually_rate_height_pos C hT A'.isGradientLike.2.2.2.2.2.2.2.2
        A'.isGradientLike.1 hκ'))
  obtain ⟨hgm, hgp, hgs⟩ := C.height_values κ
  refine ⟨D₁, D₁', C.height κ, U, ⟨hd D hA, hadm ∘ hAadm⟩, ⟨hd' D' hA', hadm' ∘ hAadm'⟩,
    ⟨C.contMDiff_height κ, fun q => (C.abs_height_lt_one hκ.1 q).1,
      fun q hq => (C.abs_height_lt_one hκ.1 q).2 hq, hgm, hgp, hgs⟩,
    ⟨hU, hbU, fun q hq he => ?_⟩, ⟨heq, hlt⟩, heq', hlt'⟩
  rw [hfld, hfld']
  exact ⟨(hUp hq).1 he, (hUp hq).2 he⟩

end Moves

end Sutured
