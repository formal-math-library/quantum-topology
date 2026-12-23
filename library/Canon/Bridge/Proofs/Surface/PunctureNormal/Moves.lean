/-
Making a homeomorphism of surfaces which is smooth off finitely many points smooth everywhere.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.Move
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Smoothing at finitely many points

A homeomorphism of an oriented surface which is an orientation-preserving local diffeomorphism
off a finite set becomes a diffeomorphism after composition with the first stage of a family of
homeomorphisms that fix the points, end at the identity and are continuous, with their inverses,
off the points.

Route: one point after another, by `Canon.exists_smoothing_move` on the surface without the
other points, continued by the identity.

## Main results

* `Canon.exists_smoothing_moves`: the family.
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- A homeomorphism of an open set which is the identity off a closed subset of the space
continues by the identity. -/
private theorem exists_extend {U : Opens Y} (e : U ≃ₜ U) {N : Set Y} (hN : IsClosed N)
    (hNU : N ⊆ U) (hid : ∀ x : U, (x : Y) ∉ N → e x = x) :
    ∃ E : Y ≃ₜ Y, (∀ x : U, E x = (e x : Y)) ∧ (∀ x : U, E.symm x = (e.symm x : Y)) ∧
      ∀ y ∉ N, E y = y := by
  classical
  let F : (U ≃ₜ U) → Y → Y := fun v y => if h : y ∈ U then (v ⟨y, h⟩ : Y) else y
  have hval : ∀ (v : U ≃ₜ U) (x : U), F v x = (v x : Y) := fun v x => dif_pos x.2
  have hout : ∀ v : U ≃ₜ U, (∀ x : U, (x : Y) ∉ N → v x = x) → ∀ y ∉ N, F v y = y := by
    intro v hv y hy
    by_cases h : y ∈ U
    · exact (hval v ⟨y, h⟩).trans (congrArg Subtype.val (hv ⟨y, h⟩ hy))
    · exact dif_neg h
  have hcont : ∀ v : U ≃ₜ U, (∀ x : U, (x : Y) ∉ N → v x = x) → Continuous (F v) := fun v hv =>
    continuous_iff_continuousAt.2 fun y => by
      by_cases h : y ∈ U
      · refine (U.2.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, h⟩)).1 ?_
        refine (continuous_subtype_val.comp v.continuous).continuousAt.congr ?_
        exact Eventually.of_forall fun z => (hval v z).symm
      · exact continuousAt_id.congr (eventually_of_mem (hN.isOpen_compl.mem_nhds
          fun hy => h (hNU hy)) fun w hw => (hout v hv w hw).symm)
  have hinv : ∀ v w : U ≃ₜ U, (∀ z, w (v z) = z) → ∀ y, F w (F v y) = y := fun v w hvw y => by
    by_cases h : y ∈ U
    · rw [show y = ((⟨y, h⟩ : U) : Y) from rfl, hval, hval, hvw]
    · rw [show F v y = y from dif_neg h]
      exact dif_neg h
  have hid' : ∀ x : U, (x : Y) ∉ N → e.symm x = x := fun x hx => by
    rw [e.symm_apply_eq]
    exact (hid x hx).symm
  exact ⟨⟨⟨F e, F e.symm, hinv e e.symm e.symm_apply_apply, hinv e.symm e e.apply_symm_apply⟩,
    hcont e hid, hcont e.symm hid'⟩, hval e, hval e.symm, hout e hid⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] [CompactSpace Y]

/-- **Smoothing at finitely many points.** -/
theorem exists_smoothing_moves (o : Manifold.Orientation (𝓡 2) Y) (P : Finset Y) (h : Y ≃ₜ Y)
    {W : Set Y} (hW : IsOpen W) (hPW : (P : Set Y) ⊆ W)
    (hd : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h x)
    (ho : ∀ x ∉ P, o.PreservesAt o h x) :
    ∃ D : ℝ → Y ≃ₜ Y, (∀ x, D 1 x = x) ∧ (∀ t, ∀ p ∈ P, D t p = p) ∧
      (∀ t, ∀ y ∉ W, D t y = y) ∧
      ContinuousOn (fun q : ℝ × Y => D q.1 q.2) (univ ×ˢ (P : Set Y)ᶜ) ∧
      ContinuousOn (fun q : ℝ × Y => (D q.1).symm q.2) (univ ×ˢ (P : Set Y)ᶜ) ∧
      ∃ F : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y, (∀ x, F x = h (D 0 x)) ∧ o.Preserves o F := by
  classical
  induction P using Finset.induction_on generalizing h W with
  | empty =>
    let F := (show IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h from fun x =>
      hd x (Finset.notMem_empty x)).diffeomorphOfBijective h.bijective
    exact ⟨fun _ => Homeomorph.refl Y, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      continuousOn_snd,
      continuousOn_snd, F, fun _ => rfl, fun x => ho x (Finset.notMem_empty x)⟩
  | @insert p s hps ih =>
    let U : Opens Y := ⟨(s : Set Y)ᶜ, s.finite_toSet.isClosed.isOpen_compl⟩
    let V : Opens Y := ⟨(h '' (s : Set Y))ᶜ,
      (s.finite_toSet.image h).isClosed.isOpen_compl⟩
    have hiff : ∀ x, x ∈ U ↔ h x ∈ V := fun x => not_congr h.injective.mem_set_image.symm
    let hUV : U ≃ₜ V := h.subtype hiff
    have hUVval : ∀ x : U, (hUV x : Y) = h x := fun _ => rfl
    have hiU : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → Y) :=
      Manifold.isLocalDiffeomorph_subtype_val U
    have hiV : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → Y) :=
      Manifold.isLocalDiffeomorph_subtype_val V
    let p' : U := ⟨p, hps⟩
    have hne : ∀ x : U, x ≠ p' → (x : Y) ∉ insert p s := fun x hx => by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hx (Subtype.ext e), x.2⟩
    have hdUV : ∀ x : U, x ≠ p' → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hUV x := fun x hx => by
      refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hiV _) ?_
      rw [show Subtype.val ∘ hUV = h ∘ Subtype.val from funext hUVval]
      exact IsLocalDiffeomorphAt.comp (𝓡 2) Y (hiU x) (hd _ (hne x hx))
    have hoUV : ∀ x : U, x ≠ p' →
        (o.restrictOpens U).PreservesAt (o.restrictOpens V) hUV x := fun x hx => by
      refine (o.restrictOpens_preserves V (hUV x)).of_comp_left ?_
        ((hiV _).contMDiffAt.mdifferentiableAt (by simp))
        ((hdUV x hx).contMDiffAt.mdifferentiableAt (by simp))
      rw [show Subtype.val ∘ hUV = h ∘ Subtype.val from funext hUVval]
      exact (ho _ (hne x hx)).comp (o.restrictOpens_preserves U x)
        ((hd _ (hne x hx)).contMDiffAt.mdifferentiableAt (by simp))
        ((hiU x).contMDiffAt.mdifferentiableAt (by simp))
    have : LocallyCompactSpace U := U.2.locallyCompactSpace
    obtain ⟨N, hN, hNW, hNc⟩ := local_compact_nhds
      ((hW.preimage continuous_subtype_val).mem_nhds
        (show p' ∈ Subtype.val ⁻¹' W from hPW (Finset.mem_insert_self p s)))
    obtain ⟨D, hD1, hDp, hDout, hDs, hDis, -, F₁, hF₁, hF₁o⟩ :=
      exists_smoothing_move finrank_euclideanSpace_fin finrank_euclideanSpace_fin
        (o.restrictOpens U) (o.restrictOpens V) hUV BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint hdUV hoUV hN
    choose E hE hE' hEout using fun t => exists_extend (D t)
      (hNc.image continuous_subtype_val).isClosed (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      fun x hx => hDout t x fun hxN => hx ⟨x, hxN, rfl⟩
    have hEfix : ∀ t, ∀ y ∈ insert p s, E t y = y := fun t y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hys
      · exact (hE t p').trans (congrArg Subtype.val (hDp t))
      · exact hEout t y fun ⟨x, _, hxy⟩ => x.2 (hxy ▸ hys)
    -- the composite is smooth off the other points
    have hd₁ : ∀ x ∉ s, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ((E 0).trans h) x := fun x hx => by
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (hiU ⟨x, hx⟩) ?_
      rw [show ((E 0).trans h : Y → Y) ∘ Subtype.val = Subtype.val ∘ F₁ from funext fun z => by
        show h (E 0 z) = (F₁ z : Y)
        rw [hE, hF₁]
        rfl]
      exact IsLocalDiffeomorphAt.comp (𝓡 2) Y (F₁.isLocalDiffeomorph _) (hiV _)
    have ho₁ : ∀ x ∉ s, o.PreservesAt o ((E 0).trans h) x := fun x hx => by
      refine (o.restrictOpens_preserves U ⟨x, hx⟩).of_comp_right ?_
        ((hd₁ x hx).contMDiffAt.mdifferentiableAt (by simp))
        ((hiU ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))
      rw [show ((E 0).trans h : Y → Y) ∘ Subtype.val = Subtype.val ∘ F₁ from funext fun z => by
        show h (E 0 z) = (F₁ z : Y)
        rw [hE, hF₁]
        rfl]
      exact (o.restrictOpens_preserves V _).comp (hF₁o _)
        ((hiV _).contMDiffAt.mdifferentiableAt (by simp)) (F₁.mdifferentiable (by simp) _)
    obtain ⟨D', hD'1, hD'fix, hD'W, hD'c, hD'ic, F, hF, hFo⟩ := ih ((E 0).trans h)
      (W := W ∩ {p}ᶜ) (hW.inter isOpen_compl_singleton)
      (fun q hq => ⟨hPW (Finset.mem_insert_of_mem hq), fun e => hps ((mem_singleton_iff.1 e) ▸ hq)⟩)
      hd₁ ho₁
    have hD'p : ∀ t, D' t p = p := fun t => hD'W t p fun h => h.2 rfl
    have hfix : ∀ t, ∀ q ∈ insert p s, D' t q = q := fun t q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hqs
      exacts [hD'p t, hD'fix t q hqs]
    have hfixi : ∀ t, ∀ q ∈ insert p s, (D' t).symm q = q ∧ (E t).symm q = q := fun t q hq =>
      ⟨(D' t).symm_apply_eq.2 (hfix t q hq).symm, (E t).symm_apply_eq.2 (hEfix t q hq).symm⟩
    have hcE : ∀ {G : ℝ → Y → Y} {v : ℝ → U → U}, (∀ t (x : U), G t x = (v t x : Y)) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × U => v q.1 q.2)
          (univ ×ˢ {p'}ᶜ) →
        ContinuousOn (fun q : ℝ × Y => G q.1 q.2) (univ ×ˢ ((insert p s : Finset Y) : Set Y)ᶜ) := by
      rintro G v hG hv ⟨t, y⟩ ⟨-, hy⟩
      simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or, Finset.mem_coe] at hy
      refine ContinuousAt.continuousWithinAt ?_
      have hemb : IsOpenEmbedding (Prod.map id Subtype.val : ℝ × U → ℝ × Y) :=
        IsOpenEmbedding.id.prodMap U.2.isOpenEmbedding_subtypeVal
      refine (hemb.continuousAt_iff (x := (t, ⟨y, hy.2⟩))).1 ?_
      rw [show (fun q : ℝ × Y => G q.1 q.2) ∘ Prod.map id Subtype.val =
        fun q : ℝ × U => (v q.1 q.2 : Y) from funext fun q => hG q.1 q.2]
      exact continuous_subtype_val.continuousAt.comp (hv.continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
          ⟨mem_univ _, fun e => hy.1 (congrArg Subtype.val (mem_singleton_iff.1 e))⟩))
    have hmaps : ∀ (e : Y ≃ₜ Y) (A : Finset Y), (∀ q ∈ A, e q = q) → ∀ y ∉ A, e y ∉ A :=
      fun e A he y hy hey => hy (e.injective (he _ hey) ▸ hey)
    have hsub : ((insert p s : Finset Y) : Set Y)ᶜ ⊆ (s : Set Y)ᶜ :=
      compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_insert p s))
    refine ⟨fun t => (D' t).trans (E t), fun x => ?_, fun t q hq => ?_, fun t y hy => ?_, ?_, ?_,
      F, hF, hFo⟩
    · show E 1 (D' 1 x) = x
      rw [hD'1]
      by_cases hx : x ∈ U
      · exact (hE 1 ⟨x, hx⟩).trans (congrArg Subtype.val (hD1 _))
      · exact hEout 1 x fun ⟨z, _, hz⟩ => hx (hz ▸ z.2)
    · show E t (D' t q) = q
      rw [hfix t q hq, hEfix t q hq]
    · show E t (D' t y) = y
      rw [hD'W t y fun h => hy h.1]
      exact hEout t y fun ⟨z, hz, hzy⟩ => hy (hzy ▸ hNW hz)
    · exact (hcE (G := fun t => E t) (v := fun t => D t) hE hDs).comp
        (continuousOn_fst.prodMk (hD'c.mono (prod_mono subset_rfl hsub)))
        fun q hq => ⟨mem_univ _, hmaps _ _ (hfix q.1) _ hq.2⟩
    · exact hD'ic.comp (continuousOn_fst.prodMk
        (hcE (G := fun t => (E t).symm) (v := fun t => (D t).symm) hE' hDis))
        fun q hq => ⟨mem_univ _, hsub (hmaps _ _ (fun r hr => (hfixi q.1 r hr).2) _ hq.2)⟩

end Canon
