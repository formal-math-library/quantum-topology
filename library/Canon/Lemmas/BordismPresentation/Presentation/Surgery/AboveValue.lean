/-
Circles of a bordism above all critical values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartCut
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperUnique

/-!
# Circles above all critical values

Above a level `v` which bounds all critical values of a Morse function the bordism is a cylinder
over the outgoing end.  Circles of that end which are the same there are the same in the end.

## Main results

* `BordismPresentation.IsMorseFunctionOn.exists_retraction_above`: the retraction onto the end of
  the points at or above a level.
* `BordismPresentation.Surgery.sameCircle_of_sameCircleOn`: circles of the end.
* `BordismPresentation.Surgery.sameCircle_of_isUpperCircle`: upper circles in the end.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}
  {a b c v : ℝ}

/-- The part above a level with all critical values below it retracts onto the outgoing end,
injectively on the level, by a deformation which stays at or above the level. -/
theorem IsPart.exists_retraction {L : ClosedOrientedManifold m} {V : BordismB L N}
    {j : V.carrier → W.carrier} (hP : IsPart W f c b V j) (h : IsMorseFunctionOn W f a b)
    (hout : ∀ y, j (V.outEnd y) = W.outEnd y)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → f x < c) :
    ∃ r : C({x // c ≤ f x}, N.carrier),
      (∀ y (hy : c ≤ f (W.outEnd y)), r ⟨W.outEnd y, hy⟩ = y) ∧
      (∀ x x' : {x // c ≤ f x}, f x.1 = c → f x'.1 = c → r x = r x' → x = x') ∧
      ∃ F : C(unitInterval × {x // c ≤ f x}, {x // c ≤ f x}), (∀ x, F (0, x) = x) ∧
        ∀ x, (F (1, x)).1 = W.outEnd (r x) := by
  obtain ⟨hM, hcrit⟩ := hP.isMorseFunctionOn h
  have h0 : ∀ w, ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) w := fun w hw =>
    (hreg (j w) (hcrit.le hw :)).not_ge (hP.apply_mem_Icc w).1
  obtain ⟨ρ, hρ⟩ := exists_isCollarAdapted hM.contMDiff.continuous hM.lt hM.inCollar hM.outCollar
    hM.mem_Ioo
  obtain ⟨Θ, hΘ⟩ := hρ.exists_isLevelFlow hM.contMDiff fun w hw =>
    h0 w ⟨(hM.contMDiff w).mdifferentiableAt (by simp), hw⟩
  obtain ⟨e, ψ, ⟨εi, hεi, hei⟩, εo, hεo, heo⟩ := hΘ.exists_diffeomorph_cylinder
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have he0 : ∀ z, e (V.inEnd z) = (⟨0, left_mem_Icc.2 zero_le_one⟩, z) := fun z => by
    show e (V.inCollar (Manifold.halfLineMk 0, z)) = _
    rw [hei _ (hz.trans_lt hεi)]
    simp [cylinderInCollar, collarProfile, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  have he1 : ∀ y, e (V.outEnd y) = (⟨1, right_mem_Icc.2 zero_le_one⟩, ψ.symm y) := fun y => by
    show e (V.outCollar (Manifold.halfLineMk 0, y)) = _
    rw [heo _ (hz.trans_lt hεo)]
    simp [cylinderOutCollar, collarProfile, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  have hrange : range j = {x | c ≤ f x} := by
    rw [hP.range_eq]
    exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, (h.apply_mem_Icc x).2⟩⟩
  let T : V.carrier ≃ₜ {x // c ≤ f x} :=
    ((hP.contMDiff.continuous.isClosedEmbedding hP.injective).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hrange)
  have hT : ∀ w, (T w).1 = j w := fun w => rfl
  let r : C({x // c ≤ f x}, N.carrier) :=
    ⟨fun x => ψ (e (T.symm x)).2, ψ.continuous.comp
      (continuous_snd.comp (e.continuous.comp T.symm.continuous))⟩
  let F : C(unitInterval × {x // c ≤ f x}, {x // c ≤ f x}) :=
    ⟨fun q => T (e.symm (Set.projIcc 0 1 zero_le_one
        ((1 - (q.1 : ℝ)) * (e (T.symm q.2)).1 + q.1), (e (T.symm q.2)).2)),
      T.continuous.comp (e.symm.continuous.comp
        (((continuous_projIcc.comp (((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_fst.comp
            (e.continuous.comp (T.symm.continuous.comp continuous_snd))))).add
          (continuous_subtype_val.comp continuous_fst)))).prodMk
          (continuous_snd.comp (e.continuous.comp (T.symm.continuous.comp continuous_snd)))))⟩
  refine ⟨r, fun y hy => ?_, fun x x' hx hx' hr => ?_, F, fun x => ?_, fun x => ?_⟩
  · have hTy : T.symm ⟨W.outEnd y, hy⟩ = V.outEnd y :=
      T.symm_apply_eq.2 (Subtype.ext ((hT _).trans (hout y)).symm)
    show ψ (e (T.symm ⟨W.outEnd y, hy⟩)).2 = y
    rw [hTy, he1]
    exact ψ.apply_symm_apply y
  · have hlev : ∀ {x : {x // c ≤ f x}}, f x.1 = c → ∃ z, x = T (V.inEnd z) := fun {x} hx => by
      obtain ⟨z, hz⟩ := hP.exists_inEnd_eq (v := T.symm x)
        (by rw [← hT, T.apply_symm_apply]; exact hx)
      exact ⟨z, T.symm_apply_eq.1 hz.symm⟩
    obtain ⟨z, rfl⟩ := hlev hx
    obtain ⟨z', rfl⟩ := hlev hx'
    have h1 : ψ (e (T.symm (T (V.inEnd z)))).2 = ψ (e (T.symm (T (V.inEnd z')))).2 := hr
    rw [T.symm_apply_apply, T.symm_apply_apply, he0, he0] at h1
    rw [show z = z' from (EquivLike.injective ψ) h1]
  · show T (e.symm (_, _)) = x
    rw [show ((1 - ((0 : unitInterval) : ℝ)) * ((e (T.symm x)).1 : ℝ) + ((0 : unitInterval) : ℝ))
      = ((e (T.symm x)).1 : ℝ) by simp, Set.projIcc_val, Prod.mk.eta, e.symm_apply_apply,
      T.apply_symm_apply]
  · show (T (e.symm (_, _))).1 = W.outEnd (ψ (e (T.symm x)).2)
    rw [← hout, hT]
    refine congrArg j (e.symm_apply_eq.2 ?_)
    refine Eq.trans ?_ (he1 _).symm
    rw [ψ.symm_apply_apply]
    simp

/-- The points at or above a level which exceeds all critical values retract onto the outgoing
end, injectively on the level, by a deformation which stays there. -/
theorem IsMorseFunctionOn.exists_retraction_above (h : IsMorseFunctionOn W f a b) (hcb : c < b)
    (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → f x < c) :
    ∃ r : C({x // c ≤ f x}, N.carrier),
      (∀ y (hy : c ≤ f (W.outEnd y)), r ⟨W.outEnd y, hy⟩ = y) ∧
      (∀ x x' : {x // c ≤ f x}, f x.1 = c → f x'.1 = c → r x = r x' → x = x') ∧
      ∃ F : C(unitInterval × {x // c ≤ f x}, {x // c ≤ f x}), (∀ x, F (0, x) = x) ∧
        ∀ x, (F (1, x)).1 = W.outEnd (r x) := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · obtain ⟨L, W₁, W₂, j₁, j₂, -, -, hP, -, hout, -⟩ :=
      h.exists_cut hac hcb fun x hx hc => (hreg x hc).ne hx
    exact hP.exists_retraction h hout hreg
  · exact h.isPart_id.exists_retraction h (fun _ => rfl) hreg
  · obtain ⟨r, h1, -, F, h3, h4⟩ := h.isPart_id.exists_retraction h (fun _ => rfl)
      fun x hx => absurd (hreg x hx) (hca.trans_le (h.apply_mem_Icc x).1).not_gt.elim
    have he : {x | c ≤ f x} = {x | a ≤ f x} := Set.ext fun x =>
      ⟨fun _ => (h.apply_mem_Icc x).1, fun _ => (hca.trans_le (h.apply_mem_Icc x).1).le⟩
    let S : {x // c ≤ f x} ≃ₜ {x // a ≤ f x} := Homeomorph.setCongr he
    refine ⟨r.comp (S : C({x // c ≤ f x}, {x // a ≤ f x})), fun y hy => ?_, fun x x' hx => ?_,
      (S.symm : C({x // a ≤ f x}, {x // c ≤ f x})).comp (F.comp
        ((ContinuousMap.id unitInterval).prodMap (S : C({x // c ≤ f x}, {x // a ≤ f x})))),
      fun x => ?_, fun x => h4 (S x)⟩
    · show r (S ⟨W.outEnd y, hy⟩) = y
      exact h1 y _
    · exact absurd (hx.symm ▸ (h.apply_mem_Icc x.1).1) hca.not_ge
    · show S.symm (F (0, S x)) = x
      rw [h3, S.symm_apply_apply]

namespace Surgery

variable (h : IsMorseFunctionOn W f a b)
  (hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → f x ≤ v) (hvb : v < b)

include h hcrit hvb

/-- Circles of the outgoing end which are the same above all critical values are the same in
the end. -/
theorem sameCircle_of_sameCircleOn {γ γ' : C(Circle, N.carrier)}
    (hs : SameCircleOn {x | v < f x} (W.outEnd.comp γ) (W.outEnd.comp γ')) :
    SameCircle γ γ' := by
  obtain ⟨K, hK, hKv, hKs⟩ := hs.exists_compact
  obtain ⟨m₀, hm₀, hmK⟩ := hK.exists_forall_le' h.contMDiff.continuous.continuousOn (a := v) hKv
  obtain ⟨r, hr, -, -⟩ := h.exists_retraction_above (c := min m₀ ((v + b) / 2))
    ((min_le_right _ _).trans_lt (by linarith))
    fun x hx => (hcrit x hx).trans_lt (lt_min hm₀ (by linarith))
  obtain ⟨α, β, hα, hβ, hαβ⟩ :=
    hKs.mono (T := {x | min m₀ ((v + b) / 2) ≤ f x}) fun x hx =>
      (min_le_left _ _).trans (hmK x hx)
  have key : ∀ (α : C(Circle, {x // min m₀ ((v + b) / 2) ≤ f x})) (γ : C(Circle, N.carrier)),
      (∀ u, (α u).1 = W.outEnd (γ u)) → r.comp α = γ := fun α γ hα => ContinuousMap.ext fun u => by
    have he : α u = ⟨W.outEnd (γ u), hα u ▸ (α u).2⟩ := Subtype.ext (hα u)
    rw [ContinuousMap.comp_apply, he, hr]
  exact key α γ hα ▸ key β γ' hβ ▸ hαβ.map r

omit h hcrit hvb in
/-- Circles of the outgoing end which are upper circles at the only critical point, of index one,
are the same. -/
theorem sameCircle_of_isUpperCircle {M N : ClosedOrientedManifold 2} {W : BordismB M N}
    {f : W.carrier → ℝ} {p : W.carrier} (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 1 2) {γ γ' : C(Circle, N.carrier)}
    (hγ : IsUpperCircle (𝓡∂ (2 + 1)) f p (W.outEnd.comp γ))
    (hγ' : IsUpperCircle (𝓡∂ (2 + 1)) f p (W.outEnd.comp γ')) : SameCircle γ γ' := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_singleton p)
  exact sameCircle_of_sameCircleOn h (fun x hx => (congrArg f (hC.le hx)).le)
    (h.mem_Ioo p fun hb => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (h.isInteriorPoint hp) hb).2
    (hγ.sameCircleOn finrank_euclideanSpace_fin h.contMDiff (h.isInteriorPoint hp) hp hi hγ')

end Surgery

end BordismPresentation
