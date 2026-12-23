/-
Metrics of cone angle π: locality, pull-backs by diffeomorphisms and translates on a cylinder.
-/
import Canon.Manifold.ConeAnglePiMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Metrics of cone angle `π`: locality and pull-backs

The conditions for a metric of cone angle `π` are local, and a diffeomorphism pulls such a metric
back to one along the preimage of the singular set.  In particular the translates of an orbifold
metric of a cylinder `ℝ × M` are orbifold metrics.

## Main definitions and results

* `ComplementaryLemmas.pullbackForms`: the pull-back of a field of bilinear forms.
* `ComplementaryLemmas.isConeAnglePiMetric_of_locally`: the conditions are local.
* `ComplementaryLemmas.isConeAnglePiMetric_pullbackForms`: the pull-back by a diffeomorphism.
* `ComplementaryLemmas.isConeAnglePiMetric_translate`: the translates on a cylinder.
-/

open Set Filter Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The conditions for a metric of cone angle `π` are local**: a field of forms that near every
interior point is such a metric, along the given set, is one. -/
theorem isConeAnglePiMetric_of_locally [IsManifold I ∞ M] {k : ℕ} {S : Set M}
    {g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ p ∈ I.interior M, ∃ (S' : Set M)
      (g' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      IsConeAnglePiMetric k I S' g' ∧ ∀ᶠ x in 𝓝 p, (x ∈ S ↔ x ∈ S') ∧ g x = g' x) :
    IsConeAnglePiMetric k I S g := by
  refine ⟨fun p hp => ?_, fun p hp v w => ?_, fun p hp v hv => ?_, fun p hp => ?_⟩
  · obtain ⟨S', g', h', e⟩ := h p hp.1
    have hp' : p ∈ I.interior M \ S' := ⟨hp.1, fun hm => hp.2 (e.self_of_nhds.1.2 hm)⟩
    refine ContMDiffWithinAt.congr_of_eventuallyEq (s := I.interior M \ S)
      (f := fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g' x)) ?_
      ((eventually_nhdsWithin_of_eventually_nhds e).mono fun x hx => ?_) ?_
    · refine (h'.contMDiffOn p hp').mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds e] with x hx he
      exact ⟨hx.1, fun hm => hx.2 (he.1.2 hm)⟩
    · simp only [hx.2]
    · simp only [e.self_of_nhds.2]
  · obtain ⟨S', g', h', e⟩ := h p hp.1
    rw [e.self_of_nhds.2]
    exact h'.symm p ⟨hp.1, fun hm => hp.2 (e.self_of_nhds.1.2 hm)⟩ v w
  · obtain ⟨S', g', h', e⟩ := h p hp.1
    rw [e.self_of_nhds.2]
    exact h'.pos p ⟨hp.1, fun hm => hp.2 (e.self_of_nhds.1.2 hm)⟩ v hv
  · obtain ⟨S', g', h', e⟩ := h p hp.1
    obtain ⟨V, ψ, Q, hV, h0, hψ0, hint, hop, hinj, hsm, hbij, hmem, hQ, hQp, hpull⟩ :=
      h'.exists_chart p ⟨hp.1, e.self_of_nhds.1.1 hp.2⟩
    obtain ⟨O, hOe, hO, hpO⟩ := mem_nhds_iff.1 e
    refine ⟨V ∩ ψ ⁻¹' O, ψ, Q, hsm.continuousOn.isOpen_inter_preimage hV hO,
      ⟨h0, show ψ 0 ∈ O from hψ0.symm ▸ hpO⟩, hψ0, hint.mono_left inter_subset_left, ?_,
      hinj.mono inter_subset_left, hsm.mono inter_subset_left, fun q hq => hbij q hq.1,
      fun q hq => (hOe hq.2).1.trans (hmem q hq.1), hQ.mono (preimage_mono inter_subset_left),
      fun q hq => hQp q hq.1, fun q hq hq0 v w => ?_⟩
    · rw [image_inter_preimage]
      exact hop.inter hO
    · rw [hpull q hq.1 hq0 v w, (hOe hq.2).2]

/-- The differential of a map of manifolds, as a map of the model spaces. -/
private abbrev modelDeriv (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (f : M → N)
    (x : M) : E →L[ℝ] E' :=
  mfderiv I J f x

/-- The pull-back of the field `g` of bilinear forms by the map `f`, as a form on the model space:
it takes `(v, w)` to `g (df v, df w)`. -/
def pullbackForms (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (g : ∀ x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) (f : M → N) (y : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (show E' →L[ℝ] E' →L[ℝ] ℝ from g (f y)).bilinearComp (modelDeriv I J f y) (modelDeriv I J f y)

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pull-back of a field of forms by a smooth map is smooth where the field is. -/
theorem contMDiffWithinAt_pullbackForms [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : ∀ x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ} {f : M → N} {y₀ : M}
    {s : Set M} {t : Set N}
    (hg : ContMDiffWithinAt J (J.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞ (fun x : N =>
      TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
        (E := fun x : N => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) x (g x)) t (f y₀))
    (hf : ContMDiffAt I J ∞ f y₀) (hst : MapsTo f s t) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun y : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y
        (pullbackForms I J g f y :)) s y₀ := by
  rw [contMDiffWithinAt_section]
  set e' := trivializationAt E (TangentSpace I (M := M)) y₀ with he'
  set e := trivializationAt E' (TangentSpace J (M := N)) (f y₀) with he
  let G : N → (E' →L[ℝ] E' →L[ℝ] ℝ) := fun x =>
    (trivializationAt (E' →L[ℝ] E' →L[ℝ] ℝ)
      (fun p : N => TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ) (f y₀) ⟨x, g x⟩).2
  have hG : ContMDiffWithinAt J 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ G t (f y₀) :=
    contMDiffWithinAt_section.1 hg
  let A : M → (E →L[ℝ] E') := inTangentCoordinates I J id f (mfderiv I J f) y₀
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ A y₀ := hf.mfderiv_const le_rfl
  have hF : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => (((G (f y)).comp (A y)).flip.comp (A y)).flip) s y₀ := by
    have h1 : ContDiff ℝ ∞ (fun B : E →L[ℝ] E' →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ E E' ℝ)
      exact LinearIsometryEquiv.contDiff _
    have h2 : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
      exact LinearIsometryEquiv.contDiff _
    exact h2.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀
      ((h1.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀
        ((hG.comp y₀ hf.contMDiffWithinAt hst).clm_comp hA.contMDiffWithinAt)).clm_comp
          hA.contMDiffWithinAt)
  have key : ∀ y ∈ (chartAt H y₀).source, f y ∈ (chartAt H' (f y₀)).source →
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y₀)
          ⟨y, (pullbackForms I J g f y :)⟩).2 =
        (((G (f y)).comp (A y)).flip.comp (A y)).flip := fun y hy hy' => by
    have hyb' : f y ∈ e.baseSet := hy'
    ext v w
    have key : ∀ z : E, e.symmL ℝ (f y) (A y z) = mfderiv I J f y (e'.symmL ℝ y z) := fun z =>
      e.symmL_continuousLinearMapAt hyb' _
    simp [G, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.linearMapAt_apply, TangentSpace, hy, ← he, ← he',
      ContinuousLinearMap.bilinearComp_apply, pullbackForms]
    rw [if_pos ⟨hy', mem_univ _⟩]
    exact (congrArg₂ (fun a b => g (f y) a b) (key v) (key w)).symm
  refine hF.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds ?_)
    (key y₀ (mem_chart_source H y₀) (mem_chart_source H' (f y₀)))
  filter_upwards [(chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀),
    hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f y₀)).open_source.mem_nhds (mem_chart_source H' (f y₀)))] with y hy hy'
  exact key y hy hy'

/-- **The pull-back of a metric of cone angle `π`** by a diffeomorphism has cone angle `π` along
the preimage of the singular set. -/
theorem isConeAnglePiMetric_pullbackForms [IsManifold I ∞ M] [IsManifold J ∞ N]
    [BoundarylessManifold I M] [BoundarylessManifold J N]
    {k : ℕ} {S : Set N} {g : ∀ x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k J S g) (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsConeAnglePiMetric k I (Φ ⁻¹' S) fun x => (pullbackForms I J g Φ x :) := by
  have hΦ' : ∀ x : N, MDifferentiableAt J I Φ.symm x := fun x =>
    Φ.symm.contMDiff.mdifferentiable (by simp) x
  have hd : ∀ (x : N) (v : TangentSpace J x),
      mfderiv I J Φ (Φ.symm x) (mfderiv J I Φ.symm x v) = v := fun x v => by
    have h2 : (Φ ∘ Φ.symm : N → N) = id := funext Φ.apply_symm_apply
    rw [← mfderiv_comp_apply x (Φ.contMDiff.mdifferentiable (by simp) _) (hΦ' x) v, h2, mfderiv_id]
    rfl
  refine ⟨fun z hz => ?_, fun z hz v w => ?_, fun z hz v hv => ?_, fun z hz => ?_⟩
  · exact contMDiffWithinAt_pullbackForms
      (h.contMDiffOn (Φ z) ⟨by rw [J.interior_eq_univ]; trivial, hz.2⟩) Φ.contMDiff.contMDiffAt
      fun x hx => ⟨by rw [J.interior_eq_univ]; trivial, hx.2⟩
  · exact h.symm (Φ z) ⟨by rw [J.interior_eq_univ]; trivial, hz.2⟩ _ _
  · refine h.pos (Φ z) ⟨by rw [J.interior_eq_univ]; trivial, hz.2⟩ _ fun h0 => hv ?_
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective (h0.trans (map_zero _).symm)
  · obtain ⟨V, ψ, Q, hV, h0, hψ0, -, hop, hinj, hsm, hbij, hmem, hQ, hQp, hpull⟩ :=
      h.exists_chart (Φ z) ⟨by rw [J.interior_eq_univ]; trivial, hz.2⟩
    have hψ : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J ψ q := fun q hq =>
      (hsm.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
    refine ⟨V, Φ.symm ∘ ψ, Q, hV, h0, by simp [hψ0],
      by rw [I.interior_eq_univ]; exact mapsTo_univ _ _, ?_, Φ.symm.injective.comp_injOn hinj,
      Φ.symm.contMDiff.comp_contMDiffOn hsm, fun q hq => ?_, fun q hq => ?_, hQ, hQp,
      fun q hq hq0 v w => ?_⟩
    · rw [image_comp]
      exact Φ.symm.toHomeomorph.isOpenMap _ hop
    · have e : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (Φ.symm ∘ ψ) q) =
          mfderiv J I Φ.symm (ψ q) ∘ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J ψ q :=
        funext fun v => mfderiv_comp_apply q (hΦ' _) (hψ q hq) v
      rw [e]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (ψ q)).bijective.comp (hbij q hq)
    · rw [mem_preimage, Function.comp_apply, Φ.apply_symm_apply]
      exact hmem q hq
    · have hb : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J
          (fun y => ψ (branchedSquare k y)) q :=
        (hψ _ hq).comp q ((contDiff_fst.prodMk (contDiff_snd.pow 2) :
          ContDiff ℝ ∞ (branchedSquare k)).differentiable (by simp) q).mdifferentiableAt
      have e := fun u => mfderiv_comp_apply q (hΦ' (ψ (branchedSquare k q))) hb u
      have e' := fun u => hd (ψ (branchedSquare k q))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J (fun y => ψ (branchedSquare k y)) q u)
      have hg : ∀ (y y' : N) (_ : y = y') (a b : E'), (g y a b : ℝ) = g y' a b := by
        rintro y _ rfl a b
        rfl
      refine (hpull q hq hq0 v w).trans ?_
      refine (hg _ _ (Φ.apply_symm_apply _).symm _ _).trans ?_
      refine congrArg₂ (fun a b : E' => (g (Φ (Φ.symm (ψ (branchedSquare k q)))) a b : ℝ)) ?_ ?_
      · exact (e' v).symm.trans
          (congrArg (mfderiv I J Φ (Φ.symm (ψ (branchedSquare k q)))) (e v).symm)
      · exact (e' w).symm.trans
          (congrArg (mfderiv I J Φ (Φ.symm (ψ (branchedSquare k q)))) (e w).symm)

/-- The translation by `c` of the cylinder `ℝ × M`. -/
def lineShift (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (c : ℝ) : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M) where
  toEquiv := (Equiv.addRight c).prodCongr (Equiv.refl M)
  contMDiff_toFun := (contMDiff_id.add contMDiff_const).prodMap contMDiff_id
  contMDiff_invFun := (contMDiff_id.add contMDiff_const).prodMap contMDiff_id

/-- The translations of a cylinder do not change tangent vectors. -/
theorem mfderiv_lineShift (c : ℝ) (x : ℝ × M) (v : ℝ × E) :
    (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (lineShift I M c) x v : ℝ × E) = v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) x.1 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id x.1).add_const c).hasMFDerivAt
  have h := mfderiv_prodMap (p := x) h1.mdifferentiableAt (mdifferentiableAt_id (I := I) (x := x.2))
  rw [h1.mfderiv, mfderiv_id] at h
  exact congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L v) h

/-- A field of forms on a cylinder, pulled back by a translation. -/
theorem pullbackForms_lineShift
    (g : ∀ x : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ] ℝ) (c : ℝ) (x : ℝ × M) :
    pullbackForms (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) g (lineShift I M c) x =
      g (x.1 + c, x.2) :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    congrArg₂ (fun a b : ℝ × E => (g (x.1 + c, x.2) a b : ℝ)) (mfderiv_lineShift c x v)
      (mfderiv_lineShift c x w)

/-- **The translates of a metric of cone angle `π`** on a cylinder are metrics of cone angle `π`,
along the translated singular set. -/
theorem isConeAnglePiMetric_translate [IsManifold I ∞ M] [BoundarylessManifold I M] {k : ℕ}
    {S : Set (ℝ × M)}
    {g : ∀ x : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) S g) (c : ℝ) :
    IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) {x : ℝ × M | (x.1 + c, x.2) ∈ S}
      fun x : ℝ × M => (g (x.1 + c, x.2) :) := by
  have h' := isConeAnglePiMetric_pullbackForms h (lineShift I M c)
  rwa [show (fun x : ℝ × M => (pullbackForms (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) g
    (lineShift I M c) x :)) = fun x : ℝ × M => (g (x.1 + c, x.2) :) from
      funext fun x => pullbackForms_lineShift g c x] at h'

end ComplementaryLemmas
