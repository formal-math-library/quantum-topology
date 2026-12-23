import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Controlled
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Defects along a field of projections

Along a fibrewise submanifold a field of projections with the tangent spaces as kernels is a
choice of complements of the tangent spaces, in place of the normals.  Such a field gives, near
the family, a defect which leads from a foot in the family to the point along the complement at
the foot.  Near the family the foot is the only one, so the defect has every symmetry and
compatibility of the field.  Both are controlled by the reparametrisations along which the
family and the field are smooth.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsProjectionField`
* `CobordismSingularities.StrataSmoothing.IsFieldDefect`

## Main results

* `exists_normalField`: the normals are such a field.
* `exists_fieldDefect`: the defect of a field.
-/

open Set Filter HigherBord Canon.Bordism CobordismSingularities.Product
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : Set (V → V)} {n : ℕ} {S W W' : Set (E × V)}
  {C : E × V → E →L[ℝ] E} {g : E × V → E} {β : E →L[ℝ] E →L[ℝ] ℝ}

/-- A controlled field of operators near a family, idempotent at its points with the tangent
space as kernel. -/
structure IsProjectionField (Γ : Set (V → V)) (S : Set (E × V)) (C : E × V → E →L[ℝ] E)
    (W : Set (E × V)) : Prop where
  isOpen : IsOpen W
  subset : S ⊆ W
  controlled : IsControlled Γ C W
  idem : ∀ q ∈ S, IsIdempotentElem (C q)
  ker_eq : ∀ q ∈ S, LinearMap.ker (C q).toLinearMap =
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)

/-- A controlled map near a family which vanishes on it, leads from a foot in it to the point
along the complement of the field at the foot, and whose foot is near the family the only one. -/
structure IsFieldDefect (Γ : Set (V → V)) (S : Set (E × V)) (C : E × V → E →L[ℝ] E)
    (g : E × V → E) (W : Set (E × V)) : Prop where
  isOpen : IsOpen W
  subset : S ⊆ W
  controlled : IsControlled Γ g W
  eq_zero : ∀ q ∈ S, g q = 0
  foot_mem : ∀ q ∈ W, (q.1 - g q, q.2) ∈ S
  fixed : ∀ q ∈ W, C (q.1 - g q, q.2) (g q) = g q
  fibreDeriv_eq : ∀ q ∈ S, fibreDeriv g q = C q
  eventually_unique : ∀ p ∈ S, ∀ᶠ x : (E × V) × E in 𝓝 (p, p.1), (x.2, x.1.2) ∈ S →
    C (x.2, x.1.2) (x.1.1 - x.2) = x.1.1 - x.2 → g x.1 = x.1.1 - x.2

/-- At a point of the family the foot is the point. -/
theorem IsFieldDefect.tendsto_foot (h : IsFieldDefect Γ S C g W) {p : E × V} (hp : p ∈ S) :
    Tendsto (fun q : E × V ↦ (q.1 - g q, q.2)) (𝓝 p) (𝓝 p) := by
  have hc : ContinuousAt (fun q : E × V ↦ (q.1 - g q, q.2)) p :=
    (continuousAt_fst.sub (h.controlled.smooth.continuousOn.continuousAt
      (h.isOpen.mem_nhds (h.subset hp)))).prodMk continuousAt_snd
  rwa [ContinuousAt, h.eq_zero p hp, sub_zero] at hc

/-- Local inverses of a map which fixes the points of a set make it injective near the set. -/
theorem exists_isOpen_injOn_of_fixed {X : Type*} [MetricSpace X] {f : X → X} {S : Set X}
    {U : X → Set X} (hfix : ∀ p ∈ S, f p = p) (hU : ∀ p ∈ S, IsOpen (U p) ∧ p ∈ U p)
    (hf : ∀ p ∈ S, ContinuousOn f (U p)) (hinj : ∀ p ∈ S, InjOn f (U p)) :
    ∃ N : Set X, IsOpen N ∧ S ⊆ N ∧ (N ⊆ ⋃ p ∈ S, U p) ∧ InjOn f N := by
  have hex : ∀ p : S, ∃ δ r : ℝ, 0 < r ∧ r ≤ δ / 3 ∧ Metric.ball p.1 δ ⊆ U p ∧
      ∀ x ∈ Metric.ball p.1 r, dist (f x) p.1 < δ / 3 := by
    intro p
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU p p.2).1 p (hU p p.2).2
    have hc : ContinuousAt f p.1 :=
      (hf p p.2).continuousAt ((hU p p.2).1.mem_nhds (hU p p.2).2)
    obtain ⟨r, hr, hrf⟩ := Metric.continuousAt_iff.1 hc (δ / 3) (by positivity)
    refine ⟨δ, min r (δ / 3), lt_min hr (by positivity), min_le_right _ _, hδU, fun x hx ↦ ?_⟩
    have := hrf (lt_of_lt_of_le hx (min_le_left _ _))
    rwa [hfix p p.2] at this
  choose δ r hr hrδ hsub hfr using hex
  refine ⟨⋃ p : S, Metric.ball p.1 (r p), isOpen_iUnion fun _ ↦ Metric.isOpen_ball,
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hr _)⟩, fun x hx ↦ ?_,
    fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    refine mem_iUnion₂.2 ⟨p.1, p.2, hsub p ?_⟩
    exact Metric.mem_ball.2 (lt_of_lt_of_le hp (by linarith [hr p, hrδ p]))
  obtain ⟨p, hp⟩ := mem_iUnion.1 hx
  obtain ⟨q, hq⟩ := mem_iUnion.1 hy
  have key : ∀ p q : S, ∀ x ∈ Metric.ball p.1 (r p), ∀ y ∈ Metric.ball q.1 (r q), δ q ≤ δ p →
      f x = f y → x = y := fun p q x hp y hq hle hxy ↦ by
    have hp' := Metric.mem_ball.1 hp
    have hq' := Metric.mem_ball.1 hq
    refine hinj p p.2 (hsub p (Metric.mem_ball.2 (by linarith [hr p, hrδ p]))) (hsub p ?_) hxy
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle y q.1 p.1) ?_)
    have h1 : dist q.1 p.1 ≤ dist q.1 (f y) + dist (f y) p.1 := dist_triangle _ _ _
    have h2 : dist q.1 (f y) < δ q / 3 := dist_comm (f y) q.1 ▸ hfr q y hq
    have h3 : dist (f y) p.1 < δ p / 3 := hxy ▸ hfr p x hp
    linarith [hrδ q]
  rcases le_total (δ q) (δ p) with hle | hle
  · exact key p q x hp y hq hle hxy
  · exact (key q p y hq x hp hle hxy.symm).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The derivatives of a normal defect at its feet are a field of projections with the tangent
spaces as kernels. -/
theorem exists_normalField (hΓ : ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
      IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ)
    (hβ : ∀ v, v ≠ 0 → 0 < β v v) (hS : IsFibrewiseSubmanifold n S) :
    ∃ (g : E × V → E) (W : Set (E × V)), IsNormalDefect β S g W ∧ IsControlled Γ g W ∧
      IsProjectionField Γ S (fun q ↦ fibreDeriv g (q.1 - g q, q.2)) W := by
  obtain ⟨g, W, hg, hψ⟩ := exists_normalDefect hβ hS
  have hgc : IsControlled Γ g W :=
    ⟨hg.isSmoothAlongFibres, fun ψ h ↦ hψ ψ (hΓ ψ h).1 (hΓ ψ h).2⟩
  have hfoot : ∀ q ∈ S, (q.1 - g q, q.2) = q := fun q hq ↦ by simp [hg.eq_zero q hq]
  refine ⟨g, W, hg, hgc, hg.isOpen, hg.subset, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact (hgc.fibreDeriv hg.isOpen fun ψ h ↦ (hΓ ψ h).1.continuous).comp
      ((IsControlled.of_contDiff contDiff_id).sub hgc hg.isOpen) hg.isOpen hg.isOpen
      fun q hq ↦ hg.subset (hg.foot_mem q hq)
  · simp only [hfoot q hq]
    exact (hg.fibreDeriv_spec hq).1
  · simp only [hfoot q hq]
    exact (hg.fibreDeriv_spec hq).2

/-- A field of projections with the tangent spaces as kernels has a defect. -/
theorem exists_fieldDefect {g₀ : E × V → E} {W₀ : Set (E × V)}
    (hΓc : ∀ ψ ∈ Γ, Continuous ψ) (h₀ : IsNormalDefect β S g₀ W₀)
    (hg₀ : IsControlled Γ g₀ W₀) (hC : IsProjectionField Γ S C W) :
    ∃ (g : E × V → E) (W' : Set (E × V)), IsFieldDefect Γ S C g W' := by
  classical
  let r : E × V → E := fun q ↦ q.1 - g₀ q
  let A : E × V → E →L[ℝ] E := fibreDeriv g₀
  let W₁ : Set (E × V) := W₀ ∩ W
  have hW₁ : IsOpen W₁ := h₀.isOpen.inter hC.isOpen
  have hrW : ∀ q ∈ W₀, (r q, q.2) ∈ W₁ := fun q hq ↦
    ⟨h₀.subset (h₀.foot_mem q hq), hC.subset (h₀.foot_mem q hq)⟩
  have hidc : IsControlled Γ (fun q : E × V ↦ q.1) W₁ := IsControlled.of_contDiff contDiff_id
  have hrc : IsControlled Γ r W₁ := hidc.sub (hg₀.mono inter_subset_left) hW₁
  have hCr : IsControlled Γ (fun q : E × V ↦ C (r q, q.2)) W₁ :=
    hC.controlled.comp hrc hW₁ hC.isOpen fun q hq ↦ (hrW q hq.1).2
  have hr_self : ∀ q ∈ S, r q = q.1 := fun q hq ↦ by simp [r, h₀.eq_zero q hq]
  have hSW₁ : S ⊆ W₁ := fun q hq ↦ ⟨h₀.subset hq, hC.subset hq⟩
  -- the point of the complement over a point near the family
  let h : E × V → E := fun q ↦ r q + C (r q, q.2) (q.1 - r q)
  have hh : IsControlled Γ h W₁ := hrc.add (hCr.clm_apply (hidc.sub hrc hW₁) hW₁) hW₁
  have hfix : ∀ q ∈ S, h q = q.1 := fun q hq ↦ by simp [h, hr_self q hq]
  have hrd : ∀ q ∈ S, HasFDerivAt (fun e ↦ r (e, q.2))
      (ContinuousLinearMap.id ℝ E - A q) q.1 := fun q hq ↦
    (hasFDerivAt_id q.1).sub ((hg₀.smooth.hasFDerivAt (h₀.subset hq)))
  have hhd : ∀ q ∈ S, HasFDerivAt (fun e ↦ h (e, q.2))
      (ContinuousLinearMap.id ℝ E - A q + (C q).comp (A q)) q.1 := fun q hq ↦ by
    refine ((hrd q hq).add ((hCr.smooth.hasFDerivAt (hSW₁ hq)).clm_apply
      ((hasFDerivAt_id q.1).sub (hrd q hq)))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hr_self q hq]
  have hCA : ∀ q ∈ S, ∀ v, C q (A q v) = C q v := fun q hq v ↦ by
    obtain ⟨hi, hk⟩ := h₀.fibreDeriv_spec hq
    have h1 : v - A q v ∈ LinearMap.ker (A q).toLinearMap := by
      show A q (v - A q v) = 0
      rw [map_sub, show A q (A q v) = A q v from DFunLike.congr_fun hi.eq v, sub_self]
    rw [hk, ← hC.ker_eq q hq] at h1
    have h2 : C q (v - A q v) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hhinj : ∀ q ∈ S, Function.Injective
      (ContinuousLinearMap.id ℝ E - A q + (C q).comp (A q)).toLinearMap := fun q hq ↦ by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hv' : v - A q v + C q (A q v) = 0 := hv
    have h1 : C q v = 0 := by
      have := congrArg (C q) hv'
      rwa [map_add, map_sub, map_zero, hCA q hq, sub_self, zero_add,
        show C q (C q v) = C q v from DFunLike.congr_fun (hC.idem q hq).eq v] at this
    have h2 : A q v = 0 := by
      have h3 : v ∈ LinearMap.ker (C q).toLinearMap := h1
      rw [hC.ker_eq q hq, ← (h₀.fibreDeriv_spec hq).2] at h3
      exact h3
    simpa [h2] using hv'
  -- its local inverses
  have hloc : ∀ p : S, ∃ G : OpenPartialHomeomorph (E × V) (E × V), (p : E × V) ∈ G.source ∧
      G.source ⊆ W₁ ∧ (∀ x ∈ G.source, G x = (h x, x.2)) ∧
      IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target := fun p ↦
    hh.smooth.exists_openPartialHomeomorph hW₁ (hSW₁ p.2)
      ((LinearEquiv.ofInjectiveEndo _ (hhinj p p.2)).toContinuousLinearEquiv)
      ((ContinuousLinearMap.ext fun v ↦ rfl).trans (hhd p p.2).fderiv.symm)
  choose G hpG hGW hG hGs using hloc
  let hX : E × V → E × V := fun x ↦ (h x, x.2)
  obtain ⟨N, hN, hSN, hNsub, hNinj⟩ := exists_isOpen_injOn_of_fixed (f := hX) (S := S)
    (U := fun p ↦ if hp : p ∈ S then (G ⟨p, hp⟩).source else ∅)
    (fun p hp ↦ Prod.ext (hfix p hp) rfl) (fun p hp ↦ by simp [hp, (G _).open_source, hpG])
    (fun p hp ↦ by
      simp only [dif_pos hp]
      exact (G _).continuousOn.congr fun x hx ↦ (hG _ x hx).symm)
    (fun p hp ↦ by
      simp only [dif_pos hp]
      exact (G _).injOn.congr fun x hx ↦ hG _ x hx)
  have hNW : N ⊆ W₁ := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hNsub hx)
    rw [dif_pos hp] at hxp
    exact hGW _ hxp
  have hNinv : ∀ x ∈ N, ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = fibreDeriv h x := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hNsub hx)
    rw [dif_pos hp] at hxp
    set q : S := ⟨p, hp⟩
    have hyt : ((h x, x.2) : E × V) ∈ (G q).target := hG q x hxp ▸ (G q).map_source hxp
    have hsy : (G q).symm (h x, x.2) = x := (congrArg _ (hG q x hxp).symm).trans
      ((G q).left_inv hxp)
    have h2 : HasFDerivAt (fun e ↦ ((G q).symm (e, x.2)).1)
        (fibreDeriv (fun y ↦ ((G q).symm y).1) (h x, x.2)) (h (x.1, x.2)) :=
      (hGs q).hasFDerivAt hyt
    have h1 : HasFDerivAt (fun e ↦ h (e, x.2)) (fibreDeriv h x) x.1 :=
      hh.smooth.hasFDerivAt (hGW q hxp)
    have h3 : HasFDerivAt (fun e ↦ ((G q).symm (h (e, x.2), x.2)).1) _ x.1 :=
      HasFDerivAt.comp (g := fun e ↦ ((G q).symm (e, x.2)).1) x.1 h2 h1
    have hev : (fun e ↦ ((G q).symm (h (e, x.2), x.2)).1) =ᶠ[𝓝 x.1] id :=
      eventually_of_mem (((G q).open_source.preimage (Continuous.prodMk_left x.2)).mem_nhds hxp)
        fun e he ↦ by
          show ((G q).symm (h (e, x.2), x.2)).1 = e
          rw [← hG q (e, x.2) he, (G q).left_inv he]
    have hinj : Function.Injective (fibreDeriv h x).toLinearMap :=
      Function.LeftInverse.injective fun v ↦
        DFunLike.congr_fun ((hev.hasFDerivAt_iff.1 h3).unique (hasFDerivAt_id _)) v
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v ↦ rfl⟩
  have : Nonempty (E × V) := ⟨0⟩
  obtain ⟨H, hHs, hH, hHinv⟩ :=
    (hh.smooth.mono hNW).exists_openPartialHomeomorph_of_injOn hN hNinv hNinj
  have hH2 : ∀ y ∈ H.target, (H.symm y).2 = y.2 ∧ h (H.symm y) = y.1 := fun y hy ↦
    have he : ((h (H.symm y), (H.symm y).2) : E × V) = y :=
      (hH (H.symm y)).symm.trans (H.right_inv hy)
    ⟨(congrArg Prod.snd he :), (congrArg Prod.fst he :)⟩
  have hHS : ∀ q ∈ S, q ∈ H.target ∧ H.symm q = q := fun q hq ↦ by
    have hqs : q ∈ H.source := hHs ▸ hSN hq
    have he : H q = q := (hH q).trans (Prod.ext (hfix q hq) rfl)
    exact ⟨he ▸ H.map_source hqs, (congrArg H.symm he.symm).trans (H.left_inv hqs)⟩
  have hsymm : ∀ y ∈ H.target, H.symm y = ((H.symm y).1, y.2) := fun y hy ↦
    Prod.ext rfl (hH2 y hy).1
  have hsrc : ∀ y ∈ H.target, H.symm y ∈ W₁ := fun y hy ↦ hNW (hHs ▸ H.map_target hy)
  -- the inverse is controlled
  have hinvc : IsControlled Γ (fun y ↦ (H.symm y).1) H.target := by
    refine ⟨hHinv, fun ψ hψ x hx ↦ ?_⟩
    let z : E := (H.symm (x.1, ψ x.2)).1
    have hz : H.symm (x.1, ψ x.2) = (z, ψ x.2) := hsymm _ hx
    have hzN : (z, ψ x.2) ∈ N := hz ▸ hHs ▸ H.map_target hx
    have hK' : ContDiffAt ℝ ∞ (fun w : E × V ↦ h (w.1, ψ w.2)) (z, x.2) :=
      (hh.joint ψ hψ).contDiffAt ((hW₁.preimage
        (continuous_fst.prodMk ((hΓc ψ hψ).comp continuous_snd))).mem_nhds (hNW hzN))
    let K : E × V → E × V := fun w ↦ (h (w.1, ψ w.2), w.2)
    have hK : ContDiffAt ℝ ∞ K (z, x.2) := hK'.prodMk contDiffAt_snd
    obtain ⟨B, hB⟩ := hNinv _ hzN
    have hKinj : Function.Injective (fderiv ℝ K (z, x.2)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      have hd := (hK.differentiableAt (by simp)).hasFDerivAt
      have h2 := (hasFDerivAt_snd.comp (z, x.2) hd).unique hasFDerivAt_snd
      have hw2 : w.2 = 0 := by
        have := DFunLike.congr_fun h2 w
        simpa [show fderiv ℝ K (z, x.2) w = 0 from hw] using this.symm
      have hd1 : HasFDerivAt (fun e ↦ (K (e, x.2)).1) _ z :=
        hasFDerivAt_fst.comp z (HasFDerivAt.comp (g := K) z hd (hasFDerivAt_prodMk_left z x.2))
      have h1 := hd1.unique (hh.smooth.hasFDerivAt (q := (z, ψ x.2)) (hNW hzN))
      rw [← hB] at h1
      have hw1 : w.1 = 0 := B.injective (((DFunLike.congr_fun h1 w.1).symm.trans (by
        show (fderiv ℝ K (z, x.2) (w.1, 0)).1 = 0
        rw [show (w.1, (0 : V)) = w from Prod.ext rfl hw2.symm,
          show fderiv ℝ K (z, x.2) w = 0 from hw]
        rfl)).trans (map_zero B).symm)
      exact Prod.ext hw1 hw2
    let Ke : (E × V) ≃L[ℝ] E × V :=
      (LinearEquiv.ofInjectiveEndo _ hKinj).toContinuousLinearEquiv
    have hKd : HasFDerivAt K (Ke : E × V →L[ℝ] E × V) (z, x.2) :=
      (hK.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ rfl)
    let L := hK.toOpenPartialHomeomorph K hKd (by simp)
    have hzL : (z, x.2) ∈ L.source := hK.mem_toOpenPartialHomeomorph_source hKd (by simp)
    have hLz : L (z, x.2) = x := Prod.ext ((congrArg h hz).symm.trans (hH2 _ hx).2) rfl
    have hLinv : ContDiffAt ℝ ∞ L.symm x := by
      rw [← hLz]
      refine L.contDiffAt_symm (f₀' := Ke) (L.map_source hzL) ?_ ?_
      · rwa [L.left_inv hzL]
      · rwa [L.left_inv hzL]
    refine ((contDiffAt_fst.comp x hLinv).congr_of_eventuallyEq ?_).contDiffWithinAt
    have hc : ContinuousAt (fun y : E × V ↦ (y.1, ψ y.2)) x :=
      (continuous_fst.prodMk ((hΓc ψ hψ).comp continuous_snd)).continuousAt
    have hc' : ContinuousAt (fun y : E × V ↦ ((H.symm (y.1, ψ y.2)).1, y.2)) x :=
      (continuous_fst.continuousAt.comp ((H.continuousAt_symm hx).comp_of_eq hc rfl)).prodMk
        continuousAt_snd
    filter_upwards [hc.eventually_mem (H.open_target.mem_nhds hx),
      hc'.eventually_mem (L.open_source.mem_nhds hzL)] with y hy hy'
    have hLy : L ((H.symm (y.1, ψ y.2)).1, y.2) = y :=
      Prod.ext ((congrArg h (hsymm _ hy)).symm.trans (hH2 _ hy).2) rfl
    show (H.symm (y.1, ψ y.2)).1 = (L.symm y).1
    rw [(congrArg L.symm hLy.symm).trans (L.left_inv hy')]
  -- the defect
  let g : E × V → E := fun y ↦ y.1 - r ((H.symm y).1, y.2)
  have hmap : MapsTo (fun y : E × V ↦ ((H.symm y).1, y.2)) H.target W₁ := fun y hy ↦ by
    show ((H.symm y).1, y.2) ∈ W₁
    rw [← hsymm y hy]
    exact hsrc y hy
  have hrH : IsControlled Γ (fun y ↦ r ((H.symm y).1, y.2)) H.target :=
    hrc.comp hinvc H.open_target hW₁ hmap
  have hfootS : ∀ y ∈ H.target, (r ((H.symm y).1, y.2), y.2) ∈ S := fun y hy ↦
    h₀.foot_mem _ (hmap hy).1
  refine ⟨g, H.target, H.open_target, fun q hq ↦ (hHS q hq).1,
    (IsControlled.of_contDiff contDiff_id).sub hrH H.open_target, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · simp [g, (hHS q hq).2, hr_self q hq]
  · simpa [g] using hfootS q hq
  · set z : E × V := ((H.symm q).1, q.2)
    have he : q.1 - r z = C (r z, q.2) (z.1 - r z) := by
      have h' : h z = q.1 := by
        rw [show z = H.symm q from (hsymm q hq).symm]
        exact (hH2 q hq).2
      rw [← h']
      exact add_sub_cancel_left _ _
    show C (q.1 - (q.1 - r z), q.2) (q.1 - r z) = q.1 - r z
    rw [sub_sub_cancel, he]
    exact DFunLike.congr_fun (hC.idem (r z, q.2) (hfootS q hq)).eq _
  · -- the derivative on the family
    have hz : ((H.symm q).1, q.2) = q := by rw [(hHS q hq).2]
    let B := fibreDeriv (fun y ↦ (H.symm y).1) q
    have hB : HasFDerivAt (fun e ↦ (H.symm (e, q.2)).1) B q.1 := hHinv.hasFDerivAt (hHS q hq).1
    have hinvB : ∀ v, (ContinuousLinearMap.id ℝ E - A q + (C q).comp (A q)) (B v) = v := by
      have h1 : HasFDerivAt (fun e ↦ h (e, q.2))
          (ContinuousLinearMap.id ℝ E - A q + (C q).comp (A q)) ((H.symm (q.1, q.2)).1) := by
        rw [(hHS q hq).2]
        exact hhd q hq
      have hev : (fun e ↦ h ((H.symm (e, q.2)).1, q.2)) =ᶠ[𝓝 q.1] id :=
        eventually_of_mem ((H.open_target.preimage (Continuous.prodMk_left q.2)).mem_nhds
          (hHS q hq).1) fun e he ↦ ((congrArg h (hsymm (e, q.2) he)).symm.trans (hH2 _ he).2)
      exact fun v ↦ DFunLike.congr_fun
        ((hev.hasFDerivAt_iff.1 (HasFDerivAt.comp (g := fun e ↦ h (e, q.2)) q.1 h1 hB)).unique
          (hasFDerivAt_id _)) v
    have hr' : HasFDerivAt (fun e ↦ r (e, q.2)) (ContinuousLinearMap.id ℝ E - A q)
        ((H.symm (q.1, q.2)).1) := by
      rw [(hHS q hq).2]
      exact hrd q hq
    have hgd : HasFDerivAt (fun e ↦ g (e, q.2))
        (ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E - A q).comp B) q.1 :=
      (hasFDerivAt_id q.1).sub (HasFDerivAt.comp (g := fun e ↦ r (e, q.2)) q.1 hr' hB)
    refine hgd.fderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    show v - (B v - A q (B v)) = C q v
    conv_lhs => enter [1]; rw [← hinvB v]
    conv_rhs => rw [← hinvB v]
    simp only [add_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, hCA q hq]
    rw [show C q (C q (B v)) = C q (B v) from DFunLike.congr_fun (hC.idem q hq).eq _]
    abel
  · -- near the family the foot is the only one
    let k : E × (E × V) → E := fun x ↦
      g₀ (x.1, x.2.2) + (1 - C (r (x.1, x.2.2), x.2.2)) (x.1 - x.2.1)
    let D : Set (E × (E × V)) := {x | (x.1, x.2.2) ∈ W₁}
    have hD : IsOpen D := hW₁.preimage (continuous_fst.prodMk continuous_snd.snd)
    have hk : IsSmoothAlongFibres k D := by
      have h1 : IsSmoothAlongFibres (fun x : E × (E × V) ↦ g₀ (x.1, x.2.2)) D :=
        (hg₀.smooth.mono inter_subset_left).pullback continuous_snd
      have h2 : IsSmoothAlongFibres
          (fun x : E × (E × V) ↦ C (r (x.1, x.2.2), x.2.2)) D :=
        hCr.smooth.pullback continuous_snd
      have h3 : IsSmoothAlongFibres (fun x : E × (E × V) ↦ x.1 - x.2.1) D :=
        IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × E ↦ x.1 - x.2)
          (φ := fun y : E × V ↦ y.1) (contDiff_fst.sub contDiff_snd) continuous_fst _
      exact h1.add ((IsSmoothAlongFibres.of_contDiff (P := E × V) (U := univ)
        (g := fun y : (E →L[ℝ] E) × E ↦ (1 - y.1) y.2)
        ((contDiff_const.sub contDiff_fst).clm_apply contDiff_snd)).comp
          (isSmoothAlongFibres_iff_forall.2 fun j ↦
            (h2.contDiffAlongFibres j).prodMk (h3.contDiffAlongFibres j))
          hD isOpen_univ fun _ _ ↦ trivial)
    let p' : E × (E × V) := (p.1, p)
    have hp' : p' ∈ D := hSW₁ hp
    have hk' : HasFDerivAt (fun x ↦ k (x, p'.2)) (A p + (1 - C p)) p.1 := by
      have h2 : HasFDerivAt (fun x ↦ C (r (x, p.2), p.2)) _ p.1 :=
        hCr.smooth.hasFDerivAt (hSW₁ hp)
      refine ((hg₀.smooth.hasFDerivAt (h₀.subset hp)).add ((h2.const_sub 1).clm_apply
        ((hasFDerivAt_id p.1).sub_const p.1))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [hr_self p hp, A]
    have hkinj : Function.Injective (A p + (1 - C p)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      have hv' : A p v + (v - C p v) = 0 := hv
      have h1 : C p v = 0 := by
        have := congrArg (C p) hv'
        rwa [map_add, map_sub, map_zero, hCA p hp,
          show C p (C p v) = C p v from DFunLike.congr_fun (hC.idem p hp).eq v, sub_self,
          add_zero] at this
      have h2 : A p v = 0 := by
        have h3 : v ∈ LinearMap.ker (C p).toLinearMap := h1
        rw [hC.ker_eq p hp, ← (h₀.fibreDeriv_spec hp).2] at h3
        exact h3
      simpa [h1, h2] using hv'
    obtain ⟨K, hpK, hKD, hK, -⟩ := hk.exists_openPartialHomeomorph hD hp'
      ((LinearEquiv.ofInjectiveEndo _ hkinj).toContinuousLinearEquiv)
      ((ContinuousLinearMap.ext fun v ↦ rfl).trans hk'.fderiv.symm)
    have hc1 : ContinuousAt (fun x : (E × V) × E ↦ (x.2, x.1)) (p, p.1) :=
      (continuous_snd.prodMk continuous_fst).continuousAt
    have hc2 : ContinuousAt (fun x : (E × V) × E ↦ (x.1.1 - g x.1, x.1)) (p, p.1) := by
      have hgc : ContinuousAt g p :=
        ((IsControlled.of_contDiff contDiff_id).sub hrH H.open_target).smooth.continuousOn
          |>.continuousAt (H.open_target.mem_nhds (hHS p hp).1)
      exact (continuous_fst.fst.continuousAt.sub (hgc.comp_of_eq continuousAt_fst rfl)).prodMk
        continuousAt_fst
    have hg0 : g p = 0 := by simp [g, (hHS p hp).2, hr_self p hp]
    filter_upwards [hc1.eventually_mem (K.open_source.mem_nhds hpK),
      hc2.eventually_mem (K.open_source.mem_nhds (by simpa [hg0] using hpK)),
      (continuous_fst.tendsto (p, p.1)).eventually
        (H.open_target.eventually_mem (hHS p hp).1)] with x hx hx' hxt hxS hxC
    have hzero : ∀ y : E, (y, x.1.2) ∈ S → C (y, x.1.2) (x.1.1 - y) = x.1.1 - y →
        k (y, x.1) = 0 := fun y hy hyC ↦ by
      show g₀ (y, x.1.2) + (1 - C (r (y, x.1.2), x.1.2)) (y - x.1.1) = 0
      rw [h₀.eq_zero _ hy, hr_self _ hy, zero_add, ← neg_sub x.1.1 y, map_neg]
      simp [hyC]
    have hy' : (x.1.1 - g x.1, x.1.2) ∈ S := by simpa [g] using hfootS x.1 hxt
    have hyC' : C (x.1.1 - g x.1, x.1.2) (g x.1) = g x.1 := by
      set z : E × V := ((H.symm x.1).1, x.1.2)
      have he : x.1.1 - r z = C (r z, x.1.2) (z.1 - r z) := by
        have h' : h z = x.1.1 := by
          rw [show z = H.symm x.1 from (hsymm _ hxt).symm]
          exact (hH2 _ hxt).2
        rw [← h']
        exact add_sub_cancel_left _ _
      show C (x.1.1 - (x.1.1 - r z), x.1.2) (x.1.1 - r z) = x.1.1 - r z
      rw [sub_sub_cancel, he]
      exact DFunLike.congr_fun (hC.idem (r z, x.1.2) (hfootS _ hxt)).eq _
    have he : K (x.1.1 - g x.1, x.1) = K (x.2, x.1) := by
      rw [hK _ hx', hK _ hx, hzero _ hy' ?_, hzero _ hxS hxC]
      rw [show x.1.1 - (x.1.1 - g x.1) = g x.1 from sub_sub_cancel _ _]
      exact hyC'
    have hfst : x.1.1 - g x.1 = x.2 := congrArg Prod.fst (K.injOn hx' hx he)
    rw [← hfst, sub_sub_cancel]

end CobordismSingularities.StrataSmoothing
