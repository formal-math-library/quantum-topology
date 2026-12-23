/-
Surgery with coefficient `1 / m` on a knot in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists

/-!
# Surgery with coefficient `1 / m` in the two parts of the library

A `Canon.IsReciprocalGluing` with coefficient `m` along a tube on the circle is a
`Manifold3.IsOrientedDehnSurgery` with coefficients `1 / m` along the same tube with its angle
unrolled.  As surgeries exist and are unique up to diffeomorphism, every surgery of the latter
kind is diffeomorphic to one of the former (`Manifold3.IsOrientedDehnSurgery.exists_diffeomorph`).

## Main results

* `Canon.IsOrientedTube.link`, `Canon.IsOrientedTube.tube`: the knot and tube of period `2π`;
* `Canon.IsReciprocalGluing.isOrientedDehnSurgery`;
* `Manifold3.isOrientedDehnSurgery_of_reciprocalGluing`.
-/

noncomputable section

open Module Set Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- A map of the solid torus on the circle, read at an angle. -/
def unroll {X : Type*} (f : Circle × ℂ → X) (p : ℝ × ℂ) : X :=
  f (Circle.exp p.1, p.2)

/-- A local diffeomorphism of the solid torus, read at an angle, is one at every point. -/
theorem isLocalDiffeomorphAt_unroll {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {f : Circle × ℂ → N}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (unroll f) p :=
  ((Knot.isLocalDiffeomorphAt_circleExp p.1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp _ _ (hf _)

namespace IsOrientedTube

omit [T2Space M] in
/-- The unrolled tube is smooth. -/
theorem contMDiff_unroll (h : IsOrientedTube o K τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (unroll τ) := fun p =>
  (isLocalDiffeomorphAt_unroll h.isLocalDiffeomorph p).contMDiffAt

omit [T2Space M] in
/-- The unrolled tube has injective differential. -/
theorem injective_mfderiv_unroll (h : IsOrientedTube o K τ) (p : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (unroll τ) p) :=
  ((isLocalDiffeomorphAt_unroll h.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
    (by simp)).injective

omit [T2Space M] in
/-- Two points with one image under the unrolled tube. -/
theorem unroll_eq (h : IsOrientedTube o K τ) {s t : ℝ} {w w' : ℂ}
    (e : unroll τ (s, w) = unroll τ (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e' := h.isOpenEmbedding.injective e
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
  exact ⟨congrArg Prod.snd e', k, by linarith⟩

omit [T2Space M] in
/-- The curve along the core of a tube has differential nowhere zero. -/
theorem mfderiv_core_ne_zero (h : IsOrientedTube o K τ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unroll τ (s, 0)) t ≠ 0 :=
  Knot.Tube.mfderiv_comp_ne_zero h.contMDiff_unroll (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
    (Or.inl one_ne_zero) (h.injective_mfderiv_unroll _)

/-- The core of a tube as a parametrised knot of period `2π`. -/
def link (h : IsOrientedTube o K τ) : Knot.Link (𝓡 3) M 1 where
  toFun _ t := unroll τ (t, 0)
  contMDiff' _ := Knot.Tube.contMDiff_comp_curve h.contMDiff_unroll contDiff_id contDiff_const
  periodic' _ t := by simp [unroll, Circle.exp_add, Circle.exp_two_pi]
  mfderiv_ne_zero' _ := h.mfderiv_core_ne_zero
  injective' _ _ _ _ e := ⟨Subsingleton.elim _ _, (h.unroll_eq e).2⟩

/-- A tube on the circle as a tube of period `2π` of its core. -/
def tube (h : IsOrientedTube o K τ) : Knot.Tube h.link where
  toFun _ := unroll τ
  contMDiff' _ := h.contMDiff_unroll
  periodic' _ t w := by simp [unroll, Circle.exp_add, Circle.exp_two_pi]
  mfderiv_injective' _ := h.injective_mfderiv_unroll
  injective' _ _ _ _ _ _ e := ⟨Subsingleton.elim _ _, h.unroll_eq e⟩
  core' _ _ := rfl

/-- The circle form of the unrolled tube is the tube. -/
theorem circleTube_tube (h : IsOrientedTube o K τ) (i : Fin 1) : h.tube.circleTube i = τ := by
  funext p
  exact congrArg τ (Prod.ext (Circle.exp_arg p.1) rfl)

/-- The only component of the core is the knot. -/
theorem range_link (h : IsOrientedTube o K τ) (i : Fin 1) : range (h.link i) = K := by
  rw [← h.tube.range_circleTube_core i, h.circleTube_tube, h.range_core]

/-- The knot of a tube is the core of its tube. -/
theorem carrier_link (h : IsOrientedTube o K τ) : h.link.carrier = K := by
  rw [Knot.Link.carrier, iUnion_congr h.range_link, iUnion_const]

/-- The unrolled tube preserves orientation. -/
theorem preservesOrientation_tube (h : IsOrientedTube o K τ) :
    h.tube.PreservesOrientation (Manifold.Orientation.ofOther o) := by
  intro i
  set o₁ := Manifold.Orientation.ofOther o with ho₁
  set D : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h.tube i) (0 : ℝ × ℂ)).toLinearMap
  rcases preservesOrientation_or_neg (A := D) (h.tube.mfderiv_self_bijective i (0 : ℝ × ℂ))
    Manifold3.stdOrientationRealComplex (o₁.toFun (h.tube i (0 : ℝ × ℂ))) with hp | hn
  · exact h.tube.preserves_of_preservesAt i
      (((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).preservesAt_iff_other o₁ (h.tube i) 0).2 hp)
  · exfalso
    have hT : h.tube.PreservesOrientation (-o₁) := fun j => by
      obtain rfl := Subsingleton.elim i j
      exact h.tube.preserves_of_preservesAt i
        (((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).preservesAt_iff_other (-o₁) (h.tube i) 0).2 hn)
    obtain ⟨_, hneg⟩ := (h.tube.isOrientedTube_circleTube hT i).orientation 0
    obtain ⟨_, hpos⟩ := h.orientation 0
    rw [h.circleTube_tube i] at hneg
    exact hpos.not_neg hneg

end IsOrientedTube

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o' : ManifoldOrientation (𝓡 3) N} {n : ℤ} {σ : Circle × ℂ → N} {ψ : M → N}

/-- The change of angle `(t, w) ↦ (t + m arg w, w)` of a punctured solid torus near `(0, 1)`. -/
def angleShift (m : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + m * Complex.imCLM (Complex.log p.2), p.2)

/-- The change of angle is smooth near `(0, 1)` with Jacobian determinant one there. -/
theorem contDiffAt_angleShift (m : ℤ) :
    ContDiffAt ℝ ∞ (angleShift m) ((0 : ℝ), (1 : ℂ)) ∧
      (fderiv ℝ (angleShift m) ((0 : ℝ), (1 : ℂ))).det = 1 := by
  have hlog : HasStrictFDerivAt (fun p : ℝ × ℂ => Complex.log p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) ((0 : ℝ), (1 : ℂ)) := by
    have h1 := (Complex.hasStrictDerivAt_log (x := (1 : ℂ))
        (by simp)).hasStrictFDerivAt.restrictScalars ℝ
    have h2 := h1.comp ((0 : ℝ), (1 : ℂ))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (1 : ℂ))))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hd : HasFDerivAt (angleShift m)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ + (m : ℝ) • Complex.imCLM.comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((0 : ℝ), (1 : ℂ)) :=
    (hasFDerivAt_fst.add
      ((Complex.imCLM.hasFDerivAt.comp _ hlog.hasFDerivAt).const_mul (m : ℝ))).prodMk
          hasFDerivAt_snd
  constructor
  · exact (contDiffAt_fst.add (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (by simp)).restrict_scalars ℝ |>.comp _ contDiffAt_snd)))).prodMk
        contDiffAt_snd
  · rw [hd.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

namespace IsReciprocalGluing

omit [T2Space M] [T2Space N] in
/-- The point of the complement map over a point of the punctured tube. -/
theorem gluing_unroll (hg : IsReciprocalGluing o o' K n τ σ ψ) (t : ℝ) (w : ℂ) (hw : w ≠ 0) :
    unroll σ (t, w) = ψ (unroll τ ((t + n * Complex.arg w : ℝ), w)) := by
  refine Eq.symm ?_
  show ψ (τ (Circle.exp (t + n * Complex.arg w), w)) = σ (Circle.exp t, w)
  rw [hg.gluing _ w hw]
  refine congrArg σ (Prod.ext ?_ rfl)
  simp only [reciprocalTwist, zpow_neg, Circle.exp_add, ← Circle.exp_intCast_mul]
  exact mul_inv_cancel_right _ _

omit [T2Space M] [T2Space N] in
/-- The map of the complement is a local diffeomorphism with bijective differential. -/
theorem bijective_mfderiv (hg : IsReciprocalGluing o o' K n τ σ ψ) {y : M} (hy : y ∉ K) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) ψ y) :=
  (hg.orientation y hy).bijective

/-- A gluing with coefficient `n` exhibits Dehn surgery with coefficients `1 / n` along the
unrolled tube. -/
theorem isOrientedDehnSurgery (hg : IsReciprocalGluing o o' K n τ σ ψ)
    (hτ : IsOrientedTube o K τ) :
    Manifold3.IsOrientedDehnSurgery (Manifold.Orientation.ofOther o) hτ.tube (fun _ => 1)
      (fun _ => n) (Manifold.Orientation.ofOther o') := by
  set o₁ := Manifold.Orientation.ofOther o
  set o₂ := Manifold.Orientation.ofOther o'
  have hKc : IsOpen Kᶜ := by
    rw [← hτ.carrier_link]
    exact hτ.link.complement.isOpen
  have hmem : ∀ {y : M}, y ∈ hτ.link.complement ↔ y ∉ K := fun {y} => by
    show y ∈ hτ.link.carrierᶜ ↔ _
    rw [hτ.carrier_link]; rfl
  have hat : ∀ {y : M}, y ∉ K → ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun {y} hy =>
    hg.contMDiffOn.contMDiffAt (hKc.mem_nhds hy)
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : hτ.link.complement => ψ y := fun y =>
    (hat (hmem.1 y.2)).comp y contMDiff_subtype_val.contMDiffAt
  have hloc : ∀ y : hτ.link.complement,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : hτ.link.complement => ψ y) y := by
    intro y
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun z => he.contMDiffAt) ?_
    rw [show (fun z : hτ.link.complement => ψ z) = ψ ∘ Subtype.val from rfl,
      mfderiv_comp y ((hat (hmem.1 y.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact hg.bijective_mfderiv (hmem.1 y.2)
  have hemb : IsOpenEmbedding fun y : hτ.link.complement => ψ y :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap he.continuous
      (fun y z e => Subtype.ext (hg.injOn (hmem.1 y.2) (hmem.1 z.2) e))
      (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ _ from hloc).isLocalHomeomorph.isOpenMap
  have hσs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (unroll σ) := by
    have h := fun p => (isLocalDiffeomorphAt_unroll hg.newTube_isLocalDiffeomorph p).contMDiffAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hσb : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (unroll σ) p) := fun p => by
    have h : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (unroll σ) p) :=
      ((isLocalDiffeomorphAt_unroll hg.newTube_isLocalDiffeomorph
        p).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  refine ⟨inferInstance, hτ.preservesOrientation_tube, fun y => ψ y, fun _ => unroll σ,
    fun _ => 0, fun _ => 1, hemb, he,
    ⟨o₁.restrictOpens _, o₁.restrictOpens_preserves _, fun y => ?_⟩, fun _ => hσs, fun _ => ?_,
    ?_, fun _ => by simp, ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (o' := o₁) (g := ψ) ?_ ?_
      ((hat (hmem.1 y.2)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
    · exact (o₁.preservesAt_iff_other o₂ ψ y).2 (hg.orientation _ (hmem.1 y.2))
    · exact o₁.restrictOpens_preserves _ y
  · intro p
    show Manifold.Orientation.PreservesAt _ o₂ (unroll σ) p
    refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun q _ => (hσs.of_le (by simp)).contMDiffAt) (fun q _ => hσb q)
      (x₀ := ((0 : ℝ), (1 : ℂ))) (mem_univ _) ?_ (mem_univ p)
    obtain ⟨hG, hdet⟩ := contDiffAt_angleShift n
    have hG0 : angleShift n ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (1 : ℂ)) := by simp [angleShift]
    have hy : unroll τ (angleShift n ((0 : ℝ), (1 : ℂ))) ∉ K := by
      rw [hG0]; exact hτ.notMem one_ne_zero
    have hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt
        o₁ (unroll τ ∘ angleShift n) ((0 : ℝ), (1 : ℂ)) :=
      Manifold.Orientation.PreservesAt.comp (hτ.preservesOrientation_tube 0 _)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rw [hdet]; norm_num))
        (((hτ.tube.contMDiff_self 0) _).mdifferentiableAt (by simp))
        ((hG.contMDiffAt).mdifferentiableAt (by simp))
    have hψ := Manifold.Orientation.PreservesAt.comp (g := ψ) (f := unroll τ ∘ angleShift n)
      (x := ((0 : ℝ), (1 : ℂ))) ((o₁.preservesAt_iff_other o₂ ψ _).2 (hg.orientation _ hy)) hT
      ((hat hy).mdifferentiableAt (by simp))
      ((((hτ.tube.contMDiff_self 0) _).mdifferentiableAt (by simp)).comp ((0 : ℝ), (1 : ℂ))
        ((hG.contMDiffAt).mdifferentiableAt (by simp)))
    refine hψ.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), (1 : ℂ)).2 ≠ 0 from one_ne_zero)] with q hq
    rw [Function.comp_apply, Function.comp_apply, angleShift, Complex.imCLM_apply, Complex.log_im]
    exact (hg.gluing_unroll q.1 q.2 hq).symm
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range fun z : Circle => σ (z, 0)
    · obtain ⟨z, rfl⟩ := hx
      exact Or.inr (mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), 0),
        congrArg σ (Prod.ext (Circle.exp_arg z) rfl)⟩)
    · obtain ⟨y, hy, rfl⟩ := hg.image_compl.symm.subset hx
      exact Or.inl ⟨⟨y, hmem.2 hy⟩, rfl⟩
  · intro i y t u θ hy
    show ψ y = unroll σ (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
    rw [hy]
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
    show ψ (τ (Circle.exp ((n : ℝ) * θ + t), _)) = σ _
    rw [hg.gluing _ _ (Complex.exp_ne_zero _)]
    refine congrArg σ (Prod.ext ?_ rfl)
    have harg : Circle.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).arg = Circle.exp θ := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (Complex.exp_log (Complex.exp_ne_zero ((u : ℂ) + (θ : ℂ) * Complex.I)))
      refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
      rw [← Complex.log_im]
      simpa using congrArg Complex.im hk
    simp only [reciprocalTwist, harg]
    rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    push_cast
    ring

end IsReciprocalGluing

end Canon

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M 1} {T : Knot.Tube L} {m : ℤ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- Surgery depends on a tube through its parametrisations only. -/
theorem IsOrientedDehnSurgery.of_tube_eq {L' : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube L'}
    {p q : Fin 1 → ℤ} (h : IsOrientedDehnSurgery o T' p q oN) (hL : L' = L)
    (hT : ∀ i x, T' i x = T i x) : IsOrientedDehnSurgery o T p q oN := by
  subst hL
  obtain rfl : T' = T := by
    cases T; cases T'
    congr
    funext i x
    exact hT i x
  exact h

/-- A tube is the unrolling of its circle form. -/
theorem isOrientedDehnSurgery_of_reciprocalGluing {q : ℤ}
    {N' : Type*} [TopologicalSpace N'] [T2Space N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] {o' : Canon.ManifoldOrientation (𝓡 3) N'}
    {σ : Circle × ℂ → N'} {ψ : M → N'}
    (hg : Canon.IsReciprocalGluing o.toOther o' L.carrier q (T.circleTube 0) σ ψ) :
    IsOrientedDehnSurgery o T (fun _ => 1) (fun _ => q) (Manifold.Orientation.ofOther o') := by
  obtain ⟨hτ, -⟩ := hg.tube
  have h := hg.isOrientedDehnSurgery hτ
  have hu : ∀ i, Canon.unroll (T.circleTube 0) = T i := fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact T.circleTube_comp_exp 0
  exact h.of_tube_eq (Knot.Link.ext fun i t => (congrFun (hu i) (t, 0)).trans (T.core i t))
    fun i p => congrFun (hu i) p

end Manifold3

end
