import Canon.CobordismLow.Framed.TwoBordism
import Canon.Other.Proofs.TQFT.Extended.TwoBordism

/-!
# The orientation of a framed surface

A framed surface is oriented by its framing: a tangent frame is positive if the matrix expressing
it in the framing has positive determinant. A diffeomorphism of framed surfaces up to isotopy
preserves this orientation.

## Main definitions

* `CobordismLow.detSign`: the sign of a nonzero real number, as a unit of `ℤ`.
* `CobordismLow.FramedSurface.orientation`: the signed surface given by the framing.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The sign of a nonzero real number as a unit of `ℤ`. -/
def detSign (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

/-- A positive number has sign one. -/
theorem detSign_of_pos {r : ℝ} (h : 0 < r) : detSign r = 1 := if_pos h

/-- A negative number has sign minus one. -/
theorem detSign_of_neg {r : ℝ} (h : r < 0) : detSign r = -1 := if_neg h.not_gt

/-- The sign of a product is the product of the signs. -/
theorem detSign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    detSign (r * s) = detSign r * detSign s := by
  rcases hr.lt_or_gt with hr | hr <;> rcases hs.lt_or_gt with hs | hs <;>
    simp [detSign_of_pos, detSign_of_neg, hr, hs, mul_pos_of_neg_of_neg, mul_neg_of_pos_of_neg,
      mul_neg_of_neg_of_pos]

/-- The sign of a real function which is continuous and nonzero at a point is constant near it. -/
theorem eventually_detSign_eq {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α} {x : α}
    (hf : ContinuousWithinAt f s x) (h : f x ≠ 0) :
    ∀ᶠ y in 𝓝[s] x, f y ≠ 0 ∧ detSign (f y) = detSign (f x) := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [hf.eventually (eventually_lt_nhds h)] with y hy
    exact ⟨hy.ne, by rw [detSign_of_neg h, detSign_of_neg hy]⟩
  · filter_upwards [hf.eventually (eventually_gt_nhds h)] with y hy
    exact ⟨hy.ne', by rw [detSign_of_pos h, detSign_of_pos hy]⟩

section Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}

/-- The same chart, read as a chart of the signed model. -/
def SubmanifoldChart.toSignedModel (c : SubmanifoldChart d S) : Canon.SubmanifoldChart d S :=
  { c with }

/-- A submanifold is a submanifold of the signed model. -/
theorem IsSubmanifold.toSignedModel (h : IsSubmanifold d S) : Canon.IsSubmanifold d S :=
  fun p hp ↦ (h p hp).elim fun c hc ↦ ⟨c.toSignedModel, hc⟩

end Submanifold

namespace FramedSurface

/-- The orientation of a framed surface: a tangent frame has the sign of the determinant of the
matrix expressing it in the framing. -/
def orientation (S : FramedSurface) : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace where
  carrier := S.carrier
  HasSign p v a := p ∈ S.carrier ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
    A.det ≠ 0 ∧ v = Canon.frameComb A (S.frame p) ∧ a = detSign A.det
  isSubmanifold := S.isSubmanifold.toSignedModel
  isTangentFrame := fun ⟨hp, A, hA, hv, _⟩ ↦ hv ▸
    ⟨hp, Canon.linearIndependent_frameComb (S.isTangentFrame _ hp).2.1 hA,
      fun _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ ((S.isTangentFrame _ hp).2.2 j)⟩
  existsUnique_hasSign {p v} hv := by
    obtain ⟨A, hA, he⟩ :=
      S.isSubmanifold.toSignedModel.exists_frameComb (S.isTangentFrame p hv.1) hv
    refine ⟨_, ⟨hv.1, A, hA, he, rfl⟩, ?_⟩
    rintro b ⟨-, B, -, hB, rfl⟩
    rw [Canon.frameComb_injective (S.isTangentFrame p hv.1).2.1 (hB.symm.trans he)]
  hasSign_of_det_pos {p v a C} h hC := by
    obtain ⟨hp, A, hA, rfl, rfl⟩ := h
    exact ⟨hp, C * A, by simp [Matrix.det_mul, hC.ne', hA], (Canon.frameComb_mul _ _ _).symm,
      by rw [Matrix.det_mul, detSign_mul hC.ne' hA, detSign_of_pos hC, one_mul]⟩
  hasSign_of_det_neg {p v a C} h hC := by
    obtain ⟨hp, A, hA, rfl, rfl⟩ := h
    exact ⟨hp, C * A, by simp [Matrix.det_mul, hC.ne, hA], (Canon.frameComb_mul _ _ _).symm,
      by rw [Matrix.det_mul, detSign_mul hC.ne hA, detSign_of_neg hC, neg_one_mul]⟩
  eventually_hasSign {p v a} h := by
    obtain ⟨hp, A, hA, rfl, rfl⟩ := h
    obtain ⟨c, hc⟩ := S.isSubmanifold.toSignedModel p hp
    let T := {x : SurfaceSpace × (Fin 2 → SurfaceSpace) |
      Canon.IsTangentFrame S.carrier x.1 x.2}
    let r : SurfaceSpace × (Fin 2 → SurfaceSpace) → ℝ := fun x ↦
      (c.coordMatrix x.1 x.2).det * ((c.coordMatrix x.1 (S.frame x.1)).det)⁻¹
    have key : ∀ {q : SurfaceSpace} {B : Matrix (Fin 2) (Fin 2) ℝ}, q ∈ S.carrier → q ∈ c.source →
        r (q, Canon.frameComb B (S.frame q)) = B.det := fun {q B} hq hqc ↦ by
      simp [r, c.coordMatrix_frameComb, Matrix.det_mul,
        c.det_coordMatrix_ne_zero ⟨hq, hqc⟩ (S.isTangentFrame q hq)]
    have hT : (p, Canon.frameComb A (S.frame p)) ∈ T :=
      ⟨hp, Canon.linearIndependent_frameComb (S.isTangentFrame p hp).2.1 hA,
        fun i ↦ show Canon.frameComb A (S.frame p) i ∈ Submodule.span ℝ _ from
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ((S.isTangentFrame p hp).2.2 j)⟩
    have hW : {x | x.1 ∈ c.source} ∈ 𝓝 (p, Canon.frameComb A (S.frame p)) :=
      continuous_fst.continuousAt.preimage_mem_nhds (c.isOpen_source.mem_nhds hc)
    have hcont : ContinuousOn r (T ∩ {x | x.1 ∈ c.source}) := by
      refine (c.continuousOn_det_coordMatrix.mono fun x hx ↦ ⟨hx.2, trivial⟩).mul
        (((c.continuousOn_det_coordMatrix.comp (f := fun x : SurfaceSpace × (Fin 2 → SurfaceSpace) ↦
          (x.1, S.frame x.1)) (continuousOn_fst.prodMk (S.contDiffOn_frame.continuousOn.comp
            continuousOn_fst fun x hx ↦ hx.1.1)) fun x hx ↦ ⟨hx.2, trivial⟩)).inv₀ fun x hx ↦
              c.det_coordMatrix_ne_zero ⟨hx.1.1, hx.2⟩ (S.isTangentFrame x.1 hx.1.1))
    have hev := eventually_detSign_eq (hcont _ ⟨hT, hc⟩) (by rw [key hp hc]; exact hA)
    rw [key hp hc] at hev
    change ∀ᶠ x in 𝓝[T] _, _
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hW)]
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxT
    obtain ⟨B, hB, he⟩ :=
      S.isSubmanifold.toSignedModel.exists_frameComb (S.isTangentFrame x.1 hxT.1.1) hxT.1
    refine ⟨hxT.1.1, B, hB, he, ?_⟩
    have : r x = B.det := by rw [← key (B := B) hxT.1.1 hxT.2, ← he]
    rw [← this, hx.2]

variable {S T : FramedSurface}

/-- The framing is a positive frame. -/
theorem hasSign_frame {p : SurfaceSpace} (hp : p ∈ S.carrier) :
    S.orientation.HasSign p (S.frame p) 1 :=
  ⟨hp, 1, by simp, (Canon.frameComb_one _).symm, by simp [detSign_of_pos]⟩

/-- Framed surfaces that agree on a set have orientations that agree there. -/
theorem AgreeOn.orientation {U : Set SurfaceSpace} (h : AgreeOn U S T) :
    Canon.SignedSubmanifold.AgreeOn U S.orientation T.orientation := fun q hq ↦
  ⟨(h q hq).1, fun v a ↦ by
    change (q ∈ S.carrier ∧ _) ↔ (q ∈ T.carrier ∧ _)
    rw [(h q hq).1, (h q hq).2]⟩

/-- A signed surface with the same points in an open set, in which the framing is positive, agrees
with the orientation there. -/
theorem agreeOn_orientation {M : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace}
    {U : Set SurfaceSpace} (hU : IsOpen U) (hmem : ∀ q ∈ U, q ∈ S.carrier ↔ q ∈ M.carrier)
    (hsign : ∀ q ∈ U, q ∈ S.carrier → M.HasSign q (S.frame q) 1) :
    Canon.SignedSubmanifold.AgreeOn U S.orientation M :=
  Canon.SignedSubmanifold.agreeOn_of_hasSign hU hmem fun q hq hqS ↦
    ⟨_, 1, hasSign_frame hqS, hsign q hq hqS⟩

/-- A signed surface with the same points, in which the framing is positive, is the orientation. -/
theorem orientation_eq {M : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace}
    (hmem : S.carrier = M.carrier) (hsign : ∀ q ∈ S.carrier, M.HasSign q (S.frame q) 1) :
    S.orientation = M :=
  Canon.SignedSubmanifold.eq_of_agreeOn_univ
    (agreeOn_orientation isOpen_univ (fun q _ ↦ by rw [hmem]) fun q _ ↦ hsign q)

/-- A framing joined to another through framings is positive for it. -/
theorem IsFramingIsotopy.hasSign {K : Set (ℝ × ℝ)} {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}
    (hH : T.IsFramingIsotopy K H) (h1 : ∀ p ∈ T.carrier, H 1 p = T.frame p) (τ : ℝ)
    {p : SurfaceSpace} (hp : p ∈ T.carrier) : T.orientation.HasSign p (H τ p) 1 := by
  obtain ⟨c, hc⟩ := T.isSubmanifold.toSignedModel p hp
  set r : ℝ → ℝ := fun σ ↦ (c.coordMatrix p (H σ p)).det
  have hne : ∀ σ, r σ ≠ 0 := fun σ ↦ c.det_coordMatrix_ne_zero ⟨hp, hc⟩ (hH.2.2.1 σ p hp)
  have hcont : Continuous r := continuousOn_univ.1
    (c.continuousOn_det_coordMatrix.comp
      (f := fun σ : ℝ ↦ (p, H σ p)) (continuousOn_const.prodMk
        (hH.1.comp (f := fun σ : ℝ ↦ (σ, p)) (continuousOn_id.prodMk continuousOn_const)
          fun σ _ ↦ ⟨trivial, hp⟩)) fun σ _ ↦ ⟨hc, trivial⟩)
  have hpos : 0 < r τ * r 1 := by
    by_contra hneg
    have h0 : (0 : ℝ) ∈ uIcc (r τ) (r 1) := by
      rcases (hne τ).lt_or_gt with a | a <;> rcases (hne 1).lt_or_gt with b | b
      · exact absurd (mul_pos_of_neg_of_neg a b) hneg
      · exact mem_uIcc.2 (Or.inl ⟨a.le, b.le⟩)
      · exact mem_uIcc.2 (Or.inr ⟨b.le, a.le⟩)
      · exact absurd (mul_pos a b) hneg
    obtain ⟨σ, -, hσ⟩ := intermediate_value_uIcc hcont.continuousOn h0
    exact hne σ hσ
  obtain ⟨A, hA, he⟩ :=
    T.isSubmanifold.toSignedModel.exists_frameComb (T.isTangentFrame p hp) (hH.2.2.1 τ p hp)
  refine ⟨hp, A, hA, he, (detSign_of_pos ?_).symm⟩
  simp only [r, h1 p hp, he, c.coordMatrix_frameComb, Matrix.det_mul, mul_assoc] at hpos
  exact pos_of_mul_pos_left hpos (mul_self_nonneg _)

/-- The two maps of a diffeomorphism up to isotopy preserve orientations. -/
theorem IsFramedDiffeo.isSignedMap {K : Set (ℝ × ℝ)} {f g : SurfaceSpace → SurfaceSpace}
    (h : IsFramedDiffeo K S T f g) :
    Canon.SignedSubmanifold.IsSignedMap f S.orientation T.orientation ∧
      Canon.SignedSubmanifold.IsSignedMap g T.orientation S.orientation := by
  obtain ⟨⟨hf, hg, hgf, hfg⟩, ⟨hfs, hgs⟩, -, H, hH, h0, h1⟩ := h
  have hpush : ∀ q ∈ T.carrier, T.orientation.HasSign q (S.pushFrame f g q) 1 := fun q hq ↦
    h0 q hq ▸ hH.hasSign h1 0 hq
  have hcomb : ∀ (L : SurfaceSpace →L[ℝ] SurfaceSpace) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (v : Fin 2 → SurfaceSpace), L ∘ Canon.frameComb A v = Canon.frameComb A (L ∘ v) :=
    fun L A v ↦ Canon.map_frameComb L.toLinearMap A v
  have hF : ∀ p v a, S.orientation.HasSign p v a →
      T.orientation.HasSign (f p) (fderivWithin ℝ f S.carrier p ∘ v) a := by
    rintro p v a ⟨hp, A, hA, rfl, rfl⟩
    rw [hcomb]
    have hfr := hpush (f p) (hf hp)
    have he : S.pushFrame f g (f p) = fderivWithin ℝ f S.carrier p ∘ S.frame p := by
      funext i
      simp [pushFrame, hgf hp]
    rw [he] at hfr
    obtain ⟨-, B, hB, hBe, hBs⟩ := hfr
    refine ⟨hf hp, A * B, by simp [Matrix.det_mul, hA, hB], ?_, ?_⟩
    · rw [Canon.frameComb_mul, ← hBe]
    · rw [Matrix.det_mul, detSign_mul hA hB, ← hBs, mul_one]
  refine ⟨⟨hf, hfs, hF⟩, hg, hgs, fun q v a hv ↦ ?_⟩
  have hp : g q ∈ S.carrier := hg hv.1
  have hdf : DifferentiableWithinAt ℝ f S.carrier (g q) :=
    (hfs _ hp).differentiableWithinAt (by simp)
  have hdg : DifferentiableWithinAt ℝ g T.carrier q :=
    (hgs _ hv.1).differentiableWithinAt (by simp)
  set w := fderivWithin ℝ g T.carrier q ∘ v
  have hvT := T.orientation.isTangentFrame hv
  have hback : fderivWithin ℝ f S.carrier (g q) ∘ w = v := by
    funext i
    simp only [w, Function.comp_apply]
    rw [← Canon.fderivWithin_comp_apply hdf hdg hg (hvT.2.2 i)]
    exact Canon.fderivWithin_apply_of_eventuallyEq_id
      (eventually_nhdsWithin_of_forall fun x hx ↦ hfg hx) (hfg hv.1) (hvT.2.2 i)
  have hw : Canon.IsTangentFrame S.carrier (g q) w :=
    ⟨hp, LinearIndependent.of_comp (fderivWithin ℝ f S.carrier (g q)).toLinearMap
      (show LinearIndependent ℝ (fderivWithin ℝ f S.carrier (g q) ∘ w) from hback ▸ hvT.2.1),
      fun i ↦ Canon.HasFDerivWithinAt.mapsTo_span_tangentConeAt hdg.hasFDerivWithinAt hg
        (hvT.2.2 i)⟩
  obtain ⟨b, hb, -⟩ := S.orientation.existsUnique_hasSign hw
  have hb' := hF _ _ _ hb
  rw [hback, hfg hv.1] at hb'
  rwa [Canon.SignedSubmanifold.hasSign_unique hv hb']

/-- Equivalent framed surfaces are diffeomorphic with orientation, relative to the outside of a
square of the plane. -/
theorem IsEquivalent.isDiffeomorphicRel (h : IsEquivalent S T) : ∃ R,
    Canon.SignedSubmanifold.IsDiffeomorphicRel (Canon.TwoBordism.exterior R) S.orientation
      T.orientation := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨hf, hg⟩ := hfg.isSignedMap
  obtain ⟨⟨-, -, hgf, hfg'⟩, -, ⟨hfix, hfix'⟩, -⟩ := hfg
  have hout : ∀ q ∈ Canon.TwoBordism.exterior R, heightTime q ∉ K := fun q hq hqK ↦ by
    have := hR hqK
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs] at this
    exact hq.elim this.1.not_gt this.2.not_gt
  exact ⟨R, f, g, hf, hg, hgf, hfg', fun q hq ↦ hfix q hq.1 (hout q hq.2),
    fun q hq ↦ hfix' q hq.1 (hout q hq.2)⟩

end FramedSurface

end CobordismLow
