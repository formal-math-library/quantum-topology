import Canon.Bridge.Proofs.CGP.State.Johnson.CylinderValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderTwistPair

/-!
# Axes round which a graph in space turns by a scalar

A copy of space meets a graph in its axis, along a strand on whose colour the twist is a scalar or
along an arc that ends at an eigenvector coupon. Full twists of the copy multiply the value with
loops away from it by powers of the scalar.

## Main definitions

* `Canon.SpaceRibbonGraph.IsEigenAxis`, `Canon.SpaceRibbonGraph.IsTurnAxis`

## Main results

* `Canon.SpaceRibbonGraph.IsTurnAxis.valueWithLoops_cylinderTwist`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- An arc runs along the axis of a copy of space, in either direction, the copy meets the graph
nowhere else, the arc ends at a coupon whose morphism is an eigenvector of the twist there with
eigenvalue `μ`, and some strand of the graph has a projective colour. -/
structure IsEigenAxis (T : SpaceRibbonGraph r) (φ : E3 → E3) (μ : ℂ) : Prop where
  isLocalDiffeomorphAt : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x
  injective : Injective φ
  isOrientationPreserving :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ
  mem_image_iff : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0
  ne_zero : μ ≠ 0
  hasProjectiveStrand : T.HasProjectiveStrand
  exists_edge : ∃ (i : Fin T.1.numEdges) (s : ℝ → ℝ), T.1.HasEigenEnd i μ ∧
    (StrictMono s ∨ StrictAnti s) ∧ Continuous s ∧
      ∀ z, s z ∈ Icc (0 : ℝ) 1 ∧ φ !₂[0, 0, z] = T.1.curve (.inr i) (s z)

/-- Full twists of the copy multiply values by powers of the scalar. -/
def IsTurnAxis (T : SpaceRibbonGraph r) (φ : E3 → E3) (c : ℂ) : Prop :=
  T.IsTwistAxis φ c ∨ T.IsEigenAxis φ c

namespace IsTurnAxis

variable {T : SpaceRibbonGraph r} {φ : E3 → E3} {c : ℂ} (h : T.IsTurnAxis φ c)
include h

theorem isLocalDiffeomorphAt (x : E3) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
  h.elim (·.isLocalDiffeomorphAt x) (·.isLocalDiffeomorphAt x)

theorem injective : Injective φ := h.elim (·.injective) (·.injective)

theorem mem_image_iff (x : E3) : φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0 :=
  h.elim (·.mem_image_iff x) (·.mem_image_iff x)

theorem ne_zero : c ≠ 0 := h.elim (·.ne_zero) (·.ne_zero)

/-- The twist round the axis fixes the graph. -/
theorem cylinderTwist_of_mem_image (n : ℤ) {x : E3} (hx : x ∈ T.1.image) :
    cylinderTwist φ n x = x := by
  by_cases hr : x ∈ φ '' twistCylinder
  · obtain ⟨p, -, rfl⟩ := hr
    obtain ⟨h0, h1⟩ := (h.mem_image_iff p).1 hx
    rw [cylinderTwist_apply h.injective, fullTwist_of_axis n h0 h1]
  · exact cylinderTwist_of_notMem h.injective n hr

/-- The graph misses the wall round the axis. -/
theorem disjoint_image_twistWall : Disjoint T.1.image (φ '' twistWall) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hmem
  obtain ⟨h0, h1⟩ := (h.mem_image_iff p).1 hmem
  simpa [h0, h1] using hp.1

end IsTurnAxis

/-- A graph with a projective strand keeps one when a map carries it. -/
private lemma HasProjectiveStrand.of_isCarriedBy {T T' : SpaceRibbonGraph r}
    (hT : T.HasProjectiveStrand) {t : E3 → E3}
    (hc : EmbeddedRibbonGraph.IsCarriedBy t T.1 T'.1) : T'.HasProjectiveStrand := by
  obtain ⟨eL, eE, -, hL, hE, -⟩ := hc
  obtain ⟨e, hP⟩ := hT
  rcases e with k | k
  · exact ⟨.inl (eL k), (congrArg Projective (hL k)).mpr hP⟩
  · exact ⟨.inr (eE k), (congrArg Projective (hE k)).mpr hP⟩

namespace IsEigenAxis

variable {T : SpaceRibbonGraph r} {φ : E3 → E3} {μ : ℂ}

/-- A graph carried at the same points by a map that fixes the points has the same axes. -/
theorem of_isCarriedBy (h : T.IsEigenAxis φ μ) {T' : SpaceRibbonGraph r} {t : E3 → E3}
    (hc : EmbeddedRibbonGraph.IsCarriedBy t T.1 T'.1) (ht : ∀ x ∈ T.1.image, t x = x) :
    T'.IsEigenAxis φ μ := by
  have him : T'.1.image = T.1.image := hc.image_eq.symm.trans ((image_congr ht).trans (image_id' _))
  refine ⟨h.isLocalDiffeomorphAt, h.injective, h.isOrientationPreserving,
    fun x ↦ him ▸ h.mem_image_iff x, h.ne_zero, h.hasProjectiveStrand.of_isCarriedBy hc, ?_⟩
  obtain ⟨i, s, he, hs, hsc, hsd⟩ := h.exists_edge
  obtain ⟨i', ρ, -, he', hcur⟩ := he.exists_of_isCarriedBy hc
  have hρ : StrictMono ρ.toFun := strictMono_of_deriv_pos ρ.deriv_pos
  refine ⟨i', ρ.toFun ∘ s, he', hs.imp hρ.comp hρ.comp_strictAnti, ρ.smooth.continuous.comp hsc,
    fun z ↦ ⟨ρ.mem_Icc (hsd z).1, ?_⟩⟩
  rw [(hsd z).2, comp_apply, ← hcur _ (hsd z).1,
    ht _ (.inl (mem_iUnion.2 ⟨.inr i, s z, (hsd z).1, rfl⟩))]

/-- An edge of a union keeps its eigenvector end. -/
private lemma hasEigenEnd_withLoops {i : Fin T.1.numEdges} (he : T.1.HasEigenEnd i μ)
    (L : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.image T.1.image) :
    (T.withLoops L c hd).1.HasEigenEnd (finSumFinEquiv (.inr i)) μ := by
  obtain ⟨b, k, p, hp, heig⟩ := he
  set U := (T.withLoops L c hd).1
  have hlab : U.label (finSumFinEquiv (.inr k)) = T.1.label k :=
    congrArg (Sum.elim (L.toRibbonGraph c).1.label T.1.label)
      (finSumFinEquiv.symm_apply_apply (.inr k))
  obtain ⟨⟨k', q⟩, hq⟩ := U.exists_endpoint_eq_inl (T.withLoops L c hd).2
    (finSumFinEquiv (.inr i), b)
  obtain ⟨-, -, hat', -⟩ := U.attached _ b k' q hq
  obtain ⟨-, -, hat, -⟩ := T.1.attached i b k p hp
  have hedge : U.edge (finSumFinEquiv (.inr i)) = T.1.edge i :=
    congrArg (Sum.elim (L.toRibbonGraph c).1.edge T.1.edge)
      (finSumFinEquiv.symm_apply_apply (.inr i))
  have hcoupon : U.coupon (finSumFinEquiv (.inr k)) = T.1.coupon k :=
    congrArg (Sum.elim (L.toRibbonGraph c).1.coupon T.1.coupon)
      (finSumFinEquiv.symm_apply_apply (.inr k))
  obtain ⟨rfl, e₂⟩ := Prod.ext_iff.1 (U.injOn_coupon (x₁ := (k', (U.label k').portPoint q))
    (x₂ := (finSumFinEquiv (.inr k), (T.1.label k).portPoint p))
    ((U.label k').portPoint_mem q) ((T.1.label k).portPoint_mem p) (by
      show U.coupon k' _ = U.coupon (finSumFinEquiv (.inr k)) _
      rw [← hat', hcoupon, hedge]
      exact hat))
  refine ⟨b, _, q, hq, ?_⟩
  have key : ∀ (a : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
      (p₁ : a.Port), a = T.1.label k → a.portPoint p₁ = (T.1.label k).portPoint p →
        SlicedTangle.IsEigenAt (F := _root_.id) (signedTwist true) (fun _ _ f => f) a μ p₁ := by
    rintro a p₁ rfl hp₁
    obtain rfl := CouponLabel.portPoint_injective (T.1.label k) hp₁
    exact heig
  exact key _ q hlab e₂

/-- With loops away from the copy added the axis is an axis. -/
theorem withLoops (h : T.IsEigenAxis φ μ) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image T.1.image)
    (hL : Disjoint L.image (range φ)) : (T.withLoops L c hd).IsEigenAxis φ μ := by
  refine ⟨h.isLocalDiffeomorphAt, h.injective, h.isOrientationPreserving, fun x ↦ ?_, h.ne_zero,
    ?_, ?_⟩
  · rw [show (T.withLoops L c hd).1.image = (L.toRibbonGraph c).1.image ∪ T.1.image from
      EmbeddedRibbonGraph.image_union _ _ (by rwa [FramedLink.image_toRibbonGraph]),
      FramedLink.image_toRibbonGraph, mem_union,
      or_iff_right (disjoint_right.1 hL ⟨x, rfl⟩), h.mem_image_iff]
  · obtain ⟨e, hP⟩ := h.hasProjectiveStrand
    rcases e with i | i
    · exact ⟨.inl (Fin.natAdd _ i), (congrArg Projective (Fin.append_right _ _ _)).mpr hP⟩
    · exact ⟨.inr (finSumFinEquiv (.inr i)), (congrArg Projective
        (congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply _))).mpr hP⟩
  · obtain ⟨i, s, he, hs, hsc, hsd⟩ := h.exists_edge
    refine ⟨_, s, hasEigenEnd_withLoops he L c hd, hs, hsc, fun z ↦
      ⟨(hsd z).1, (hsd z).2.trans ?_⟩⟩
    exact congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 ↦ (b (s z)).proj)
      (show (T.withLoops L c hd).1.band (.inr (finSumFinEquiv (.inr i))) = T.1.band (.inr i) from
        congrArg (Sum.elim (L.toRibbonGraph c).1.edge T.1.edge)
          (finSumFinEquiv.symm_apply_apply (.inr i))).symm

end IsEigenAxis

/-- The full twists commute with the half turn about the first axis. -/
private lemma fullTwist_flipAxis (k : ℤ) (p : E3) :
    fullTwist k (Skein.flipAxis p) = Skein.flipAxis (fullTwist k p) := by
  have hs : Real.smoothTransition ((-p 2 + 1) / 2) = 1 - Real.smoothTransition ((p 2 + 1) / 2) := by
    have h := Band.step_neg (p 2 / 2)
    simp only [Band.step] at h
    convert h using 3 <;> ring
  unfold fullTwist
  simp only [Skein.flipAxis_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_sq]
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · rw [if_pos h, if_pos h]
    have e : 2 * Real.pi * k * Real.smoothTransition ((-p 2 + 1) / 2) =
        (k : ℤ) * (2 * Real.pi) - 2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2) := by
      rw [hs]; ring
    ext i
    fin_cases i <;> simp [rotateVertical, e, Real.cos_int_mul_two_pi_sub,
      Real.sin_int_mul_two_pi_sub]
    ring
  · rw [if_neg h, if_neg h]

/-- The twist of a copy of space turned by half a turn about the first axis is that of the copy. -/
private lemma cylinderTwist_comp_flipAxis {φ : E3 → E3} (hi : Injective φ) (k : ℤ) :
    cylinderTwist (φ ∘ Skein.flipAxis) k = cylinderTwist φ k := by
  have hi' : Injective (φ ∘ Skein.flipAxis) := hi.comp Skein.flipAxis.injective
  funext x
  by_cases hx : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := Skein.flipAxis.surjective p
    rw [cylinderTwist_apply hi]
    refine (cylinderTwist_apply hi' k q).trans ?_
    rw [comp_apply, fullTwist_flipAxis]
  · rw [show cylinderTwist φ k x = x from extend_apply' _ _ _ hx]
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx ⟨_, hq⟩

/-- The full twists round an eigenvector axis multiply the value by that power of the
eigenvalue. -/
theorem IsEigenAxis.value_eq {T T' : SpaceRibbonGraph r} {φ : E3 → E3} {μ : ℂ}
    (h : T.IsEigenAxis φ μ) (n : ℤ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ n) T.1 T'.1) :
    T'.value = μ ^ n * T.value := by
  obtain ⟨i, s, he, hs | hs, hsc, hsd⟩ := h.exists_edge
  · exact value_cylinderTwist_eigen h.isLocalDiffeomorphAt h.injective n i he h.ne_zero
      h.hasProjectiveStrand h.isOrientationPreserving h.mem_image_iff ⟨s, hs, hsc, hsd⟩ hc
  · refine value_cylinderTwist_eigen (φ := φ ∘ Skein.flipAxis)
      (fun x ↦ (Skein.flipAxis.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3)
        (h.isLocalDiffeomorphAt _)) (h.injective.comp Skein.flipAxis.injective) n i he h.ne_zero
      h.hasProjectiveStrand (fun x ↦ ?_)
      (fun x ↦ (h.mem_image_iff _).trans (by simp [Skein.flipAxis_apply]))
      ⟨fun z ↦ s (-z), fun a b hab ↦ hs (neg_lt_neg hab), hsc.comp continuous_neg, fun z ↦
        ⟨(hsd (-z)).1, Eq.trans (congrArg φ (by
          ext j; fin_cases j <;> simp [Skein.flipAxis_apply])) (hsd (-z)).2⟩⟩
      (by rw [cylinderTwist_comp_flipAxis h.injective]; exact hc)
    refine PreservesOrientationAt.comp (h.isOrientationPreserving _) ?_
      ((h.isLocalDiffeomorphAt _).contMDiffAt.mdifferentiableAt (by simp))
      (Skein.flipAxis.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos, Skein.flipAxis.fderiv]
    refine zero_lt_one.trans_le (Eq.ge ?_)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.flipAxis_apply]

namespace IsTurnAxis

variable {T T' : SpaceRibbonGraph r} {φ : E3 → E3} {c : ℂ}

/-- A graph carried at the same points by a map that fixes the points has the same axes. -/
theorem of_isCarriedBy (h : T.IsTurnAxis φ c) {t : E3 → E3}
    (hc : EmbeddedRibbonGraph.IsCarriedBy t T.1 T'.1) (ht : ∀ x ∈ T.1.image, t x = x) :
    T'.IsTurnAxis φ c :=
  h.imp (·.of_isCarriedBy hc ht) (·.of_isCarriedBy hc ht)

/-- **A twist round a turn axis that misses the loops.** It multiplies the value with the loops by
that power of the scalar. -/
theorem valueWithLoops_cylinderTwist (n : ℤ) (h : T.IsTurnAxis φ c)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ n) T.1 T'.1)
    (L : FramedLink (𝓡 3) E3) (hL : Disjoint L.image (range φ))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    T'.valueWithLoops L Ω = c ^ n * T.valueWithLoops L Ω := by
  rcases h with h | h
  · exact SpaceRibbonGraph.valueWithLoops_cylinderTwist n h hc L hL Ω
  have him : T'.1.image = T.1.image := hc.image_eq.symm.trans
    ((image_congr fun x hx ↦ IsTurnAxis.cylinderTwist_of_mem_image (.inr h) n hx).trans
      (image_id' _))
  by_cases hd : Disjoint L.image T.1.image
  · have hd' : Disjoint L.image T'.1.image := him ▸ hd
    rw [valueWithLoops, valueWithLoops, dif_pos hd, dif_pos hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(h.withLoops L k hd hL).value_eq (T' := T'.withLoops L k hd') n ?_, mul_left_comm]
    refine EmbeddedRibbonGraph.IsCarriedBy.union ?_ hc
      (by rwa [FramedLink.image_toRibbonGraph]) (by rwa [FramedLink.image_toRibbonGraph])
    refine (EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (T := (L.toRibbonGraph k).1)
      (T' := (L.toRibbonGraph k).1) (f := _root_.id) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ congrFun tangentMap_id _)
      (fun _ _ _ ↦ congrFun tangentMap_id _) fun _ _ _ ↦ rfl).congr fun x hx ↦ ?_
    rw [FramedLink.image_toRibbonGraph] at hx
    exact cylinderTwist_eventuallyEq_id
      (continuous_iff_continuousAt.2 fun p ↦ (h.isLocalDiffeomorphAt p).contMDiffAt.continuousAt)
      h.injective n fun hm ↦ disjoint_left.1 hL hx (image_subset_range _ _ hm)
  · rw [valueWithLoops, valueWithLoops, dif_neg hd, dif_neg (him ▸ hd), mul_zero]

end IsTurnAxis

end Canon.SpaceRibbonGraph

end
