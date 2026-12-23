/-
The standard handlebody as a bordism from the empty surface to the standard surface.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningRange

/-!
# The standard surface bounds the standard handlebody

The standard smooth handlebody of genus `g` is the sublevel set `G ≤ 0` of the polynomial `G`
whose zero set is the standard surface.  The push `(s, x) ↦ x + δ arctan (-s) • ∇ G x` is a
bicollar of that surface, and `G` has the sign of `-s` on it: on each normal segment `G` has no
zero off `s = 0`, and its derivative at `s = 0` is negative.  So the handlebody is a bordism from
the empty surface to the standard surface, for one of its two orientations.

## Main results

* `BordismPresentation.SignatureLayer.defect_push_le_zero_iff`: the sign on the bicollar.
* `BordismPresentation.SignatureLayer.exists_standardHandlebody`: the bordism.
-/

open scoped Manifold ContDiff Gradient Topology
open Set Function Filter

noncomputable section

namespace BordismPresentation.SignatureLayer

open Surface.StandardModel (defect)
open QuantumRep (standardThickening)

/-- The push of the standard surface of genus `g` into three-space, the first coordinate
pointing into the handlebody. -/
def push (g : ℕ) (δ : ℝ) (p : ℝ × Surface.standard g) : EuclideanSpace ℝ (Fin 3) :=
  standardThickening g δ (p.2, -p.1)

/-- At coordinate `0` the push is the inclusion of the surface. -/
theorem push_zero (g : ℕ) (δ : ℝ) (x : Surface.standard g) : push g δ (0, x) = x := by
  simp [push]

/-- The change of coordinates `(s, x) ↦ (x, -s)`. -/
def swapNeg (g : ℕ) :
    (ℝ × Surface.standard g) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (Surface.standard g × ℝ) where
  toFun p := (p.2, -p.1)
  invFun q := (-q.2, q.1)
  left_inv p := by simp
  right_inv q := by simp
  contMDiff_toFun := contMDiff_snd.prodMk (contDiff_neg.contMDiff.comp contMDiff_fst)
  contMDiff_invFun := (contDiff_neg.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst

variable {g : ℕ} {δ : ℝ}

/-- The push is smooth. -/
theorem contMDiff_push : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (push g δ) :=
  (QuantumRep.contMDiff_standardThickening g δ).comp (swapNeg g).contMDiff

/-- If the thickening has bijective differentials, so has the push. -/
theorem bijective_mfderiv_push
    (h : ∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q))
    (p : ℝ × Surface.standard g) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) (push g δ) p) := by
  rw [show push g δ = standardThickening g δ ∘ swapNeg g from rfl,
    mfderiv_comp p ((QuantumRep.contMDiff_standardThickening g δ).mdifferentiableAt (by simp))
      ((swapNeg g).mdifferentiable (by simp) p)]
  exact (h _).comp ((swapNeg g).isLocalDiffeomorph p |>.bijective_mfderiv (by simp))

/-- **The sign of the defining function on the push**: the points of positive coordinate lie in
the handlebody, those of negative coordinate outside. -/
theorem defect_push_le_zero_iff (hδ : 0 < δ) (hinj : Injective (standardThickening g δ))
    (p : ℝ × Surface.standard g) : defect g (push g δ p) ≤ 0 ↔ 0 ≤ p.1 := by
  obtain ⟨s, x⟩ := p
  set φ : ℝ → ℝ := fun u => defect g (push g δ (u, x)) with hφ
  have hφc : Continuous φ :=
    (Surface.contDiff_defect g).continuous.comp
      (contMDiff_push.continuous.comp (continuous_id.prodMk continuous_const))
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, push_zero]
    exact (Surface.isRegularLevelSet_standard g).mem_iff _ |>.1 x.2
  have hne : ∀ u, u ≠ 0 → φ u ≠ 0 := by
    intro u hu h
    have hz : push g δ (u, x) ∈ Surface.standard g :=
      (Surface.isRegularLevelSet_standard g).mem_iff _ |>.2 h
    have h2 := hinj (a₁ := (x, -u)) (a₂ := (⟨_, hz⟩, 0))
      (by rw [QuantumRep.standardThickening_apply_zero]; rfl)
    exact hu (by simpa using congrArg Prod.snd h2)
  -- the derivative at coordinate zero is negative
  set v : EuclideanSpace ℝ (Fin 3) := ∇ (defect g) (x : EuclideanSpace ℝ (Fin 3)) with hv
  have hline : HasDerivAt (fun u : ℝ => push g δ (u, x)) (-δ • v) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => δ * Real.arctan (-u)) (-δ) 0 := by
      simpa using ((hasDerivAt_neg (0 : ℝ)).arctan.const_mul δ)
    exact (h1.smul_const v).const_add (x : EuclideanSpace ℝ (Fin 3))
  have hd : HasDerivAt φ (-δ * ‖v‖ ^ 2) 0 := by
    have h1 : HasFDerivAt (defect g) (fderiv ℝ (defect g) x) (push g δ (0, x)) := by
      rw [push_zero]
      exact ((Surface.contDiff_defect g).differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hline
    rw [map_smul, ← Manifold.inner_gradient_left (defect g) (x : EuclideanSpace ℝ (Fin 3)) v,
      ← hv, real_inner_self_eq_norm_sq] at h2
    exact h2
  have hvne : v ≠ 0 := by
    intro h
    refine (Surface.isRegularLevelSet_standard g).fderiv_ne_zero x x.2 ?_
    ext w
    rw [← Manifold.inner_gradient_left (defect g) (x : EuclideanSpace ℝ (Fin 3)) w, ← hv, h,
      inner_zero_left]
    rfl
  have hneg : -δ * ‖v‖ ^ 2 < 0 := by
    have h1 : 0 < ‖v‖ := norm_pos_iff.2 hvne
    nlinarith [mul_pos hδ (mul_pos h1 h1)]
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), φ u / u < 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const hneg] with u hu
    rwa [slope_def_field, hφ0, sub_zero, sub_zero] at hu
  have hpos : ∀ u, 0 < u → φ u < 0 := by
    intro u hu
    obtain ⟨w, hw, hw0⟩ :=
      ((hev.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')).and
        self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    have hwneg : φ w < 0 := by
      by_contra hc
      exact (not_le.2 hw) (div_nonneg (not_lt.1 hc) (le_of_lt hw0))
    rcases lt_or_gt_of_ne (hne u hu.ne') with h | h
    · exact h
    · obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioi.intermediate_value₂ (a := w) (b := u) hw0 hu
        hφc.continuousOn continuousOn_const hwneg.le h.le
      exact absurd ht0 (hne t (ne_of_gt ht))
  have hnegs : ∀ u, u < 0 → 0 < φ u := by
    intro u hu
    obtain ⟨w, hw, hw0⟩ :=
      ((hev.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne)).and
        self_mem_nhdsWithin).exists (f := 𝓝[<] (0 : ℝ))
    have hwpos : 0 < φ w := by
      by_contra hc
      exact (not_le.2 hw) (div_nonneg_of_nonpos (not_lt.1 hc) (le_of_lt hw0))
    rcases lt_or_gt_of_ne (hne u hu.ne) with h | h
    · obtain ⟨t, ht, ht0⟩ := isPreconnected_Iio.intermediate_value₂ (a := u) (b := w) hu hw0
        hφc.continuousOn continuousOn_const h.le hwpos.le
      exact absurd ht0 (hne t (ne_of_lt ht))
    · exact h
  show φ s ≤ 0 ↔ 0 ≤ s
  rcases lt_trichotomy s 0 with h | h | h
  · exact iff_of_false (not_le.2 (hnegs s h)) (not_le.2 h)
  · subst h
    exact iff_of_true hφ0.le le_rfl
  · exact iff_of_true (hpos s h).le h.le

/-- **The standard surface bounds the standard handlebody**: for some orientation of the standard
surface of genus `g` there is a connected bordism from the empty surface to it. -/
theorem exists_standardHandlebody (g : ℕ) :
    ∃ o : Manifold.Orientation (𝓡 2) (Surface.standard g),
      haveI : CompactSpace (Surface.standard g) :=
        isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
      ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
          { carrier := Surface.standard g, orientation := o },
        ConnectedSpace W.carrier := by
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  obtain ⟨δ, hδ, hinj, hbij⟩ := QuantumRep.exists_pos_standardThickening g
  -- the orientation for which the push reverses the orientation of space
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 2) (Surface.standard g),
      (Manifold.lineOrientation.prod o).Preserves (-(Manifold.Orientation.euclidean 3))
        (push g δ) := by
    rcases QuantumRep.preserves_or_preserves_neg
      (Manifold.lineOrientation.prod (Surface.standardOrientation g))
      contMDiff_push (bijective_mfderiv_push hbij) with h | h
    · refine ⟨-Surface.standardOrientation g, fun p => ?_⟩
      rw [Manifold.Orientation.prod_neg]
      exact (h p).neg
    · exact ⟨_, h⟩
  refine ⟨o, ?_⟩
  set X := Manifold.OverHalfSpace 3 (EuclideanSpace ℝ (Fin 3))
  set e : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ X :=
    Manifold.OverHalfSpace.diffeomorph 3 (EuclideanSpace ℝ (Fin 3)) ∞ with he
  set oX : Manifold.Orientation (𝓡∂ 3) X :=
    Manifold.OverHalfSpace.orientation 3 (Manifold.Orientation.euclidean 3) with hoX
  let L : BordismB.ClosedOrientedManifold 2 := { carrier := Surface.standard g, orientation := o }
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 2).carrier → X := fun q => isEmptyElim q.2
  let β₂ : ℝ × L.carrier → X := fun q => e (push g δ q)
  have hβd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β₂ p := fun p =>
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' p)
      (Eventually.of_forall fun y => contMDiff_push y) (bijective_mfderiv_push hbij p)).comp _ _
      (e.isLocalDiffeomorph _)
  have hβi : Injective β₂ := e.injective.comp fun p q h =>
    (swapNeg g).injective (hinj h)
  have hβo : ∀ p, (Manifold.lineOrientation.prod o).PreservesAt (-oX) β₂ p := fun p =>
    Manifold.Orientation.PreservesAt.comp (g := e) (f := push g δ)
      (Manifold.ModelChange.preserves_equiv _ _ _ _).neg (ho p)
      (e.mdifferentiable (by simp) _) (contMDiff_push.mdifferentiableAt (by simp))
  have key := @BordismB.exists_of_bicollars 2 X _ inferInstance inferInstance _ oX
    (BordismB.ClosedOrientedManifold.empty 2) L β₁ β₂ (e '' Manifold3.smoothHandlebody g) 1
  obtain ⟨W, j, hj, hjinj, hrange, -⟩ := key one_pos
    ((Manifold3.isCompact_smoothHandlebody g).image e.continuous)
    (fun x _ => BoundarylessManifold.isInteriorPoint' x)
    (fun p => isEmptyElim p.2) (fun p _ => hβd p)
    (fun p => isEmptyElim p.2) hβi.injOn
    (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
    (fun p => isEmptyElim p.2)
    (fun p _ => Manifold.Orientation.PreservesAt.halfCollar
      (hβo (Manifold.halfLineCoord p.1, p.2)) ((hβd _).contMDiffAt.mdifferentiableAt (by simp)))
    (fun p => isEmptyElim p.2)
    (fun p _ => by
      refine e.injective.mem_set_image.trans ?_
      rw [Manifold3.smoothHandlebody_eq]
      exact defect_push_le_zero_iff hδ hinj p)
    (fun y hy => by
      have h1 : y ∈ e '' frontier (Manifold3.smoothHandlebody g) := by
        have h2 := e.toHomeomorph.image_frontier (Manifold3.smoothHandlebody g)
        exact (h2.symm ▸ hy :)
      obtain ⟨z, hz, rfl⟩ := h1
      rw [Manifold3.smoothHandlebody_eq] at hz
      have hz0 : defect g z = 0 :=
        frontier_le_subset_eq (Surface.contDiff_defect g).continuous continuous_const hz
      have hzS : z ∈ Surface.standard g :=
        (Surface.isRegularLevelSet_standard g).mem_iff _ |>.2 hz0
      exact Or.inr ⟨(0, ⟨z, hzS⟩), rfl, congrArg e (push_zero g δ ⟨z, hzS⟩)⟩)
  refine ⟨W, ?_⟩
  have hemb : Topology.IsEmbedding j := (hj.continuous.isClosedEmbedding hjinj).isEmbedding
  have h1 : IsConnected (j '' univ) := by
    rw [image_univ, hrange]
    exact ((Manifold3.isPathConnected_smoothHandlebody g).isConnected).image _
      e.continuous.continuousOn
  exact connectedSpace_iff_univ.2
    ⟨h1.nonempty.of_image, hemb.isInducing.isPreconnected_image.1 h1.isPreconnected⟩

end BordismPresentation.SignatureLayer
