/-
The cylinder over the circle glued into the torus.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Circle
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.CutAlong

/-!
# The torus cut along a circle

The cylinder `[0, 1] × S¹`, with both ends read as outgoing, is glued into the torus by
`(t, x) ↦ (exp (2 π i t), x)`. This map preserves orientation and exhibits the cylinder as the
torus cut along the circle `{1} × S¹`, whose copies are the two ends.

## Main results

* `BordismB.CylinderTorus.preserves_glue`, `BordismB.CylinderTorus.isCutAlong_glue`
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB.CylinderTorus

/-- The cylinder over the circle as a bordism from the empty manifold to its two ends. -/
abbrev cylinderBend : BordismB (ClosedOrientedManifold.empty 1) (circle.sum circle.reverse) :=
  (cylinder circle).bendIn

/-- The segment wound once around the circle. -/
def wind (t : Icc (0 : ℝ) 1) : Circle := Circle.exp (2 * Real.pi * t)

/-- The cylinder as the product of the segment and the circle. -/
abbrev coordinates : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod (𝓡 1)⟯
    (Icc (0 : ℝ) 1 × Circle) :=
  cylinderDiffeomorph circle

/-- The gluing map of the cylinder onto the torus. -/
def glue (q : (cylinder circle).carrier) : Circle × Circle :=
  Prod.map wind (id : Circle → Circle) (coordinates q)

/-- The circle along which the torus is cut. -/
def embedding (x : Circle) : Circle × Circle := (1, x)

/-- The winding map is smooth. -/
theorem contMDiff_wind : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ wind :=
  contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_subtypeVal_Icc (n := ∞)))

/-- The gluing map is smooth. -/
theorem contMDiff_glue : ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) ∞ glue :=
  (contMDiff_wind.prodMap contMDiff_id).comp coordinates.contMDiff

/-- The winding map has bijective differentials, at the end points too. -/
theorem bijective_mfderiv_wind (t : Icc (0 : ℝ) 1) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡 1) wind t) := by
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := ∞) t).mdifferentiableAt (by simp)
  have hd : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) := by
    have hp : Bijective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      refine ⟨fun u v h => PiLp.ext fun i => ?_, fun r => ⟨EuclideanSpace.single 0 r, by simp⟩⟩
      rw [Subsingleton.elim i 0]
      exact h
    by_cases ht : (t : ℝ) < 1
    · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 ht).mfderiv]
      exact hp
    · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 ht)).mfderiv]
      exact neg_involutive.bijective.comp hp
  have he : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne'
  rw [show wind = (fun s : ℝ => Circle.exp (2 * Real.pi * s)) ∘ Subtype.val from rfl,
    mfderiv_comp _ ((he.contMDiff _).mdifferentiableAt (by simp)) hv]
  exact (((he _).mfderivToContinuousLinearEquiv (by simp)).bijective).comp hd

/-- The gluing map has bijective differentials. -/
theorem bijective_mfderiv_glue (q : (cylinder circle).carrier) :
    Bijective (mfderiv (𝓡∂ 2) ((𝓡 1).prod (𝓡 1)) glue q) := by
  have hf : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.map wind (id : Circle → Circle)) (coordinates q) :=
    ((contMDiff_wind.prodMap contMDiff_id) _).mdifferentiableAt (by simp)
  have hp : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.map wind (id : Circle → Circle)) (coordinates q)) := by
    rw [mfderiv_prodMap ((contMDiff_wind _).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact (bijective_mfderiv_wind _).prodMap bijective_id
  rw [show glue = Prod.map wind (id : Circle → Circle) ∘ coordinates from rfl,
    mfderiv_comp q hf ((coordinates.contMDiff q).mdifferentiableAt (by simp))]
  exact hp.comp (coordinates.mfderivToContinuousLinearEquiv (by simp) q).bijective

/-- The winding map preserves orientation. -/
theorem preserves_wind :
    (Manifold.Orientation.icc 0 1).Preserves Surface.circleOrientation wind := by
  intro t
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  have h1 : (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t := by
    by_cases ht : (t : ℝ) < 1
    · exact Manifold.Orientation.preservesAt_subtypeVal_icc ht
    · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
          (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
            ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
        simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
      refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
      refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn hn'
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
      · rw [Manifold.Orientation.neg_toFun]
        exact (congrArg Neg.neg (if_neg ht)).trans (_root_.neg_neg Manifold.Orientation.line)
      · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 ht)).mfderiv]
        exact hdet.symm ▸ neg_one_lt_zero
  have h2 : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun s : ℝ => 2 * Real.pi * s) (t : ℝ) :=
    Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (by
      rw [deriv_const_mul_field, deriv_id'', mul_one]; exact Real.two_pi_pos)
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) (t : ℝ) :=
    ((contDiff_const.mul contDiff_id).contMDiff (n := ∞) _).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := ∞) t).mdifferentiableAt (by simp)
  exact ((Surface.preserves_circleExp _).comp h2 (Manifold.mdifferentiableAt_circleExp _) hm).comp h1
    ((Manifold.mdifferentiableAt_circleExp _).comp _ hm) hv

/-- The gluing map preserves orientation. -/
theorem preserves_glue :
    cylinderBend.orientation.Preserves
      (Surface.circleOrientation.prod Surface.circleOrientation) glue := by
  have h : ((Manifold.Orientation.icc 0 1).prod circle.orientation).Preserves
      (Surface.circleOrientation.prod Surface.circleOrientation)
      (Prod.map wind (id : Circle → Circle)) :=
    preserves_wind.prodMap (fun _ => circle.orientation.preservesAt_id _)
      (contMDiff_wind.mdifferentiable (by simp)) mdifferentiable_id
  exact (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
    ((contMDiff_wind.prodMap contMDiff_id).mdifferentiable (by simp))).2 h

/-- The two copies of the circle. -/
theorem cylinder_ends (x : Circle) :
    coordinates (cylinderBend.outEnd (Sum.inl x)) = (1, x) ∧
      coordinates (cylinderBend.outEnd (Sum.inr x)) = (0, x) := by
  constructor
  · change cylinderOutCollar Circle (Manifold.halfLineMk 0, x) = _
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [cylinderOutCollar, collarProfile, Manifold.halfLineMk, Manifold.halfLineCoord]
  · change cylinderInCollar Circle (Manifold.halfLineMk 0, x) = _
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [cylinderInCollar, collarProfile, Manifold.halfLineMk, Manifold.halfLineCoord]

/-- Two parameters have one image only at the end points. -/
theorem wind_eq_wind_iff (a b : Icc (0 : ℝ) 1) :
    wind a = wind b ↔ a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hab : (a : ℝ) = b + m := by nlinarith [Real.pi_pos]
    have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
    have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have h2 : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl <;> push_cast at hab
    · exact Or.inr (Or.inl ⟨Subtype.ext (by show (a : ℝ) = 0; linarith),
        Subtype.ext (by show (b : ℝ) = 1; linarith)⟩)
    · exact Or.inl (Subtype.ext (by linarith))
    · exact Or.inr (Or.inr ⟨Subtype.ext (by show (a : ℝ) = 1; linarith),
        Subtype.ext (by show (b : ℝ) = 0; linarith)⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [wind]

/-- The cylinder is the torus cut along `{1} × S¹`, with the two ends as copies. -/
theorem isCutAlong_glue :
    Manifold.IsCutAlong ((𝓡 1).prod (𝓡 1)) (𝓡∂ 2) (𝓡 1) embedding glue
      (cylinderBend.outEnd ∘ Sum.inl) (cylinderBend.outEnd ∘ Sum.inr) := by
  have hS : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ cylinderBend.outEnd := cylinderBend.contMDiff_outEnd
  have hc1 : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (cylinderBend.outEnd ∘ Sum.inl) := hS.comp ContMDiff.inl
  have hc2 : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (cylinderBend.outEnd ∘ Sum.inr) := hS.comp ContMDiff.inr
  have hemb : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ embedding :=
    contMDiff_const.prodMk contMDiff_id
  have h0 : ∀ x, glue (cylinderBend.outEnd (Sum.inl x)) = embedding x ∧
      glue (cylinderBend.outEnd (Sum.inr x)) = embedding x := fun x => by
    refine ⟨?_, ?_⟩
    · exact (congrArg (Prod.map wind id) (cylinder_ends x).1).trans
        (Prod.ext (by simp [wind, embedding]) rfl)
    · exact (congrArg (Prod.map wind id) (cylinder_ends x).2).trans
        (Prod.ext (by simp [wind, embedding]) rfl)
  have hinj : ∀ (p : Circle → cylinderBend.carrier), ContMDiff (𝓡 1) (𝓡∂ 2) ∞ p →
      glue ∘ p = embedding → ∀ x, Injective (mfderiv (𝓡 1) (𝓡∂ 2) p x) := by
    intro p hp he x
    have h := mfderiv_comp x ((contMDiff_glue _).mdifferentiableAt (by simp))
      ((hp x).mdifferentiableAt (by simp))
    rw [he] at h
    have hi : Injective (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) embedding x) := by
      rw [show embedding = fun y : Circle => ((1 : Circle), y) from rfl, mfderiv_prod_right]
      exact fun u v h => congrArg Prod.snd h
    rw [h] at hi
    exact Injective.of_comp hi
  refine ⟨by simp, ⟨hemb, ?_, fun x => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩,
    ⟨hc1, ?_, hinj _ hc1 (funext fun x => (h0 x).1)⟩,
    ⟨hc2, ?_, hinj _ hc2 (funext fun x => (h0 x).2)⟩, ?_,
    ⟨contMDiff_glue, contMDiff_glue.continuous.isProperMap, ?_, bijective_mfderiv_glue⟩,
    ⟨funext fun x => (h0 x).1, funext fun x => (h0 x).2, ?_, ?_⟩, ?_⟩
  · exact (hemb.continuous.isClosedEmbedding fun a b h => congrArg Prod.snd h).isEmbedding
  · rw [show embedding = fun y : Circle => ((1 : Circle), y) from rfl, mfderiv_prod_right]
    exact fun u v h => congrArg Prod.snd h
  · exact (hc1.continuous.isClosedEmbedding fun a b h => congrArg Prod.snd
      (((cylinder_ends a).1.symm.trans (congrArg coordinates h)).trans
        (cylinder_ends b).1)).isEmbedding
  · exact (hc2.continuous.isClosedEmbedding fun a b h => congrArg Prod.snd
      (((cylinder_ends a).2.symm.trans (congrArg coordinates h)).trans
        (cylinder_ends b).2)).isEmbedding
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h := congrArg Prod.fst (((cylinder_ends b).2.symm.trans
      (congrArg coordinates hb)).trans (cylinder_ends a).1)
    simp at h
  · rintro ⟨z, x⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨coordinates.symm (⟨Int.fract (θ / (2 * Real.pi)),
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, x), ?_⟩
    simp only [glue, Diffeomorph.apply_symm_apply, Prod.map, wind, id_eq]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩) rfl
    simp only [Int.fract, Int.cast_neg]
    field_simp
    ring
  · ext q
    constructor
    · rintro ⟨x, hx⟩
      have h1 : wind (coordinates q).1 = wind 0 :=
        (congrArg Prod.fst hx).symm.trans (by simp [embedding, wind])
      have h2 : (coordinates q).2 = x := (congrArg Prod.snd hx).symm
      rcases (wind_eq_wind_iff _ _).1 h1 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inr ⟨x, coordinates.injective
          ((cylinder_ends x).2.trans (Prod.ext h.symm h2.symm))⟩
      · exact Or.inr ⟨x, coordinates.injective
          ((cylinder_ends x).2.trans (Prod.ext h.symm h2.symm))⟩
      · exact Or.inl ⟨x, coordinates.injective
          ((cylinder_ends x).1.trans (Prod.ext h.symm h2.symm))⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨x, (h0 x).1.symm⟩
      · exact ⟨x, (h0 x).2.symm⟩
  · intro p hp q hq h
    refine coordinates.injective (Prod.ext ?_ (congrArg Prod.snd h :))
    rcases (wind_eq_wind_iff _ _).1 (congrArg Prod.fst h) with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    all_goals
      refine absurd ⟨(coordinates p).2, ?_⟩ hp
      exact Prod.ext ((by simp [wind] : (1 : Circle) = wind _).trans (congrArg wind e).symm) rfl
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := (𝓡 1).prod (𝓡 1)), preimage_empty,
      empty_union]
    refine cylinderBend.boundary_eq.trans ?_
    ext q
    constructor
    · rintro (⟨p, -, -⟩ | ⟨⟨s, y | y⟩, hs, rfl⟩)
      · exact isEmptyElim p.2
      · refine Or.inl ⟨y, ?_⟩
        show cylinderBend.outEnd (Sum.inl y) = _
        exact congrArg cylinderBend.outCollar (Manifold.eq_halfLineMk_zero_prod hs).symm
      · refine Or.inr ⟨y, ?_⟩
        show cylinderBend.outEnd (Sum.inr y) = _
        exact congrArg cylinderBend.outCollar (Manifold.eq_halfLineMk_zero_prod hs).symm
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inr ⟨(Manifold.halfLineMk 0, Sum.inl y), by simp [Manifold.halfLineMk], rfl⟩
      · exact Or.inr ⟨(Manifold.halfLineMk 0, Sum.inr y), by simp [Manifold.halfLineMk], rfl⟩

end BordismB.CylinderTorus
