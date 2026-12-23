/-
The skein module of the figure-eight plat is spanned by three elements over the meridian.
-/
import Canon.Bridge.Proofs.FigureEightSkein.LowerHandlebody
import Canon.Bridge.Proofs.FigureEightSkein.SlopeSpan
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SkeinFinite
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.WordCurve

/-!
# Three generators for the skein module of the figure-eight plat

The relation of the upper handlebody between the curves of slopes `0`, `1` and `∞` on the empty
skein, transported to the lower handlebody of the plat of the twist word `[0, 2, 1, 1]`, relates
curves of heights `3` and `2`. So the first three powers of the loop around `(1, -1)` and `(1, 1)`
on the empty skein span the skein module of the complement over the polynomials in the meridian.

## Main results

* `Canon.PlatModel.exists_span_three_figureEightPlat`
-/

noncomputable section

open Set Function Module MulOpposite
open scoped Manifold ContDiff
open Canon.Skein (thickeningOrientation flipMap contMDiff_flipMap flipMap_injective
  isOrientationReversing_flipMap SlopeTriangle Reaches)
open Canon.Skein.FourPuncturedSphere (holeLoop pairLoop baseTriangle diagonalLoop markedPlane
  bandTwist wordMap twistHom twistMap centre shearForm)
open Canon.Skein.Closure (sn cn)

namespace Canon

/-- A relation of an element of an algebra with two others and a product, read off an action of
the opposite algebra. -/
theorem apply_op_relation {R 𝒜 S M : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜] [AddCommGroup S]
    [Module R S] [AddCommGroup M] [Module R M] (act : 𝒜ᵐᵒᵖ →ₐ[R] Module.End R S) (π : S →ₗ[R] M)
    {u w p q : 𝒜} {a b : R} {v : S}
    (h : π (act (op (u - a • w - b • (p * q))) v) = 0) :
    π (act (op u) v) = a • π (act (op w) v) + b • π (act (op q) (act (op p) v)) := by
  simp only [op_sub, op_smul, op_mul, map_sub, map_smul, map_mul, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply] at h
  exact sub_eq_zero.1 (by rwa [← sub_sub])

/-- A difference with a combination that has the same image has image zero. -/
theorem map_sub_smul_eq_zero {R S M : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup M] [Module R M] (π : S →ₗ[R] M) {x y m : S} {m' : M} {a b : R}
    (hm : π m = m') (h : π x = a • π y + b • m') : π (x - (a • y + b • m)) = 0 := by
  rw [map_sub, map_add, map_smul, map_smul, hm, h, sub_self]

end Canon

namespace Canon.PlatModel

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A curve of the marked half plane is a curve of the four-punctured plane. -/
theorem exists_markedCurve (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) :
    ∃ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane,
      ∀ t, (δ t : ℝ × ℝ) = (γ t : ℝ × ℝ) := by
  have hd := isPlaneLoop_coe γ
  refine ⟨(⟨hd.smooth, fun t => markedPlane_le (hd.mem t), hd.periodic, hd.injective,
    hd.immersion⟩ : IsPlaneLoop fourPuncturedPlane fun t => (γ t : ℝ × ℝ)).curve, fun t => ?_⟩
  rfl

variable (Φ : SkeinAlgebra planarOrientation R A⁻¹ →ₗ[R] SkeinAlgebra planarOrientation R A)
  (hΦ : ∀ L, Φ (SkeinAlgebra.mk planarOrientation R A⁻¹ L) =
    SkeinAlgebra.mk planarOrientation R A (L.map contMDiff_flipMap flipMap_injective
      (isOrientationReversing_flipMap planarOrientation).injective_mfderiv))
include hΦ

/-- The turned skein of a curve of the marked half plane is the skein of that curve. -/
theorem turned_inclusionHom_skein (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) :
    Φ (inclusionHom R A⁻¹ (γ.skein _ R A⁻¹)) = inclusionHom R A (γ.skein _ R A) := by
  refine (exists_markedCurve γ).elim fun δ hδ => ?_
  have h := congrArg range (funext fun t => (hδ t).symm)
  rw [inclusionHom_skein γ δ h, inclusionHom_skein γ δ h, SimpleClosedCurve.skein, hΦ]
  exact Skein.mk_map_flipMap_flatLift (by simp) planarOrientation R A δ

/-- Turning upside down reverses products. -/
theorem turned_mul (x y : SkeinAlgebra planarOrientation R A⁻¹) : Φ (x * y) = Φ y * Φ x := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, mul_add, ha, hb]
  | hmk r L =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | hmk s M =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk, hΦ]
  rw [smul_comm]
  congr 2
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [FramedLink.stack, FramedLink.support_map, FramedLink.support_union, image_union,
    image_image]
  rw [union_comm]
  congr 1 <;>
  · refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at _ (contMDiff_flipMap.mdifferentiableAt (by simp))
      ((by first | exact Skein.contMDiff_lower | exact Skein.contMDiff_raise :
        ContMDiff _ _ ∞ _).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at _ ((by first | exact Skein.contMDiff_raise | exact Skein.contMDiff_lower :
        ContMDiff _ _ ∞ _).mdifferentiableAt (by simp))
        (contMDiff_flipMap.mdifferentiableAt (by simp))]
    refine congrArg (fun g => tangentMap _ _ g v) (funext fun p => Prod.ext rfl (Subtype.ext ?_))
    simp [flipMap, Skein.flipHeight, Skein.raise, Skein.lower]
    ring

omit Φ hΦ

variable (R A)

/-- The plane map of a twist word moves skeins of the marked half plane as the word does. -/
theorem inducedMap_planeMap_inclusionHom : ∀ (h : Bool) (l : List ℤ), wordBase h l = true →
    ∀ x, SkeinAlgebra.inducedMap R A (contMDiff_planeMap (twistWord_image h l))
        (injective_planeMap _) (isOrientationPreserving_planeMap _
          fun p => det_fderiv_twistWord_pos h l p) (inclusionHom R A x) =
      inclusionHom R A (wordMap (bandTwist R A) h l x)
  | h, [], hb, x => by
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
    simp only [map_smul, inclusionHom, SkeinAlgebra.inducedMap_mk, wordMap, AlgHom.id_apply]
    congr 1
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.support_map, image_image]
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at _
      ((Skein.contMDiff_thicken (contMDiff_planeMap (twistWord_image h []))).mdifferentiableAt
        (by simp))
      ((Skein.contMDiff_thicken contMDiff_markedInclusion).mdifferentiableAt (by simp))]
    refine congrArg (fun g => tangentMap _ _ g v) (funext fun p => ?_)
    obtain rfl : h = true := hb
    exact Prod.ext (Subtype.ext rfl) rfl
  | h, a :: l, hb, x => by
    rw [show wordMap (bandTwist R A) h (a :: l) x =
      bandTwist R A h (bandPower h a) (wordMap (bandTwist R A) (!h) l x) from rfl]
    set y := wordMap (bandTwist R A) (!h) l x with hy
    have hrec := inducedMap_planeMap_inclusionHom (!h) l hb x
    have hP : planeTwist (bandCentre h) (bandPower h a) '' endPoints = endPoints := by
      cases h
      · exact planeTwist_vertical_image _
      · exact planeTwist_horizontal_image _
    have hPd : ∀ p, 0 < LinearMap.det
        (fderiv ℝ (planeTwist (bandCentre h) (bandPower h a)) p).toLinearMap :=
      det_fderiv_planeTwist_pos _ _
    refine Eq.trans (SkeinModule.map_map_apply (R := R) (A := A)
      (f := (Prod.map (planeMap (twistWord_image (!h) l)) id :
        fourPuncturedPlane × openUnitInterval → fourPuncturedPlane × openUnitInterval))
      (g := Prod.map (planeMap hP) id) (k := Prod.map (planeMap (twistWord_image h (a :: l))) id)
      (funext fun p => Prod.ext (Subtype.ext rfl) rfl)
      (Skein.contMDiff_thicken (contMDiff_planeMap (twistWord_image (!h) l)))
      ((injective_planeMap _).prodMap injective_id)
      (Skein.isOrientationPreserving_thicken (contMDiff_planeMap (twistWord_image (!h) l))
        (isOrientationPreserving_planeMap _ fun p => det_fderiv_twistWord_pos (!h) l p))
      (Skein.contMDiff_thicken (contMDiff_planeMap hP))
      ((injective_planeMap _).prodMap injective_id)
      (Skein.isOrientationPreserving_thicken (contMDiff_planeMap hP)
        (isOrientationPreserving_planeMap _ hPd))
      (Skein.contMDiff_thicken (contMDiff_planeMap (twistWord_image h (a :: l))))
      ((injective_planeMap _).prodMap injective_id)
      (Skein.isOrientationPreserving_thicken (contMDiff_planeMap (twistWord_image h (a :: l)))
        (isOrientationPreserving_planeMap _ fun p => det_fderiv_twistWord_pos h (a :: l) p))
      (inclusionHom R A x : SkeinModule _ R A)).symm ?_
    show SkeinAlgebra.inducedMap R A (contMDiff_planeMap hP) (injective_planeMap _)
        (isOrientationPreserving_planeMap _ hPd) (SkeinAlgebra.inducedMap R A
          (contMDiff_planeMap (twistWord_image (!h) l)) (injective_planeMap _)
          (isOrientationPreserving_planeMap _ fun p => det_fderiv_twistWord_pos (!h) l p)
          (inclusionHom R A x)) = _
    rw [hrec, ← hy]
    clear_value y
    clear hrec hy
    induction y using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
    simp only [map_smul, inclusionHom, bandTwist, twistHom, SkeinAlgebra.inducedMap_mk]
    congr 1
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.support_map, image_image]
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at _
      ((Skein.contMDiff_thicken (contMDiff_planeMap hP)).mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken contMDiff_markedInclusion).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at _
      ((Skein.contMDiff_thicken contMDiff_markedInclusion).mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken
        (Skein.FourPuncturedSphere.contMDiff_twistMap _ _)).mdifferentiableAt (by simp))]
    refine congrArg (fun g => tangentMap _ _ g v) (funext fun p => ?_)
    refine Prod.ext (Subtype.ext ?_) rfl
    show planeTwist (bandCentre h) _ _ = planeTwist (centre (if h then 0 else 1)) _ _
    rw [centre_ite]
    rfl

variable {R A}

/-- The twists of a word permute the small loops. -/
theorem exists_bandWord_holeLoop (h : Bool) (l : List ℤ)
    (hl : ∀ a ∈ l, a ∈ ({0, 1, -1, 2, -2} : Set ℤ)) (i : Fin 3) :
    ∃ j, wordMap (bandTwist R A) h l ((holeLoop i).skein _ R A) = (holeLoop j).skein _ R A := by
  induction l generalizing h with
  | nil => exact ⟨i, rfl⟩
  | cons a l ih =>
    obtain ⟨j, hj⟩ := ih (!h) fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have one : ∀ (v : Fin 2) (k : ℤ), k = 1 ∨ k = -1 → ∀ i, ∃ j,
        twistHom R A v k ((holeLoop i).skein _ R A) = (holeLoop j).skein _ R A :=
      fun v k hk i => ⟨_, Skein.FourPuncturedSphere.twistHom_holeLoop v hk i⟩
    have key : ∀ (v : Fin 2) (k : ℤ), k ∈ ({0, 1, -1, 2, -2} : Set ℤ) → ∀ i, ∃ j,
        twistHom R A v k ((holeLoop i).skein _ R A) = (holeLoop j).skein _ R A := by
      intro v k hk i
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact ⟨i, Skein.FourPuncturedSphere.twistHom_zero v _⟩
      · exact one v 1 (.inl rfl) i
      · exact one v (-1) (.inr rfl) i
      · obtain ⟨m, hm⟩ := one v 1 (.inl rfl) i
        obtain ⟨n, hn⟩ := one v 1 (.inl rfl) m
        exact ⟨n, by rw [← hn, ← hm, Skein.FourPuncturedSphere.twistHom_comp]; rfl⟩
      · obtain ⟨m, hm⟩ := one v (-1) (.inr rfl) i
        obtain ⟨n, hn⟩ := one v (-1) (.inr rfl) m
        exact ⟨n, by rw [← hn, ← hm, Skein.FourPuncturedSphere.twistHom_comp]; rfl⟩
    obtain ⟨m, hm⟩ := key (if h then 0 else 1) (bandPower h a) (by
      have := hl a List.mem_cons_self
      cases h <;> simp [bandPower] at this ⊢ <;> omega) j
    refine ⟨m, ?_⟩
    show bandTwist R A h (bandPower h a) (wordMap _ (!h) l _) = _
    rw [hj]
    exact hm

/-- The vacuum relation of the handlebody as a plane skein that kills the empty skein. -/
theorem collarUnion_vacuumRelation (A : Rˣ) :
    collarUnion R A (inclusionHom R A (diagonalLoop.skein _ R A) -
      (-(↑A⁻¹ : R) ^ 4) • inclusionHom R A ((pairLoop 1).skein _ R A) -
      (-(↑A⁻¹ : R) ^ 2) • (inclusionHom R A ((holeLoop 2).skein _ R A) *
        inclusionHom R A ((holeLoop 1).skein _ R A))) (handlebodyVacuum R A) = 0 := by
  refine (exists_markedCurve diagonalLoop).elim fun g hg => ?_
  have h := markedAction_diagonal_vacuum (R := R) (A := A) (g := g) (fun t => by
      rw [hg]
      simp [diagonalLoop, Skein.FourPuncturedSphere.planeCurve,
        Skein.FourPuncturedSphere.ellipsePoint, sn, cn, mul_comm])
    (inclusionHom_skein diagonalLoop g (congrArg range (funext fun t => (hg t).symm)))
  rw [markedAction_apply, markedAction_apply] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, collarUnion_mul, h]
  rw [sub_sub, sub_eq_zero]
  rfl

variable {K : Knot}

/-- The vacuum relation of the handlebody, transported to the lower handlebody of the plat of a
twist word with horizontal innermost band. -/
theorem platProjection_turned_relation {l : List ℤ} (hb : wordBase true l = true)
    (hK : K.1.image = platSet (twistWord true l))
    (v : SkeinModule upperOrientation R A) :
    platProjection (twistWord_image true l) hK R A (collarUnion R A (inclusionHom R A
        (wordMap (bandTwist R A) true l (diagonalLoop.skein _ R A) -
          (-(A : R) ^ 4) • wordMap (bandTwist R A) true l ((pairLoop 1).skein _ R A) -
          (-(A : R) ^ 2) • (wordMap (bandTwist R A) true l ((holeLoop 1).skein _ R A) *
            wordMap (bandTwist R A) true l ((holeLoop 2).skein _ R A)))) v) = 0 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SkeinAlgebra planarOrientation R A⁻¹ →ₗ[R]
      SkeinAlgebra planarOrientation R A, ∀ L, Φ (SkeinAlgebra.mk planarOrientation R A⁻¹ L) =
      SkeinAlgebra.mk planarOrientation R A (L.map contMDiff_flipMap flipMap_injective
        (isOrientationReversing_flipMap planarOrientation).injective_mfderiv) :=
    SkeinModule.exists_reversingMap (R := R) (R' := R) (A := A⁻¹) (A' := A) rfl
      contMDiff_flipMap flipMap_injective (isOrientationReversing_flipMap planarOrientation)
  have h := platProjection_collarUnion_turned_eq_zero (twistWord_image true l) R A
    (fun p => det_fderiv_twistWord_pos true l p) Φ hΦ hK _ (collarUnion_vacuumRelation A⁻¹) v
  rw [← h]
  refine congrArg (fun w => platProjection _ hK R A (collarUnion R A w v)) ?_
  simp only [map_sub, map_smul, turned_mul Φ hΦ, turned_inclusionHom_skein Φ hΦ, inv_inv,
    map_mul, inducedMap_planeMap_inclusionHom R A true l hb]

/-- The twist word `[0, 2, 1, 1]` takes the base triangle to a reached triangle with curves of
heights `3` and `2`. -/
theorem exists_reaches_figureEightWord :
    ∃ T, Reaches (A ^ 2) (baseTriangle R A) T ∧ T.1.form.2.2 = ((3 : ℕ) : ℤ) ^ 2 ∧
      T.2.1.form.2.2 = ((2 : ℕ) : ℤ) ^ 2 ∧
      T.1.elem = wordMap (bandTwist R A) true [0, 2, 1, 1] ((pairLoop 1).skein _ R A) ∧
      T.2.1.elem = wordMap (bandTwist R A) true [0, 2, 1, 1] (diagonalLoop.skein _ R A) := by
  have hstep : ∀ (h : Bool) (k : ℤ) {T}, Reaches (A ^ 2) (baseTriangle R A) T →
      Reaches (A ^ 2) (baseTriangle R A) (T.map (bandTwist R A h k) (shearForm h (1 * k))) :=
    fun h k _ hT => Skein.FourPuncturedSphere.reaches_map_twist
      (fun _ j k x => (Skein.FourPuncturedSphere.twistHom_comp _ j k x).symm)
      (fun _ x => Skein.FourPuncturedSphere.twistHom_zero _ x)
      Skein.FourPuncturedSphere.reaches_bandTwist h k hT
  refine ⟨_, (hstep true (bandPower true 0) (hstep false (bandPower false 2)
    (hstep true (bandPower true 1) (hstep false (bandPower false 1) .refl)))).rotate,
    ?_, ?_, rfl, rfl⟩ <;>
  simp [shearForm, bandPower, baseTriangle, SlopeTriangle.rotate, SlopeTriangle.map,
    Skein.SlopeVertex.map]

/-- A reached triangle with curves of heights `3` and `2` whose actions on the skein module of
the complement of a plat are related up to a meridian scalar gives three generators over the
polynomials in the meridian. -/
theorem exists_span_three_of_relation {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints)
    (hK : K.1.image = platSet f)
    (X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A)
    (hX : ∀ L U, K.IsMeridianExtension L U →
      X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    {T : SlopeTriangle (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)}
    (hT : Reaches (A ^ 2) (baseTriangle R A) T) (hf₁ : T.1.form.2.2 = ((3 : ℕ) : ℤ) ^ 2)
    (hf₂ : T.2.1.form.2.2 = ((2 : ℕ) : ℤ) ^ 2)
    (hrel : ∀ v, platProjection hf hK R A (markedAction R A (op T.1.elem) v) =
      (-(↑A⁻¹ : R) ^ 4) • platProjection hf hK R A (markedAction R A (op T.2.1.elem) v) +
        (-(↑A⁻¹ : R) ^ 2) • X (X (platProjection hf hK R A v))) :
    ∃ S : Fin 3 → SkeinModule K.complementOrientation R A,
      S 0 = SkeinModule.mk _ R A (FramedLink.emptyLink _ _) ∧
      Submodule.span (Polynomial R) (range fun j => Module.AEval'.of X (S j)) = ⊤ := by
  have hm : ∀ s, platProjection hf hK R A ((meridianOne R A * meridianTwo R A) • s) =
      X (X (platProjection hf hK R A s)) := fun s =>
    (platProjection_markedAction_holeLoop hf hK X hX 1 _).trans
      (congrArg X (platProjection_markedAction_holeLoop hf hK X hX 2 s))
  have hsc : ∀ (c : R) (s : SkeinModule upperOrientation R A),
      algebraMap R (meridianAlgebra R A) c • s = c • s := fun c s => algebraMap_smul _ c s
  let D : Module.End (meridianAlgebra R A) (SkeinModule upperOrientation R A) :=
    meridianAction R A (op T.1.elem) -
      ((LinearMap.lsmul (meridianAlgebra R A) (SkeinModule upperOrientation R A)
          (algebraMap R (meridianAlgebra R A) (-(↑A⁻¹ : R) ^ 4))).comp
          (meridianAction R A (op T.2.1.elem)) +
        LinearMap.lsmul (meridianAlgebra R A) (SkeinModule upperOrientation R A)
          (algebraMap R (meridianAlgebra R A) (-(↑A⁻¹ : R) ^ 2) *
            (meridianOne R A * meridianTwo R A)))
  have hD : ∀ v, D v = markedAction R A (op T.1.elem) v -
      (algebraMap R (meridianAlgebra R A) (-(↑A⁻¹ : R) ^ 4) • markedAction R A (op T.2.1.elem) v +
        (algebraMap R (meridianAlgebra R A) (-(↑A⁻¹ : R) ^ 2) *
          (meridianOne R A * meridianTwo R A)) • v) := fun v => rfl
  have hN : ∀ s ∈ LinearMap.range D, platProjection hf hK R A s = 0 := by
    rintro _ ⟨v, rfl⟩
    have e : D v = markedAction R A (op T.1.elem) v - ((-(↑A⁻¹ : R) ^ 4) •
        markedAction R A (op T.2.1.elem) v + (-(↑A⁻¹ : R) ^ 2) •
          ((meridianOne R A * meridianTwo R A) • v)) :=
      (hD v).trans (congrArg (fun w => markedAction R A (op T.1.elem) v - w)
        (congrArg₂ (· + ·) (hsc _ _) ((mul_smul _ _ v).trans (hsc _ _))))
    exact (congrArg _ e).trans (map_sub_smul_eq_zero _ (hm v) (hrel v))
  have hspan := span_pow_sup_eq_top_of_height_lt hT two_pos (by norm_num) hf₁ hf₂ _ _
    (LinearMap.range D) fun s => ⟨s, hD s⟩
  refine ⟨fun j => platProjection hf hK R A
    ((meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ (j : ℕ)) (handlebodyVacuum R A)), ?_, ?_⟩
  · refine (congrArg (platProjection hf hK R A)
      (LinearMap.congr_fun (pow_zero _) (handlebodyVacuum R A))).trans
        ((SkeinModule.map_mk ..).trans ?_)
    exact SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0)
  · have htop := span_image_eq_top_of_intertwines (surjective_platProjection hf hK R A) X
      (fun k hk s => ?_) (Λ := meridianAlgebra R A) le_rfl _ _ hN hspan
    · refine eq_top_iff.2 (htop.ge.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rcases hk with hk | hk <;> rw [hk]
      exacts [platProjection_markedAction_holeLoop hf hK X hX 1 s,
        platProjection_markedAction_holeLoop hf hK X hX 2 s]

/-- **Three generators.** The skein module of the complement of a knot on the plat of the twist
word `[0, 2, 1, 1]` is spanned over the polynomials in the meridian by three elements, the first
the empty skein. -/
theorem exists_span_three_figureEightPlat
    (hK : K.1.image = platSet (twistWord true [0, 2, 1, 1]))
    (X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A)
    (hX : ∀ L U, K.IsMeridianExtension L U →
      X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U) :
    ∃ S : Fin 3 → SkeinModule K.complementOrientation R A,
      S 0 = SkeinModule.mk _ R A (FramedLink.emptyLink _ _) ∧
      Submodule.span (Polynomial R) (range fun j => Module.AEval'.of X (S j)) = ⊤ := by
  have hf := twistWord_image true ([0, 2, 1, 1] : List ℤ)
  have hhole : ∀ i v, platProjection hf hK R A (markedAction R A (op (wordMap (bandTwist R A) true
      [0, 2, 1, 1] ((holeLoop i).skein _ R A))) v) = X (platProjection hf hK R A v) := fun i v =>
    (exists_bandWord_holeLoop (R := R) (A := A) true [0, 2, 1, 1] (by simp) i).elim fun j hj => by
      rw [hj]
      exact platProjection_markedAction_holeLoop hf hK X hX j v
  refine (exists_reaches_figureEightWord (R := R) (A := A)).elim fun T h => ?_
  refine exists_span_three_of_relation hf hK X hX h.1 h.2.1 h.2.2.1 fun v => ?_
  rw [h.2.2.2.1, h.2.2.2.2]
  have e := (Canon.apply_op_relation (markedAction R A) (platProjection hf hK R A)
    (p := wordMap (bandTwist R A) true [0, 2, 1, 1] ((holeLoop 1).skein _ R A))
    (q := wordMap (bandTwist R A) true [0, 2, 1, 1] ((holeLoop 2).skein _ R A))
    (platProjection_turned_relation (R := R) (A := A) (l := [0, 2, 1, 1]) rfl hK v))
  rw [hhole, hhole] at e
  rw [e]
  have inv : (↑A⁻¹ : R) * A = 1 := Units.inv_mul A
  simp only [smul_add, smul_smul]
  match_scalars <;> grind

end Canon.PlatModel

end
