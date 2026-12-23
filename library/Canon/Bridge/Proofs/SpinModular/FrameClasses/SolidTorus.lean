import Canon.Other.Proofs.Lemmas.Topology.PuncturedSolidTorus

/-!
# Classes with values in an abelian group on a solid torus without its core

A homomorphism to an abelian group on the first homology of an open solid torus without its core
extends to the solid torus exactly when it vanishes on the circle of a disc, and then in one way:
the punctured disc retracts onto a circle, so the curves are multiples of a longitude and of that
circle.

## Main results

* `SpinModular.existsUnique_hom_solidTorus`
-/

noncomputable section

open Set Metric

namespace SpinModular

open Canon

variable {Y : Type} [TopologicalSpace Y] {V W : Set Y} {G : Type*} [AddCommGroup G]

/-- The open unit disc without its centre. -/
private abbrev puncturedDisc : Set ℂ := ball 0 1 \ {0}

/-- The direction of a point of the punctured disc. -/
private def direction : C(↥puncturedDisc, Circle) :=
  ⟨fun w => ⟨(‖w.1‖⁻¹ : ℝ) • w.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.2 fun h => w.2.2 h)⟩,
    ((continuous_subtype_val.norm.inv₀ fun w h => w.2.2 (norm_eq_zero.1 h)).smul
      continuous_subtype_val).subtype_mk _⟩

/-- The direction of a point is the point divided by its norm. -/
@[simp] private theorem coe_direction (w : ↥puncturedDisc) :
    (direction w : ℂ) = (‖w.1‖⁻¹ : ℝ) • w.1 := rfl

/-- The punctured disc retracts by a homotopy onto each of its circles round the centre. -/
private theorem exists_homotopic_direction {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ circ : C(Circle, ↥puncturedDisc), (∀ z, (circ z).1 = (r : ℂ) * z) ∧
      (ContinuousMap.id ↥puncturedDisc).Homotopic (circ.comp direction) := by
  have hrz : ∀ z : Circle, (r : ℂ) * z ∈ puncturedDisc := fun z =>
    ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]; exact hr1, fun h => by simp [hr.ne'] at h⟩
  have hmem : ∀ p : unitInterval × ↥puncturedDisc,
      ((1 - (p.1 : ℝ)) + p.1 * r * ‖p.2.1‖⁻¹) • p.2.1 ∈ puncturedDisc := fun ⟨s, w⟩ => by
    have hw : 0 < ‖w.1‖ := norm_pos_iff.2 fun h => w.2.2 h
    have hw1 : ‖w.1‖ < 1 := by simpa using w.2.1
    have hs := s.2.1
    have hs1 := s.2.2
    have hpos : 0 < (1 - (s : ℝ)) + s * r * ‖w.1‖⁻¹ := by
      rcases hs.eq_or_lt with h | h
      · rw [← h]; simp
      · have : 0 < (s : ℝ) * r * ‖w.1‖⁻¹ := by positivity
        linarith
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, mul_assoc,
        inv_mul_cancel₀ hw.ne', mul_one]
      rcases hs.eq_or_lt with h | h
      · rw [← h]; simpa using hw1
      · nlinarith
    · rw [mem_singleton_iff, smul_eq_zero] at h
      exact h.elim hpos.ne' fun h => w.2.2 h
  refine ⟨⟨fun z => ⟨_, hrz z⟩, by fun_prop⟩, fun z => rfl,
    ⟨⟨⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk ?_ hmem⟩,
      fun w => Subtype.ext (by simp), fun w => Subtype.ext ?_⟩⟩⟩
  · exact ((by fun_prop : Continuous fun p : unitInterval × ↥puncturedDisc =>
      (1 - (p.1 : ℝ))).add ((by fun_prop : Continuous fun p : unitInterval × ↥puncturedDisc =>
        (p.1 : ℝ) * r).mul ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p h =>
          p.2.2.2 (norm_eq_zero.1 h)))).smul (continuous_subtype_val.comp continuous_snd)
  · show ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * r * ‖w.1‖⁻¹) • w.1 =
      (r : ℂ) * (direction w : ℂ)
    simp [Complex.real_smul]
    ring

/-- The punctured disc is path connected. -/
private theorem pathConnectedSpace_puncturedDisc : PathConnectedSpace ↥puncturedDisc := by
  have : PathConnectedSpace ↥(Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo 0 1).isPathConnected (nonempty_Ioo.2 one_pos))
  refine Function.Surjective.pathConnectedSpace (f := fun p : Circle × ↥(Ioo (0 : ℝ) 1) =>
    (⟨(p.2.1 : ℂ) * p.1, by
      refine ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg p.2.2.1.le, Circle.norm_coe, mul_one]; exact p.2.2.2, fun h => ?_⟩
      simp [p.2.2.1.ne'] at h⟩ : ↥puncturedDisc)) (fun w => ?_) (by fun_prop)
  refine ⟨(direction w, ⟨‖w.1‖, norm_pos_iff.2 fun h => w.2.2 h, by simpa using w.2.1⟩),
    Subtype.ext ?_⟩
  have hw : (‖w.1‖ : ℂ) ≠ 0 := by simpa using fun h => w.2.2 h
  show (‖w.1‖ : ℂ) * (direction w : ℂ) = w.1
  simp [Complex.real_smul, hw]

/-- A homomorphism on the circle is a multiple of the winding number. -/
private theorem eq_zsmul_winding (u : singularHomology 1 Circle →+ G) (γ : C(Circle, Circle)) :
    u (closedCurveClass γ) =
      GreatCircle.winding (closedCurveClass γ) •
        u (closedCurveClass (ContinuousMap.id Circle)) := by
  have h : u = (zmultiplesHom G (u (closedCurveClass (ContinuousMap.id Circle)))).comp
      GreatCircle.winding := by
    refine addMonoidHom_ext_circle ?_
    rw [AddMonoidHom.comp_apply, zmultiplesHom_apply,
      closedCurveClass_eq_loopHomologyClass (ContinuousMap.id Circle), GreatCircle.winding_turn,
      one_zsmul]
  exact DFunLike.congr_fun h (closedCurveClass γ)

/-- Constant maps at joined points are homotopic. -/
private lemma homotopic_const {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {a b : Z} (h : Joined a b) :
    (ContinuousMap.const S a).Homotopic (ContinuousMap.const S b) :=
  ⟨⟨⟨fun y => h.somePath y.1, by fun_prop⟩, fun _ => h.somePath.source, fun _ => h.somePath.target⟩⟩

/-- A homomorphism to an abelian group on the punctured solid torus that vanishes on the circle
of a disc extends to the solid torus in exactly one way. -/
theorem existsUnique_hom_solidTorus (hWV : W ⊆ V) (Φ : Circle × ↥(ball (0 : ℂ) 1) ≃ₜ V)
    (hW : ∀ p, (Φ p).1 ∈ W ↔ (p.2 : ℂ) ≠ 0) (δ : singularHomology 1 W →+ G) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (m : C(Circle, W))
    (hm : ∀ z : Circle, ∃ h, (m z).1 = (Φ (1, ⟨(r : ℂ) * z, h⟩)).1)
    (h0 : δ (closedCurveClass m) = 0) :
    ∃! β : singularHomology 1 V →+ G, restrictHom hWV β = δ := by
  obtain ⟨circ, hcirc, hretract⟩ := exists_homotopic_direction hr hr1
  have := pathConnectedSpace_puncturedDisc
  let P : C(Circle × ↥puncturedDisc, W) := ⟨fun p => ⟨(Φ (p.1, ⟨p.2.1, p.2.2.1⟩)).1,
    (hW _).2 fun h => p.2.2.2 h⟩, by fun_prop⟩
  -- the longitude, and the projection to it
  let L : C(Circle, W) := P.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (circ 1)))
  let ρ : C(V, Circle) := ⟨fun v => (Φ.symm v).1, by fun_prop⟩
  let β : singularHomology 1 V →+ G :=
    ((zmultiplesHom G (δ (closedCurveClass L))).comp GreatCircle.winding).comp
      (singularHomologyMap 1 ρ)
  have hβ : ∀ d : C(Circle, V), β (closedCurveClass d) =
      GreatCircle.winding (closedCurveClass (ρ.comp d)) • δ (closedCurveClass L) := fun d => by
    simp [β, singularHomologyMap_closedCurveClass]
  refine ⟨β, addMonoidHom_ext_closedCurveClass fun d => ?_, fun β' hβ' => ?_⟩
  · let a : C(Circle, Circle) := ρ.comp ((ContinuousMap.inclusion hWV).comp d)
    let w : C(Circle, ↥puncturedDisc) := ⟨fun z => ⟨(Φ.symm ⟨(d z).1, hWV (d z).2⟩).2.1,
      (Φ.symm ⟨(d z).1, hWV (d z).2⟩).2.2, fun h => (hW (Φ.symm ⟨(d z).1, hWV (d z).2⟩)).1
        (by rw [Φ.apply_symm_apply]; exact (d z).2) h⟩, by fun_prop⟩
    have hd : d = P.comp (a.prodMk w) := ContinuousMap.ext fun z => Subtype.ext (by
      show (d z).1 = (Φ (Φ.symm ⟨(d z).1, hWV (d z).2⟩)).1
      rw [Φ.apply_symm_apply])
    have h1 : δ (closedCurveClass (P.comp (a.prodMk (ContinuousMap.const _ (w 1))))) =
        GreatCircle.winding (closedCurveClass a) • δ (closedCurveClass L) := by
      have e := eq_zsmul_winding (δ.comp (singularHomologyMap 1 (P.comp
        ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ (w 1)))))) a
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
        ContinuousMap.comp_id] at e
      refine e.trans (congrArg (fun x => GreatCircle.winding (closedCurveClass a) • δ x)
        (closedCurveClass_eq_of_homotopic ?_))
      exact (ContinuousMap.Homotopic.refl P).comp ((ContinuousMap.Homotopic.refl _).prodMk
        (homotopic_const (PathConnectedSpace.joined _ _)))
    have h2 : δ (closedCurveClass (P.comp ((ContinuousMap.const _ (a 1)).prodMk w))) = 0 := by
      let T : C(Circle, W) := P.comp ((ContinuousMap.const _ 1).prodMk circ)
      have hT : T = m := ContinuousMap.ext fun z => Subtype.ext (by
        obtain ⟨h, e⟩ := hm z
        rw [e]
        show (Φ (1, ⟨(circ z).1, _⟩)).1 = _
        simp only [hcirc])
      have e := eq_zsmul_winding (δ.comp (singularHomologyMap 1 T)) (direction.comp w)
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
        ContinuousMap.comp_id] at e
      rw [hT, h0, smul_zero] at e
      refine Eq.trans (congrArg δ (closedCurveClass_eq_of_homotopic ?_)) (hT ▸ e)
      exact (ContinuousMap.Homotopic.refl P).comp (ContinuousMap.Homotopic.prodMk
        (homotopic_const (PathConnectedSpace.joined _ _))
        (hretract.comp (ContinuousMap.Homotopic.refl w)))
    rw [restrictHom_closedCurveClass, hβ]
    conv_rhs => rw [hd, closedCurveClass_comp_prodMk, map_add, h1, h2, add_zero]
  · refine addMonoidHom_ext_closedCurveClass fun d => ?_
    let a : C(Circle, Circle) := ρ.comp d
    let b : C(Circle, ↥(ball (0 : ℂ) 1)) := ⟨fun z => (Φ.symm (d z)).2, by fun_prop⟩
    let F : C(Circle × ↥(ball (0 : ℂ) 1), V) := ⟨Φ, Φ.continuous⟩
    have hd : d = F.comp (a.prodMk b) := ContinuousMap.ext fun z =>
      (Φ.apply_symm_apply (d z)).symm
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hb : closedCurveClass (F.comp ((ContinuousMap.const _ (a 1)).prodMk b)) = 0 := by
      rw [show F.comp ((ContinuousMap.const _ (a 1)).prodMk b) =
        (F.comp ((ContinuousMap.const _ (a 1)).prodMk (ContinuousMap.id _))).comp b from rfl,
        ← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero]
    have e := eq_zsmul_winding (β'.comp (singularHomologyMap 1 (F.comp
      ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ (b 1)))))) a
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      ContinuousMap.comp_id] at e
    rw [hβ]
    conv_lhs => rw [hd, closedCurveClass_comp_prodMk, map_add, hb, map_zero, add_zero]
    refine e.trans ?_
    rw [← hβ', restrictHom_closedCurveClass]
    refine congrArg (fun x => _ • β' x) (closedCurveClass_eq_of_homotopic ?_)
    exact (ContinuousMap.Homotopic.refl F).comp ((ContinuousMap.Homotopic.refl _).prodMk
      (homotopic_const (Z := ↥(ball (0 : ℂ) 1)) (b := ⟨(circ 1).1, (circ 1).2.1⟩)
        (PathConnectedSpace.joined _ _)))

end SpinModular

end
