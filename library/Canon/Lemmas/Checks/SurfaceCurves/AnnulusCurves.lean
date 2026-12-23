/-
Essential curves of an annulus are parallel to its boundary.
-/
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Topology.CylinderPlane

/-!
# Curves in an annulus

## Main statements

* `Checks.coboundAnnulus_of_subset_annulus`: a simple closed curve inside an annulus that bounds no
  disc cobounds an annulus with the upper boundary circle.
-/

open Set Function Metric Topology Surface Jordan

noncomputable section

namespace Checks

/-- The closed annulus as the region between two round circles of the plane. -/
private def roundAnnulus (p : Circle × unitInterval) : ℂ :=
  Homeomorph.toPlane (p.1, (p.2 : ℝ))

/-- The round annulus is embedded. -/
private theorem isEmbedding_roundAnnulus : IsEmbedding roundAnnulus := by
  have hc : Continuous roundAnnulus := Homeomorph.continuous_toPlane.comp (by fun_prop)
  refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h1 : (p.1, (p.2 : ℝ)) = (q.1, (q.2 : ℝ)) := by
    rw [← Homeomorph.toCylinder_toPlane (p.1, (p.2 : ℝ)),
      ← Homeomorph.toCylinder_toPlane (q.1, (q.2 : ℝ))]
    exact congrArg _ h
  exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (Prod.mk.inj h1).2)

/-- The height is the logarithm of the radius. -/
private theorem norm_roundAnnulus (p : Circle × unitInterval) :
    ‖roundAnnulus p‖ = Real.exp p.2 :=
  Homeomorph.norm_toPlane _

/-- The points between the two circles are in the round annulus. -/
private theorem mem_range_roundAnnulus {w : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ Real.exp 1) :
    w ∈ range roundAnnulus := by
  have hw : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 : ‖w‖ = Real.exp (Homeomorph.toCylinder w).2 := by
    rw [← Homeomorph.norm_toPlane, Homeomorph.toPlane_toCylinder hw]
  rw [h3] at h1 h2
  exact ⟨((Homeomorph.toCylinder w).1, ⟨(Homeomorph.toCylinder w).2,
    Real.one_le_exp_iff.1 h1, Real.exp_le_exp.1 h2⟩), Homeomorph.toPlane_toCylinder hw⟩

/-- A simple closed curve inside the annulus that bounds no disc cobounds an annulus with the upper
boundary circle. -/
private theorem coboundAnnulus_top {γ : Circle → Circle × unitInterval} (hγ : Continuous γ)
    (hi : Injective γ) (h0 : ∀ z, (γ z).2 ≠ 0) (h1 : ∀ z, (γ z).2 ≠ 1)
    (hd : ¬ BoundsDisk (range γ)) :
    CoboundAnnulus (range γ) {p : Circle × unitInterval | p.2 = 1} := by
  set J : Circle → ℂ := roundAnnulus ∘ γ with hJ
  have hP := isEmbedding_roundAnnulus
  have hJc : Continuous J := hP.continuous.comp hγ
  have hJi : Injective J := hP.injective.comp hi
  have hJJ : IsJordanCurve (range J) := ⟨J, hJc, hJi, rfl⟩
  have hnorm : ∀ z, 1 < ‖J z‖ ∧ ‖J z‖ < Real.exp 1 := fun z => by
    rw [hJ, comp_apply, norm_roundAnnulus]
    exact ⟨Real.one_lt_exp_iff.2 (unitInterval.pos_iff_ne_zero.2 (h0 z)),
      Real.exp_lt_exp.2 (unitInterval.lt_one_iff_ne_one.2 (h1 z))⟩
  have hball : range J ⊆ ball 0 (Real.exp 1) := by
    rintro _ ⟨z, rfl⟩
    exact mem_ball_zero_iff.2 (hnorm z).2
  have hdisj : Disjoint (closedBall (0 : ℂ) 1) (range J) := disjoint_right.2 (by
    rintro _ ⟨z, rfl⟩ hz
    exact (hnorm z).1.not_ge (mem_closedBall_zero_iff.1 hz))
  have hin : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → z ∈ inside (range J) →
      closedBall 0 1 ⊆ inside (range J) := fun hz hz' =>
    subset_inside_of_isPreconnected (convex_closedBall _ _).isPreconnected hdisj hz hz'
  have hlt : ∀ {w}, w ∈ inside (range J) → ‖w‖ < Real.exp 1 := fun hw =>
    norm_lt_of_mem_inside hJJ (fun w hw => (mem_ball_zero_iff.1 (hball hw)).le) hw
  -- the curve goes round the hole
  have h0J : closedBall 0 1 ⊆ inside (range J) := by
    by_contra hno
    refine hd ?_
    obtain ⟨f, hf, hfJ, hfr⟩ := exists_isEmbedding_closedBall hJc hJi
    refine boundsDisk_of_isEmbedding hP hf (hfr.trans_subset ?_) (hfJ.trans (range_comp _ _))
    rintro w (hw | ⟨z, rfl⟩)
    · refine mem_range_roundAnnulus (le_of_not_ge fun h => hno ?_) (hlt hw).le
      exact hin (mem_closedBall_zero_iff.2 h) hw
    · exact ⟨γ z, rfl⟩
  obtain ⟨G, hGc, hGi, hGD, hGJ, hG1⟩ := exists_annulus_map_outer hJc hJi one_pos h0J hball
  set D := closedBall (0 : ℂ) (Real.exp 1) \ inside (range J) with hDdef
  have hD : CompactSpace D := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : ℂ) (Real.exp 1)).diff hJJ.isOpen_inside)
  have hDP : ∀ w : D, (w : ℂ) ∈ range roundAnnulus := fun w =>
    mem_range_roundAnnulus (le_of_not_ge fun h => w.2.2 (h0J (mem_closedBall_zero_iff.2 h)))
      (mem_closedBall_zero_iff.1 w.2.1)
  have hGm : ∀ w : D, (G w).2 ∈ Icc (0 : ℝ) 1 := fun w => (hGD.le (mem_image_of_mem G w.2)).2
  have hGD' : Continuous fun w : D => G w := continuousOn_iff_continuous_domRestrict.1 hGc
  let Φ : D ≃ₜ Circle × unitInterval := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun w : D => ((G w).1, (⟨(G w).2, hGm w⟩ : unitInterval)))
      ⟨fun w w' h => Subtype.ext (hGi w.2 w'.2 (Prod.ext (Prod.mk.inj h).1
        (congrArg Subtype.val (Prod.mk.inj h).2))), fun p => by
        obtain ⟨w, hw, hwp⟩ :=
          hGD.ge (⟨mem_univ _, p.2.2⟩ : (p.1, (p.2 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1)
        exact ⟨⟨w, hw⟩, by simp [hwp]⟩⟩)
    ((continuous_fst.comp hGD').prodMk ((continuous_snd.comp hGD').subtype_mk _))
  let e : Circle × unitInterval → Circle × unitInterval := fun p =>
    hP.toHomeomorph.symm ⟨Φ.symm p, hDP _⟩
  have hPe : ∀ p, roundAnnulus (e p) = Φ.symm p := fun p =>
    congrArg Subtype.val (hP.toHomeomorph.apply_symm_apply ⟨Φ.symm p, hDP _⟩)
  have hec : IsEmbedding e := by
    have hc : Continuous e := hP.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp Φ.symm.continuous).subtype_mk _)
    refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
    have h1 := congrArg roundAnnulus h
    rw [hPe, hPe] at h1
    exact Φ.symm.injective (Subtype.ext h1)
  -- a point of the region and its height
  have key : ∀ {w : ℂ} (hw : w ∈ D) {q : Circle × unitInterval}, roundAnnulus q = w →
      e ((G w).1, ⟨(G w).2, hGm ⟨w, hw⟩⟩) = q := fun {w} hw {q} hq => by
    refine hP.injective ((hPe _).trans ?_)
    have h2 : Φ.symm ((G w).1, ⟨(G w).2, hGm ⟨w, hw⟩⟩) = ⟨w, hw⟩ := Φ.symm_apply_apply ⟨w, hw⟩
    rw [h2, hq]
  have hJD : ∀ ζ, J ζ ∈ D := fun ζ => ⟨ball_subset_closedBall (hball ⟨ζ, rfl⟩),
    fun h => disjoint_left.1 (disjoint_inside _) h ⟨ζ, rfl⟩⟩
  have hbot : ∀ ζ, e (ζ, 0) = γ ζ := fun ζ => by
    rw [← key (hJD ζ) (q := γ ζ) rfl]
    exact congrArg e (Prod.ext (by simp [hGJ]) (Subtype.ext (by simp [hGJ])))
  refine ⟨e, hec, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨⟨ζ, t⟩, rfl : t = 0, rfl⟩
      exact ⟨ζ, (hbot ζ).symm⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨(ζ, 0), rfl, hbot ζ⟩
  · have hsD : sphere (0 : ℂ) (Real.exp 1) ⊆ D := fun w hw =>
      ⟨sphere_subset_closedBall hw, fun h => (hlt h).ne (mem_sphere_zero_iff_norm.1 hw)⟩
    ext q
    constructor
    · rintro ⟨⟨ζ, t⟩, rfl : t = 1, rfl⟩
      obtain ⟨w, hw, hwζ⟩ := hG1.ge (⟨mem_univ _, rfl⟩ : ((ζ, 1) : Circle × ℝ) ∈ univ ×ˢ {1})
      obtain ⟨q, hq⟩ := hDP ⟨w, hsD hw⟩
      have h1 := key (hsD hw) hq
      have h2 : ((G w).1, (⟨(G w).2, hGm ⟨w, hsD hw⟩⟩ : unitInterval)) = (ζ, 1) :=
        Prod.ext (by simp [hwζ]) (Subtype.ext (by simp [hwζ]))
      rw [h2] at h1
      show (e (ζ, 1)).2 = 1
      have h3 := norm_roundAnnulus q
      rw [hq, mem_sphere_zero_iff_norm.1 hw] at h3
      exact h1 ▸ Subtype.ext (Real.exp_injective h3).symm
    · intro (hq : q.2 = 1)
      have hw : roundAnnulus q ∈ sphere (0 : ℂ) (Real.exp 1) := by
        rw [mem_sphere_zero_iff_norm, norm_roundAnnulus, hq, Set.Icc.coe_one]
      refine ⟨_, ?_, key (hsD hw) rfl⟩
      exact Subtype.ext (hG1.le (mem_image_of_mem G hw)).2

/-- A simple closed curve that lies between the boundary circles of an embedded annulus and bounds
no disc cobounds an annulus with the upper boundary circle. -/
theorem coboundAnnulus_of_subset_annulus {X : Type*} [TopologicalSpace X]
    {f : Circle × unitInterval → X} (hf : IsEmbedding f) {c : Set X} (hc : IsSimpleClosedCurve c)
    (hcf : c ⊆ f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}) (hd : ¬ BoundsDisk c) :
    CoboundAnnulus c (f '' {p | p.2 = 1}) := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  choose δ hδ hδγ using fun z => hcf (mem_range_self z)
  have hfδ : f ∘ δ = γ := funext hδγ
  have hδe : IsEmbedding δ := hf.of_comp_iff.1 (hfδ ▸ hγ)
  have hr : f '' range δ = range γ := by rw [← range_comp, hfδ]
  have h1 := coboundAnnulus_top hδe.continuous hδe.injective (fun z => (hδ z).1) (fun z => (hδ z).2)
    fun h => hd (hr ▸ h.image hf)
  exact hr ▸ h1.image hf

end Checks
