/-
The shell and its outside glue to the closed drawing of the two-point sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallVector
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterFigures

/-!
# The closed drawing as a gluing

The shell with a graph which has the figures of the network and the outside of the shell with the
columns and squares below the poles glue along the double to the closed drawing: the seam meets
the drawing in the four poles.

## Main results

* `DefectTQFT.FRS.SphereSketch.isGluing_closedSphere`: the gluing.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near injective_near)
open DefectTQFT.ArcBall (curveBand support_eq_figure image_points image_union_split)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

theorem injective_sheetReading : Function.Injective sheetReading := fun q q' h => by
  have h' := congrArg spaceCylinder (Knot.coords3_injective (injective_near h))
  simp only [spaceCylinder_cylinderSpace, Prod.mk.injEq] at h'
  exact Prod.ext (toSheet.symm.injective h'.1) h'.2

/-- At the height `1` and no other a ribbon of the drawing is at its pole. -/
theorem mem_levels_iff (x : Ribbon) {Z : ℝ} (hZ : Z ∈ Icc x.ends.1 x.ends.2) :
    (x.elevation Z ^ 2 ≠ 1 ↔ Z ∈ innerLevels x ∪ outerLevels x) ∧
      (x.elevation Z ^ 2 = 1 → ∃ b above, x = .column b above ∧ Z = poleLevel b) := by
  by_cases hx : ∀ b above, x ≠ .column b above
  · have ho : x.origin = x.ends.1 := by
      rcases x with ⟨b, above⟩ | b | b | b
      exacts [absurd rfl (hx b above), rfl, rfl, rfl]
    have he : x.elevation Z ^ 2 = 0 := by rw [Ribbon.elevation_eq_zero hx]; simp
    refine ⟨iff_of_true (by rw [he]; norm_num) (Or.inl ⟨⟨ho ▸ hZ.1, hZ.2⟩, ?_⟩), fun h => ?_⟩
    · rw [he]
      exact one_pos
    · rw [he] at h
      norm_num at h
  push Not at hx
  obtain ⟨b, above, rfl⟩ := hx
  have habs : ∀ g, level above g ^ 2 = level true g ^ 2 := fun g => by
    cases above
    · rw [level_false, neg_sq]
    · rfl
  rcases lt_trichotomy Z (poleLevel b) with hlt | heq | hgt
  · have hg : segment b Z < 0 := div_neg_of_neg_of_pos (sub_neg.2 hlt) scale_pos
    have h1 : 1 < (Ribbon.column b above).elevation Z ^ 2 := by
      show 1 < level above (segment b Z) ^ 2
      rw [habs]
      have := (one_le_level hg.le).2 hg
      nlinarith
    exact ⟨iff_of_true h1.ne' (Or.inr ⟨hZ.1, hlt⟩), fun h => absurd h h1.ne'⟩
  · have he : (Ribbon.column b above).elevation Z ^ 2 = 1 := by
      show level above (segment b Z) ^ 2 = 1
      rw [heq, habs, segment, sub_self, zero_div, level_of_ge true (by norm_num),
        height_of_le (by norm_num)]
      simp [side]
    refine ⟨iff_of_false (fun h => h he) ?_, fun _ => ⟨b, above, rfl, heq⟩⟩
    rintro (⟨-, h⟩ | h)
    · exact absurd he h.ne
    · exact absurd heq h.2.ne
  · set s := (Z - poleLevel b) / scale
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) scale_pos.le, (div_le_one scale_pos).2 ?_⟩
      have : (Ribbon.column b above).ends.2 = poleLevel b + scale := by cases above <;> rfl
      linarith [hZ.2]
    have hl : (Ribbon.column b above).levelAt s = Z := by
      have : (Ribbon.column b above).reach = scale := by
        cases above <;> simp [Ribbon.reach, Ribbon.origin, Ribbon.ends]
      show poleLevel b + _ * s = Z
      rw [this, mul_div_cancel₀ _ scale_pos.ne']
      ring
    have h1 := (elevation_sq (Ribbon.column b above) hs).2
      (fun _ _ _ => (div_pos (sub_pos.2 hgt) scale_pos).ne')
    rw [hl] at h1
    exact ⟨iff_of_true h1.ne (Or.inl ⟨⟨hgt.le, hZ.2⟩, h1⟩), fun h => absurd h h1.ne⟩

theorem mem_levels_of_mem (x : Ribbon) {Z : ℝ} (hZ : Z ∈ innerLevels x ∪ outerLevels x) :
    Z ∈ Icc x.ends.1 x.ends.2 := by
  rcases hZ with ⟨h, -⟩ | h
  · exact ⟨x.origin_mem.1.trans h.1, h.2⟩
  · exact ⟨h.1, (h.2.trans x.origin_mem.2).le⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

omit [Semiring k] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
theorem sep_drawingBands :
    {z ∈ drawingBands A φ a c (fun x => Icc x.ends.1 x.ends.2) | z.1.1 ^ 2 ≠ 1} =
      drawingBands A φ a c innerLevels ∪ drawingBands A φ a c outerLevels := by
  ext z
  simp only [drawingBands, mem_union, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, Z, hZ, h⟩, hne⟩
    obtain ⟨α, hα, β, hβ, g, rfl⟩ := h
    rcases (mem_levels_iff x hZ).1.1 hne with h | h
    · exact Or.inl ⟨x, Z, h, α, hα, β, hβ, g, rfl⟩
    · exact Or.inr ⟨x, Z, h, α, hα, β, hβ, g, rfl⟩
  · rintro (⟨x, Z, hZ, α, hα, β, hβ, g, rfl⟩ | ⟨x, Z, hZ, α, hα, β, hβ, g, rfl⟩)
    · exact ⟨⟨x, Z, mem_levels_of_mem x (Or.inl hZ), α, hα, β, hβ, g, rfl⟩,
        (mem_levels_iff x (mem_levels_of_mem x (Or.inl hZ))).1.2 (Or.inl hZ)⟩
    · exact ⟨⟨x, Z, mem_levels_of_mem x (Or.inr hZ), α, hα, β, hβ, g, rfl⟩,
        (mem_levels_iff x (mem_levels_of_mem x (Or.inr hZ))).1.2 (Or.inr hZ)⟩

omit [RightRigidCategory C] in
include φ hφ in
/-- The seam in the coordinates of the drawing. -/
theorem mem_seam_iff (p : ℝ × ℝ × ℝ) :
    near (drawingSpace p) ∈ range (innerReading ∘ shellFilling.outEnd) ↔ p.1 ^ 2 = 1 := by
  have he : ∀ y : twoSpheres.carrier,
      innerReading (shellFilling.outEnd y) = sheetReading ((sphereDouble φ hφ).incl y) := fun y =>
    (congrFun innerReading_eq _).trans
      (congrArg sheetReading ((isConnectingManifold_shell φ hφ).outEnd y))
  rw [← sheetReading_world]
  constructor
  · rintro ⟨y, hy⟩
    have h' : world p ∈ range (sphereDouble φ hφ).incl :=
      ⟨y, injective_sheetReading ((he y).symm.trans hy)⟩
    rw [Double.range_incl] at h'
    exact h'
  · intro h
    obtain ⟨y, hy⟩ : world p ∈ range (sphereDouble φ hφ).incl := by
      rw [Double.range_incl]
      exact h
    exact ⟨y, (he y).trans (congrArg sheetReading hy)⟩

theorem isGluing_readings :
    BordismB.IsGluing shellFilling outerShell (BordismB.sphere 2) innerReading shellReading :=
  SpaceDomain.isGluing (S := twoSpheres) shell isOrientationReversing_shellCollar
    zero_mem_shellSet zero_notMem_range_shellCollar

theorem innerReading_pole (b above : Bool) :
    innerReading (shellFilling.outEnd (doublePole b above)) =
      near (drawingSpace (ribbonPoint (Ribbon.column b above) (poleLevel b))) := by
  have h1 : outerCurve b above 1 = ribbonPoint (Ribbon.column b above) (poleLevel b) := by
    show columnPoint b above (outerLevel b above 1) = _
    simp only [outerLevel, _root_.mul_one, add_sub_cancel]
    rfl
  rw [← h1]
  exact ((isGluing_readings.eq_iff _ _).2 ⟨_, rfl, rfl⟩ :
    _ = shellReading (outerShell.inEnd (doublePole b above))).trans
      (shellReading_doublePole b above)

include φ hφ in
/-- **The seam meets the drawing in the four poles.** -/
theorem fst_seam :
    Sigma.fst '' {z ∈ (closedSphere A φ a c).graph.figure.1 |
        z.1 ∈ range (innerReading ∘ shellFilling.outEnd)} =
      innerReading '' (shellFilling.outEnd '' (MarkedPoint.pt '' (doubleSurface l r).marks)) := by
  rw [figure_closedSphere_fst]
  ext q
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hs⟩, rfl⟩
    have hp' : p.1.1 ^ 2 = 1 := (mem_seam_iff φ hφ _).1 hs
    obtain ⟨x, Z, hZ, α, hα, β, hβ, g, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨b, above, rfl, rfl⟩ := (mem_levels_iff x hZ).2 hp'
    exact ⟨_, mem_image_of_mem _ (mem_marks_doubleSurface.2 ⟨b, above, rfl⟩),
      innerReading_pole b above⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨b, above, rfl⟩ := mem_marks_doubleSurface.1 hy
    set x := Ribbon.column b above
    set d := deriv (ribbonPoint x) (poleLevel b)
    have hz : (ribbonPoint x (poleLevel b), ((1 : ℝ) * 1) • d,
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (0 : ℝ) • d, (sketch A φ a c).colour x) ∈
        drawingBands A φ a c fun x => Icc x.ends.1 x.ends.2 :=
      mem_iUnion.2 ⟨x, poleLevel b, ⟨x.origin_mem.1, x.origin_mem.2.le⟩,
        1, one_pos, 1, one_pos, 0, rfl⟩
    refine ⟨liftDrawing _, ⟨mem_image_of_mem liftDrawing hz, ?_⟩,
      (innerReading_pole b above).symm⟩
    exact ⟨doublePole b above, innerReading_pole b above⟩

/-- **The shell and its outside glue to the closed drawing.** -/
theorem isGluing_closedSphere
    {G₁ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (sphereDouble φ hφ).surface) shellFilling}
    {G₂ : CobordismGraph (S := doubleSurface l r)
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell}
    (h₁ : HasFigureOf (⟨shellFilling, G₁, 0⟩ :
      DecoratedCobordism DecoratedSurface.empty (sphereDouble φ hφ).surface) shellEmbedding
        (network φ hφ a c))
    (h₁' : (fun w => (shellEmbedding ∘ w.1, w.2)) '' G₁.figure.2 =
      (network φ hφ a c).couponFigure)
    (h₂ : G₂.figure = (outerBands a c).figure) :
    (⟨shellFilling, G₁, 0⟩ :
      DecoratedCobordism DecoratedSurface.empty (sphereDouble φ hφ).surface).IsGluing
        (⟨outerShell, G₂, 0⟩ : DecoratedCobordism (doubleSurface l r) DecoratedSurface.empty)
        (closedSphere A φ a c) := by
  have hglue := isGluing_readings
  refine ⟨innerReading, shellReading, hglue, ?_⟩
  set T := (closedSphere A φ a c).graph
  have hseam := mem_seam_iff φ hφ
  have hA := map_inner_fst φ hφ a c h₁
  have hA2 := map_inner_snd φ hφ a c h₁'
  have hB := map_outer_fst φ a c h₂
  have hB2 := map_outer_snd φ a c h₂
  have hT := figure_closedSphere_fst A φ a c
  have hfig₁ : {z ∈ T.figure.1 | z.1 ∉ range (innerReading ∘ shellFilling.outEnd)} =
      (G₁.figure.map innerReading).1 ∪ (G₂.figure.map shellReading).1 := by
    rw [hA, hB, ← image_union, ← sep_drawingBands, hT]
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact ⟨p, ⟨hp, fun h => hz ((hseam _).2 h)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun hz => h ((hseam _).1 hz)⟩
  have hfig₂ : T.figure.2 =
      (G₁.figure.map innerReading).2 ∪ (G₂.figure.map shellReading).2 := by
    rw [hA2, hB2, figure_closedSphere_snd]
    ext w
    constructor
    · rintro ⟨R, h⟩
      by_cases hR : ∀ u, R ≠ .cap u
      · exact Or.inl ⟨R, hR, h⟩
      · push Not at hR
        exact Or.inr ⟨R, hR, h⟩
    · rintro (⟨R, -, h⟩ | ⟨R, -, h⟩) <;> exact ⟨R, h⟩
  have hends : ∀ y, innerReading (shellFilling.outEnd y) = shellReading (outerShell.inEnd y) :=
    fun y => (hglue.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hseamPts := fst_seam φ hφ a c
  refine ⟨?_, hfig₁, hfig₂, ?_⟩
  · show T.support = innerReading '' G₁.support ∪ shellReading '' G₂.support
    refine (support_eq_figure T).trans (Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (congrArg (image innerReading) (support_eq_figure G₁).symm)
      (congrArg (image shellReading) (support_eq_figure G₂).symm)))
    have hempty : MarkedPoint.pt '' (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ :=
      image_empty _
    simp only [hempty, image_empty, union_empty]
    rw [image_union innerReading, image_union shellReading, image_points, image_points]
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) rfl
      (show shellReading '' (outerShell.inEnd '' (MarkedPoint.pt '' (doubleSurface l r).marks)) =
          innerReading '' (shellFilling.outEnd '' (MarkedPoint.pt '' (doubleSurface l r).marks))
        from (image_image _ _ _).trans ((image_congr fun y _ => (hends y).symm).trans
          (image_image _ _ _).symm))).symm)
    exact (image_union_split Sigma.fst T.figure.1 _ (fun w => range w.1) hfig₁ hfig₂).trans
      (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl hseamPts) (congrArg₂ (· ∪ ·) rfl hseamPts))
  · have : Subsingleton (singularCohomologyB ℝ (doubleSurface l r).surface.carrier ℝ 1) :=
      inferInstanceAs (Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1))
    obtain ⟨β, hβ, -⟩ := (doubleSurface l r).isLagrangian
    refine ⟨β, hβ, ?_⟩
    refine Eq.trans ?_ (congrArg ((0 : ℤ) + 0 - ·)
      (LinearMap.BilinForm.maslovIndex_of_subsingleton β _ _ _).symm)
    show (0 : ℤ) = 0 + 0 - 0
    omega

end DefectTQFT.FRS.SphereSketch

end
