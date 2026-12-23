/-
The columns and squares outside the shell, read in the three-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.InnerFigures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterEnds

/-!
# The outside of the shell in the coordinates of the drawing

The columns and squares outside the shell are read in the three-sphere as the bands of the closed
drawing over the levels below the poles, and its two squares at the bottom: the framing of a
column differs from the direction out of the screen by a positive factor and a multiple of the
velocity.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.outerLevels`: the levels outside.

## Main results

* `DefectTQFT.FRS.SphereSketch.map_outer_fst`: the ribbons outside.
* `DefectTQFT.FRS.SphereSketch.map_outer_snd`: the squares outside.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near)
open DefectTQFT.ArcBall (curveBand)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

/-- The levels of a ribbon outside the shell. -/
def outerLevels (x : Ribbon) : Set ℝ :=
  Ico x.ends.1 x.origin

theorem readingVector_add (w : outerShell.carrier) (x y : EuclideanSpace ℝ (Fin (2 + 1))) :
    readingVector w (x + y) = readingVector w x + readingVector w y :=
  map_add _ _ _

theorem readingVector_smul (w : outerShell.carrier) (a : ℝ) (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    readingVector w (a • x) = a • readingVector w x :=
  map_smul _ _ _

theorem outerStrand_one (n : Fin 4) :
    outerStrand n 1 = outerShell.inEnd (doublePole (columnOf n).1 (columnOf n).2) := by
  have h := congrArg Bundle.TotalSpace.proj (outer_end_eq n (s := 1)
    (right_mem_Icc.2 zero_le_one) (by
      have := outerRate_pos (columnOf n).1 (columnOf n).2
      rw [sub_self, abs_zero]
      positivity))
  simp only [tangentMap, sub_self, abs_zero, mul_zero] at h
  exact h

/-- A column is inside the cofilling before its pole. -/
theorem outerStrand_interior_iff (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    outerStrand n s ∈ (𝓡∂ (2 + 1)).interior outerShell.carrier ↔ s < 1 := by
  refine ⟨fun h => lt_of_le_of_ne hs.2 ?_, fun h =>
    outerPt_interior ((one_le_abs_outerCurve _ _ hs).2 h)⟩
  rintro rfl
  rw [outerStrand_one] at h
  refine ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h ?_
  show outerShell.inEnd _ ∈ (𝓡∂ (2 + 1)).boundary outerShell.carrier
  rw [outerShell.boundary_eq]
  exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

theorem exists_columnOf (b above : Bool) : ∃ n : Fin 4, columnOf n = (b, above) := by
  cases b <;> cases above
  exacts [⟨3, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]

theorem shellReading_doublePole (b above : Bool) :
    shellReading (outerShell.inEnd (doublePole b above)) =
      near (drawingSpace (outerCurve b above 1)) := by
  obtain ⟨n, hn⟩ := exists_columnOf b above
  have h := reading_outerPt (one_le_abs_outerCurve (columnOf n).1 (columnOf n).2
    (right_mem_Icc.2 zero_le_one)).1
  rw [show outerPt (outerCurve (columnOf n).1 (columnOf n).2 1) = outerStrand n 1 from rfl,
    outerStrand_one, hn] at h
  exact h

/-- The marks of the double are at the poles. -/
theorem mem_marks_doubleSurface {C : Type u} {l r : Bool → C} {x : twoSpheres.carrier} :
    x ∈ MarkedPoint.pt '' (doubleSurface l r).marks ↔ ∃ b above, x = doublePole b above := by
  constructor
  · rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
    exacts [⟨b, true, rfl⟩, ⟨b, false, rfl⟩]
  · rintro ⟨b, _ | _, rfl⟩
    exacts [⟨MarkedPoint.inr (poleMark false r b), Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩,
      ⟨MarkedPoint.inl (poleMark false l b), Or.inl ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A : C}
  [FrobeniusObj A] {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- A decorated point of the outside in the three-sphere. -/
def outsidePush (z : Σ x : outerShell.carrier,
    TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨shellReading z.1, readingVector z.1 z.2.1, readingVector z.1 z.2.2.1, z.2.2.2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of a column outside is that point of its band. -/
theorem outsidePush_column (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (α β g : ℝ) {β₀ g₀ : ℝ}
    (hF : outerFrame (columnOf n).1 (columnOf n).2 s = β₀ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      g₀ • deriv (columnPoint (columnOf n).1 (columnOf n).2)
        (outerLevel (columnOf n).1 (columnOf n).2 s)) (X : C) :
    outsidePush (C := C) ⟨outerStrand n s, (α * outward true) •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))),
        β • (outerStrandFraming n s : EuclideanSpace ℝ (Fin (2 + 1))) + g •
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ) :
            EuclideanSpace ℝ (Fin (2 + 1))), X⟩ =
      liftDrawing (ribbonPoint (.column (columnOf n).1 (columnOf n).2)
          (outerLevel (columnOf n).1 (columnOf n).2 s),
        (α * (poleLevel (columnOf n).1 -
            (Ribbon.column (columnOf n).1 (columnOf n).2).ends.1) * 1) •
          deriv (ribbonPoint (.column (columnOf n).1 (columnOf n).2))
            (outerLevel (columnOf n).1 (columnOf n).2 s),
        (β * β₀) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          (β * g₀ + g * (poleLevel (columnOf n).1 -
            (Ribbon.column (columnOf n).1 (columnOf n).2).ends.1)) •
          deriv (ribbonPoint (.column (columnOf n).1 (columnOf n).2))
            (outerLevel (columnOf n).1 (columnOf n).2 s), X) := by
  set b := (columnOf n).1
  set above := (columnOf n).2
  set K := poleLevel b - (Ribbon.column b above).ends.1
  set d := deriv (ribbonPoint (.column b above)) (outerLevel b above s)
  have habs := (one_le_abs_outerCurve b above hs).1
  have hv : readingVector (outerStrand n s)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ)) =
      readVec (outerCurve b above s) (K • d) := by
    rw [velocity_outerStrand n hs]
    refine (readingVector_outerVec habs _).trans ?_
    rw [deriv_outerCurve]
    rfl
  have hf : readingVector (outerStrand n s) (outerStrandFraming n s) =
      readVec (outerCurve b above s) (β₀ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + g₀ • d) := by
    refine (readingVector_outerVec habs _).trans ?_
    rw [hF]
    rfl
  refine sigma_tangent_ext (reading_outerPt habs) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · show readingVector (outerStrand n s) ((α * outward true) • _) =
      readVec (outerCurve b above s) ((α * K * 1) • d)
    refine (readingVector_smul _ _ _).trans ((congrArg _ hv).trans ?_)
    rw [← readVec_smul, smul_smul]
    congr 2
    simp [outward]
  · show readingVector (outerStrand n s) (β • _ + g • _) =
      readVec (outerCurve b above s)
        ((β * β₀) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (β * g₀ + g * K) • d)
    refine (readingVector_add _ _ _).trans ((congrArg₂ (· + ·)
      ((readingVector_smul _ _ _).trans (congrArg _ hf))
      ((readingVector_smul _ _ _).trans (congrArg _ hv))).trans ?_)
    rw [← readVec_smul, ← readVec_smul, ← readVec_add]
    congr 1
    rw [smul_add, smul_smul, smul_smul, smul_smul, add_smul]
    abel

variable {G : CobordismGraph (S := doubleSurface l r)
  (S' := (DecoratedSurface.empty : DecoratedSurface C)) outerShell}

/-- **The ribbons outside.** -/
theorem map_outer_fst (hG : G.figure = (outerBands a c).figure) :
    (G.figure.map shellReading).1 = liftDrawing '' drawingBands A φ a c outerLevels := by
  have hcol : ∀ n : Fin 4, (outerNetColouring a c).ribbon n =
      (sketch A φ a c).colour (.column (columnOf n).1 (columnOf n).2) := fun n => by
    fin_cases n <;> rfl
  rw [hG]
  show outsidePush '' (outerBands a c).figure.1 = _
  ext z
  constructor
  · rintro ⟨_, ⟨n, s, hs, α, hα, β, hβ, g, hint, rfl⟩, rfl⟩
    change Fin 4 at n
    set b := (columnOf n).1 with hb
    set above := (columnOf n).2 with habove
    obtain ⟨β₀, hβ₀, g₀, hF⟩ := exists_outerFrame_eq b above hs
    have hK := sub_pos.2 (column_start_lt b above)
    have hlt := (outerStrand_interior_iff n hs).1 hint
    refine ⟨_, mem_iUnion.2 ⟨.column b above, outerLevel b above s, ⟨?_, ?_⟩,
      α * (poleLevel b - (Ribbon.column b above).ends.1), mul_pos hα hK, β * β₀, mul_pos hβ hβ₀,
      β * g₀ + g * (poleLevel b - (Ribbon.column b above).ends.1), rfl⟩, ?_⟩
    · exact (outerLevel_mem b above hs).1
    · show outerLevel b above s < poleLevel b
      have := mul_lt_of_lt_one_right hK hlt
      simp only [outerLevel]
      linarith
    · rw [← hcol]
      exact (outsidePush_column n hs α β g hF _).symm
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨x, Z, hZ, α, hα, β, hβ, g, rfl⟩ := mem_iUnion.1 hp
    rcases x with ⟨b, above⟩ | b | b | b
    swap
    all_goals try exact absurd hZ.2 (not_lt.2 hZ.1)
    obtain ⟨n, hn⟩ := exists_columnOf b above
    obtain ⟨rfl, rfl⟩ : b = (columnOf n).1 ∧ above = (columnOf n).2 := by simp [hn]
    set b := (columnOf n).1
    set above := (columnOf n).2
    have hK := sub_pos.2 (column_start_lt b above)
    set K := poleLevel b - (Ribbon.column b above).ends.1 with hK'
    set s := (Z - (Ribbon.column b above).ends.1) / K with hs'
    obtain ⟨hZ₁, hZ₂⟩ := hZ
    have hZ₂' : Z < poleLevel b := hZ₂
    have hlev : outerLevel b above s = Z := by
      simp only [outerLevel, hs', ← hK']
      rw [mul_div_cancel₀ _ hK.ne']
      ring
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hK.le, (div_le_one hK).2 (by linarith)⟩
    have hlt : s < 1 := (div_lt_one hK).2 (by linarith)
    obtain ⟨β₀, hβ₀, g₀, hF⟩ := exists_outerFrame_eq b above hs
    refine ⟨_, ⟨n, s, hs, α / K, div_pos hα hK, β / β₀, div_pos hβ hβ₀,
      (g - β / β₀ * g₀) / K, (outerStrand_interior_iff n hs).2 hlt, rfl⟩, ?_⟩
    refine (outsidePush_column n hs _ _ _ hF _).trans ?_
    rw [hlev, div_mul_cancel₀ _ hK.ne', div_mul_cancel₀ _ hβ₀.ne', div_mul_cancel₀ _ hK.ne',
      add_sub_cancel, ← hcol]
    rfl

/-- **The squares outside.** -/
theorem map_outer_snd (hG : G.figure = (outerBands a c).figure) :
    (G.figure.map shellReading).2 = {w | ∃ R : Rect, (∃ u, R = .cap u) ∧
      w.2 = Arrow.mk ((sketch A φ a c).morph R) ∧
      IsSameCoupon (fun q : unitSquare => near (drawingSpace (squarePoint R (q : ℝ × ℝ))))
        w.1} := by
  have hsq : ∀ m : Fin 2, shellReading ∘ unitSquare.domRestrict (outerPlaque m) =
      fun q : unitSquare => near (drawingSpace (squarePoint (.cap (capOf m)) (q : ℝ × ℝ))) :=
    fun m => funext fun q => by
      rw [squarePoint_cap _ q.2]
      exact reading_outerPt (one_lt_capSquare _ _).le
  have harr : ∀ m : Fin 2, Arrow.mk ((outerNetColouring a c).coupon m) =
      Arrow.mk ((sketch A φ a c).morph (.cap (capOf m))) := fun m => by
    fin_cases m <;> rfl
  rw [hG]
  ext ⟨w, arr⟩
  constructor
  · rintro ⟨⟨u, _⟩, ⟨m, rfl, hu⟩, he⟩
    change Fin 2 at m
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    exact ⟨.cap (capOf m), ⟨_, rfl⟩, harr m, hsq m ▸ hu.comp_left shellReading⟩
  · rintro ⟨R, ⟨u, rfl⟩, rfl, hw⟩
    obtain ⟨m, rfl⟩ : ∃ m : Fin 2, capOf m = u := by
      cases u
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
    rw [← hsq m] at hw
    obtain ⟨ρ, hρ, hb, hm⟩ := hw
    exact ⟨(fun q => outerPlaque m (ρ q : ℝ × ℝ), _),
      ⟨m, (harr m).symm, ρ, fun _ => rfl, hb, hm⟩, Prod.ext (funext fun q => (hρ q).symm) rfl⟩

end DefectTQFT.FRS.SphereSketch

end
