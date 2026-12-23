/-
The circle of the cyclic closed third move split by neck cutting.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSplitTurn
import Canon.Lemmas.ClarkMorrisonWalker.TableSeamDisc

/-!
# The small circle of the cyclic closed third move split

The identity of the state with the small circle is a sum of composites through the states before
and after it, for every ring and every unit `ω`.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.id_circ`: the identity of the state with the small circle.
* `ClarkMorrisonWalker.CyclicClosure.highCirc_saddle`: the saddle onto the state after the small
  circle undoes `highCirc`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The state with the small circle has no marks. -/
instance : IsEmpty (EndMark (S₀ circ₀) (S₀ circ₀)) :=
  ⟨fun m => by
    have h : ∀ c, ¬ frame₀.toCode.1.IsDisorientedAt frame₀.toCode.2 circ₀ c := by decide +kernel
    rcases m with (m | m) | (m | m) <;> exact h m.1 m.2⟩

/-- The regions of `cutHighCirc`. -/
def cutHighCircRegions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ circ₀)
    (dartJoin awayFromCircle) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `cutHighCirc`. -/
def cutHighCircCurves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `cutCircHigh`. -/
def cutCircHighRegions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (dartJoin awayFromCircle) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 4, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `cutCircHigh`. -/
def cutCircHighCurves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `cutLowCirc`. -/
def cutLowCircRegions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ circ₀)
    (dartJoin awayFromCircle) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `cutLowCirc`. -/
def cutLowCircCurves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `cutCircCirc`. -/
def cutCircCircRegions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ circ₀)
    (dartJoin awayFromCircle) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `cutCircCirc`. -/
def cutCircCircCurves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `capCircle`. -/
def capCircleRegions : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (dartJoin awayFromCircle)
    (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `capCircle`. -/
def capCircleCurves : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (fun _ _ => False) (Fin 6)
    :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The state with the small circle cut at it, dotted by labels. -/
abbrev cutDotted (d : Fin 4 → ℕ) : DisorientedSurface (S₀ circ₀) (S₀ circ₀) :=
  dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀) cutCircCircRegions d

/-- The glued regions of `highDisc`. -/
def highDiscGlue : GlueLabelling cutCircHighRegions cutHighCircRegions (Fin 5) :=
  glueTable _ _ (![0, 1, 2, 3, 3, 1, 2, 4] : Fin 8 → Fin 5)
    (![99, 99, 99, 99, 0, 2, 4, 99] : Fin 8 → ℕ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The closed seam of `highDisc`. -/
def highDiscSeam : SeamLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ circ₀) (Fin 1) :=
  seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → Fin 1)
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A composite through `highDisc`, the dot outside its closed seam. -/
theorem highDisc_bottom :
    (DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutCircHighRegions
      (Pi.single 0 1)) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutHighCircRegions
          0) =
      (ω : R) • DisCob.ofSurface (cutDotted (Pi.single 0 1)) := by
  refine (ofSurface_comp_eq_seamDisc (R := R) (ω := ω)
    (h₀ := frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
    (L₀ := cutCircCircRegions) highDiscGlue highDiscSeam cutCircHighCurves cutHighCircCurves
      cutCircCircCurves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Pi.single 0 1) 0 (Pi.single 0 1) 0 (by decide) ![0, 1, 2, 4]
      ![(some 0), (some 1), (some 2), none, (some 3)] 3 1 true
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans ?_
  exact congrArg₂ (· • ·) rfl (congrArg
    (fun d => DisCob.ofSurface (dotted _ cutCircCircRegions d))
    (funext fun r : Fin 4 => by fin_cases r <;> rfl))

/-- A composite through `highDisc`, the dot inside its closed seam. -/
theorem highDisc_middle :
    (DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutCircHighRegions
      (Pi.single 3 1)) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutHighCircRegions
          0) =
      ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface (cutDotted (Pi.single 1 1)) := by
  refine (ofSurface_comp_eq_seamDisc (R := R) (ω := ω)
    (h₀ := frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
    (L₀ := cutCircCircRegions) highDiscGlue highDiscSeam cutCircHighCurves cutHighCircCurves
      cutCircCircCurves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Pi.single 3 1) 0 0 1 (by decide) ![0, 1, 2, 4] ![(some 0), (some 1), (some 2), none, (some 3)]
      3 1 true
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans ?_
  exact congrArg₂ (· • ·) rfl (congrArg
    (fun d => DisCob.ofSurface (dotted _ cutCircCircRegions d))
    (funext fun r : Fin 4 => by fin_cases r <;> rfl))

/-- The glued regions of `lowDisc`. -/
def lowDiscGlue : GlueLabelling capCircleRegions cutLowCircRegions (Fin 5) :=
  glueTable _ _ (![0, 1, 2, 3, 3, 1, 2, 4] : Fin 8 → Fin 5)
    (![99, 99, 99, 99, 0, 2, 4, 99] : Fin 8 → ℕ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The closed seam of `lowDisc`. -/
def lowDiscSeam : SeamLabelling (seams₀₀ capCircleMate circ₀ low₀)
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ circ₀) (Fin 1) :=
  seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → Fin 1)
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A composite through `lowDisc` without its closed seam. -/
theorem lowDisc_top :
    (DisCob.ofSurface (dotted isSeamPairing_capCircle capCircleRegions 0) :
      (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutLowCircRegions
          (Pi.single 3 1)) =
      (ω : R) • DisCob.ofSurface (cutDotted (Pi.single 3 1)) := by
  refine (ofSurface_comp_eq_seamDisc (R := R) (ω := ω)
    (h₀ := frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
    (L₀ := cutCircCircRegions) lowDiscGlue lowDiscSeam capCircleCurves cutLowCircCurves
      cutCircCircCurves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    0 (Pi.single 3 1) (Pi.single 3 1) 0 (by decide) ![0, 1, 2, 4]
      ![(some 0), (some 1), (some 2), none, (some 3)] 3 2 true
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans ?_
  exact congrArg₂ (· • ·) rfl (congrArg
    (fun d => DisCob.ofSurface (dotted _ cutCircCircRegions d))
    (funext fun r : Fin 4 => by fin_cases r <;> rfl))

/-- A composite through `lowDisc` without its closed seam. -/
theorem lowDisc_side :
    (DisCob.ofSurface (dotted isSeamPairing_capCircle capCircleRegions 0) :
      (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ _ _) cutLowCircRegions
          (Pi.single 1 1)) =
      (ω : R) • DisCob.ofSurface (cutDotted (Pi.single 1 1)) := by
  refine (ofSurface_comp_eq_seamDisc (R := R) (ω := ω)
    (h₀ := frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
    (L₀ := cutCircCircRegions) lowDiscGlue lowDiscSeam capCircleCurves cutLowCircCurves
      cutCircCircCurves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    0 (Pi.single 1 1) (Pi.single 1 1) 0 (by decide) ![0, 1, 2, 4]
      ![(some 0), (some 1), (some 2), none, (some 3)] 3 2 true
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans ?_
  exact congrArg₂ (· • ·) rfl (congrArg
    (fun d => DisCob.ofSurface (dotted _ cutCircCircRegions d))
    (funext fun r : Fin 4 => by fin_cases r <;> rfl))

/-- The circle is cut at the small circle. -/
theorem circle_cut :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ circ₀) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
        cutCircCircRegions
          (Pi.single 0 1)) +
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ circ₀)
          cutCircCircRegions
          (Pi.single 3 1)) := by
  rw [saddle₀_eq]
  exact ofSurface_eq_neck _ _ 0 3 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The saddle is cut at the small circle. -/
theorem saddle_cut :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ high₀) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ high₀)
        cutCircHighRegions
          (Pi.single 0 1)) +
        DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ circ₀ high₀)
          cutCircHighRegions
          (Pi.single 3 1)) := by
  rw [saddle₀_eq]
  exact ofSurface_eq_neck _ _ 0 3 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The morphism back onto the small circle from the state after it. -/
def highCirc : stateObject R ω frame₀ high₀ ⟶ stateObject R ω frame₀ circ₀ :=
  DisCob.ofSurface (SplitTurn.cutSaddle high₀ circ₀)

/-- The dotted morphisms back onto the small circle from the state before it. -/
def lowCirc : stateObject R ω frame₀ low₀ ⟶ stateObject R ω frame₀ circ₀ :=
  ((ω⁻¹ : Rˣ) : R) •
      DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ low₀ circ₀)
        cutLowCircRegions (Pi.single 3 1)) -
    (((ω⁻¹ : Rˣ) : R) ^ 3) •
      DisCob.ofSurface (dotted (frame₀.toCode.1.isSeamPairing_saddleMate _ low₀ circ₀)
        cutLowCircRegions (Pi.single 1 1))

/-- The saddle onto the state after the small circle undoes the surface back, up to a turn. -/
theorem highCirc_saddle :
    (highCirc : stateObject R ω frame₀ high₀ ⟶ _) ≫ sad₀ circ₀ high₀ = (ω : R) • 𝟙 _ :=
  (SplitTurn.highCirc_turn (R := R) (ω := ω)).trans <| by
    show _ ≫ sad₀ high₀ high₀ = _
    rw [turn2_eq, sad₀_self, Category.comp_id]

/-- **The identity of the state with the small circle split.** -/
theorem id_circ :
    𝟙 (stateObject R ω frame₀ circ₀) =
      capHom ≫ lowCirc + ((ω⁻¹ : Rˣ) : R) • (sad₀ circ₀ high₀ ≫ highCirc) := by
  have hid : 𝟙 (stateObject R ω frame₀ circ₀) =
      DisCob.ofSurface (cutDotted (Pi.single 0 1)) + DisCob.ofSurface (cutDotted (Pi.single 3 1)) :=
    (sad₀_self circ₀).symm.trans circle_cut
  have hhigh : (sad₀ circ₀ high₀ : stateObject R ω frame₀ circ₀ ⟶ _) ≫ highCirc =
      (ω : R) • DisCob.ofSurface (cutDotted (Pi.single 0 1)) +
        ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface (cutDotted (Pi.single 1 1)) :=
    ((congrArg (· ≫ highCirc) saddle_cut).trans (Preadditive.add_comp _ _ _ _ _ _)).trans
      (congrArg₂ (· + ·) highDisc_bottom highDisc_middle)
  have hlow : (capHom : stateObject R ω frame₀ circ₀ ⟶ _) ≫ lowCirc =
      ((ω⁻¹ : Rˣ) : R) • ((ω : R) • DisCob.ofSurface (cutDotted (Pi.single 3 1))) -
        (((ω⁻¹ : Rˣ) : R) ^ 3) • ((ω : R) • DisCob.ofSurface (cutDotted (Pi.single 1 1))) :=
    (Preadditive.comp_sub _ _ _).trans (congrArg₂ (· - ·)
      ((Linear.comp_smul (R := R) _ _ _ _ _ _).trans (congrArg _ lowDisc_top))
      ((Linear.comp_smul (R := R) _ _ _ _ _ _).trans (congrArg _ lowDisc_side)))
  have h3 : ((ω⁻¹ : Rˣ) : R) ^ 3 * ω = ((ω⁻¹ : Rˣ) : R) * (ω⁻¹ : Rˣ) := by
    rw [pow_succ, mul_assoc, Units.inv_mul, mul_one, sq]
  rw [hid, hlow, hhigh]
  simp only [smul_add, smul_smul, Units.inv_mul, h3, one_smul]
  abel

end ClarkMorrisonWalker.CyclicClosure

end
