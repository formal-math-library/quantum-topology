/-
A homotopy natural in the length read as a homotopy of edges with ends on the leg of units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LegReadings

/-!
# Homotopies in the hub, on the leg of units

Let values at the rectangles of a hub be joined, naturally in the length and carrying units into
units, to the rows of lines.  Read on lines of lines, this homotopy is one of edges with ends on
the leg of units.  It is moved to start at given edges whose paths are those of a head of the
source and to end at the lines themselves, and on lines of lines with strict ends its edges are
those of the homotopy.  So over any longer line its values join, above these edges, the rows of the
two ends.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_hubLegsHomotopy`: **the homotopy on the leg.**
* `FusionFieldTheory.CosliceTwo.exists_rowValuesPath`: **its paths over longer lines.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HomotopicalAlgebra Limits
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- Two constant paths make a constant path of pairs. -/
theorem pairPaths_const {S F : SSet.{0}} (z : Fin 2 → (S ⟶ F)) :
    (pairPaths fun v ↦ z v ≫ pathSpace.const F) = lift (z 0) (z 1) ≫ pathSpace.const (F ⊗ F) := by
  refine MonoidalClosed.uncurry_injective ?_
  simp only [pairPaths, pathSpace.const, uncurry_natural_left, uncurry_curry]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end HigherCat

namespace FusionFieldTheory.CosliceTwo

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp}
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- The units of a homotopy on strict lines of lines are those of the units. -/
theorem lift_whiskerRight_relTwoHomotopy_snd {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {e : V ⟶ R}
    (H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (K : unitLineDiagram Up ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V)
    (hHK : Functor.whiskerRight (unitLines uP) _ ≫ H = K ≫ e) {W : SSet.{0}}
    {x : W ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {a : W ⟶ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (hx : x ≫ lineEnds uP = a ≫ ((relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit uP).app (op (lineLevel ⦋0⦌)))) :
    hoPullback.lift hx ▷ Δ[1] ≫ relTwoHomotopy H K hHK ≫ hoPullback.snd _ _ =
      lift ((a ≫ fst _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌))
        ((a ≫ snd _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌)) := by
  unfold relTwoHomotopy
  rw [Category.assoc, hoPullback.map_snd, ← Category.assoc (hoPullbackCylinder _ _ _),
    hoPullbackCylinder, hoPullback.mk_snd, ← MonoidalCategory.comp_whiskerRight_assoc,
    hoPullback.lift_snd]
  simp

variable (kU : ∀ K, SSet.KanComplex (U.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
  (hY : Canon.IsInjectivelyFibrant (hubPairs u))
  [Fibration (valueEnds (lineDiagram (truncatedMap u)))]

include kU kX hY in
/-- **The homotopy on the leg**: on lines of lines with strict ends it is, along the homotopy of
the paths at its start, the homotopy of values with the paths of the head. -/
theorem exists_hubLegsHomotopy {P W : SSet.{0}} (i : P ⟶ W) [Mono i] (c : W ⟶ relTwo uP)
    {x : P ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {a : P ⟶ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (hx : x ≫ lineEnds uP = a ≫ ((relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit uP).app (op (lineLevel ⦋0⦌))))
    (hi : i ≫ c = hoPullback.lift hx)
    (H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u))
    (K : unitLineDiagram Up ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ unitLineDiagram (truncated U))
    (hHK : Functor.whiskerRight (unitLines uP) (tensorRight (Δ[1] : SSet.{0})) ≫ H =
      K ≫ unitLines (truncatedMap u) ≫ hubRows u)
    {R : lineDiagram uP ⟶ values (hubPairs u)}
    {r : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hR : unitLines uP ≫ R = r ≫ unitLines (truncatedMap u) ≫ hubRows u)
    (hH₀ : ∀ n, SSet.ι₀ ≫ H.app n = R.app n) (hK₀ : ∀ n, SSet.ι₀ ≫ K.app n = r.app n)
    {Λ : lineDiagram uP ⟶ lineDiagram (truncatedMap u)}
    {b : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hΛ : unitLines uP ≫ Λ = b ≫ unitLines (truncatedMap u))
    (hH₁ : ∀ n, SSet.ι₁ ≫ H.app n = (Λ ≫ hubRows u).app n)
    (hK₁ : ∀ n, SSet.ι₁ ≫ K.app n = b.app n)
    {j : W ⟶ (values (hubPairs u)).obj (op ⦋1⦌)}
    {k : W ⟶ (unitLineDiagram (truncated U)).obj (op ⦋0⦌) ⊗
      (unitLineDiagram (truncated U)).obj (op ⦋0⦌)}
    (hj : j ≫ valueEnds (values (hubPairs u)) =
      k ≫ ((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)))
    (D : W ⊗ Δ[1] ⟶ hoPullback (valueEnds (values (hubPairs u)))
      ((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)))
    (hD₀ : SSet.ι₀ ≫ D = c ≫ relTwoRead R r hR) (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hj)
    (hDi : i ▷ Δ[1] ≫ D = fst _ _ ≫ i ≫ c ≫ relTwoRead R r hR)
    {h : (Δ[1] : SSet.{0}) ⊗ (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))}
    (hh : ∀ v, pathSpace.incl _ v ≫ h = hubSide u v)
    (hhs : (Δ[1] : SSet.{0}) ◁ hubDegenerate u ≫ h = snd _ _)
    {E₁ : SSet.{0}} {ψ₁ : E₁ ⟶ (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {M : (Δ[1] : SSet.{0}) ⊗ E₁ ⟶
      pathSpace (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))}
    {p' : E₁ ⟶ pathSpace (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))}
    (hM₀ : pathSpace.incl E₁ 0 ≫ M = ψ₁ ≫ curry h) (hM₁ : pathSpace.incl E₁ 1 ≫ M = p')
    (hM : M ≫ pathEnds _ = snd _ _ ≫ ψ₁ ≫ lift (hubSide u 0) (hubSide u 1))
    (y : Fin 2 → (W ⟶ E₁)) (hy : ∀ v, y v ≫ ψ₁ = j ≫ valueHead u v)
    (a₀ : W ⟶ hubLegEdges u)
    (hfst : a₀ ≫ hoPullback.fst _ _ = j ≫ valueEdge u)
    (hsnd : a₀ ≫ hoPullback.snd _ _ = k ≫ (unitLeg U ⊗ₘ unitLeg U))
    (hpath : a₀ ≫ hoPullback.path _ _ = pairPaths fun v ↦ y v ≫ p') :
    ∃ G : W ⊗ Δ[1] ⟶ hubLegEdges u, SSet.ι₀ ≫ G = a₀ ∧
      SSet.ι₁ ≫ G = c ≫ relTwoRead Λ b hΛ ≫ lineLeg u ∧
        i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ = x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u ∧
        ∃ Θ : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ hubLegEdges u,
          SSet.ι₁ ≫ Θ = i ▷ Δ[1] ≫ G ∧
          Θ ≫ hoPullback.fst _ _ = fst _ _ ≫ x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u ∧
          Θ ≫ hoPullback.snd _ _ = fst _ _ ≫ lift ((a ≫ fst _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌))
            ((a ≫ snd _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌)) ≫ (unitLeg U ⊗ₘ unitLeg U) ∧
          SSet.ι₀ ≫ Θ ≫ hoPullback.path _ _ =
            (pairPaths fun v ↦ (x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueHead u v) ≫ curry h) ∧
          SSet.ι₀ ▷ (Δ[1] : SSet.{0}) ≫ Θ ≫ hoPullback.path _ _ =
            (pairPaths fun v ↦
              (β_ P (Δ[1] : SSet.{0})).hom ≫ (Δ[1] : SSet.{0}) ◁ (i ≫ y v) ≫ M) ∧
          SSet.ι₁ ▷ (Δ[1] : SSet.{0}) ≫ Θ = fst _ _ ≫ SSet.ι₁ ≫ i ▷ Δ[1] ≫ G := by
  let L := lineDiagram (truncatedMap u)
  let UL := unitLineDiagram (truncated U)
  have hV := isInjectivelyFibrant_values hY
  have : SSet.KanComplex ((values (hubPairs u)).obj (op ⦋1⦌)) := hV.kanComplex_obj _
  have : SSet.KanComplex ((values (hubPairs u)).obj (op ⦋0⦌)) := hV.kanComplex_obj _
  have := kanComplex_tensor ((values (hubPairs u)).obj (op ⦋0⦌))
    ((values (hubPairs u)).obj (op ⦋0⦌))
  have := fibration_valueEnds hV
  have : SSet.KanComplex (UL.obj (op ⦋0⦌)) := kU _
  have := kanComplex_tensor (UL.obj (op ⦋0⦌)) (UL.obj (op ⦋0⦌))
  have : SSet.KanComplex (L.obj (op ⦋1⦌)) :=
    kanComplex_relHom_obj (truncatedMap u) (fun _ ↦ kU _) (fun _ ↦ kX _) _
  have : SSet.KanComplex (L.obj (op ⦋0⦌)) :=
    kanComplex_relHom_obj (truncatedMap u) (fun _ ↦ kU _) (fun _ ↦ kX _) _
  have := kanComplex_tensor (L.obj (op ⦋0⦌)) (L.obj (op ⦋0⦌))
  have kR : ∀ M, SSet.KanComplex ((relHom u).obj M) := kanComplex_relHom_obj u kU kX
  have : SSet.KanComplex (((relHom u).curry.obj (op ⦋1⦌)).obj (op (zeroIndex 1))) := kR _
  have : SSet.KanComplex (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))) := kR _
  have : SSet.KanComplex (((U.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))) :=
    kU _
  have := kanComplex_tensor (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))
    (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))
  have := kanComplex_tensor (((U.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))
    (((U.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)))
  have : SSet.KanComplex (hubLegEdges u) := kanComplex_hoPullback _ _
  obtain ⟨Rd, hRd⟩ := exists_legReading (vE := valueEnds (values (hubPairs u)))
    (e := (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)) (hubEnds u) (hubLegAt u) hh
    (valueEdge u) (valueHead u) (valueVertex u) (unitLeg U) (valueEdge_ends u) (valueHead_zero u)
    (valueHead_one u) (unitLines_valueVertex u)
  -- the two readings of lines of the target
  have hU : unitLines (truncatedMap u) ≫ hubRows u =
      𝟙 UL ≫ unitLines (truncatedMap u) ≫ hubRows u := (Category.id_comp _).symm
  let θ := valueRead (hubRows u) (𝟙 UL) hU ≫ Rd
  have hθ : ∀ {S : SSet.{0}} (z : S ⟶ L.obj (op ⦋1⦌))
      (w : S ⟶ UL.obj (op ⦋0⦌) ⊗ UL.obj (op ⦋0⦌))
      (hz : z ≫ valueEnds L = w ≫ ((unitLines (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u)).app (op ⦋0⦌))),
      hoPullback.lift hz ≫ θ = hoPullback.lift hz ≫ lineLeg u := fun {S} z w hz ↦ by
    rw [lift_lineLeg u z w hz]
    simp only [θ]
    rw [← Category.assoc, valueRead, hoPullback.lift_map]
    obtain ⟨h₁, h₂, h₃⟩ := hRd (z ≫ (hubRows u).app (op ⦋1⦌))
      (w ≫ ((𝟙 UL : UL ⟶ UL).app (op ⦋0⦌) ⊗ₘ (𝟙 UL : UL ⟶ UL).app (op ⦋0⦌)))
      (strict_square hz (lift_comp_tensorHom
        ((hubRows u).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((hubRows u).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (tensorHom_comp_congr (NatTrans.congr_app hU (op ⦋0⦌))))
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> rw [Category.assoc]
    · rw [h₁, hoPullback.lift_fst, Category.assoc, hubRows_valueEdge]
    · rw [h₂, hoPullback.lift_snd]
      simp [UL]
    · rw [h₃, hoPullback.lift_path]
      simp only [Category.assoc, hubRows_curry_head u hhs]
      simp only [← Category.assoc]
      rw [pairPaths_const]
      refine congrArg (· ≫ _) ?_
      simp only [Category.assoc, ← CartesianMonoidalCategory.comp_lift, ← valueEdge_ends,
        reassoc_of% (hubRows_valueEdge u)]
  obtain ⟨ρ, Dr, -, hDr₀, hDr₁, hDr⟩ := exists_strictRetraction (f := valueEnds L)
    ((unitLines (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ (unitLines (truncatedMap u)).app (op ⦋0⦌))
  let c' := c ≫ relTwoRead Λ b hΛ
  have hend : ∀ {S T : SSet.{0}} (φ : S ⟶ T), SSet.ι₀ ≫ φ ▷ Δ[1] = φ ≫ SSet.ι₀ ∧
      SSet.ι₁ ≫ φ ▷ Δ[1] = φ ≫ SSet.ι₁ := fun φ ↦ ⟨SSet.ι₀_comp φ, SSet.ι₁_comp φ⟩
  -- on strict lines of lines the retraction is constant
  have hc' : ∃ t, i ≫ c' = t ≫ hoPullback.lift (Limits.pullback.condition (f := valueEnds L)
      (g := (unitLines (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u)).app (op ⦋0⦌))) := by
    refine ⟨Limits.pullback.lift (x ≫ Λ.app (op ⦋1⦌))
      (a ≫ (b.app (op ⦋0⦌) ⊗ₘ b.app (op ⦋0⦌)))
      (strict_square hx (lineEnds_app Λ) (tensorHom_comp_congr (NatTrans.congr_app hΛ (op ⦋0⦌)))),
      ?_⟩
    rw [hoPullback.comp_lift]
    simp only [c', ← Category.assoc, hi]
    rw [relTwoRead, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (Limits.pullback.lift_fst _ _ _).symm
      (Limits.pullback.lift_snd _ _ _).symm
  obtain ⟨t, ht⟩ := hc'
  have hci : i ▷ Δ[1] ≫ c' ▷ Δ[1] ≫ Dr = fst _ _ ≫ i ≫ c' := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ht, MonoidalCategory.comp_whiskerRight,
      Category.assoc, hDr, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have hE₀ : ∀ φ : hoPullback _ _ ⟶ hubLegEdges u,
      SSet.ι₀ ≫ c' ▷ Δ[1] ≫ Dr ≫ φ = c' ≫ φ := fun φ ↦ by
    rw [reassoc_of% (hend c').1, reassoc_of% hDr₀]
  have hE₁ : ∀ φ : hoPullback _ _ ⟶ hubLegEdges u,
      SSet.ι₁ ≫ c' ▷ Δ[1] ≫ Dr ≫ φ = c' ≫ ρ ≫ hoPullback.lift Limits.pullback.condition ≫ φ :=
    fun φ ↦ by rw [reassoc_of% (hend c').2, reassoc_of% hDr₁]
  have hEi : ∀ φ : hoPullback _ _ ⟶ hubLegEdges u,
      i ▷ Δ[1] ≫ c' ▷ Δ[1] ≫ Dr ≫ φ = fst _ _ ≫ i ≫ SSet.ι₀ ≫ c' ▷ Δ[1] ≫ Dr ≫ φ := fun φ ↦ by
    rw [hE₀, reassoc_of% hci]
  obtain ⟨D₁, hD₁₀, hD₁₁, hD₁i⟩ := exists_homotopy_join i (c' ▷ Δ[1] ≫ Dr ≫ θ)
    (c' ▷ Δ[1] ≫ Dr ≫ lineLeg u)
    (by rw [hE₁, hE₁, hθ _ _ Limits.pullback.condition]) (hEi _) (hEi _)
  rw [hE₀] at hD₁₀ hD₁i
  rw [hE₀] at hD₁₁
  -- the homotopy read on the leg
  let Q := c ▷ Δ[1] ≫ relTwoHomotopy H K hHK ≫ Rd
  have hQ₀ : SSet.ι₀ ≫ Q = c ≫ relTwoRead R r hR ≫ Rd := by
    simp only [Q]
    rw [reassoc_of% (hend c).1]
    exact congrArg (c ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Rd) (lift_relTwoHomotopy H K hHK 0 R r hR hH₀ hK₀)))
  have hR' : unitLines uP ≫ Λ ≫ hubRows u =
      (b ≫ 𝟙 UL) ≫ unitLines (truncatedMap u) ≫ hubRows u := by
    rw [Category.comp_id, reassoc_of% hΛ]
  have hQ₁ : SSet.ι₁ ≫ Q = c' ≫ θ := by
    simp only [Q, θ, c']
    rw [reassoc_of% (hend c).2, Category.assoc, ← Category.assoc (relTwoRead Λ b hΛ),
      relTwoRead_valueRead Λ b hΛ (hubRows u) (𝟙 UL) hU hR']
    exact congrArg (c ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Rd) (lift_relTwoHomotopy H K hHK 1 _ _ hR' hH₁ fun n ↦
        (hK₁ n).trans (Category.comp_id _).symm)))
  obtain ⟨h₁, h₂, h₃⟩ := hRd j k hj
  obtain ⟨G, hG₀, hG₁, Θ, t₀, t₁, tfst, tsnd, tpath, tend⟩ :=
    exists_legsHomotopy (hubEnds u) (hubLegAt u) hh hM₀ hM₁ hM i Q ![D ≫ Rd, D₁]
    (by
      change SSet.ι₀ ≫ D ≫ Rd = _
      rw [reassoc_of% hD₀, hQ₀])
    (by simp [hD₁₀, hQ₁])
    (fun v ↦ by
      fin_cases v
      · change i ▷ Δ[1] ≫ D ≫ Rd = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D ≫ Rd
        rw [reassoc_of% hDi, reassoc_of% hD₀]
      · change i ▷ Δ[1] ≫ D₁ = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D₁
        rw [hD₁i, hD₁₀])
    y
    (by
      simp only [Matrix.cons_val_zero, Category.assoc, reassoc_of% hD₁, h₃]
      refine congrArg pairPaths (funext fun v ↦ ?_)
      rw [reassoc_of% (hy v)])
    a₀ (by
      change _ = SSet.ι₁ ≫ (D ≫ Rd) ≫ _
      rw [hfst, Category.assoc, reassoc_of% hD₁, h₁])
    (by
      change _ = SSet.ι₁ ≫ (D ≫ Rd) ≫ _
      rw [hsnd, Category.assoc, reassoc_of% hD₁, h₂])
    hpath
  obtain ⟨w, hw, hl⟩ := exists_lift_whiskerRight_relTwoHomotopy H K hHK hx
  have hw' : w = lift ((a ≫ fst _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌))
      ((a ≫ snd _ _) ▷ Δ[1] ≫ K.app (op ⦋0⦌)) := by
    rw [← lift_whiskerRight_relTwoHomotopy_snd H K hHK hx, reassoc_of% hl, hoPullback.lift_snd]
  subst hw'
  obtain ⟨q₁, q₂, q₃⟩ := hRd _ _ hw
  have hQ : i ▷ Δ[1] ≫ Q = hoPullback.lift hw ≫ Rd := by
    simp only [Q]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hi, reassoc_of% hl]
  have hfst' : Θ ≫ hoPullback.fst _ _ = fst _ _ ≫ x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u := by
    rw [tfst, reassoc_of% hQ, q₁, Category.assoc]
  have hGfst : i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ =
      x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u := by
    rw [← reassoc_of% t₁, hfst', SSet.ι₁_fst_assoc]
  have hend' : SSet.ι₁ ≫ i ▷ Δ[1] ≫ G = SSet.ι₁ ≫ i ▷ Δ[1] ≫ Q := by
    rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, hG₁, hQ₁]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hD₁₁]
    change i ≫ c' ≫ lineLeg u = i ≫ c' ≫ θ
    rw [reassoc_of% ht, reassoc_of% ht, hθ]
  refine ⟨G, hG₀, hG₁.trans ?_, hGfst, Θ, t₁, hfst', ?_, ?_, tpath, ?_⟩
  · simp [hD₁₁, c']
  · rw [tsnd, reassoc_of% hQ, q₂]
  · rw [reassoc_of% t₀, reassoc_of% hQ, q₃]
    simp only [Category.assoc]
  · rw [tend, hend']

omit [Fibration (valueEnds (lineDiagram (truncatedMap u)))] in
/-- **Paths over longer lines**: above a strict line of lines which is a face of a longer line, the
values of the homotopy join the rows of its two ends. -/
theorem exists_rowValuesPath {P W : SSet.{0}} {i : P ⟶ W}
    {x : P ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u)}
    {R R' : lineDiagram uP ⟶ values (hubPairs u)} (hH₀ : ∀ n, SSet.ι₀ ≫ H.app n = R.app n)
    (hH₁ : ∀ n, SSet.ι₁ ≫ H.app n = R'.app n) {G : W ⊗ Δ[1] ⟶ hubLegEdges u}
    (hG : i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ = x ▷ Δ[1] ≫ H.app (op ⦋1⦌) ≫ valueEdge u)
    {n : SimplexCategory} (d : ⦋1⦌ ⟶ n) (f : ⦋0⦌ ⟶ n)
    (hf : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ d = f) (hfn : IsBelow f (𝟙 n))
    {S : SSet.{0}} (z : S ⟶ (lineDiagram uP).obj (op n)) (p : S ⟶ P)
    (hz : z ≫ (lineDiagram uP).map d.op = p ≫ x) :
    ∃ γ : S ⊗ Δ[1] ⟶ (hubPairs u).obj (op (pairIndex ⦋0⦌ n)),
      SSet.ι₀ ≫ γ = (rectangleValues (z ≫ R.app (op n))).map f (𝟙 n) hfn ∧
      SSet.ι₁ ≫ γ = (rectangleValues (z ≫ R'.app (op n))).map f (𝟙 n) hfn ∧
      γ ≫ (hubPairs u).map (pairHom (𝟙 ⦋0⦌) d).op ≫ hubCell u ⦋1⦌ =
        (p ≫ i) ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ := by
  subst hf
  refine ⟨z ▷ Δ[1] ≫ H.app (op n) ≫ valueRect _ _ (𝟙 n) hfn, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% (hH₀ (op n)),
      ← Category.assoc, comp_valueRect]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% (hH₁ (op n)),
      ← Category.assoc, comp_valueRect]
  rw [MonoidalCategory.comp_whiskerRight_assoc, hG, valueEdge]
  have hn : (lineDiagram uP).map d.op ▷ Δ[1] ≫ H.app (op ⦋1⦌) =
      H.app (op n) ≫ (values (hubPairs u)).map d.op := H.naturality d.op
  have e : z ▷ Δ[1] ≫ H.app (op n) ≫ (values (hubPairs u)).map d.op =
      p ▷ Δ[1] ≫ x ▷ Δ[1] ≫ H.app (op ⦋1⦌) := by
    rw [← hn, ← MonoidalCategory.comp_whiskerRight_assoc, hz,
      MonoidalCategory.comp_whiskerRight_assoc]
  rw [← reassoc_of% e]
  simp only [Category.assoc]
  refine congrArg (fun t ↦ z ▷ Δ[1] ≫ H.app (op n) ≫ t) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ hubCell u ⦋1⦌) ?_)
    (Category.assoc _ _ _))
  refine (valueRect_map _ _ _ _ _ _).trans (Eq.trans (valueRect_congr _ ?_ ?_ _ _)
    (map_valueRect _ d _ _ _).symm)
  exacts [Category.id_comp _, (Category.comp_id _).trans (Category.id_comp _).symm]

end FusionFieldTheory.CosliceTwo
