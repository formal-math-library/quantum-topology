/-
The measurement of two neighbouring anyons on a line, as the diagram of the source.
-/
import Canon.Anyon.MeasurementOnly.Layout
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Checks.PairProjection

/-!
# The projector of two anyons on a line

The source gives the projector onto the charge `c` of the anyons `1` and `2`, of charges `a` and
`b`, as a diagram: the trivalent vertex of `a`, `b` and `c` after its adjoint, divided by the value
of the bubble.  `Anyon.segmentProj` is this diagram on the two anyons.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Checks.SegmentProjection

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The projection along the small curve around two neighbours is that of the two neighbours. -/
theorem curveProj_eq_adjacentProj {N : ℕ} (c : SimpleClass C) {g : Braid.BraidGroup N} (hg : g = 1)
    (j : Fin (N - 1)) (x : Fin N → C) :
    curveProj c ((g, j) : PairCurve N) x = adjacentProj c j.val (List.ofFn x) := by
  have key : ∀ (k l : Braid.BraidGroup N) (y : Fin N → C)
      (h₁ : ∀ i, y (Braid.BraidGroup.toPerm N k i) = x i)
      (h₂ : ∀ i, x (Braid.BraidGroup.toPerm N l i) = y i), k = 1 → l = 1 → y = x →
      braidMor k x y h₁ ≫ adjacentProj c j.val (List.ofFn y) ≫ braidMor l y x h₂ =
        adjacentProj c j.val (List.ofFn x) := by
    intro k l y h₁ h₂ hk hl hy
    subst hk hl hy
    rw [braidMor_one, Category.id_comp]
    exact Category.comp_id _
  subst hg
  exact key _ _ _ _ _ inv_one rfl (funext fun i => by simp)

/-- **The projector of two neighbours** is that of the pair with the identities of all others. -/
theorem segmentProj_eq_adjacentProj {N : ℕ} (c : SimpleClass C) (x : Fin N → C) {i j : Fin N}
    (h : j.val = i.val + 1) : segmentProj c x i j = adjacentProj c i.val (List.ofFn x) := by
  have hmin : min i.val j.val = i.val := by omega
  have hmax : max i.val j.val = i.val + 1 := by omega
  rw [segmentProj, dif_neg fun e => by rw [e] at h; omega,
    curveProj_eq_adjacentProj c (by rw [hmin, hmax]; simp [segmentBraid])]
  exact congrArg (fun n => adjacentProj c n (List.ofFn x)) hmin

/-- **The projector of the anyons `1` and `2`** is the diagram made of a vertex `w` of `a`, `b` and
`c` whose bubble has the value `r`; in the normalisation of the source `r` is the square root of
`d_a d_b / d_c`. -/
theorem segmentProj_zero_one_comp (a b : C) {c : SimpleClass C} {w : c.out ⟶ a ⊗ b} {r : ℂ}
    (hr : r ≠ 0) (hw : w ≫ dagger w = r • 𝟙 c.out) (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ b) ≤ 1) :
    segmentProj c ![a, b] 0 1 ≫ (show chargeObj ![a, b] ⟶ a ⊗ b from a ◁ (ρ_ b).hom) =
      (show chargeObj ![a, b] ⟶ a ⊗ b from a ◁ (ρ_ b).hom) ≫ (r⁻¹ • (dagger w ≫ w)) := by
  rw [segmentProj_eq_adjacentProj c ![a, b] (i := 0) (j := 1) rfl,
    ← PairProjection.chargeProj_eq_vertex hr hw h1]
  change ((α_ a b (𝟙_ C)).inv ≫ chargeProj c (a ⊗ b) ▷ 𝟙_ C ≫ (α_ a b (𝟙_ C)).hom) ≫
    a ◁ (ρ_ b).hom = a ◁ (ρ_ b).hom ≫ chargeProj c (a ⊗ b)
  simp only [Category.assoc, ← rightUnitor_tensor_hom, rightUnitor_naturality]
  rw [rightUnitor_tensor_hom, Category.assoc, Iso.inv_hom_id_assoc]

end Checks.SegmentProjection
