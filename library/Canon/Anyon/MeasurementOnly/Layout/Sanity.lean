import Canon.Anyon.MeasurementOnly.Charge.Sanity
import Canon.Anyon.MeasurementOnly.Layout
import Canon.Anyon.MeasurementOnly.Points.Sanity
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Braid.ExponentSum
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.MeasurementOnly.FourPoints
import Canon.Lemmas.Anyon.MeasurementOnly.HalfTwist
import Canon.Lemmas.Anyon.MeasurementOnly.OverUnder
import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections
import Canon.Lemmas.Anyon.PointedModel
import Canon.Lemmas.Anyon.TeleportValues
import Canon.Lemmas.FurtherTheory.ConvexArrangement
import Canon.Lemmas.FurtherTheory.SegmentBraid
import Canon.Lemmas.TensorCat.FusionRules
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Tests for layouts and four anyons in convex position

Preparing a layout puts each pair in the vacuum. Arrangements are the configurations of four
points in convex position, in six cyclic orders. A segment between neighbouring places needs no
braid and a longer one passes above the places between: seen from any of the four points it is the
same measurement, and on Fibonacci anyons it differs from the one below. The combined states with a
created pair are the states in the vacuum of its segment, with the inner products of the old ones;
the source's one has the normalised cup between the two computational anyons. The exchange is the
braiding. The arrangements are the convexly independent families of four points, and those with
given places form one open, path-connected piece. A segment braid moves its far end above the other
points, and on the source's row the three measurements of the pairs `12`, `24`, `23` give back its
half twist.
-/

namespace Anyon.LayoutSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

/-- There are six cyclic orders of four points. -/
theorem card_cyclicOrders :
    (Finset.univ.filter fun e : Equiv.Perm (Fin 4) => e 2 = 1).card = 6 := by decide

/-- The point of a parabola at the place `k`. -/
def arcPoint (k : Fin 4) : ℂ :=
  ⟨k.val, (k.val : ℝ) ^ 2⟩

/-- Four points on a parabola listed in the order `σ` turn counterclockwise. -/
theorem arcPoint_counterclockwise (σ : Equiv.Perm (Fin 4)) (i j k : Fin 4) (hij : σ i < σ j)
    (hjk : σ j < σ k) : 0 < turn (arcPoint (σ i)) (arcPoint (σ j)) (arcPoint (σ k)) := by
  have h₁ : ((σ i).val : ℝ) < (σ j).val := by exact_mod_cast Fin.lt_def.1 hij
  have h₂ : ((σ j).val : ℝ) < (σ k).val := by exact_mod_cast Fin.lt_def.1 hjk
  simp only [turn, arcPoint]
  nlinarith [mul_pos (mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)) (sub_pos.2 (h₁.trans h₂))]

/-- Four points on a parabola in the order `σ`, an arrangement for each order with `p₃` at the place
`1`. -/
def onArc (σ : Equiv.Perm (Fin 4)) (h : σ 2 = 1) : ConvexArrangement :=
  FurtherTheory.arrangementOfOrder σ h (fun i => arcPoint (σ i)) (arcPoint_counterclockwise σ)

/-- There are six kinds of convex arrangements, one for each cyclic order. -/
theorem natCard_convexArrangement : Nat.card (Set.range ConvexArrangement.place) = 6 := by
  have h : Set.range ConvexArrangement.place = {σ : Equiv.Perm (Fin 4) | σ 2 = 1} :=
    Set.ext fun σ => ⟨by rintro ⟨e, rfl⟩; exact e.place_two, fun hσ => ⟨onArc σ hσ, rfl⟩⟩
  rw [h]
  simp only [Set.coe_ofPred, Nat.card_eq_fintype_card]
  decide

/-- Twice the signed area changes sign when two corners are exchanged and is unchanged when they
are permuted cyclically. -/
theorem turn_symm (p q r : ℂ) : turn q p r = -turn p q r ∧ turn q r p = turn p q r := by
  constructor <;> simp only [turn] <;> ring

/-- A square with a corner at each of `1, i, -1, -i`, which runs counterclockwise `p₂, p₃, p₄, p₁`,
is an arrangement with these places and with no other ones. -/
theorem convexArrangement_examples :
    (∃ e : ConvexArrangement, e.point = ![-1, -Complex.I, 1, Complex.I] ∧
        e.place 3 = 2 ∧ e.place 0 = 3 ∧ e.place 1 = 0) ∧
      ∀ e : ConvexArrangement, e.place ≠ 1 := by
  refine ⟨⟨FurtherTheory.arrangementOfOrder (Equiv.addRight 3) (by decide)
    ![-1, -Complex.I, 1, Complex.I] fun i j k => ?_, rfl, ?_⟩, fun e h => ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [turn, Fin.lt_def]
  · show (Equiv.addRight 3 : Equiv.Perm (Fin 4)) 3 = 2 ∧
      (Equiv.addRight 3 : Equiv.Perm (Fin 4)) 0 = 3 ∧ (Equiv.addRight 3 : Equiv.Perm (Fin 4)) 1 = 0
    decide
  · have h2 := e.place_two
    rw [h] at h2
    exact absurd h2 (by decide)

/-- The pair may lie on a diagonal: the square `p₁, p₂, p₃, p₄ = i, -i, 1, -1` runs counterclockwise
`p₂, p₃, p₁, p₄`. -/
theorem convexArrangement_diagonal :
    ∃ e : ConvexArrangement, e.point = ![Complex.I, -Complex.I, 1, -1] ∧
      e.place 3 = 3 ∧ e.place 0 = 2 ∧ e.place 1 = 0 := by
  let σ : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
  refine ⟨FurtherTheory.arrangementOfOrder σ rfl ![Complex.I, -Complex.I, 1, -1] fun i j k => ?_,
    rfl, rfl, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [σ, turn]

/-- The points determine the places. -/
theorem place_eq_of_point_eq {e e' : ConvexArrangement} (h : e.point = e'.point) :
    e.place = e'.place := by
  have key : ∀ σ τ : Equiv.Perm (Fin 4), σ 2 = 1 → τ 2 = 1 → σ ≠ τ → ∃ i j k : Fin 4,
      σ i < σ j ∧ σ j < σ k ∧ (τ j < τ i ∧ τ i < τ k ∨ τ k < τ j ∧ τ j < τ i ∨
        τ i < τ k ∧ τ k < τ j) := by decide
  by_contra hne
  obtain ⟨i, j, k, h₁, h₂, h3⟩ := key _ _ e.place_two e'.place_two hne
  have hpos := e.counterclockwise i j k h₁ h₂
  rw [h] at hpos
  rcases h3 with h3 | h3 | h3 <;>
  · have := e'.counterclockwise _ _ _ h3.1 h3.2
    simp only [turn] at hpos this
    linarith

/-- The places are the one counterclockwise list of the four points with `p₃` at the place `1`. -/
theorem place_unique (e : ConvexArrangement) :
    ∃! σ : Equiv.Perm (Fin 4), σ 2 = 1 ∧
      ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (e.point i) (e.point j) (e.point k) :=
  ⟨e.place, ⟨e.place_two, e.counterclockwise⟩, fun τ hτ =>
    (place_eq_of_point_eq (e := FurtherTheory.arrangementOfOrder τ hτ.1 e.point hτ.2) (e' := e)
      rfl)⟩

/-- **The arrangements are the configurations in convex position**: four points carry one exactly
when none of them lies in the convex hull of the other three. -/
theorem exists_arrangement_iff (q : Fin 4 → ℂ) :
    (∃ e : ConvexArrangement, e.point = q) ↔ ∀ i, q i ∉ convexHull ℝ (q '' {i}ᶜ) := by
  have key : ConvexIndependent ℝ q ↔ ∀ i, q i ∉ convexHull ℝ (q '' {i}ᶜ) := by
    rw [convexIndependent_iff_notMem_convexHull_sdiff]
    refine ⟨fun h i => by simpa [Set.compl_eq_univ_sdiff] using h i Set.univ,
      fun h i t hi => h i (convexHull_mono (Set.image_mono fun x hx => hx.2) hi)⟩
  rw [← key]
  refine ⟨fun ⟨e, he⟩ => he ▸ e.convexIndependent, fun h => ?_⟩
  obtain ⟨σ, h₂, hσ⟩ := FurtherTheory.exists_counterclockwise_order h
  exact ⟨FurtherTheory.arrangementOfOrder σ h₂ q hσ, rfl⟩

/-- Every cyclic order of the four anyons is that of an arrangement, read in one way only. -/
theorem convexArrangement_complete (σ : Equiv.Perm (Fin 4)) :
    (∃ e : ConvexArrangement, ∃ r : Fin 4, ∀ i, e.place i = σ i + r) ∧
      ∀ (e e' : ConvexArrangement) (r r' : Fin 4), (∀ i, e.place i = σ i + r) →
        (∀ i, e'.place i = σ i + r') → e.place = e'.place := by
  refine ⟨⟨onArc (σ.trans (Equiv.addRight (1 - σ 2))) (add_sub_cancel _ _), 1 - σ 2, fun _ => rfl⟩,
    fun e e' r r' hr hr' => Equiv.ext fun i => ?_⟩
  rw [hr i, hr' i, add_left_cancel ((hr 2).symm.trans (e.place_two.trans
    (e'.place_two.symm.trans (hr' 2))))]

/-- Neighbouring places need no braid; longer segments are inverse products of generators, the
point at the far end moving first. -/
theorem segmentBraid_values :
    segmentBraid 4 0 1 = 1 ∧ segmentBraid 4 2 3 = 1 ∧
      segmentBraid 4 0 2 = (BraidGroup.σ 1)⁻¹ ∧ segmentBraid 4 1 3 = (BraidGroup.σ 2)⁻¹ ∧
      segmentBraid 4 0 3 = (BraidGroup.σ 1 * BraidGroup.σ 2)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [segmentBraid]

/-- The segment above: in a triangle whose corners at the places `0, 1, 2` run counterclockwise the
counterclockwise half twists `a, b, c` of the sides `01`, `12`, `02` satisfy `a b = b c = c a`. For
the curve below, `c = b a b⁻¹`, the products of neighbouring sides run the other way round. -/
theorem segmentBraid_triangle :
    let a : BraidGroup 4 := BraidGroup.σ 0
    let b : BraidGroup 4 := BraidGroup.σ 1
    let c : BraidGroup 4 := segmentBraid 4 0 2 * a * (segmentBraid 4 0 2)⁻¹
    a * b = b * c ∧ b * c = c * a := by
  intro a b c
  have h : a * b * a = b * a * b :=
    BraidGroup.σ_braid (show (0 : Fin (4 - 1)).val + 1 = (1 : Fin (4 - 1)).val from rfl)
  have hc : c = b⁻¹ * a * b := by
    simp [c, b, segmentBraid]
  constructor
  · rw [hc]; group
  · rw [hc]
    calc b * (b⁻¹ * a * b) = b⁻¹ * (b * a * b) := by group
      _ = b⁻¹ * a * b * a := by rw [← h]; group

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- Preparing computational anyons alone does nothing. -/
theorem prepare_anyon (b : C) [hb : Simple b] : prepare [Slot.anyon hb] = 𝟙 (b ⊗ 𝟙_ C) := by
  change b ◁ 𝟙 (𝟙_ C) = 𝟙 (b ⊗ 𝟙_ C)
  exact MonoidalCategory.whiskerLeft_id b _

/-- A pair is created from the vacuum in the state `coev / √d`. -/
theorem prepare_pair (p : UnitaryDual a) :
    prepare [.pair ‹Simple a› p] =
      (λ_ (𝟙_ C)).inv ≫ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ 𝟙_ C ≫
        (α_ a p.dual (𝟙_ C)).hom := by
  exact Category.id_comp _

/-- A morphism from the vacuum has trivial charge. -/
theorem creation_comp_chargeProj {X : C} (f : 𝟙_ C ⟶ X) :
    f ≫ chargeProj (SimpleClass.unit ℂ C) X = f := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  exact (cancel_epi e.hom).1 (by rw [← Category.assoc, comp_chargeProj])

/-- A prepared pair has total charge `1`, whatever stands to its right. -/
theorem prepare_comp_adjacentProj (p : UnitaryDual a) (l : List (Slot C)) :
    prepare (.pair ‹Simple a› p :: l) ≫
        adjacentProj (SimpleClass.unit ℂ C) 0 (a :: p.dual :: allCharges l) =
      prepare (.pair ‹Simple a› p :: l) ∧
    prepare (.pairDualFirst ‹Simple a› p :: l) ≫
        adjacentProj (SimpleClass.unit ℂ C) 0 (p.dual :: a :: allCharges l) =
      prepare (.pairDualFirst ‹Simple a› p :: l) := by
  constructor <;>
    dsimp only [prepare, adjacentProj, chargeTensor, allCharges, computationalCharges] <;>
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, creation_comp_chargeProj]

/-- The preparation is an isometry: the states of the pairs are normalised. -/
theorem prepare_isometry : ∀ (l : List (Slot C)), prepare l ≫ dagger (prepare l) = 𝟙 _
  | [] => by
    change 𝟙 (𝟙_ C) ≫ dagger (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [DaggerCategory.dagger_id, Category.id_comp]
  | .anyon (x := x) _ :: l => by
    change x ◁ prepare l ≫ dagger (x ◁ prepare l) = 𝟙 (x ⊗ chargeTensor (computationalCharges l))
    simp only [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
      prepare_isometry l, MonoidalCategory.whiskerLeft_id]
  | .pair (x := x) hx p :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have hc : ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ≫
        dagger ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) = 𝟙 (𝟙_ C) := by
      rw [DaggerCategory.dagger_smul, Linear.smul_comp, Linear.comp_smul,
        ChargeSanity.coev_loop, smul_smul, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (ChargeSanity.dim_pos p).le,
        inv_mul_cancel₀ (ChargeSanity.dim_pos p).ne', Complex.ofReal_one, one_smul]
    change (prepare l ≫ (λ_ _).inv ≫ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ _ ≫
        (α_ x p.dual _).hom) ≫ dagger (prepare l ≫ (λ_ _).inv ≫
          ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ chargeTensor (allCharges l) ≫
            (α_ x p.dual _).hom) = 𝟙 (chargeTensor (computationalCharges l))
    simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor_inv, IsUnitaryFusion.dagger_whiskerRight, Category.assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hc, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, prepare_isometry l]
  | .pairDualFirst (x := x) hx p :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have hc : ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') ≫
        dagger ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') = 𝟙 (𝟙_ C) := by
      rw [DaggerCategory.dagger_smul, Linear.smul_comp, Linear.comp_smul,
        ChargeSanity.coev'_loop, smul_smul, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (ChargeSanity.dim_pos p).le,
        inv_mul_cancel₀ (ChargeSanity.dim_pos p).ne', Complex.ofReal_one, one_smul]
    change (prepare l ≫ (λ_ _).inv ≫ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') ▷ _ ≫
        (α_ p.dual x _).hom) ≫ dagger (prepare l ≫ (λ_ _).inv ≫
          ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') ▷ chargeTensor (allCharges l) ≫
            (α_ p.dual x _).hom) = 𝟙 (chargeTensor (computationalCharges l))
    simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_leftUnitor_inv, IsUnitaryFusion.dagger_whiskerRight, Category.assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hc, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, prepare_isometry l]

variable [BraidedCategory C]

/-- Between two of four points the segment projection is taken at the lesser place. -/
theorem segmentProj_four (c : SimpleClass C) (x : Fin 4 → C) {i j : Fin 4} (h : i ≠ j) :
    segmentProj c x i j = curveProj c
      ((segmentBraid 4 (min i j).val (max i j).val, ⟨min (min i j).val 2, by omega⟩) :
        PairCurve 4) x := by
  have h' := Fin.val_ne_of_ne h
  have h₁ : (min i j).val = min i.val j.val := Fin.coe_min i j
  have h₂ : (max i j).val = max i.val j.val := Fin.coe_max i j
  have h₃ : min (min i.val j.val) 2 = min i.val j.val := by omega
  simp only [segmentProj, dif_neg h, h₁, h₂, h₃]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The exchange is the braiding of the two anyons, and the opposite one undoes it. -/
theorem exchange_values (a : C) :
    exchange a true = ((α_ a a (𝟙_ C)).inv ≫ (β_ a a).hom ▷ 𝟙_ C ≫ (α_ a a (𝟙_ C)).hom :
        chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (fun _ : Fin 2 => a)) ∧
      exchange a true ≫ exchange a false = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · have e : lineAction (chargeObj fun _ : Fin 2 => a) 2 (BraidGroup.σ 0)
        ⟨⟨List.ofFn fun _ : Fin 2 => a, List.length_ofFn⟩, 𝟙 _⟩ =
        crossPerm (chargeObj fun _ : Fin 2 => a) 2 0
          ⟨⟨List.ofFn fun _ : Fin 2 => a, List.length_ofFn⟩, 𝟙 _⟩ := by
      unfold lineAction
      rw [BraidGroup.lift_σ]
      rfl
    rw [lineAction_mk _ (fun _ : Fin 2 => a) (fun _ => a) (fun _ => rfl),
      Category.id_comp] at e
    refine ((eq_of_heq (Sigma.mk.inj_iff.1 e).2)).trans ?_
    exact Category.id_comp _
  · unfold exchange
    simp only [if_true, Bool.false_eq_true, if_false]
    exact braidMor_comp_inv _ _ _ _ _

/-- The segment projection does not depend on the order of its two ends. -/
theorem segmentProj_symm {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N) :
    segmentProj c x i j = segmentProj c x j i := by
  unfold segmentProj
  by_cases h : i = j
  · subst h; rfl
  · rw [dif_neg h, dif_neg (Ne.symm h)]
    simp only [min_comm i.val j.val, max_comm i.val j.val]

/-- For neighbouring places the segment projection is `Π_c^(12)` at these places: the projection
of the two anyons tensored with the identities of the others. -/
theorem segmentProj_neighbours {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N)
    (h : j.val = i.val + 1) : segmentProj c x i j = adjacentProj c i.val (List.ofFn x) := by
  have hne : i ≠ j := fun e => by subst e; omega
  have hmin : min i.val j.val = i.val := by omega
  have hmax : max i.val j.val = j.val := by omega
  have hb : segmentBraid N i.val j.val = 1 := by
    simp [segmentBraid, h]
  unfold segmentProj
  rw [dif_neg hne]
  simp only [hmin, hmax, hb]
  exact (PointsSanity.curveProj_idempotent c ((1, ⟨i.val, by omega⟩) : PairCurve N) x).2

/-- The braid that moves the first of four points on a convex arc above the others to the end, so
that the four points are read from the second one: the place `k` becomes `k - 1`. -/
def readFromNext : BraidGroup 4 :=
  (BraidGroup.σ (0 : Fin (4 - 1)) * BraidGroup.σ (1 : Fin (4 - 1)) *
    BraidGroup.σ (2 : Fin (4 - 1)))⁻¹

/-- It moves every point one place back, the first to the last place. -/
theorem toPerm_readFromNext (k : Fin 4) :
    BraidGroup.toPerm 4 readFromNext k = k - 1 := by
  simp only [readFromNext, map_inv, map_mul, BraidGroup.toPerm, BraidGroup.lift_σ]
  revert k
  decide

/-- The source's combined state: the normalised cup `|ā, a; 0⟩₂₃`, the coevaluation divided by `√d`,
stands between the two computational anyons. -/
theorem createPair_between (p : UnitaryDual a) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    createPair p 2 ψ = ψ ≫ y ◁
      ((a ◁ Measurement.pairFirst ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') (a ⊗ 𝟙_ C) :
        chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p)) ▷ z) :=
  congrArg (fun f => ψ ≫ y ◁ (f ▷ z)) (pairInRow_values p).2.1

/-- On the first two places it is the cup `|a, ā; 0⟩₁₂` in front of the two other anyons. -/
theorem createPair_front (p : UnitaryDual a) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    createPair p 0 ψ = ψ ≫ y ◁
      ((Measurement.pairFirst ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) (a ⊗ (a ⊗ 𝟙_ C)) :
        chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p)) ▷ z) :=
  congrArg (fun f => ψ ≫ y ◁ (f ▷ z)) (pairInRow_values p).1

/-- On the places `1` and `3` the cup passes behind the anyon in between: its `a` crosses it
clockwise. -/
theorem createPair_behind (p : UnitaryDual a) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    createPair p 3 ψ = createPair p 2 ψ ≫ y ◁
      ((a ◁ p.dual ◁ Measurement.atFirst (β_ a a).inv (𝟙_ C) :
        chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) ▷ z) := by
  obtain ⟨-, h₂, h₃⟩ := pairInRow_values p
  have key : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (χ : t ⟶ y ⊗ (X ⊗ z)),
      χ ≫ y ◁ ((f ≫ g) ▷ z) = (χ ≫ y ◁ (f ▷ z)) ≫ y ◁ (g ▷ z) := by
    intro X Y Z f g χ
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg (fun f => ψ ≫ y ◁ (f ▷ z)) (h₃.trans ?_)).trans (key (pairInRow p 2) _ ψ)
  rw [h₂]; rfl

/-- The combined state is linear in the old one and takes no notice of what happens to the total
charge and to the further anyons. -/
theorem createPair_natural (p : UnitaryDual a) (j : Fin 4) {t t' y y' z z' : C}
    (ψ χ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) (r : ℂ) (f : t' ⟶ t) (g : y ⟶ y')
    (h : z ⟶ z') :
    createPair p j (r • ψ + χ) = r • createPair p j ψ + createPair p j χ ∧
      createPair p j (f ≫ ψ ≫ (g ⊗ₘ (chargeObj (fun _ : Fin 2 => a) ◁ h))) =
        f ≫ createPair p j ψ ≫ (g ⊗ₘ (chargeObj (rowCharges p) ◁ h)) := by
  constructor
  · change (r • ψ + χ) ≫ y ◁ (pairInRow p j ▷ z) =
      r • (ψ ≫ y ◁ (pairInRow p j ▷ z)) + χ ≫ y ◁ (pairInRow p j ▷ z)
    rw [Preadditive.add_comp, Linear.smul_comp]
  · change (f ≫ ψ ≫ _) ≫ y' ◁ (pairInRow p j ▷ z') = f ≫ (ψ ≫ y ◁ (pairInRow p j ▷ z)) ≫ _
    generalize pairInRow p j = F
    simp only [Category.assoc]
    congr 2
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]

/-- The choice of the dual is harmless: any two differ by an isometry of the charge `ā`, and so do
the source's combined states. -/
theorem createPair_dual (p p' : UnitaryDual a) :
    ∃ g : p.dual ⟶ p'.dual, g ≫ dagger g = 𝟙 p.dual ∧
      ∀ {t y z : C} (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)),
        createPair p' 2 ψ = createPair p 2 ψ ≫ y ◁ ((a ◁ g ▷ (a ⊗ (a ⊗ 𝟙_ C)) :
          chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p')) ▷ z) := by
  obtain ⟨g, hg, hw⟩ := exists_isometry_unitPair' p p'
  refine ⟨g, hg, fun {t y z} ψ => ?_⟩
  have key : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (χ : t ⟶ y ⊗ (X ⊗ z)),
      χ ≫ y ◁ ((f ≫ g) ▷ z) = (χ ≫ y ◁ (f ▷ z)) ≫ y ◁ (g ▷ z) := by
    intro X Y Z f g χ
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h : pairInRow p' 2 = pairInRow p 2 ≫ (a ◁ g ▷ (a ⊗ (a ⊗ 𝟙_ C)) :
      chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p')) := by
    have e : ∀ X : C, Measurement.pairFirst (p.unitPair' ≫ g ▷ a) X =
        Measurement.pairFirst p.unitPair' X ≫ g ▷ (a ⊗ X) := fun X => by
      simp [Measurement.pairFirst, comp_whiskerRight, Category.assoc]
    rw [(pairInRow_values p).2.1, (pairInRow_values p').2.1, hw, e]
    exact MonoidalCategory.whiskerLeft_comp _ _ _
  exact (congrArg (fun f => ψ ≫ y ◁ (f ▷ z)) h).trans (key _ _ ψ)

/-- The projections along a segment of all outcomes are orthogonal, idempotent and add up to the
identity. -/
theorem segmentProj_complete [Fintype (SimpleClass C)] {N : ℕ} (x : Fin N → C) {i j : Fin N}
    (hij : i ≠ j) (c c' : SimpleClass C) (hc : c ≠ c') :
    segmentProj c x i j ≫ segmentProj c x i j = segmentProj c x i j ∧
      segmentProj c x i j ≫ segmentProj c' x i j = 0 ∧
      ∑ z, segmentProj z x i j = 𝟙 _ := by
  simp only [segmentProj, dif_neg hij]
  refine ⟨(PointsSanity.curveProj_idempotent _ _ _).1, ?_, PointsSanity.sum_curveProj _ _⟩
  unfold curveProj
  simp only [Category.assoc]
  rw [reassoc_of% braidMor_comp_inv _ _ x (fun _ => rfl) (fun k => by simp [map_inv]),
    reassoc_of% PointsSanity.adjacentProj_comp_of_ne hc, Limits.zero_comp, Limits.comp_zero]

/-- The effects of all outcomes of one measurement beside other anyons add up to the state. -/
theorem sum_segmentEffect [Fintype (SimpleClass C)] [MonoidalPreadditive C] {N : ℕ}
    (x : Fin N → C) {i j : Fin N} (hij : i ≠ j) {t y z : C} (φ : t ⟶ y ⊗ (chargeObj x ⊗ z)) :
    ∑ c, segmentEffect c x i j φ = φ := by
  simp only [segmentEffect, ← Preadditive.comp_sum]
  rw [← whiskerLeft_sum, ← sum_whiskerRight,
    show ∑ c, segmentProj c x i j = 𝟙 _ by
      simp only [segmentProj, dif_neg hij]; exact PointsSanity.sum_curveProj _ _,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The effect keeps the states that have the outcome and kills the others. -/
theorem segmentEffect_segmentEffect [Fintype (SimpleClass C)] [MonoidalPreadditive C] {N : ℕ}
    (x : Fin N → C) {i j : Fin N}
    (hij : i ≠ j) {c c' : SimpleClass C} (hc : c ≠ c') {t y z : C}
    (φ : t ⟶ y ⊗ (chargeObj x ⊗ z)) :
    segmentEffect c x i j (segmentEffect c x i j φ) = segmentEffect c x i j φ ∧
      segmentEffect c' x i j (segmentEffect c x i j φ) = 0 := by
  simp only [segmentEffect, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight]
  rw [(segmentProj_complete x hij c c' hc).1, (segmentProj_complete x hij c c' hc).2.1]
  simp

/-- The three anyons of teleportation as anyons on the line. -/
def threeStrands (p : UnitaryDual a) :
    a ⊗ (p.dual ⊗ a) ≅ chargeObj ![a, p.dual, a] ⊗ 𝟙_ C :=
  whiskerLeftIso a (whiskerLeftIso p.dual (ρ_ a).symm) ≪≫ (ρ_ _).symm

/-- On the three anyons of teleportation the effect at the first two places is the projection of
`A B`, and on `φ_in` its vacuum outcome is `φ_out / d`. -/
theorem segmentEffect_teleport (p : UnitaryDual a) {t y : C} (c : SimpleClass C) :
    (∀ φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)),
      segmentEffect c ![a, p.dual, a] 0 1 (φ ≫ y ◁ (threeStrands p).hom) =
        teleportPairProj p true c φ ≫ y ◁ (threeStrands p).hom) ∧
      ∀ ψ : t ⟶ y ⊗ a,
        segmentEffect (SimpleClass.unit ℂ C) ![a, p.dual, a] 0 1
            (teleportState p false ψ ≫ y ◁ (threeStrands p).hom) =
          (((p.dim⁻¹ : ℝ) : ℂ) • teleportState p true ψ) ≫ y ◁ (threeStrands p).hom := by
  have h : ∀ (d : SimpleClass C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
      segmentEffect d ![a, p.dual, a] 0 1 (φ ≫ y ◁ (threeStrands p).hom) =
        teleportPairProj p true d φ ≫ y ◁ (threeStrands p).hom := fun d φ => by
    have hs : segmentProj d ![a, p.dual, a] 0 1 = adjacentProj d 0 [a, p.dual, a] :=
      segmentProj_neighbours d ![a, p.dual, a] 0 1 rfl
    simp only [segmentEffect, teleportPairProj, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    rw [hs]
    change (a ◁ p.dual ◁ (ρ_ a).inv ≫ (ρ_ _).inv) ≫
        ((α_ a p.dual (a ⊗ 𝟙_ C)).inv ≫ chargeProj d (a ⊗ p.dual) ▷ (a ⊗ 𝟙_ C) ≫
          (α_ a p.dual (a ⊗ 𝟙_ C)).hom) ▷ 𝟙_ C =
      (α_ a p.dual a).inv ≫ chargeProj d (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom ≫
        a ◁ p.dual ◁ (ρ_ a).inv ≫ (ρ_ _).inv
    monoidal
  exact ⟨h c, fun ψ => by rw [h, teleportPairProj_input_vacuum]⟩

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Measurement (atFirst pairFirst)
open Braid (BraidGroup)
open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau
  Fib.isUnitaryBraidedFusion

/-- The prepared pair of Fibonacci anyons is a unit state. -/
theorem fibonacci_prepare_isometry : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    prepare [Slot.pairDualFirst inferInstance p] ≫
      dagger (prepare [Slot.pairDualFirst inferInstance p]) = 𝟙 _ :=
  fun p => prepare_isometry [Slot.pairDualFirst inferInstance p]

/-- The outcomes of one measurement of two Fibonacci vacua beside vacua add up to the state. -/
theorem fibonacci_sum_segmentEffect : ∀ [Fintype (SimpleClass (Fib complexDatum))],
    ∑ c, segmentEffect c (fun _ : Fin 2 => 𝟙_ (Fib complexDatum)) 0 1
        (𝟙 (𝟙_ _ ⊗ (chargeObj (fun _ : Fin 2 => 𝟙_ (Fib complexDatum)) ⊗ 𝟙_ _))) = 𝟙 _ := by
  intro _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
  exact sum_segmentEffect _ (by decide) _

/-- A place spans no segment with itself: there every outcome has the stated default `0`. -/
theorem fibonacci_segmentEffect_self : ∀ c : SimpleClass (Fib complexDatum),
    segmentEffect c (fun _ : Fin 2 => 𝟙_ (Fib complexDatum)) 0 0
        (𝟙 (𝟙_ _ ⊗ (chargeObj (fun _ : Fin 2 => 𝟙_ (Fib complexDatum)) ⊗ 𝟙_ _))) = 0 := by
  intro c
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
  simp [segmentEffect, segmentProj]

/-- A pair of Fibonacci anyons between the computational ones is not in the vacuum of the segment
from its `ā` to the computational anyon beyond its `a`. -/
theorem fibonacci_segmentProj_ne : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    pairInRow p 2 ≫ segmentProj (SimpleClass.unit ℂ (Fib complexDatum)) (rowCharges p) 1 3 ≠
      pairInRow p 2 :=
  fun p => pairInRow_comp_segmentProj_ne p Fib.braiding_tau_ne_smul

/-- The side matters: for Fibonacci anyons the projection of the segment from the second anyon to
the fourth, which passes behind the third, is not that of the curve in front of the third. -/
theorem fibonacci_segmentProj_side : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    segmentProj (SimpleClass.unit ℂ (Fib complexDatum)) (rowCharges p) 1 3 ≠
      curveProj (SimpleClass.unit ℂ (Fib complexDatum))
        ((BraidGroup.σ (2 : Fin 3), (1 : Fin 3)) : PairCurve 4) (rowCharges p) :=
  fun p => segmentProj_ne_curveProj_below p Fib.braiding_tau_sq_ne_smul

/-- Two morphisms that agree between two copies of the unit agree. -/
theorem eq_of_whisker_unit {D : Type*} [Category D] [MonoidalCategory D] {X Y : D}
    {f g : X ⟶ Y} (h : 𝟙_ D ◁ (f ▷ 𝟙_ D) = 𝟙_ D ◁ (g ▷ 𝟙_ D)) : f = g :=
  (MonoidalCategory.whiskerRight_iff f g).1 ((MonoidalCategory.whiskerLeft_iff _ _).1 h)

/-- Where the pair is put matters: with the pair of Fibonacci anyons on the second and third places
the combined state is another one than with the pair on the second and fourth. -/
theorem fibonacci_createPair_depends : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    createPair p 2 (𝟙 (𝟙_ _ ⊗ (chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1) ⊗
        𝟙_ (Fib complexDatum)))) ≠ createPair p 3 (𝟙 _) := fun p h => by
  have h' : pairInRow p 2 = pairInRow p 3 :=
    eq_of_whisker_unit ((Category.id_comp _).symm.trans (h.trans (Category.id_comp _)))
  exact fibonacci_segmentProj_ne p (by rw [h', pairInRow_comp_segmentProj p (by decide)])

/-- The half twist of two Fibonacci anyons is their braiding. -/
theorem fibonacci_exchange :
    exchange (Fib.obj complexDatum 1) true =
      (atFirst (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom (𝟙_ _) :
        chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1) ⟶
          chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1)) :=
  (exchange_values (Fib.obj complexDatum 1)).1

section Model

open PointedModel

attribute [local instance] uniqueLine uniqueUnit uniqueTensor

/-- The charges of the four points in the pointed model. -/
theorem pointedModel_rowCharges :
    rowCharges (lineDual g₁) = lines ![g₁, g₁⁻¹, g₁, g₁] := by
  funext i
  fin_cases i <;> rfl

/-- The segment braid from the place `i` to a later place `j` fixes `i` and puts the place
`i + 1` at `j`. -/
theorem toPerm_segmentBraid : ∀ (i j : Fin 4) (h : i.val < j.val),
    BraidGroup.toPerm 4 (segmentBraid 4 i.val j.val) i = i ∧
      BraidGroup.toPerm 4 (segmentBraid 4 i.val j.val) ⟨i.val + 1, by omega⟩ = j := by
  intro i j h
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;>
    rw [FurtherTheory.toPerm_segmentBraid j.val h j.isLt]
  · exact if_pos (Or.inl le_rfl)
  · rw [if_neg (by simp; omega), if_pos rfl]

/-- In the pointed model two of the four lines have the product of their charges as total charge,
for certain. -/
theorem pointedModel_segmentProj (z : Z4) {i j : Fin 4} (h : i ≠ j) :
    segmentProj (SimpleClass.mk (δ z)) (rowCharges (lineDual g₁)) i j =
      if ![g₁, g₁⁻¹, g₁, g₁] i * ![g₁, g₁⁻¹, g₁, g₁] j = z then 𝟙 _ else 0 := by
  have hlt : (min i j).val < (max i j).val := Fin.lt_def.1 (min_lt_max.2 h)
  obtain ⟨h₁, h₂⟩ := toPerm_segmentBraid (min i j) (max i j) hlt
  have h3 : min (min i j).val 2 = (min i j).val := by omega
  rw [segmentProj_four _ _ h, pointedModel_rowCharges]
  simp only [curveProj_lines, h3, Fin.eta, h₁, h₂]
  rcases le_total i j with h' | h'
  · rw [min_eq_left h', max_eq_right h']
  · rw [min_eq_right h', max_eq_left h', mul_comm]

/-- In the pointed model the exchange of the two computational anyons is `i`. -/
theorem pointedModel_exchange : exchange (δ g₁) true = Complex.I • 𝟙 _ := by
  obtain ⟨h', hb⟩ := braidMor_σ (0 : Fin (2 - 1)) (fun _ : Fin 2 => δ g₁) (fun _ => δ g₁)
    (fun _ => rfl)
  change braidMor (BraidGroup.σ 0) _ _ _ = _
  rw [hb]
  change ((α_ (δ g₁) (δ g₁) (𝟙_ A4)).inv ≫ (β_ (δ g₁) (δ g₁)).hom ▷ 𝟙_ A4 ≫
      (α_ (δ g₁) (δ g₁) (𝟙_ A4)).hom) ≫ 𝟙 _ = Complex.I • 𝟙 (δ g₁ ⊗ (δ g₁ ⊗ 𝟙_ A4))
  refine val_ext ?_
  rw [val_comp, val_comp, val_comp, val_whiskerRight, val_braiding, val_smul, val_id,
    val_associator.1, val_associator.2, mul_one, mul_one, one_mul, mul_one]
  exact exch_g₁

/-- A line has dimension `1`. -/
theorem dim_lineDual (g : Z4) : (lineDual g).dim = 1 := by
  have h : ((lineDual g).dim : ℂ) = 1 := by
    have e : val (create g g⁻¹ (mul_inv_cancel g) ≫ dagger (create g g⁻¹ (mul_inv_cancel g))) =
        val (((lineDual g).dim : ℂ) • 𝟙 (𝟙_ A4)) :=
      congrArg val (ChargeSanity.coev_loop (lineDual g))
    rw [val_smul, val_id, mul_one, val_comp, val_dagger, val_create] at e
    simpa using e.symm
  exact_mod_cast h

/-- The two computational anyons of charge `g₁`. -/
noncomputable abbrev twoLines : A4 := δ g₁ ⊗ (δ g₁ ⊗ 𝟙_ A4)

/-- The row of charges `g₁`, `g₁⁻¹`, `g₁`, `g₁`. -/
noncomputable abbrev fourLines : A4 := δ g₁ ⊗ (δ g₁⁻¹ ⊗ twoLines)

/-- The inverse half twist of two lines of charge `g₁` has value `-i`. -/
theorem val_exchange_false :
    val (X := twoLines) (Y := twoLines) (exchange (δ g₁) false) = -Complex.I := by
  have hc := congrArg (val (X := twoLines) (Y := twoLines)) (exchange_values (δ g₁)).2
  rw [(exchange_values (δ g₁)).1] at hc
  have hc' := (val_comp (X := twoLines) (Y := twoLines) (Z := twoLines) _ _).symm.trans
    (hc.trans (val_id (X := twoLines)))
  have ht : val (X := twoLines) (Y := twoLines) ((α_ (δ g₁) (δ g₁) (𝟙_ A4)).inv ≫
      (β_ (δ g₁) (δ g₁)).hom ▷ 𝟙_ A4 ≫ (α_ (δ g₁) (δ g₁) (𝟙_ A4)).hom) = Complex.I := by
    simp only [val_comp, val_whiskerRight, val_braiding, val_associator.1,
      val_associator.2, one_mul, mul_one]
    exact exch_g₁
  have hI : Complex.I * val (X := twoLines) (Y := twoLines) (exchange (δ g₁) false) = 1 :=
    (congrArg (· * _) ht.symm).trans hc'
  rw [← Complex.inv_I]
  exact eq_inv_of_mul_eq_one_right hI

/-- Adding a pair of lines between the two others or in front of them has amplitude `1`, and `-i`
when its second line passes behind one of them, by one inverse crossing. -/
theorem pointedModel_pairInRow (j : Fin 4) :
    val (X := twoLines) (Y := fourLines) (pairInRow (lineDual g₁) j) =
      if j = 3 then -Complex.I else 1 := by
  obtain ⟨v0, v2, v3⟩ := pairInRow_values (lineDual g₁)
  have hd := dim_lineDual g₁
  have h2 : val (X := twoLines) (Y := fourLines)
      (δ g₁ ◁ pairFirst (lineDual g₁).unitPair' (δ g₁ ⊗ 𝟙_ A4)) = 1 := by
    change val (X := twoLines) (Y := fourLines) (δ g₁ ◁ ((λ_ (δ g₁ ⊗ 𝟙_ A4)).inv ≫
      ((((Real.sqrt (lineDual g₁).dim)⁻¹ : ℝ) : ℂ) • create g₁⁻¹ g₁ (inv_mul_cancel g₁)) ▷
        (δ g₁ ⊗ 𝟙_ A4) ≫ (α_ (δ g₁⁻¹) (δ g₁) (δ g₁ ⊗ 𝟙_ A4)).hom)) = 1
    simp only [val_comp, val_leftUnitor.2, val_whiskerRight, val_whiskerLeft, val_smul,
      val_create, val_associator.1, hd, Real.sqrt_one, inv_one, Complex.ofReal_one, mul_one]
  fin_cases j
  · refine (congrArg (val (X := twoLines) (Y := fourLines)) v0).trans ?_
    change val (X := twoLines) (Y := fourLines) ((λ_ twoLines).inv ≫
      ((((Real.sqrt (lineDual g₁).dim)⁻¹ : ℝ) : ℂ) • create g₁ g₁⁻¹ (mul_inv_cancel g₁)) ▷
        twoLines ≫ (α_ (δ g₁) (δ g₁⁻¹) twoLines).hom) = 1
    simp only [val_comp, val_leftUnitor.2, val_whiskerRight, val_smul, val_create,
      val_associator.1, hd, Real.sqrt_one, inv_one, Complex.ofReal_one, mul_one]
  · exact (congrArg (val (X := twoLines) (Y := fourLines)) v2).trans h2
  · exact (congrArg (val (X := twoLines) (Y := fourLines)) v2).trans h2
  · refine (congrArg (val (X := twoLines) (Y := fourLines)) v3).trans
      ((val_comp (X := twoLines) (Y := fourLines) (Z := fourLines) _ _).trans ?_)
    refine (congrArg (· * _) h2).trans ((one_mul _).trans ?_)
    refine (val_whiskerLeft (X := δ g₁) (Y := δ g₁⁻¹ ⊗ twoLines) (Z := δ g₁⁻¹ ⊗ twoLines) _).trans
      ((val_whiskerLeft (X := δ g₁⁻¹) (Y := twoLines) (Z := twoLines) _).trans ?_)
    exact (congrArg (val (X := twoLines) (Y := twoLines))
      (Anyon.exchange_values (δ g₁)).2).symm.trans val_exchange_false

/-- So the amplitude of a state of lines is unchanged in the source's combined state, and multiplied
by `-i` if the pair passes behind an anyon; for the place `1`, which the pair leaves to its first
line, the value is that for `2`. -/
theorem pointedModel_createPair {t y z : A4} [Unique t.ι] [Unique y.ι] [Unique z.ι]
    (ψ : t ⟶ y ⊗ (twoLines ⊗ z)) (j : Fin 4) :
    val (X := t) (Y := y ⊗ (fourLines ⊗ z)) (createPair (lineDual g₁) j ψ) =
      val ψ * if j = 3 then -Complex.I else 1 := by
  rw [← pointedModel_pairInRow j]
  exact (val_comp (X := t) (Y := y ⊗ (twoLines ⊗ z)) (Z := y ⊗ (fourLines ⊗ z)) _ _).trans
    (congrArg (val ψ * ·)
      ((val_whiskerLeft (X := y) (Y := twoLines ⊗ z) (Z := fourLines ⊗ z) _).trans
        (val_whiskerRight (X := z) (Y := twoLines) (Z := fourLines) _)))

/-- Measured beside the vacuum, the state with an added pair of lines keeps its non-zero value
for the certain outcome, the vacuum at `p₃`, `p₁` and `g₁²` at `p₁`, `p₂`, and is killed by the
vacuum outcome at `p₁`, `p₂`. -/
theorem pointedModel_segmentEffect (e : ConvexArrangement) :
    let φ := createPair (lineDual g₁) (e.place 3)
      (𝟙 (𝟙_ A4 ⊗ (chargeObj (fun _ : Fin 2 => δ g₁) ⊗ 𝟙_ A4)))
    segmentEffect (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 2) (e.place 0) φ = φ ∧
      segmentEffect (SimpleClass.mk (δ (g₁ ^ 2))) (rowCharges (lineDual g₁)) (e.place 0)
        (e.place 1) φ = φ ∧
      segmentEffect (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 0)
        (e.place 1) φ = 0 ∧
      φ ≠ 0 := by
  intro φ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A4)
  have hc : ∀ σ : Equiv.Perm (Fin 4), σ 2 = 1 →
      ![g₁, g₁⁻¹, g₁, g₁] (σ 2) * ![g₁, g₁⁻¹, g₁, g₁] (σ 0) = 1 ∧
        ![g₁, g₁⁻¹, g₁, g₁] (σ 0) * ![g₁, g₁⁻¹, g₁, g₁] (σ 1) = g₁ ^ 2 := by decide
  obtain ⟨h₂₀, h₀₁⟩ := hc e.place e.place_two
  have hne : ∀ {i j : Fin 4}, i ≠ j → e.place i ≠ e.place j := fun h => e.place.injective.ne h
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · rw [segmentEffect, pointedModel_segmentProj _ (hne (by decide)),
      if_pos h₂₀]
    simp
  · rw [segmentEffect, pointedModel_segmentProj _ (hne (by decide)),
      if_pos h₀₁]
    simp
  · rw [segmentEffect, pointedModel_segmentProj _ (hne (by decide)),
      h₀₁, if_neg (by decide)]
    simp
  · have hφ := pointedModel_createPair (y := 𝟙_ A4) (z := 𝟙_ A4)
      (𝟙 (𝟙_ A4 ⊗ (twoLines ⊗ 𝟙_ A4))) (e.place 3)
    rw [val_id, one_mul] at hφ
    have hv : (if e.place 3 = 3 then -Complex.I else 1) = 0 :=
      hφ.symm.trans (congrArg (val (X := 𝟙_ A4 ⊗ (twoLines ⊗ 𝟙_ A4))
        (Y := 𝟙_ A4 ⊗ (fourLines ⊗ 𝟙_ A4))) h)
    split_ifs at hv <;> simp_all [Complex.I_ne_zero]

end Model

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]

/-- The opposite exchange is the adjoint: `R⁻¹ = R†`. -/
theorem dagger_exchange (a : C) : dagger (exchange a true) = exchange a false := by
  unfold exchange
  simp only [if_true, Bool.false_eq_true, if_false]
  exact dagger_braidMor _ _ _ _ _

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

section Rotation

/-- It carries the half twist of every segment to that of the segment of the shifted places. -/
theorem halfTwist_readFromNext {i j : Fin 4} (h : i < j) :
    readFromNext * segmentBraid 4 i.val j.val *
        BraidGroup.σ (⟨i.val, by omega⟩ : Fin (4 - 1)) *
        (readFromNext * segmentBraid 4 i.val j.val)⁻¹ =
      segmentBraid 4 (min (i - 1) (j - 1)).val (max (i - 1) (j - 1)).val *
        BraidGroup.σ (⟨min (min (i - 1) (j - 1)).val 2, by omega⟩ : Fin (4 - 1)) *
        (segmentBraid 4 (min (i - 1) (j - 1)).val (max (i - 1) (j - 1)).val)⁻¹ := by
  have hab : ∀ m n : Fin (4 - 1), m.val + 1 = n.val →
      BraidGroup.σ m * BraidGroup.σ n * BraidGroup.σ m =
        BraidGroup.σ n * BraidGroup.σ m * BraidGroup.σ n := fun m n e => BraidGroup.σ_braid e
  set a : BraidGroup 4 := BraidGroup.σ (0 : Fin (4 - 1))
  set b : BraidGroup 4 := BraidGroup.σ (1 : Fin (4 - 1))
  set c : BraidGroup 4 := BraidGroup.σ (2 : Fin (4 - 1))
  have hr : readFromNext = (a * b * c)⁻¹ := rfl
  have h1 : a * b * a = b * a * b := hab 0 1 rfl
  have h2 : b * c * b = c * b * c := hab 1 2 rfl
  have h3 : a * c = c * a := BraidGroup.σ_comm le_rfl
  have hb : b * (a * b * c) = a * b * c * a := by
    calc b * (a * b * c) = (b * a * b) * c := by group
      _ = a * b * (a * c) := by rw [← h1]; group
      _ = a * b * c * a := by rw [h3]; group
  have hc : c * (a * b * c) = a * b * c * b := by
    calc c * (a * b * c) = (c * a) * b * c := by group
      _ = a * (c * b * c) := by rw [← h3]; group
      _ = a * b * c * b := by rw [← h2]; group
  have eb : readFromNext * b * readFromNext⁻¹ = a := by
    rw [hr, inv_inv, mul_assoc, hb, inv_mul_cancel_left]
  have ec : readFromNext * c * readFromNext⁻¹ = b := by
    rw [hr, inv_inv, mul_assoc, hc, inv_mul_cancel_left]
  have ea : readFromNext * a * readFromNext⁻¹ = c⁻¹ * b⁻¹ * a * b * c := by rw [hr]; group
  have e02 : readFromNext * (b⁻¹ * a * b) * readFromNext⁻¹ = c⁻¹ * b * c := by
    calc readFromNext * (b⁻¹ * a * b) * readFromNext⁻¹ =
          (readFromNext * b * readFromNext⁻¹)⁻¹ * (readFromNext * a * readFromNext⁻¹) *
            (readFromNext * b * readFromNext⁻¹) := by group
      _ = a⁻¹ * c⁻¹ * b⁻¹ * a * b * (c * a) := by rw [eb, ea]; group
      _ = (c * a)⁻¹ * b⁻¹ * (a * b * a) * c := by rw [mul_inv_rev c a, ← h3]; group
      _ = c⁻¹ * b * c := by rw [h1, ← h3, mul_inv_rev a c]; group
  have e03 : readFromNext * (c⁻¹ * b⁻¹ * a * b * c) * readFromNext⁻¹ = c := by
    calc readFromNext * (c⁻¹ * b⁻¹ * a * b * c) * readFromNext⁻¹ =
          (readFromNext * c * readFromNext⁻¹)⁻¹ *
            (readFromNext * (b⁻¹ * a * b) * readFromNext⁻¹) *
            (readFromNext * c * readFromNext⁻¹) := by group
      _ = b⁻¹ * c⁻¹ * (b * c * b) := by rw [ec, e02]; group
      _ = c := by rw [h2]; group
  obtain ⟨s01, s23, s02, s13, s03⟩ := segmentBraid_values
  have s12 : segmentBraid 4 1 2 = 1 := by simp [segmentBraid]
  have key : ∀ g s g' : BraidGroup 4,
      readFromNext * (g * s * g⁻¹) * readFromNext⁻¹ = g' →
        readFromNext * g * s * (readFromNext * g)⁻¹ = g' := by
    rintro g s g' rfl
    group
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 0 1 * a * (segmentBraid 4 0 1)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 0 3 * a * (segmentBraid 4 0 3)⁻¹
    rw [s01, s03, inv_one, mul_one, one_mul, ea]
    group
    rfl
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 0 2 * a * (segmentBraid 4 0 2)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 1 3 * b * (segmentBraid 4 1 3)⁻¹
    rw [s02, s13, inv_inv, inv_inv]
    exact e02
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 0 3 * a * (segmentBraid 4 0 3)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 2 3 * c * (segmentBraid 4 2 3)⁻¹
    rw [s03, s23, inv_one, mul_one, one_mul, inv_inv]
    refine Eq.trans ?_ e03
    group
    rfl
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 1 2 * b * (segmentBraid 4 1 2)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 0 1 * a * (segmentBraid 4 0 1)⁻¹
    simpa [s12, s01] using eb
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 1 3 * b * (segmentBraid 4 1 3)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 0 2 * a * (segmentBraid 4 0 2)⁻¹
    rw [s13, s02, inv_inv, inv_inv]
    calc readFromNext * (c⁻¹ * b * c) * readFromNext⁻¹ =
          (readFromNext * c * readFromNext⁻¹)⁻¹ * (readFromNext * b * readFromNext⁻¹) *
            (readFromNext * c * readFromNext⁻¹) := by group
      _ = b⁻¹ * a * b := by rw [eb, ec]
  · refine key _ _ _ ?_
    change readFromNext * (segmentBraid 4 2 3 * c * (segmentBraid 4 2 3)⁻¹) * readFromNext⁻¹ =
      segmentBraid 4 1 2 * b * (segmentBraid 4 1 2)⁻¹
    simpa [s12, s23] using ec

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [BraidedCategory C]

/-- Reading the four points from the next one changes no measurement: every segment goes to the
segment of the shifted places, neighbours round the polygon to neighbours. -/
theorem segmentProj_readFromNext (z : SimpleClass C) (x : Fin 4 → C) {i j : Fin 4} (h : i ≠ j) :
    segmentProj z x i j ≫ braidMor readFromNext x (fun k => x (k + 1))
        (fun k => by simp [toPerm_readFromNext]) =
      braidMor readFromNext x (fun k => x (k + 1)) (fun k => by simp [toPerm_readFromNext]) ≫
        segmentProj z (fun k => x (k + 1)) (i - 1) (j - 1) := by
  wlog hij : i < j generalizing i j
  · rw [segmentProj_symm z x i j, segmentProj_symm z _ (i - 1) (j - 1)]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm)
  have h' : i - 1 ≠ j - 1 := fun e => h (sub_left_injective e)
  have hi : (⟨min (min i j).val 2, by omega⟩ : Fin (4 - 1)) = ⟨i.val, by omega⟩ := by
    refine Fin.ext ?_
    simp only [min_eq_left hij.le]
    omega
  rw [segmentProj_four z x h, segmentProj_four z _ h', hi, min_eq_left hij.le,
    max_eq_right hij.le]
  refine (curveProj_comp_braidMor z readFromNext
    ((segmentBraid 4 i.val j.val, ⟨i.val, by omega⟩) : PairCurve 4) x _ _).trans ?_
  refine congrArg (fun f => braidMor readFromNext x (fun k => x (k + 1)) _ ≫ f) ?_
  exact curveProj_eq_of_halfTwist_eq (halfTwist_readFromNext hij) z _

end Rotation

section Projector

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {a : C} [Simple a]

/-- The pair drops out of `v† ∘ u` for two combined states. -/
theorem createPair_comp_dagger (p : UnitaryDual a) (j : Fin 4) {t y z : C}
    (u v : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    createPair p j u ≫ dagger (createPair p j v) = u ≫ dagger v := by
  change (u ≫ y ◁ (pairInRow p j ▷ z)) ≫ dagger (v ≫ y ◁ (pairInRow p j ▷ z)) = _
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
    pairInRow_isometry, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- So the combined states have the inner products of the old ones, and that of a unit state is a
unit state. -/
theorem stateInner_createPair (p : UnitaryDual a) (j : Fin 4) {t y z : C}
    (u v : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    stateInner (createPair p j u) (createPair p j v) = stateInner u v ∧
      (IsUnitState u → IsUnitState (createPair p j u)) := by
  have h : ∀ u v : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z),
      stateInner (createPair p j u) (createPair p j v) = stateInner u v :=
    fun u v => congrArg (endScalar ℂ) (createPair_comp_dagger p j v u)
  exact ⟨h u v, fun hu => (congrArg Complex.re (h u u)).trans hu⟩

/-- The states that are certain to be in the vacuum on the segment of the pair are the combined
states, each that of one state only: nothing else is created there. -/
theorem existsUnique_createPair (p : UnitaryDual a) {j : Fin 4} (hj : j ≠ 1) {t y z : C}
    (φ : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 j φ = φ ↔
      ∃! ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z), createPair p j ψ = φ := by
  have hE : ∀ χ : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z),
      segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 j χ =
        createPair p j (χ ≫ y ◁ (dagger (pairInRow p j) ▷ z)) := fun χ => by
    rw [segmentEffect, segmentProj_eq p hj, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    rfl
  have hinv : ∀ ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z),
      createPair p j ψ ≫ y ◁ (dagger (pairInRow p j) ▷ z) = ψ := fun ψ => by
    change (ψ ≫ y ◁ (pairInRow p j ▷ z)) ≫ _ = ψ
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
      pairInRow_isometry, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  refine ⟨fun h => ⟨_, (hE φ).symm.trans h, fun ψ hψ => by rw [← hψ, hinv]⟩, ?_⟩
  rintro ⟨ψ, rfl, -⟩
  rw [hE, hinv]

/-- A vacuum outcome on the places `1` and `j` turns the combined state with the pair elsewhere into
that with the pair there, up to the overlap of the two pairs. -/
theorem segmentEffect_createPair_of_overlap (p : UnitaryDual a) {i j : Fin 4} (hj : j ≠ 1) {μ : ℂ}
    (h : pairInRow p i ≫ dagger (pairInRow p j) = μ • 𝟙 _) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 j (createPair p i ψ) =
      μ • createPair p j ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  change (ψ ≫ y ◁ (pairInRow p i ▷ z)) ≫ y ◁ (_ ▷ z) = μ • (ψ ≫ y ◁ (pairInRow p j ▷ z))
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
    segmentProj_eq p hj, ← Category.assoc, h, Linear.smul_comp, Category.id_comp,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The source's teleportation: with the pair on the places `1` and `2`, the vacuum outcome on the
places `0` and `1` has the amplitude `1/d` and leaves the combined state with the pair there. -/
theorem createPair_teleport (p : UnitaryDual a) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 0 1 (createPair p 2 ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • createPair p 0 ψ := by
  obtain ⟨τ, -, hτ⟩ := exists_overlap_scalar a
  have h := congrArg dagger (pairInRow_overlaps p (hτ p)).1
  rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h
  refine Eq.trans ?_ (segmentEffect_createPair_of_overlap p (by decide) h ψ)
  rw [segmentEffect, segmentEffect, segmentProj_symm]

/-- The pairs on the places `1`, `3` and `1`, `2` overlap by a phase times `1/d`. -/
theorem exists_pairInRow_overlap (p : UnitaryDual a) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      pairInRow p 3 ≫ dagger (pairInRow p 2) = (c * ((p.dim⁻¹ : ℝ) : ℂ)) • 𝟙 _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨c, hc, hbraid⟩ := Measurement.exists_phase_braiding_inv p.exactPairing
    p.unitPair'_isometry p.unitPair_isometry
  have hd : (β_ a p.dual).hom ≫ dagger p.unitPair' = starRingEnd ℂ c • dagger p.unitPair := by
    have h := congrArg dagger hbraid
    rwa [dagger_comp, IsUnitaryBraidedFusion.dagger_braiding_inv, dagger_smul] at h
  have hw : Measurement.pairFirst p.unitPair' a = (ρ_ a).inv ≫ a ◁ p.unitPair' ≫
      (α_ a p.dual a).inv ≫ (β_ a p.dual).hom ▷ a ≫ (α_ p.dual a a).hom ≫
        p.dual ◁ (β_ a a).hom := by
    rw [Measurement.pairFirst, ← Category.assoc, ← Measurement.slide_crossings a p.unitPair']
    simp
  have hlocal : Measurement.pairFirst p.unitPair' a ≫ p.dual ◁ (β_ a a).inv ≫
      dagger (Measurement.pairFirst p.unitPair' a) =
        (starRingEnd ℂ c * ((p.dim⁻¹ : ℝ) : ℂ)) • 𝟙 a := by
    rw [Measurement.dagger_pairFirst]
    conv_lhs => arg 1; rw [hw]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hd, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
      Measurement.snake_dagger p.unitPair_snake, smul_smul, Complex.conj_ofReal]
  refine ⟨starRingEnd ℂ c, by rwa [RCLike.norm_conj], ?_⟩
  have h := (pairInRow_overlaps p (τ := c * ((p.dim⁻¹ : ℝ) : ℂ)) fun R => by
    rw [Measurement.pairFirst_eq_blockFirst, ← Category.assoc,
      Measurement.blockFirst_whiskerLeft_atFirst, Measurement.blockFirst_comp_dagger_blockFirst,
      Category.assoc, hlocal, MonoidalLinear.smul_whiskerRight, id_whiskerRight, map_mul,
      Complex.conj_ofReal]).2.2
  rwa [map_mul, Complex.conj_ofReal] at h

/-- So the vacuum outcome on the places `1` and `2` teleports the pair from behind the anyon in
between, up to a phase that does not depend on the state. -/
theorem createPair_teleport_behind (p : UnitaryDual a) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ {t y z : C} (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)),
      segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 2 (createPair p 3 ψ) =
        (c * ((p.dim⁻¹ : ℝ) : ℂ)) • createPair p 2 ψ := by
  obtain ⟨c, hc, h⟩ := exists_pairInRow_overlap p
  exact ⟨c, hc, segmentEffect_createPair_of_overlap p (by decide) h⟩

end Projector

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

section Geometry

open scoped ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-- The turn of three points is Mathlib's area form on the two sides at the first one. -/
theorem turn_eq_areaForm (p q r : ℂ) :
    turn p q r = Complex.orientation.areaForm (q - p) (r - p) := by
  simp [turn, Complex.areaForm]
  ring

/-- An arrangement is no more than its points. -/
theorem point_injective : Function.Injective ConvexArrangement.point := by
  intro e e' h
  have hp := place_eq_of_point_eq h
  cases e
  cases e'
  subst h hp
  rfl

/-- The arrangements are Mathlib's convexly independent families of four points. -/
theorem range_point :
    Set.range ConvexArrangement.point = {q : Fin 4 → ℂ | ConvexIndependent ℝ q} := by
  refine Set.ext fun q => ⟨fun ⟨e, he⟩ => he ▸ e.convexIndependent, fun hq => ?_⟩
  obtain ⟨σ, h₂, hσ⟩ := FurtherTheory.exists_counterclockwise_order hq
  exact ⟨FurtherTheory.arrangementOfOrder σ h₂ q hσ, rfl⟩

/-- A triangle with a point inside, three points on a line and two equal points carry no
arrangement. -/
theorem arrangement_nonexamples (e : ConvexArrangement) :
    e.point ≠ ![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨1, 1⟩] ∧ e.point ≠ ![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩] ∧
      e.point ≠ ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs := e.counterclockwise
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [Matrix.cons_val] at h0 h1 h2 h3
    have order : ∀ σ : Equiv.Perm (Fin 4),
        (σ 0 < σ 2 ∧ σ 2 < σ 1) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 0) ∨ (σ 1 < σ 0 ∧ σ 0 < σ 2) ∨
        (σ 0 < σ 3 ∧ σ 3 < σ 1) ∨ (σ 3 < σ 1 ∧ σ 1 < σ 0) ∨ (σ 1 < σ 0 ∧ σ 0 < σ 3) ∨
        (σ 1 < σ 3 ∧ σ 3 < σ 2) ∨ (σ 3 < σ 2 ∧ σ 2 < σ 1) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 3) ∨
        (σ 2 < σ 3 ∧ σ 3 < σ 0) ∨ (σ 3 < σ 0 ∧ σ 0 < σ 2) ∨ (σ 0 < σ 2 ∧ σ 2 < σ 3) := by decide
    rcases order e.place with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    · have := hs _ _ _ h'.1 h'.2
      norm_num [turn, h0, h1, h2, h3] at this
  all_goals
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val] at h0 h1 h2
    have order : ∀ p q r : Fin 4, p ≠ q → r ≠ p → r ≠ q →
        (p < q ∧ q < r) ∨ (p < r ∧ r < q) ∨ (q < p ∧ p < r) ∨ (q < r ∧ r < p) ∨
          (r < p ∧ p < q) ∨ (r < q ∧ q < p) := by decide
    rcases order (e.place 0) (e.place 1) (e.place 2) (e.place.injective.ne (by decide))
        (e.place.injective.ne (by decide)) (e.place.injective.ne (by decide)) with
      h' | h' | h' | h' | h' | h' <;>
    · have := e.counterclockwise _ _ _ h'.1 h'.2
      norm_num [turn, h0, h1, h2] at this

/-- Reflecting the plane reverses the order of the places round the polygon. -/
theorem reflection_reverses (e : ConvexArrangement) :
    ∃ e' : ConvexArrangement,
      (∀ i, e'.point i = conj (e.point i)) ∧ ∀ i, e'.place i = 2 - e.place i := by
  have key : ∀ p q r : Fin 4, 2 - p < 2 - q → 2 - q < 2 - r →
      (r < q ∧ q < p) ∨ (q < p ∧ p < r) ∨ (p < r ∧ r < q) := by decide
  refine ⟨FurtherTheory.arrangementOfOrder (e.place.trans (Equiv.subLeft 2))
    (by rw [Equiv.trans_apply, e.place_two]; rfl) (fun i => conj (e.point i))
    fun i j k hij hjk => ?_, fun _ => rfl, fun _ => rfl⟩
  rcases key _ _ _ hij hjk with h | h | h <;>
  · have := e.counterclockwise _ _ _ h.1 h.2
    simp only [turn, Complex.conj_re, Complex.conj_im] at this ⊢
    linarith

/-- The points of the arrangements with given places form an open set and one path-connected
piece, so that what depends on them only up to deformation depends only on the places. -/
theorem samePlaces_open_connected (σ : Equiv.Perm (Fin 4)) (hσ : σ 2 = 1) :
    IsOpen {q : Fin 4 → ℂ | ∃ e : ConvexArrangement, e.place = σ ∧ e.point = q} ∧
      IsPathConnected {q : Fin 4 → ℂ | ∃ e : ConvexArrangement, e.place = σ ∧ e.point = q} := by
  have h : {q : Fin 4 → ℂ | ∃ e : ConvexArrangement, e.place = σ ∧ e.point = q} =
      {q : Fin 4 → ℂ | ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k)} := by
    ext q
    exact ⟨fun ⟨e, he, hq⟩ i j k => by rw [← he, ← hq]; exact e.counterclockwise i j k,
      fun hq => ⟨FurtherTheory.arrangementOfOrder σ hσ q hq, rfl, rfl⟩⟩
  rw [h]
  exact ⟨FurtherTheory.isOpen_places σ, FurtherTheory.isPathConnected_places σ⟩

/-- The segment between two of the points meets no other one. -/
theorem not_mem_segment (e : ConvexArrangement) {i j k : Fin 4} (hi : i ≠ k) (hj : j ≠ k) :
    e.point k ∉ segment ℝ (e.point i) (e.point j) := fun h =>
  (exists_arrangement_iff e.point).1 ⟨e, rfl⟩ k
    (segment_subset_convexHull (Set.mem_image_of_mem _ (show i ∈ ({k}ᶜ : Set (Fin 4)) from hi))
      (Set.mem_image_of_mem _ (show j ∈ ({k}ᶜ : Set (Fin 4)) from hj)) h)

/-- On a parabola read left to right, which is an arrangement for every order, a segment passes
above the points at the places between. -/
theorem onArc_segment_above (σ : Equiv.Perm (Fin 4)) (hσ : σ 2 = 1) {i k j : Fin 4}
    (hik : σ i < σ k) (hkj : σ k < σ j) :
    ∃ z ∈ segment ℝ ((onArc σ hσ).point i) ((onArc σ hσ).point j),
      z.re = ((onArc σ hσ).point k).re ∧ ((onArc σ hσ).point k).im < z.im :=
  FurtherTheory.exists_above_segment (onArc σ hσ)
    (fun p q h => by simpa [onArc, FurtherTheory.arrangementOfOrder, arcPoint] using h) hik hkj

/-- The source's anyons `1 2 3 4` of charges `a ā a a`, read left to right, with the segment from
`2` to `4` above `3`, are an arrangement with the places `0`, `1`, `2`, `3`: the pair `2 3` has `1`
and `2`. -/
theorem source_row :
    ∃ e : ConvexArrangement, e.point = ![⟨0, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩] ∧
      (e.point 0).re < (e.point 2).re ∧ (e.point 2).re < (e.point 3).re ∧
      (e.point 3).re < (e.point 1).re ∧
      (∃ z ∈ segment ℝ (e.point 2) (e.point 1),
        z.re = (e.point 3).re ∧ (e.point 3).im < z.im) ∧
      e.place 0 = 0 ∧ e.place 2 = 1 ∧ e.place 3 = 2 ∧ e.place 1 = 3 := by
  let σ : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
  let q : Fin 4 → ℂ := ![⟨0, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩]
  have hq : ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [σ, q, turn]
  refine ⟨FurtherTheory.arrangementOfOrder σ rfl q hq, rfl, ?_, ?_, ?_,
    ⟨⟨2, 1 / 2⟩, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩,
    rfl, rfl, rfl, rfl⟩ <;>
    simp only [FurtherTheory.arrangementOfOrder, q, Matrix.cons_val]
  · norm_num
  · norm_num
  · norm_num
  · apply Complex.ext <;> norm_num
  · norm_num

end Geometry

section Segment

open Braid (BraidGroup)

variable {N i j : ℕ}

/-- A segment braid fixes the points outside its segment and the first end, takes `i + 1` to `j`
and moves those between one step back, for any number of points. -/
theorem segmentBraid_moves (hij : i < j) (hj : j < N) (k : Fin N) :
    (BraidGroup.toPerm N (segmentBraid N i j) k).val =
      if k.val ≤ i ∨ j < k.val then k.val else if k.val = i + 1 then j else k.val - 1 :=
  FurtherTheory.toPerm_segmentBraid j hij hj k

/-- In the geometric braid of a segment braid the moved point, from `i + 1` to `j`, stays above the
line of the others, which stay on it or below: it passes above every point between. -/
theorem segmentBraid_passes_above (hij : i < j) (hj : j < N) :
    ∃ w : List (Fin (N - 1) × Bool),
      BraidGroup.mk N (FreeGroup.mk w) = segmentBraid N i j ∧
      (∀ t, 0 ≤ (Braid.strand w ⟨j, hj⟩ t).im) ∧
      (∀ k : Fin N, k.val ≠ j → ∀ t, (Braid.strand w k t).im ≤ 0) ∧
      Braid.strand w ⟨j, hj⟩ w.length = ((i + 1 : ℕ) : ℂ) :=
  let ⟨w, h⟩ := FurtherTheory.exists_word_segmentBraid j hij hj
  ⟨w, h.2⟩

/-- With the base point above the line the small curve round `i`, `i + 1`, the product of their
loops, goes to the product of the loops of `i` and `j`: the curve of the segment above. -/
theorem segmentBraid_curve (hij : i < j) (hj : j < N) :
    Braid.artinRepresentation N (segmentBraid N i j)
        (FreeGroup.of ⟨i, by omega⟩ * FreeGroup.of ⟨i + 1, by omega⟩) =
      FreeGroup.of ⟨i, by omega⟩ * FreeGroup.of ⟨j, hj⟩ := by
  rw [map_mul, FurtherTheory.artinRepresentation_segmentBraid j hij hj,
    FurtherTheory.artinRepresentation_segmentBraid j hij hj, if_pos (Or.inl le_rfl),
    if_neg (by simp; omega), if_pos rfl]

/-- It is the only braid that fixes the loops outside, takes that of `i + 1` to that of `j`, and
puts each point between one step back, its loop conjugated by that of `j`. -/
theorem segmentBraid_unique (hij : i < j) (hj : j < N) (g : BraidGroup N)
    (hg : ∀ k : Fin N, Braid.artinRepresentation N g (FreeGroup.of k) =
      if k.val ≤ i ∨ j < k.val then FreeGroup.of k
      else if k.val = i + 1 then FreeGroup.of ⟨j, hj⟩
      else (FreeGroup.of (⟨j, hj⟩ : Fin N))⁻¹ * FreeGroup.of ⟨k.val - 1, by omega⟩ *
        FreeGroup.of ⟨j, hj⟩) :
    g = segmentBraid N i j := by
  refine Braid.artinRepresentation_injective (ρ := Braid.artinRepresentation N)
    (fun l x => ?_) (MulEquiv.ext fun x => ?_)
  · rw [Braid.artinRepresentation, BraidGroup.lift_σ]
    rfl
  · have : (Braid.artinRepresentation N g).toMonoidHom =
        (Braid.artinRepresentation N (segmentBraid N i j)).toMonoidHom :=
      FreeGroup.ext_hom _ _ fun k =>
        (hg k).trans (FurtherTheory.artinRepresentation_segmentBraid j hij hj k).symm
    exact DFunLike.congr_fun this x

/-- Outside the domain the braid is trivial, and inside it has one crossing for each point
between, all clockwise. -/
theorem segmentBraid_degree (N i j : ℕ) :
    (j ≤ i ∨ N ≤ j → segmentBraid N i j = 1) ∧
      (i < j → j < N → Multiplicative.toAdd (BraidGroup.exponentSum N (segmentBraid N i j)) =
        -((j : ℤ) - (i + 1))) := by
  refine ⟨fun h => dif_neg (by omega), fun hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => intro _; simp [FurtherTheory.segmentBraid_adjacent]
  | succ j hij ih =>
    intro hj
    rw [FurtherTheory.segmentBraid_succ (by omega) hj, map_mul, map_inv, toAdd_mul, toAdd_inv,
      ih (by omega), BraidGroup.exponentSum, BraidGroup.lift_σ]
    simp
    ring

/-- The counterclockwise half twist of the segment between two places. -/
def segmentHalfTwist {N : ℕ} (s t : Fin N) (h : s < t) : BraidGroup N :=
  segmentBraid N s.val t.val *
    BraidGroup.σ ⟨s.val, by have := t.isLt; have := Fin.lt_def.1 h; omega⟩ *
      (segmentBraid N s.val t.val)⁻¹

/-- Its half twist is the inverse mirror image of the band generator of Birman, Ko and Lee. -/
theorem segmentBraid_band {s t : Fin N} (h : s < t) :
    segmentHalfTwist s t h = (BraidGroup.mirror N (Braid.band t s))⁻¹ :=
  (FurtherTheory.mirror_band h).symm

/-- In every counterclockwise triangle of places the half twists of the sides satisfy
`a b = b c = c a`. -/
theorem segmentBraid_triangles {r s t : Fin N} (h₁ : r < s) (h₂ : s < t) :
    let a := segmentHalfTwist r s h₁
    let b := segmentHalfTwist s t h₂
    let c := segmentHalfTwist r t (h₁.trans h₂)
    a * b = b * c ∧ b * c = c * a := by
  simp only [segmentBraid_band]
  exact FurtherTheory.halfTwist_triangle h₁ h₂

/-- Segments that do not cross have commuting half twists, and the diagonals of a quadrilateral
have not. -/
theorem segmentBraid_crossing :
    (∀ {N : ℕ} {q r s t : Fin N} (h₁ : q < r) (h₂ : s < t),
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
        Commute (segmentHalfTwist q r h₁) (segmentHalfTwist s t h₂)) ∧
      ¬ Commute (segmentHalfTwist (0 : Fin 4) 2 (by decide))
        (segmentHalfTwist (1 : Fin 4) 3 (by decide)) := by
  refine ⟨fun h₁ h₂ h => ?_, fun h => ?_⟩
  · simp only [segmentBraid_band]
    exact (((Braid.band_commute h₂ h₁ h).map (BraidGroup.mirror _)).inv_inv).symm
  · let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by decide⟩
    let B : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by decide⟩
    let f : BraidGroup 4 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      BraidGroup.lift (![A, B, A] : Fin 3 → _)
        (by decide +kernel) (by decide +kernel)
    have h' := h.map f
    obtain ⟨-, -, e₁, e₂, -⟩ := segmentBraid_values
    simp only [segmentHalfTwist, Fin.val_zero, Fin.val_one, show ((2 : Fin 4) : ℕ) = 2 from rfl,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, e₁, e₂, map_mul, map_inv, inv_inv, f,
      BraidGroup.lift_σ] at h'
    revert h'
    simp only [Commute, SemiconjBy]
    decide +kernel

end Segment

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

section Source

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {a : C} [Simple a]

/-- The row of four anyons gives back the source's two equations: the vacuum outcomes at `1 2`,
then `2 4` above `3`, then `2 3` make the counterclockwise exchange of `1` and `4`, and those at
`2 4`, `1 2`, `2 3` its inverse, both with the pair restored. -/
theorem source_braiding (ε : Bool) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p : UnitaryDual a,
      let row : chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj ![a, p.dual, a, a] :=
        prepare [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›]
      let P : Fin 4 → Fin 4 → (chargeObj ![a, p.dual, a, a] ⟶ chargeObj ![a, p.dual, a, a]) :=
        segmentProj (SimpleClass.unit ℂ C) ![a, p.dual, a, a]
      row ≫ (if ε then P 0 1 ≫ P 1 3 else P 1 3 ≫ P 0 1) ≫ P 1 2 =
        μ • (exchange a ε ≫ row) := by
  obtain ⟨μ, hμ, hcycle⟩ := exists_pairInRow_cycle a ε
  refine ⟨μ, hμ, fun p => ?_⟩
  intro row P
  have h01 : P 0 1 = dagger (pairInRow p 0) ≫ pairInRow p 0 :=
    (segmentProj_symm _ _ 0 1).trans (segmentProj_eq p (by decide))
  have h13 : P 1 3 = dagger (pairInRow p 3) ≫ pairInRow p 3 := segmentProj_eq p (by decide)
  have h12 : P 1 2 = dagger (pairInRow p 2) ≫ pairInRow p 2 := segmentProj_eq p (by decide)
  rw [h01, h13, h12]
  cases ε
  · exact (congrArg (row ≫ ·) (Category.assoc _ _ _)).trans (hcycle p 2 (by decide) 3 0 rfl)
  · exact (congrArg (row ≫ ·) (Category.assoc _ _ _)).trans (hcycle p 2 (by decide) 0 3 rfl)

end Source

section SourceSide

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau
  Fib.isUnitaryBraidedFusion

/-- For Fibonacci anyons the two equations differ, so they fix the side of the segment. -/
theorem fibonacci_exchange_sides (z : ℂ) :
    exchange (Fib.obj complexDatum 1) true ≠ z • exchange (Fib.obj complexDatum 1) false := by
  intro h
  let τ := Fib.obj complexDatum 1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Fib complexDatum)
  obtain ⟨hT, hF⟩ := Anyon.exchange_values τ
  rw [hT, hF] at h
  refine Fib.braiding_tau_sq_ne_smul z ?_
  have h1 : (β_ τ τ).hom = z • (β_ τ τ).inv := by
    have := congrArg (fun f : τ ⊗ (τ ⊗ 𝟙_ _) ⟶ τ ⊗ (τ ⊗ 𝟙_ _) =>
      τ ◁ (ρ_ τ).inv ≫ f ≫ τ ◁ (ρ_ τ).hom) h
    have hat : ∀ f : τ ⊗ τ ⟶ τ ⊗ τ,
        τ ◁ (ρ_ τ).inv ≫ Measurement.atFirst f (𝟙_ _) ≫ τ ◁ (ρ_ τ).hom = f := fun f => by
      simp only [Measurement.atFirst]; monoidal
    simp only [hat] at this
    exact this.trans (((congrArg (τ ◁ (ρ_ τ).inv ≫ ·) (Linear.smul_comp _ _ _ z _ _)).trans
      (Linear.comp_smul _ _ _ _ z _)).trans (congrArg (z • ·) (hat _)))
  have h2 := congrArg ((β_ τ τ).hom ≫ ·) h1
  simpa only [Linear.comp_smul, Iso.hom_inv_id] using h2

end SourceSide

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open FSymbol.Fibonacci

section Normalisation

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- Normalisation of the charge projection in the effect: when `τ` stands beside a Fibonacci pair
in the vacuum, the vacuum outcome at the other two anyons has squared norm `1 / d²`, and `d ≠ 1`.
So the effect is neither renormalised nor multiplied by the quantum dimension. -/
theorem fibonacci_segmentEffect_normSq : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    stateNormSq (segmentEffect (SimpleClass.unit ℂ (Fib complexDatum))
        ![Fib.obj complexDatum 1, p.dual, Fib.obj complexDatum 1] 0 1
        (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv ≫
          𝟙_ (Fib complexDatum) ◁ (Fib.obj complexDatum 1 ◁ p.dual ◁ (ρ_ _).inv ≫ (ρ_ _).inv))) =
        (p.dim ^ 2)⁻¹ ∧ p.dim ≠ 1 := fun p => by
  refine ⟨?_, ChargeSanity.fibonacci_dim.2 p⟩
  have hr : ∀ X : Fib complexDatum, (ρ_ X).inv ≫ dagger (ρ_ X).inv = 𝟙 X := fun X => by
    rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id]
  have hE : (Fib.obj complexDatum 1 ◁ p.dual ◁ (ρ_ (Fib.obj complexDatum 1)).inv ≫ (ρ_ _).inv) ≫
      dagger (Fib.obj complexDatum 1 ◁ p.dual ◁ (ρ_ (Fib.obj complexDatum 1)).inv ≫ (ρ_ _).inv) =
      𝟙 _ := by
    rw [dagger_comp, Category.assoc, reassoc_of% hr,
      Anyon.whiskerLeft_isometry (Anyon.whiskerLeft_isometry (hr _) _) _]
  have hu : IsUnitState (λ_ (Fib.obj complexDatum 1)).inv := stateNormSq_eq_of_comp_dagger (by
    rw [IsUnitaryFusion.dagger_leftUnitor_inv, Iso.inv_hom_id, Complex.ofReal_one, one_smul])
  have h := (segmentEffect_teleport p (SimpleClass.unit ℂ (Fib complexDatum))
    (t := Fib.obj complexDatum 1) (y := 𝟙_ (Fib complexDatum))).2
      (λ_ (Fib.obj complexDatum 1)).inv
  refine (congrArg stateNormSq h).trans ?_
  rw [Linear.smul_comp, stateNormSq_smul,
    stateNormSq_comp_isometry _ (E := 𝟙_ _ ◁ (threeStrands p).hom)
      (Anyon.whiskerLeft_isometry (by exact hE) _),
    isUnitState_teleportState_true p hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow]

end Normalisation

end Anyon.LayoutSanity

namespace Anyon.LayoutSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Measurement (atFirst pairFirst)
open Braid (BraidGroup)

section EffectLaws

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The effect is linear in the state: it is not renormalised. -/
theorem segmentEffect_linear {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N)
    {t y z : C} (r : ℂ) (φ χ : t ⟶ y ⊗ (chargeObj x ⊗ z)) :
    segmentEffect c x i j (r • φ + χ) = r • segmentEffect c x i j φ + segmentEffect c x i j χ := by
  simp only [segmentEffect, Preadditive.add_comp, Linear.smul_comp]

/-- The combined state, whatever else the system holds, is certain to give the vacuum on the segment
of the pair. -/
theorem segmentEffect_createPair [IsUnitaryBraidedFusion C] (p : UnitaryDual a) {j : Fin 4}
    (hj : j ≠ 1) {t y z : C} (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 j (createPair p j ψ) =
      createPair p j ψ := by
  change (ψ ≫ y ◁ (pairInRow p j ▷ z)) ≫ _ = ψ ≫ y ◁ (pairInRow p j ▷ z)
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
    pairInRow_comp_segmentProj p hj]

/-- The source's normalised projector: measuring two neighbours `ā`, `a` in the vacuum is
`1/d = √(d₀/(d_ā d_a))` times the cup after the cap, on any state beside any other anyons. -/
theorem segmentEffect_vacuum_formula (p : UnitaryDual a) {t y z : C}
    (φ : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 2 φ =
      φ ≫ y ◁ ((a ◁ atFirst (((p.dim⁻¹ : ℝ) : ℂ) • (dagger p.coev' ≫ p.coev')) (a ⊗ 𝟙_ C) :
        chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) ▷ z) := by
  have hdual : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  let q : ExactPairing p.dual a :=
    letI := p.exactPairing
    daggerExactPairing a p.dual
  have h : chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
      ((p.dim⁻¹ : ℝ) : ℂ) • (dagger p.coev' ≫ p.coev') := by
    rw [chargeProj_unit_eq q p.unitPair'_isometry, UnitaryDual.unitPair', dagger_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt p.dim_pos.le]
  have hs : segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 2 =
      (a ◁ atFirst (((p.dim⁻¹ : ℝ) : ℂ) • (dagger p.coev' ≫ p.coev')) (a ⊗ 𝟙_ C) :
        chargeObj (rowCharges p) ⟶ chargeObj (rowCharges p)) :=
    (segmentProj_neighbours _ (rowCharges p) 1 2 rfl).trans
      (congrArg (fun f => a ◁ atFirst f (a ⊗ 𝟙_ C)) h)
  rw [segmentEffect, hs]
  rfl

omit [Simple a] in
/-- The source's `|a, b; c⟩⟨a, b; c|`: without fusion multiplicity the effect on two anyons `a`,
`b` is that of any unit state of charge `c` of theirs after its adjoint. -/
theorem segmentEffect_ket_bra (b : C) (c : SimpleClass C) (v : c.out ⟶ a ⊗ b)
    (hv : v ≫ dagger v = 𝟙 _) (hone : ∀ f : c.out ⟶ a ⊗ b, ∃ r : ℂ, f = r • v) {t y z : C}
    (φ : t ⟶ y ⊗ (chargeObj ![a, b] ⊗ z)) :
    segmentEffect c ![a, b] 0 1 φ =
      φ ≫ y ◁ ((atFirst (dagger v ≫ v) (𝟙_ C) : chargeObj ![a, b] ⟶ chargeObj ![a, b]) ▷ z) := by
  have h : chargeProj c (a ⊗ b) = dagger v ≫ v := by
    refine (chargeProj_unique c _ (fun f => ?_) fun d hd f => ?_).symm
    · obtain ⟨r, rfl⟩ := hone f
      rw [Linear.smul_comp, reassoc_of% hv]
    · rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hd (f ≫ dagger v), Limits.zero_comp]
  have hs : segmentProj c ![a, b] 0 1 =
      (atFirst (dagger v ≫ v) (𝟙_ C) : chargeObj ![a, b] ⟶ chargeObj ![a, b]) :=
    (segmentProj_neighbours _ ![a, b] 0 1 rfl).trans (congrArg (atFirst · (𝟙_ C)) h)
  rw [segmentEffect, hs]
  rfl

/-- Beside the teleported anyon the vacuum outcome at the first two places has the source's
probability `1/d²` on a unit state. -/
theorem segmentEffect_teleport_probability (p : UnitaryDual a) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    stateNormSq (segmentEffect (SimpleClass.unit ℂ C) ![a, p.dual, a] 0 1
        (teleportState p false ψ ≫ y ◁ (threeStrands p).hom)) = 1 / p.dim ^ 2 := by
  rw [(segmentEffect_teleport p (SimpleClass.unit ℂ C)).2 ψ,
    stateNormSq_comp_isometry (hE := ?_), stateNormSq_smul, isUnitState_teleportState_true p hψ,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, one_div]
  refine whiskerLeft_isometry ?_ y
  change (a ◁ p.dual ◁ (ρ_ a).inv ≫ (ρ_ _).inv) ≫ dagger (a ◁ p.dual ◁ (ρ_ a).inv ≫ (ρ_ _).inv) = _
  rw [dagger_comp, IsUnitaryFusion.dagger_rightUnitor_inv, Category.assoc, Iso.inv_hom_id_assoc,
    IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_rightUnitor_inv, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id]

end EffectLaws

section EffectSource

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {a : C} [Simple a]

/-- The source's two products of forced outcomes as effects on a system with further anyons:
`1 2`, `2 4`, `2 3` exchange `1` and `4` counterclockwise, `2 4`, `1 2`, `2 3` clockwise, up to
one scalar, and the pair is back. -/
theorem source_effects (ε : Bool) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ (p : UnitaryDual a) (y z t : C)
        (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)),
      let row : chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj ![a, p.dual, a, a] :=
        prepare [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›]
      let E : Fin 4 → Fin 4 → (t ⟶ y ⊗ (chargeObj ![a, p.dual, a, a] ⊗ z)) →
          (t ⟶ y ⊗ (chargeObj ![a, p.dual, a, a] ⊗ z)) :=
        fun i j φ => segmentEffect (SimpleClass.unit ℂ C) ![a, p.dual, a, a] i j φ
      E 1 2 (if ε then E 1 3 (E 0 1 (ψ ≫ y ◁ (row ▷ z)))
          else E 0 1 (E 1 3 (ψ ≫ y ◁ (row ▷ z)))) =
        μ • ((ψ ≫ y ◁ (exchange a ε ▷ z)) ≫ y ◁ (row ▷ z)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨μ, hμ, h⟩ := source_braiding (a := a) ε
  refine ⟨μ, hμ, fun p y z t ψ => ?_⟩
  have hp := h p
  intro row E
  have key : ∀ {X Y : C} (r : X ⟶ Y) (P Q R : Y ⟶ Y) (L : X ⟶ X) (χ : t ⟶ y ⊗ (X ⊗ z)),
      r ≫ (P ≫ Q) ≫ R = μ • (L ≫ r) →
      (((χ ≫ y ◁ (r ▷ z)) ≫ y ◁ (P ▷ z)) ≫ y ◁ (Q ▷ z)) ≫ y ◁ (R ▷ z) =
        μ • ((χ ≫ y ◁ (L ▷ z)) ≫ y ◁ (r ▷ z)) := by
    intro X Y r P Q R L χ hr
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight] at hr ⊢
    rw [hr, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  cases ε <;>
  · simp only [Bool.false_eq_true, if_false, if_true] at hp ⊢
    exact key row _ _ _ _ ψ hp

end EffectSource

section EffectFibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau
  Fib.isUnitaryBraidedFusion

/-- The pair of Fibonacci anyons is normalised. -/
theorem fibonacci_createPair_isometry : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    let φ := createPair p 2 (𝟙 (𝟙_ _ ⊗ (chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1) ⊗
      𝟙_ (Fib complexDatum))))
    φ ≫ dagger φ = 𝟙 _ := fun p =>
  (createPair_comp_dagger p 2 _ _).trans ((Category.id_comp _).trans (dagger_id _))

/-- A pair of Fibonacci anyons is in the vacuum on the two places where it is created. -/
theorem fibonacci_createPair_fixed :
    ∀ (p : UnitaryDual (Fib.obj complexDatum 1)) (j : Fin 4), j ≠ 1 →
      let φ := createPair p j (𝟙 (𝟙_ _ ⊗ (chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1) ⊗
        𝟙_ (Fib complexDatum))))
      segmentEffect (SimpleClass.unit ℂ (Fib complexDatum)) (rowCharges p) 1 j φ = φ :=
  fun p _ hj => segmentEffect_createPair p hj _

/-- The effect takes account of the anyon between: a pair of Fibonacci anyons created between two
others is not certain to be in the vacuum along the segment from its `ā` to the last of them. -/
theorem fibonacci_segmentEffect_between : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    let row : chargeObj (fun _ : Fin 2 => Fib.obj complexDatum 1) ⟶ chargeObj (rowCharges p) :=
      prepare [.anyon inferInstance, .pairDualFirst inferInstance p, .anyon inferInstance]
    segmentEffect (SimpleClass.unit ℂ (Fib complexDatum)) (rowCharges p) 1 3
        (𝟙_ _ ◁ (row ▷ 𝟙_ (Fib complexDatum))) ≠ 𝟙_ _ ◁ (row ▷ 𝟙_ (Fib complexDatum)) := by
  intro p row h
  refine fibonacci_segmentProj_ne p (eq_of_whisker_unit
    ((congrArg (_ ◁ ·) (comp_whiskerRight _ _ _)).trans
      ((MonoidalCategory.whiskerLeft_comp _ _ _).trans ?_)))
  exact h

/-- The effect is taken on the side behind: for Fibonacci anyons it is not that of the curve in
front of the anyon in between. -/
theorem fibonacci_segmentEffect_side : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    segmentEffect (SimpleClass.unit ℂ (Fib complexDatum)) (rowCharges p) 1 3
        (𝟙 (𝟙_ _ ⊗ (chargeObj (rowCharges p) ⊗ 𝟙_ (Fib complexDatum)))) ≠
      𝟙_ _ ◁ (curveProj (SimpleClass.unit ℂ (Fib complexDatum))
        ((BraidGroup.σ (2 : Fin 3), (1 : Fin 3)) : PairCurve 4) (rowCharges p) ▷ 𝟙_ _) := by
  intro p h
  rw [segmentEffect, Category.id_comp] at h
  exact fibonacci_segmentProj_side p (eq_of_whisker_unit h)

end EffectFibonacci

section EffectModel

open PointedModel

attribute [local instance] uniqueLine uniqueUnit uniqueTensor

/-- The effect of a certain outcome keeps a state of any length, here twice a unit one. -/
theorem pointedModel_segmentEffect_scaled (e : ConvexArrangement) :
    let φ := createPair (lineDual g₁) (e.place 3)
      (𝟙 (𝟙_ A4 ⊗ (chargeObj (fun _ : Fin 2 => δ g₁) ⊗ 𝟙_ A4)))
    segmentEffect (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 2) (e.place 0) φ = φ ∧
      segmentEffect (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 2) (e.place 0)
        ((2 : ℂ) • φ) = (2 : ℂ) • φ ∧ φ ≠ 0 := by
  intro φ
  obtain ⟨h₁, -, -, h₄⟩ := pointedModel_segmentEffect e
  refine ⟨h₁, ?_, h₄⟩
  have h := segmentEffect_linear (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 2)
    (e.place 0) (2 : ℂ) φ 0
  rw [add_zero] at h
  refine h.trans ?_
  rw [show segmentEffect (SimpleClass.mk (δ 1)) (rowCharges (lineDual g₁)) (e.place 2)
    (e.place 0) φ = φ from h₁, segmentEffect, Limits.zero_comp, add_zero]

end EffectModel

end Anyon.LayoutSanity
