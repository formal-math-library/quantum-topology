import Canon.DefectTQFT.HQFT.SurgeryInvariant.Sanity
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Tests for surgery presentations and their values

* The sphere with the empty graph has a presentation of value `D⁻¹ dim 1`; with a loop through a
  coupon with the identity it has one of value `D⁻¹ dim V`, on one strand.
* The word is run through while the strands are away from the coupons; a strand leaves the page
  in its slot and returns in the slot to which the word sends it.
* A drawn arc leaves the bottom of a drawn coupon straight on at the port of its slot, and
  reaches the top after its number of turns.
* Without link and graph the value is that of the surgery invariant without graphs.
* One unknotted component of a link gives `D⁻²` times a sum of products of two dimensions.
* Coupons occupy runs of slots from left to right; the viewer is on the side of the framing.
-/

namespace FieldTheoryResults.SurgeryHQFT.PresentationSanity

universe w w' v' v u

open CategoryTheory MonoidalCategory TensorCat DefectTQFT PivotalCategoryB
open scoped unitInterval

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- **Example.**  The sphere with the empty graph has a presentation without strands. -/
theorem exists_presentation_empty :
    ∃ Q : SurgeryPresentation (emptyFilling S φ), Q.slots = 0 ∧ Q.components = 0 :=
  ⟨emptyPresentation S φ, rfl, rfl⟩

/-- **Example.**  The round loop through one coupon is drawn on one strand in one turn. -/
theorem exists_presentation_loop (V : C) (hV : S.grading.component 1 V)
    (f : loopObj S V ⟶ loopObj S V) :
    ∃ Q : SurgeryPresentation (loopFilling S φ hV f),
      Q.slots = 1 ∧ Q.components = 0 ∧ ∀ a, Q.turns a = 1 :=
  ⟨loopPresentation S φ hV f, rfl, rfl, fun _ => rfl⟩

/-- A presentation has as many slots as labels on the row of the inputs. -/
theorem length_top {P : Filling S φ} (Q : SurgeryPresentation P) :
    (layerTop P.drawnInputs Q.shift Q.segments).length = Q.slots :=
  Q.length_eq

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **Value.**  Without link and graph the value is `D⁻¹ dim 1`. -/
theorem value_empty (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) :
    (emptyPresentation S φ).value D N R hR = D⁻¹ * scalarDim k (𝟙_ C) := by
  unfold SurgeryPresentation.value couponBraidTrace
  simp only [emptyPresentation]
  rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num, zpow_neg_one]
  refine congrArg (D⁻¹ * ·) ((@Fintype.sum_subsingleton _ _ _ _
    ⟨fun _ _ => funext fun c => c.elim0⟩ _ (fun c => c.elim0)).trans ?_)
  refine (congrArg₂ (· * ·) Finset.prod_empty rfl).trans ((one_mul _).trans ?_)
  change scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl ≫ 𝟙 (𝟙_ C)) = _
  rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  rfl

/-- **Value.**  The sphere without graph has a presentation without link of value `D⁻¹ dim 1`. -/
theorem exists_value_empty (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) :
    ∃ Q : SurgeryPresentation (emptyFilling S φ),
      Q.components = 0 ∧ Q.value D N R hR = D⁻¹ * scalarDim k (𝟙_ C) :=
  ⟨emptyPresentation S φ, rfl, value_empty S φ D N R hR⟩

/-- **Value.**  The loop with the identity has the value `D⁻¹` times the dimension of its colour
moved by the neutral element. -/
theorem value_loop (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) (V : C) (hV : S.grading.component 1 V) :
    (loopPresentation S φ hV (𝟙 _)).value D N R hR = D⁻¹ * scalarDim k ((S.action.F 1).obj V) := by
  unfold SurgeryPresentation.value couponBraidTrace
  simp only [loopPresentation]
  rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num, zpow_neg_one]
  refine congrArg (D⁻¹ * ·) ((@Fintype.sum_subsingleton _ _ _ _
    ⟨fun _ _ => funext fun c => c.elim0⟩ _ (fun c => c.elim0)).trans ?_)
  refine (congrArg₂ (· * ·) Finset.prod_empty rfl).trans ((one_mul _).trans ?_)
  have key : ∀ {A B B' Z : C} (F : C ⥤ C) (α : A ≅ B ⊗ B') (β : B ≅ F.obj Z),
      scalarTrace k (𝟙 A ≫ eqToHom rfl ≫ α.hom ≫
        ((β.hom ≫ F.map (eqToHom rfl ≫ 𝟙 Z ≫ eqToHom rfl) ≫ β.inv) ⊗ₘ 𝟙 B') ≫ α.inv) =
      scalarDim k A := fun F α β => by simp; rfl
  refine (key (S.action.F 1)
    (rowAppendIso S (Sum.elim (fun _ => V) fun c : Fin 0 => c.elim0)
      [((1 : G) * 1, Sum.inl (⟨(0 : Fin 1), (0 : Fin 1)⟩ : loopGraph.Arc))] [])
    (rowMoveIso S _ 1 [((1 : G), Sum.inl (⟨(0 : Fin 1), (0 : Fin 1)⟩ : loopGraph.Arc))])).trans ?_
  exact (scalarDim_eq_of_iso k (ρ_ ((S.action.F (1 * 1)).obj V))).trans (by rw [one_mul])

/-- **The notion back.**  Without link and graph the value is that of the empty braid in the
surgery invariant of manifolds without graphs, whose signature is zero. -/
theorem value_empty_eq_xSurgeryValue (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) (t : Fin 0 → G)
    (d : ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool)) → G)
    (ht : wordRow d [] (slotRow [] t) = slotRow [] t) :
    (emptyPresentation S φ).value D N R hR = xSurgeryValue k S D N R hR [] t d ht := by
  rw [value_empty, SurgeryInvariantSanity.xSurgeryValue_empty]

/-- **Value.**  A presentation by one component on one strand and no graph has the value `D⁻²`
times the sum over the simple objects of its degree of the dimension times that of the colour
moved by the label of the slot. -/
theorem value_strand {P : Filling S φ} (Q : SurgeryPresentation P) (D : k) (N : G → ℕ)
    (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i))
    (hm : Q.components = 1) (hw : Q.word = []) (c : Fin Q.components) (t : G)
    (hs : Q.segments = [Sum.inr (t, Sum.inr c)]) :
    Q.value D N R hR = D ^ (-2 : ℤ) * ∑ i, scalarDim k (R (Q.linkDegree c) i) *
      scalarDim k ((S.action.F t).obj (R (Q.linkDegree c) i)) := by
  obtain ⟨n, m, w, segs, _, shift, _, _, he⟩ := Q
  dsimp only at *
  subst hm hw
  change Fin 1 at c
  subst hs
  obtain rfl : c = 0 := Subsingleton.elim _ _
  unfold SurgeryPresentation.value couponBraidTrace
  refine congrArg₂ (· * ·) (by norm_num) ?_
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun l => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_unique _) ?_
  dsimp only [SurgeryPresentation.drawnColour, wordHom]
  have key : ∀ {A B E : C} (e : A ≅ B ⊗ E),
      scalarTrace k (𝟙 A ≫ eqToHom rfl ≫ e.hom ≫ (𝟙 B ⊗ₘ 𝟙 E) ≫ e.inv) = scalarDim k A :=
    fun e => by simp; rfl
  refine (key (rowAppendIso S _ [_] [])).trans ?_
  exact scalarDim_eq_of_iso k (ρ_ _)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k₀ : Fin n)

/-- A strand stands still in its slot after the coupons, up to the angle `π / 2`. -/
theorem drawnPoint_zero_nil (θ : ℝ) :
    drawnPoint ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) θ = 0 := by
  simp [drawnPoint, Braid.strand, Fin.val_eq_zero]

/-- An arc of `r` turns starts at the angle `π / 4` and ends a quarter turn short of `r` turns. -/
theorem drawnAngle_ends (r : ℕ) :
    drawnAngle r 0 = Real.pi / 4 ∧
      drawnAngle r 1 = -(Real.pi / 4) + 2 * Real.pi * r := by
  refine ⟨by simp [drawnAngle, Real.smoothTransition.zero_of_nonpos], ?_⟩
  rw [drawnAngle, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- At its first point a drawn arc is at the port of its slot on the bottom of the drawn coupon,
with the same thickening. -/
theorem drawnArc_start {p i r t : ℕ} (s z : ℝ) (k₀ : Fin n) (hk : (k₀ : ℕ) = p + i) (hi : i < r)
    (hstill : drawnPoint w k₀ (Real.pi / 4) = (k₀ : ℕ)) :
    drawnArc w k₀ t (s, 1, z) = drawnCoupon n p r (portPlace r i s, 0, z) := by
  have hr : (0 : ℝ) < 4 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  simp only [drawnArc, drawnCoupon, sub_self, (drawnAngle_ends t).1, hstill, hk]
  congr 1
  · have h : ((p : ℝ) - 3 / 8 + portPlace r i s * ((r : ℝ) - 1 / 4)) =
        ((p : ℝ) + i) + (s - 1 / 2) / 4 := by
      have e : portPlace r i s * ((r : ℝ) - 1 / 4) = (4 * (i : ℝ) + 1 + s) / 4 := by
        rw [portPlace]
        field_simp
      rw [e]
      ring
    rw [h]
    push_cast
    ring
  · ring

/-- At the angle `π / 4`, where the arcs leave the coupons, every strand is in its slot. -/
theorem drawnPoint_quarter : drawnPoint w k₀ (Real.pi / 4) = (k₀ : ℕ) := by
  have hf : Real.pi / 4 / (2 * Real.pi) = (1 : ℝ) / 8 := by
    field_simp
    norm_num
  unfold drawnPoint
  rw [hf, show ⌊(1 : ℝ) / 8⌋ = 0 by norm_num [Int.floor_eq_iff],
    show Int.fract ((1 : ℝ) / 8) = 1 / 8 by
      rw [Int.fract_eq_self]; norm_num]
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
  exact Braid.strand_of_nonpos w k₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- Just below the page, at the angle `2π - π / 4`, the strand is in the slot to which the word
sends it. -/
theorem drawnPoint_last :
    drawnPoint w k₀ (7 * Real.pi / 4) = (Braid.strandPerm w k₀ : ℕ) := by
  have hf : 7 * Real.pi / 4 / (2 * Real.pi) = (7 : ℝ) / 8 := by
    field_simp
    ring
  unfold drawnPoint
  rw [hf, show ⌊(7 : ℝ) / 8⌋ = 0 by norm_num [Int.floor_eq_iff],
    show Int.fract ((7 : ℝ) / 8) = 7 / 8 by
      rw [Int.fract_eq_self]; norm_num]
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
  exact Braid.strand_of_length_le w k₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- One turn later the strand is back on the page, in the slot to which the word sends it. -/
theorem drawnPoint_next_turn :
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k₀ : Fin n),
      drawnPoint w k₀ (9 * Real.pi / 4) = (Braid.strandPerm w k₀ : ℕ) := by
  intro n w k₀
  have hf : 9 * Real.pi / 4 / (2 * Real.pi) = (9 : ℝ) / 8 := by
    field_simp
    ring
  unfold drawnPoint
  rw [hf, show ⌊(9 : ℝ) / 8⌋ = 1 by norm_num [Int.floor_eq_iff],
    show Int.fract ((9 : ℝ) / 8) = 1 / 8 by
      rw [Int.fract, show ⌊(9 : ℝ) / 8⌋ = 1 by norm_num [Int.floor_eq_iff]]; norm_num]
  rw [zpow_one]
  exact Braid.strand_of_nonpos w _ (by nlinarith [Nat.cast_nonneg (α := ℝ) w.length])

/-- At the angle `π` the one crossing of a word is half made: the strand from the left is behind,
in the middle between the slots. -/
theorem drawnPoint_half :
    drawnPoint [((0 : Fin (2 - 1)), true)] (0 : Fin 2) Real.pi = 1 / 2 + 1 / 2 * Complex.I := by
  have hf : Real.pi / (2 * Real.pi) = (1 : ℝ) / 2 := by field_simp
  have hs : Real.smoothTransition (1 / 2) = 1 / 2 := by
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp [(expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)).ne']
    ring
  unfold drawnPoint
  rw [hf, show ⌊(1 : ℝ) / 2⌋ = 0 by norm_num [Int.floor_eq_iff],
    show Int.fract ((1 : ℝ) / 2) = 1 / 2 by rw [Int.fract_eq_self]; norm_num]
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, List.length_singleton, Nat.cast_one]
  rw [show (1 : ℝ) * (2 * (1 / 2) - 1 / 2) = 1 / 2 by norm_num]
  unfold Braid.strand Braid.halfTurn
  rw [if_pos (by norm_num)]
  split_ifs with h
  · simp only [Braid.turnAngle, hs, cond_true, Fin.val_zero, Nat.cast_zero]
    rw [show ((-Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  all_goals exact absurd rfl h

/-- The arc of one turn on one strand comes back onto the top base of its coupon, at the port. -/
theorem drawnArc_end :
    ∀ s z : ℝ, drawnArc ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) 1 (s, 0, z) =
      drawnCoupon 1 0 1 (portPlace 1 0 s, 1, z) := by
  intro s z
  simp only [drawnArc, drawnCoupon, sub_zero, (drawnAngle_ends 1).2, drawnPoint, Braid.strand]
  unfold spacePoint
  rw [Nat.cast_one, mul_one,
    show -(Real.pi / 4) + 2 * Real.pi = Real.pi / 4 * (1 - 2 * 1) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Braid.ClosedBraid.cyl_add_int_mul_two_pi]
  congr 2
  simp [portPlace, Fin.val_eq_zero]
  ring

/-- The viewer is on the side of the framing: the parallel copy of a drawn coupon is above the
page, higher by one eighth. -/
theorem drawnCoupon_height (m p r : ℕ) (s t z : ℝ) : drawnCoupon m p r (s, t, z) 2 = z / 8 := by
  simp [drawnCoupon, spacePoint, Braid.ClosedBraid.pagePos, Braid.ClosedBraid.cyl]

/-- The first base of a coupon to the left is nearer to the outside: a coupon runs from left to
right in the picture. -/
theorem drawnCoupon_left_right :
    drawnCoupon 3 1 1 (0, 1 / 2, 0) 0 = 19 / 8 ∧ drawnCoupon 3 1 1 (1, 1 / 2, 0) 0 = 13 / 8 := by
  norm_num [drawnCoupon, spacePoint, Braid.ClosedBraid.pagePos, Braid.ClosedBraid.cyl]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The loop's only coupon starts in the slot `0`, and after one passing strand in the slot `1`. -/
theorem firstSlot_values (V : C) (hV : S.grading.component 1 V) (f : loopObj S V ⟶ loopObj S V)
    (a : Unit) :
    (loopFilling S φ hV f).firstSlot [.inl (0 : Fin 1), Sum.inr a] (0 : Fin 1) = 0 ∧
      (loopFilling S φ hV f).firstSlot [Sum.inr a, .inl (0 : Fin 1)] (0 : Fin 1) = 1 :=
  ⟨rfl, rfl⟩

end FieldTheoryResults.SurgeryHQFT.PresentationSanity
