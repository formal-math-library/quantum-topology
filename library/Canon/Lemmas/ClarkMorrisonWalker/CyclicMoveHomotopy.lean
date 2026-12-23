/-
Chain maps of the cyclic closed third move that vanish on the retract are null homotopic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMap
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSplit
import Mathlib.Algebra.Homology.Homotopy

/-!
# Null homotopies on the cyclic closed third move

A chain map between the two complexes that vanishes on the inclusion of the retract is null
homotopic, for every ring and every unit `ω`: it factors through the cap of the small circle and the
surface back onto it from the state after it.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.nullHomotopic_of_retract`: such a map is null homotopic.
* `ClarkMorrisonWalker.CyclicClosure.nullHomotopic_of_entries`: the case `ω = 1` modulo two.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A chain map has no entries between states of different heights. -/
theorem chainEntry_eq_zero_of_height
    (ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    {a : frame₀.toCode.1.State} {b : frame₁.toCode.1.State}
    (h : ¬ frame₁.toCode.1.stateHeight frame₁.toCode.2 b =
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a) : chainEntry ψ a b = 0 :=
  dif_neg h

/-- Between states of one height an entry is an entry of the component there. -/
theorem chainEntry_layer (ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    {r : ℤ} (s : frame₀.toCode.1.StateLayer frame₀.toCode.2 r)
    (t : frame₁.toCode.1.StateLayer frame₁.toCode.2 r) : chainEntry ψ s.1 t.1 = ψ.f r s t := by
  obtain ⟨a, rfl⟩ := s
  exact dif_pos t.2

/-- The entries of a chain map commute with the edges of the two cubes. -/
theorem chainEntry_comm (ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    (a : frame₀.toCode.1.State) (b : frame₁.toCode.1.State) :
    ∑ t, chainEntry ψ a t ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω t b =
      ∑ t, frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω a t ≫ chainEntry ψ t b := by
  by_cases hb : frame₁.toCode.1.stateHeight frame₁.toCode.2 b =
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a + 1
  · let r := frame₀.toCode.1.stateHeight frame₀.toCode.2 a
    have h := congrFun (congrFun (ψ.comm r (r + 1)) ⟨a, rfl⟩) ⟨b, hb⟩
    refine ((sum_layer (P := fun t => frame₁.toCode.1.stateHeight frame₁.toCode.2 t = r) _
      fun t ht => ?_).symm.trans (Eq.trans ?_ (h.trans ?_))).trans
      (sum_layer (P := fun t => frame₀.toCode.1.stateHeight frame₀.toCode.2 t = r + 1) _
        fun t ht => ?_)
    · exact (congrArg (· ≫ _) (chainEntry_eq_zero_of_height ψ ht)).trans Limits.zero_comp
    · refine Eq.trans ?_ ((Mat_.comp_apply _ _ _ _).symm.trans (congrFun (congrFun
        (congrArg (ψ.f r ≫ ·) (CochainComplex.of_d
          (frame₁.toCode.1.cubeObj frame₁.toCode.2 _ _)
          (frame₁.toCode.1.cubeDifferential frame₁.toCode.2 R ω) r).symm) _) _))
      exact Finset.sum_congr rfl fun t _ => congrArg (· ≫ _) (dif_pos t.2)
    · refine (congrFun (congrFun (congrArg (· ≫ ψ.f (r + 1)) (CochainComplex.of_d
        (frame₀.toCode.1.cubeObj frame₀.toCode.2 _ _)
        (frame₀.toCode.1.cubeDifferential frame₀.toCode.2 R ω) r)) _) _).trans
        ((Mat_.comp_apply _ _ _ _).trans (Finset.sum_congr rfl fun t _ => congrArg (_ ≫ ·) ?_))
      exact (chainEntry_layer ψ t ⟨b, hb⟩).symm
    · exact (congrArg (· ≫ _) (edgeMap_eq_zero_of_height ht)).trans Limits.zero_comp
  · rw [Finset.sum_eq_zero fun t _ => ?_, Finset.sum_eq_zero fun t _ => ?_]
    · by_cases ht : frame₀.toCode.1.stateHeight frame₀.toCode.2 t =
          frame₀.toCode.1.stateHeight frame₀.toCode.2 a + 1
      · exact (congrArg (_ ≫ ·) (chainEntry_eq_zero_of_height ψ fun e => hb (e.trans ht))).trans
          Limits.comp_zero
      · exact (congrArg (· ≫ _) (edgeMap_eq_zero_of_height ht)).trans Limits.zero_comp
    · by_cases ht : frame₁.toCode.1.stateHeight frame₁.toCode.2 t =
          frame₀.toCode.1.stateHeight frame₀.toCode.2 a
      · exact (congrArg (_ ≫ ·) (edgeMap_eq_zero_of_height fun e =>
          hb (e.trans (congrArg (· + 1) ht)))).trans Limits.comp_zero
      · exact (congrArg (· ≫ _) (chainEntry_eq_zero_of_height ψ ht)).trans Limits.zero_comp

/-- The maps between layers with given entries. -/
def entryHom (H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b) (r r' : ℤ) :
    frame₀.toCode.1.cubeObj frame₀.toCode.2 R ω r ⟶
      frame₁.toCode.1.cubeObj frame₁.toCode.2 R ω r' :=
  fun s t => H s.1 t.1

/-- An entry of a differential followed by maps between layers. -/
theorem differential_entryHom_apply
    (H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b) (r r' : ℤ)
    (s : frame₀.toCode.1.StateLayer frame₀.toCode.2 r)
    (t : frame₁.toCode.1.StateLayer frame₁.toCode.2 r') :
    (frame₀.toCode.1.cubeDifferential frame₀.toCode.2 R ω r ≫ entryHom H (r + 1) r') s t =
      ∑ u, frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω s.1 u ≫ H u t.1 :=
  (Mat_.comp_apply _ _ _ _).trans (sum_layer
    (P := fun u => frame₀.toCode.1.stateHeight frame₀.toCode.2 u = r + 1)
    (fun u => frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω s.1 u ≫ H u t.1) fun _ hu =>
      (congrArg (· ≫ _) (edgeMap_eq_zero_of_height fun e =>
        hu (e.trans (congrArg (· + 1) s.2)))).trans Limits.zero_comp)

/-- An entry of maps between layers followed by a differential. -/
theorem entryHom_differential_apply
    (H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b) (r r' : ℤ)
    (s : frame₀.toCode.1.StateLayer frame₀.toCode.2 r)
    (t : frame₁.toCode.1.StateLayer frame₁.toCode.2 (r' + 1)) :
    (entryHom H r r' ≫ frame₁.toCode.1.cubeDifferential frame₁.toCode.2 R ω r') s t =
      ∑ u, H s.1 u ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω u t.1 :=
  (Mat_.comp_apply _ _ _ _).trans (sum_layer
    (P := fun u => frame₁.toCode.1.stateHeight frame₁.toCode.2 u = r')
    (fun u => H s.1 u ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω u t.1) fun _ hu =>
      (congrArg (_ ≫ ·) (edgeMap_eq_zero_of_height fun e =>
        hu (add_right_cancel (e.symm.trans t.2)))).trans Limits.comp_zero)

/-- Maps that lower the height by one give a null homotopy. -/
def nullHomotopyOfEntries (ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    (H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b)
    (hH : ∀ a b, frame₁.toCode.1.stateHeight frame₁.toCode.2 b + 1 ≠
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a → H a b = 0)
    (h : ∀ a b, chainEntry ψ a b =
      ∑ t, frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω a t ≫ H t b +
        ∑ t, H a t ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω t b) :
    Homotopy ψ 0 where
  hom := entryHom H
  zero i j hij := funext fun s => funext fun t => hH s.1 t.1 fun e => hij (by
    rw [ComplexShape.up_Rel]; exact (congrArg (· + 1) t.2).symm.trans (e.trans s.2))
  comm i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (dNext_eq _ (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) by simp))
      (prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) by simp))) rfl).trans (add_zero _)).symm
    funext s t
    refine (chainEntry_layer ψ s t).symm.trans ((h s.1 t.1).trans ?_)
    exact congrArg₂ (· + ·)
      ((differential_entryHom_apply H (j + 1) (j + 1) s t).symm.trans
        (congrFun (congrFun (congrArg (· ≫ entryHom H (j + 1 + 1) (j + 1)) (CochainComplex.of_d
          (frame₀.toCode.1.cubeObj frame₀.toCode.2 _ _)
          (frame₀.toCode.1.cubeDifferential frame₀.toCode.2 R ω) (j + 1))).symm s) t))
      ((entryHom_differential_apply H (j + 1) j s t).symm.trans
        (congrFun (congrFun (congrArg (entryHom H (j + 1) j ≫ ·) (CochainComplex.of_d
          (frame₁.toCode.1.cubeObj frame₁.toCode.2 _ _)
          (frame₁.toCode.1.cubeDifferential frame₁.toCode.2 R ω) j)).symm s) t))

/-- The entries of the homotopy. -/
def splitEntry (δ : ∀ i j, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)) :
    ∀ i j : Fin 8, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)
  | 1, j => ((ω⁻¹ : Rˣ) : R) • (capHom ≫ δ 0 j)
  | 2, j => ((ω⁻¹ : Rˣ) : R) • (highCirc ≫ δ 1 j)
  | _, _ => 0

/-- **A chain map that vanishes on the inclusion of the retract is null homotopic**: it is zero on
the isotopy layer, and on the straight state less `ω⁻¹` times the inclusion. -/
theorem nullHomotopic_of_retract (ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    (h4 : ∀ i j : Fin 8, 4 ≤ i.val → chainEntry ψ (num₀ i) (num₁ j) = 0)
    (h3 : ∀ j : Fin 8, chainEntry ψ straight₀ (num₁ j) =
      ((ω⁻¹ : Rˣ) : R) • (incl ≫ chainEntry ψ circ₀ (num₁ j))) :
    Nonempty (Homotopy ψ 0) := by
  let u : R := ((ω⁻¹ : Rˣ) : R)
  have hu : u * (ω : R) = 1 := Units.inv_mul ω
  let δ : ∀ i j, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j) := fun i j =>
    chainEntry ψ (num₀ i) (num₁ j)
  let δ₁ : ∀ j, stateObject R ω frame₀ circ₀ ⟶ stateObject R ω frame₁ (num₁ j) := fun j =>
    chainEntry ψ circ₀ (num₁ j)
  have hincl : (incl : stateObject R ω frame₀ straight₀ ⟶ _) =
      sad₀ straight₀ high₀ ≫ highCirc := by
    have e := congrArg (incl ≫ ·) (id_circ (R := R) (ω := ω))
    simp only [Category.comp_id, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
      inclusion_capCircle, Limits.zero_comp, zero_add, inclusion_saddle, Linear.smul_comp,
      smul_smul, Units.inv_mul, one_smul] at e
    exact e
  have hX : (sad₀ low₀ circ₀ : stateObject R ω frame₀ low₀ ⟶ _) =
      (ω : R) • lowCirc + u • (sad₀ low₀ straight₀ ≫ incl) := by
    have e := congrArg (sad₀ low₀ circ₀ ≫ ·) (id_circ (R := R) (ω := ω))
    simp only [Category.comp_id, Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
      saddle_capCircle, Linear.smul_comp, Category.id_comp] at e
    rwa [← square_low_high, Category.assoc, ← hincl] at e
  have hcomm : ∀ i j, ∑ u, δ i u ≫ diff₁ u j = ∑ k, diff₀ i k ≫ δ k j := fun i j =>
    ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl fun u _ =>
      congrArg (_ ≫ ·) (edgeMap₁ u j))).symm.trans
      ((chainEntry_comm ψ (num₀ i) (num₁ j)).trans ((sum_numbered num₀_bijective _).trans
        (Finset.sum_congr rfl fun k _ => congrArg (· ≫ _) (edgeMap₀ i k))))
  have single : ∀ (i k : Fin 8) (c : R), isEdge i k = true → edgeSign i k = c →
      (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) = c • sad₀ (num₀ i) (num₀ k) :=
    fun i k c h hc => by rw [diff₀, if_pos h, hc]
  have noEdge : ∀ (i k : Fin 8), isEdge i k = false →
      (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) = 0 :=
    fun i k h => by rw [diff₀, h, if_neg Bool.false_ne_true]
  have c0 : ∀ j, ∑ v, δ 0 v ≫ diff₁ v j = (ω : R) • (lowCirc ≫ δ₁ j) := fun j => by
    refine (hcomm 0 j).trans
      ((Fintype.sum_eq_add (1 : Fin 8) 3 (by decide) fun k hk => ?_).trans ?_)
    · by_cases hk4 : k = 4
      · subst hk4; exact (congrArg (_ ≫ ·) (h4 4 j (by decide))).trans Limits.comp_zero
      · rw [noEdge 0 k (by revert hk hk4 k; decide), Limits.zero_comp]
    · rw [single 0 1 1 rfl (by simp [edgeSign, negEdges]),
        single 0 3 (-1) rfl (by simp [edgeSign, negEdges]),
        show δ 3 j = u • (incl ≫ δ₁ j) from h3 j, one_smul]
      have e : ∀ (x : stateObject R ω frame₀ low₀ ⟶ stateObject R ω frame₀ straight₀),
          sad₀ low₀ circ₀ = (ω : R) • lowCirc + u • (x ≫ incl) →
          sad₀ low₀ circ₀ ≫ δ₁ j + ((-1 : R) • x) ≫ (u • (incl ≫ δ₁ j)) =
            (ω : R) • (lowCirc ≫ δ₁ j) := fun x hx => by
        rw [hx, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, smul_smul, neg_one_mul, neg_smul,
          add_neg_cancel_right]
      exact e _ hX
  have c1 : ∀ j, ∑ v, δ 1 v ≫ diff₁ v j = sad₀ circ₀ high₀ ≫ δ 2 j := fun j => by
    refine (hcomm 1 j).trans ((Finset.sum_eq_single (2 : Fin 8) (fun k _ hk => ?_) (by simp)).trans
      ?_)
    · by_cases hk5 : k = 5
      · subst hk5; exact (congrArg (_ ≫ ·) (h4 5 j (by decide))).trans Limits.comp_zero
      · rw [noEdge 1 k (by revert hk hk5 k; decide), Limits.zero_comp]
    · rw [single 1 2 1 rfl (by simp [edgeSign, negEdges]), one_smul]
      rfl
  let H : ∀ a b, stateObject R ω frame₀ a ⟶ stateObject R ω frame₁ b :=
    spread (X := stateObject R ω frame₀) (Y := stateObject R ω frame₁) num₀ num₁ (splitEntry δ)
  have hsp : ∀ i j, H (num₀ i) (num₁ j) = splitEntry δ i j := fun i j =>
    spread_apply (X := stateObject R ω frame₀) (Y := stateObject R ω frame₁) num₀_bijective.1
      num₁_bijective.1 _ i j
  refine ⟨nullHomotopyOfEntries ψ H (fun a b hab => ?_) fun a b => ?_⟩
  · obtain ⟨i, rfl⟩ := num₀_bijective.2 a
    obtain ⟨j, rfl⟩ := num₁_bijective.2 b
    refine (hsp i j).trans ?_
    have hz : ∀ k : Fin 8, frame₀.toCode.1.stateHeight frame₀.toCode.2 (num₀ k) + 1 =
        frame₀.toCode.1.stateHeight frame₀.toCode.2 (num₀ i) → δ k j = 0 := fun k hk =>
      chainEntry_eq_zero_of_height ψ fun e => hab ((congrArg (· + 1) e).trans hk)
    fin_cases i
    all_goals first
      | rfl
      | exact (congrArg (fun x => u • (capHom ≫ x)) (hz 0 (by decide +kernel))).trans
          ((congrArg (u • ·) Limits.comp_zero).trans (smul_zero u))
      | exact (congrArg (fun x => u • (highCirc ≫ x)) (hz 1 (by decide +kernel))).trans
          ((congrArg (u • ·) Limits.comp_zero).trans (smul_zero u))
  · obtain ⟨i, rfl⟩ := num₀_bijective.2 a
    obtain ⟨j, rfl⟩ := num₁_bijective.2 b
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      ((sum_numbered num₀_bijective _).trans (Finset.sum_congr rfl fun k _ =>
        congrArg₂ (· ≫ ·) (edgeMap₀ i k) (hsp k j)))
      ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl fun v _ =>
        congrArg₂ (· ≫ ·) (hsp i v) (edgeMap₁ v j)))).symm
    show δ i j = _
    have left : ∀ k : Fin 8, k ≠ 1 → k ≠ 2 → splitEntry δ k j = 0 := fun k hk₁ hk₂ => by
      fin_cases k <;> first | rfl | exact absurd rfl hk₁ | exact absurd rfl hk₂
    have right : i ≠ 1 → i ≠ 2 → ∑ v, splitEntry δ i v ≫ diff₁ v j = 0 :=
      fun h₁ h₂ => Finset.sum_eq_zero fun v _ => (congrArg (· ≫ _) (by
        fin_cases i <;> first | rfl | exact absurd rfl h₁ | exact absurd rfl h₂)).trans
          Limits.zero_comp
    have sum₀ : ∑ k, diff₀ i k ≫ splitEntry δ k j =
        diff₀ i 1 ≫ (u • (capHom ≫ δ 0 j)) + diff₀ i 2 ≫ (u • (highCirc ≫ δ 1 j)) :=
      Fintype.sum_eq_add (1 : Fin 8) 2 (by decide) fun k hk => by
        rw [left k hk.1 hk.2, Limits.comp_zero]
    have rightRow : ∀ {X : DisCob R ω} (f : stateObject R ω frame₀ (num₀ i) ⟶ X)
        (x : ∀ v, X ⟶ stateObject R ω frame₁ (num₁ v)),
        (∀ v, splitEntry δ i v = u • (f ≫ x v)) →
        ∑ v, splitEntry δ i v ≫ diff₁ v j = u • (f ≫ ∑ v, x v ≫ diff₁ v j) := by
      intro X f x hx
      simp only [hx, Linear.smul_comp, Category.assoc, ← Finset.smul_sum, Preadditive.comp_sum]
    have undo : ∀ {A B X : DisCob R ω} (f : A ⟶ B) (g : B ⟶ A) (x : A ⟶ X),
        f ≫ g = (ω : R) • 𝟙 A → u • (f ≫ g ≫ x) = x := fun f g x e => by
      rw [← Category.assoc, e, Linear.smul_comp, Category.id_comp, smul_smul, hu, one_smul]
    rw [sum₀]
    obtain rfl | rfl | rfl | rfl | hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i.val := by
      fin_cases i <;> decide
    · erw [right (by decide) (by decide), single 0 1 1 rfl (by simp [edgeSign, negEdges]),
        noEdge 0 2 rfl, one_smul, Limits.zero_comp, add_zero, add_zero, Linear.comp_smul]
      exact (undo _ _ (δ 0 j) saddle_capCircle).symm
    · erw [rightRow capHom (δ 0) (fun _ => rfl), c0, noEdge 1 1 rfl,
        single 1 2 1 rfl (by simp [edgeSign, negEdges]), one_smul, Limits.zero_comp, zero_add,
        Linear.comp_smul, Linear.comp_smul, smul_smul, hu, one_smul]
      refine (Category.id_comp (δ₁ j)).symm.trans ?_
      rw [id_circ, Preadditive.add_comp, Linear.smul_comp, Category.assoc, Category.assoc,
        add_comm]
      rfl
    · erw [rightRow highCirc (δ 1) (fun _ => rfl), c1, noEdge 2 1 rfl, noEdge 2 2 rfl,
        Limits.zero_comp, Limits.zero_comp, zero_add, zero_add]
      exact (undo _ _ (δ 2 j) highCirc_saddle).symm
    · erw [right (by decide) (by decide), noEdge 3 1 rfl,
        single 3 2 1 rfl (by simp [edgeSign, negEdges]), one_smul, Limits.zero_comp, zero_add,
        add_zero, Linear.comp_smul]
      refine (h3 j).trans (congrArg (u • ·) ?_)
      exact (congrArg (· ≫ δ₁ j) hincl).trans (Category.assoc _ _ _)
    · have key : ∀ i : Fin 8, 4 ≤ i.val →
          (isEdge i 1 = false ∧ isEdge i 2 = false) ∧ i ≠ 1 ∧ i ≠ 2 := by decide
      erw [right (key i hi).2.1 (key i hi).2.2, noEdge _ 1 (key i hi).1.1,
        noEdge _ 2 (key i hi).1.2, Limits.zero_comp, Limits.zero_comp, add_zero, add_zero]
      exact h4 _ j hi

/-- Modulo two with `ω = 1` a chain map that vanishes on the inclusion of the retract is null
homotopic. -/
theorem nullHomotopic_of_entries
    (ψ : recordComplex (ZMod 2) 1 frame₀ ⟶ recordComplex (ZMod 2) 1 frame₁)
    (h4 : ∀ i j : Fin 8, 4 ≤ i.val → chainEntry ψ (num₀ i) (num₁ j) = 0)
    (h3 : ∀ j : Fin 8,
      chainEntry ψ straight₀ (num₁ j) + incl ≫ chainEntry ψ circ₀ (num₁ j) = 0) :
    Nonempty (Homotopy ψ 0) := by
  refine nullHomotopic_of_retract ψ h4 fun j => ?_
  rw [eq_neg_of_add_eq_zero_left (h3 j), ← neg_one_smul (ZMod 2)]
  exact congrArg (· • _) (by decide)

end ClarkMorrisonWalker.CyclicClosure

end
