import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.MeasurementOnly.Dual
import Canon.Lemmas.TensorCat.Measurement.ThreeSegments

/-!
# Exchanges by measurements next to a pair

In a row of stationary anyons a vacuum pair `ā`, `a` stands between two computational anyons of
charge `a`. Adaptive measurements of the pairs `12`, `23` and `24` among these four anyons `1 2 3 4`
exchange the two computational anyons, in either direction, and restore the pair.

## Main results

* `Anyon.rowMeasurement`: the three measurements at a place of a row.
* `Anyon.exists_carries_row`: the exchanges beside any anyons and pairs on both sides.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open TensorCat.Measurement (atFirst pairFirst Carries threeSegments)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The charge measurements of three pairs of the anyons at the places `k`, `k + 1`, `k + 2`,
`k + 3` of a row: of the first two, of the middle two, and of those at `k + 1` and `k + 3`, along
a segment that passes behind the anyon between them. -/
noncomputable def rowMeasurement (k : ℕ) (l : List C) :
    Fin 3 → SimpleClass C → (chargeTensor l ⟶ chargeTensor l) :=
  ![fun z => adjacentProj z k l, fun z => adjacentProj z (k + 1) l,
    fun z => (crossAt (k + 2) l).hom ≫ adjacentProj z (k + 1) (swapAt (k + 2) l) ≫
      (crossAt (k + 2) l).inv]

/-- The three measurements behind a further anyon. -/
theorem rowMeasurement_cons (x : C) (k : ℕ) (l : List C) (i : Fin 3) (z : SimpleClass C) :
    rowMeasurement (k + 1) (x :: l) i z = x ◁ rowMeasurement k l i z := by
  fin_cases i
  · rfl
  · rfl
  · show x ◁ (crossAt (k + 2) l).hom ≫ x ◁ adjacentProj z (k + 1) (swapAt (k + 2) l) ≫
      x ◁ (crossAt (k + 2) l).inv = x ◁ (_ ≫ _ ≫ _)
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

/-- The three measurements at the front of a row. -/
theorem rowMeasurement_zero (a b : C) (l : List C) (i : Fin 3) (z : SimpleClass C) :
    rowMeasurement 0 (a :: b :: a :: a :: l) i z =
      threeSegments (fun x y z => chargeProj z (x ⊗ y)) a b (chargeTensor l) i z := by
  fin_cases i
  · rfl
  · rfl
  · refine congrArg (fun f => (crossAt 2 (a :: b :: a :: a :: l)).hom ≫
      adjacentProj z 1 (a :: b :: a :: a :: l) ≫ a ◁ b ◁ f) ?_
    exact Category.assoc _ _ _

omit [BraidedCategory C] in
/-- Preparing a layout is an isometry. -/
theorem prepare_comp_dagger : ∀ l : List (Slot C), prepare l ≫ dagger (prepare l) = 𝟙 _
  | [] => (Category.id_comp _).trans (dagger_id _)
  | .anyon (x := x) _ :: l =>
    TensorCat.Measurement.whiskerLeft_comp_dagger (a := x) (prepare_comp_dagger l)
  | .pair (x := x) hx q :: l => by
    show (prepare l ≫ pairFirst q.unitPair _) ≫ dagger (prepare l ≫ pairFirst q.unitPair _) = 𝟙 _
    rw [dagger_comp, Category.assoc,
      reassoc_of% TensorCat.Measurement.pairFirst_comp_dagger q.unitPair_isometry]
    exact prepare_comp_dagger l
  | .pairDualFirst (x := x) hx q :: l => by
    show (prepare l ≫ pairFirst q.unitPair' _) ≫ dagger (prepare l ≫ pairFirst q.unitPair' _) = 𝟙 _
    rw [dagger_comp, Category.assoc,
      reassoc_of% TensorCat.Measurement.pairFirst_comp_dagger q.unitPair'_isometry]
    exact prepare_comp_dagger l

omit [BraidedCategory C] in
/-- The preparation of a layout on the line of its points is an isometry. -/
theorem layoutPreparation_comp_dagger {n : ℕ} {b : Fin n → C} (l : List (Slot C))
    (h : computationalCharges l = List.ofFn b) :
    layoutPreparation b l h ≫ dagger (layoutPreparation b l h) = 𝟙 _ := by
  simp only [layoutPreparation, dagger_comp, DaggerCategory.dagger_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% prepare_comp_dagger l]
  simp

variable [IsUnitaryBraidedFusion C] [Fintype (SimpleClass C)] {a : C} [ha : Simple a]

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- The standard projections of all outcomes add up to the identity. -/
theorem sum_adjacentProj : ∀ (i : ℕ) (l : List C), i + 1 < l.length →
    ∑ z, adjacentProj z i l = 𝟙 (chargeTensor l)
  | 0, a :: b :: l, _ => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    change ∑ z, (α_ a b (chargeTensor l)).inv ≫ chargeProj z (a ⊗ b) ▷ chargeTensor l ≫
      (α_ a b (chargeTensor l)).hom = _
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.sum_whiskerRight,
      sum_chargeProj, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rfl
  | 0, [_], h | 0, [], h | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    change ∑ z, a ◁ adjacentProj z i l = _
    rw [← CategoryTheory.whiskerLeft_sum, sum_adjacentProj i l (by simpa using h)]
    exact MonoidalCategory.whiskerLeft_id a _

/-- The measurements along curves are complete families of orthogonal projections. -/
theorem isMeasurement_curveProj {N : ℕ} (x : Fin N → C) :
    TensorCat.Measurement.IsMeasurement fun (γ : PairCurve N) z => curveProj z γ x := by
  refine ⟨fun γ z => dagger_curveProj z γ x, fun γ z => curveProj_comp_self z γ x, fun γ => ?_⟩
  simp only [curveProj, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  rw [sum_adjacentProj _ _ (by have := γ.2.isLt; simp; omega), Category.id_comp]
  exact braidMor_inv_comp γ.1 _ x (fun _ => rfl) _

/-- Two computational anyons of charge `a` with a pair `ā`, `a` between them, in front of `l`. -/
abbrev pairBetween (p : UnitaryDual a) (l : List (Slot C)) : List (Slot C) :=
  .anyon ha :: .pairDualFirst ha p :: .anyon ha :: l

/-- The exchange at the front of a row. -/
theorem exists_carries_row_nil (p : UnitaryDual a) (l : List (Slot C)) :
    let r := pairBetween p l
    (∃ next : List (SimpleClass C) → Option (Fin 3),
      Carries (rowMeasurement 0 (allCharges r)) next (prepare r)
        ((crossAt 0 (computationalCharges r)).hom ≫ prepare r)) ∧
    ∃ next : List (SimpleClass C) → Option (Fin 3),
      Carries (rowMeasurement 0 (allCharges r)) next (prepare r)
        ((crossAt 0 (computationalCharges r)).inv ≫ prepare r) := by
  intro r
  let T := chargeTensor (allCharges l)
  let L : a ⊗ (a ⊗ chargeTensor (computationalCharges l)) ⟶ a ⊗ (a ⊗ T) :=
    a ◁ a ◁ prepare l
  let W : a ⊗ (a ⊗ T) ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ T))) := a ◁ pairFirst p.unitPair' (a ⊗ T)
  have hLi : L ≫ dagger L = 𝟙 _ := TensorCat.Measurement.whiskerLeft_comp_dagger
    (TensorCat.Measurement.whiskerLeft_comp_dagger (prepare_comp_dagger l))
  have hWi : W ≫ dagger W = 𝟙 _ := TensorCat.Measurement.whiskerLeft_comp_dagger
    (TensorCat.Measurement.pairFirst_comp_dagger p.unitPair'_isometry _)
  have hprep : prepare r = L ≫ W := MonoidalCategory.whiskerLeft_comp _ _ _
  have key : ∀ c : a ⊗ a ⟶ a ⊗ a,
      (∃ next : List (SimpleClass C) → Option (Fin 3),
        Carries (threeSegments (fun x y z => chargeProj z (x ⊗ y)) a p.dual T) next W
          (atFirst c T ≫ W)) →
      ∃ next : List (SimpleClass C) → Option (Fin 3),
        Carries (rowMeasurement 0 (allCharges r)) next (prepare r)
          (show chargeTensor (computationalCharges r) ⟶ chargeTensor (allCharges r) from
            atFirst c (chargeTensor (computationalCharges l)) ≫ L ≫ W) := by
    rintro c ⟨n, h⟩
    have h' := h.precomp L hLi
    rw [← Category.assoc L, show L ≫ atFirst c T = atFirst c _ ≫ L from
      TensorCat.Measurement.atFirst_naturality c (prepare l), Category.assoc] at h'
    have hm : rowMeasurement 0 (allCharges r) =
        threeSegments (fun x y z => chargeProj z (x ⊗ y)) a p.dual T :=
      funext fun i => funext fun z => rowMeasurement_zero a p.dual (allCharges l) i z
    refine ⟨n, ?_⟩
    rw [hprep]
    exact (congrArg (fun m => Carries m n (L ≫ W) (atFirst c _ ≫ L ≫ W)) hm).mpr h'
  have key' : ∀ c : a ⊗ a ⟶ a ⊗ a, (𝟙 (a ⊗ (a ⊗ T)) ≠ 0 →
      ∃ next : List (SimpleClass C) → Option (Fin 3),
        Carries (threeSegments (fun x y z => chargeProj z (x ⊗ y)) a p.dual T) next W
          (atFirst c T ≫ W)) →
      ∃ next : List (SimpleClass C) → Option (Fin 3),
        Carries (rowMeasurement 0 (allCharges r)) next (prepare r)
          (show chargeTensor (computationalCharges r) ⟶ chargeTensor (allCharges r) from
            atFirst c (chargeTensor (computationalCharges l)) ≫ L ≫ W) := by
    intro c h
    by_cases hX : 𝟙 (a ⊗ (a ⊗ T)) = 0
    · refine key c ⟨_, TensorCat.Measurement.carries_halt _ 1 ?_⟩
      rw [← Category.id_comp W, hX, Limits.zero_comp, Limits.comp_zero, smul_zero]
    · exact key c (h hX)
  have hex := TensorCat.Measurement.exists_carries_exchange
    (isChargeFamily_chargeProj (C := C)) p.exactPairing p.unitPair'_isometry T
  constructor
  · have h := key' (β_ a a).hom fun hX => (hex hX).1
    rwa [hprep] at h ⊢
  · have h := key' (β_ a a).inv fun hX => (hex hX).2
    have hi : (crossAt 0 (computationalCharges r)).inv =
        atFirst (β_ a a).inv (chargeTensor (computationalCharges l)) := Category.assoc _ _ _
    rw [hi]
    rwa [hprep] at h ⊢

section Spectators

variable {M : Type*} {X Y : C} {meas : M → SimpleClass C → (Y ⟶ Y)}
  {next : List (SimpleClass C) → Option M} {E : X ⟶ Y} {F : X ⟶ X}

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- A protocol that does `F` to the encoded state does it behind a further anyon. -/
theorem carries_behind_anyon (h : Carries meas next E (F ≫ E)) (x : C) :
    Carries (fun m z => x ◁ meas m z) next (x ◁ E) (x ◁ F ≫ x ◁ E) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact h.functor (tensorLeft x) fun f => (IsUnitaryFusion.dagger_whiskerLeft x f).symm

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- A protocol that does `F` to the encoded state does it behind a further vacuum pair. -/
theorem carries_behind_pair (h : Carries meas next E (F ≫ E)) {x y : C} {u : 𝟙_ C ⟶ x ⊗ y}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) :
    Carries (fun m z => x ◁ y ◁ meas m z) next (E ≫ pairFirst u Y) (F ≫ E ≫ pairFirst u Y) := by
  have h' := h.map id (pairFirst u Y) (TensorCat.Measurement.pairFirst_comp_dagger hu Y)
    (meas' := fun m z => x ◁ y ◁ meas m z)
    fun m z => (TensorCat.Measurement.pairFirst_naturality u (meas m z)).symm
  simpa using h'

end Spectators

/-- **Exchange by measurements beside a pair.** In a row of computational anyons and vacuum pairs
two neighbouring computational anyons of charge `a` have a pair `ā`, `a` between them. Adaptive
measurements of three pairs of these four anyons exchange the two computational anyons, in either
direction, and restore all pairs. -/
theorem exists_carries_row (p : UnitaryDual a) (l₂ : List (Slot C)) : ∀ (l₁ : List (Slot C))
    (h : swapAt (computationalCharges l₁).length (computationalCharges (l₁ ++ pairBetween p l₂)) =
      computationalCharges (l₁ ++ pairBetween p l₂)),
    (∃ next : List (SimpleClass C) → Option (Fin 3),
      Carries (rowMeasurement (allCharges l₁).length (allCharges (l₁ ++ pairBetween p l₂))) next
        (prepare (l₁ ++ pairBetween p l₂))
        (((crossAt (computationalCharges l₁).length
            (computationalCharges (l₁ ++ pairBetween p l₂))).hom ≫
          eqToHom (congrArg chargeTensor h)) ≫ prepare (l₁ ++ pairBetween p l₂))) ∧
    ∃ next : List (SimpleClass C) → Option (Fin 3),
      Carries (rowMeasurement (allCharges l₁).length (allCharges (l₁ ++ pairBetween p l₂))) next
        (prepare (l₁ ++ pairBetween p l₂))
        ((eqToHom (congrArg chargeTensor h.symm) ≫ (crossAt (computationalCharges l₁).length
            (computationalCharges (l₁ ++ pairBetween p l₂))).inv) ≫
          prepare (l₁ ++ pairBetween p l₂))
  | [], _ => by
    obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := exists_carries_row_nil p l₂
    exact ⟨⟨n₁, (congrArg (fun f => Carries _ n₁ _ (f ≫ prepare (pairBetween p l₂)))
        (Category.comp_id (crossAt 0 (computationalCharges (pairBetween p l₂))).hom)).mpr h₁⟩,
      ⟨n₂, (congrArg (fun f => Carries _ n₂ _ (f ≫ prepare (pairBetween p l₂)))
        (Category.id_comp (crossAt 0 (computationalCharges (pairBetween p l₂))).inv)).mpr h₂⟩⟩
  | .anyon (x := x) hx :: l₁, h => by
    have hm : rowMeasurement ((allCharges l₁).length + 1)
        (x :: allCharges (l₁ ++ pairBetween p l₂)) = fun i z =>
          x ◁ rowMeasurement (allCharges l₁).length (allCharges (l₁ ++ pairBetween p l₂)) i z :=
      funext fun i => funext fun z => rowMeasurement_cons x _ _ i z
    obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := exists_carries_row p l₂ l₁ (List.cons.inj h).2
    have h₁ := carries_behind_anyon h₁ x
    have h₂ := carries_behind_anyon h₂ x
    rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom] at h₁ h₂
    exact ⟨⟨n₁, (congrArg (fun m => Carries m n₁ _ _) hm).mpr h₁⟩,
      ⟨n₂, (congrArg (fun m => Carries m n₂ _ _) hm).mpr h₂⟩⟩
  | .pair (x := x) hx q :: l₁, h => by
    have hm : rowMeasurement ((allCharges l₁).length + 2)
        (x :: q.dual :: allCharges (l₁ ++ pairBetween p l₂)) = fun i z => x ◁ q.dual ◁
          rowMeasurement (allCharges l₁).length (allCharges (l₁ ++ pairBetween p l₂)) i z :=
      funext fun i => funext fun z => (rowMeasurement_cons x _ _ i z).trans
        (congrArg (x ◁ ·) (rowMeasurement_cons q.dual _ _ i z))
    obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := exists_carries_row p l₂ l₁ h
    exact ⟨⟨n₁, (congrArg (fun m => Carries m n₁ _ _) hm).mpr
        (carries_behind_pair h₁ q.unitPair_isometry)⟩,
      ⟨n₂, (congrArg (fun m => Carries m n₂ _ _) hm).mpr
        (carries_behind_pair h₂ q.unitPair_isometry)⟩⟩
  | .pairDualFirst (x := x) hx q :: l₁, h => by
    have hm : rowMeasurement ((allCharges l₁).length + 2)
        (q.dual :: x :: allCharges (l₁ ++ pairBetween p l₂)) = fun i z => q.dual ◁ x ◁
          rowMeasurement (allCharges l₁).length (allCharges (l₁ ++ pairBetween p l₂)) i z :=
      funext fun i => funext fun z => (rowMeasurement_cons q.dual _ _ i z).trans
        (congrArg (q.dual ◁ ·) (rowMeasurement_cons x _ _ i z))
    obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := exists_carries_row p l₂ l₁ h
    exact ⟨⟨n₁, (congrArg (fun m => Carries m n₁ _ _) hm).mpr
        (carries_behind_pair h₁ q.unitPair'_isometry)⟩,
      ⟨n₂, (congrArg (fun m => Carries m n₂ _ _) hm).mpr
        (carries_behind_pair h₂ q.unitPair'_isometry)⟩⟩

end Anyon
