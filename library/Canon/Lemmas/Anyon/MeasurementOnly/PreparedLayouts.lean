import Canon.Lemmas.Anyon.MeasurementOnly.VacuumPairs

/-!
# The states of a prepared layout

The states that are prepared on a row of computational anyons and ancillary pairs are those in which
a measurement of any ancillary pair is sure to find the vacuum.

## Main results

* `Anyon.existsUnique_prepare_iff`: the states of a prepared layout.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The places of the left points of the ancillary pairs of a layout. -/
def pairPlaces : List (Slot C) → List ℕ
  | [] => []
  | .anyon _ :: l => (pairPlaces l).map (· + 1)
  | .pair _ _ :: l => 0 :: (pairPlaces l).map (· + 2)
  | .pairDualFirst _ _ :: l => 0 :: (pairPlaces l).map (· + 2)

/-- The vacuum projection of the first two anyons, for a unit pair `u` of dual charges. -/
theorem adjacentProj_zero_eq {a b : C} [Simple a] (q : ExactPairing a b) {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) (l : List C) :
    adjacentProj (SimpleClass.unit ℂ C) 0 (a :: b :: l) =
      (dagger (pairFirst u (chargeTensor l)) ≫ pairFirst u (chargeTensor l) :
        chargeTensor (a :: b :: l) ⟶ chargeTensor (a :: b :: l)) := by
  refine Eq.trans ?_ (dagger_pairFirst_comp u (chargeTensor l)).symm
  exact congrArg (atFirst · (chargeTensor l)) (chargeProj_unit_eq q hu)

/-- A pair created from the vacuum is found in the vacuum, and so is every pair behind it that was
found there before. -/
theorem comp_pairFirst_comp_adjacentProj {a b X : C} [Simple a] (q : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {l : List C} {ks : List ℕ}
    {E : X ⟶ chargeTensor l}
    (hE : ∀ k ∈ ks, E ≫ adjacentProj (SimpleClass.unit ℂ C) k l = E) :
    ∀ k ∈ 0 :: ks.map (· + 2), (E ≫ pairFirst u (chargeTensor l) : X ⟶ chargeTensor (a :: b :: l)) ≫
      adjacentProj (SimpleClass.unit ℂ C) k (a :: b :: l) = E ≫ pairFirst u (chargeTensor l) := by
  intro k hk
  obtain rfl | hk := List.mem_cons.1 hk
  · rw [adjacentProj_zero_eq q hu]
    exact (Category.assoc _ _ _).trans (congrArg (E ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pairFirst_isometry hu _)).trans (Category.id_comp _))))
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
    change (E ≫ pairFirst u (chargeTensor l)) ≫ a ◁ b ◁ adjacentProj _ m l = _
    rw [Category.assoc, ← Measurement.pairFirst_naturality, reassoc_of% hE m hm]

/-- The projection onto a pair created from the vacuum behind a morphism with projection `Q` is the
vacuum projection of the pair followed by `Q`. -/
theorem dagger_comp_pairFirst {a b X : C} [Simple a] (q : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {l : List C} (E : X ⟶ chargeTensor l) :
    dagger (E ≫ pairFirst u (chargeTensor l)) ≫ E ≫ pairFirst u (chargeTensor l) =
      (adjacentProj (SimpleClass.unit ℂ C) 0 (a :: b :: l) ≫ a ◁ b ◁ (dagger E ≫ E) :
        chargeTensor (a :: b :: l) ⟶ chargeTensor (a :: b :: l)) := by
  rw [adjacentProj_zero_eq q hu]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [dagger_comp, Category.assoc, ← Category.assoc (dagger E), Measurement.pairFirst_naturality]
  rfl

/-- A preparation is unchanged by the vacuum projections of its pairs. -/
theorem prepare_comp_adjacentProj : ∀ l : List (Slot C), ∀ k ∈ pairPlaces l,
    prepare l ≫ adjacentProj (SimpleClass.unit ℂ C) k (allCharges l) = prepare l
  | [], _, hk => absurd hk (by simp [pairPlaces])
  | .anyon (x := x) _ :: l, k, hk => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
    change x ◁ prepare l ≫ x ◁ adjacentProj _ m (allCharges l) = x ◁ prepare l
    rw [← MonoidalCategory.whiskerLeft_comp, prepare_comp_adjacentProj l m hm]
  | .pair (x := x) _ p :: l, k, hk => comp_pairFirst_comp_adjacentProj p.exactPairing
      p.unitPair_isometry (prepare_comp_adjacentProj l) k hk
  | .pairDualFirst (x := x) _ p :: l, k, hk => by
    have : Simple p.dual :=
      letI := p.exactPairing
      IsMultitensor.simple_of_exactPairing ℂ x p.dual (h := inferInstance)
    exact comp_pairFirst_comp_adjacentProj (letI := p.exactPairing; daggerExactPairing x p.dual)
      p.unitPair'_isometry (prepare_comp_adjacentProj l) k hk

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- A morphism unchanged by an operation of the last factor, seen with other brackets. -/
theorem comp_whiskerLeft_whiskerLeft_eq_iff {w x R t : C} (φ : t ⟶ w ⊗ (x ⊗ R)) (f : R ⟶ R) :
    φ ≫ w ◁ x ◁ f = φ ↔
      (φ ≫ (α_ w x R).inv) ≫ (w ⊗ x) ◁ f = φ ≫ (α_ w x R).inv := by
  rw [Category.assoc, ← associator_inv_naturality_right, ← Category.assoc, cancel_mono]

/-- A morphism unchanged by the vacuum projection of the first two of the last factors and by the
projection of `E` behind them is unchanged by that of `E` with a pair created in front. -/
theorem comp_dagger_pairFirst {w t a b X : C} [Simple a] (q : ExactPairing a b)
    {u : 𝟙_ C ⟶ a ⊗ b} (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {l : List C} {E : X ⟶ chargeTensor l}
    {φ : t ⟶ w ⊗ chargeTensor (a :: b :: l)}
    (h0 : φ ≫ w ◁ adjacentProj (SimpleClass.unit ℂ C) 0 (a :: b :: l) = φ)
    (hE : φ ≫ w ◁ a ◁ b ◁ (dagger E ≫ E) = φ) :
    φ ≫ w ◁ (dagger (E ≫ pairFirst u (chargeTensor l)) ≫ E ≫ pairFirst u (chargeTensor l)) = φ := by
  refine (congrArg (fun f => φ ≫ w ◁ f) (dagger_comp_pairFirst q hu E)).trans ?_
  refine (congrArg (φ ≫ ·) (MonoidalCategory.whiskerLeft_comp w _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans hE)

/-- A morphism unchanged by the vacuum projections of all pairs is unchanged by the projection of
the preparation. -/
theorem comp_dagger_prepare_comp : ∀ (l : List (Slot C)) {w t : C}
    (φ : t ⟶ w ⊗ chargeTensor (allCharges l)),
    (∀ k ∈ pairPlaces l,
      φ ≫ w ◁ adjacentProj (SimpleClass.unit ℂ C) k (allCharges l) = φ) →
      φ ≫ w ◁ (dagger (prepare l) ≫ prepare l) = φ
  | [], w, _, φ, _ => by
    have h : dagger (prepare ([] : List (Slot C))) ≫ prepare [] = 𝟙 (𝟙_ C) :=
      (Category.comp_id _).trans (dagger_id _)
    exact (congrArg (fun f => φ ≫ w ◁ f) h).trans
      ((congrArg (φ ≫ ·) (MonoidalCategory.whiskerLeft_id w (𝟙_ C))).trans (Category.comp_id φ))
  | .anyon (x := x) _ :: l, w, _, φ, hφ => by
    have h : dagger (x ◁ prepare l) ≫ x ◁ prepare l = x ◁ (dagger (prepare l) ≫ prepare l) := by
      rw [IsUnitaryFusion.dagger_whiskerLeft, MonoidalCategory.whiskerLeft_comp]
    refine (congrArg (fun f => φ ≫ w ◁ f) h).trans
      ((comp_whiskerLeft_whiskerLeft_eq_iff φ _).2 (comp_dagger_prepare_comp l _ fun k hk =>
        (comp_whiskerLeft_whiskerLeft_eq_iff φ _).1 (hφ (k + 1) (List.mem_map_of_mem hk))))
  | .pair (x := x) _ p :: l, w, _, φ, hφ => comp_dagger_pairFirst p.exactPairing
      p.unitPair_isometry (hφ 0 List.mem_cons_self)
      ((comp_whiskerLeft_whiskerLeft_eq_iff φ _).2 ((comp_whiskerLeft_whiskerLeft_eq_iff _ _).2
        (comp_dagger_prepare_comp l _ fun k hk => (comp_whiskerLeft_whiskerLeft_eq_iff _ _).1
          ((comp_whiskerLeft_whiskerLeft_eq_iff φ _).1
            (hφ (k + 2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hk)))))))
  | .pairDualFirst (x := x) _ p :: l, w, _, φ, hφ => by
    have : Simple p.dual :=
      letI := p.exactPairing
      IsMultitensor.simple_of_exactPairing ℂ x p.dual (h := inferInstance)
    exact comp_dagger_pairFirst (letI := p.exactPairing; daggerExactPairing x p.dual)
      p.unitPair'_isometry (hφ 0 List.mem_cons_self)
      ((comp_whiskerLeft_whiskerLeft_eq_iff φ _).2 ((comp_whiskerLeft_whiskerLeft_eq_iff _ _).2
        (comp_dagger_prepare_comp l _ fun k hk => (comp_whiskerLeft_whiskerLeft_eq_iff _ _).1
          ((comp_whiskerLeft_whiskerLeft_eq_iff φ _).1
            (hφ (k + 2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hk)))))))

/-- **The states of a prepared layout**: the ancillary pairs are all in the vacuum exactly in the
states in which they were created there beside the computational anyons, whose state is
determined. -/
theorem existsUnique_prepare_iff (l : List (Slot C)) {t : C}
    (φ : t ⟶ chargeTensor (allCharges l)) :
    (∀ k ∈ pairPlaces l, φ ≫ adjacentProj (SimpleClass.unit ℂ C) k (allCharges l) = φ) ↔
      ∃! ψ : t ⟶ chargeTensor (computationalCharges l), φ = ψ ≫ prepare l := by
  have hE : prepare l ≫ dagger (prepare l) = 𝟙 _ := prepare_comp_dagger l
  refine ⟨fun h => (comp_projection_eq_iff hE φ).1 ?_, ?_⟩
  · have h1 := comp_dagger_prepare_comp l (w := 𝟙_ C) (φ ≫ (λ_ _).inv) fun k hk => by
      rw [Category.assoc, ← leftUnitor_inv_naturality, reassoc_of% h k hk]
    rwa [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, cancel_mono] at h1
  · rintro ⟨ψ, rfl, -⟩ k hk
    rw [Category.assoc, prepare_comp_adjacentProj l k hk]

end Anyon
