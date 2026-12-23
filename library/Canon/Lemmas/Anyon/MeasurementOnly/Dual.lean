/-
Charge projections and layouts with the pairs first.
-/
import Canon.Anyon.MeasurementOnly
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Measurement.Braiding
import Canon.Lemmas.TensorCat.Measurement.PairOps
import Canon.Lemmas.TensorCat.Measurement.Simulable
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor

/-!
# Layouts for measurement-only computation

## Main results

* `Anyon.isChargeFamily_chargeProj`: the charge projections of pairs are a family of charge
  measurements in the sense of `TensorCat.Measurement.IsChargeFamily`.
* `Anyon.layoutPreparation_pairsFirst`: the preparation of a layout with its pairs first is
  `TensorCat.Measurement.prep`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

section Charges

variable [Fintype (SimpleClass C)]

variable [BraidedCategory C]

/-- The charge projections of two neighbouring strands are a family of charge measurements, with
the class of the unit object as the vacuum. -/
theorem isChargeFamily_chargeProj :
    TensorCat.Measurement.IsChargeFamily
      (fun a b : C => fun z : SimpleClass C => chargeProj z (a ⊗ b)) (SimpleClass.unit ℂ C) := by
  refine ⟨fun a b => ⟨fun _ z => dagger_chargeProj z _, fun _ z => chargeProj_comp_self z _,
    fun _ => sum_chargeProj _⟩, fun a b _ p u hu => ?_, fun a b _ _ => ?_⟩
  · exact chargeProj_unit_eq p hu
  · refine TensorCat.Measurement.exists_monodromy_eq_sum a b
      (fun i : SimpleClass C => i.out) (fun w _ => ?_) _ (fun i f => comp_chargeProj i f)
      fun i j f h => comp_chargeProj_of_ne h f
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso w
    exact ⟨SimpleClass.mk w, ⟨e.symm⟩⟩

end Charges

section Layout

variable (C) in
/-- A simple object with a unitary dual, the data of one ancillary pair. -/
abbrev PairData : Type (max u v) :=
  Σ' (x : C) (_ : Simple x), UnitaryDual x

/-- The item of a layout of a pair `(x, x̄)`. -/
def PairData.slot (q : PairData C) : Slot C :=
  Slot.pair q.2.1 q.2.2

/-- The two charges and the normalised state of a pair `(x, x̄)`. -/
noncomputable def PairData.state (q : PairData C) : Σ x y : C, (𝟙_ C ⟶ x ⊗ y) :=
  letI := q.2.1
  ⟨q.1, q.2.2.dual, q.2.2.unitPair⟩

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- Inserting a pair commutes with the identifications given by equalities. -/
theorem eqToHom_pairFirst {x y X Y : C} (u : 𝟙_ C ⟶ x ⊗ y) (h : X = Y) :
    eqToHom h ≫ Measurement.pairFirst u Y =
      Measurement.pairFirst u X ≫ eqToHom (congrArg (fun W => x ⊗ (y ⊗ W)) h) := by
  subst h
  simp

/-- Computational anyons alone, of the simple charges of a list. -/
def anyonSlots : (l : List C) → (∀ x ∈ l, Simple x) → List (Slot C)
  | [], _ => []
  | a :: l, h => Slot.anyon (h a List.mem_cons_self) ::
      anyonSlots l fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A list of anyons alone has these charges. -/
theorem computationalCharges_map_anyon : ∀ (l : List C) (h : ∀ x ∈ l, Simple x),
    computationalCharges (anyonSlots l h) = l
  | [], _ => rfl
  | a :: l, _ => congrArg (a :: ·) (computationalCharges_map_anyon l _)

/-- A list of anyons alone stands at these points. -/
theorem allCharges_map_anyon : ∀ (l : List C) (h : ∀ x ∈ l, Simple x),
    allCharges (anyonSlots l h) = l
  | [], _ => rfl
  | a :: l, _ => congrArg (a :: ·) (allCharges_map_anyon l _)

/-- A list of anyons alone has no pairs. -/
theorem ancillaryCharges_map_anyon : ∀ (l : List C) (h : ∀ x ∈ l, Simple x),
    ancillaryCharges (anyonSlots l h) = []
  | [], _ => rfl
  | _ :: l, _ => ancillaryCharges_map_anyon l _

/-- The preparation of anyons alone is the identity. -/
theorem prepare_map_anyon : ∀ (l : List C) (h : ∀ x ∈ l, Simple x), prepare (anyonSlots l h) =
    eqToHom (congrArg chargeTensor ((computationalCharges_map_anyon l h).trans
      (allCharges_map_anyon l h).symm))
  | [], _ => rfl
  | a :: l, h => by
    show a ◁ prepare (anyonSlots l _) = _
    rw [prepare_map_anyon l _, MonoidalCategory.whiskerLeft_eqToHom]
    rfl

/-- Pairs first: the computational charges. -/
theorem computationalCharges_pairs (l : List C) (h : ∀ x ∈ l, Simple x) : ∀ qs : List (PairData C),
    computationalCharges (qs.map PairData.slot ++ anyonSlots l h) = l
  | [] => computationalCharges_map_anyon l h
  | _ :: qs => computationalCharges_pairs l h qs

/-- Pairs first: the charges of all points. -/
theorem allCharges_pairs (l : List C) (h : ∀ x ∈ l, Simple x) : ∀ qs : List (PairData C),
    allCharges (qs.map PairData.slot ++ anyonSlots l h) =
      Measurement.pairStrands (qs.map PairData.state) l
  | [] => allCharges_map_anyon l h
  | ⟨x, _, p⟩ :: qs => congrArg (fun L => x :: p.dual :: L) (allCharges_pairs l h qs)

/-- Pairs first: the charges of the pairs. -/
theorem ancillaryCharges_pairs (l : List C) (h : ∀ x ∈ l, Simple x) : ∀ qs : List (PairData C),
    ancillaryCharges (qs.map PairData.slot ++ anyonSlots l h) = qs.map fun q => q.1
  | [] => ancillaryCharges_map_anyon l h
  | q :: qs => congrArg (q.1 :: ·) (ancillaryCharges_pairs l h qs)

/-- Pairs first: the preparation inserts the unit pairs in front. -/
theorem prepare_pairs (l : List C) (h : ∀ x ∈ l, Simple x) : ∀ qs : List (PairData C),
    prepare (qs.map PairData.slot ++ anyonSlots l h) =
      eqToHom ((congrArg chargeTensor (computationalCharges_pairs l h qs)).trans
        (chargeTensor_eq_strands l)) ≫ Measurement.prep (qs.map PairData.state) l ≫
        eqToHom ((chargeTensor_eq_strands _).symm.trans
          (congrArg chargeTensor (allCharges_pairs l h qs).symm))
  | [] => by
    show prepare (anyonSlots l h) = eqToHom _ ≫ 𝟙 (Measurement.strands l) ≫ eqToHom _
    rw [prepare_map_anyon, Category.id_comp, eqToHom_trans]
  | q :: qs => by
    obtain ⟨x, hx, p⟩ := q
    show prepare (qs.map PairData.slot ++ anyonSlots l h) ≫
        Measurement.pairFirst p.unitPair _ = _
    rw [prepare_pairs l h qs]
    simp only [Category.assoc, eqToHom_pairFirst]
    exact congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _).symm

variable {n : ℕ} (b : Fin n → C) (hb : ∀ i, Simple (b i))
  (p : ∀ i, haveI := hb i; UnitaryDual (b i))

/-- The layout with one pair `(b i, b̄ i)` for each computational anyon, all pairs standing to
the left of the computational anyons. -/
def pairsFirst : List (Slot C) :=
  (List.ofFn fun i => (⟨b i, hb i, p i⟩ : PairData C)).map PairData.slot ++
    anyonSlots (List.ofFn b) fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hb i

/-- The normalised pairs of the layout with its pairs first. -/
noncomputable def unitPairs : List (Σ x y : C, (𝟙_ C ⟶ x ⊗ y)) :=
  (List.ofFn fun i => (⟨b i, hb i, p i⟩ : PairData C)).map PairData.state

/-- The computational charges of the layout with its pairs first. -/
theorem computationalCharges_pairsFirst :
    computationalCharges (pairsFirst b hb p) = List.ofFn b :=
  computationalCharges_pairs _ _ _

/-- The charges of all points of the layout with its pairs first. -/
theorem allCharges_pairsFirst :
    allCharges (pairsFirst b hb p) =
      Measurement.pairStrands (unitPairs b hb p) (List.ofFn b) :=
  allCharges_pairs _ _ _

/-- The charges of the pairs of the layout with its pairs first. -/
theorem ancillaryCharges_pairsFirst : ancillaryCharges (pairsFirst b hb p) = List.ofFn b :=
  (ancillaryCharges_pairs _ _ _).trans (List.map_ofFn ..)

/-- The preparation of the layout with its pairs first. -/
theorem layoutPreparation_pairsFirst
    (h : computationalCharges (pairsFirst b hb p) = List.ofFn b) :
    layoutPreparation b (pairsFirst b hb p) h =
      eqToHom (chargeTensor_eq_strands _) ≫ Measurement.prep (unitPairs b hb p) (List.ofFn b) ≫
        eqToHom ((chargeTensor_eq_strands _).symm.trans (congrArg chargeTensor
          ((allCharges_pairsFirst b hb p).symm.trans (List.ofFn_get _).symm))) := by
  have hprep : prepare (pairsFirst b hb p) = eqToHom ((congrArg chargeTensor h).trans
      (chargeTensor_eq_strands _)) ≫ Measurement.prep (unitPairs b hb p) (List.ofFn b) ≫
      eqToHom ((chargeTensor_eq_strands _).symm.trans
        (congrArg chargeTensor (allCharges_pairsFirst b hb p).symm)) :=
    prepare_pairs _ _ _
  rw [layoutPreparation, hprep]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The unit pairs are isometries. -/
theorem unitPairs_isometry :
    ∀ q ∈ unitPairs b hb p, q.2.2 ≫ dagger q.2.2 = 𝟙 (𝟙_ C) := by
  intro q hq
  obtain ⟨⟨x, hx, p⟩, -, rfl⟩ := List.mem_map.1 hq
  exact p.unitPair_isometry

/-- The preparation of the layout with its pairs first is an isometry. -/
theorem layoutPreparation_pairsFirst_isometry
    (h : computationalCharges (pairsFirst b hb p) = List.ofFn b) :
    layoutPreparation b (pairsFirst b hb p) h ≫
      dagger (layoutPreparation b (pairsFirst b hb p) h) = 𝟙 _ := by
  rw [layoutPreparation_pairsFirst]
  simp only [dagger_comp, DaggerCategory.dagger_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [reassoc_of% Measurement.prep_comp_dagger _ (unitPairs_isometry b hb p) (List.ofFn b)]
  simp

end Layout

end Anyon
