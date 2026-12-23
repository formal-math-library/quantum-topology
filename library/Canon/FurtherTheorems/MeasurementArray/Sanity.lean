import Canon.FurtherTheorems.MeasurementArray
import Canon.Anyon.MeasurementOnly.Sanity
import Canon.Lemmas.Anyon.MeasurementOnly.ArrayBraids
import Canon.Lemmas.Anyon.MeasurementOnly.OverUnder
import Canon.Lemmas.FusionMat.FibonacciModular

/-!
# Tests for gates made by measurements on an array of anyons

The array is `a`, `ā`, `a`, `a`, `ā`, `a`, …, and the measured pairs are those of an `ā` with an `a`
beside it or behind its partner. Without a measurement only phases are carried out, and twice the
identity never is. What is carried out on the array can be simulated by measurements in the wider
sense. Two neighbouring Fibonacci anyons are exchanged by measurements between them, but not by
measurements between other neighbours, which do not change the total charge of those other two.
-/

namespace FurtherTheorems.MeasurementArray.ArraySanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon
open TensorCat.Measurement (atFirst pairFirst threeSegments)
open Braid (BraidGroup)

section Values

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The `m + 1` computational anyons and the `m` pairs of the array all have the charge `a`. -/
theorem charges_pairedArray (p : UnitaryDual a) : ∀ m : ℕ,
    computationalCharges (pairedArray p m) = List.replicate (m + 1) a ∧
      ancillaryCharges (pairedArray p m) = List.replicate m a
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => ⟨congrArg (List.cons a) (charges_pairedArray p m).1,
      congrArg (List.cons a) (charges_pairedArray p m).2⟩

/-- The charges of the `3 m + 1` points of the array, from left to right: every third one from the
second on is `ā`, the others are `a`. -/
theorem getElem?_allCharges_pairedArray (p : UnitaryDual a) : ∀ m k : ℕ,
    (allCharges (pairedArray p m))[k]? =
      if k < 3 * m + 1 then some (if k % 3 = 1 then p.dual else a) else none
  | 0, k => by cases k <;> simp [pairedArray, allCharges]
  | m + 1, 0 | m + 1, 1 | m + 1, 2 => by simp [pairedArray, allCharges] <;> omega
  | m + 1, k + 3 => by
    have h := getElem?_allCharges_pairedArray p m k
    simp only [pairedArray, allCharges, List.getElem?_cons_succ, h, Nat.add_mod_right]
    exact if_congr (by omega) rfl rfl

/-- The number of points of the array. -/
theorem length_allCharges_pairedArray (p : UnitaryDual a) : ∀ m : ℕ,
    (allCharges (pairedArray p m)).length = 3 * m + 1
  | 0 => rfl
  | m + 1 => by
    simp only [pairedArray, allCharges, List.length_cons, length_allCharges_pairedArray p m]
    omega

end Values

section Simulation

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- An operation can be simulated by measurements alone exactly when, on some layout with at least
one pair and with pairs of computational charges only, it is carried out by measurements along
arbitrary curves. -/
theorem isMeasurementSimulable_iff {n : ℕ} (b : Fin n → C) (U : chargeObj b ⟶ chargeObj b) :
    IsMeasurementSimulable b U ↔
      ∃ (l : List (Slot C)) (hl : computationalCharges l = List.ofFn b),
        ancillaryCharges l ≠ [] ∧ (∀ x ∈ ancillaryCharges l, x ∈ Set.range b) ∧
          IsSimulatedBy hl Set.univ U := by
  simp [IsMeasurementSimulable, IsSimulatedBy]

/-- More measurements carry out more operations. -/
theorem isSimulatedBy_mono {n : ℕ} {b : Fin n → C} {l : List (Slot C)}
    {hl : computationalCharges l = List.ofFn b} {S T : Set (PairCurve (allCharges l).length)}
    (hST : S ⊆ T) {U : chargeObj b ⟶ chargeObj b} (h : IsSimulatedBy hl S U) :
    IsSimulatedBy hl T U := by
  obtain ⟨P, θ, hP, h⟩ := h
  exact ⟨P, θ, fun o γ hγ => hST (hP o γ hγ), h⟩

/-- The measurements between two neighbours are those of the pairs `1 2`, `2 3` and `2 4` along the
straight segments of four points on a convex arc. -/
theorem curveProj_exchangeMeasurements {N i : ℕ} (hi : 3 * i + 3 < N) (z : SimpleClass C)
    (x : Fin N → C) (P : chargeObj x ⟶ chargeObj x) :
    (∃ γ ∈ exchangeMeasurements N i, curveProj z γ x = P) ↔
      P = segmentProj z x ⟨3 * i, by omega⟩ ⟨3 * i + 1, by omega⟩ ∨
        P = segmentProj z x ⟨3 * i + 1, by omega⟩ ⟨3 * i + 2, by omega⟩ ∨
          P = segmentProj z x ⟨3 * i + 1, by omega⟩ ⟨3 * i + 3, hi⟩ := by
  have key : ∀ (j k : ℕ) (hj : j < k) (hk : k < N),
      (∃ γ : PairCurve N, (γ.1 = segmentBraid N j k ∧ γ.2.val = j) ∧ curveProj z γ x = P) ↔
        P = segmentProj z x ⟨j, by omega⟩ ⟨k, hk⟩ := by
    intro j k hj hk
    have h : segmentProj z x ⟨j, by omega⟩ ⟨k, hk⟩ =
        curveProj z ((segmentBraid N j k, ⟨j, by omega⟩) : PairCurve N) x := by
      have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨k, hk⟩ := fun e => by simp at e; omega
      simp only [segmentProj, dif_neg hne, min_eq_left hj.le, max_eq_right hj.le]
    rw [h]
    constructor
    · rintro ⟨⟨g, l⟩, ⟨rfl, hl⟩, rfl⟩
      exact congrArg (fun l => curveProj z ((segmentBraid N j k, l) : PairCurve N) x) (Fin.ext hl)
    · rintro rfl
      exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
  rw [← key _ _ (by omega) (by omega), ← key _ _ (by omega) (by omega),
    ← key _ _ (by omega) (by omega), ← exists_or, ← exists_or]
  refine exists_congr fun γ => ?_
  simp only [exchangeMeasurements, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  tauto

/-- Without a measurement only the multiples of the identity by a phase are carried out, and these
are. -/
theorem isSimulatedBy_empty {n : ℕ} {b : Fin n → C} {l : List (Slot C)}
    (hl : computationalCharges l = List.ofFn b) (U : chargeObj b ⟶ chargeObj b) :
    IsSimulatedBy hl ∅ U ↔ ∃ φ : ℝ, U = Complex.exp ((φ : ℂ) * Complex.I) • 𝟙 _ := by
  have hW : layoutPreparation b l hl ≫ dagger (layoutPreparation b l hl) = 𝟙 _ := by
    simp only [layoutPreparation, dagger_comp, dagger_eqToHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (prepare l), LayoutSanity.prepare_isometry, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  constructor
  · classical
    rintro ⟨P, θ, hP, -, h⟩
    have hnil : P.next [] = none := by
      rcases hm : P.next [] with _ | γ
      · rfl
      · exact absurd (hP [] γ hm) (Set.notMem_empty γ)
    refine ⟨-θ [], ?_⟩
    obtain ⟨d⟩ := nonempty_isometricDecomposition (chargeObj b)
    refine d.hom_ext fun i => ?_
    let ψ : TotalState (chargeObj b) := Pi.single (d.cls i) (d.v i)
    have hψ : totalNormSq ψ = 1 := by
      rw [PointsSanity.totalNormSq_single, stateNormSq, stateInner, daggerInner,
        d.comp_dagger_self, endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]
    have h1 : d.v i ≫ layoutPreparation b l hl =
        Complex.exp ((θ [] : ℂ) * Complex.I) • d.v i ≫ U ≫ layoutPreparation b l hl := by
      have h := congrFun ((h ψ hψ).2 [] ⟨hnil, one_pos⟩) (d.cls i)
      simpa [AdaptiveProtocol.finalState, applyTotal, ψ] using h
    have h2 := congrArg (· ≫ dagger (layoutPreparation b l hl)) h1
    simp only [Linear.smul_comp, Category.assoc, hW, Category.comp_id] at h2
    rw [Linear.comp_smul, Category.comp_id]
    conv_rhs => rw [h2]
    rw [smul_smul, ← Complex.exp_add]
    simp
  · rintro ⟨φ, rfl⟩
    refine ⟨AdaptiveProtocol.ofList [], fun _ => -φ, fun h γ hγ => by
      simp [AdaptiveProtocol.ofList] at hγ, ?_, fun ψ hψ => ⟨?_, ?_⟩⟩
    · simp [AdaptiveProtocol.expectedSteps_eq_tsum, AdaptiveProtocol.notHaltedProbability,
        AdaptiveProtocol.ofList]
    · simp [AdaptiveProtocol.notHaltedProbability, AdaptiveProtocol.ofList]
    · intro h hh
      match h with
      | [] =>
        change applyTotal (layoutPreparation b l hl) ψ = _
        funext d
        simp [applyTotal, smul_smul, ← Complex.exp_add]
      | o :: h =>
        have := hh.2
        simp [AdaptiveProtocol.probability, AdaptiveProtocol.ofList] at this

variable {a : C} [Simple a]

/-- Measurements between more neighbours carry out more operations. -/
theorem isArraySimulable_mono {p : UnitaryDual a} {m : ℕ} {S T : Set (Fin m)} (hST : S ⊆ T)
    {U : chargeObj (fun _ : Fin (m + 1) => a) ⟶ chargeObj (fun _ : Fin (m + 1) => a)}
    (h : IsArraySimulable p m S U) : IsArraySimulable p m T U := by
  refine isSimulatedBy_mono ?_ h
  rintro _ ⟨i, hi, hγ⟩
  exact ⟨i, hST hi, hγ⟩

/-- What is carried out on an array with at least one pair can be simulated by measurements. -/
theorem isMeasurementSimulable_of_isArraySimulable {p : UnitaryDual a} {m : ℕ}
    {S : Set (Fin (m + 1))}
    {U : chargeObj (fun _ : Fin (m + 2) => a) ⟶ chargeObj (fun _ : Fin (m + 2) => a)}
    (h : IsArraySimulable p (m + 1) S U) : IsMeasurementSimulable (fun _ : Fin (m + 2) => a) U :=
  (isMeasurementSimulable_iff _ U).2 ⟨_, computationalCharges_pairedArray p (m + 1),
    List.cons_ne_nil _ _, fun x hx => ⟨0, by
      rw [(charges_pairedArray p (m + 1)).2] at hx
      exact (List.eq_of_mem_replicate hx).symm⟩, isSimulatedBy_mono (Set.subset_univ _) h⟩

/-- Between no neighbours only the multiples of the identity by a phase are carried out. -/
theorem isArraySimulable_empty (p : UnitaryDual a) (m : ℕ)
    (U : chargeObj (fun _ : Fin (m + 1) => a) ⟶ chargeObj (fun _ : Fin (m + 1) => a)) :
    IsArraySimulable p m ∅ U ↔ ∃ φ : ℝ, U = Complex.exp ((φ : ℂ) * Complex.I) • 𝟙 _ := by
  rw [← isSimulatedBy_empty (computationalCharges_pairedArray p m)]
  simp [IsArraySimulable]

/-- An operation carried out on the array keeps the norm: twice the identity is not carried out,
whatever the measured neighbours. -/
theorem not_isArraySimulable_two [IsUnitaryBraidedFusion C] (p : UnitaryDual a) (m : ℕ)
    (S : Set (Fin m)) : ¬ IsArraySimulable p m S ((2 : ℂ) • 𝟙 _) := by
  classical
  intro h
  have h0 : 𝟙 (chargeObj fun _ : Fin (m + 1) => a) ≠ 0 := by
    rw [chargeObj, chargeTensor_eq_strands]
    exact id_strands_ne_zero fun x hx => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx
      infer_instance
  cases m with
  | zero =>
    rw [Set.eq_empty_of_isEmpty S, isArraySimulable_empty] at h
    obtain ⟨φ, h⟩ := h
    have h1 := smul_left_injective ℂ h0 h
    have h2 := congrArg norm h1
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    norm_num at h2
  | succ m =>
    obtain ⟨d⟩ := nonempty_isometricDecomposition (chargeObj fun _ : Fin (m + 2) => a)
    obtain ⟨i⟩ : Nonempty d.J := by
      by_contra hJ
      rw [not_nonempty_iff] at hJ
      exact h0 (d.hom_ext fun i => hJ.elim i)
    let ψ : TotalState (chargeObj fun _ : Fin (m + 2) => a) := Pi.single (d.cls i) (d.v i)
    have hψ : totalNormSq ψ = 1 := by
      rw [PointsSanity.totalNormSq_single, stateNormSq, stateInner, daggerInner,
        d.comp_dagger_self, endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]
    have h1 := SimulationSanity.totalNormSq_of_isMeasurementSimulable
      (isMeasurementSimulable_of_isArraySimulable h) ψ hψ
    have h2 : applyTotal ((2 : ℂ) • 𝟙 (chargeObj fun _ : Fin (m + 2) => a)) ψ = (2 : ℂ) • ψ := by
      funext e
      simp [applyTotal]
    rw [h2, SimulationSanity.totalNormSq_smul, hψ, Complex.normSq_eq_norm_sq] at h1
    norm_num at h1

end Simulation

section Locality

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- The four factors at the front of a row, taken together. -/
def frontFour (a b c d R : C) : (a ⊗ (b ⊗ (c ⊗ d))) ⊗ R ≅ a ⊗ (b ⊗ (c ⊗ (d ⊗ R))) :=
  α_ a (b ⊗ (c ⊗ d)) R ≪≫ whiskerLeftIso a (α_ b (c ⊗ d) R) ≪≫
    whiskerLeftIso a (whiskerLeftIso b (α_ c d R))

/-- The three measurements among four anyons act on these four together. -/
theorem exists_threeSegments_eq (P : ∀ x y : C, SimpleClass C → (x ⊗ y ⟶ x ⊗ y)) (a b R : C)
    (i : Fin 3) (z : SimpleClass C) : ∃ f : a ⊗ (b ⊗ (a ⊗ a)) ⟶ a ⊗ (b ⊗ (a ⊗ a)),
      threeSegments P a b R i z =
        (frontFour a b a a R).inv ≫ f ▷ R ≫ (frontFour a b a a R).hom := by
  fin_cases i
  · refine ⟨atFirst (P a b z) (a ⊗ a), ?_⟩
    change atFirst (P a b z) (a ⊗ (a ⊗ R)) = _
    simp only [atFirst, frontFour, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    monoidal
  · refine ⟨a ◁ atFirst (P b a z) a, ?_⟩
    change a ◁ atFirst (P b a z) (a ⊗ R) = _
    simp only [atFirst, frontFour, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    monoidal
  · refine ⟨a ◁ b ◁ (β_ a a).hom ≫ a ◁ atFirst (P b a z) a ≫ a ◁ b ◁ (β_ a a).inv, ?_⟩
    change a ◁ b ◁ atFirst (β_ a a).hom R ≫ a ◁ atFirst (P b a z) (a ⊗ R) ≫
      a ◁ b ◁ atFirst (β_ a a).inv R = _
    simp only [atFirst, frontFour, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    monoidal

variable [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The total charge of the first four anyons of a row. -/
noncomputable def frontCharge (z : SimpleClass C) (a b R : C) :
    a ⊗ (b ⊗ (a ⊗ (a ⊗ R))) ⟶ a ⊗ (b ⊗ (a ⊗ (a ⊗ R))) :=
  (frontFour a b a a R).inv ≫ chargeProj z (a ⊗ (b ⊗ (a ⊗ a))) ▷ R ≫ (frontFour a b a a R).hom

/-- The measurements among the first four anyons do not change their total charge. -/
theorem threeSegments_comp_frontCharge (a b R : C) (i : Fin 3) (z c : SimpleClass C) :
    threeSegments (fun x y z => chargeProj z (x ⊗ y)) a b R i z ≫ frontCharge c a b R =
      frontCharge c a b R ≫ threeSegments (fun x y z => chargeProj z (x ⊗ y)) a b R i z := by
  obtain ⟨f, hf⟩ := exists_threeSegments_eq (fun x y z => chargeProj z (x ⊗ y)) a b R i z
  rw [hf, frontCharge]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, PointsSanity.comp_chargeProj_natural, comp_whiskerRight_assoc]

omit [BraidedCategory C] in
/-- The total charge of four anyons, two computational ones with a pair between them, is that of the
two. -/
theorem atFirst_comp_frontCharge {a : C} [Simple a] (p : UnitaryDual a) (c : SimpleClass C)
    {Q R : C} (V : Q ⟶ R) :
    atFirst (chargeProj c (a ⊗ a)) Q ≫ (a ◁ a ◁ V) ≫ a ◁ pairFirst p.unitPair' (a ⊗ R) =
      ((a ◁ a ◁ V) ≫ a ◁ pairFirst p.unitPair' (a ⊗ R)) ≫ frontCharge c a p.dual R := by
  have hw : a ◁ pairFirst p.unitPair' (a ⊗ R) =
      (α_ a a R).inv ≫ (a ◁ pairFirst p.unitPair' a) ▷ R ≫ (frontFour a p.dual a a R).hom := by
    simp only [pairFirst, frontFour, Iso.trans_hom, whiskerLeftIso_hom]
    monoidal
  rw [← Category.assoc, ← TensorCat.Measurement.atFirst_naturality, Category.assoc, Category.assoc,
    hw, frontCharge]
  simp only [atFirst, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, PointsSanity.comp_chargeProj_natural]

/-- A linear map that commutes with the measurements of a protocol and fixes the state before them
fixes the states after them. -/
theorem map_finalState {V M O : Type*} [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ)
    {E : M → O → V → V} {K : V → V} {S : Set M} (hs : ∀ (c : ℂ) v, K (c • v) = c • K v)
    (hE : ∀ γ ∈ S, ∀ z v, K (E γ z v) = E γ z (K v)) : ∀ (o : List O) (P : AdaptiveProtocol M O)
      (v : V), (∀ o, ∀ γ ∈ P.next o, γ ∈ S) → K v = v →
        K (P.finalState ip E o v) = P.finalState ip E o v
  | [], _, _, _, hv => hv
  | z :: o, P, v, hP, hv => by
    rw [AdaptiveProtocol.finalState]
    rcases hm : P.next [] with _ | γ
    · simpa using hs 0 0
    · exact map_finalState ip hs hE o _ _ (fun o γ hγ => hP (z :: o) γ hγ) (by
        rw [postMeasurement, hs, hE γ (hP [] γ hm), hv])

/-- What commutes with all the measurements is conserved: if it fixes a prepared state, it fixes the
prepared image of that state. -/
theorem conserved [IsUnitaryBraidedFusion C] {n : ℕ} {b : Fin n → C} {l : List (Slot C)}
    {hl : computationalCharges l = List.ofFn b} {S : Set (PairCurve (allCharges l).length)}
    {U : chargeObj b ⟶ chargeObj b} (h : IsSimulatedBy hl S U)
    {K : chargeObj (allCharges l).get ⟶ chargeObj (allCharges l).get}
    (hK : ∀ γ ∈ S, ∀ z, curveProj z γ (allCharges l).get ≫ K = K ≫ curveProj z γ (allCharges l).get)
    {ψ : TotalState (chargeObj b)} (hψ : totalNormSq ψ = 1)
    (h1 : applyTotal (layoutPreparation b l hl ≫ K) ψ = applyTotal (layoutPreparation b l hl) ψ) :
    applyTotal (U ≫ layoutPreparation b l hl ≫ K) ψ =
      applyTotal (U ≫ layoutPreparation b l hl) ψ := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨P, θ, hP, -, h⟩ := h
  obtain ⟨h0, hend⟩ := h ψ hψ
  set v := applyTotal (layoutPreparation b l hl) ψ with hv
  have hnorm : totalNormSq v = 1 := by
    have hW := layoutPreparation_comp_dagger (b := b) l hl
    rw [hv, totalNormSq_eq_sum, ← hψ, totalNormSq_eq_sum]
    exact Finset.sum_congr rfl fun d _ => stateNormSq_comp_isometry (ψ d) hW
  have hproj : ∀ (γ : PairCurve (allCharges l).length) (z : SimpleClass C)
      (v : TotalState (chargeObj (allCharges l).get)),
      (totalInner v (pairwiseEffect (allCharges l).get γ z v)).re =
        totalNormSq (pairwiseEffect (allCharges l).get γ z v) :=
    fun γ z v => re_totalInner_applyTotal v ⟨dagger_curveProj z γ _, curveProj_comp_self z γ _⟩
  obtain ⟨o, ho⟩ : ∃ o, P.HaltsWith totalInner (pairwiseEffect (allCharges l).get) o v := by
    by_contra hrun
    push Not at hrun
    have h1 : ∀ k, P.notHaltedProbability totalInner (pairwiseEffect (allCharges l).get) k v = 1 :=
      fun k => SimulationSanity.notHalted_eq_one (q := totalNormSq)
        (act := pairwiseEffect (allCharges l).get) (fun v => SimulationSanity.totalNormSq_nonneg v)
        (fun c v => SimulationSanity.totalNormSq_smul c v)
        (fun γ v => SimulationSanity.sum_pairwiseEffect _ γ v (PointsSanity.sum_curveProj γ _)
          (fun z => (PointsSanity.curveProj_idempotent z γ _).1)) hproj k P _ hnorm hrun
    exact absurd (tendsto_nhds_unique h0 (by simpa only [h1] using tendsto_const_nhds)) zero_ne_one
  have hf := map_finalState totalInner (E := pairwiseEffect (allCharges l).get) (K := applyTotal K)
    (fun c v => funext fun d => Linear.smul_comp _ _ _ _ _ _)
    (fun γ hγ z v => funext fun d => (Category.assoc _ _ _).trans
      ((congrArg (v d ≫ ·) (hK γ hγ z)).trans (Category.assoc _ _ _).symm)) o P v hP
    (funext fun d => (Category.assoc _ _ _).trans (congrFun h1 d))
  rw [hend o ho] at hf
  funext d
  have hd := congrFun hf d
  simp only [applyTotal, Pi.smul_apply, Linear.smul_comp, Category.assoc] at hd ⊢
  exact smul_right_injective _ (Complex.exp_ne_zero _) hd

/-- Every measurement between two neighbours is one of the three at their place of the row. -/
theorem exists_rowMeasurement_eq {N i : ℕ} (hi : 3 * i + 3 < N) (x : Fin N → C) {γ : PairCurve N}
    (hγ : γ ∈ exchangeMeasurements N i) :
    ∃ j : Fin 3, ∀ z, curveProj z γ x = rowMeasurement (3 * i) (List.ofFn x) j z := by
  have h0 : 3 * i < N - 1 := by omega
  have h1 : 3 * i + 1 < N - 1 := by omega
  have h2 : 3 * i + 2 < N - 1 := by omega
  have key : ∀ {γ γ' : PairCurve N} {k l : ℕ}, γ.1 = segmentBraid N k l ∧ γ.2.val = k →
      γ'.1 = segmentBraid N k l ∧ γ'.2.val = k → γ = γ' := fun h h' =>
    Prod.ext (h.1.trans h'.1.symm) (Fin.ext (h.2.trans h'.2.symm))
  obtain ⟨jk, hjk, hγ⟩ := hγ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjk
  have h01 := FurtherTheory.segmentBraid_adjacent N (3 * i)
  have h12 := FurtherTheory.segmentBraid_adjacent N (3 * i + 1)
  rcases hjk with rfl | rfl | rfl
  · obtain rfl : γ = (segmentBraid N (3 * i) (3 * i + 1), ⟨3 * i, h0⟩) := key hγ ⟨rfl, rfl⟩
    exact ⟨0, fun z => Checks.SegmentProjection.curveProj_eq_adjacentProj z h01 ⟨3 * i, h0⟩ x⟩
  · obtain rfl : γ = (segmentBraid N (3 * i + 1) (3 * i + 2), ⟨3 * i + 1, h1⟩) :=
      key hγ ⟨rfl, rfl⟩
    exact ⟨1, fun z =>
      Checks.SegmentProjection.curveProj_eq_adjacentProj z h12 ⟨3 * i + 1, h1⟩ x⟩
  · obtain rfl : γ = (segmentBraid N (3 * i + 1) (3 * i + 3), ⟨3 * i + 1, h1⟩) :=
      key hγ ⟨rfl, rfl⟩
    refine ⟨2, fun z => ?_⟩
    rw [FurtherTheory.segmentBraid_succ (by omega) hi, FurtherTheory.segmentBraid_adjacent, mul_one]
    exact curveProj_σ_inv z ⟨3 * i + 2, h2⟩ ⟨3 * i + 1, h1⟩ x

/-- **Measurements are local.** Let `a` be its own dual, with a braiding that is no scalar. On an
array of three anyons of charge `a`, measurements between the first two do not exchange the last
two. -/
theorem not_isArraySimulable_far [IsUnitaryBraidedFusion C] {a : C} [ha : Simple a]
    (q : ExactPairing a a) (hβ : ∀ z : ℂ, (β_ a a).hom ≠ z • 𝟙 _) (p : UnitaryDual a) :
    ¬ IsArraySimulable p 2 {0}
      (braidMor (BraidGroup.σ (n := 3) (1 : Fin 2)) _ _ fun _ => rfl) := by
  classical
  intro h
  let Q : C := a ⊗ 𝟙_ C
  let l₂ : List (Slot C) := [.pairDualFirst ha p, .anyon ha]
  let R : C := chargeTensor (allCharges l₂)
  let L : List (Slot C) := pairedArray p 2
  let c := SimpleClass.unit ℂ C
  let V : Q ⟶ R := prepare l₂
  let W₀ : a ⊗ (a ⊗ Q) ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ R))) :=
    (a ◁ a ◁ V) ≫ a ◁ pairFirst p.unitPair' (a ⊗ R)
  let E : a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ R))) ⟶ chargeObj (allCharges L).get :=
    eqToHom (congrArg chargeTensor (List.ofFn_get (allCharges L)).symm)
  let E' : chargeObj (allCharges L).get ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ R))) :=
    eqToHom (congrArg chargeTensor (List.ofFn_get (allCharges L)))
  have hEE : E ≫ E' = 𝟙 _ := (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  let W := layoutPreparation (fun _ : Fin 3 => a) L (computationalCharges_pairedArray p 2)
  have hW : W = W₀ ≫ E := by
    have h1 : prepare L = W₀ := MonoidalCategory.whiskerLeft_comp _ _ _
    refine (Category.id_comp _).trans ?_
    exact congrArg (· ≫ E) h1
  have hWi : W ≫ dagger W = 𝟙 _ := layoutPreparation_comp_dagger L _
  let K : chargeObj (allCharges L).get ⟶ chargeObj (allCharges L).get :=
    E' ≫ frontCharge c a p.dual R ≫ E
  have hWK : W ≫ K = atFirst (chargeProj c (a ⊗ a)) Q ≫ W := by
    have h1 : atFirst (chargeProj c (a ⊗ a)) Q ≫ W₀ = W₀ ≫ frontCharge c a p.dual R :=
      atFirst_comp_frontCharge p c V
    have h2 : E ≫ K = frontCharge c a p.dual R ≫ E :=
      (Category.assoc E E' _).symm.trans ((congrArg (· ≫ frontCharge c a p.dual R ≫ E) hEE).trans
        (Category.id_comp _))
    rw [hW]
    refine (Category.assoc W₀ E K).trans ((congrArg (W₀ ≫ ·) h2).trans ?_)
    exact (Category.assoc W₀ _ E).symm.trans ((congrArg (· ≫ E) h1.symm).trans
      (Category.assoc _ W₀ E))
  have hK : ∀ γ ∈ {γ : PairCurve (allCharges L).length | ∃ i ∈ ({0} : Set (Fin 2)),
      γ ∈ exchangeMeasurements _ i}, ∀ z, curveProj z γ (allCharges L).get ≫ K =
        K ≫ curveProj z γ (allCharges L).get := by
    rintro γ ⟨i, rfl, hγ⟩ z
    have h3 : 3 * 0 + 3 < (allCharges L).length := by
      rw [length_allCharges_pairedArray]
      norm_num
    obtain ⟨j, hj⟩ := exists_rowMeasurement_eq (i := 0) h3 (allCharges L).get hγ
    have hrow : ∀ {l l' : List C} (e : l' = l), eqToHom (congrArg chargeTensor e) ≫
        rowMeasurement 0 l j z = rowMeasurement 0 l' j z ≫ eqToHom (congrArg chargeTensor e) := by
      rintro l _ rfl
      simp
    let T : a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ R))) ⟶ a ⊗ (p.dual ⊗ (a ⊗ (a ⊗ R))) :=
      threeSegments (fun x y z => chargeProj z (x ⊗ y)) a p.dual R j z
    have hT₀ : rowMeasurement 0 (allCharges L) j z = T :=
      rowMeasurement_zero a p.dual (allCharges l₂) j z
    have hT : curveProj z γ (allCharges L).get ≫ E' = E' ≫ T :=
      (congrArg (· ≫ E') (hj z)).trans ((hrow (List.ofFn_get (allCharges L))).symm.trans
        (congrArg (E' ≫ ·) hT₀))
    have hT' : E ≫ curveProj z γ (allCharges L).get = T ≫ E :=
      (congrArg (E ≫ ·) (hj z)).trans ((hrow (List.ofFn_get (allCharges L)).symm).trans
        (congrArg (· ≫ E) hT₀))
    have hF : T ≫ frontCharge c a p.dual R = frontCharge c a p.dual R ≫ T :=
      threeSegments_comp_frontCharge a p.dual R j z c
    simp only [K, Category.assoc, hT']
    rw [reassoc_of% hT, reassoc_of% hF]
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨u, hu⟩ := TensorCat.Measurement.exists_isometry_unit_hom q
  let u' : Q ⟶ a ⊗ (a ⊗ Q) := pairFirst u Q
  have hu' : u' ≫ dagger u' = 𝟙 _ := TensorCat.Measurement.pairFirst_comp_dagger hu Q
  have hP : atFirst (chargeProj c (a ⊗ a)) Q = dagger u' ≫ u' := by
    rw [show chargeProj c (a ⊗ a) = dagger u ≫ u from isChargeFamily_chargeProj.vacuum a a q u hu]
    exact (TensorCat.dagger_pairFirst_comp u Q).symm
  -- a state in which the first two anyons are a vacuum pair
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso a
  let g₀ : (SimpleClass.mk a).out ≅ Q := e ≪≫ (ρ_ a).symm
  obtain ⟨k, hk, hg⟩ := exists_smul_isometry_of_ne_zero (f := g₀.hom) fun h0 =>
    id_nonzero (SimpleClass.mk a).out (by rw [← g₀.hom_inv_id, h0, Limits.zero_comp])
  let G : (SimpleClass.mk a).out ⟶ Q := k • g₀.hom
  have hG : IsIso G := ⟨k⁻¹ • g₀.inv, by simp [G, smul_smul, hk], by simp [G, smul_smul, hk]⟩
  let X : C := chargeObj fun _ : Fin 3 => a
  let φ : (SimpleClass.mk a).out ⟶ X := G ≫ u'
  let A : X ⟶ X := atFirst (chargeProj c (a ⊗ a)) Q
  let f : a ⊗ (a ⊗ 𝟙_ C) ⟶ a ⊗ (a ⊗ 𝟙_ C) := atFirst (β_ a a).hom (𝟙_ C)
  let F : X ⟶ X := a ◁ f
  have hφ : φ ≫ dagger φ = 𝟙 _ := by
    have h1 : (G ≫ u') ≫ dagger (G ≫ u') = 𝟙 _ := by
      rw [dagger_comp, Category.assoc, reassoc_of% hu', hg]
    exact h1
  have hφA : φ ≫ A = φ := by
    have h1 : (G ≫ u') ≫ dagger u' ≫ u' = G ≫ u' := by rw [Category.assoc, reassoc_of% hu']
    exact (congrArg ((G ≫ u') ≫ ·) hP).trans h1
  have hF : braidMor (BraidGroup.σ (n := 3) (1 : Fin 2)) (fun _ => a) (fun _ => a) (fun _ => rfl) =
      F := by
    obtain ⟨_, he⟩ := braidMor_σ (N := 3) (1 : Fin 2) (fun _ => a) (fun _ => a) fun _ => rfl
    exact he.trans (Category.comp_id _)
  let ψ : TotalState X := Pi.single (SimpleClass.mk a) φ
  have hψ : totalNormSq ψ = 1 := by
    refine (PointsSanity.totalNormSq_single _ _).trans ?_
    rw [stateNormSq, stateInner, daggerInner, hφ, endScalar_id (k := ℂ) (id_nonzero _),
      Complex.one_re]
  have hψs : ψ (SimpleClass.mk a) = φ := Pi.single_eq_same _ _
  have hcons := congrFun (conserved h hK hψ (funext fun d => by
    change ψ d ≫ W ≫ K = ψ d ≫ W
    rw [show W ≫ K = A ≫ W from hWK]
    by_cases hd : d = SimpleClass.mk a
    · subst hd
      rw [hψs, reassoc_of% hφA]
    · rw [show ψ d = 0 from Pi.single_eq_of_ne hd _, Limits.zero_comp, Limits.zero_comp]))
    (SimpleClass.mk a)
  have h1 : φ ≫ F ≫ A = φ ≫ F := by
    change ψ (SimpleClass.mk a) ≫ _ ≫ W ≫ K = ψ (SimpleClass.mk a) ≫ _ ≫ W at hcons
    rw [hψs, hF, show W ≫ K = A ≫ W from hWK] at hcons
    have h4 := congrArg (· ≫ dagger W) hcons
    simp only [Category.assoc, hWi] at h4
    change φ ≫ F ≫ A ≫ 𝟙 X = φ ≫ F ≫ 𝟙 X at h4
    rwa [Category.comp_id, Category.comp_id] at h4
  have h2 : G ≫ u' ≫ a ◁ f = G ≫ u' ≫ a ◁ f ≫ dagger u' ≫ u' := by
    have h2 : (G ≫ u') ≫ a ◁ f ≫ dagger u' ≫ u' = (G ≫ u') ≫ a ◁ f :=
      (congrArg (fun x => (G ≫ u') ≫ a ◁ f ≫ x) hP.symm).trans h1
    simpa using h2.symm
  have : Simple Q := Simple.of_iso g₀.symm
  obtain ⟨z, hz⟩ : ∃ z : ℂ, u' ≫ a ◁ f ≫ dagger u' = z • 𝟙 Q :=
    ⟨_, (endScalar_smul_id_eq (bijective_algebraMap_end_of_simple' Q) _).symm⟩
  have h3 : u' ≫ a ◁ f = z • u' := by
    rw [cancel_epi] at h2
    calc u' ≫ a ◁ f = (u' ≫ a ◁ f ≫ dagger u') ≫ u' := by simpa using h2
      _ = z • u' := by rw [hz, Linear.smul_comp, Category.id_comp]
  exact hβ _ (TensorCat.Measurement.eq_smul_of_atFirst_unit
    (TensorCat.Measurement.eq_smul_of_pairFirst_comp q hu h3))

end Locality

/-- The curves measured among four anyons: those around the first and around the middle two
neighbours, and the one around the second and the fourth that passes behind the third. -/
theorem exchangeMeasurements_four :
    exchangeMeasurements 4 0 = {(1, 0), (1, 1), ((BraidGroup.σ 2)⁻¹, 1)} := by
  obtain ⟨h01, -, -, h13, -⟩ := LayoutSanity.segmentBraid_values
  have h12 : segmentBraid 4 1 2 = 1 := by simp [segmentBraid]
  ext γ
  constructor
  · rintro ⟨jk, hjk, hg, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjk
    rcases hjk with rfl | rfl | rfl
    · exact Or.inl (Prod.ext (hg.trans h01) (Fin.ext hj))
    · exact Or.inr (Or.inl (Prod.ext (hg.trans h12) (Fin.ext hj)))
    · exact Or.inr (Or.inr (Prod.ext (hg.trans h13) (Fin.ext hj)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0, 1), by simp, h01.symm, rfl⟩
    · exact ⟨(1, 2), by simp, h12.symm, rfl⟩
    · exact ⟨(1, 3), by simp, h13.symm, rfl⟩

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau
  Fib.isUnitaryBraidedFusion

/-- Two Fibonacci anyons are exchanged in either direction by measurements between them, but not
without a measurement. -/
theorem fibonacci_exchange (p : UnitaryDual (Fib.obj complexDatum 1)) :
    IsArraySimulable p 1 {0} (exchange (Fib.obj complexDatum 1) true) ∧
      IsArraySimulable p 1 {0} (exchange (Fib.obj complexDatum 1) false) ∧
        ¬ IsArraySimulable p 1 ∅ (exchange (Fib.obj complexDatum 1) true) := by
  have hσ : BraidGroup.σ (n := 2) (0 : Fin 1) ∈
      Subgroup.closure ((BraidGroup.σ (n := 2)) '' ({0} : Set (Fin 1))) :=
    Subgroup.subset_closure ⟨0, rfl, rfl⟩
  refine ⟨isArraySimulable_braidMor p hσ, isArraySimulable_braidMor p (inv_mem hσ), fun h => ?_⟩
  obtain ⟨φ, h⟩ := (isArraySimulable_empty p 1 _).1 h
  exact SimulationSanity.fibonacci_exchange_simulable.1 _ h

/-- On an array of three Fibonacci anyons the last two are exchanged by measurements between them,
but not by measurements between the first two. -/
theorem fibonacci_exchange_last (p : UnitaryDual (Fib.obj complexDatum 1)) :
    IsArraySimulable p 2 {1} (braidMor (BraidGroup.σ (n := 3) (1 : Fin 2)) _ _ fun _ => rfl) ∧
      ¬ IsArraySimulable p 2 {0}
        (braidMor (BraidGroup.σ (n := 3) (1 : Fin 2)) _ _ fun _ => rfl) :=
  ⟨isArraySimulable_braidMor p (Subgroup.subset_closure ⟨1, rfl, rfl⟩),
    not_isArraySimulable_far (a := Fib.obj complexDatum 1)
      ((Fib.realization complexDatum).exactPairing (Fib.realization_isUnital _) 1 1 _
        (Fib.zigzag _ 1).1 (Fib.zigzag _ 1).2) Fib.braiding_tau_ne_smul p⟩

/-- With measurements between all neighbours, as in the source's array, every braid of three
Fibonacci anyons is carried out. The exchanges of the first two and of the last two do not
commute. -/
theorem fibonacci_braids (p : UnitaryDual (Fib.obj complexDatum 1)) :
    (∀ β : BraidGroup 3, IsArraySimulable p 2 Set.univ (braidMor β _ _ fun _ => rfl)) ∧
      (braidMor (BraidGroup.σ (n := 3) (0 : Fin 2) * BraidGroup.σ (n := 3) (1 : Fin 2))
          (fun _ => Fib.obj complexDatum 1) (fun _ => Fib.obj complexDatum 1) fun _ => rfl) ≠
        braidMor (BraidGroup.σ (n := 3) (1 : Fin 2) * BraidGroup.σ (n := 3) (0 : Fin 2))
          (fun _ => Fib.obj complexDatum 1) (fun _ => Fib.obj complexDatum 1) fun _ => rfl := by
  refine ⟨fun β => isArraySimulable_braidMor p ?_, ?_⟩
  · rw [Set.image_univ, BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  let x : Fin 3 → Fib complexDatum := fun _ => Fib.obj complexDatum 1
  obtain ⟨_, he0⟩ := braidMor_σ (N := 3) (0 : Fin 2) x x fun _ => rfl
  obtain ⟨_, he1⟩ := braidMor_σ (N := 3) (1 : Fin 2) x x fun _ => rfl
  rw [braidMor_mul _ _ x x x (fun _ => rfl) (fun _ => rfl) fun _ => rfl,
    braidMor_mul _ _ x x x (fun _ => rfl) (fun _ => rfl) fun _ => rfl,
    show braidMor (BraidGroup.σ (n := 3) (0 : Fin 2)) x x (fun _ => rfl) =
      (atFirst (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom
        (Fib.obj complexDatum 1 ⊗ 𝟙_ _) : chargeObj x ⟶ chargeObj x) from
        he0.trans (Category.comp_id _),
    show braidMor (BraidGroup.σ (n := 3) (1 : Fin 2)) x x (fun _ => rfl) =
      (Fib.obj complexDatum 1 ◁ atFirst
        (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom (𝟙_ _) :
          chargeObj x ⟶ chargeObj x) from he1.trans (Category.comp_id _)]
  exact (TensorCat.Measurement.atFirst_braiding_not_comm p.exactPairing p.unitPair'_isometry
    Fib.braiding_tau_ne_smul).symm

end Fibonacci

section PointedModel

open Anyon.PointedModel

/-- The array of two computational anyons of the pointed model. -/
theorem pointedModel_array : allCharges (pairedArray (lineDual g₁) 1) =
    [δ g₁, δ g₁⁻¹, δ g₁, δ g₁] := rfl

/-- In an array of the pointed model, in which every third anyon from the second on has the charge
`ā` and the others have the charge `a`, every pair that is measured has trivial charge with
certainty. -/
theorem pointedModel_measured_neutral : ∀ N i : ℕ, 3 * i + 3 < N → ∀ γ ∈ exchangeMeasurements N i,
    curveProj (SimpleClass.mk (δ 1)) γ
      (lines fun k : Fin N => if k.val % 3 = 1 then g₁⁻¹ else g₁) = 𝟙 _ := by
  intro N i hi
  have h2 : 3 * i + 2 < N - 1 := by omega
  rintro ⟨g, j⟩ ⟨jk, hjk, hg, hj⟩
  rw [curveProj_lines, if_pos]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjk
  rcases hjk with rfl | rfl | rfl
  · obtain rfl : g = 1 := hg.trans (FurtherTheory.segmentBraid_adjacent N _)
    simp only at hj
    simp [hj, Nat.add_mod]
  · obtain rfl : g = 1 := hg.trans (FurtherTheory.segmentBraid_adjacent N _)
    simp only at hj
    simp [hj, Nat.add_mod]
  · obtain rfl : g = (BraidGroup.σ ⟨3 * i + 2, h2⟩)⁻¹ := by
      refine hg.trans ?_
      rw [FurtherTheory.segmentBraid_succ (by omega) hi, FurtherTheory.segmentBraid_adjacent,
        mul_one]
    simp only at hj
    rw [map_inv, BraidGroup.toPerm_σ_eq_swap]
    simp [hj, Nat.add_mod, Equiv.swap_apply_def]

/-- On the array of the pointed model every pair that is measured has trivial charge with
certainty. -/
theorem pointedModel_array_neutral (m : ℕ) (i : Fin m) :
    ∀ γ ∈ exchangeMeasurements (allCharges (pairedArray (lineDual g₁) m)).length i,
      curveProj (SimpleClass.mk (δ 1)) γ (allCharges (pairedArray (lineDual g₁) m)).get = 𝟙 _ := by
  have hl := length_allCharges_pairedArray (lineDual g₁) m
  have h : (allCharges (pairedArray (lineDual g₁) m)).get =
      lines fun k => if k.val % 3 = 1 then g₁⁻¹ else g₁ := by
    funext k
    have hk := getElem?_allCharges_pairedArray (lineDual g₁) m k
    rw [List.getElem?_eq_getElem k.2, if_pos (hl ▸ k.2), Option.some.injEq] at hk
    refine hk.trans ?_
    rw [lines]
    split_ifs <;> rfl
  rw [h]
  exact pointedModel_measured_neutral _ i (by omega)

/-- In the pointed model the exchange of two equal charges is the phase `i`, for which nothing has
to be measured. -/
theorem pointedModel_exchange :
    IsArraySimulable (lineDual g₁) 1 ∅ (exchange (δ g₁) true) := by
  rw [isArraySimulable_empty, LayoutSanity.pointedModel_exchange]
  refine ⟨Real.pi / 2, ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- Twice the identity is not carried out. -/
theorem pointedModel_not_two :
    ¬ IsArraySimulable (lineDual g₁) 1 Set.univ ((2 : ℂ) • 𝟙 _) :=
  not_isArraySimulable_two _ _ _

end PointedModel

end FurtherTheorems.MeasurementArray.ArraySanity
