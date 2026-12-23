/-
Tests for the powers of `V`, shifts, and the homology groups of filtered complexes.
-/
import Canon.FloerAnalysis.TensorV
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.PointComplex
import Canon.Models.GridConcordance.IntervalComplex
import Canon.Models.GridConcordance.TrefoilComplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for `vPower`, `shift`, `degreeHomology` and `associatedGradedHomology`

* `V^{⊗ k}` has the bidegree pieces of the bigraded space of link Floer theory, the Euler
  characteristic `(1 - T⁻¹)^k`, dimensions `1, 2, 1` for `k = 2`, and is built from `V` by tensor
  products with the unit `V^{⊗ 0}`.
* The staircase of the trefoil has homology `F₂` in degree `0` alone, while its associated graded
  homology has rank one in each of `(0, 1)`, `(-1, 0)`, `(-2, -1)`; tensored with `V` it has rank
  two in `(-1, 0)`.  An arrow within one level kills both homologies, an arrow between two levels
  only the unfiltered one.
* With a differential that keeps levels the associated graded homology is the bigraded homology
  from which link Floer homology is formed, and the unfiltered one is that with the levels
  forgotten.
* A shift moves both homologies by the shifts of the gradings and is seen by them; the associated
  graded homology is an invariant of filtered homotopy equivalence.
-/

namespace FloerAnalysis.TensorVTest

open GridConcordance Module

/-! ### Computations -/

/-- If every boundary drops the level, the associated graded homology in a bidegree has the
generators of that bidegree as a basis. -/
theorem finrank_graded_of_strict (C : FilteredComplex)
    (hd : ∀ s, ∀ v ∈ C.filtration s, C.d v ∈ C.filtration (s - 1)) (e s : ℤ) :
    finrank (ZMod 2) (associatedGradedHomology C e s) =
      Nat.card {x // C.maslov x = e ∧ C.level x = s} := by
  classical
  have hG : ∀ v ∈ C.grading (e + 1), C.d v ∈ C.grading e := fun v hv => by
    simpa using FilteredComplex.mem_grading_of_forall C C (a := -1) C.d
      (fun x y hy => by rw [C.maslov_of_mem_support x y hy]; ring) (e + 1) v hv
  set S : Set C.Generator := {x | C.maslov x = e ∧ C.level x = s}
  have hcyc : gradedPieceCycles C.grading C.filtration C.d e s =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e ∧ C.level x ≤ s} := by
    refine le_antisymm (fun v hv => ?_) fun v hv => ?_
    · rw [mem_gradedPieceCycles] at hv
      exact (Finsupp.mem_supported _ v).2 fun x hx =>
        ⟨(Finsupp.mem_supported _ v).1 hv.1.1 hx, (Finsupp.mem_supported _ v).1 hv.1.2 hx⟩
    · rw [mem_gradedPieceCycles]
      exact ⟨⟨Finsupp.supported_mono (fun x hx => hx.1) hv,
          Finsupp.supported_mono (fun x hx => hx.2) hv⟩,
        hd s v (Finsupp.supported_mono (fun x hx => hx.2) hv)⟩
  have hbd : gradedPieceBoundaries C.grading C.filtration C.d e s =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e ∧ C.level x ≤ s - 1} := by
    have he : Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e ∧ C.level x ≤ s - 1} =
        C.grading e ⊓ C.filtration (s - 1) := by
      refine le_antisymm (fun v hv => ⟨Finsupp.supported_mono (fun x hx => hx.1) hv,
        Finsupp.supported_mono (fun x hx => hx.2) hv⟩) fun v hv => ?_
      exact (Finsupp.mem_supported _ v).2 fun x hx =>
        ⟨(Finsupp.mem_supported _ v).1 hv.1 hx, (Finsupp.mem_supported _ v).1 hv.2 hx⟩
    rw [he]
    refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hG v hv.1, hd s v hv.2⟩
  let p : gradedPieceCycles C.grading C.filtration C.d e s →ₗ[ZMod 2]
      Finsupp.supported (ZMod 2) (ZMod 2) S :=
    Finsupp.restrictDom (ZMod 2) (ZMod 2) S ∘ₗ Submodule.subtype _
  have hsurj : Function.Surjective p := fun w => by
    refine ⟨⟨w.1, hcyc ▸ Finsupp.supported_mono (s := S)
      (t := {x | C.maslov x = e ∧ C.level x ≤ s}) (fun x hx => ⟨hx.1, hx.2.le⟩) w.2⟩, ?_⟩
    exact LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype S) w
  have hker : LinearMap.ker p = (gradedPieceBoundaries C.grading C.filtration C.d e s).comap
      (gradedPieceCycles C.grading C.filtration C.d e s).subtype := by
    ext ⟨v, hv⟩
    rw [hcyc, Finsupp.mem_supported'] at hv
    rw [Submodule.mem_comap, hbd, Finsupp.mem_supported', LinearMap.mem_ker, Subtype.ext_iff,
      Finsupp.ext_iff]
    refine forall_congr' fun x => ?_
    have hx := hv x
    have hp : (Finsupp.restrictDom (ZMod 2) (ZMod 2) S v : C.Generator →₀ ZMod 2) x =
        if x ∈ S then v x else 0 := by
      rw [Finsupp.restrictDom_apply]
      exact Finsupp.filter_apply (fun y => y ∈ S) v x
    change (Finsupp.restrictDom (ZMod 2) (ZMod 2) S v : C.Generator →₀ ZMod 2) x = 0 ↔ _
    rw [hp]
    simp only [Set.mem_ofPred_eq, S, Submodule.subtype_apply] at hx ⊢
    grind
  refine ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (p.quotKerEquivOfSurjective hsurj)).finrank_eq.trans ?_
  rw [(Finsupp.supportedEquivFinsupp (R := ZMod 2) (M := ZMod 2) S).finrank_eq]
  have := Fintype.ofFinite S
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  rfl

/-- Without differential the homology in a degree has the generators of that degree as a
basis. -/
theorem finrank_degree_of_d_eq_zero (C : FilteredComplex) (h : C.d = 0) (e : ℤ) :
    finrank (ZMod 2) (degreeHomology C e) = Nat.card {x // C.maslov x = e} := by
  have hc : C.grading e ⊓ LinearMap.ker C.d = C.grading e := by
    rw [h, LinearMap.ker_zero, inf_top_eq]
  have hb : ((C.grading (e + 1)).map C.d).comap
      (C.grading e ⊓ LinearMap.ker C.d).subtype = ⊥ := by
    rw [h, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  refine ((Submodule.quotEquivOfEqBot _ hb).trans (LinearEquiv.ofEq _ _ hc)).finrank_eq.trans ?_
  refine (Finsupp.supportedEquivFinsupp (R := ZMod 2) (M := ZMod 2)
    {x | C.maslov x = e}).finrank_eq.trans ?_
  have := Fintype.ofFinite {x | C.maslov x = e}
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  rfl

/-- A complex without differential drops the level at every boundary. -/
theorem strict_of_d_eq_zero (C : FilteredComplex) (h : C.d = 0) :
    ∀ s, ∀ v ∈ C.filtration s, C.d v ∈ C.filtration (s - 1) := fun s v _ => by
  rw [h]
  exact zero_mem _

/-! ### The powers of `V` -/

/-- The differential of `V^{⊗ k}` is zero and its two gradings agree. -/
theorem vPower_diagonal (k : ℕ) :
    (vPower k).d = 0 ∧ ∀ x, (vPower k).maslov x = (vPower k).level x :=
  ⟨rfl, fun _ => rfl⟩

/-- The associated graded homology of `V^{⊗ k}` has the bidegree pieces of the bigraded space
`V^{⊗ k}` of link Floer theory, for one component. -/
theorem finrank_vPower_eq_vSpacePower (k : ℕ) (e s : ℤ) :
    finrank (ZMod 2) (associatedGradedHomology (vPower k) e s) =
      finrank (ZMod 2) (HeegaardFloer.vSpacePower (fun _ : Unit => k) e fun _ => (s : ℚ)) := by
  classical
  rw [finrank_graded_of_strict _ (strict_of_d_eq_zero _ (vPower_diagonal k).1)]
  refine Eq.symm ?_
  change finrank (ZMod 2) ({T : Finset (Σ _ : Unit, Fin k) //
    -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = fun _ => (s : ℚ)} →₀ ZMod 2) = _
  have := Fintype.ofFinite {T : Finset (Σ _ : Unit, Fin k) //
    -(T.card : ℤ) = e ∧ -(∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = fun _ => (s : ℚ)}
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv
    { toFun := fun T j => decide (⟨(), j⟩ ∈ T)
      invFun := fun f => Finset.univ.filter fun x => f x.2 = true
      left_inv := fun T => by ext ⟨⟨⟩, j⟩; simp
      right_inv := fun f => by funext j; simp } fun T => ?_)
  change _ ↔ -(lowCount (fun j => decide ((⟨(), j⟩ : Σ _ : Unit, Fin k) ∈ T)) : ℤ) = e ∧
    -(lowCount (fun j => decide ((⟨(), j⟩ : Σ _ : Unit, Fin k) ∈ T)) : ℤ) = s
  have hc : lowCount (fun j => decide ((⟨(), j⟩ : Σ _ : Unit, Fin k) ∈ T)) = T.card := by
    refine Finset.card_bij (fun j _ => ⟨(), j⟩) ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro i _ j _ h; simpa using h
    · rintro ⟨⟨⟩, j⟩ h; exact ⟨j, by simpa using h, rfl⟩
  rw [hc]
  refine and_congr Iff.rfl ?_
  rw [funext_iff]
  simp only [Unique.forall_iff, Pi.neg_apply, Finset.sum_apply]
  have hs : ∑ x ∈ T, (Pi.single x.1 (1 : ℚ) : Unit → ℚ) default = (T.card : ℚ) := by
    rw [Finset.sum_congr rfl fun x _ =>
      (show (Pi.single x.1 (1 : ℚ) : Unit → ℚ) default = 1 by simp)]
    simp
  rw [hs]
  norm_cast

/-- `V^{⊗ 2}` is four-dimensional. -/
theorem vPower_generators : Nat.card (vPower 2).Generator = 4 := by
  change Nat.card (Fin 2 → Bool) = 4
  simp

/-- The gradings of `V^{⊗ k}` lie between `-k` and `0`. -/
theorem vPower_range : ∀ (k : ℕ) (x : (vPower k).Generator),
    -(k : ℤ) ≤ (vPower k).maslov x ∧ (vPower k).maslov x ≤ 0 := by
  intro k x
  change -(k : ℤ) ≤ -(lowCount (x : Fin k → Bool) : ℤ) ∧ -(lowCount (x : Fin k → Bool) : ℤ) ≤ 0
  have h : ∀ f : Fin k → Bool, lowCount f ≤ k := fun f =>
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
  have := h x
  omega

/-- `V^{⊗ 0}` is one class in bidegree `(0, 0)`; `V` has one in `(0, 0)`, one in `(-1, -1)` and
none in `(-1, 0)`. -/
theorem vPower_zero_one_values :
    finrank (ZMod 2) (associatedGradedHomology (vPower 0) 0 0) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology (vPower 1) 0 0) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology (vPower 1) (-1) (-1)) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology (vPower 1) (-1) 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [finrank_graded_of_strict _ (strict_of_d_eq_zero _ (vPower_diagonal _).1)]
  · change Nat.card {x : Fin 0 → Bool // -(lowCount x : ℤ) = 0 ∧ -(lowCount x : ℤ) = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 1 → Bool // -(lowCount x : ℤ) = 0 ∧ -(lowCount x : ℤ) = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 1 → Bool // -(lowCount x : ℤ) = -1 ∧ -(lowCount x : ℤ) = -1} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 1 → Bool // -(lowCount x : ℤ) = -1 ∧ -(lowCount x : ℤ) = 0} = 0
    rw [Nat.card_eq_fintype_card]
    decide

/-- The unfiltered homology of `V^{⊗ 2}` is that of the two-torus, moved to degrees `0, -1, -2`:
dimensions `1, 2, 1`. -/
theorem vPower_two_degree :
    finrank (ZMod 2) (degreeHomology (vPower 2) 0) = 1 ∧
      finrank (ZMod 2) (degreeHomology (vPower 2) (-1)) = 2 ∧
      finrank (ZMod 2) (degreeHomology (vPower 2) (-2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [finrank_degree_of_d_eq_zero _ (vPower_diagonal 2).1]
  · change Nat.card {x : Fin 2 → Bool // -(lowCount x : ℤ) = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 2 → Bool // -(lowCount x : ℤ) = -1} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 2 → Bool // -(lowCount x : ℤ) = -2} = 1
    rw [Nat.card_eq_fintype_card]
    decide

/-- The number of factors at the lower generator adds over the first factor and the others. -/
theorem lowCount_cons {k : ℕ} (b : Bool) (f : Fin k → Bool) :
    lowCount (Fin.cons b f : Fin (k + 1) → Bool) = (if b then 1 else 0) + lowCount f := by
  simp only [lowCount, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

/-- One factor more: `V ⊗ V^{⊗ k}` is `V^{⊗ (k + 1)}`. -/
theorem vPower_succ (k : ℕ) :
    ((vPower 1).tensor (vPower k)).Equivalent (vPower (k + 1)) := by
  have key : ∀ (f : Fin 1 → Bool) (g : Fin k → Bool),
      -(lowCount (Fin.cons (f 0) g : Fin (k + 1) → Bool) : ℤ) =
        -(lowCount f : ℤ) + -(lowCount g : ℤ) := by
    intro f g
    rw [lowCount_cons, show lowCount f = (if f 0 then 1 else 0) by
      rw [lowCount, Finset.card_filter, Fin.sum_univ_one]]
    push_cast
    ring
  refine FilteredComplex.Equivalent.of_generatorEquiv
    ((Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.refl _)).trans
      (Fin.consEquiv fun _ => Bool)) (fun p => key p.1 p.2) (fun p => key p.1 p.2) fun p => ?_
  refine (congrArg _ (FilteredComplex.tensorD_single (vPower 1) (vPower k) p)).trans ?_
  rw [show (vPower 1).d = 0 from rfl, show (vPower k).d = 0 from rfl, LinearMap.zero_apply,
    LinearMap.zero_apply, map_zero, map_zero, add_zero]
  exact Finsupp.mapDomain_zero

/-- No copy of `V` changes nothing. -/
theorem tensor_vPower_zero (C : FilteredComplex) : (C.tensor (vPower 0)).Equivalent C := by
  have hu : ∀ u : Fin 0 → Bool, (lowCount u : ℤ) = 0 := fun u => by simp [lowCount]
  have : Unique (vPower 0).Generator := inferInstanceAs (Unique (Fin 0 → Bool))
  refine FilteredComplex.Equivalent.of_generatorEquiv (Equiv.prodUnique _ (vPower 0).Generator)
    (fun p => ?_) (fun p => ?_) fun p => ?_
  · change C.maslov p.1 = C.maslov p.1 + -(lowCount p.2 : ℤ)
    erw [hu, neg_zero, add_zero]
  · change C.level p.1 = C.level p.1 + -(lowCount p.2 : ℤ)
    erw [hu, neg_zero, add_zero]
  · refine (congrArg _ (FilteredComplex.tensorD_single C (vPower 0) p)).trans ?_
    rw [show (vPower 0).d = 0 from rfl, LinearMap.zero_apply, map_zero, add_zero,
      Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_comp.symm.trans Finsupp.mapDomain_id

/-- The Euler characteristic of `V^{⊗ k}` is `(1 - T⁻¹)^k`, the factor in the normalisation of
the Alexander grading. -/
theorem eulerCharacteristic_vPower (k : ℕ) :
    (vPower k).eulerCharacteristic = (1 - LaurentPolynomial.T (-1)) ^ k := by
  change ∑ᶠ f : Fin k → Bool, ((-(lowCount f : ℤ)).negOnePow : ℤ) •
    LaurentPolynomial.T (-(lowCount f : ℤ)) = _
  rw [finsum_eq_sum_of_fintype]
  induction k with
  | zero => simp [lowCount]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      pow_succ', ← ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    change ((-(lowCount (Fin.cons true g : Fin (n + 1) → Bool) : ℤ)).negOnePow : ℤ) •
        LaurentPolynomial.T (-(lowCount (Fin.cons true g : Fin (n + 1) → Bool) : ℤ)) +
      ((-(lowCount (Fin.cons false g : Fin (n + 1) → Bool) : ℤ)).negOnePow : ℤ) •
        LaurentPolynomial.T (-(lowCount (Fin.cons false g : Fin (n + 1) → Bool) : ℤ)) = _
    rw [lowCount_cons, lowCount_cons, if_pos rfl, if_neg Bool.false_ne_true, zero_add,
      Nat.cast_add, Nat.cast_one, neg_add, Int.negOnePow_add, Units.val_mul,
      LaurentPolynomial.T_add, Int.negOnePow_neg, Int.negOnePow_one, sub_mul, one_mul,
      Units.val_neg, Units.val_one, neg_one_mul, neg_smul, mul_smul_comm]
    abel

/-! ### The trefoil and the interval -/

/-- Every arrow of the staircase of the trefoil drops the level. -/
theorem trefoil_strict : ∀ s, ∀ v ∈ trefoilComplex.filtration s,
    trefoilComplex.d v ∈ trefoilComplex.filtration (s - 1) := by
  intro s v hv
  change trefoilD v ∈ _
  rw [trefoilD_apply]
  by_cases h : v 1 = 0
  · rw [h, Finsupp.single_zero]
    exact zero_mem _
  · refine Finsupp.single_mem_supported (ZMod 2) _ ?_
    have h0 : (![1, 0, -1] : Fin 3 → ℤ) 1 ≤ s :=
      (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 h)
    change (![1, 0, -1] : Fin 3 → ℤ) 2 ≤ s - 1
    simp at h0 ⊢
    omega

/-- The associated graded homology of the trefoil's staircase is `F₂` in each of `(0, 1)`,
`(-1, 0)` and `(-2, -1)`, and zero in `(0, 0)`. -/
theorem trefoil_graded :
    finrank (ZMod 2) (associatedGradedHomology trefoilComplex 0 1) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology trefoilComplex (-1) 0) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology trefoilComplex (-2) (-1)) = 1 ∧
      finrank (ZMod 2) (associatedGradedHomology trefoilComplex 0 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [finrank_graded_of_strict _ trefoil_strict]
  · change Nat.card {x : Fin 3 // ![(0 : ℤ), -1, -2] x = 0 ∧ ![(1 : ℤ), 0, -1] x = 1} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 3 // ![(0 : ℤ), -1, -2] x = -1 ∧ ![(1 : ℤ), 0, -1] x = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 3 // ![(0 : ℤ), -1, -2] x = -2 ∧ ![(1 : ℤ), 0, -1] x = -1} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {x : Fin 3 // ![(0 : ℤ), -1, -2] x = 0 ∧ ![(1 : ℤ), 0, -1] x = 0} = 0
    rw [Nat.card_eq_fintype_card]
    decide

/-- The cycles of degree `-1` of the trefoil's staircase are zero, so its homology there
vanishes. -/
theorem trefoil_degree_neg_one : Subsingleton (degreeHomology trefoilComplex (-1)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
  intro v hv
  have hker : trefoilD v = 0 := hv.2
  rw [trefoilD_apply, Finsupp.single_eq_zero] at hker
  have : v = 0 := by
    ext i
    by_contra h
    have hi : (![0, -1, -2] : Fin 3 → ℤ) i = -1 :=
      (Finsupp.mem_supported _ _).1 hv.1 (Finsupp.mem_support_iff.2 h)
    fin_cases i <;> simp_all
  rw [this]
  exact zero_mem _

/-- The generator of degree `-2` of the trefoil's staircase is a boundary. -/
theorem trefoil_degree_neg_two : Subsingleton (degreeHomology trefoilComplex (-2)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
  intro v hv
  refine ⟨Finsupp.single 1 (v 2), Finsupp.single_mem_supported (ZMod 2) _
    (show (![0, -1, -2] : Fin 3 → ℤ) 1 = -2 + 1 by simp), ?_⟩
  change trefoilD (Finsupp.single 1 (v 2)) = v
  rw [trefoilD_apply, Finsupp.single_eq_same]
  ext i
  by_cases h : v i = 0
  · fin_cases i <;> simp_all
  · have hi : (![0, -1, -2] : Fin 3 → ℤ) i = -2 :=
      (Finsupp.mem_supported _ _).1 hv.1 (Finsupp.mem_support_iff.2 h)
    fin_cases i <;> simp_all

/-- The trefoil's staircase has a class in degree `0` that is not a boundary. -/
theorem trefoil_degree_zero : finrank (ZMod 2) (degreeHomology trefoilComplex 0) = 1 := by
  have hc : trefoilComplex.grading 0 ⊓ LinearMap.ker trefoilComplex.d =
      Finsupp.supported (ZMod 2) (ZMod 2) ({0} : Set (Fin 3)) := by
    refine le_antisymm (fun v hv => (Finsupp.mem_supported _ v).2 fun i hi => ?_) fun v hv => ?_
    · have hi' : (![0, -1, -2] : Fin 3 → ℤ) i = 0 := (Finsupp.mem_supported _ _).1 hv.1 hi
      fin_cases i <;> simp_all
    · refine ⟨Finsupp.supported_mono (s := ({0} : Set (Fin 3)))
        (t := {i | (![0, -1, -2] : Fin 3 → ℤ) i = 0}) (by simp) hv, ?_⟩
      change trefoilD v = 0
      rw [trefoilD_apply, (Finsupp.mem_supported' _ v).1 hv 1 (by simp), Finsupp.single_zero]
  have hb : ((trefoilComplex.grading (0 + 1)).map trefoilComplex.d).comap
      (trefoilComplex.grading 0 ⊓ LinearMap.ker trefoilComplex.d).subtype = ⊥ := by
    have h : {i | (![0, -1, -2] : Fin 3 → ℤ) i = 0 + 1} = (∅ : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [show trefoilComplex.grading (0 + 1) =
      Finsupp.supported (ZMod 2) (ZMod 2) (∅ : Set (Fin 3)) from congrArg _ h,
      Finsupp.supported_empty, Submodule.map_bot, Submodule.comap_bot, Submodule.ker_subtype]
  refine ((Submodule.quotEquivOfEqBot _ hb).trans (LinearEquiv.ofEq _ _ hc)).finrank_eq.trans ?_
  rw [(Finsupp.supportedEquivFinsupp (R := ZMod 2) (M := ZMod 2)
    ({0} : Set (Fin 3))).finrank_eq, finrank_finsupp_self]
  simp

/-- Tensored with `V`, the trefoil's staircase has rank two in bidegree `(-1, 0)`. -/
theorem trefoil_tensor_vPower :
    finrank (ZMod 2) (associatedGradedHomology (trefoilComplex.tensor (vPower 1)) (-1) 0) = 2 := by
  rw [finrank_graded_of_strict _ ?_]
  · change Nat.card {x : Fin 3 × (Fin 1 → Bool) //
      ![(0 : ℤ), -1, -2] x.1 + -(lowCount x.2 : ℤ) = -1 ∧
        ![(1 : ℤ), 0, -1] x.1 + -(lowCount x.2 : ℤ) = 0} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  · intro s v hv
    have h : (trefoilComplex.tensor (vPower 1)).d v ∈
        (shift (trefoilComplex.tensor (vPower 1)) 0 1).filtration s := by
      refine FilteredComplex.mem_filtration_of_forall (trefoilComplex.tensor (vPower 1))
        (shift (trefoilComplex.tensor (vPower 1)) 0 1) _ (fun p q hq => ?_) s v hv
      have hp : (trefoilComplex.tensor (vPower 1)).d (Finsupp.single p 1) =
          Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, p.2))
            (trefoilComplex.d (Finsupp.single p.1 1)) := by
        refine (FilteredComplex.tensorD_single trefoilComplex (vPower 1) p).trans ?_
        rw [show (vPower 1).d = 0 from rfl, LinearMap.zero_apply, map_zero, add_zero]
      classical
      have hq' := (congrArg Finsupp.support hp) ▸ hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq')
      obtain ⟨i, b⟩ := p
      fin_cases i <;> simp [trefoilD_single] at hz
      subst hz
      change ![(1 : ℤ), 0, -1] 2 + _ + 1 ≤ ![(1 : ℤ), 0, -1] 1 + _
      simp
    refine Finsupp.supported_mono (fun x (hx : _ + 1 ≤ s) => ?_) h
    change _ ≤ s - 1
    omega

/-- The differential of the interval at a vector. -/
theorem intervalD_apply (v : Fin 2 →₀ ZMod 2) : intervalD v = Finsupp.single 1 (v 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, hv, hw, Finsupp.add_apply, Finsupp.single_add]
  | single x r =>
    rw [intervalD, Finsupp.linearCombination_single]
    fin_cases x <;> simp [Finsupp.smul_single]

/-- An arrow within one level kills the class of its head. -/
theorem interval_graded_head :
    Subsingleton (associatedGradedHomology (intervalComplex 0 0 0 le_rfl) 0 0) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
  intro v hv
  rw [mem_gradedPieceCycles] at hv
  refine Submodule.mem_sup_left ⟨Finsupp.single 0 (v 1), ⟨?_, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported (ZMod 2) _
      (show ![(0 : ℤ) + 1, 0] 0 = 0 + 1 from rfl)
  · exact Finsupp.single_mem_supported (ZMod 2) _ (show ![(0 : ℤ), 0] 0 ≤ 0 from le_rfl)
  · change intervalD (Finsupp.single 0 (v 1)) = v
    rw [intervalD_apply, Finsupp.single_eq_same]
    have h0 : v 0 = 0 := by
      by_contra h
      have := (Finsupp.mem_supported _ _).1 hv.1.1 (Finsupp.mem_support_iff.2 h)
      simp at this
    ext i
    fin_cases i <;> simp [h0]

/-- An arrow within one level kills the class of its tail. -/
theorem interval_graded_tail :
    Subsingleton (associatedGradedHomology (intervalComplex 0 0 0 le_rfl) 1 0) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
  intro v hv
  rw [mem_gradedPieceCycles] at hv
  have h0 : v 0 = 0 := by
    by_contra h
    have hd := hv.2
    change intervalD v ∈ _ at hd
    rw [intervalD_apply] at hd
    have hs : (1 : Fin 2) ∈ ((Finsupp.single (1 : Fin 2) (v 0)).support : Set (Fin 2)) :=
      Finsupp.mem_support_iff.2 (by simpa using h)
    have := (Finsupp.mem_supported _ _).1 hd hs
    simp at this
  have : v = 0 := by
    ext i
    fin_cases i
    · simpa using h0
    · by_contra h
      have := (Finsupp.mem_supported _ _).1 hv.1.1 (Finsupp.mem_support_iff.2 h)
      simp at this
  rw [this]
  exact zero_mem _

/-- An arrow between two levels kills the unfiltered class of its head and leaves a class in the
associated graded homology. -/
theorem interval_drop :
    Subsingleton (degreeHomology (intervalComplex 0 1 0 zero_le_one) 0) ∧
      finrank (ZMod 2) (associatedGradedHomology (intervalComplex 0 1 0 zero_le_one) 0 0) = 1 := by
  constructor
  · refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
    intro v hv
    refine ⟨Finsupp.single 0 (v 1), Finsupp.single_mem_supported (ZMod 2) _
      (show ![(0 : ℤ) + 1, 0] 0 = 0 + 1 from rfl), ?_⟩
    change intervalD (Finsupp.single 0 (v 1)) = v
    rw [intervalD_apply, Finsupp.single_eq_same]
    ext i
    by_cases h : v i = 0
    · fin_cases i <;> simp_all
    · have := (Finsupp.mem_supported _ _).1 hv.1 (Finsupp.mem_support_iff.2 h)
      fin_cases i <;> simp_all
  · rw [finrank_graded_of_strict _ ?_]
    · change Nat.card {x : Fin 2 // ![(0 : ℤ) + 1, 0] x = 0 ∧ ![(1 : ℤ), 0] x = 0} = 1
      rw [Nat.card_eq_fintype_card]
      decide
    · intro s v hv
      change intervalD v ∈ _
      rw [intervalD_apply]
      by_cases h : v 0 = 0
      · rw [h, Finsupp.single_zero]
        exact zero_mem _
      · refine Finsupp.single_mem_supported (ZMod 2) _ ?_
        have h0 : (![1, 0] : Fin 2 → ℤ) 0 ≤ s :=
          (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 h)
        change (![1, 0] : Fin 2 → ℤ) 1 ≤ s - 1
        simp at h0 ⊢
        omega

/-! ### The bigraded homology of link Floer theory -/

/-- The homology in a degree is the bigraded homology with all levels zero. -/
theorem degree_equiv_bigradedHomology (C : FilteredComplex) (e : ℤ) :
    Nonempty (degreeHomology C e ≃ₗ[ZMod 2] HeegaardFloer.bigradedHomology C.d C.maslov
      (fun _ (_ : Fin 1) => (0 : ℚ)) e 0) := by
  have hp : ∀ j, C.grading j = HeegaardFloer.bigradedPiece C.maslov
      (fun _ (_ : Fin 1) => (0 : ℚ)) j 0 := fun j =>
    congrArg (Finsupp.supported (ZMod 2) (ZMod 2))
      (Set.ext fun x => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩)
  change Nonempty (Submodule.subquotient (C.grading e ⊓ LinearMap.ker C.d)
    ((C.grading (e + 1)).map C.d) ≃ₗ[ZMod 2] _)
  rw [hp e, hp (e + 1)]
  exact ⟨LinearEquiv.refl _ _⟩

/-- When the differential keeps the levels, the associated graded homology is the bigraded
homology of link Floer theory. -/
theorem graded_equiv_bigradedHomology (C : FilteredComplex)
    (hd : ∀ x, ∀ y ∈ (C.d (Finsupp.single x 1)).support, C.level y = C.level x) (e s : ℤ) :
    Nonempty (associatedGradedHomology C e s ≃ₗ[ZMod 2] HeegaardFloer.bigradedHomology C.d C.maslov
      (fun x (_ : Fin 1) => (C.level x : ℚ)) e fun _ => (s : ℚ)) := by
  classical
  set A : C.Generator → Fin 1 → ℚ := fun x _ => (C.level x : ℚ)
  have hmem : ∀ j v, v ∈ HeegaardFloer.bigradedPiece C.maslov A j (fun _ => (s : ℚ)) ↔
      ∀ x ∈ v.support, C.maslov x = j ∧ C.level x = s := fun j v => by
    refine (Finsupp.mem_supported _ v).trans (forall₂_congr fun x _ => and_congr Iff.rfl ?_)
    exact funext_iff.trans (by simp [A])
  let S : Set C.Generator := {x | C.level x = s}
  let p : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2) :=
    (Finsupp.supported (ZMod 2) (ZMod 2) S).subtype ∘ₗ Finsupp.restrictDom (ZMod 2) (ZMod 2) S
  have hp : ∀ v x, p v x = if C.level x = s then v x else 0 := fun v x => by
    change (Finsupp.restrictDom (ZMod 2) (ZMod 2) S v : C.Generator →₀ ZMod 2) x = _
    rw [Finsupp.restrictDom_apply]
    exact Finsupp.filter_apply (fun y => y ∈ S) v x
  -- the differential commutes with the projection to a level
  have hcomm : ∀ v, C.d (p v) = p (C.d v) := by
    refine fun v => LinearMap.congr_fun (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_ :
      C.d ∘ₗ p = p ∘ₗ C.d) v
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    have h1 : p (Finsupp.single x 1) =
        if C.level x = s then Finsupp.single x (1 : ZMod 2) else 0 := by
      ext z
      rw [hp]
      by_cases hxz : x = z
      · subst hxz
        split_ifs <;> simp
      · split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm hxz)]
    ext y
    rw [h1, hp]
    by_cases hy : C.d (Finsupp.single x 1) y = 0
    · split_ifs <;> simp [hy]
    · have := hd x y (Finsupp.mem_support_iff.2 hy)
      split_ifs <;> simp_all
  have hG : ∀ j v, v ∈ C.grading j ↔ ∀ x ∈ v.support, C.maslov x = j :=
    fun _ v => Finsupp.mem_supported _ v
  have hF : ∀ j v, v ∈ C.filtration j ↔ ∀ x ∈ v.support, C.level x ≤ j :=
    fun _ v => Finsupp.mem_supported _ v
  have hproj : ∀ j v, v ∈ C.grading j →
      p v ∈ HeegaardFloer.bigradedPiece C.maslov A j fun _ => (s : ℚ) := fun j v hv => by
    refine (hmem j _).2 fun x hx => ?_
    rw [Finsupp.mem_support_iff, hp] at hx
    split_ifs at hx with h
    · exact ⟨(hG j v).1 hv x (Finsupp.mem_support_iff.2 hx), h⟩
    · exact absurd rfl hx
  have hlow : ∀ v, v ∈ C.filtration (s - 1) → p v = 0 := fun v hv => by
    ext x
    rw [hp, Finsupp.zero_apply]
    split_ifs with h
    · by_contra hx
      have := (hF _ v).1 hv x (Finsupp.mem_support_iff.2 hx)
      omega
    · rfl
  have hrest : ∀ v, v ∈ C.filtration s → v - p v ∈ C.filtration (s - 1) := fun v hv => by
    refine (hF _ _).2 fun x hx => ?_
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, hp] at hx
    by_cases h : C.level x = s
    · simp [h] at hx
    · rw [if_neg h, sub_zero] at hx
      have := (hF _ v).1 hv x (Finsupp.mem_support_iff.2 hx)
      omega
  have hfix : ∀ j v, v ∈ HeegaardFloer.bigradedPiece C.maslov A j (fun _ => (s : ℚ)) →
      p v = v ∧ v ∈ C.grading j ∧ v ∈ C.filtration s := fun j v hv => by
    refine ⟨Finsupp.ext fun x => ?_, (hG _ v).2 fun x hx => ((hmem j v).1 hv x hx).1,
      (hF _ v).2 fun x hx => ((hmem j v).1 hv x hx).2.le⟩
    rw [hp]
    split_ifs with h
    · rfl
    · by_contra hx
      exact h ((hmem j v).1 hv x (Finsupp.mem_support_iff.2 (Ne.symm hx))).2
  let cyc := HeegaardFloer.bigradedPiece C.maslov A e (fun _ => (s : ℚ)) ⊓ LinearMap.ker C.d
  have hmap : ∀ v ∈ gradedPieceCycles C.grading C.filtration C.d e s, p v ∈ cyc := fun v hv => by
    rw [mem_gradedPieceCycles] at hv
    exact ⟨hproj e v hv.1.1, LinearMap.mem_ker.2 ((hcomm v).trans (hlow _ hv.2))⟩
  let φ : gradedPieceCycles C.grading C.filtration C.d e s →ₗ[ZMod 2]
      HeegaardFloer.bigradedHomology C.d C.maslov A e fun _ => (s : ℚ) :=
    Submodule.mkQ _ ∘ₗ p.restrict hmap
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨hfw, hwG, hwF⟩ := hfix e w hw.1
    refine ⟨⟨w, mem_gradedPieceCycles.2 ⟨⟨hwG, hwF⟩, ?_⟩⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext hfw)⟩
    rw [show C.d w = 0 from hw.2]
    exact zero_mem _
  have hker : LinearMap.ker φ = (gradedPieceBoundaries C.grading C.filtration C.d e s).comap
      (gradedPieceCycles C.grading C.filtration C.d e s).subtype := by
    ext ⟨v, hv⟩
    rw [mem_gradedPieceCycles] at hv
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change (∃ u ∈ HeegaardFloer.bigradedPiece C.maslov A (e + 1) (fun _ => (s : ℚ)),
      C.d u = p v) ↔ v ∈ gradedPieceBoundaries C.grading C.filtration C.d e s
    constructor
    · rintro ⟨u, hu, hd'⟩
      obtain ⟨-, huG, huF⟩ := hfix _ u hu
      have h : v - C.d u ∈ C.grading e ⊓ C.filtration (s - 1) :=
        ⟨sub_mem hv.1.1 (hd' ▸ (hfix e _ (hproj e v hv.1.1)).2.1), hd' ▸ hrest v hv.1.2⟩
      simpa [gradedPieceBoundaries] using
        Submodule.add_mem_sup (S := (C.grading (e + 1) ⊓ C.filtration s).map C.d)
          ⟨u, ⟨huG, huF⟩, rfl⟩ h
    · intro h
      obtain ⟨a, ⟨u, hu, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 h
      exact ⟨p u, hproj _ u hu.1, by rw [hcomm, map_add, hlow b hb.2, add_zero]⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

/-! ### Shifts and invariance -/

/-- One class in bidegree `(2, 5)` leaves the bidegrees `(5, 2)` and `(2, 7)` empty. -/
theorem point_graded_empty :
    Subsingleton (associatedGradedHomology (FilteredComplex.point 2 5) 5 2) ∧
      Subsingleton (associatedGradedHomology (FilteredComplex.point 2 5) 2 7) := by
  constructor <;> refine Submodule.Quotient.subsingleton_iff.2
    (Submodule.comap_subtype_eq_top.2 fun v hv => ?_) <;>
    rw [mem_gradedPieceCycles] at hv
  · rw [FilteredComplex.eq_zero_of_mem_point_grading hv.1.1 (by omega)]
    exact zero_mem _
  · refine Submodule.mem_sup_right ⟨hv.1.1, (Finsupp.mem_supported _ _).2 fun _ _ => ?_⟩
    change (5 : ℤ) ≤ 7 - 1
    omega

/-- A shift adds to the gradings and keeps the differential. -/
theorem shift_values :
    (shift (FilteredComplex.point 0 0) 2 5).maslov () = 2 ∧
      (shift (FilteredComplex.point 0 0) 2 5).level () = 5 ∧
      ∀ (C : FilteredComplex) (m a : ℤ), (shift C m a).d = C.d :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Shifts compose by adding. -/
theorem shift_shift (C : FilteredComplex) (m a m' a' : ℤ) :
    (shift (shift C m a) m' a').Equivalent (shift C (m + m') (a + a')) :=
  FilteredComplex.Equivalent.of_generatorEquiv (Equiv.refl _) (fun _ => (add_assoc _ _ _).symm)
    (fun _ => (add_assoc _ _ _).symm) fun _ => Finsupp.mapDomain_id

/-- The graded pieces of a shift are those of the complex, moved. -/
theorem shift_grading (C : FilteredComplex) (m a e s : ℤ) :
    (shift C m a).grading (e + m) = C.grading e ∧
      (shift C m a).filtration (s + a) = C.filtration s :=
  ⟨congrArg (Finsupp.supported (ZMod 2) (ZMod 2))
      (Set.ext fun x => (add_left_inj m : C.maslov x + m = e + m ↔ _)),
    congrArg (Finsupp.supported (ZMod 2) (ZMod 2))
      (Set.ext fun x => (add_le_add_iff_right a : C.level x + a ≤ s + a ↔ _))⟩

/-- A shift moves the homology by the shift of the Maslov grading. -/
theorem shift_degree (C : FilteredComplex) (m a e : ℤ) :
    Nonempty (degreeHomology (shift C m a) (e + m) ≃ₗ[ZMod 2] degreeHomology C e) := by
  have h : degreeHomology (shift C m a) (e + m) = degreeHomology C e := by
    change ModuleCat.of (ZMod 2) (Submodule.subquotient
      ((shift C m a).grading (e + m) ⊓ LinearMap.ker C.d)
      (((shift C m a).grading (e + m + 1)).map C.d)) = _
    rw [(shift_grading C m a e e).1, add_right_comm, (shift_grading C m a (e + 1) e).1]
    rfl
  rw [h]
  exact ⟨LinearEquiv.refl _ _⟩

/-- A shift moves the associated graded homology by both shifts. -/
theorem shift_graded (C : FilteredComplex) (m a e s : ℤ) :
    Nonempty (associatedGradedHomology (shift C m a) (e + m) (s + a) ≃ₗ[ZMod 2]
      associatedGradedHomology C e s) := by
  have h : associatedGradedHomology (shift C m a) (e + m) (s + a) =
      associatedGradedHomology C e s := by
    change ModuleCat.of (ZMod 2) (Submodule.subquotient
      ((shift C m a).grading (e + m) ⊓ (shift C m a).filtration (s + a) ⊓
        ((shift C m a).filtration (s + a - 1)).comap C.d)
      (((shift C m a).grading (e + m + 1) ⊓ (shift C m a).filtration (s + a)).map C.d ⊔
        (shift C m a).grading (e + m) ⊓ (shift C m a).filtration (s + a - 1))) = _
    rw [add_right_comm e m 1, add_sub_right_comm, (shift_grading C m a e s).1,
      (shift_grading C m a (e + 1) s).1, (shift_grading C m a e s).2,
      (shift_grading C m a e (s - 1)).2]
    rfl
  rw [h]
  exact ⟨LinearEquiv.refl _ _⟩

/-- Filtered homotopy equivalent complexes have isomorphic associated graded homology. -/
theorem graded_equiv_of_equivalent {C C' : FilteredComplex} (h : C.Equivalent C') (e s : ℤ) :
    Nonempty (associatedGradedHomology C e s ≃ₗ[ZMod 2] associatedGradedHomology C' e s) := by
  obtain ⟨-, -, f, g, k, k', f1, g1, u1, u1', f2, g2, u2, u2', fd, gd, r, r'⟩ := h
  have hd : ∀ (D : FilteredComplex) (j : ℤ), ∀ v ∈ D.grading j, D.d v ∈ D.grading (j - 1) :=
    fun D j v hv => FilteredComplex.mem_grading_of_forall D D (a := -1) D.d
      (fun x y hy => by rw [D.maslov_of_mem_support x y hy]; ring) j v hv
  refine nonempty_gradedPieceHomology_equiv (hd C) (hd C') f g (-k) (-k') fd gd f1 g1 f2 g2
    (fun j v hv => neg_mem (u1 j v hv)) (fun j v hv => neg_mem (u2 j v hv))
    (fun j v hv => neg_mem (u1' j v hv)) (fun j v hv => neg_mem (u2' j v hv)) ?_ ?_ e s
  · refine LinearMap.ext fun v => ?_
    have hv := LinearMap.congr_fun r v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg] at hv ⊢
    rw [sub_neg_eq_add, sub_neg_eq_add, add_assoc, hv, add_sub_cancel]
  · refine LinearMap.ext fun v => ?_
    have hv := LinearMap.congr_fun r' v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg] at hv ⊢
    rw [sub_neg_eq_add, sub_neg_eq_add, add_assoc, hv, add_sub_cancel]

/-- A shift of either grading is seen: one class moved is not equivalent to the class. -/
theorem shift_not_equivalent :
    ¬ (shift (vPower 0) 1 0).Equivalent (vPower 0) ∧
      ¬ (shift (vPower 0) 0 1).Equivalent (vPower 0) := by
  constructor <;> intro h <;> obtain ⟨u⟩ := graded_equiv_of_equivalent h 0 0 <;>
    have hu := u.finrank_eq <;>
    rw [vPower_zero_one_values.1, finrank_graded_of_strict _ (strict_of_d_eq_zero _ rfl)] at hu
  · change Nat.card {x : Fin 0 → Bool // -(lowCount x : ℤ) + 1 = 0 ∧ -(lowCount x : ℤ) + 0 = 0}
      = 1 at hu
    rw [Nat.card_eq_fintype_card] at hu
    revert hu
    decide
  · change Nat.card {x : Fin 0 → Bool // -(lowCount x : ℤ) + 0 = 0 ∧ -(lowCount x : ℤ) + 1 = 0}
      = 1 at hu
    rw [Nat.card_eq_fintype_card] at hu
    revert hu
    decide

end FloerAnalysis.TensorVTest
