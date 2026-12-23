import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Canon.Lemmas.DerivedGeometry.SupportConditions.ExteriorKernel
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Koszul dual of a graded module over a polynomial algebra

Let `N` be a module over `C[x₁, …, xₙ]` with a grading in which every variable has degree `-2`.
Families of elements of `N` indexed by subsets `s`, an element of degree `m` at `s` having degree
`m - |s|`, form a dg module over the exterior algebra on `C^n` in degree one: the differential is
`∑ xᵢ cᵢ` and a vector `v` acts by the contraction `∑ vᵢ cᵢ`. The wedge with the `j`-th generator
lies over the contraction by the `j`-th coordinate, and its commutator with the differential is
multiplication by `xⱼ`.

## Main definitions and results

* `DerivedGeometry.SupportConditions.PolyGrading`: such gradings.
* `DerivedGeometry.SupportConditions.PolyGrading.koszulDual`: the dg module.
* `DerivedGeometry.SupportConditions.PolyGrading.familyWedge_commutator`: the variables as
  operators of degree `-2`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions

variable {C : Type u} [CommRing C] {n : ℕ} {N : Type u} [AddCommGroup N] [Module C N]
  [Module (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N]

variable (C n N) in
/-- A grading of a module over a polynomial algebra in which the variables have degree `-2`. -/
structure PolyGrading where
  /-- The pieces. -/
  piece : ℤ → Submodule C N
  isInternal : DirectSum.IsInternal piece
  X_smul_mem : ∀ (i : Fin n) {m : ℤ} {v : N},
    v ∈ piece m → (MvPolynomial.X i : MvPolynomial (Fin n) C) • v ∈ piece (m - 2)

namespace PolyGrading

variable (G : PolyGrading C n N)

/-- Families with the element at `s` in degree `d + |s|`. -/
def familyPiece (d : ℤ) : Submodule C (Finset (Fin n) → N) where
  carrier := {η | ∀ s, η s ∈ G.piece (d + s.card)}
  add_mem' hη hη' s := add_mem (hη s) (hη' s)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hη s := Submodule.smul_mem _ c (hη s)

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
theorem mem_familyPiece {d : ℤ} {η : Finset (Fin n) → N} :
    η ∈ G.familyPiece d ↔ ∀ s, η s ∈ G.piece (d + s.card) :=
  Iff.rfl

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- The families are the sum of their pieces. -/
theorem isInternal_familyPiece : DirectSum.IsInternal G.familyPiece := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun η hd hne => funext fun s => ?_) ?_
  · have h := iSupIndep_def.1 G.isInternal.submodule_iSupIndep (d + s.card)
    refine Submodule.disjoint_def.1 h _ (hd s) ?_
    refine Submodule.iSup_induction _ (motive := fun η : Finset (Fin n) → N =>
      η s ∈ ⨆ m ≠ d + s.card, G.piece m) hne (fun e η he => ?_) (zero_mem _)
      fun a b ha hb => add_mem ha hb
    rcases eq_or_ne e d with rfl | hed
    · simp only [ne_eq, not_true_eq_false, iSup_false] at he
      simp only [(Submodule.mem_bot C).1 he, Pi.zero_apply, zero_mem]
    · rw [iSup_pos hed] at he
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (by omega) (he s))
  · refine eq_top_iff.2 fun η _ => ?_
    rw [show η = ∑ s, Pi.single s (η s) from (Finset.univ_sum_single η).symm]
    refine sum_mem fun s _ => ?_
    have hs : η s ∈ ⨆ m, G.piece m := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v =>
      (Pi.single s v : Finset (Fin n) → N) ∈ ⨆ d, G.familyPiece d) hs (fun m v hv => ?_)
      (by simp) fun a b ha hb => by rw [Pi.single_add]; exact add_mem ha hb
    refine Submodule.mem_iSup_of_mem (m - s.card) fun t => ?_
    rcases eq_or_ne t s with rfl | hts
    · simpa using hv
    · simp [Pi.single_eq_of_ne hts]

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- A sign keeps a piece. -/
theorem koszulSign_smul_mem (i : Fin n) (s : Finset (Fin n)) {m : ℤ} {v : N}
    (hv : v ∈ G.piece m) : koszulSign (MvPolynomial (Fin n) C) i s • v ∈ G.piece m := by
  rw [koszulSign]
  rcases neg_one_pow_eq_or (MvPolynomial (Fin n) C) (s.filter (· < i)).card with h | h
  · rwa [h, one_smul]
  · rw [h, neg_smul, one_smul]
    exact neg_mem hv

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- A contraction raises the degree by one. -/
theorem familyContract_mem (i : Fin n) {d : ℤ} {η : Finset (Fin n) → N}
    (hη : η ∈ G.familyPiece d) :
    familyContract (MvPolynomial (Fin n) C) N i η ∈ G.familyPiece (d + 1) := fun s => by
  rw [familyContract_apply]
  split_ifs with hi
  · exact zero_mem _
  · refine G.koszulSign_smul_mem i s ?_
    have h := hη (insert i s)
    rwa [Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc, add_right_comm] at h

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- A wedge lowers the degree by one. -/
theorem familyWedge_mem (i : Fin n) {d : ℤ} {η : Finset (Fin n) → N}
    (hη : η ∈ G.familyPiece d) :
    familyWedge (MvPolynomial (Fin n) C) N i η ∈ G.familyPiece (d - 1) := fun s => by
  rw [familyWedge_apply]
  split_ifs with hi
  · refine G.koszulSign_smul_mem i s ?_
    have h := hη (s.erase i)
    have hc := Finset.card_erase_add_one hi
    rwa [show d + ((s.erase i).card : ℤ) = d - 1 + s.card by rw [← hc, Nat.cast_succ]; ring] at h
  · exact zero_mem _

variable (C n N) in
/-- The differential `∑ xᵢ cᵢ`, over the base. -/
noncomputable def differential : Module.End C (Finset (Fin n) → N) :=
  ((koszulFamily (MvPolynomial (Fin n) C) n N).d MvPolynomial.X n).restrictScalars C

theorem differential_apply (η : Finset (Fin n) → N) :
    differential C n N η = ∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) C) •
      familyContract (MvPolynomial (Fin n) C) N i η := by
  rw [differential, LinearMap.restrictScalars_apply, KoszulOperators.d_apply]
  simp only [Fin.is_lt, Finset.filter_true]
  rfl

/-- The differential lowers the degree by one. -/
theorem differential_mem {d : ℤ} {η : Finset (Fin n) → N} (hη : η ∈ G.familyPiece d) :
    differential C n N η ∈ G.familyPiece (d - 1) := by
  rw [differential_apply]
  refine sum_mem fun i _ s => ?_
  have h := G.X_smul_mem i (G.familyContract_mem i hη s)
  rwa [show d + 1 + (s.card : ℤ) - 2 = d - 1 + s.card by ring] at h

variable (C n N) in
/-- The action of a vector: the contraction by it. -/
noncomputable def vectorAction : (Fin n → C) →ₗ[C] Module.End C (Finset (Fin n) → N) :=
  ∑ i, (LinearMap.proj i : (Fin n → C) →ₗ[C] C).smulRight
    ((familyContract (MvPolynomial (Fin n) C) N i).restrictScalars C)

theorem vectorAction_apply (v : Fin n → C) (η : Finset (Fin n) → N) :
    vectorAction C n N v η =
      ∑ i, v i • familyContract (MvPolynomial (Fin n) C) N i η := by
  simp [vectorAction]

/-- A combination of contractions has square zero. -/
theorem sum_contract_sq (v : Fin n → C) (t : Finset (Fin n)) (η : Finset (Fin n) → N) :
    let c := familyContract (MvPolynomial (Fin n) C) N
    ∑ i ∈ t, v i • c i (∑ j ∈ t, v j • c j η) = 0 := by
  intro c
  have hs : ∀ (i : Fin n) (a : C) (u : Finset (Fin n) → N), c i (a • u) = a • c i u :=
    fun i a u => LinearMap.map_smul_of_tower (c i) a u
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hac : ∀ j, c a (c j η) + c j (c a η) = 0 := fun j =>
      (koszulFamily (MvPolynomial (Fin n) C) n N).c_c a j η
    have hsq : c a (c a η) = 0 := (koszulFamily (MvPolynomial (Fin n) C) n N).c_self a η
    have hcross : c a (∑ j ∈ t, v j • c j η) + ∑ i ∈ t, v i • c i (c a η) = 0 := by
      simp only [map_sum, hs, ← Finset.sum_add_distrib, ← smul_add, hac, smul_zero,
        Finset.sum_const_zero]
    have h₂ : ∑ i ∈ t, v i • c i (v a • c a η) = v a • ∑ i ∈ t, v i • c i (c a η) := by
      simp only [hs, Finset.smul_sum, smul_comm (v a)]
    simp only [Finset.sum_insert ha, map_add, smul_add, Finset.sum_add_distrib, ih, add_zero,
      hs a, hsq, smul_zero, zero_add, h₂]
    rw [← smul_add, hcross, smul_zero]

/-- The operators of the Koszul dual. -/
noncomputable def exteriorAction : ExteriorAction C (Fin n → C) (Finset (Fin n) → N) where
  deg d := (G.familyPiece d).toAddSubgroup
  isInternal := G.isInternal_familyPiece
  smul_mem c _ hx := Submodule.smul_mem _ c hx
  γ := vectorAction C n N
  γ_sq v := LinearMap.ext fun η => by
    rw [Module.End.mul_apply, LinearMap.zero_apply, vectorAction_apply, vectorAction_apply]
    exact sum_contract_sq v Finset.univ η
  γ_mem v x hx := by
    change vectorAction C n N v x ∈ G.familyPiece _
    rw [vectorAction_apply]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (G.familyContract_mem i hx)
  d := differential C n N
  d_mem hx := G.differential_mem hx
  d_d := KoszulOperators.d_d _ MvPolynomial.X n
  d_γ v η := by
    rw [vectorAction_apply, vectorAction_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.map_smul, ← smul_add]
    refine smul_eq_zero_of_right _ ?_
    have h := (koszulFamily (MvPolynomial (Fin n) C) n N).c_d MvPolynomial.X n i η
    exact (add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 h)

/-- The Koszul dual: a dg module over the exterior algebra. -/
noncomputable abbrev koszulDual (k : Type u) [CommRing k] [Algebra k C] :
    DGModule (exteriorDG k C (Fin n → C)).obj :=
  G.exteriorAction.toDGModule k

/-- A wedge lies over the contraction by a coordinate. -/
theorem familyWedge_vectorAction (j : Fin n) (v : Fin n → C) (η : Finset (Fin n) → N) :
    familyWedge (MvPolynomial (Fin n) C) N j (vectorAction C n N v η) +
        vectorAction C n N v (familyWedge (MvPolynomial (Fin n) C) N j η) = v j • η := by
  rw [vectorAction_apply, vectorAction_apply, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
  · have h := (koszulFamily (MvPolynomial (Fin n) C) n N).c_w j j η
    rw [if_pos rfl, one_smul, add_comm] at h
    rw [LinearMap.map_smul_of_tower, ← smul_add]
    exact congrArg (v j • ·) h
  · have h := (koszulFamily (MvPolynomial (Fin n) C) n N).c_w i j η
    rw [if_neg hij, add_comm] at h
    rw [LinearMap.map_smul_of_tower, ← smul_add]
    exact smul_eq_zero_of_right _ h

/-- The commutator of the differential with a wedge is multiplication by the variable. -/
theorem familyWedge_commutator (j : Fin n) (η : Finset (Fin n) → N) :
    differential C n N (familyWedge (MvPolynomial (Fin n) C) N j η) +
        familyWedge (MvPolynomial (Fin n) C) N j (differential C n N η) =
      (MvPolynomial.X j : MvPolynomial (Fin n) C) • η :=
  ((koszulFamily (MvPolynomial (Fin n) C) n N).d_w_of_lt MvPolynomial.X j.isLt η).trans
    (by rw [mul_one])

section Map

variable {N' : Type u} [AddCommGroup N'] [Module C N'] [Module (MvPolynomial (Fin n) C) N']
  [IsScalarTower C (MvPolynomial (Fin n) C) N'] {G' : PolyGrading C n N'}
  (φ : N →ₗ[MvPolynomial (Fin n) C] N')

/-- A map of graded modules commutes with the differential and with the action. -/
theorem compLeft_differential_vectorAction (η : Finset (Fin n) → N) (v : Fin n → C) :
    φ.compLeft (Finset (Fin n)) (differential C n N η) =
        differential C n N' (φ.compLeft (Finset (Fin n)) η) ∧
      φ.compLeft (Finset (Fin n)) (vectorAction C n N v η) =
        vectorAction C n N' v (φ.compLeft (Finset (Fin n)) η) := by
  have hc : ∀ i, φ.compLeft (Finset (Fin n)) (familyContract (MvPolynomial (Fin n) C) N i η) =
      familyContract (MvPolynomial (Fin n) C) N' i (φ.compLeft (Finset (Fin n)) η) := fun i => by
    funext s
    simp only [LinearMap.compLeft_apply, Function.comp_apply, familyContract_apply]
    split_ifs
    · exact map_zero φ
    · exact map_smul φ _ _
  constructor
  · simp only [differential_apply, map_sum, map_smul, hc]
  · simp only [vectorAction_apply, map_sum, LinearMap.map_smul_of_tower, hc]

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N'] in
/-- A map of graded modules keeps the degrees. -/
theorem compLeft_mem (h : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) {d : ℤ}
    {η : Finset (Fin n) → N} (hη : η ∈ G.familyPiece d) :
    φ.compLeft (Finset (Fin n)) η ∈ G'.familyPiece d :=
  fun s => h _ _ (hη s)

end Map

end PolyGrading

end DerivedGeometry.SupportConditions
