import Canon.Lemmas.DerivedGeometry.ClassifyingStack.DualComplex
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.DualZigzag

/-!
# The pairing of a finite complex of comodules with its dual

A bilinear map of complexes of matrix data is determined by its values on coordinate vectors, and
so is its coaction.  Over a Hopf algebra the pairing of coordinates is the evaluation of the
complex of the dual data on the complex.

## Main results

* `DerivedGeometry.coact_pair_coord`: the coaction on values at coordinate vectors.
* `DerivedGeometry.ComoduleComplex.IsMatrixData.evaluation`: the evaluation.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry.Koszul
  DerivedGeometry.ComoduleComplex DerivedGeometry.ComoduleTuple

open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H]

section Coordinates

variable [Bialgebra k H] {d d' : ℕ} {e : Fin d → ℤ} {c : Fin d → Fin d → H}
  {D : Matrix (Fin d) (Fin d) k} {e' : Fin d' → ℤ} {c' : Fin d' → Fin d' → H}
  {D' : Matrix (Fin d') (Fin d') k} (h : IsMatrixData e c D) (h' : IsMatrixData e' c' D')

/-- The coordinates of an element of the complex of matrix data. -/
def coordsOf (v : (ofMatrixData h).toComod.carrier) : Fin d → k :=
  v

/-- A coordinate vector, as a homogeneous element. -/
def coordVec (i : Fin d) : (ofMatrixData h).toDGModule.Homog :=
  ⟨e i, (Pi.single i 1 : Fin d → k), single_mem_familyDegree e i⟩

theorem coordsOf_eq_zero {x : (ofMatrixData h).toDGModule.Homog} {i : Fin d}
    (hi : e i ≠ x.degree) : coordsOf h x.val i = 0 :=
  mem_familyDegree.1 x.mem i hi

/-- A homogeneous element is the sum of its coordinates, member by member in its degree. -/
theorem sum_coordsOf (x : (ofMatrixData h).toDGModule.Homog) :
    x.val = ∑ i, (coordsOf h x.val i • (Pi.single i 1 : Fin d → k) : Fin d → k) :=
  (pi_eq_sum_univ' (coordsOf h x.val))

theorem coordsOf_smul_single_mem (x : (ofMatrixData h).toDGModule.Homog) (i : Fin d) :
    (coordsOf h x.val i • (Pi.single i 1 : Fin d → k)) ∈ familyDegree k e x.degree := by
  by_cases hi : e i = x.degree
  · exact (familyDegree k e _).smul_mem _ (hi ▸ single_mem_familyDegree e i)
  · rw [coordsOf_eq_zero h hi, zero_smul]
    exact zero_mem _

/-- The expansion of the coaction in coordinates. -/
def coordExpansion (x : (ofMatrixData h).toDGModule.Homog) :
    Expansion (ofMatrixData h) x.degree :=
  ⟨d, fun i => (if hi : e i = x.degree then
      ⟨(Pi.single i 1 : Fin d → k), hi ▸ single_mem_familyDegree e i⟩ else 0,
    ∑ j, coordsOf h x.val j • c i j)⟩

theorem coordExpansion_expands (x : (ofMatrixData h).toDGModule.Homog) :
    (coordExpansion h x).Expands x.val := by
  rw [Expansion.Expands, Expansion.toTensor, map_sum]
  change FDComod.matrixCoact c (coordsOf h x.val) = _
  conv_lhs => rw [← (Pi.basisFun k (Fin d)).sum_repr (coordsOf h x.val)]
  simp only [map_sum, map_smul, Pi.basisFun_apply, FDComod.matrixCoact_single, Finset.smul_sum,
    Pi.basisFun_repr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.rTensor_tmul]
  change _ = (dite _ _ _ : (ofMatrixData h).deg x.degree).1 ⊗ₜ[k] ∑ j, coordsOf h x.val j • c i j
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hi
  · rw [TensorProduct.tmul_smul]
    rfl
  · by_cases hj : coordsOf h x.val j = 0
    · simp [hj]
      rfl
    · have hcij : c i j = 0 := by_contra fun hcij =>
        hi ((h.coeff_degree i j hcij).trans (by_contra fun hej => hj (coordsOf_eq_zero h hej)))
      simp [hcij]
      rfl

variable {h h'} {Q M₀ : ComoduleComplex k H} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {S : Finset (Fin 2)}

/-- A bilinear map expands along the coordinates of its first input. -/
theorem toFun_pair_left
    (f : MultilinearMap φ (fun a => (![ofMatrixData h, Q] a).toDGModule) S
      (M₀ : ComoduleComplex k H).toDGModule) (hS : (0 : Fin 2) ∈ S)
    (x : (ofMatrixData h).toDGModule.Homog) (z : Q.toDGModule.Homog) :
    f.toFun (pairElems (ofMatrixData h) Q x z) =
      ∑ i, coordsOf h x.val i • f.toFun (pairElems (ofMatrixData h) Q (coordVec h i) z) := by
  let y := pairElems (ofMatrixData h) Q x z
  refine Eq.trans (f.congr' fun a _ => ?_) ((f.map_sum hS y Finset.univ
    (fun i => (coordsOf h x.val i • (Pi.single i 1 : Fin d → k) : Fin d → k))
    (coordsOf_smul_single_mem h x)).trans (Finset.sum_congr rfl fun i _ => ?_))
  · change Fin 2 at a
    match a with
    | 0 =>
      refine Eq.trans ?_ (slot_self ![ofMatrixData h, Q] y (0 : Fin 2) _).symm
      exact DGModule.Homog.ext rfl (sum_coordsOf h x)
    | 1 => exact (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y).symm
  by_cases hi : e i = x.degree
  · refine (map_smul_slot (M := ![ofMatrixData h, Q]) f hS y (coordsOf h x.val i)
      ⟨(Pi.single i 1 : Fin d → k), hi ▸ single_mem_familyDegree e i⟩).trans
        (congrArg (coordsOf h x.val i • ·) (f.congr' fun a _ => ?_))
    change Fin 2 at a
    match a with
    | 0 =>
      refine (slot_self ![ofMatrixData h, Q] y (0 : Fin 2) _).trans ?_
      exact DGModule.Homog.ext hi.symm rfl
    | 1 => exact Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y
  · have h0 := coordsOf_eq_zero h hi
    refine (f.congr' fun a _ => ?_).trans ((map_smul_slot (M := ![ofMatrixData h, Q]) f hS y
      (0 : k) (n := x.degree) ⟨0, zero_mem _⟩).trans ((zero_smul k _).trans (by rw [h0, zero_smul])))
    change Fin 2 at a
    match a with
    | 0 =>
      refine (slot_self ![ofMatrixData h, Q] y (0 : Fin 2) _).trans
        (Eq.trans ?_ (slot_self ![ofMatrixData h, Q] y (0 : Fin 2) _).symm)
      exact DGModule.Homog.ext rfl ((congrArg (fun r : k => r • (Pi.single i 1 : Fin d → k))
        h0).trans ((zero_smul k _).trans (zero_smul k _).symm))
    | 1 =>
      exact (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y).trans
        (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y).symm

/-- A bilinear map expands along the coordinates of its second input. -/
theorem toFun_pair_right
    (f : MultilinearMap φ (fun a => (![Q, ofMatrixData h'] a).toDGModule) S
      (M₀ : ComoduleComplex k H).toDGModule) (hS : (1 : Fin 2) ∈ S)
    (z : Q.toDGModule.Homog) (x : (ofMatrixData h').toDGModule.Homog) :
    f.toFun (pairElems Q (ofMatrixData h') z x) =
      ∑ i, coordsOf h' x.val i • f.toFun (pairElems Q (ofMatrixData h') z (coordVec h' i)) := by
  let y := pairElems Q (ofMatrixData h') z x
  refine Eq.trans (f.congr' fun a _ => ?_) ((f.map_sum hS y Finset.univ
    (fun i => (coordsOf h' x.val i • (Pi.single i 1 : Fin d' → k) : Fin d' → k))
    (coordsOf_smul_single_mem h' x)).trans (Finset.sum_congr rfl fun i _ => ?_))
  · change Fin 2 at a
    match a with
    | 0 => exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y).symm
    | 1 =>
      refine Eq.trans ?_ (slot_self ![Q, ofMatrixData h'] y (1 : Fin 2) _).symm
      exact DGModule.Homog.ext rfl (sum_coordsOf h' x)
  by_cases hi : e' i = x.degree
  · refine (map_smul_slot (M := ![Q, ofMatrixData h']) f hS y (coordsOf h' x.val i)
      ⟨(Pi.single i 1 : Fin d' → k), hi ▸ single_mem_familyDegree e' i⟩).trans
        (congrArg (coordsOf h' x.val i • ·) (f.congr' fun a _ => ?_))
    change Fin 2 at a
    match a with
    | 0 => exact Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y
    | 1 =>
      refine (slot_self ![Q, ofMatrixData h'] y (1 : Fin 2) _).trans ?_
      exact DGModule.Homog.ext hi.symm rfl
  · have h0 := coordsOf_eq_zero h' hi
    refine (f.congr' fun a _ => ?_).trans ((map_smul_slot (M := ![Q, ofMatrixData h']) f hS y
      (0 : k) (n := x.degree) ⟨0, zero_mem _⟩).trans ((zero_smul k _).trans (by rw [h0, zero_smul])))
    change Fin 2 at a
    match a with
    | 0 =>
      exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y).trans
        (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y).symm
    | 1 =>
      refine (slot_self ![Q, ofMatrixData h'] y (1 : Fin 2) _).trans
        (Eq.trans ?_ (slot_self ![Q, ofMatrixData h'] y (1 : Fin 2) _).symm)
      exact DGModule.Homog.ext rfl ((congrArg (fun r : k => r • (Pi.single i 1 : Fin d' → k))
        h0).trans ((zero_smul k _).trans (zero_smul k _).symm))

/-- The value on the coactions of two inputs, in coordinates. -/
theorem valueOnExpansions_coord
    (f : MultilinearMap φ (fun a => (![ofMatrixData h, ofMatrixData h'] a).toDGModule) S
      (M₀ : ComoduleComplex k H).toDGModule) (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∈ S)
    (x : ∀ a, (![ofMatrixData h, ofMatrixData h'] a).toDGModule.Homog)
    (E : ∀ a : {a // a ∈ S}, Expansion (![ofMatrixData h, ofMatrixData h'] a.1) (x a.1).degree)
    (hE : ∀ a, (E a).Expands (x a.1).val) :
    valueOnExpansions f x E =
      ∑ p, ∑ q, f.toFun (pairElems _ _ (coordVec h p) (coordVec h' q)) ⊗ₜ[k]
        ((∑ j, coordsOf h (x (0 : Fin 2)).val j • c p j) *
          ∑ j, coordsOf h' (x (1 : Fin 2)).val j • c' q j) := by
  let F : ∀ a : Fin 2, Expansion (![ofMatrixData h, ofMatrixData h'] a) (x a).degree :=
    Fin.cons (α := fun a : Fin 2 => Expansion (![ofMatrixData h, ofMatrixData h'] a) (x a).degree)
      (coordExpansion h (x (0 : Fin 2)))
      (Fin.cons (α := fun a : Fin 1 =>
          Expansion (![ofMatrixData h, ofMatrixData h'] a.succ) (x a.succ).degree)
        (coordExpansion h' (x (1 : Fin 2))) finZeroElim)
  have hF : ∀ a : Fin 2, (F a).Expands (x a).val := by
    intro a
    match a with
    | 0 => exact coordExpansion_expands h _
    | 1 => exact coordExpansion_expands h' _
  rw [valueOnExpansions_congr f x E (fun a => F a.1) fun a =>
    (ComoduleComplex.injective_rTensor_subtype _ _) ((hE a).symm.trans (hF a.1))]
  let Φ : (∀ a : {a // a ∈ S}, Fin (F a.1).1) ≃ Fin d × Fin d' :=
    { toFun := fun g => (g ⟨0, h0⟩, g ⟨1, h1⟩)
      invFun := fun g a => match a with
        | ⟨0, _⟩ => g.1
        | ⟨1, _⟩ => g.2
      left_inv := fun g => funext fun a => match a with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      right_inv := fun g => rfl }
  rw [valueOnExpansions, Fintype.sum_equiv Φ _
    (fun g => f.toFun (pairElems _ _ (coordVec h g.1) (coordVec h' g.2)) ⊗ₜ[k]
      ((∑ j, coordsOf h (x (0 : Fin 2)).val j • c g.1 j) *
        ∑ j, coordsOf h' (x (1 : Fin 2)).val j • c' g.2 j)) fun g => ?_,
    Fintype.sum_prod_type]
  let p : Fin d := g ⟨0, h0⟩
  let q : Fin d' := g ⟨1, h1⟩
  have hprod : ∏ a, ((F a.1).2 (g a)).2 = (∑ j, coordsOf h (x (0 : Fin 2)).val j • c p j) *
      ∑ j, coordsOf h' (x (1 : Fin 2)).val j • c' q j := by
    rw [Fintype.prod_eq_mul (⟨0, h0⟩ : {a // a ∈ S}) ⟨1, h1⟩
      (fun he => absurd (congrArg Subtype.val he) (show (0 : Fin 2) ≠ 1 by decide))]
    · rfl
    · rintro ⟨a, ha⟩ ⟨ha0, ha1⟩
      match a with
      | 0 => exact absurd rfl ha0
      | 1 => exact absurd rfl ha1
  rw [hprod]
  change _ = f.toFun (pairElems _ _ (coordVec h p) (coordVec h' q)) ⊗ₜ[k]
    ((∑ j, coordsOf h (x (0 : Fin 2)).val j • c p j) *
      ∑ j, coordsOf h' (x (1 : Fin 2)).val j • c' q j)
  by_cases hp : e p = (x (0 : Fin 2)).degree
  · by_cases hq : e' q = (x (1 : Fin 2)).degree
    · refine congrArg (· ⊗ₜ[k] _) (f.congr' fun a ha => ?_)
      rw [replaceAt_of_mem _ _ ha]
      match a with
      | 0 =>
        refine DGModule.Homog.ext hp.symm ?_
        change (dite _ _ _ : (ofMatrixData h).deg (x (0 : Fin 2)).degree).1 = _
        rw [dif_pos hp]
        rfl
      | 1 =>
        refine DGModule.Homog.ext hq.symm ?_
        change (dite _ _ _ : (ofMatrixData h').deg (x (1 : Fin 2)).degree).1 = _
        rw [dif_pos hq]
        rfl
    · have hz : ∑ j, coordsOf h' (x (1 : Fin 2)).val j • c' q j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          by_cases hj : coordsOf h' (x (1 : Fin 2)).val j = 0
          · rw [hj, zero_smul]
          · have : c' q j = 0 := by_contra fun hc => hq ((h'.coeff_degree q j hc).trans
              (by_contra fun hej => hj (coordsOf_eq_zero h' hej)))
            rw [this, smul_zero]
      rw [hz, mul_zero]
      exact (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm
  · have hz : ∑ j, coordsOf h (x (0 : Fin 2)).val j • c p j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        by_cases hj : coordsOf h (x (0 : Fin 2)).val j = 0
        · rw [hj, zero_smul]
        · have : c p j = 0 := by_contra fun hc => hp ((h.coeff_degree p j hc).trans
            (by_contra fun hej => hj (coordsOf_eq_zero h hej)))
          rw [this, smul_zero]
    rw [hz, zero_mul]
    exact (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm

/-- The coaction on the value at two coordinate vectors. -/
theorem coact_pair_coord
    (f : MultilinearMap φ (fun a => (![ofMatrixData h, ofMatrixData h'] a).toDGModule) S
      (M₀ : ComoduleComplex k H).toDGModule) (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∈ S)
    (hf : IsEquivariant f) (i : Fin d) (l : Fin d') :
    M₀.toComod.coact (f.toFun (pairElems _ _ (coordVec h i) (coordVec h' l))) =
      ∑ p, ∑ q, f.toFun (pairElems _ _ (coordVec h p) (coordVec h' q)) ⊗ₜ[k] (c p i * c' q l) := by
  choose E hE using fun a : {a // a ∈ S} =>
    exists_expands (![ofMatrixData h, ofMatrixData h'] a.1)
      (pairElems _ _ (coordVec h i) (coordVec h' l) a.1).mem
  rw [hf _ E hE, valueOnExpansions_coord f h0 h1 _ E hE]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 2
  · exact (Finset.sum_congr rfl fun j _ => by
      change coordsOf h (coordVec h i).val j • c p j = _
      rw [show coordsOf h (coordVec h i).val j = if j = i then 1 else 0 from Pi.single_apply i 1 j,
        ite_smul, one_smul, zero_smul]).trans (Finset.sum_ite_eq' Finset.univ i (c p) |>.trans
          (if_pos (Finset.mem_univ i)))
  · exact (Finset.sum_congr rfl fun j _ => by
      change coordsOf h' (coordVec h' l).val j • c' q j = _
      rw [show coordsOf h' (coordVec h' l).val j = if j = l then 1 else 0 from
        Pi.single_apply l 1 j, ite_smul, one_smul, zero_smul]).trans
          (Finset.sum_ite_eq' Finset.univ l (c' q) |>.trans (if_pos (Finset.mem_univ l)))

end Coordinates

section Units

variable [Bialgebra k H] {U : ComoduleComplex k H} (h : emptyTup ⟶ single U)

theorem diff_unitElem : U.diff (unitElem h).val = 0 := by
  refine ((h.1.maps (0 : Fin 1)).d_apply' fun a => (show Fin 0 from a).elim0).trans ?_
  exact Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0

theorem coact_unitElem : U.toComod.coact (unitElem h).val = (unitElem h).val ⊗ₜ[k] (1 : H) := by
  refine ((h.2 (0 : Fin 1)) (fun a => (show Fin 0 from a).elim0)
    (fun a => (show Fin 0 from a.1).elim0) (fun a => (show Fin 0 from a.1).elim0)).trans ?_
  rw [valueOnExpansions_congr _ _ _ (oneTerm _ fun _ => 1) fun a => (show Fin 0 from a.1).elim0,
    valueOnExpansions_oneTerm, Finset.prod_const_one]
  rfl

end Units

variable [HopfAlgebra k H] {d : ℕ} {e : Fin d → ℤ} {c : Fin d → Fin d → H}
  {D : Matrix (Fin d) (Fin d) k} {U : ComoduleComplex k H}

theorem mem_fold_two (a : Fin 2) : a ∈ fibre (FinPtd.fold.{u} 2) (0 : Fin 1) :=
  mem_fibre.2 rfl

theorem fibre_fold_two (j : Fin 1) : fibre (FinPtd.fold.{u} 2) j = {0, 1} := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  decide

namespace ComoduleComplex.IsMatrixData

variable (h : IsMatrixData e c D)

/-- The pairing of coordinates. -/
def pairing (x : ∀ a, (![ofMatrixData h.dual, ofMatrixData h] a).toDGModule.Homog) : k :=
  ∑ i, coordsOf h.dual (x (0 : Fin 2)).val i * coordsOf h (x (1 : Fin 2)).val i

theorem pairing_eq_zero {x : ∀ a, (![ofMatrixData h.dual, ofMatrixData h] a).toDGModule.Homog}
    (hx : (x (0 : Fin 2)).degree + (x (1 : Fin 2)).degree ≠ 0) : pairing h x = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases h0 : e i = (x (1 : Fin 2)).degree
    · rw [coordsOf_eq_zero h.dual (i := i) (x := x (0 : Fin 2)) (fun he => hx ?_), zero_mul]
      have he' : -e i = (x (0 : Fin 2)).degree := he
      omega
    · rw [coordsOf_eq_zero h h0, mul_zero]

theorem pairing_slot_left (x : ∀ a, (![ofMatrixData h.dual, ofMatrixData h] a).toDGModule.Homog)
    (z : (ofMatrixData h.dual).toDGModule.Homog) :
    pairing h (DGModule.slot (M := fun b => (![ofMatrixData h.dual, ofMatrixData h] b).toDGModule) x
        (0 : Fin 2) z) =
      ∑ i, coordsOf h.dual z.val i * coordsOf h (x (1 : Fin 2)).val i :=
  congr_arg₂ (fun (v : (ofMatrixData h.dual).toDGModule.Homog)
      (w : (ofMatrixData h).toDGModule.Homog) => ∑ i, coordsOf h.dual v.val i * coordsOf h w.val i)
    (slot_self ![ofMatrixData h.dual, ofMatrixData h] x (0 : Fin 2) z)
    (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ x)

theorem pairing_slot_right (x : ∀ a, (![ofMatrixData h.dual, ofMatrixData h] a).toDGModule.Homog)
    (z : (ofMatrixData h).toDGModule.Homog) :
    pairing h (DGModule.slot (M := fun b => (![ofMatrixData h.dual, ofMatrixData h] b).toDGModule) x
        (1 : Fin 2) z) =
      ∑ i, coordsOf h.dual (x (0 : Fin 2)).val i * coordsOf h z.val i :=
  congr_arg₂ (fun (v : (ofMatrixData h.dual).toDGModule.Homog)
      (w : (ofMatrixData h).toDGModule.Homog) => ∑ i, coordsOf h.dual v.val i * coordsOf h w.val i)
    (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ x)
    (slot_self ![ofMatrixData h.dual, ofMatrixData h] x (1 : Fin 2) z)

omit h in
/-- Pairing with the dual differential cancels, with the sign, pairing with the differential. -/
theorem pairing_boundary (v w : Fin d → k) (n : ℤ) (hv : ∀ i, -e i ≠ n → v i = 0) :
    (∑ i, (dualDiff e D).toLin' v i * w i) +
      ((n.negOnePow : ℤ) : k) * ∑ i, v i * D.toLin' w i = 0 := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hp : -e p = n
  · have := dualDiff_add_boundary (e := e) (D := D) p q
    rw [hp] at this
    linear_combination (v p * w q) * this
  · simp [hv p hp]

include h in
/-- The dual coefficients times the coefficients, in coordinates. -/
theorem sum_antipode_mul_coords (v w : Fin d → k) :
    ∑ p, (∑ j, v j • HopfAlgebra.antipode k (c j p)) * (∑ j, w j • c p j) =
      (∑ i, v i * w i) • (1 : H) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · rw [← Finset.smul_sum, h.comatrix.sum_antipode_mul a a, if_pos rfl]
  · intro b _ hb
    rw [← Finset.smul_sum, h.comatrix.sum_antipode_mul b a, if_neg hb, smul_zero]
  · simp

/-- The evaluation, as a bilinear map at its one position. -/
def evaluationMap (u₀ : emptyTup ⟶ single U) (j : Fin 1) :
    MultilinearMap (𝟙 (groundAlgebra k).obj)
      (fun a => (![ofMatrixData h.dual, ofMatrixData h] a).toDGModule)
      (fibre (FinPtd.fold.{u} 2) j) U.toDGModule :=
  { toFun := fun x => pairing h x • (unitElem u₀).val
    mem' := fun x => by
      refine (congrArg (fun n => pairing h x • (unitElem u₀).val ∈ U.deg n)
        ((Finset.sum_congr (fibre_fold_two j) fun _ _ => rfl).trans
          (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)))).mpr ?_
      by_cases hx : (x (0 : Fin 2)).degree + (x (1 : Fin 2)).degree = 0
      · exact hx.symm ▸ (U.deg 0).smul_mem _ (unitElem u₀).mem
      · rw [pairing_eq_zero h hx, zero_smul]
        exact zero_mem _
    congr' := fun {x y} hxy => by
      rw [pairing, pairing, hxy (0 : Fin 2) (mem_fibre.2 (by rw [Subsingleton.elim j 0]; rfl)),
        hxy (1 : Fin 2) (mem_fibre.2 (by rw [Subsingleton.elim j 0]; rfl))]
    map_add' := fun {a} _ x n v w hv hw => by
      rw [← add_smul]
      refine congrArg (· • (unitElem u₀).val) ?_
      change Fin 2 at a
      match a with
      | 0 =>
        refine (pairing_slot_left h x _).trans (Eq.trans ?_ (congr_arg₂ (· + ·)
          (pairing_slot_left h x _) (pairing_slot_left h x _)).symm)
        exact (Finset.sum_congr rfl fun i _ => add_mul _ _ _).trans Finset.sum_add_distrib
      | 1 =>
        refine (pairing_slot_right h x _).trans (Eq.trans ?_ (congr_arg₂ (· + ·)
          (pairing_slot_right h x _) (pairing_slot_right h x _)).symm)
        exact (Finset.sum_congr rfl fun i _ => mul_add _ _ _).trans Finset.sum_add_distrib
    map_smul' := fun {a} _ x n r hr => by
      change _ = ((_ : ℤ).negOnePow : ℤ) • ((r : k) • (pairing h x • (unitElem u₀).val))
      by_cases hn : n = 0
      · subst hn
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, ← mul_smul]
        refine congrArg (· • (unitElem u₀).val) ?_
        change Fin 2 at a
        match a with
        | 0 =>
          refine (pairing_slot_left h x _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        | 1 =>
          refine (pairing_slot_right h x _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      · obtain rfl := eq_zero_of_mem_groundDeg k hn hr
        rw [zero_smul, smul_zero]
        refine (congrArg (· • (unitElem u₀).val) ?_).trans (zero_smul k _)
        change Fin 2 at a
        match a with
        | 0 =>
          refine (pairing_slot_left h x _).trans (Finset.sum_eq_zero fun i _ => ?_)
          exact mul_eq_zero_of_left (zero_mul _) _
        | 1 =>
          refine (pairing_slot_right h x _).trans (Finset.sum_eq_zero fun i _ => ?_)
          exact mul_eq_zero_of_right _ (zero_mul _)
    d_apply' := fun x => by
      change U.diff (pairing h x • (unitElem u₀).val) = _
      rw [map_smul, diff_unitElem, smul_zero]
      refine Eq.symm (((Finset.sum_congr (fibre_fold_two j) fun _ _ => rfl).trans
        (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans ?_)
      have hb0 : before (fibre (FinPtd.fold.{u} 2) j) (0 : Fin 2) (fun b => (x b).degree) = 0 :=
        Finset.sum_eq_zero fun b _ => if_neg (Fin.not_lt.2 (Fin.zero_le _))
      have hb1 : before (fibre (FinPtd.fold.{u} 2) j) (1 : Fin 2) (fun b => (x b).degree) =
          (x (0 : Fin 2)).degree :=
        ((Finset.sum_congr (fibre_fold_two j) fun _ _ => rfl).trans
          (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans (by simp)
      rw [hb0, hb1, Int.negOnePow_zero, Units.val_one, one_smul, ← Int.cast_smul_eq_zsmul k,
        ← mul_smul, ← add_smul]
      refine (congrArg (· • (unitElem u₀).val) ?_).trans (zero_smul k _)
      refine (congr_arg₂ (fun r t => r + _ * t) (pairing_slot_left h x _)
        (pairing_slot_right h x _)).trans ?_
      exact pairing_boundary _ _ _ fun i hi => coordsOf_eq_zero h.dual hi }

theorem isEquivariant_evaluationMap (u₀ : emptyTup ⟶ single U) (j : Fin 1) :
    IsEquivariant (evaluationMap h u₀ j) := fun x E hE => by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
  change U.toComod.coact (pairing h x • (unitElem u₀).val) = _
  rw [map_smul, coact_unitElem, valueOnExpansions_coord _ (mem_fold_two 0) (mem_fold_two 1) x
    E hE]
  have hval : ∀ p q, pairing h (pairElems _ _ (coordVec h.dual p) (coordVec h q)) =
      if p = q then 1 else 0 := fun p q => by
    change ∑ i, (Pi.single p (1 : k) : Fin d → k) i * (Pi.single q (1 : k) : Fin d → k) i = _
    simp [Pi.single_apply]
    split_ifs <;> simp_all
  change _ = ∑ p, ∑ q, (pairing h _ • (unitElem u₀).val) ⊗ₜ[k] _
  simp only [hval, ite_smul, one_smul, zero_smul, TensorProduct.ite_tmul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_smul]
  exact congrArg ((unitElem u₀).val ⊗ₜ[k] ·) (sum_antipode_mul_coords h _ _).symm

/-- The evaluation. -/
def evaluation (u₀ : emptyTup ⟶ single U) :
    pairTup (ofMatrixData h.dual) (ofMatrixData h) ⟶ single U :=
  ⟨{ algHom := 𝟙 _
     indexHom := FinPtd.fold.{u} 2
     maps := evaluationMap h u₀ }, isEquivariant_evaluationMap h u₀⟩

end ComoduleComplex.IsMatrixData

end DerivedGeometry
