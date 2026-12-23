import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Pairing

/-!
# Finite complexes of comodules have duals

Over a Hopf algebra a finite-dimensional complex of comodules and the complex of the dual matrix
data are a dual pair in the category of operators of complexes of comodules: the evaluation pairs
the coordinates and the coevaluation is the sum of the products of the coordinate vectors.

## Main results

* `DerivedGeometry.ComoduleComplex.IsMatrixData.isDualPair`: the dual pair.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry.Koszul
  DerivedGeometry.ComoduleComplex DerivedGeometry.ComoduleTuple

open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H]

namespace ComoduleTuple

variable [Bialgebra k H]

/-- Every pointed map to one point has a strongly cocartesian lift to a single complex. -/
theorem exists_isStronglyCocartesian_single (X : ComoduleTuple k H)
    (f : (toFinPtd k H).obj X ⟶ FinPtd.of.{u + 1} 1) :
    ∃ (T : ComoduleComplex k H) (c : X ⟶ single T),
      (toFinPtd k H).IsStronglyCocartesian f c := by
  obtain ⟨Y, φ, hφ⟩ := exists_isStronglyCocartesian X f
  obtain ⟨T, rfl⟩ := exists_eq_single (IsHomLift.codomain_eq (toFinPtd k H) f φ)
  exact ⟨T, φ, hφ⟩

variable {T : ComoduleComplex k H} {w : T.toComod.carrier}

/-- The map out of the empty tuple with an invariant cycle of degree zero as its value. -/
def pointHom (hw : w ∈ T.deg 0) (hd : T.diff w = 0)
    (hc : T.toComod.coact w = w ⊗ₜ[k] (1 : H)) : emptyTup ⟶ single T :=
  ⟨{ algHom := 𝟙 _
     indexHom := FinPtd.fold.{u} 0
     maps := fun j =>
      { toFun := fun _ => w
        mem' := fun x => by
          refine (congrArg (fun n => w ∈ T.deg n) ?_).mpr hw
          exact Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0
        congr' := fun _ => rfl
        map_add' := fun {a} => (show Fin 0 from a).elim0
        map_smul' := fun {a} => (show Fin 0 from a).elim0
        d_apply' := fun x => by
          exact hd.trans (Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0).symm } },
    fun j x E _ => by
      change T.toComod.coact w = _
      rw [valueOnExpansions_congr _ _ _ (oneTerm _ fun _ => 1)
        fun a => (show Fin 0 from a.1).elim0, valueOnExpansions_oneTerm, Finset.prod_const_one, hc]⟩

variable {A B : ComoduleComplex k H}

/-- The exchange of the two members of a pair. -/
theorem exists_swap (A B : ComoduleComplex k H) : ∃ s : pairTup A B ⟶ pairTup B A,
    s.1.indexHom = ofFun.{u} ![some (1 : Fin 2), some 0] ∧
      s ≫ pairProjs B A 0 = pairProjs A B 1 ∧ s ≫ pairProjs B A 1 = pairProjs A B 0 := by
  obtain ⟨s, ⟨hs, hsp⟩, -⟩ := existsUnique_comp_projHom (b := pairTup A B) ![B, A]
    (ofFun ![some (1 : Fin 2), some 0])
    (Fin.cons (projHom ![A, B] 1) (Fin.cons (projHom ![A, B] 0) finZeroElim))
    (by intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl)
  exact ⟨s, hs, hsp 0, hsp 1⟩

/-- The exchange is universal. -/
theorem isUniversalArrow_of_swap {s : pairTup A B ⟶ pairTup B A}
    (h0 : s ≫ pairProjs B A 0 = pairProjs A B 1) (h1 : s ≫ pairProjs B A 1 = pairProjs A B 0) :
    IsUniversalArrow (toFinPtd k H) s := by
  refine IsOperatorTuple.isUniversalArrow_of_components (isOperatorTuple_pairProjs B A)
    (isOperatorCategory_toFinPtd k H) rfl s fun i => ?_
  fin_cases i
  · exact h0 ▸ (isOperatorTuple_pairProjs A B).isUniversalArrow 1
  · exact h1 ▸ (isOperatorTuple_pairProjs A B).isUniversalArrow 0

/-- A map after the exchange has the values at the exchanged inputs, with the Koszul sign. -/
theorem swap_comp_toFun {s : pairTup A B ⟶ pairTup B A}
    (hs : s.1.indexHom = ofFun.{u} ![some (1 : Fin 2), some 0])
    (h0 : s ≫ pairProjs B A 0 = pairProjs A B 1) (h1 : s ≫ pairProjs B A 1 = pairProjs A B 0)
    (G : pairTup B A ⟶ single T) (hG : G.1.indexHom = FinPtd.fold.{u} 2)
    (x : A.toDGModule.Homog) (y : B.toDGModule.Homog) :
    ((s ≫ G).1.maps (0 : Fin 1)).toFun (pairElems A B x y) =
      ((x.degree * y.degree).negOnePow : ℤ) •
        (G.1.maps (0 : Fin 1)).toFun (pairElems B A y x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (G.1.maps (0 : Fin 1)).toFun _ = _
  refine congr_arg₂ (fun (m : ℤ) v => (m.negOnePow : ℤ) • v) ?_ ?_
  · rw [hs, hG]
    simp only [crossing]
    rw [show (fibre (ofFun.{u} ![some (1 : Fin 2), some 0] ≫ FinPtd.fold.{u} 2) (0 : Fin 1) :
      Finset (Fin 2)) = {0, 1} by decide]
    simp [Crosses, pairElems]
    rfl
  · refine (G.1.maps (0 : Fin 1)).congr' fun q _ => DGModule.Homog.ext ?_ ?_
    · change ∑ a ∈ fibre s.1.indexHom q, (pairElems A B x y a).degree = _
      rw [hs]
      change Fin 2 at q
      match q with
      | 0 =>
        exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (1 : Fin 2), some 0]) (0 : Fin 2) =
          ({1} : Finset (Fin 2)) by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
      | 1 =>
        exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (1 : Fin 2), some 0]) (1 : Fin 2) =
          ({0} : Finset (Fin 2)) by decide) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
    · change Fin 2 at q
      match q with
      | 0 =>
        exact (comp_projHom_toFun s 0 0 _).symm.trans (congrArg (fun F : pairTup A B ⟶ single B =>
          (F.1.maps (0 : Fin 1)).toFun (pairElems A B x y)) h0)
      | 1 =>
        exact (comp_projHom_toFun s 1 0 _).symm.trans (congrArg (fun F : pairTup A B ⟶ single A =>
          (F.1.maps (0 : Fin 1)).toFun (pairElems A B x y)) h1)

end ComoduleTuple

variable [HopfAlgebra k H] {d : ℕ} {e : Fin d → ℤ} {c : Fin d → Fin d → H}
  {D : Matrix (Fin d) (Fin d) k}

namespace ComoduleComplex.IsMatrixData

variable (h : IsMatrixData e c D) {T : ComoduleComplex k H}
  (m : pairTup (ofMatrixData h) (ofMatrixData h.dual) ⟶ single T)
  (hm : m.1.indexHom = FinPtd.fold.{u} 2)

/-- The sum of the products of the coordinate vectors. -/
def coevalValue : T.toComod.carrier :=
  ∑ i, (m.1.maps (0 : Fin 1)).toFun (pairElems _ _ (coordVec h i) (coordVec h.dual i))

include hm in
theorem mem_fibre_pairMap (a : Fin 2) : a ∈ fibre m.1.indexHom (0 : Fin 1) :=
  hm ▸ mem_fold_two a

include hm in
theorem coevalValue_mem : coevalValue h m ∈ T.deg 0 := by
  refine sum_mem fun i _ => ?_
  refine (congrArg (fun n => _ ∈ T.toDGModule.deg n) ?_).mp ((m.1.maps (0 : Fin 1)).mem' _)
  rw [hm]
  exact ((Finset.sum_congr (fibre_fold_two (0 : Fin 1)) fun _ _ => rfl).trans
    (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans (add_neg_cancel (e i))

include hm in
theorem diff_coevalValue : T.diff (coevalValue h m) = 0 := by
  let P := fun p q => (m.1.maps (0 : Fin 1)).toFun
    (pairElems _ _ (coordVec h p) (coordVec h.dual q))
  have key : ∀ i, T.diff (P i i) =
      ∑ p, D p i • P p i + ((((e i).negOnePow : ℤ) : k)) • ∑ q, dualDiff e D q i • P i q := by
    intro i
    refine ((m.1.maps (0 : Fin 1)).d_apply'
      (pairElems _ _ (coordVec h i) (coordVec h.dual i))).trans ?_
    refine ((Finset.sum_congr (show fibre m.1.indexHom (0 : Fin 1) = ({0, 1} : Finset (Fin 2)) by
      rw [hm]; exact fibre_fold_two 0) fun _ _ => rfl).trans
        (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans ?_
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [show before (fibre m.1.indexHom (0 : Fin 1)) (0 : Fin 2) (fun b =>
          (pairElems _ _ (coordVec h i) (coordVec h.dual i) b).degree) = 0 from
        Finset.sum_eq_zero fun b _ => if_neg (Fin.not_lt.2 (Fin.zero_le _)),
        Int.negOnePow_zero, Units.val_one, one_smul]
      refine ((m.1.maps (0 : Fin 1)).congr' (y := pairElems _ _ (coordVec h i).boundary
        (coordVec h.dual i)) fun a _ => ?_).trans
          ((toFun_pair_left _ (mem_fibre_pairMap h m hm 0) _ _).trans
            (Finset.sum_congr rfl fun p _ => congrArg (· • P p i) ?_))
      · change Fin 2 at a
        match a with
        | 0 => exact slot_self ![ofMatrixData h, ofMatrixData h.dual] _ (0 : Fin 2) _
        | 1 => exact Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _
      · change D.toLin' (Pi.single i 1) p = _
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    · rw [show before (fibre m.1.indexHom (0 : Fin 1)) (1 : Fin 2) (fun b =>
          (pairElems _ _ (coordVec h i) (coordVec h.dual i) b).degree) = e i by
        rw [hm]
        exact ((Finset.sum_congr (fibre_fold_two (0 : Fin 1)) fun _ _ => rfl).trans
          (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans (add_zero _),
        ← Int.cast_smul_eq_zsmul k]
      refine congrArg ((((e i).negOnePow : ℤ) : k) • ·) ?_
      refine ((m.1.maps (0 : Fin 1)).congr' (y := pairElems _ _ (coordVec h i)
        (coordVec h.dual i).boundary) fun a _ => ?_).trans
          ((toFun_pair_right _ (mem_fibre_pairMap h m hm 1) _ _).trans
            (Finset.sum_congr rfl fun q _ => congrArg (· • P i q) ?_))
      · change Fin 2 at a
        match a with
        | 0 => exact Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _
        | 1 => exact slot_self ![ofMatrixData h, ofMatrixData h.dual] _ (1 : Fin 2) _
      · change (dualDiff e D).toLin' (Pi.single i 1) q = _
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [coevalValue, map_sum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib,
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hs : (((e p).negOnePow : ℤ) : k) * ((e p).negOnePow : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [smul_smul, ← add_smul, dualDiff, Matrix.of_apply, mul_neg, ← mul_assoc, hs, one_mul,
    add_neg_cancel, zero_smul]

include hm in
theorem coact_coevalValue :
    T.toComod.coact (coevalValue h m) = coevalValue h m ⊗ₜ[k] (1 : H) := by
  rw [coevalValue, map_sum, TensorProduct.sum_tmul, Finset.sum_congr rfl fun i _ =>
    coact_pair_coord _ (mem_fibre_pairMap h m hm 0) (mem_fibre_pairMap h m hm 1) (m.2 0) i i,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · rw [← TensorProduct.tmul_sum, h.comatrix.sum_mul_antipode p p, if_pos rfl]
  · intro q _ hq
    rw [← TensorProduct.tmul_sum, h.comatrix.sum_mul_antipode p q, if_neg hq.symm,
      TensorProduct.tmul_zero]
  · simp

/-- The coevaluation. -/
def coevaluation : emptyTup ⟶ single T :=
  pointHom (coevalValue_mem h m hm) (diff_coevalValue h m hm) (coact_coevalValue h m hm)

theorem sum_smul_coordVec (v : (ofMatrixData h).toDGModule.Homog) :
    ∑ i, (coordsOf h v.val i • (coordVec h i).val) = v.val :=
  (sum_coordsOf h v).symm

/-- **A finite complex of comodules and the dual complex are a dual pair.** -/
theorem isDualPair : IsDualPair (toFinPtd k H) (single (ofMatrixData h))
    (single (ofMatrixData h.dual)) := by
  obtain ⟨U, u₀, hu⟩ := exists_isStronglyCocartesian_single (k := k) (H := H) emptyTup
    (FinPtd.fold 0)
  obtain ⟨T, m, hmc⟩ := exists_isStronglyCocartesian_single
    (pairTup (ofMatrixData h) (ofMatrixData h.dual)) (FinPtd.fold 2)
  have hm : m.1.indexHom = FinPtd.fold.{u} 2 :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H)
      (pairTup (ofMatrixData h) (ofMatrixData h.dual)) (single T) (FinPtd.fold 2) m
      hmc.toIsHomLift).symm
  obtain ⟨s, hs, hs0, hs1⟩ := exists_swap (ofMatrixData h) (ofMatrixData h.dual)
  obtain ⟨s', hs', hs'0, hs'1⟩ := exists_swap (ofMatrixData h.dual) (ofMatrixData h)
  have hε : (toFinPtd k H).IsHomLift (FinPtd.fold 2) (evaluation h u₀) :=
    isHomLift_of_forall _ _ fun _ => rfl
  have heval : ∀ (x : (ofMatrixData h.dual).toDGModule.Homog)
      (y : (ofMatrixData h).toDGModule.Homog), ((evaluation h u₀).1.maps (0 : Fin 1)).toFun
        (pairElems _ _ x y) = (∑ i, coordsOf h.dual x.val i * coordsOf h y.val i) •
          (unitElem u₀).val := fun _ _ => rfl
  refine ⟨rfl, rfl, emptyTup, single U, _, u₀, pairProjs _ _, evaluation h u₀, single T, _,
    pairProjs _ _, m, coevaluation h m hm, s, s',
    ⟨isOperatorTuple_pairProjs _ _, isOperatorTuple_pairProjs _ _⟩, hu, hmc,
    isHomLift_of_forall _ _ fun _ => rfl, hε,
    ⟨isHomLift_of_forall _ _ fun a => congrFun hs a, hs0, hs1⟩,
    ⟨isHomLift_of_forall _ _ fun a => congrFun hs' a, hs'0, hs'1⟩, ?_, ?_⟩
  · refine isZigzag_of_values hu hmc hε (ι := Fin d) (d := e)
      (fun i => ⟨(coordVec h i).val, (coordVec h i).mem⟩)
      (fun i => ⟨(coordVec h.dual i).val, (coordVec h.dual i).mem⟩) (fun _ => 1)
      (fun i v => coordsOf h v i) ?_ (fun i v => ?_) (fun i v hv => coordsOf_eq_zero h hv.symm)
      fun v => by simpa using sum_smul_coordVec h v
    · change coevalValue h m = _
      exact Finset.sum_congr rfl fun i _ => (one_smul k _).symm
    · refine (heval _ v).trans (congrArg (· • (unitElem u₀).val) ?_)
      refine (Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)).trans ?_
      · exact mul_eq_zero_of_left (Pi.single_eq_of_ne hb _) _
      · rw [show coordsOf h.dual (coordVec h.dual i).val i = 1 from Pi.single_eq_same i 1, one_mul]
  · let sg : Fin d → k := fun i => (((e i).negOnePow : ℤ) : k)
    have hsq : ∀ i, sg i * sg i = 1 := fun i => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hmU : IsUniversalArrow (toFinPtd k H) (s' ≫ m) :=
      (isUniversalArrow_of_swap hs'0 hs'1).comp (isUniversalArrow_of_isStronglyCocartesian hmc)
    refine isZigzag_of_values hu (hmU.isStronglyCocartesian (isHomLift_of_forall _ _ fun a => ?_))
      (isHomLift_of_forall _ _ fun a => ?_) (ι := Fin d) (d := fun i => -e i)
      (fun i => ⟨(coordVec h.dual i).val, (coordVec h.dual i).mem⟩)
      (fun i => ⟨(coordVec h i).val, (neg_neg (e i)).symm ▸ (coordVec h i).mem⟩) sg
      (fun i w => sg i * coordsOf h.dual w i) ?_ (fun i v => ?_)
      (fun i v hv => mul_eq_zero_of_right _ (coordsOf_eq_zero h.dual hv.symm))
      fun v => by
        simpa [← mul_assoc, hsq] using sum_smul_coordVec h.dual v
    · change (s'.1.indexHom a).bind m.1.indexHom = _
      rw [hs', hm]
      fin_cases a <;> rfl
    · change (s.1.indexHom a).bind (FinPtd.fold.{u} 2) = _
      rw [hs]
      fin_cases a <;> rfl
    · change coevalValue h m = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [swap_comp_toFun hs' hs'0 hs'1 m hm, ← Int.cast_smul_eq_zsmul k, smul_smul]
      change _ = (sg i * (((-e i * - -e i).negOnePow : ℤ) : k)) • _
      rw [show (-e i * - -e i).negOnePow = (e i).negOnePow by
        rw [neg_neg, neg_mul, Int.negOnePow_neg, Int.negOnePow_mul_self]]
      rw [hsq, one_smul]
      exact (m.1.maps (0 : Fin 1)).congr' fun a _ => by
        change Fin 2 at a
        match a with
        | 0 => exact DGModule.Homog.ext (neg_neg (e i)).symm rfl
        | 1 => rfl
    · rw [swap_comp_toFun hs hs0 hs1 _ rfl, heval, ← Int.cast_smul_eq_zsmul k, smul_smul]
      refine congrArg (· • (unitElem u₀).val) ?_
      rw [Finset.sum_eq_single i (fun b _ hb =>
          mul_eq_zero_of_right _ (Pi.single_eq_of_ne hb _)) (by simp)]
      change _ * (coordsOf h.dual v.val i * (Pi.single i (1 : k) : Fin d → k) i) = _
      rw [Pi.single_eq_same, mul_one]
      by_cases hv : -e i = v.degree
      · refine congrArg (· * coordsOf h.dual v.val i) ?_
        rw [← hv]
        change ((((- -e i) * -e i).negOnePow : ℤ) : k) = sg i
        rw [neg_neg, mul_neg, Int.negOnePow_neg, Int.negOnePow_mul_self]
      · rw [coordsOf_eq_zero h.dual hv, mul_zero, mul_zero]

end ComoduleComplex.IsMatrixData

end DerivedGeometry
