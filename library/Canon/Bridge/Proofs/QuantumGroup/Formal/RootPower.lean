/-
The completed tensor powers of `U_√h` of the other part of the library as receivers and sources of maps.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Symbols
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext

/-!
# The completed tensor powers of `U_√h` of the other part of the library

`Canon.FormalQuantumGroup.RootPower` is separated and complete, receives `U_√h` in each leg, and
commuting images of `U_√h` in a complete algebra, one for each leg, extend to it.

## Main definitions

* `Bridge.UhFormal.legHom`: `U_√h` in a leg of a completed tensor power.
* `Bridge.UhFormal.powerLift`: the extension of commuting maps out of `U_√h`.

## Main statements

* `Bridge.UhFormal.powerLift_rootLeg`: the value of the extension in a leg.
* `Bridge.UhFormal.algHom_ext_legs`: maps out of a power are known on the legs.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (C : CartanDatum I)
  {n : ℕ}

variable (k) in
/-- A completed tensor power of `U_√h` of the other part of the library, for a datum of this one. -/
abbrev Power (n : ℕ) : Type _ := RootPower C.toOther.a (scaling k C) n

/-- The span of a union is the join of the spans. -/
theorem span_union_eq_sup {A : Type*} [Ring A] (S T : Set A) :
    TwoSidedIdeal.span (S ∪ T) = TwoSidedIdeal.span S ⊔ TwoSidedIdeal.span T := by
  refine le_antisymm (TwoSidedIdeal.span_le.2 ?_)
    (sup_le (TwoSidedIdeal.span_le.2 fun x hx => TwoSidedIdeal.subset_span (Or.inl hx))
      (TwoSidedIdeal.span_le.2 fun x hx => TwoSidedIdeal.subset_span (Or.inr hx)))
  rintro x (hx | hx)
  · exact TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hx)
  · exact TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span hx)

variable {C}

omit [CharZero k] in
/-- The class of the variable. -/
theorem rootMk_X {a : I → I → ℤ} {d : I → kˣ} :
    rootMk a d n (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) =
      (X : k⟦X⟧) • (1 : RootPower a d n) := by
  have h := (X_pow_smul_rootMk (a := a) (d := d) 1
    (1 : PowerSeries (⨂[k] _ : Fin n, Free I k))).symm
  simpa [map_one] using h

variable (C) in
/-- The completed tensor powers are separated and complete. -/
instance isAdicComplete_power :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Power k C n) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧)
    (Canon.HAdic.squareParameter (k := k) ''
      {x | ∃ (i : Fin n) (r : _),
        Rel (scaling k C) C.toOther.a r ∧ Canon.legSeries (k := k) i r = x})
    (rootMk C.toOther.a (scaling k C) n).toRingHom rootMk_surjective rootMk_X fun p => by
      change rootMk C.toOther.a (scaling k C) n p = 0 ↔ _
      rw [← map_zero (rootMk C.toOther.a (scaling k C) n), rootMk_eq_rootMk_iff, sub_zero,
        rootRelationIdeal, Canon.HAdic.closedSpan]
      simp only [span_union_eq_sup]

section Leg

/-- A series over the symbols of this library, in a leg. -/
def legPre (i : Fin n) :
    QuantumGroup.UhB.Pre k I →+* Power k C n :=
  ((rootMk C.toOther.a (scaling k C) n).toRingHom.comp
    (Canon.legSeries (k := k) i).toRingHom).comp
      (PowerSeries.map (symbolsInv I k : FreeAlgebra k (I ⊕ I ⊕ I) →+* Free I k))

/-- A relator vanishes in every leg. -/
theorem legPre_relator (i : Fin n) {r : QuantumGroup.UhB.Pre k I}
    (hr : r ∈ QuantumGroup.UhB.relators k (UhSqrt.parameter k) C) :
    legPre (C := C) i r = 0 := by
  obtain ⟨r', hr', e⟩ := exists_rel_of_mem_relators hr
  change rootMk C.toOther.a (scaling k C) n (Canon.legSeries (k := k) i _) = 0
  rw [e, ← map_zero (rootMk C.toOther.a (scaling k C) n), rootMk_eq_rootMk_iff, sub_zero,
    Canon.legSeries, Canon.HAdic.mapAlgHom_squareParameter]
  exact Canon.HAdic.subset_closedSpan _ ⟨_, ⟨i, r', hr', rfl⟩, rfl⟩

variable (C) in
/-- `U_√h` in a leg of a completed tensor power. -/
def legHom (i : Fin n) : U k C →ₐ[k⟦X⟧] Power k C n :=
  QuantumGroup.UhB.lift k C (UhSqrt.parameter k)
    (fun j => legPre i (QuantumGroup.UhB.preE k j)) (fun j => legPre i (QuantumGroup.UhB.preF k j))
    (fun j => legPre i (QuantumGroup.UhB.preH k j)) fun r hr => by
      refine Eq.trans ?_ (legPre_relator (C := C) i hr)
      refine congrFun (congrArg DFunLike.coe ?_) r
      refine Hadic.ringHom_ext_of_C (X : k⟦X⟧) _ _ (QuantumGroup.UhB.preEval_X _ _ _) ?_
        fun a => ?_
      · simp [legPre, Canon.legSeries, mapAlgHom_apply, rootMk_X]
      · induction a using FreeAlgebra.induction with
        | grade0 c =>
          rw [QuantumGroup.UhB.preEval, Hadic.seriesEval_C, QuantumGroup.UhB.genHom_algebraMap,
            algebraMap_rootPower]
          simp [legPre, Canon.legSeries, mapAlgHom_apply, scalarSeries]
        | grade1 x =>
          rw [QuantumGroup.UhB.preEval, Hadic.seriesEval_C, QuantumGroup.UhB.genHom_ι]
          rcases x with j | j | j <;> rfl
        | mul a b ha hb => simp only [map_mul, ha, hb]
        | add a b ha hb => simp only [map_add, ha, hb]

/-- `E j` in a leg. -/
@[simp]
theorem legHom_E (i : Fin n) (j : I) :
    legHom C i (QuantumGroup.UhB.E k C (UhSqrt.parameter k) j) =
      rootLeg C.toOther.a (scaling k C) i (E C.toOther.a (scaling k C) j) := by
  rw [legHom, QuantumGroup.UhB.lift_E, E, rootLeg_mk]
  simp [legPre, QuantumGroup.UhB.preE, symbolsInv, legSeries_C_apply, Canon.HAdic.squareParameter_C,
    -PiTensorProduct.singleAlgHom_apply]

/-- `F j` in a leg. -/
@[simp]
theorem legHom_F (i : Fin n) (j : I) :
    legHom C i (QuantumGroup.UhB.F k C (UhSqrt.parameter k) j) =
      rootLeg C.toOther.a (scaling k C) i (F C.toOther.a (scaling k C) j) := by
  rw [legHom, QuantumGroup.UhB.lift_F, F, rootLeg_mk]
  simp [legPre, QuantumGroup.UhB.preF, symbolsInv, legSeries_C_apply, Canon.HAdic.squareParameter_C,
    -PiTensorProduct.singleAlgHom_apply]

/-- `H j` in a leg. -/
@[simp]
theorem legHom_H (i : Fin n) (j : I) :
    legHom C i (QuantumGroup.UhB.H k C (UhSqrt.parameter k) j) =
      rootLeg C.toOther.a (scaling k C) i (H C.toOther.a (scaling k C) j) := by
  rw [legHom, QuantumGroup.UhB.lift_H, H, rootLeg_mk]
  simp [legPre, QuantumGroup.UhB.preH, symbolsInv, legSeries_C_apply, Canon.HAdic.squareParameter_C,
    -PiTensorProduct.singleAlgHom_apply]

/-- The class of a series over the symbols, in a leg. -/
theorem legHom_seriesMk (i : Fin n) (u : PowerSeries (Free I k)) :
    legHom C i (seriesMk C u) =
      rootMk C.toOther.a (scaling k C) n (Canon.legSeries (k := k) i u) := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((legHom C i).toRingHom.comp (seriesMk C))
    ((rootMk C.toOther.a (scaling k C) n).toRingHom.comp (Canon.legSeries (k := k) i).toRingHom)
    ?_ ?_ fun a => ?_)) u
  · simp [seriesMk_X]
  · simp [Canon.legSeries, mapAlgHom_apply, rootMk_X]
  · induction a using FreeAlgebra.induction with
    | grade0 c =>
      have e : seriesMk C (PowerSeries.C (algebraMap k (Free I k) c)) =
          algebraMap k⟦X⟧ (U k C) (PowerSeries.C c) := by
        rw [seriesMk, RingHom.comp_apply, map_C, RingHom.coe_coe, AlgHom.commutes]
        change _ = QuantumGroup.UhB.mk k C _ (QuantumGroup.UhB.preScalar k (PowerSeries.C c))
        rw [QuantumGroup.UhB.preScalar, PowerSeries.map_C]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [e, AlgHom.commutes, algebraMap_rootPower]
      simp [scalarSeries, Canon.legSeries, mapAlgHom_apply]
    | grade1 x =>
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, seriesMk,
        map_C]
      rcases x with j | j | j
      · rw [← freeH, symbols_freeH]
        exact (legHom_H (C := C) i j).trans (by
          rw [H, rootLeg_mk, legSeries_C_apply, Canon.HAdic.squareParameter_C])
      · rw [← freeE, symbols_freeE]
        exact (legHom_E (C := C) i j).trans (by
          rw [E, rootLeg_mk, legSeries_C_apply, Canon.HAdic.squareParameter_C])
      · rw [← freeF, symbols_freeF]
        exact (legHom_F (C := C) i j).trans (by
          rw [F, rootLeg_mk, legSeries_C_apply, Canon.HAdic.squareParameter_C])
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

end Leg

variable (C) in
/-- An element of `U_ℏ` as one of `U_√h`. -/
def ofFormal : Canon.FormalQuantumGroup C.toOther.a (scaling k C) →+* U k C :=
  (definingIdeal C.toOther.a (scaling k C)).ringCon.lift
    ((seriesMk C).comp (Canon.HAdic.squareParameter (k := k)).toRingHom) fun x y h => by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      have hX : ∀ N : ℕ, (seriesMk C).comp (Canon.HAdic.squareParameter (k := k)).toRingHom
          (X ^ N) = (X : k⟦X⟧) ^ N • ((X : k⟦X⟧) ^ N • (1 : U k C)) := fun N => by
        simp [Canon.HAdic.squareParameter_X_pow, seriesMk_X, smul_pow, smul_smul, ← pow_add,
          two_mul]
      refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun N => ?_
      have hm := (TwoSidedIdeal.mem_iInf _).1 ((TwoSidedIdeal.rel_iff _ _ _).1 h) N
      rw [span_union_eq_sup] at hm
      obtain ⟨s, hs, u, e⟩ := Hadic.mem_sup_span_X_pow.1 hm
      have hs0 : (seriesMk C).comp (Canon.HAdic.squareParameter (k := k)).toRingHom s = 0 :=
        (TwoSidedIdeal.mem_ker _).1 ((TwoSidedIdeal.span_le.2 fun r hr =>
          (TwoSidedIdeal.mem_ker _).2 (seriesMk_squareParameter_rel hr)) hs)
      refine ⟨(X : k⟦X⟧) ^ N • (seriesMk C).comp
        (Canon.HAdic.squareParameter (k := k)).toRingHom u, ?_⟩
      rw [e, map_add, hs0, zero_add, map_mul, hX]
      simp

/-- The value of `ofFormal` on a class. -/
theorem ofFormal_mk (u : PowerSeries (Free I k)) :
    ofFormal C (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u) =
      seriesMk C (Canon.HAdic.squareParameter (k := k) u) :=
  rfl

/-- `U_ℏ` in a leg, through `U_√h`. -/
theorem legHom_ofFormal (i : Fin n) (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) :
    legHom C i (ofFormal C x) = rootLeg C.toOther.a (scaling k C) i x := by
  obtain ⟨u, rfl⟩ :=
    RingCon.mk'_surjective (c := (definingIdeal C.toOther.a (scaling k C)).ringCon) x
  change legHom C i (ofFormal C (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u)) =
    rootLeg C.toOther.a (scaling k C) i (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u)
  rw [ofFormal_mk, legHom_seriesMk, rootLeg_mk, Canon.legSeries,
    Canon.HAdic.mapAlgHom_squareParameter]

section Lift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- The scalars of a `k⟦X⟧`-algebra. -/
@[reducible]
def constAlgebra (B : Type*) [Ring B] [Algebra k⟦X⟧ B] : Algebra k B :=
  ((algebraMap k⟦X⟧ B).comp PowerSeries.C).toAlgebra' fun _ x => Algebra.commutes _ x

variable (φ : Fin n → U k C →ₐ[k⟦X⟧] B)
  (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))

/-- Commuting maps out of `U_√h`, on the tensor power of the free algebra. -/
def powerConst : (⨂[k] _ : Fin n, Free I k) →+* B :=
  letI := constAlgebra (k := k) B
  (Canon.tensorPowerLift (k := k)
    (fun i => ({ toRingHom := (φ i).toRingHom.comp ((seriesMk C).comp PowerSeries.C)
                 commutes' := fun c => by
                  change φ i (seriesMk C (PowerSeries.C (algebraMap k _ c))) =
                    algebraMap k⟦X⟧ B (PowerSeries.C c)
                  rw [← AlgHom.commutes (φ i)]
                  congr 1
                  rw [seriesMk, RingHom.comp_apply, map_C, RingHom.coe_coe, AlgHom.commutes]
                  change _ = QuantumGroup.UhB.mk k C _
                    (QuantumGroup.UhB.preScalar k (PowerSeries.C c))
                  rw [QuantumGroup.UhB.preScalar, PowerSeries.map_C] } : Free I k →ₐ[k] B))
    fun i j hij x y => hφ i j hij _ _).toRingHom

omit [CharZero k] in
/-- A symbol in a leg. -/
theorem powerConst_single (i : Fin n) (x : Free I k) :
    powerConst φ hφ
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => Free I k) i x) =
      φ i (seriesMk C (PowerSeries.C x)) := by
  let := constAlgebra (k := k) B
  exact Canon.tensorPowerLift_single _ _ i x

omit [CharZero k] in
/-- The scalars. -/
theorem powerConst_algebraMap (c : k) :
    powerConst φ hφ (algebraMap k _ c) = algebraMap k⟦X⟧ B (PowerSeries.C c) := by
  let := constAlgebra (k := k) B
  exact AlgHom.commutes (Canon.tensorPowerLift _ _) c

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Commuting maps out of `U_√h`, on series over the tensor power of the free algebra. -/
def powerEval : PowerSeries (⨂[k] _ : Fin n, Free I k) →+* B :=
  Hadic.seriesEval (X : k⟦X⟧) (powerConst φ hφ)

omit [CharZero k] in
/-- The value on a series in a leg. -/
theorem powerEval_legSeries (i : Fin n) (u : PowerSeries (Free I k)) :
    powerEval φ hφ (Canon.legSeries (k := k) i u) = φ i (seriesMk C u) := by
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((powerEval φ hφ).comp (Canon.legSeries (k := k) i).toRingHom)
    ((φ i).toRingHom.comp (seriesMk C)) ?_ ?_ fun a => ?_)) u
  · simp [powerEval, Canon.legSeries, mapAlgHom_apply]
  · simp [seriesMk_X]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legSeries_C_apply,
      powerEval, Hadic.seriesEval_C]
    exact powerConst_single φ hφ i a

/-- The extension of commuting maps out of `U_√h` to a completed tensor power. -/
def powerLift : Power k C n →ₐ[k⟦X⟧] B where
  toRingHom := (rootRelationIdeal C.toOther.a (scaling k C) n).ringCon.lift (powerEval φ hφ)
    fun x y h => by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      refine Hadic.eq_zero_of_mem_iInf_span_sup (X : k⟦X⟧)
        (Canon.HAdic.squareParameter (k := k) '' {x | ∃ (i : Fin n) (r : _),
          Rel (scaling k C) C.toOther.a r ∧ Canon.legSeries (k := k) i r = x})
        _ (Hadic.seriesEval_X _ _) ?_ _ ?_
      · rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
        change powerEval φ hφ _ = 0
        rw [Canon.legSeries, ← Canon.HAdic.mapAlgHom_squareParameter, ← Canon.legSeries,
          powerEval_legSeries, seriesMk_squareParameter_rel hr, map_zero]
      · have := (TwoSidedIdeal.rel_iff _ _ _).1 h
        simpa only [rootRelationIdeal, Canon.HAdic.closedSpan, span_union_eq_sup] using this
  commutes' r := by
    change powerEval φ hφ (scalarSeries r) = _
    exact Hadic.seriesEval_map_algebraMap _ (powerConst_algebraMap φ hφ) r

/-- The value of the extension on a class. -/
theorem powerLift_rootMk (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    powerLift φ hφ (rootMk C.toOther.a (scaling k C) n u) = powerEval φ hφ u :=
  rfl

/-- The value of the extension on `U_ℏ` in a leg. -/
theorem powerLift_rootLeg (i : Fin n) (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) :
    powerLift φ hφ (rootLeg C.toOther.a (scaling k C) i x) = φ i (ofFormal C x) := by
  obtain ⟨u, rfl⟩ :=
    RingCon.mk'_surjective (c := (definingIdeal C.toOther.a (scaling k C)).ringCon) x
  change powerLift φ hφ
    (rootLeg C.toOther.a (scaling k C) i
      (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C) u)) = _
  rw [rootLeg_mk, powerLift_rootMk, Canon.legSeries, ← Canon.HAdic.mapAlgHom_squareParameter,
    ← Canon.legSeries, powerEval_legSeries]
  rfl

/-- The extension in a leg is the given map. -/
@[simp]
theorem powerLift_comp_legHom (i : Fin n) : (powerLift φ hφ).comp (legHom C i) = φ i := by
  refine QuantumGroup.UhB.hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_
  all_goals rw [AlgHom.comp_apply]
  · rw [legHom_E, powerLift_rootLeg]
    simp [E, ofFormal_mk, seriesMk, Canon.HAdic.squareParameter_C, QuantumGroup.UhB.E,
      QuantumGroup.UhB.preE]
  · rw [legHom_F, powerLift_rootLeg]
    simp [F, ofFormal_mk, seriesMk, Canon.HAdic.squareParameter_C, QuantumGroup.UhB.F,
      QuantumGroup.UhB.preF]
  · rw [legHom_H, powerLift_rootLeg]
    simp [H, ofFormal_mk, seriesMk, Canon.HAdic.squareParameter_C, QuantumGroup.UhB.H,
      QuantumGroup.UhB.preH]

end Lift

section Ext

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]

/-- Algebra maps out of a completed tensor power agree if they agree in every leg. -/
theorem algHom_ext_legs {f g : Power k C n →ₐ[k⟦X⟧] B}
    (h : ∀ i, f.comp (legHom C i) = g.comp (legHom C i)) : f = g := by
  have key : f.toRingHom.comp (rootMk C.toOther.a (scaling k C) n).toRingHom =
      g.toRingHom.comp (rootMk C.toOther.a (scaling k C) n).toRingHom := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (by simp [rootMk_X])
      (by simp [rootMk_X]) fun z => ?_
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod c v =>
      rw [show c • PiTensorProduct.tprod k v = algebraMap k _ c * PiTensorProduct.tprod k v by
        convert Algebra.smul_def (R := k) (A := ⨂[k] _ : Fin n, Free I k) c
          (PiTensorProduct.tprod k v)]
      simp only [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · have e : rootMk C.toOther.a (scaling k C) n
            (PowerSeries.C (algebraMap k (⨂[k] _ : Fin n, Free I k) c)) =
            algebraMap k⟦X⟧ _ (PowerSeries.C c) := by
          rw [algebraMap_rootPower, scalarSeries, PowerSeries.map_C]
        simp [e]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rootMk_C_tprod,
          map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply]
        rw [← legHom_ofFormal, ← AlgHom.comp_apply, ← AlgHom.comp_apply, h i]
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := C.toOther.a) (d := scaling k C) x
  exact congrFun (congrArg DFunLike.coe key) u

end Ext

/-- Different legs commute. -/
theorem commute_legHom {i j : Fin n} (hij : i ≠ j) (x y : U k C) :
    Commute (legHom C i x) (legHom C j y) := by
  obtain ⟨u, rfl⟩ := QuantumGroup.UhB.mk_surjective k C (UhSqrt.parameter k) x
  obtain ⟨v, rfl⟩ := QuantumGroup.UhB.mk_surjective k C (UhSqrt.parameter k) y
  have e : ∀ (l : Fin n) (p : QuantumGroup.UhB.Pre k I),
      legHom C l (QuantumGroup.UhB.mk k C (UhSqrt.parameter k) p) = legPre l p := by
    intro l p
    refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
      ((legHom C l).toRingHom.comp (QuantumGroup.UhB.mk k C (UhSqrt.parameter k))) (legPre l)
      (by simp [QuantumGroup.UhB.mk_X])
      (by simp [legPre, Canon.legSeries, mapAlgHom_apply, rootMk_X])
      fun a => ?_)) p
    have e' : QuantumGroup.UhB.mk k C (UhSqrt.parameter k) (PowerSeries.C a) =
        seriesMk C (PowerSeries.C (symbolsInv I k a)) := by
      rw [seriesMk, RingHom.comp_apply, map_C, RingHom.coe_coe, ← AlgHom.comp_apply,
        show (symbols I k).comp (symbolsInv I k) = AlgHom.id k _ from
          FreeAlgebra.hom_ext (funext fun z => by rcases z with z | z | z <;> simp [symbolsInv])]
      rfl
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [e', legHom_seriesMk]
    simp [legPre]
  rw [e, e]
  refine Commute.map ?_ (rootMk C.toOther.a (scaling k C) n)
  exact Canon.HAdic.commute_of_coeff fun a b => by
    simpa [Canon.legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply] using
      Canon.commute_singleAlgHom (k := k) hij _ _

end Bridge.UhFormal
