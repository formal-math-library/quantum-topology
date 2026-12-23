import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGModule.Component
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maps into shifts of a field are functionals on homology

For a complex `M` of vector spaces, as a dg module over the ground algebra, the classes of maps
of degree zero from `M` into the field shifted by `n` are the functionals on `Hₙ(M)`: a class is
evaluated on cycles, a functional extends to the elements of degree `n`, and one that vanishes
on cycles factors through the differential.

## Main results

* `DerivedGeometry.GroundDual.homFunctional`: the functional of a class.
* `DerivedGeometry.GroundDual.homFunctional_bijective`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.GroundDual

open DGModule (homClass gradedHom homCycles homHomology)

variable {k : Type u} [Field k] (M : DGModule (groundAlgebra k).obj) (n : ℤ)

/-- A scalar is of degree zero. -/
theorem mem_groundDeg_zero (c : k) : c ∈ (groundAlgebra k).obj.deg 0 := by
  simp [groundDeg]

/-- The action of the field on the elements. -/
local instance carrierModule : Module k M.carrier :=
  M.module

theorem component_smul (c : k) (m : ℤ) (x : M.carrier) :
    M.component m (c • x) = c • M.component m x :=
  M.component_smul_zero (mem_groundDeg_zero c) m x

theorem d_smul' (c : k) (x : M.carrier) : M.d (c • x) = c • M.d x := by
  refine (M.d_smul x (mem_groundDeg_zero c)).trans ?_
  simp

/-- The cycles of degree `n`, as a subspace. -/
def cyclesSpace : Submodule k M.carrier where
  __ := M.cycles n
  smul_mem' c x hx := ⟨by simpa using M.smul_mem (mem_groundDeg_zero c) hx.1, by
    change M.d (c • x) = 0
    rw [d_smul' M c x, show M.d x = 0 from hx.2, smul_zero]⟩

/-- The elements of degree `n`, as a subspace. -/
def degSpace : Submodule k M.carrier where
  __ := M.deg n
  smul_mem' c _ hx := by simpa using M.smul_mem (mem_groundDeg_zero c) hx

/-- The class of a cycle, linearly. -/
def classMap [Module k (M.homology n)]
    (h : ∀ (c : k) (z : M.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z) :
    cyclesSpace M n →ₗ[k] M.homology n where
  toFun x := QuotientAddGroup.mk (⟨x.1, x.2⟩ : M.cycles n)
  map_add' _ _ := rfl
  map_smul' c x := (h c (QuotientAddGroup.mk (⟨x.1, x.2⟩ : M.cycles n))).symm

/-- The field shifted by `n`. -/
abbrev shiftedField : DGModule (groundAlgebra k).obj :=
  ((SemifreeModule.unit (groundAlgebra k).obj).shift n).toDGModule

/-- The multiple of the generator of the shifted field. -/
abbrev mult (c : k) : (shiftedField (k := k) n).carrier :=
  (Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ k)

/-- The coefficient of an element of the shifted field. -/
def coef : (shiftedField (k := k) n).carrier →+ k where
  toFun y := (show PUnit.{u + 1} →₀ k from y) PUnit.unit
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mult_coef (y : (shiftedField (k := k) n).carrier) : mult n (coef n y) = y :=
  Finsupp.ext (α := PUnit.{u + 1}) (M := k) fun i => by
    cases i
    exact Finsupp.single_eq_same

theorem coef_smul (c : k) (y : (shiftedField (k := k) n).carrier) :
    coef n (c • y) = c * coef n y :=
  Finsupp.smul_apply (M := k) (α := PUnit.{u + 1}) c y PUnit.unit

theorem mult_mem (c : k) : mult n c ∈ (shiftedField (k := k) n).deg n := fun i => by
  change _ ∈ groundDeg k (n - (0 + n))
  simp [groundDeg]

theorem coef_eq_zero {m : ℤ} (hm : m ≠ n) {y : (shiftedField (k := k) n).carrier}
    (hy : y ∈ (shiftedField (k := k) n).deg m) : coef n y = 0 :=
  eq_zero_of_mem_groundDeg k (n := m - (0 + n)) (by omega) (hy PUnit.unit)

/-- The differential of the shifted field vanishes. -/
theorem d_eq_zero (y : (shiftedField (k := k) n).carrier) : (shiftedField n).d y = 0 := by
  rw [← mult_coef n y, show mult n (coef n y) = coef n y •
    (((SemifreeModule.unit (groundAlgebra k).obj).shift n).gen PUnit.unit).val from
      ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one (coef n y)))).symm]
  refine ((shiftedField (k := k) n).d_smul _ (mem_groundDeg_zero (coef n y))).trans ?_
  rw [(SemifreeModule.gen_mem_cycles_unitShift (A := (groundAlgebra k).obj) (n := n) PUnit.unit).2,
    smul_zero, smul_zero, add_zero]
  exact zero_smul k _

variable {M n}

/-- A map of degree zero into the shifted field is linear. -/
theorem coef_apply_smul {f : M.carrier →+ (shiftedField (k := k) n).carrier}
    (hf : f ∈ gradedHom M (shiftedField n) 0) (c : k) (x : M.carrier) :
    coef n (f (c • x)) = c * coef n (f x) := by
  rw [hf.2 (mem_groundDeg_zero c), zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  exact coef_smul n c _

/-- A map of degree zero into the shifted field is its part in degree `n`. -/
theorem coef_apply_component {f : M.carrier →+ (shiftedField (k := k) n).carrier}
    (hf : f ∈ gradedHom M (shiftedField n) 0) (x : M.carrier) :
    coef n (f (M.component n x)) = coef n (f x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hmem m y hy =>
    rcases eq_or_ne m n with rfl | h
    · rw [M.component_of_mem hy]
    · rw [M.component_of_mem_ne hy h, map_zero, map_zero,
        coef_eq_zero n h (by simpa using hf.1 hy)]
  | hadd y z hy hz => simp [hy, hz]

variable (M n) [Module k (M.homology n)]
  (hsmul : ∀ (c : k) (z : M.homology n),
    c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z)
include hsmul

/-- The coefficient of a map on the classes of degree `n`. -/
def cycleFunctional (f : homCycles M (shiftedField n) 0) : M.homology n →ₗ[k] k where
  toFun := QuotientAddGroup.lift _ (((coef n).comp f.1).comp (M.cycles n).subtype) fun x hx => by
    obtain ⟨y, -, e⟩ := AddSubgroup.mem_map.1 hx
    change coef n (f.1 x.1) = 0
    rw [← show M.d y = x.1 from e, ← DGModule.d_apply_of_mem_homCycles f.2 y, d_eq_zero, map_zero]
  map_add' := map_add _
  map_smul' c z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hsmul]
    exact coef_apply_smul f.2.1 c x.1

/-- The functional of a class of maps. -/
def homFunctional : homHomology M (shiftedField n) 0 →+ (M.homology n →ₗ[k] k) :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (cycleFunctional M n hsmul) fun f g => LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact map_add (coef n) _ _)
    fun f hf => LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      obtain ⟨w, -, hw⟩ := AddSubgroup.mem_map.1 hf
      change coef n (f.1 x.1) = 0
      rw [← show DGModule.homD M (shiftedField n) (0 + 1) w = f.1 from hw, DGModule.homD_apply,
        d_eq_zero, show M.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero, map_zero]

theorem homFunctional_mk (f : homCycles M (shiftedField n) 0) (x : M.cycles n) :
    homFunctional M n hsmul (homClass f) (QuotientAddGroup.mk x) = coef n (f.1 x.1) :=
  rfl

theorem injective_homFunctional : Function.Injective (homFunctional M n hsmul) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  let L : degSpace M n →ₗ[k] M.carrier :=
    { toFun x := M.d x.1
      map_add' x y := map_add M.d _ _
      map_smul' c x := d_smul' M c x.1 }
  let χ : Module.Dual k (degSpace M n) :=
    { toFun x := coef n (f.1 x.1)
      map_add' x y := by rw [Submodule.coe_add, map_add, map_add]
      map_smul' c x := coef_apply_smul f.2.1 c x.1 }
  have hχ : χ ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    exact (homFunctional_mk M n hsmul f ⟨x.1, x.2, hx⟩).symm.trans (LinearMap.congr_fun hy _)
  obtain ⟨ψ, hψ⟩ := hχ
  refine (DGModule.homClass_eq_zero_iff f).2 ⟨AddMonoidHom.mk'
    (fun x => mult n (ψ (M.component (n - 1) x))) (fun x y => ?_), ⟨fun {m x} hx => ?_,
      fun {e a} ha x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
  · rw [map_add, map_add]
    exact Finsupp.single_add _ _ _
  · rcases eq_or_ne m (n - 1) with rfl | h
    · change mult n _ ∈ _
      rw [show n - 1 + (0 + 1) = n by omega]
      exact mult_mem n _
    · change mult n _ ∈ _
      rw [M.component_of_mem_ne hx h, map_zero]
      rw [show mult n (0 : k) = 0 from Finsupp.single_zero _]
      exact zero_mem _
  · rcases eq_or_ne e 0 with rfl | he
    · change mult n (ψ (M.component (n - 1) (a • x))) = _
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, component_smul M a, map_smul]
      exact (Finsupp.smul_single a PUnit.unit.{u + 1} (ψ (M.component (n - 1) x))).symm
    · obtain rfl : a = 0 := eq_zero_of_mem_groundDeg k he ha
      simp [Finsupp.single_zero]
      rfl
  · rw [DGModule.homD_apply, d_eq_zero, zero_sub, zero_add, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_smul, one_smul, neg_neg]
    change mult n (ψ (M.component (n - 1) (M.d x))) = f.1 x
    rw [M.component_d, sub_add_cancel, ← mult_coef n (f.1 x), ← coef_apply_component f.2.1]
    exact congrArg (mult n) (LinearMap.congr_fun hψ ⟨_, M.component_mem n x⟩)

theorem surjective_homFunctional : Function.Surjective (homFunctional M n hsmul) := by
  intro φ
  obtain ⟨φ', hφ'⟩ := LinearMap.exists_extend (φ ∘ₗ classMap M n hsmul)
  refine ⟨homClass ⟨AddMonoidHom.mk' (fun x => mult n (φ' (M.component n x))) (fun x y => ?_),
    ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩,
      LinearMap.ext fun z => ?_⟩
  · rw [map_add, map_add]
    exact Finsupp.single_add _ _ _
  · change mult n _ ∈ _
    rw [add_zero]
    rcases eq_or_ne m n with rfl | h
    · exact mult_mem m _
    · rw [M.component_of_mem_ne hx h, map_zero]
      rw [show mult n (0 : k) = 0 from Finsupp.single_zero _]
      exact zero_mem _
  · rcases eq_or_ne e 0 with rfl | he
    · change mult n (φ' (M.component n (a • x))) = _
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, component_smul M a, map_smul]
      exact (Finsupp.smul_single a PUnit.unit.{u + 1} (φ' (M.component n x))).symm
    · obtain rfl : a = 0 := eq_zero_of_mem_groundDeg k he ha
      simp [Finsupp.single_zero]
      rfl
  · rw [DGModule.homD_apply, d_eq_zero, zero_sub, Int.negOnePow_zero, Units.val_one, one_smul]
    change -mult n (φ' (M.component n (M.d x))) = 0
    have hb : M.d (M.component (n + 1) x) ∈ M.cycles n := by
      refine ⟨?_, M.d_d _⟩
      simpa using M.d_mem (M.component_mem (n + 1) x)
    have e : φ' (M.d (M.component (n + 1) x)) = 0 := by
      refine (LinearMap.congr_fun hφ' ⟨_, hb⟩).trans ?_
      refine (congrArg φ ((QuotientAddGroup.eq_zero_iff (⟨_, hb⟩ : M.cycles n)).2
        (AddSubgroup.mem_map.2 ⟨_, M.component_mem (n + 1) x, rfl⟩))).trans (map_zero φ)
    rw [M.component_d, e]
    exact neg_eq_zero.2 (Finsupp.single_zero _)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine (homFunctional_mk M n hsmul _ x).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun hφ' ⟨x.1, x.2⟩)
    exact (Finsupp.single_eq_same (M := k)).trans (congrArg φ' (M.component_of_mem x.2.1))

/-- Classes of maps into the shifted field are the functionals on the homology of degree `n`. -/
theorem homFunctional_bijective : Function.Bijective (homFunctional M n hsmul) :=
  ⟨injective_homFunctional M n hsmul, surjective_homFunctional M n hsmul⟩

end DerivedGeometry.GroundDual

end
