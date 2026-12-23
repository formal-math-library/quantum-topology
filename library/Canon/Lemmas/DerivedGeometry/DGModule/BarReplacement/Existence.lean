import Canon.DerivedGeometry.DG.Kernel
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.AdaptedCover
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Lift
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# Contracted resolutions exist over a field

Over a field the adapted covers of a dg module, of the kernel of that cover, of the next kernel
and so on, shifted and put together, form a contracted resolution: the bar resolution of the
module, with generators the successive kernels.

## Main results

* `DerivedGeometry.exists_contractedResolution`.
-/

universe u v

open CategoryTheory DerivedGeometry.SemifreeModule

namespace DerivedGeometry

namespace BarTower

variable {k : Type v} [Field k] {A : DGAlgCat.{u} k}

/-- A map of modules is a cycle of degree zero in the complex of maps. -/
theorem toAddMonoidHom_mem_homCycles {P N : DGModule A} (f : P ⟶ N) :
    f.toLinearMap.toAddMonoidHom ∈ DGModule.homCycles P N 0 :=
  ⟨⟨fun hx => by rw [add_zero]; exact f.map_mem hx, fun _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact f.toLinearMap.map_smul _ x⟩, AddMonoidHom.ext fun x => by
    show N.d (f.toLinearMap x) - ((0 : ℤ).negOnePow : ℤ) • f.toLinearMap (P.d x) = 0
    rw [Int.negOnePow_zero, Units.val_one, one_smul, f.map_d, sub_self]⟩

/-- A chosen adapted cover. -/
noncomputable def cover (K : DGModule A) : AdaptedCover K :=
  (exists_adaptedCover K).some

/-- The successive kernels of the adapted covers. -/
noncomputable def stageModule (M : DGModule A) : ℕ → DGModule A
  | 0 => M
  | n + 1 => DGModule.kernel
      ⟨_, toAddMonoidHom_mem_homCycles (cover (stageModule M n)).map⟩

variable (M : DGModule A)

/-- The adapted cover of a stage. -/
noncomputable abbrev stage (n : ℕ) : AdaptedCover (stageModule M n) :=
  cover (stageModule M n)

/-- The combinations of the generators of the cover of a stage. -/
abbrev Chain (n : ℕ) : Type u := (stage M n).L.basis →₀ A.carrier

/-- The differential of the cover of a stage. -/
noncomputable abbrev coverD (n : ℕ) : Chain M n →+ Chain M n :=
  extendD A (stage M n).L.differential

/-- The map of the cover of a stage, on combinations of generators. -/
noncomputable def coverMap (n : ℕ) : Chain M n →ₗ[A.carrier] (stageModule M n).carrier :=
  (stage M n).map.toLinearMap

/-- The section of the cover of a stage. -/
noncomputable def coverSec (n : ℕ) : (stageModule M n).carrier →+ Chain M n :=
  (stage M n).sec

theorem coverMap_sec (n : ℕ) (z : (stageModule M n).carrier) :
    coverMap M n (coverSec M n z) = z :=
  (stage M n).map_sec z

theorem coverSec_map (n : ℕ) {y : Chain M n} (hy : y ∈ (stage M n).L.scalarSpan) :
    coverSec M n (coverMap M n y) = y :=
  (stage M n).sec_map hy

theorem coverSec_d (n : ℕ) (z : (stageModule M n).carrier) :
    coverD M n (coverSec M n z) = coverSec M n ((stageModule M n).d z) :=
  (stage M n).d_sec z

theorem coverMap_d (n : ℕ) (y : Chain M n) :
    coverMap M n (coverD M n y) = (stageModule M n).d (coverMap M n y) :=
  (stage M n).map.map_d y

theorem coverMap_mem (n : ℕ) {e : ℤ} {y : Chain M n} (hy : y ∈ (stage M n).L.degSubgroup e) :
    coverMap M n y ∈ (stageModule M n).deg e :=
  (stage M n).map.map_mem hy

theorem coverSec_mem (n : ℕ) {e : ℤ} {z : (stageModule M n).carrier}
    (hz : z ∈ (stageModule M n).deg e) : coverSec M n z ∈ (stage M n).L.degSubgroup e :=
  (stage M n).sec_mem hz

theorem coverSec_mem_scalarSpan (n : ℕ) (z : (stageModule M n).carrier) :
    coverSec M n z ∈ (stage M n).L.scalarSpan :=
  (stage M n).sec_mem_scalarSpan z

/-- The inclusion of a kernel in the cover before it. -/
noncomputable def incl (n : ℕ) : (stageModule M (n + 1)).carrier →+ Chain M n :=
  AddMonoidHom.mk' (fun z => z.1) fun _ _ => rfl

theorem map_incl (n : ℕ) (z : (stageModule M (n + 1)).carrier) :
    coverMap M n (incl M n z) = 0 :=
  z.2

theorem incl_d (n : ℕ) (z : (stageModule M (n + 1)).carrier) :
    incl M n ((stageModule M (n + 1)).d z) = coverD M n (incl M n z) :=
  rfl

theorem incl_smul (n : ℕ) (a : A.carrier) (z : (stageModule M (n + 1)).carrier) :
    incl M n (a • z) = a • incl M n z :=
  rfl

theorem incl_mem (n : ℕ) {e : ℤ} {z : (stageModule M (n + 1)).carrier}
    (hz : z ∈ (stageModule M (n + 1)).deg e) :
    incl M n z ∈ (stage M n).L.degSubgroup e :=
  hz

/-- The projection of a cover onto its kernel along the section. -/
noncomputable def proj (n : ℕ) : Chain M n →+ (stageModule M (n + 1)).carrier :=
  AddMonoidHom.mk'
    (fun y => ⟨y - coverSec M n (coverMap M n y), by
      change coverMap M n (y - coverSec M n (coverMap M n y)) = 0
      rw [map_sub, coverMap_sec, sub_self]⟩)
    fun x y => Subtype.ext (by
      change x + y - coverSec M n (coverMap M n (x + y)) =
        (x - coverSec M n (coverMap M n x)) + (y - coverSec M n (coverMap M n y))
      rw [map_add, map_add, add_sub_add_comm])

theorem incl_proj (n : ℕ) (y : Chain M n) :
    incl M n (proj M n y) = y - coverSec M n (coverMap M n y) :=
  rfl

theorem incl_injective (n : ℕ) : Function.Injective (incl M n) :=
  fun _ _ h => Subtype.ext h

theorem proj_incl (n : ℕ) (z : (stageModule M (n + 1)).carrier) :
    proj M n (incl M n z) = z :=
  incl_injective M n (by rw [incl_proj, map_incl, map_zero, sub_zero])

theorem proj_d (n : ℕ) (y : Chain M n) :
    proj M n (coverD M n y) = (stageModule M (n + 1)).d (proj M n y) :=
  incl_injective M n (by
    rw [incl_d, incl_proj, incl_proj, map_sub, coverSec_d, coverMap_d])

theorem proj_eq_zero (n : ℕ) {y : Chain M n} (hy : y ∈ (stage M n).L.scalarSpan) :
    proj M n y = 0 :=
  incl_injective M n (by rw [incl_proj, coverSec_map M n hy, sub_self, map_zero])

/-- The generators of the resolution. -/
abbrev Cell : Type u := Σ n : ℕ, (stage M n).L.basis

/-- The twisted embedding of the cover of a stage. -/
noncomputable def emb (n : ℕ) : Chain M n →+ (Cell M →₀ A.carrier) :=
  (Finsupp.mapDomain.addMonoidHom (Sigma.mk n)).comp ((stage M n).L.suspend n)

theorem emb_apply (n : ℕ) (x : Chain M n) :
    emb M n x = Finsupp.mapDomain (Sigma.mk n) ((stage M n).L.suspend n x) :=
  rfl

theorem emb_single (n : ℕ) (i : (stage M n).L.basis) (a : A.carrier) :
    emb M n (Finsupp.single i a) = Finsupp.single ⟨n, i⟩ (Twist.twistPow A n a) := by
  rw [emb_apply, suspend_single, Finsupp.mapDomain_single]

theorem emb_apply_self (n : ℕ) (x : Chain M n) (i : (stage M n).L.basis) :
    emb M n x ⟨n, i⟩ = Twist.twistPow A n (x i) := by
  rw [emb_apply, Finsupp.mapDomain_apply sigma_mk_injective]
  simp [suspend]

theorem emb_apply_ne (n : ℕ) (x : Chain M n) {j : Cell M} (h : j.1 ≠ n) :
    emb M n x j = 0 := by
  rw [emb_apply, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, rfl⟩
  exact h rfl

theorem emb_smul (n : ℕ) (a : A.carrier) (x : Chain M n) :
    emb M n (a • x) = Twist.twistPow A n a • emb M n x := by
  rw [emb_apply, suspend_smul, Finsupp.mapDomain_smul]
  rfl

/-- The component of the differential to the stage below. -/
noncomputable def down : ∀ n, Chain M n →+ (Cell M →₀ A.carrier)
  | 0 => 0
  | m + 1 => (emb M m).comp ((incl M m).comp (coverMap M (m + 1)).toAddMonoidHom)

theorem down_succ (m : ℕ) (y : Chain M (m + 1)) :
    down M (m + 1) y = emb M m (incl M m (coverMap M (m + 1) y)) :=
  rfl

theorem twistPow_add_two (m : ℤ) : Twist.twistPow A (m + 2) = Twist.twistPow A m := by
  simp only [Twist.twistPow, Int.even_add, even_two, iff_true]

theorem down_smul (n : ℕ) (a : A.carrier) (y : Chain M n) :
    down M n (a • y) = Twist.twistPow A (n + 1) a • down M n y := by
  cases n with
  | zero => exact (smul_zero _).symm
  | succ m =>
    rw [down_succ, down_succ, map_smul, incl_smul, emb_smul]
    rw [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by push_cast; ring, twistPow_add_two]

/-- The differential of a generator. -/
noncomputable def cellDiff : Cell M → (Cell M →₀ A.carrier)
  | ⟨n, i⟩ => ((n : ℤ).negOnePow : ℤ) • emb M n ((stage M n).L.differential i) +
      down M n (Finsupp.single i 1)

theorem cellDiff_mk (n : ℕ) (i : (stage M n).L.basis) :
    cellDiff M ⟨n, i⟩ = ((n : ℤ).negOnePow : ℤ) • emb M n ((stage M n).L.differential i) +
      down M n (Finsupp.single i 1) :=
  rfl

theorem extendD_emb (n : ℕ) (y : Chain M n) :
    extendD A (cellDiff M) (emb M n y) =
      ((n : ℤ).negOnePow : ℤ) • emb M n (coverD M n y) + down M n y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel
  | single i a =>
    have hg : down M n (Finsupp.single i a) =
        Twist.twistPow A (n + 1) a • down M n (Finsupp.single i 1) := by
      rw [← down_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hg, emb_single, extendD_single, extendD_single, map_add, emb_single, smul_add,
      Twist.d_twistPow, cellDiff_mk, smul_add, Twist.twist_twistPow, Twist.twist_eq_twistPow,
      Twist.twistPow_twistPow, emb_smul, Twist.twistPow_twistPow, Finsupp.smul_single,
      smul_comm (Twist.twistPow A ((n : ℤ) + 1) a) ((n : ℤ).negOnePow : ℤ), ← add_assoc]

theorem coverD_single_one (n : ℕ) (i : (stage M n).L.basis) :
    coverD M n (Finsupp.single i 1) = (stage M n).L.differential i :=
  (stage M n).L.d_gen i

theorem cellDiff_sq (j : Cell M) : extendD A (cellDiff M) (cellDiff M j) = 0 := by
  obtain ⟨n, i⟩ := j
  rw [cellDiff_mk, map_add, map_zsmul, extendD_emb, coverD, (stage M n).L.differential_sq,
    map_zero, smul_zero, zero_add]
  cases n with
  | zero => simp [down]
  | succ m =>
    have h0 : down M m (incl M m (coverMap M (m + 1) (Finsupp.single i 1))) = 0 := by
      cases m with
      | zero => rfl
      | succ l => rw [down_succ, map_incl, map_zero, map_zero]
    rw [down_succ, down_succ, extendD_emb, h0, add_zero, ← coverD_single_one, coverMap_d, incl_d,
      Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, neg_smul]
    exact neg_add_cancel _

theorem emb_mem (n : ℕ) {e : ℤ} {x : Chain M n}
    (hx : x ∈ (stage M n).L.degSubgroup e) (j : Cell M) :
    emb M n x j ∈ A.deg (e + n - ((stage M j.1).L.degree j.2 + j.1)) := by
  rcases eq_or_ne j.1 n with h | h
  · obtain ⟨m, i⟩ := j
    obtain rfl : m = n := h
    rw [emb_apply_self, add_sub_add_right_eq_sub]
    exact Twist.twistPow_mem _ (hx i)
  · rw [emb_apply_ne M n x h]
    exact zero_mem _

/-- The resolution. -/
noncomputable abbrev total : SemifreeModule A where
  basis := Cell M
  degree j := (stage M j.1).L.degree j.2 + j.1
  rank j := 2 * j.1 + (stage M j.1).L.rank j.2
  differential := cellDiff M
  differential_mem := by
    rintro ⟨n, i⟩ j
    rw [cellDiff_mk, Finsupp.add_apply, Finsupp.smul_apply]
    dsimp only
    refine add_mem (zsmul_mem ?_ _) ?_
    · have h := emb_mem M n (e := (stage M n).L.degree i - 1)
        (x := (stage M n).L.differential i) ((stage M n).L.differential_mem i) j
      rwa [sub_add_eq_add_sub] at h
    · cases n with
      | zero => exact zero_mem _
      | succ m =>
        have h := emb_mem M m (e := (stage M (m + 1)).L.degree i)
          (incl_mem M m (coverMap_mem M (m + 1) ((stage M (m + 1)).L.gen_mem i))) j
        rw [show (stage M (m + 1)).L.degree i + ((m + 1 : ℕ) : ℤ) - 1 =
          (stage M (m + 1)).L.degree i + (m : ℤ) by push_cast; ring]
        exact h
  rank_lt := by
    rintro ⟨n, i⟩ ⟨m, l⟩ h
    rw [cellDiff_mk, Finsupp.add_apply, Finsupp.smul_apply] at h
    dsimp only
    rcases eq_or_ne m n with rfl | hmn
    · have hdown : down M m (Finsupp.single i 1) ⟨m, l⟩ = 0 := by
        cases m with
        | zero => rfl
        | succ m => exact emb_apply_ne M m _ (Nat.succ_ne_self m)
      rw [hdown, add_zero, emb_apply_self] at h
      have := (stage M m).L.rank_lt i l fun e => h (by rw [e, map_zero, smul_zero])
      omega
    · rw [emb_apply_ne M n _ (j := ⟨m, l⟩) hmn, smul_zero, zero_add] at h
      cases n with
      | zero => exact absurd rfl h
      | succ n =>
        obtain rfl : m = n := by
          by_contra e
          exact h (emb_apply_ne M n _ e)
        have := (stage M m).rank_le_one l
        omega
  differential_sq := cellDiff_sq M

/-- The value of the resolution map on a generator. -/
noncomputable def value : Cell M → M.carrier
  | ⟨0, i⟩ => coverMap M 0 (Finsupp.single i 1)
  | ⟨_ + 1, _⟩ => 0

/-- The resolution map, on combinations of generators. -/
noncomputable abbrev valueMap : (Cell M →₀ A.carrier) →ₗ[A.carrier] M.carrier :=
  Finsupp.linearCombination A.carrier (value M)

theorem valueMap_emb_zero (y : Chain M 0) : valueMap M (emb M 0 y) = coverMap M 0 y := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]; rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    rfl
  | single i a =>
    rw [emb_single, valueMap, Finsupp.linearCombination_single,
      show Twist.twistPow A ((0 : ℕ) : ℤ) a = a by simp [Twist.twistPow]]
    refine ((coverMap M 0).map_smul a (Finsupp.single i 1)).symm.trans (congrArg _ ?_)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem valueMap_emb_succ (n : ℕ) (y : Chain M (n + 1)) :
    valueMap M (emb M (n + 1) y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single i a =>
    rw [emb_single, valueMap, Finsupp.linearCombination_single]
    exact smul_zero _

/-- The resolution map. -/
noncomputable def totalMap : (total M).toDGModule ⟶ M :=
  (total M).lift (value M)
    (by
      rintro ⟨_ | n, i⟩
      · dsimp only
        rw [Nat.cast_zero, add_zero]
        exact coverMap_mem M 0 ((stage M 0).L.gen_mem i)
      · exact zero_mem _)
    (by
      rintro ⟨_ | n, i⟩
      · change M.d (coverMap M 0 (Finsupp.single i 1)) = valueMap M (cellDiff M ⟨0, i⟩)
        rw [cellDiff_mk, map_add, map_zsmul, valueMap_emb_zero, ← coverD_single_one, coverMap_d,
          show down M 0 = 0 from rfl, AddMonoidHom.zero_apply, map_zero, add_zero, Nat.cast_zero,
          Int.negOnePow_zero, Units.val_one]
        exact (one_zsmul _).symm
      · change M.d 0 = valueMap M (cellDiff M ⟨n + 1, i⟩)
        rw [map_zero, cellDiff_mk, map_add, map_zsmul, valueMap_emb_succ, smul_zero, zero_add,
          down_succ]
        cases n with
        | zero => rw [valueMap_emb_zero]; exact (map_incl M 0 _).symm
        | succ n => rw [valueMap_emb_succ])

/-- The homotopy on a stage. -/
noncomputable def stageHomotopy (n : ℕ) : Chain M n →+ (Cell M →₀ A.carrier) :=
  (emb M (n + 1)).comp ((coverSec M (n + 1)).comp (proj M n))

theorem stageHomotopy_apply (n : ℕ) (y : Chain M n) :
    stageHomotopy M n y = emb M (n + 1) (coverSec M (n + 1) (proj M n y)) :=
  rfl

/-- The homotopy. -/
noncomputable def homotopy : (Cell M →₀ A.carrier) →+ (Cell M →₀ A.carrier) :=
  Finsupp.liftAddHom fun j => (stageHomotopy M j.1).comp
    ((Finsupp.singleAddHom j.2).comp (Twist.twistPow A j.1))

theorem homotopy_single (n : ℕ) (i : (stage M n).L.basis) (a : A.carrier) :
    homotopy M (Finsupp.single ⟨n, i⟩ a) =
      stageHomotopy M n (Finsupp.single i (Twist.twistPow A n a)) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem homotopy_emb (n : ℕ) (y : Chain M n) :
    homotopy M (emb M n y) = stageHomotopy M n y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a => rw [emb_single, homotopy_single, Twist.twistPow_twistPow_self]

/-- Every element is a sum of elements of the stages. -/
theorem induction_on_emb {C : (Cell M →₀ A.carrier) → Prop} (x : Cell M →₀ A.carrier)
    (h₀ : C 0) (hadd : ∀ y z, C y → C z → C (y + z))
    (h : ∀ n y, C (emb M n y)) : C x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h₀
  | add y z hy hz => exact hadd y z hy hz
  | single j a =>
    obtain ⟨n, i⟩ := j
    have := h n (Finsupp.single i (Twist.twistPow A n a))
    rwa [emb_single, Twist.twistPow_twistPow_self] at this

theorem emb_mem_scalarSpan (n : ℕ) {x : Chain M n} (hx : x ∈ (stage M n).L.scalarSpan) :
    emb M n x ∈ (total M).scalarSpan := by
  rintro (⟨m, i⟩ : Cell M)
  show emb M n x ⟨m, i⟩ ∈ _
  rcases eq_or_ne m n with rfl | h
  · obtain ⟨c, hc⟩ := hx i
    refine ⟨c, ?_⟩
    rw [emb_apply_self, show x i = algebraMap k A.carrier c from hc.symm,
      Twist.twistPow_apply _ (SetLike.algebraMap_mem_graded A.deg c), mul_zero,
      Int.negOnePow_zero, Units.val_one, one_smul]
  · rw [emb_apply_ne M n x (j := ⟨m, i⟩) h]
    exact zero_mem _

theorem homotopy_mem_scalarSpan (x : Cell M →₀ A.carrier) :
    homotopy M x ∈ (total M).scalarSpan := by
  refine induction_on_emb M (C := fun x => homotopy M x ∈ (total M).scalarSpan) x ?_
    (fun y z hy hz => ?_) fun n y => ?_
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hy hz
  · rw [homotopy_emb, stageHomotopy_apply]
    exact emb_mem_scalarSpan M (n + 1) (coverSec_mem_scalarSpan M (n + 1) _)

theorem valueMap_homotopy (x : Cell M →₀ A.carrier) : valueMap M (homotopy M x) = 0 := by
  refine induction_on_emb M (C := fun x => valueMap M (homotopy M x) = 0) x ?_
    (fun y z hy hz => ?_) fun n y => ?_
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hy, hz, add_zero]
  · rw [homotopy_emb, stageHomotopy_apply, valueMap_emb_succ]

theorem d_homotopy (x : Cell M →₀ A.carrier) :
    extendD A (cellDiff M) (homotopy M x) + homotopy M (extendD A (cellDiff M) x) =
      x - emb M 0 (coverSec M 0 (valueMap M x)) := by
  refine induction_on_emb M (C := fun x => extendD A (cellDiff M) (homotopy M x) +
    homotopy M (extendD A (cellDiff M) x) = x - emb M 0 (coverSec M 0 (valueMap M x))) x ?_
    (fun y z hy hz => ?_) fun n y => ?_
  · simp only [map_zero, add_zero]
    rw [show coverSec M 0 (0 : M.carrier) = 0 from map_zero (coverSec M 0), map_zero, sub_zero]
  · rw [map_add (valueMap M), show coverSec M 0 (valueMap M y + valueMap M z) =
      coverSec M 0 (valueMap M y) + coverSec M 0 (valueMap M z) from
      map_add (coverSec M 0) (valueMap M y) (valueMap M z)]
    simp only [map_add]
    rw [add_add_add_comm, hy, hz, add_sub_add_comm]
  · have key : extendD A (cellDiff M) (homotopy M (emb M n y)) +
        homotopy M (extendD A (cellDiff M) (emb M n y)) =
          emb M n (y - coverSec M n (coverMap M n y)) + homotopy M (down M n y) := by
      rw [extendD_emb, map_add (homotopy M), map_zsmul, homotopy_emb, homotopy_emb,
        stageHomotopy_apply, stageHomotopy_apply, extendD_emb, down_succ, coverMap_sec, incl_proj,
        coverSec_d, ← proj_d, Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, neg_smul]
      abel
    rw [key]
    cases n with
    | zero =>
      rw [valueMap_emb_zero, show down M 0 = 0 from rfl, AddMonoidHom.zero_apply, map_zero,
        add_zero, map_sub]
    | succ m =>
      rw [valueMap_emb_succ, down_succ, homotopy_emb, stageHomotopy_apply, proj_incl, map_sub,
        sub_add_cancel, show coverSec M 0 (0 : M.carrier) = 0 from map_zero (coverSec M 0),
        map_zero, sub_zero]

theorem homotopy_mem {e : ℤ} {x : Cell M →₀ A.carrier} (hx : x ∈ (total M).degSubgroup e) :
    homotopy M x ∈ (total M).degSubgroup (e + 1) := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine sum_mem ?_
  rintro ⟨n, i⟩ -
  rw [homotopy_single, stageHomotopy_apply]
  have h1 : Finsupp.single i (Twist.twistPow A n (x ⟨n, i⟩)) ∈
      (stage M n).L.degSubgroup (e - n) := by
    refine (stage M n).L.single_mem (Twist.twistPow_mem _ (hx ⟨n, i⟩)) ?_
    dsimp only
    ring
  have h2 : proj M n (Finsupp.single i (Twist.twistPow A n (x ⟨n, i⟩))) ∈
      (stageModule M (n + 1)).deg (e - n) :=
    sub_mem (H := (stage M n).L.degSubgroup (e - n)) h1
      (coverSec_mem M n (coverMap_mem M n h1))
  intro (j : Cell M)
  have h3 := emb_mem M (n + 1) (coverSec_mem M (n + 1) h2) j
  rw [show e - (n : ℤ) + ((n + 1 : ℕ) : ℤ) = e + 1 by push_cast; ring] at h3
  exact h3

theorem homotopy_eq_zero {x : Cell M →₀ A.carrier} (hx : x ∈ (total M).scalarSpan) :
    homotopy M x = 0 := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨n, i⟩ -
  rw [homotopy_single, stageHomotopy_apply]
  obtain ⟨c, hc⟩ := hx ⟨n, i⟩
  rw [show x ⟨n, i⟩ = algebraMap k A.carrier c from hc.symm,
    Twist.twistPow_apply _ (SetLike.algebraMap_mem_graded A.deg c), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul, proj_eq_zero M n ((stage M n).L.single_algebraMap_mem_scalarSpan i c),
    map_zero, map_zero]

end BarTower

open BarTower in
/-- Over a field every dg module has a contracted resolution. -/
theorem exists_contractedResolution {k : Type v} [Field k] {A : DGAlgCat.{u} k}
    (M : DGModule A) : Nonempty (ContractedResolution M) :=
  ⟨{ Q := total M
     map := totalMap M
     sec := (emb M 0).comp (coverSec M 0)
     sec_mem := fun {n x} hx (j : Cell M) => by
       have h := emb_mem M 0 (coverSec_mem M 0 (e := n) (z := x) hx) j
       rwa [Nat.cast_zero, add_zero] at h
     d_sec := fun x => by
       refine (extendD_emb M 0 _).trans ?_
       rw [show down M 0 = 0 from rfl, AddMonoidHom.zero_apply, add_zero, Nat.cast_zero,
         Int.negOnePow_zero, Units.val_one, one_smul]
       exact congrArg (emb M 0) (coverSec_d M 0 x)
     sec_mem_scalarSpan := fun x => emb_mem_scalarSpan M 0 (coverSec_mem_scalarSpan M 0 x)
     map_sec := fun x => (valueMap_emb_zero M _).trans (coverMap_sec M 0 x)
     homotopy := homotopy M
     homotopy_mem := homotopy_mem M
     homotopy_mem_scalarSpan := homotopy_mem_scalarSpan M
     homotopy_eq_zero := homotopy_eq_zero M
     map_homotopy := valueMap_homotopy M
     d_homotopy := d_homotopy M }⟩

end DerivedGeometry
