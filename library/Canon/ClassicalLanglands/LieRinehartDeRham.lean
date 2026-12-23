import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic.Abel

/-!
# The de Rham differential of a module with a flat connection over a Lie–Rinehart ring

For a Lie–Rinehart ring `(A, L)` and an `A`-module `N` on which `L` acts by a flat connection,
the `A`-multilinear alternating forms on `L` with values in `N` carry the Chevalley–Eilenberg
differential. It is built here by Cartan's formula `ι_x d = L_x - d ι_x`.
-/

universe u v w

open Matrix (vecCons)

namespace AlternatingMap

variable {A : Type u} [CommRing A] {L : Type v} [AddCommGroup L] [Module A L]
  {N : Type w} [AddCommGroup N] [Module A N] {p : ℕ}

/-- An alternating form whose contraction with `x` vanishes is zero on every tuple with an entry
equal to `x`. -/
theorem eq_zero_of_curryLeft_eq_zero {θ : L [⋀^Fin (p + 1)]→ₗ[A] N} {x : L}
    (h : θ.curryLeft x = 0) {v : Fin (p + 1) → L} {j : Fin (p + 1)} (hj : v j = x) : θ v = 0 := by
  classical
  have h0 : θ (v ∘ Equiv.swap 0 j) = 0 := by
    rw [← Fin.cons_self_tail (v ∘ Equiv.swap 0 j)]
    simp only [Function.comp_apply, Equiv.swap_apply_left, hj]
    exact DFunLike.congr_fun h _
  rcases eq_or_ne 0 j with rfl | hne
  · simpa using h0
  · rw [θ.map_swap _ hne] at h0
    exact neg_eq_zero.1 h0

/-- A linear family `φ` of alternating `p`-forms with `φ x (v) = 0` whenever some entry of `v` is
`x`, read as an alternating `(p + 1)`-form `v ↦ φ (v 0) (tail v)`. -/
def uncurryLeft' (φ : L →ₗ[A] L [⋀^Fin p]→ₗ[A] N)
    (h : ∀ (x : L) (v : Fin p → L) (j : Fin p), v j = x → φ x v = 0) :
    L [⋀^Fin (p + 1)]→ₗ[A] N where
  __ := LinearMap.uncurryLeft
    ({ toFun := fun x => (φ x).toMultilinearMap
       map_add' := fun x y => by rw [map_add]; rfl
       map_smul' := fun a x => by rw [map_smul]; rfl } :
      L →ₗ[A] MultilinearMap A (fun _ : Fin p => L) N)
  map_eq_zero_of_eq' v i j hv hij := by
    show φ (v 0) (Fin.tail v) = 0
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hij.symm
      exact h _ _ j' hv.symm
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact h _ _ i' hv
      · exact (φ (v 0)).map_eq_zero_of_eq _ hv fun e => hij (congrArg Fin.succ e)

@[simp]
theorem curryLeft_uncurryLeft' (φ : L →ₗ[A] L [⋀^Fin p]→ₗ[A] N)
    (h : ∀ (x : L) (v : Fin p → L) (j : Fin p), v j = x → φ x v = 0) (x : L) :
    (uncurryLeft' φ h).curryLeft x = φ x := by
  ext v
  show φ (Fin.cons (α := fun _ => L) x v 0) (Fin.tail (Fin.cons (α := fun _ => L) x v)) = φ x v
  rw [Fin.cons_zero, Fin.tail_cons]

theorem ext_curryLeft {θ θ' : L [⋀^Fin (p + 1)]→ₗ[A] N}
    (h : ∀ x, θ.curryLeft x = θ'.curryLeft x) : θ = θ' := by
  ext v
  rw [← Fin.cons_self_tail v]
  exact DFunLike.congr_fun (h (v 0)) (Fin.tail v)

theorem curryLeft_sub (θ θ' : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    (θ - θ').curryLeft = θ.curryLeft - θ'.curryLeft := rfl

theorem curryLeft_neg (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) : (-θ).curryLeft = -θ.curryLeft := rfl

end AlternatingMap

open AlternatingMap

namespace ClassicalLanglands

variable (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L] [LieRingModule L A]

/-- An `A`-module `N` with an action of `L` is a flat connection over the Lie–Rinehart ring
`(A, L)`: the action is `A`-linear in `L` and satisfies the Leibniz rule through the anchor.
Flatness is that `L` acts as a Lie ring. See more: standard textbooks -/
class IsFlatConnection [LieRinehartRing A L] (N : Type w) [AddCommGroup N] [Module A N]
    [LieRingModule L N] : Prop where
  smul_lie (a : A) (x : L) (n : N) : ⁅a • x, n⁆ = a • ⁅x, n⁆
  lie_smul (x : L) (a : A) (n : N) : ⁅x, a • n⁆ = ⁅x, a⁆ • n + a • ⁅x, n⁆

variable [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

namespace DeRhamForm

variable {A L}

/-- Forms of degree zero are elements of `N`. -/
abbrev ofElem (n : N) : L [⋀^Fin 0]→ₗ[A] N := AlternatingMap.constOfIsEmpty A L (Fin 0) n

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
theorem ext_zero {θ θ' : L [⋀^Fin 0]→ₗ[A] N} (h : θ ![] = θ' ![]) : θ = θ' :=
  AlternatingMap.ext fun v => by rwa [Subsingleton.elim v ![]]

/-- A Lie derivative in degree `p`: additive operators `θ ↦ L_x θ` on `p`-forms with the Leibniz
rule, such that `L_x ι_y θ` and `ι_[x,y] θ` agree on the tuples containing `y`; the latter makes
the next degree alternating. -/
abbrev LieDerivData (L : Type v) [LieRing L] [Module A L] [LieRingModule L A] (p : ℕ) :
    Type (max v w) :=
  { op : L → (L [⋀^Fin p]→ₗ[A] N) →+ (L [⋀^Fin p]→ₗ[A] N) //
    (∀ (x : L) (a : A) (θ : L [⋀^Fin p]→ₗ[A] N), op x (a • θ) = ⁅x, a⁆ • θ + a • op x θ) ∧
    ∀ (x y : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin p → L) (j : Fin p),
      v j = y → op x (θ.curryLeft y) v = θ.curryLeft ⁅x, y⁆ v }

/-- The Lie derivatives in degree zero. -/
noncomputable def lieDerivDataZero : LieDerivData (A := A) (N := N) L 0 :=
  ⟨fun x => AddMonoidHom.mk' (fun θ => ofElem ⁅x, θ ![]⁆) fun θ θ' => ext_zero (by simp),
    fun x a θ => ext_zero (by simp [IsFlatConnection.lie_smul]),
    fun _ _ _ _ j => j.elim0⟩

/-- The Lie derivatives in degree `p + 1` from that in degree `p`. -/
noncomputable def lieDerivDataSucc {p : ℕ} (D : LieDerivData (A := A) (N := N) L p) : LieDerivData (A := A) (N := N) L (p + 1) :=
  let φ (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) : L →ₗ[A] L [⋀^Fin p]→ₗ[A] N :=
    { toFun := fun y => D.1 x (θ.curryLeft y) - θ.curryLeft ⁅x, y⁆
      map_add' := fun y y' => by simp only [_root_.map_add, lie_add]; abel
      map_smul' := fun a y => by
        simp only [_root_.map_smul, D.2.1, LieRinehartRing.leibniz_smul_right,
          _root_.map_add, RingHom.id_apply, smul_sub]
        abel }
  have hφ : ∀ x θ y (v : Fin p → L) (j : Fin p), v j = y → φ x θ y v = 0 :=
    fun x θ y v j hj => sub_eq_zero.2 (D.2.2 x y θ v j hj)
  ⟨fun x => AddMonoidHom.mk' (fun θ => uncurryLeft' (φ x θ) (hφ x θ)) fun θ θ' =>
      ext_curryLeft fun y => by
        simp only [curryLeft_uncurryLeft', curryLeft_add, LinearMap.add_apply, φ,
          LinearMap.coe_mk, AddHom.coe_mk, _root_.map_add]
        abel,
    fun x a θ => ext_curryLeft fun y => by
      simp only [AddMonoidHom.mk'_apply, curryLeft_uncurryLeft', curryLeft_add, curryLeft_smul,
        LinearMap.add_apply, LinearMap.smul_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        D.2.1, smul_sub]
      abel,
    fun x y θ v j hj => by
      refine sub_eq_zero.1 (eq_zero_of_curryLeft_eq_zero
        (θ := uncurryLeft' (φ x (θ.curryLeft y)) (hφ x _) - θ.curryLeft ⁅x, y⁆) ?_ hj)
      have hs : (θ.curryLeft ⁅x, y⁆).curryLeft y = -((θ.curryLeft y).curryLeft ⁅x, y⁆) := by
        have := θ.curryLeft_same (⁅x, y⁆ + y)
        simp only [_root_.map_add, curryLeft_add, LinearMap.add_apply, curryLeft_same, zero_add,
          add_zero] at this
        exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at this)
      simp only [curryLeft_sub, LinearMap.sub_apply, curryLeft_uncurryLeft', φ,
        LinearMap.coe_mk, AddHom.coe_mk, curryLeft_same, _root_.map_zero, zero_sub, hs,
        sub_neg_eq_add, neg_add_cancel]⟩

/-- The Lie derivatives in every degree, by `ι_y L_x = L_x ι_y - ι_[x,y]`. -/
noncomputable def lieDerivData : ∀ p : ℕ, LieDerivData (A := A) (N := N) L p
  | 0 => lieDerivDataZero
  | p + 1 => lieDerivDataSucc (lieDerivData p)

/-- The Lie derivative `L_x` on `p`-forms with values in a module with flat connection.
See more: standard textbooks -/
noncomputable def lieDeriv (p : ℕ) (x : L) :
    (L [⋀^Fin p]→ₗ[A] N) →+ (L [⋀^Fin p]→ₗ[A] N) :=
  (lieDerivData p).1 x

theorem lieDeriv_zero_apply (x : L) (θ : L [⋀^Fin 0]→ₗ[A] N) :
    lieDeriv 0 x θ ![] = ⁅x, θ ![]⁆ := by
  show (lieDerivDataZero (A := A) (N := N)).1 x θ ![] = _
  rfl

theorem lieDeriv_smul (p : ℕ) (x : L) (a : A) (θ : L [⋀^Fin p]→ₗ[A] N) :
    lieDeriv p x (a • θ) = ⁅x, a⁆ • θ + a • lieDeriv p x θ :=
  (lieDerivData p).2.1 x a θ

theorem curryLeft_lieDeriv (p : ℕ) (x y : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    (lieDeriv (p + 1) x θ).curryLeft y =
      lieDeriv p x (θ.curryLeft y) - θ.curryLeft ⁅x, y⁆ := by
  show ((lieDerivDataSucc (lieDerivData p)).1 x θ).curryLeft y = _
  simp only [lieDerivDataSucc, AddMonoidHom.mk'_apply, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_uncurryLeft']
  rfl

theorem lieDeriv_add_left : ∀ (p : ℕ) (x y : L) (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv p (x + y) θ = lieDeriv p x θ + lieDeriv p y θ
  | 0, x, y, θ => ext_zero (by simp [lieDeriv_zero_apply])
  | p + 1, x, y, θ => ext_curryLeft fun z => by
      simp only [curryLeft_lieDeriv, curryLeft_add, LinearMap.add_apply, lieDeriv_add_left p,
        add_lie, map_add]
      abel

theorem lieDeriv_lie : ∀ (p : ℕ) (x y : L) (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv p ⁅x, y⁆ θ = lieDeriv p x (lieDeriv p y θ) - lieDeriv p y (lieDeriv p x θ) := by
  intro p
  induction p with
  | zero => exact fun x y θ => ext_zero (by simp [lieDeriv_zero_apply, lie_lie])
  | succ p ih =>
    refine fun x y θ => ext_curryLeft fun z => ?_
    simp only [curryLeft_lieDeriv, curryLeft_sub, LinearMap.sub_apply, _root_.map_sub, ih, lie_lie]
    abel

/-- The map `θ ↦ da ∧ θ` on forms, recursively `ι_x (da ∧ θ) = x(a) θ - da ∧ ι_x θ`. -/
abbrev WedgeData (a : A) (p : ℕ) : Type (max v w) :=
  { op : (L [⋀^Fin p]→ₗ[A] N) →ₗ[A] (L [⋀^Fin (p + 1)]→ₗ[A] N) //
    ∀ (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 1) → L) (j : Fin (p + 1)),
      v j = x → op (θ.curryLeft x) v = ⁅x, a⁆ • θ v }

/-- The operators `θ ↦ da ∧ θ` in degree zero. -/
noncomputable def wedgeDataZero (a : A) : WedgeData (A := A) (L := L) (N := N) a 0 :=
  let φ (θ : L [⋀^Fin 0]→ₗ[A] N) : L →ₗ[A] L [⋀^Fin 0]→ₗ[A] N :=
    { toFun := fun x => ⁅x, a⁆ • θ
      map_add' := fun x y => by rw [add_lie, add_smul]
      map_smul' := fun b x => by
        rw [LieRinehartRing.lie_smul_eq_mul, mul_smul, RingHom.id_apply] }
  have hφ : ∀ θ x (v : Fin 0 → L) (j : Fin 0), v j = x → φ θ x v = 0 := fun _ _ _ j => j.elim0
  ⟨{ toFun := fun θ => uncurryLeft' (φ θ) (hφ θ)
     map_add' := fun θ θ' => ext_curryLeft fun x => by
       simp only [curryLeft_uncurryLeft', curryLeft_add, LinearMap.add_apply, φ,
         LinearMap.coe_mk, AddHom.coe_mk, smul_add]
     map_smul' := fun b θ => ext_curryLeft fun x => by
       simp only [curryLeft_uncurryLeft', curryLeft_smul, LinearMap.smul_apply, φ,
         LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_comm b] },
    fun x θ v j hj => by
      refine sub_eq_zero.1 (eq_zero_of_curryLeft_eq_zero
        (θ := uncurryLeft' (φ (θ.curryLeft x)) (hφ _) - ⁅x, a⁆ • θ) ?_ hj)
      simp only [curryLeft_sub, LinearMap.sub_apply, curryLeft_uncurryLeft', φ,
        LinearMap.coe_mk, AddHom.coe_mk, curryLeft_smul, LinearMap.smul_apply, sub_self]⟩

/-- The operators `θ ↦ da ∧ θ` in degree `p + 1` from that in degree `p`. -/
noncomputable def wedgeDataSucc {a : A} {p : ℕ} (D : WedgeData (A := A) (L := L) (N := N) a p) : WedgeData (A := A) (L := L) (N := N) a (p + 1) :=
  let φ (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) : L →ₗ[A] L [⋀^Fin (p + 1)]→ₗ[A] N :=
    { toFun := fun x => ⁅x, a⁆ • θ - D.1 (θ.curryLeft x)
      map_add' := fun x y => by
        rw [add_lie, add_smul, _root_.map_add, _root_.map_add]; abel
      map_smul' := fun b x => by
        rw [LieRinehartRing.lie_smul_eq_mul, mul_smul, _root_.map_smul, _root_.map_smul,
          RingHom.id_apply, smul_sub] }
  have hφ : ∀ θ x (v : Fin (p + 1) → L) (j : Fin (p + 1)), v j = x → φ θ x v = 0 :=
    fun θ x v j hj => sub_eq_zero.2 (D.2 x θ v j hj).symm
  ⟨{ toFun := fun θ => uncurryLeft' (φ θ) (hφ θ)
     map_add' := fun θ θ' => ext_curryLeft fun x => by
       simp only [curryLeft_uncurryLeft', curryLeft_add, LinearMap.add_apply, φ,
         LinearMap.coe_mk, AddHom.coe_mk, smul_add, _root_.map_add]
       abel
     map_smul' := fun b θ => ext_curryLeft fun x => by
       simp only [curryLeft_uncurryLeft', curryLeft_smul, LinearMap.smul_apply, φ,
         LinearMap.coe_mk, AddHom.coe_mk, _root_.map_smul, RingHom.id_apply, smul_sub,
         smul_comm b] },
    fun x θ v j hj => by
      refine sub_eq_zero.1 (eq_zero_of_curryLeft_eq_zero
        (θ := uncurryLeft' (φ (θ.curryLeft x)) (hφ _) - ⁅x, a⁆ • θ) ?_ hj)
      simp only [curryLeft_sub, LinearMap.sub_apply, curryLeft_uncurryLeft', φ,
        LinearMap.coe_mk, AddHom.coe_mk, curryLeft_same, curryLeft_smul, LinearMap.smul_apply,
        _root_.map_zero, sub_zero, sub_self]⟩

/-- The operators `θ ↦ da ∧ θ` in every degree. -/
noncomputable def wedgeData (a : A) : ∀ p : ℕ, WedgeData (A := A) (L := L) (N := N) a p
  | 0 => wedgeDataZero a
  | p + 1 => wedgeDataSucc (wedgeData a p)

/-- `θ ↦ da ∧ θ`. -/
noncomputable def wedgeD (a : A) (p : ℕ) :
    (L [⋀^Fin p]→ₗ[A] N) →ₗ[A] (L [⋀^Fin (p + 1)]→ₗ[A] N) :=
  (wedgeData a p).1

omit [LieRingModule L N] [IsFlatConnection A L N] in
theorem curryLeft_wedgeD_zero (a : A) (x : L) (θ : L [⋀^Fin 0]→ₗ[A] N) :
    (wedgeD a 0 θ).curryLeft x = ⁅x, a⁆ • θ := by
  show ((wedgeDataZero a).1 θ).curryLeft x = _
  simp only [wedgeDataZero, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_uncurryLeft']

omit [LieRingModule L N] [IsFlatConnection A L N] in
theorem curryLeft_wedgeD (a : A) (p : ℕ) (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    (wedgeD a (p + 1) θ).curryLeft x = ⁅x, a⁆ • θ - wedgeD a p (θ.curryLeft x) := by
  show ((wedgeDataSucc (wedgeData a p)).1 θ).curryLeft x = _
  simp only [wedgeDataSucc, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_uncurryLeft']
  rfl

omit [LieRingModule L N] [IsFlatConnection A L N] in
theorem lie_smul_left (a : A) (x y : L) : ⁅a • x, y⁆ = a • ⁅x, y⁆ - ⁅y, a⁆ • x := by
  rw [← lie_skew, LieRinehartRing.leibniz_smul_right, ← lie_skew x y, smul_neg]
  abel

theorem lieDeriv_smul_left : ∀ (p : ℕ) (a : A) (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N),
    lieDeriv (p + 1) (a • x) θ = a • lieDeriv (p + 1) x θ + wedgeD a p (θ.curryLeft x)
  | 0, a, x, θ => ext_curryLeft fun y => by
      have h0 : lieDeriv 0 (a • x) (θ.curryLeft y) = a • lieDeriv 0 x (θ.curryLeft y) :=
        ext_zero (by simp only [lieDeriv_zero_apply, AlternatingMap.smul_apply,
          IsFlatConnection.smul_lie])
      simp only [curryLeft_lieDeriv, curryLeft_add, curryLeft_smul, LinearMap.add_apply,
        LinearMap.smul_apply, curryLeft_wedgeD_zero, h0, lie_smul_left, _root_.map_sub,
        _root_.map_smul, smul_sub]
      abel
  | p + 1, a, x, θ => ext_curryLeft fun y => by
      have hs : (θ.curryLeft x).curryLeft y = -((θ.curryLeft y).curryLeft x) := by
        have := θ.curryLeft_same (x + y)
        simp only [_root_.map_add, curryLeft_add, LinearMap.add_apply, curryLeft_same, zero_add,
          add_zero] at this
        exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at this)
      simp only [curryLeft_lieDeriv, curryLeft_add, curryLeft_smul, LinearMap.add_apply,
        LinearMap.smul_apply, curryLeft_wedgeD, lieDeriv_smul_left p, lie_smul_left,
        _root_.map_sub, _root_.map_smul, hs, _root_.map_neg, smul_sub, sub_neg_eq_add]
      abel

/-- The differential in degree `p`, with the rule `d(aθ) = da ∧ θ + a dθ`. -/
abbrev DiffData (L : Type v) [LieRing L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] (p : ℕ) : Type (max v w) :=
  { op : (L [⋀^Fin p]→ₗ[A] N) →+ (L [⋀^Fin (p + 1)]→ₗ[A] N) //
    (∀ (a : A) (θ : L [⋀^Fin p]→ₗ[A] N), op (a • θ) = wedgeD a p θ + a • op θ) ∧
    ∀ (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 1) → L) (j : Fin (p + 1)),
      v j = x → op (θ.curryLeft x) v = lieDeriv (p + 1) x θ v }

/-- The differentials in degree zero. -/
noncomputable def diffDataZero : DiffData (A := A) (N := N) L 0 :=
  let φ (θ : L [⋀^Fin 0]→ₗ[A] N) : L →ₗ[A] L [⋀^Fin 0]→ₗ[A] N :=
    { toFun := fun x => lieDeriv 0 x θ
      map_add' := fun x y => lieDeriv_add_left 0 x y θ
      map_smul' := fun a x => ext_zero (by
        simp only [lieDeriv_zero_apply, IsFlatConnection.smul_lie, AlternatingMap.smul_apply,
          RingHom.id_apply]) }
  have hφ : ∀ θ x (v : Fin 0 → L) (j : Fin 0), v j = x → φ θ x v = 0 := fun _ _ _ j => j.elim0
  ⟨AddMonoidHom.mk' (fun θ => uncurryLeft' (φ θ) (hφ θ)) fun θ θ' =>
      ext_curryLeft fun x => by
        simp only [curryLeft_uncurryLeft', curryLeft_add, LinearMap.add_apply, φ,
          LinearMap.coe_mk, AddHom.coe_mk, _root_.map_add],
    fun a θ => ext_curryLeft fun x => by
      simp only [AddMonoidHom.mk'_apply, curryLeft_uncurryLeft', curryLeft_add, curryLeft_smul,
        LinearMap.add_apply, LinearMap.smul_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        curryLeft_wedgeD_zero, lieDeriv_smul],
    fun x θ v j hj => by
      refine sub_eq_zero.1 (eq_zero_of_curryLeft_eq_zero
        (θ := uncurryLeft' (φ (θ.curryLeft x)) (hφ _) - lieDeriv 1 x θ) ?_ hj)
      simp only [curryLeft_sub, LinearMap.sub_apply, curryLeft_uncurryLeft', φ,
        LinearMap.coe_mk, AddHom.coe_mk, curryLeft_lieDeriv, lie_self, _root_.map_zero,
        sub_zero, sub_self]⟩

/-- The differentials in degree `p + 1` from that in degree `p`. -/
noncomputable def diffDataSucc {p : ℕ} (D : DiffData (A := A) (N := N) L p) : DiffData (A := A) (N := N) L (p + 1) :=
  let φ (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) : L →ₗ[A] L [⋀^Fin (p + 1)]→ₗ[A] N :=
    { toFun := fun x => lieDeriv (p + 1) x θ - D.1 (θ.curryLeft x)
      map_add' := fun x y => by
        rw [lieDeriv_add_left, _root_.map_add, _root_.map_add]; abel
      map_smul' := fun a x => by
        rw [lieDeriv_smul_left, _root_.map_smul, D.2.1, RingHom.id_apply, smul_sub]
        abel }
  have hφ : ∀ θ x (v : Fin (p + 1) → L) (j : Fin (p + 1)), v j = x → φ θ x v = 0 :=
    fun θ x v j hj => sub_eq_zero.2 (D.2.2 x θ v j hj).symm
  ⟨AddMonoidHom.mk' (fun θ => uncurryLeft' (φ θ) (hφ θ)) fun θ θ' =>
      ext_curryLeft fun x => by
        simp only [curryLeft_uncurryLeft', curryLeft_add, LinearMap.add_apply, φ,
          LinearMap.coe_mk, AddHom.coe_mk, _root_.map_add]
        abel,
    fun a θ => ext_curryLeft fun x => by
      simp only [AddMonoidHom.mk'_apply, curryLeft_uncurryLeft', curryLeft_add, curryLeft_smul,
        LinearMap.add_apply, LinearMap.smul_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        lieDeriv_smul, D.2.1, curryLeft_wedgeD, smul_sub]
      abel,
    fun x θ v j hj => by
      refine sub_eq_zero.1 (eq_zero_of_curryLeft_eq_zero
        (θ := uncurryLeft' (φ (θ.curryLeft x)) (hφ _) - lieDeriv (p + 2) x θ) ?_ hj)
      simp only [curryLeft_sub, LinearMap.sub_apply, curryLeft_uncurryLeft', φ,
        LinearMap.coe_mk, AddHom.coe_mk, curryLeft_lieDeriv, curryLeft_same, lie_self,
        _root_.map_zero, sub_zero, sub_self]⟩

/-- The differentials in every degree, by `ι_x d = L_x - d ι_x`. -/
noncomputable def diffData : ∀ p : ℕ, DiffData (A := A) (N := N) L p
  | 0 => diffDataZero
  | p + 1 => diffDataSucc (diffData p)

/-- The de Rham differential on forms on `L` with values in a flat connection `N`:
`(dθ)(x) = ⁅x, θ⁆` in degree zero and `ι_x d = L_x - d ι_x`. See more: standard textbooks -/
noncomputable def diff (p : ℕ) : (L [⋀^Fin p]→ₗ[A] N) →+ (L [⋀^Fin (p + 1)]→ₗ[A] N) :=
  (diffData p).1

theorem curryLeft_diff_zero (x : L) (θ : L [⋀^Fin 0]→ₗ[A] N) :
    (diff 0 θ).curryLeft x = lieDeriv 0 x θ := by
  show ((diffDataZero (A := A) (N := N)).1 θ).curryLeft x = _
  simp only [diffDataZero, AddMonoidHom.mk'_apply, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_uncurryLeft']

theorem curryLeft_diff (p : ℕ) (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    (diff (p + 1) θ).curryLeft x = lieDeriv (p + 1) x θ - diff p (θ.curryLeft x) := by
  show ((diffDataSucc (diffData p)).1 θ).curryLeft x = _
  simp only [diffDataSucc, AddMonoidHom.mk'_apply, LinearMap.coe_mk, AddHom.coe_mk,
    curryLeft_uncurryLeft']
  rfl

theorem lieDeriv_diff : ∀ (p : ℕ) (x : L) (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv (p + 1) x (diff p θ) = diff p (lieDeriv p x θ) := by
  intro p
  induction p with
  | zero =>
    refine fun x θ => ext_curryLeft fun y => ?_
    simp only [curryLeft_lieDeriv, curryLeft_diff_zero, lieDeriv_lie]
    abel
  | succ p ih =>
    refine fun x θ => ext_curryLeft fun y => ?_
    simp only [curryLeft_lieDeriv, curryLeft_diff, map_sub, lieDeriv_lie, ih]
    abel

theorem diff_diff : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N), diff (p + 1) (diff p θ) = 0 := by
  intro p
  induction p with
  | zero =>
    refine fun θ => ext_curryLeft fun x => ?_
    rw [curryLeft_diff, curryLeft_diff_zero, lieDeriv_diff, sub_self, curryLeft_zero,
      LinearMap.zero_apply]
  | succ p ih =>
    refine fun θ => ext_curryLeft fun x => ?_
    rw [curryLeft_diff, curryLeft_diff, map_sub, lieDeriv_diff, ih, sub_zero, sub_self,
      curryLeft_zero, LinearMap.zero_apply]

end DeRhamForm

end ClassicalLanglands
