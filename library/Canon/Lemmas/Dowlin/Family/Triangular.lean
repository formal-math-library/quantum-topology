/-
Families whose matrices never lower a height, and their pieces.
-/
import Canon.Lemmas.Dowlin.Family.Iterate
import Mathlib.Order.BoundedOrder.Basic

/-!
# Heights of families

A family is triangular for a height on its index type if no nonzero entry lowers the height.
Resolution keeps families triangular, the height of a new slot being the bit `Dowlin.slotBit`;
so the resolution at all blocks is filtered by the cube of bits (`Dowlin.Family.cubeVertex`).
The entries between the indices of one height form a family (`Dowlin.Family.restrict`).

## Main declarations

* `Dowlin.slotBit`, `Dowlin.Family.IsTriangular`, `Dowlin.Family.IsTriangular.res`.
* `Dowlin.Family.total_eq_zero_of_not_le`: the resolution at all blocks never lowers a bit.
* `Dowlin.Family.restrict`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

/-- The height of a slot of the resolution of the crossing `s`. -/
def slotBit (s : Bool) (k : Fin 3) : Bool :=
  if s then ![false, false, true] k else ![false, true, true] k

section Height

variable {ι V S : Type*} [Fintype ι] [CommRing S] [Preorder V] {h : ι → V}

/-- A product of matrices that never lower the height never lowers it. -/
theorem mul_eq_zero_of_not_le {A B : Matrix ι ι S} (hA : ∀ x y, ¬h x ≤ h y → A x y = 0)
    (hB : ∀ x y, ¬h x ≤ h y → B x y = 0) : ∀ x y, ¬h x ≤ h y → (A * B) x y = 0 := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hxz : h x ≤ h z
  · rw [hB z y fun hzy => hxy (hxz.trans hzy), mul_zero]
  · rw [hA x z hxz, zero_mul]

/-- On a fibre of the height a product of matrices that never lower it is the product of the
restrictions. -/
theorem submatrix_mul_fibre {ι' : Type*} [Fintype ι'] {V : Type*} [PartialOrder V] {h : ι → V}
    {e : ι' → ι} {v : V} (he : Injective e) (hr : ∀ x, x ∈ Set.range e ↔ h x = v)
    {A B : Matrix ι ι S} (hA : ∀ x y, ¬h x ≤ h y → A x y = 0)
    (hB : ∀ x y, ¬h x ≤ h y → B x y = 0) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  classical
  refine Matrix.ext fun x y => ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)) fun z _ hz => ?_]
  · simp [Finset.sum_map]
  · have hzv : h z ≠ v := fun hzv => by
      obtain ⟨z', rfl⟩ := (hr z).2 hzv
      simp at hz
    by_cases hxz : h (e x) ≤ h z
    · rw [hB z (e y) fun hzy => hzv (le_antisymm (hzy.trans_eq ((hr _).1 ⟨y, rfl⟩))
        (((hr _).1 ⟨x, rfl⟩).symm.trans_le hxz)), mul_zero]
    · rw [hA _ _ hxz, zero_mul]

end Height

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [Preorder V] (F : Family R m ι) (κ : R)

/-- No nonzero entry lowers the height `h`. -/
def IsTriangular (h : ι → V) : Prop := ∀ c x y, ¬h x ≤ h y → F.mat c x y = 0

variable {F}

/-- The values at a block never lower the height. -/
theorem IsTriangular.evalMat {h : ι → V} (hF : F.IsTriangular h) (j : Fin m) (c : Fin m → Bool)
    (b : Bool) : ∀ x y, ¬h x ≤ h y → F.evalMat κ j c b x y = 0 := fun x y hxy => by
  simp [Family.evalMat, hF _ x y hxy]

/-- The divided differences at a block never lower the height. -/
theorem IsTriangular.evalDiff {h : ι → V} (hF : F.IsTriangular h) (j : Fin m) (c : Fin m → Bool)
    (b : Bool) : ∀ x y, ¬h x ≤ h y → F.evalDiff κ j c b x y = 0 := fun x y hxy => by
  simp [Family.evalDiff, hF _ x y hxy, divDiff_of_substVar_eq (map_zero (substVar j 0))]

omit [Fintype ι] in
/-- A diagonal matrix never lowers the height. -/
theorem diagonal_eq_zero_of_not_le {S : Type*} [CommRing S] {h : ι → V} (d : ι → S) :
    ∀ x y, ¬h x ≤ h y → diagonal d x y = 0 := fun _ _ hxy =>
  diagonal_apply_ne _ fun e => hxy (e ▸ le_rfl)

/-- The maps between the choices at a block never lower the height. -/
theorem IsTriangular.edgeMap {h : ι → V} (hF : F.IsTriangular h) (j : Fin m)
    (c : Fin m → Bool) : ∀ x y, ¬h x ≤ h y → F.edgeMap κ j c x y = 0 := fun x y hxy => by
  rw [Family.edgeMap, Matrix.add_apply, diagonal_eq_zero_of_not_le _ x y hxy, Matrix.smul_apply,
    mul_eq_zero_of_not_le (mul_eq_zero_of_not_le (hF.evalDiff κ j c false)
      (diagonal_eq_zero_of_not_le _)) (hF.evalDiff κ j c true) x y hxy, smul_zero, add_zero]

/-- A block of a resolution that lowers the bit is zero, and no block lowers the height. -/
theorem IsTriangular.slotMatrix {h : ι → V} (hF : F.IsTriangular h) (j : Fin m)
    (c : Fin m → Bool) (s : Bool) (a b : Fin 3) (x y : ι)
    (hxy : ¬(slotBit s a ≤ slotBit s b ∧ h x ≤ h y)) :
    F.slotMatrix κ j c s a b x y = 0 := by
  have h1 : ¬h x ≤ h y → (1 : Matrix ι ι (MvPolynomial (Fin m) R)) x y = 0 := fun h' =>
    Matrix.one_apply_ne fun e => h' (e ▸ le_rfl)
  have h2 := hF.evalMat κ j c true x y
  have h3 := hF.evalMat κ j c false x y
  have h4 := hF.edgeMap κ j c x y
  suffices key : ∀ A, A = F.slotMatrix κ j c s a b → A x y = 0 from key _ rfl
  intro A hA
  cases s <;> fin_cases a <;> fin_cases b <;>
    simp [Family.slotMatrix] at hA <;> subst hA <;>
    (try simp only [slotBit, Bool.false_eq_true, if_false, if_true] at hxy) <;>
    simp at hxy ⊢ <;>
    first
      | exact h1 hxy
      | exact h2 hxy
      | exact h3 hxy
      | exact h4 hxy

/-- **Resolution keeps triangularity**, with the height of the slot put first. -/
theorem IsTriangular.res {h : ι → V} (hF : F.IsTriangular h) (j : Fin m) (s : Bool) :
    (F.res κ j s).IsTriangular fun x : Fin 3 × ι => (slotBit s x.1, h x.2) :=
  fun c x y hxy => by
    simpa [Family.res] using hF.slotMatrix κ j c s x.1 y.1 x.2 y.2 hxy

variable (F)

/-- The bits of the slots chosen at the first blocks. -/
def cubeVertex (crossing : Fin m → Bool) (k : ℕ) (hk : k ≤ m) (x : (Fin k → Fin 3) × ι) :
    Fin k → Bool :=
  fun j => slotBit (crossing (Fin.castLE hk j)) (x.1 j)

/-- The resolution of the first blocks never lowers a bit, nor a height of the family. -/
theorem isTriangular_resUpTo {h : ι → V} (hF : F.IsTriangular h) (crossing : Fin m → Bool) :
    ∀ k (hk : k ≤ m), (F.resUpTo κ crossing k hk).IsTriangular
      fun x => (cubeVertex crossing k hk x, h x.2)
  | 0, _ => fun c x y hxy => hF c _ _ fun h' => hxy ⟨fun j => j.elim0, h'⟩
  | k + 1, hk => fun c x y hxy => by
    refine (isTriangular_resUpTo hF crossing k (Nat.le_of_succ_le hk)).res κ ⟨k, hk⟩
      (crossing ⟨k, hk⟩) c _ _ fun h' => hxy ⟨fun j => ?_, h'.2.2⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hk' : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
      show slotBit _ _ ≤ slotBit _ _
      rw [hk']
      simpa [slotsEquiv, Fin.snocEquiv] using h'.1
    · show slotBit _ (x.1 i.castSucc) ≤ slotBit _ (y.1 i.castSucc)
      have h'' := h'.2.1 i
      simp [cubeVertex, slotsEquiv, Fin.snocEquiv, Fin.init] at h''
      exact h''


/-- The resolution of the first blocks never lowers a bit. -/
theorem isTriangular_cubeVertex (crossing : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    (F.resUpTo κ crossing k hk).IsTriangular (cubeVertex crossing k hk) := fun c x y hxy =>
  F.isTriangular_resUpTo κ (h := fun _ : ι => ()) (fun _ _ _ h => absurd le_rfl h) crossing k hk c
    x y fun h => hxy h.1

/-- **The resolution at all blocks never lowers a bit.** -/
theorem total_eq_zero_of_not_le (crossing : Fin m → Bool) (x y : (Fin m → Fin 3) × ι)
    (hxy : ¬cubeVertex crossing m le_rfl x ≤ cubeVertex crossing m le_rfl y) :
    F.total κ crossing x y = 0 := by
  rw [total, Matrix.map_apply, F.isTriangular_cubeVertex κ crossing m le_rfl crossing x y hxy,
    map_zero]

section Restrict

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {W : Type*} [PartialOrder W] {h : ι → W}
  (e : ι' → ι) (he : Injective e) {v : W}

/-- The family between the indices of one height of a triangular family, `e` enumerating them. -/
noncomputable def restrict (hF : F.IsTriangular h) (hr : ∀ x, x ∈ Set.range e ↔ h x = v) :
    Family R m ι' where
  mat c := (F.mat c).submatrix e e
  omega := F.omega
  slope := F.slope
  gauge i := F.gauge i ∘ e
  sq c := by
    rw [← submatrix_mul_fibre he hr (hF c) (hF c), F.sq]
    refine Matrix.ext fun x y => ?_
    simp [Matrix.one_apply, he.eq_iff]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    simpa [diagonal_mul, mul_diagonal] using F.intertwine_apply i c (e x) (e y)

/-- The values of a restriction are the restrictions of the values. -/
theorem evalMat_restrict (hF : F.IsTriangular h) (hr : ∀ x, x ∈ Set.range e ↔ h x = v)
    (j : Fin m) (c : Fin m → Bool) (b : Bool) :
    (F.restrict e he hF hr).evalMat κ j c b = (F.evalMat κ j c b).submatrix e e := rfl

/-- The map between the choices of a restriction is the restriction of that of the family. -/
theorem edgeMap_restrict (hF : F.IsTriangular h) (hr : ∀ x, x ∈ Set.range e ↔ h x = v)
    (j : Fin m) (c : Fin m → Bool) :
    (F.restrict e he hF hr).edgeMap κ j c = (F.edgeMap κ j c).submatrix e e := by
  have key : ∀ (A B : Matrix ι ι (MvPolynomial (Fin m) R)) (a : MvPolynomial (Fin m) R),
      (A + a • B).submatrix e e = A.submatrix e e + a • B.submatrix e e := fun _ _ _ => rfl
  rw [edgeMap, edgeMap, key, submatrix_mul_fibre he hr
    (mul_eq_zero_of_not_le (hF.evalDiff κ j c false) (diagonal_eq_zero_of_not_le _))
    (hF.evalDiff κ j c true), submatrix_mul_fibre he hr (hF.evalDiff κ j c false)
    (diagonal_eq_zero_of_not_le _), submatrix_diagonal _ _ he]
  rfl

/-- The blocks of the resolution of a restriction are restrictions. -/
theorem slotMatrix_restrict (hF : F.IsTriangular h) (hr : ∀ x, x ∈ Set.range e ↔ h x = v)
    (j : Fin m) (c : Fin m → Bool) (s : Bool) (a b : Fin 3) :
    (F.restrict e he hF hr).slotMatrix κ j c s a b =
      (F.slotMatrix κ j c s a b).submatrix e e := by
  cases s <;> fin_cases a <;> fin_cases b <;>
    simp [Family.slotMatrix, evalMat_restrict, edgeMap_restrict, submatrix_one _ he] <;> rfl

end Restrict

end Family

end Dowlin
