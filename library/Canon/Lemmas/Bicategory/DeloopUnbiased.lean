/-
Unbiased semistrict operations and a twisted braiding on the double delooping of `ℤ/4`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.DeloopFourBase
import Canon.Lemmas.Bicategory.DeloopFourData
import Mathlib.Data.Fin.VecNotation

/-!
# The double delooping of `ℤ/4` with unbiased semistrict operations

`Deloop` with zero pentagonator and zero 2-unitors is a Gray monoid, and with zero cells
`X^{σ,σ'}`, `X^e` and zero naturality cells it is unbiased semistrict.

* `DeloopFour.unbiased`: the operations.
* `DeloopFour.val_Xe`, `val_X_swap`, `val_X_hexagon`: in any operations on `Deloop` these cells are
  `0`.
* `DeloopFour.skewedIdentity`: homomorphism data on the identity that are not strict.
* `DeloopFour.bundle y t`: the symmetric monoidal bicategory with `R = S = y`, with unit `t` and
  counit `-t` of the braiding, and syllepsis `t - 2y`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

instance : Subsingleton Deloop := inferInstanceAs (Subsingleton Unit)

instance (a b : Deloop) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton Unit)

/-- `Deloop` is a strict bicategory. -/
theorem strict : Bicategory.Strict Deloop where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

attribute [local instance] strict

/-- Two 1-cells of `Deloop` are the same. -/
theorem heq₁ {a b c d : Deloop} (f : a ⟶ b) (g : c ⟶ d) : HEq f g := by
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim b d
  obtain rfl := Subsingleton.elim f g
  rfl

/-- Two 2-cells of `Deloop` with the same value are the same. -/
theorem heq₂ {a b c d : Deloop} {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g')
    (h : val η = val θ) : HEq η θ := by
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim b d
  obtain rfl := Subsingleton.elim f f'
  obtain rfl := Subsingleton.elim g g'
  exact heq_of_eq h

/-- 2-cells that are the same have the same value. -/
theorem val_eq_of_heq {a b c d : Deloop} {f g : a ⟶ b} {f' g' : c ⟶ d} {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : HEq η θ) : val η = val θ := by
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim b d
  obtain rfl := Subsingleton.elim f f'
  obtain rfl := Subsingleton.elim g g'
  exact congrArg val (eq_of_heq h)

/-- Vertical composition adds values. -/
theorem val_comp₂ {a b : Deloop} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    val (η ≫ θ) = val η + val θ :=
  rfl

/-- Whiskering on the left keeps the value. -/
theorem val_whiskerLeft {a b c : Deloop} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    val (f ◁ η) = val η :=
  rfl

/-- Whiskering on the right keeps the value. -/
theorem val_whiskerRight {a b c : Deloop} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    val (η ▷ h) = val η :=
  rfl

/-- The associator has value `0`. -/
theorem val_associator {a b c d : Deloop} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).hom = 0 ∧ val (α_ f g h).inv = 0 :=
  ⟨rfl, rfl⟩

/-- The value of a specified 2-cell and of its inverse. -/
theorem val_isoOf {a b : Deloop} {f g : a ⟶ b} (p : ZMod 4) :
    val (isoOf p : f ≅ g).hom = p ∧ val (isoOf p : f ≅ g).inv = -p :=
  ⟨rfl, rfl⟩

/-- The inverse has the opposite value. -/
theorem val_iso_inv {a b : Deloop} {f g : a ⟶ b} (e : f ≅ g) : val e.inv = -val e.hom :=
  eq_neg_of_add_eq_zero_left (show val e.inv + val e.hom = 0 from e.inv_hom_id)

/-- The tensor product of 2-cells adds values. -/
theorem val_tensorHomIso {X X' Y Y' : Deloop} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val (tensorAssociator.tensorHomIso e₁ e₂).hom = val e₁.hom + val e₂.hom :=
  rfl

/-- The identity has value `0`. -/
theorem val_id₂ {a b : Deloop} (f : a ⟶ b) : val (𝟙 f) = 0 :=
  rfl

/-- The tensorator has value `0`. -/
theorem val_tensorator {a a' a'' b b' b'' : Deloop} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : val (tensorator tensorAssociator.tensor f f' g g').hom = 0 :=
  rfl

/-- A 2-cell with value `0` is an identity. -/
theorem exists_eqToIso {a b : Deloop} {f g : a ⟶ b} (e : f ≅ g) (h : val e.hom = 0) :
    ∃ p, e = eqToIso p := by
  obtain rfl := Subsingleton.elim f g
  exact ⟨rfl, Iso.ext h⟩

/-- A 2-cell with value `0` is an identity. -/
theorem exists_eqToHom {a b : Deloop} {f g : a ⟶ b} (e : f ⟶ g) (h : val e = 0) :
    ∃ p, e = eqToHom p := by
  obtain rfl := Subsingleton.elim f g
  exact ⟨rfl, h⟩

/-- With zero pentagonator and 2-unitors `Deloop` is a Gray monoid. -/
theorem isGrayMonoid : IsGrayMonoid tensorAssociator (pentagonator 0) (twoUnitors 0 0 0) where
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := Subsingleton.elim _ _
  tensorObj_unit_right _ := Subsingleton.elim _ _
  assocApp _ _ _ := rfl
  assocInvApp _ _ _ := rfl
  assocNat _ _ _ := exists_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eqToIso _ rfl
  assocUnit _ _ _ := exists_eqToHom _ rfl
  assocCounit _ _ _ := exists_eqToHom _ rfl
  lApp _ := Subsingleton.elim _ _
  rApp _ := Subsingleton.elim _ _
  lInvApp _ := Subsingleton.elim _ _
  rInvApp _ := Subsingleton.elim _ _
  lNat _ := exists_eqToIso _ rfl
  rNat _ := exists_eqToIso _ rfl
  lUnit _ := exists_eqToHom _ rfl
  lCounit _ := exists_eqToHom _ rfl
  rUnit _ := exists_eqToHom _ rfl
  rCounit _ := exists_eqToHom _ rfl
  pentagonator _ _ _ _ := exists_eqToIso _ rfl
  leftApp _ _ := exists_eqToIso _ rfl
  middleApp _ _ := exists_eqToIso _ rfl
  rightApp _ _ := exists_eqToIso _ rfl
  isCubical := by
    unfold Pseudofunctor.IsCubical
    exact ⟨fun _ => exists_eqToIso _ rfl, fun _ _ _ => exists_eqToIso _ rfl,
      fun _ _ _ => exists_eqToIso _ rfl⟩

/-- The value of `⊗ⁿ` of 2-cells is the sum of the values. -/
theorem val_tensorPowMap₂ : ∀ {n : ℕ} {x y : Fin n → Deloop} {f g : ∀ i, x i ⟶ y i}
    (η : ∀ i, f i ⟶ g i),
    val (tensorPowMap₂ tensorAssociator tensorUnit η) = ∑ i, val (η i)
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, η => by
    change val (η 0) + val (tensorPowMap₂ tensorAssociator tensorUnit fun i => η i.succ) = _
    rw [val_tensorPowMap₂ fun i => η i.succ, Fin.sum_univ_succ]

/-- The value of the composition cell of `⊗ⁿ` is `0`. -/
theorem val_tensorPowComp : ∀ {n : ℕ} {x y z : Fin n → Deloop} (f : ∀ i, x i ⟶ y i)
    (g : ∀ i, y i ⟶ z i), val (tensorPowComp tensorAssociator tensorUnit f g).hom = 0
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, f, g => by
    change 0 + val (tensorPowComp tensorAssociator tensorUnit (fun i => f i.succ)
      fun i => g i.succ).hom + 0 = (0 : ZMod 4)
    rw [val_tensorPowComp, add_zero, add_zero]

/-- The operations `β^σ = 𝟙`, `X^{σ,σ'} = 0`, `X^e = 0` on `Deloop`. -/
def unbiased : UnbiasedSemistrictSymmetricMonoidal tensorAssociator (pentagonator 0)
    (twoUnitors 0 0 0) where
  isGrayMonoid := isGrayMonoid
  braid _ _ := ()
  braidNat _ _ _ _ := isoOf 0
  braidNat_id _ _ := exists_eqToIso _ rfl
  braidNat_comp _ _ _ _ f g := by
    change (0 : ZMod 4) = val (tensorPowComp tensorAssociator tensorUnit f g).hom +
      (0 + (0 + (0 + (0 + (0 + val (tensorPowComp tensorAssociator tensorUnit _ _).inv)))))
    rw [val_iso_inv, val_tensorPowComp, val_tensorPowComp]
    rfl
  braidNat_naturality σ _ _ _ _ η := by
    change val (tensorPowMap₂ tensorAssociator tensorUnit η) + 0 =
      0 + val (tensorPowMap₂ tensorAssociator tensorUnit fun j => η (σ j))
    rw [val_tensorPowMap₂, val_tensorPowMap₂, add_zero, zero_add]
    exact (Equiv.sum_comp σ fun i => val (η i)).symm
  X _ _ _ := isoOf 0
  X_naturality _ _ _ _ _ := rfl
  Xe _ := isoOf 0
  Xe_naturality _ := rfl
  X_assoc _ _ _ _ := heq₂ _ _ rfl
  X_right_unit _ _ := rfl
  X_left_unit _ _ := rfl
  braid_sum_left _ _ := heq₁ _ _
  braid_sum_right _ _ := heq₁ _ _
  braidNat_sum_left := by intros; exact heq₂ _ _ rfl
  braidNat_sum_right := by intros; exact heq₂ _ _ rfl
  X_sum_left _ _ _ := heq₂ _ _ rfl
  X_sum_right _ _ _ := heq₂ _ _ rfl
  braid_zero _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  Xe_zero _ _ := rfl
  X_interchange := by
    intros _ _ _ _ _ c _ φ hφ d _ ψ hψ
    have h₁ : val φ = 0 := val_eq_of_heq hφ
    have h₂ : val ψ = 0 := val_eq_of_heq hψ
    refine heq₂ _ _ ?_
    change 0 = val φ + val ψ
    rw [h₁, h₂, zero_add]
  braid_blockComp _ _ _ := heq₁ _ _
  braidNat_blockComp := by intros; exact heq₂ _ _ rfl
  Xe_blockComp _ _ := heq₂ _ _ rfl
  X_blockComp _ _ _ _ := heq₂ _ _ rfl
  blockIso _ _ _ _ _ := isoOf 0
  blockIso_zero := by intros; exact heq₂ _ _ rfl
  blockIso_succ := by
    intros n _ _ _ c _ c' _ ψ hψ
    have h : val ψ = 0 := val_eq_of_heq hψ
    change 0 = 0 + 0 + val ψ
    rw [h, add_zero, add_zero]
  braidNat_braid := by
    intros n _ _ _ _ c _ c' _ _ ψ hψ ψ' hψ'
    have h₁ : val ψ = 0 := val_eq_of_heq hψ
    have h₂ : val ψ' = 0 := val_eq_of_heq hψ'
    change (0 : ZMod 4) = 0 + (val ψ + (val ψ' + -0))
    rw [h₁, h₂]
    rfl

section Values

variable (U : UnbiasedSemistrictSymmetricMonoidal tensorAssociator
  (pentagonator 0) (twoUnitors 0 0 0))

/-- `X^e` is `0`: the empty word consists of `n` empty blocks. -/
theorem val_Xe {n : ℕ} (x : Fin n → Deloop) : val (U.Xe x).hom = 0 := by
  have h₀ {k : ℕ} (hk : k = 0) (y : Fin k → Deloop) : val (U.Xe y).hom = 0 := by
    subst hk
    exact val_eq_of_heq ((heq_of_eq (U.Xe_zero y (Subsingleton.elim _ _))).trans
      (eqToHom_heq_id_dom _ _ _))
  exact ((congrArg (fun z => val (U.Xe z).hom) (Subsingleton.elim x _)).trans
    (val_eq_of_heq (U.Xe_blockComp (fun _ : Fin n => 0) fun _ => pt)).symm).trans
      (h₀ Finset.sum_const_zero _)

/-- `X^{1,σ}` is `0`. -/
theorem val_X_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Deloop) :
    val (U.X 1 σ x).hom = 0 := by
  have h : val (U.Xe x).hom + val (U.X 1 σ x).hom = 0 := congrArg val (U.X_left_unit σ x)
  rwa [val_Xe, zero_add] at h

/-- `X^{τ,τ}` is `0`. -/
theorem val_X_swap (x : Fin 2 → Deloop) :
    val (U.X (Equiv.swap 0 1) (Equiv.swap 0 1) x).hom = 0 := by
  have h := val_eq_of_heq
    (U.X_blockComp ![0, 0] (Equiv.swap 0 1) (Equiv.swap 0 1) fun _ => pt)
  rw [show Equiv.Perm.blockSlotMap ![0, 0] (Equiv.swap 0 1) (fun _ => 1) = 1 from by decide,
    val_X_one] at h
  rw [Subsingleton.elim x fun _ => pt]
  exact (h.trans (congrArg (fun z => val (U.X (Equiv.swap 0 1) (Equiv.swap 0 1) z).hom)
    (Subsingleton.elim _ _))).symm

/-- `X^{τ ⊔ 1, 1 ⊔ τ}` is `0`. -/
theorem val_X_hexagon (x : Fin 3 → Deloop) :
    val (U.X (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) :
        Equiv.Perm (Fin (2 + 1)))
      (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))
      x).hom = 0 := by
  have h := val_eq_of_heq (U.X_blockComp ![0, 1, 1]
    (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))
    (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))
    fun _ => pt)
  rw [show Equiv.Perm.blockSlotMap ![0, 1, 1]
      (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))
      (fun _ => 1) = 1 from by decide, val_X_one] at h
  rw [Subsingleton.elim x fun _ => pt]
  exact (h.trans (congrArg (fun z => val (U.X _ _ z).hom) (Subsingleton.elim _ _))).symm

/-- `X^{1 ⊔ τ, τ ⊔ 1}` is `0`. -/
theorem val_X_hexagon' (x : Fin 3 → Deloop) :
    val (U.X (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) :
        Equiv.Perm (Fin (1 + 2)))
      (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))
      x).hom = 0 := by
  have h := val_eq_of_heq (U.X_blockComp ![1, 1, 0]
    (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))
    (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))
    fun _ => pt)
  rw [show Equiv.Perm.blockSlotMap ![1, 1, 0]
      (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))
      (fun _ => 1) = 1 from by decide, val_X_one] at h
  rw [Subsingleton.elim x fun _ => pt]
  exact (h.trans (congrArg (fun z => val (U.X _ _ z).hom) (Subsingleton.elim _ _))).symm

end Values

/-- The braiding with unit `t` and counit `-t`. -/
def twistBraiding (t : ZMod 4) : Braiding tensorAssociator where
  hom := braiding.hom
  inv := braiding.inv
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf t) fun {a b} f => by
    obtain ⟨⟨⟩, ⟨⟩⟩ := a; obtain ⟨⟨⟩, ⟨⟩⟩ := b; obtain ⟨⟨⟩, ⟨⟩⟩ := f
    revert t
    decide +kernel
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf (-t)) fun {a b} f => by
    obtain ⟨⟨⟩, ⟨⟩⟩ := a; obtain ⟨⟨⟩, ⟨⟩⟩ := b; obtain ⟨⟨⟩, ⟨⟩⟩ := f
    revert t
    decide +kernel
  left_triangle := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    obtain ⟨⟨⟩, ⟨⟩⟩ := a
    revert t
    decide +kernel

/-- The hexagonators `R = S = y` over `twistBraiding t`. -/
def twistHexagonators (y t : ZMod 4) : Hexagonators (twistBraiding t) where
  hexR _ _ _ := isoOf y
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert y t
    decide +kernel
  hexS _ _ _ := isoOf y
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert y t
    decide +kernel

/-- The syllepsis with value `s` over `twistBraiding t`. -/
def twistSyllepsis (s t : ZMod 4) : Syllepsis (twistBraiding t) where
  app _ _ := isoOf s
  naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'; cases f; cases g
    revert s t
    decide +kernel

/-- `Deloop` with zero monoidal cells, hexagonators `R = S = y`, unit `t` and counit `-t` of the
braiding, and the syllepsis that these determine. -/
abbrev bundle (y t : ZMod 4) : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidal 0 0
  sylleptic :=
    { braiding := twistBraiding t
      hexagonators := twistHexagonators y t
      shuffleOneThree := fun A B C D => by
        cases A; cases B; cases C; cases D; revert y t; decide +kernel
      shuffleThreeOne := fun A B C D => by
        cases A; cases B; cases C; cases D; revert y t; decide +kernel
      shuffleTwoTwo := fun A B C D => by
        cases A; cases B; cases C; cases D; revert y t; decide +kernel
      breenPolytope := fun A B C => by cases A; cases B; cases C; revert y t; decide +kernel
      syllepsis := twistSyllepsis (t - 2 * y) t
      compatR := fun A B C => by cases A; cases B; cases C; revert y t; decide +kernel
      compatS := fun A B C => by cases A; cases B; cases C; revert y t; decide +kernel }
  isSymmetric := fun A B => by cases A; cases B; revert y t; decide +kernel

/-- The cells of `bundle y t`: `R = S = y`, the counit of the braiding is `-t`, and the inverse of
the full twist is `2y`. -/
theorem bundle_values (y t : ZMod 4) :
    val ((bundle y t).symmetric.hexagonators.hexR pt pt pt).hom = y ∧
      val ((bundle y t).symmetric.hexagonators.hexS pt pt pt).hom = y ∧
      val ((bundle y t).symmetric.braiding.bCounitIso pt pt).inv = t ∧
      val ((bundle y t).symmetric.syllepsis.fullTwistIso pt pt).inv = 2 * y := by
  revert y t
  decide +kernel

/-- The identity of `bundle 0 0` with the right unit cell `δ` changed to `1`. -/
def skewedIdentity :
    SymmetricMonoidalHomomorphismData (bundle 0 0).symmetric (bundle 0 0).symmetric where
  toMonoidalHomomorphismData := homData 1 0 0 1
  u _ _ := isoOf 0
  u_naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'; cases f; cases g
    show val _ = val _
    decide +kernel
  sha1 A B := by
    cases A; cases B
    show val _ = val _
    decide +kernel

end CategoryTheory.Bicategory.DeloopFour
