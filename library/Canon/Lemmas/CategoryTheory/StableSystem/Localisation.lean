/-
Colimits along multiplication by an element.
-/
import Canon.CategoryTheory.StableSystem.Descent
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# The colimit along an endomorphism

A functor `H` to `k`-modules with a natural endomorphism `T`, taken at each level, descends to a
functor whose value on a constant system `X` is the colimit of `H X` along `T`.  For the identity
functor and multiplication by `s` this is the localisation: the germ of `x` at level `n` is
`x / s ^ n`.

## Main results

* `CategoryTheory.StableSystemCat.endGerm_eq_iff`: equality of germs.
* `CategoryTheory.StableSystemCat.isLocalizedModule_fraction`: the localisation.
-/

noncomputable section

universe t v u

namespace CategoryTheory.StableSystemCat

variable {D : Type u} [Category.{v} D] [Preadditive D] {k : Type t} [CommRing k]

/-- The constant system at an object, along identity functors. -/
def constantSystem (X : D) : StableSystem (C := fun _ : ℕ => D) (fun _ => 𝟭 D) :=
  ⟨fun _ => X, 0, fun _ _ => Iso.refl X⟩

section Endomorphism

variable (H : D ⥤ ModuleCat.{t} k) (T : H ⟶ H) (X : D)

/-- The germs of the constant system along an endomorphism. -/
abbrev EndGerm : Type t :=
  Germ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T) (constantSystem X)

/-- The germ of an element of level `n`. -/
def endGerm (n : ℕ) : H.obj X →ₗ[k] EndGerm H T X :=
  spreadGerm (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
    (constantSystem X) (Nat.zero_le n)

/-- Carried `j` levels further, an element is moved by the `j`-th power of the endomorphism. -/
theorem spread_constantSystem (n : ℕ) (x : H.obj X) (j : ℕ) :
    spread (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
      (constantSystem X) n x (n + j) = ((T.app X).hom ^ j) x := by
  induction j with
  | zero =>
    exact spread_self (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
      (constantSystem X) n x
  | succ j ih =>
    have htr : transition (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
        (constantSystem X) (n + j) (Nat.zero_le _) = T.app X :=
      (congrArg (T.app X ≫ ·) (H.map_id X)).trans (Category.comp_id _)
    refine (spread_succ (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D) (fun _ => H) (fun _ => T)
      (constantSystem X) x (Nat.le_add_right n j) (Nat.zero_le _)).trans ?_
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom htr) _).trans ?_
    exact (congrArg (T.app X).hom ih).trans (by rw [pow_succ']; rfl)

/-- Two germs are equal when they become equal at a later level. -/
theorem endGerm_eq_iff {m n : ℕ} {x y : H.obj X} :
    endGerm H T X m x = endGerm H T X n y ↔
      ∃ j, ((T.app X).hom ^ (n + j)) x = ((T.app X).hom ^ (m + j)) y := by
  refine germ_eq_iff.trans ⟨fun ⟨l, hl⟩ => ⟨l, ?_⟩, fun ⟨j, hj⟩ => ⟨m + n + j, fun l hl => ?_⟩⟩
  · have h := hl (m + n + l) (Nat.le_add_left l _)
    rw [show m + n + l = m + (n + l) by omega] at h
    refine (spread_constantSystem H T X m x (n + l)).symm.trans (h.trans ?_)
    rw [show m + (n + l) = n + (m + l) by omega]
    exact spread_constantSystem H T X n y (m + l)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
    have h1 := spread_constantSystem H T X m x (i + (n + j))
    have h2 := spread_constantSystem H T X n y (i + (m + j))
    rw [show m + (i + (n + j)) = m + n + j + i by omega, pow_add] at h1
    rw [show n + (i + (m + j)) = m + n + j + i by omega, pow_add] at h2
    exact h1.trans ((congrArg ((T.app X).hom ^ i) hj).trans h2.symm)

/-- Every germ comes from some level. -/
theorem exists_endGerm_eq (z : EndGerm H T X) : ∃ n x, endGerm H T X n x = z := by
  obtain ⟨n, _, x, hx⟩ := exists_spreadGerm_eq (C := fun _ : ℕ => D) (F := fun _ => 𝟭 D)
    (fun _ => H) (fun _ => T) (constantSystem X) z
  exact ⟨n, x, hx⟩

end Endomorphism

section Localisation

/-- Multiplication by `s`, as a natural map of the identity functor. -/
def mulBy (s : k) : 𝟭 (ModuleCat.{t} k) ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (LinearMap.lsmul k M s)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => (map_smul f.hom s x).symm)

variable (s : k) (M : ModuleCat.{t} k)

/-- The powers of multiplication by `s`. -/
theorem mulBy_pow_apply (j : ℕ) (x : M) : (((mulBy s).app M).hom ^ j) x = s ^ j • x := by
  induction j with
  | zero => exact (one_smul k x).symm.trans (by rw [pow_zero])
  | succ j ih =>
    rw [pow_succ', pow_succ', ← smul_smul, ← ih]
    rfl

/-- The germ of an element of level `n` along multiplication by `s`: the fraction `x / s ^ n`. -/
def fraction (n : ℕ) : M →ₗ[k] EndGerm (𝟭 (ModuleCat.{t} k)) (mulBy s) M :=
  endGerm (𝟭 (ModuleCat.{t} k)) (mulBy s) M n

/-- Fractions are equal when they become equal over a common power of `s`. -/
theorem fraction_eq_iff {m n : ℕ} {x y : M} :
    fraction s M m x = fraction s M n y ↔ ∃ j, s ^ (n + j) • x = s ^ (m + j) • y := by
  refine (endGerm_eq_iff (𝟭 (ModuleCat.{t} k)) (mulBy s) M).trans (exists_congr fun j => ?_)
  rw [mulBy_pow_apply, mulBy_pow_apply]

/-- A power of `s` moves fractions up. -/
theorem smul_fraction (n j : ℕ) (x : M) : s ^ j • fraction s M (n + j) x = fraction s M n x := by
  rw [← map_smul, fraction_eq_iff]
  exact ⟨0, by rw [smul_smul, ← pow_add]; rfl⟩

/-- Every germ is a fraction. -/
theorem exists_fraction_eq (z : EndGerm (𝟭 (ModuleCat.{t} k)) (mulBy s) M) :
    ∃ n x, fraction s M n x = z :=
  exists_endGerm_eq _ _ M z

/-- The colimit along multiplication by `s` is the localisation away from `s`. -/
theorem isLocalizedModule_fraction :
    IsLocalizedModule (Submonoid.powers s) (fraction s M 0) where
  map_units := by
    rintro ⟨_, j, rfl⟩
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨n, x, rfl⟩ := exists_fraction_eq s M z
      have h : fraction s M n (s ^ j • x) = fraction s M n 0 :=
        (map_smul _ _ _).trans (hz.trans (map_zero _).symm)
      obtain ⟨i, hi⟩ := (fraction_eq_iff s M).1 h
      rw [smul_zero, smul_smul, ← pow_add] at hi
      refine ((fraction_eq_iff s M).2 ⟨i + j, ?_⟩).trans (map_zero (fraction s M n))
      rw [smul_zero, ← add_assoc, hi]
    · obtain ⟨n, x, rfl⟩ := exists_fraction_eq s M z
      exact ⟨fraction s M (n + j) x, smul_fraction s M n j x⟩
  surj z := by
    obtain ⟨n, x, rfl⟩ := exists_fraction_eq s M z
    refine ⟨(x, ⟨s ^ n, n, rfl⟩), ?_⟩
    have h := smul_fraction s M 0 n x
    rwa [zero_add] at h
  exists_of_eq {x y} h := by
    obtain ⟨j, hj⟩ := (fraction_eq_iff s M).1 h
    exact ⟨⟨s ^ (0 + j), _, rfl⟩, hj⟩

/-- In the colimit of the integers along multiplication by two, the element one of level one is a
half: it comes from no element of level zero. -/
theorem fraction_zero_ne_half (x : ℤ) :
    fraction 2 (ModuleCat.of ℤ ℤ) 0 x ≠ fraction 2 (ModuleCat.of ℤ ℤ) 1 (1 : ℤ) := by
  intro h
  obtain ⟨j, hj⟩ := (fraction_eq_iff 2 (ModuleCat.of ℤ ℤ)).1 h
  have hj' : (2 : ℤ) ^ (1 + j) * x = 2 ^ (0 + j) * 1 := hj
  rw [zero_add, mul_one, add_comm, pow_succ, mul_assoc] at hj'
  have := mul_left_cancel₀ (pow_ne_zero j two_ne_zero) (hj'.trans (mul_one _).symm)
  omega

end Localisation

end CategoryTheory.StableSystemCat

end
