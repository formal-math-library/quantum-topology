import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List

universe w

open CategoryTheory Finsupp

noncomputable section

namespace CategoryTheory.ExactCouple

variable (X : ExactCouple.{w})

/-- `iᵐ⁺¹ = iᵐ ∘ i`, peeling off the top map at any top index `b' + 1 = b`. -/
theorem iIter_succ_top (m : ℕ) : ∀ (a b' b c : ℤ) (h : a + (m + 1 : ℕ) = b) (h' : a + m = b')
    (hb : b' + 1 = b), X.iIter (m + 1) a b c h = X.i b' b hb c ≫ X.iIter m a b' c h' := by
  induction m with
  | zero =>
    intro a b' b c h h' hb
    obtain rfl : b' = a := by omega
    subst hb
    simp [ExactCouple.iIter]
  | succ m ih =>
    intro a b' b c h h' hb
    rw [ExactCouple.iIter, ih (a + 1) b' b c (by omega) (by omega) hb, Category.assoc]
    rfl

/-- The kernel of `iᵐ : D^{b,c} → D^{a,c}` lies in `kernelIter m b c`. -/
theorem ker_le_kernelIter (m : ℕ) : ∀ (a b c : ℤ) (h : a + m = b),
    (X.iIter m a b c h).hom.ker ≤ X.kernelIter m b c := by
  induction m with
  | zero =>
    intro a b c h y hy
    have hy0 :
        (X.iIter 0 a b c h ≫ eqToHom (congrArg (X.D · c) (by omega : a = b))).hom y = 0 := by
      rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hy, map_zero]
    simp only [ExactCouple.iIter, eqToHom_trans, eqToHom_refl, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at hy0
    rw [hy0]
    exact zero_mem _
  | succ m ih =>
    intro a b c h y hy
    rw [X.iIter_succ_top m a (b - 1) b c h (by omega) (by omega)] at hy
    exact ih a (b - 1) c (by omega) hy

/-- `[j y] = 0` in `E_∞` iff `j y` is a boundary `j(ker iᵐ)`. -/
theorem toPageInfty_eq_zero_iff {s n : ℤ} (y : X.D s n) :
    X.toPageInfty s n y = 0 ↔ (X.j s n).hom y ∈ ⨆ m, (X.kernelIter m s n).map (X.j s n).hom := by
  show QuotientAddGroup.mk' _ ((X.j s n).hom.codRestrict _ _ y) = 0 ↔ _
  exact (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf

/-- `F^{m+1} ⊆ F^m`. -/
theorem filtration_succ_le (m : ℕ) (n : ℤ) : X.filtration (m + 1) n ≤ X.filtration m n := by
  intro y hy
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.1 hy
  rw [X.iIter_succ_top m 0 m (m + 1 : ℕ) n _ (by simp) (by push_cast; ring)]
  exact AddMonoidHom.mem_range.2 ⟨_, rfl⟩

/-- The filtration is decreasing. -/
theorem filtration_mono {m m' : ℕ} (hm : m ≤ m') (n : ℤ) : X.filtration m' n ≤ X.filtration m n :=
  antitone_nat_of_succ_le (f := fun m => X.filtration m n) (fun m => X.filtration_succ_le m n) hm

variable {X}

/-- A detected class lies in filtration `s`.
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem Detects.mem_filtration {n : ℤ} {y : X.D 0 n} {s : ℕ} {x : X.pageInfty s n}
    (hd : X.Detects y s x) : y ∈ X.filtration s n := by
  obtain ⟨-, y', hy', -⟩ := hd
  exact AddMonoidHom.mem_range.2 ⟨y', hy'⟩

/-- A detected class does not lie in filtration `s + 1`: `F^s/F^{s+1} → E_∞^{s,n}` is injective.
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem Detects.not_mem_filtration {n : ℤ} {y : X.D 0 n} {s : ℕ} {x : X.pageInfty s n}
    (hd : X.Detects y s x) : y ∉ X.filtration (s + 1) n := by
  obtain ⟨hx, y', hy', rfl⟩ := hd
  intro hmem
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 hmem
  have hb : (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [X.iIter_succ_top s 0 s (s + 1 : ℕ) n _ (by simp) hb, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply] at hz
  apply hx
  have hker : y' - (X.i s (s + 1 : ℕ) hb n).hom z ∈ (X.iIter s 0 s n (by simp)).hom.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hy', hz, sub_self]
  have h0 : X.toPageInfty s n (y' - (X.i s (s + 1 : ℕ) hb n).hom z) = 0 :=
    (X.toPageInfty_eq_zero_iff _).2 (AddSubgroup.mem_iSup_of_mem s
      (AddSubgroup.mem_map_of_mem _ (X.ker_le_kernelIter s 0 s n (by simp) hker)))
  have hij : (X.j s n).hom ((X.i s (s + 1 : ℕ) hb n).hom z) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, X.i_j]
    rfl
  have h1 : X.toPageInfty s n ((X.i s (s + 1 : ℕ) hb n).hom z) = 0 :=
    (X.toPageInfty_eq_zero_iff _).2 (by rw [hij]; exact zero_mem _)
  rw [← sub_add_cancel y' ((X.i s (s + 1 : ℕ) hb n).hom z), map_add, h0, h1, add_zero]

/-- The `h₀`-tower couple `D^{s,n} = ℤ`, `i = 2·`, `E^{s,n} = ℤ/2`, `j` the reduction,
`k = 0` (the Adams couple of `π₀` of the 2-adic integers: `2ˢ` is detected by `h₀ˢ`). -/
def towerCouple : ExactCouple.{0} where
  D _ _ := AddCommGrpCat.of ℤ
  E _ _ := AddCommGrpCat.of (ZMod 2)
  i _ _ _ _ := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2)
  j _ _ := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  k _ _ _ _ _ _ := 0
  i_j _ _ _ _ := by
    ext
    rfl
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ℤ) hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 2).1 hx
    exact ⟨y, hy.symm⟩
  exact_j_k _ _ _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ZMod 2) _
    exact ⟨(x.val : ℤ), by change (((x.val : ℕ) : ℤ) : ZMod 2) = x; simp⟩
  exact_k_i _ _ _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ℤ) hx
    have hx' : 2 * x = 0 := hx
    exact ⟨0, by change (0 : ℤ) = x; omega⟩

/-- `iᵐ = 2ᵐ ·` on the tower couple. -/
theorem tower_iIter (m : ℕ) : ∀ (s t n : ℤ) (h : s + m = t) (y : ℤ),
    ((towerCouple.iIter m s t n h).hom y : ℤ) = 2 ^ m * y := by
  induction m with
  | zero =>
    intro s t n h y
    obtain rfl : t = s := by omega
    simp [ExactCouple.iIter]
    exact (one_mul y).symm
  | succ m ih =>
    intro s t n h y
    have := ih (s + 1) t n (by omega) y
    simp only [ExactCouple.iIter, AddCommGrpCat.hom_comp]
    change (2 : ℤ) * (show ℤ from (towerCouple.iIter m (s + 1) t n _).hom y) = _
    rw [this]
    exact (by ring : (2 : ℤ) * (2 ^ m * y) = 2 ^ (m + 1) * y)

/-- `F^s = 2ˢℤ` on the tower couple. -/
theorem tower_mem_filtration {s : ℕ} {n : ℤ} {y : ℤ} :
    (y : towerCouple.D 0 n) ∈ towerCouple.filtration s n ↔ ∃ z : ℤ, 2 ^ s * z = y := by
  refine AddMonoidHom.mem_range.trans ⟨fun ⟨z, hz⟩ => ⟨z, ?_⟩, fun ⟨z, hz⟩ => ⟨z, ?_⟩⟩
  · rw [← hz]; exact (tower_iIter s 0 s n _ z).symm
  · change ((towerCouple.iIter s 0 s n _).hom z : ℤ) = y; rw [tower_iIter]; exact hz

/-- On the tower couple `i` is injective, so there are no boundaries in `E_∞`. -/
theorem tower_kernelIter (m : ℕ) : ∀ s n, towerCouple.kernelIter m s n = ⊥ := by
  induction m with
  | zero => intro s n; rfl
  | succ m ih =>
    intro s n
    rw [ExactCouple.kernelIter, ih]
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : 2 * (show ℤ from x) = 0 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_comap.1 hx)
    exact AddSubgroup.mem_bot.2 (show (show ℤ from x) = 0 by omega)

/-- On the `h₀`-tower couple, `4 ∈ π₀` is detected in filtration `2` by the non-zero class
`[j 1]` (`h₀²` detects `4`).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem tower_detects_four :
    towerCouple.Detects (n := 0) (4 : ℤ) 2 (towerCouple.toPageInfty (2 : ℕ) 0 (1 : ℤ)) := by
  refine ⟨fun h => ?_, (1 : ℤ), ?_, rfl⟩
  · have h' := (towerCouple.toPageInfty_eq_zero_iff _).1 h
    simp only [tower_kernelIter, AddSubgroup.map_bot, iSup_bot] at h'
    exact absurd (AddSubgroup.mem_bot.1 h') (show ((1 : ℤ) : ZMod 2) ≠ 0 by decide)
  · exact (tower_iIter 2 0 (2 : ℕ) 0 _ 1).trans (by norm_num : (2 : ℤ) ^ 2 * 1 = 4)

/-- On the tower couple, `4` is detected by no class in filtration `1` (it lies in `F²`).
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem tower_not_detects_four_one (x : towerCouple.pageInfty (1 : ℕ) 0) :
    ¬ towerCouple.Detects (n := 0) (4 : ℤ) 1 x := fun hd =>
  hd.not_mem_filtration (tower_mem_filtration.2 ⟨1, by norm_num⟩)

/-- On the tower couple, `4` is weakly detected by `0` in filtration `1`.
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem tower_weaklyDetects_four_zero :
    towerCouple.WeaklyDetects (n := 0) (4 : ℤ) 1 0 :=
  Or.inr ⟨rfl, tower_mem_filtration.2 ⟨1, by norm_num⟩⟩

/-- On the tower couple, `2` (filtration exactly `1`) is not weakly detected by `0` in
filtration `1`.
Catalogue: ht-def-weakly-detected-homotopy-class. -/
theorem tower_not_weaklyDetects_two_zero :
    ¬ towerCouple.WeaklyDetects (n := 0) (2 : ℤ) 1 0 := by
  rintro (⟨hne, -⟩ | ⟨-, hmem⟩)
  · exact hne rfl
  · obtain ⟨z, hz⟩ := tower_mem_filtration.1 hmem
    rw [show (2 : ℤ) ^ (1 + 1) = 4 by norm_num] at hz
    omega

/-- `E_∞^{s,n} → ℤ/2` on the tower couple, the class of a cycle (`B_∞ = 0` there). -/
def towerInftyVal (s n : ℤ) : towerCouple.pageInfty s n →+ ZMod 2 :=
  QuotientAddGroup.lift _ (AddSubgroup.subtype _) fun x hx => by
    have hx' := AddSubgroup.mem_addSubgroupOf.1 hx
    simp only [tower_kernelIter, AddSubgroup.map_bot, iSup_bot] at hx'
    exact AddSubgroup.mem_bot.1 hx'

/-- `ℤ/2 → E_∞^{s,n}` on the tower couple (`k = 0`, so every class is a cycle). -/
def towerInftyOf (s n : ℤ) : ZMod 2 →+ towerCouple.pageInfty s n :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id (ZMod 2)).codRestrict _ fun x =>
    AddSubgroup.mem_iInf.2 fun m => by
      change (0 : towerCouple.E s n ⟶ towerCouple.D (s + 1) (n + 1)).hom x ∈
        towerCouple.imageIter m (s + 1) (n + 1)
      exact zero_mem _)

/-- The `E_∞`-class of `[j y]` is `y mod 2`. -/
theorem towerInftyVal_toPageInfty (s n : ℤ) (y : ℤ) :
    towerInftyVal s n (towerCouple.toPageInfty s n y) = (y : ZMod 2) := rfl

/-- `towerInftyVal ∘ towerInftyOf = id`. -/
theorem towerInftyVal_towerInftyOf (s n : ℤ) (z : ZMod 2) :
    towerInftyVal s n (towerInftyOf s n z) = z := rfl

/-- `E_∞^{s,n} → ℤ/2` is injective on the tower couple. -/
theorem towerInftyVal_injective (s n : ℤ) : Function.Injective (towerInftyVal s n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    have hz : (z : towerCouple.E s n) = 0 := hx
    rw [show z = 0 from Subtype.ext hz]
    rfl

/-- On the tower couple, `α` is weakly detected by `x` in filtration `s` iff `α = 2ˢ y` with
`y ≡ x mod 2`. -/
theorem tower_weaklyDetects_iff {n : ℤ} {α : ℤ} {s : ℕ} {x : towerCouple.pageInfty s n} :
    towerCouple.WeaklyDetects (n := n) α s x ↔
      ∃ y : ℤ, 2 ^ s * y = α ∧ (y : ZMod 2) = towerInftyVal s n x := by
  constructor
  · rintro (⟨-, y, hy, rfl⟩ | ⟨rfl, hmem⟩)
    · exact ⟨y, (tower_iIter s 0 s n _ y).symm.trans hy, rfl⟩
    · obtain ⟨z, hz⟩ := tower_mem_filtration.1 hmem
      refine ⟨2 * z, by rw [← hz]; ring, ?_⟩
      rw [map_zero]; push_cast
      exact mul_eq_zero_of_left rfl _
  · rintro ⟨y, hy, hx⟩
    by_cases h0 : towerInftyVal s n x = 0
    · right
      refine ⟨towerInftyVal_injective s n (h0.trans (map_zero _).symm), ?_⟩
      rw [h0] at hx
      obtain ⟨z, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 hx
      exact tower_mem_filtration.2 ⟨z, by rw [← hy]; ring⟩
    · left
      refine ⟨fun h => h0 (by rw [h, map_zero]), y, ?_, ?_⟩
      · exact (tower_iIter s 0 s n _ y).trans hy
      · exact towerInftyVal_injective s n ((towerInftyVal_toPageInfty s n y).trans hx)

/-- The multiplicative pairing of the `h₀`-tower couple with itself: multiplication of `ℤ` on
`π_*` and of `ℤ/2 = 𝔽₂[h₀]`-classes on `E_∞` (`h₀ˢ · h₀ˢ' = h₀ˢ⁺ˢ'`); the ring structure of
`π₀` of the 2-adic integers and of its Adams `E_∞`-page.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
def towerPairing : Pairing towerCouple towerCouple towerCouple where
  mul _ _ := (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)
  mulInfty s s' a b := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
      towerInftyOf _ _ (towerInftyVal s a x * towerInftyVal s' b y))
      (fun y y' => by rw [map_add, mul_add, map_add]))
    (fun x x' => by ext y; simp only [map_add, add_mul, AddMonoidHom.mk'_apply,
      AddMonoidHom.add_apply])
  weaklyDetects_mul {a b α β s s' x y} hα hβ := by
    obtain ⟨y₁, h₁, hx⟩ := tower_weaklyDetects_iff.1 hα
    obtain ⟨y₂, h₂, hy⟩ := tower_weaklyDetects_iff.1 hβ
    refine tower_weaklyDetects_iff.2 ⟨y₁ * y₂, ?_, ?_⟩
    · change 2 ^ (s + s') * (y₁ * y₂) = (show ℤ from α) * (show ℤ from β)
      rw [← h₁, ← h₂]; ring
    · change _ = towerInftyVal _ _ (towerInftyOf _ _ _)
      rw [towerInftyVal_towerInftyOf, ← hx, ← hy]; push_cast; rfl

/-- The tower couple carries a genuine pairing (its multiplicative structure).
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
theorem nonempty_pairing_towerCouple : Nonempty (Pairing towerCouple towerCouple towerCouple) :=
  ⟨towerPairing⟩

namespace Pairing

variable {Y Z : ExactCouple.{w}} (P : Pairing X Y Z)

/-- A hidden extension raises Adams filtration: `c` lies in filtration above `s + s'`.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
theorem HiddenExtension.lt {a b : ℤ} {α : X.D 0 a} {s s' u : ℕ} {ea : X.pageInfty s a}
    {eb : Y.pageInfty s' b} {c : Z.pageInfty u (a + b)} (h : P.HiddenExtension α ea eb c) :
    s + s' < u := by
  obtain ⟨hα, h0, ⟨β, hβ, hc⟩, -⟩ := h
  have hw := P.weaklyDetects_mul (Or.inl hα) (Or.inl hβ)
  rw [h0] at hw
  rcases hw with ⟨hne, -⟩ | ⟨-, hmem⟩
  · exact absurd rfl hne
  · by_contra hle
    exact hc.not_mem_filtration (Z.filtration_mono (by omega) _ hmem)

/-- Condition (3) is automatic when nothing non-zero lies above `b`'s filtration in its stem.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
theorem not_existsHigherLift {a b : ℤ} (α : X.D 0 a) {s' u : ℕ} (c : Z.pageInfty u (a + b))
    (hY : ∀ β ∈ Y.filtration (s' + 1) b, β = 0) : ¬ P.ExistsHigherLift α s' u c := by
  rintro ⟨β, s'', e, hlt, hβ, hc⟩
  obtain rfl := hY β (Y.filtration_mono (by omega : s' + 1 ≤ s'') _ hβ.mem_filtration)
  rw [map_zero] at hc
  exact hc.not_mem_filtration (zero_mem _)

/-- An eclipsed multiplication raises Adams filtration too.
Catalogue: ht-def-eclipsed-hidden-extension. -/
theorem IsEclipsed.lt {a b : ℤ} {α : X.D 0 a} {s s' u : ℕ} {ea : X.pageInfty s a}
    {eb : Y.pageInfty s' b} {c : Z.pageInfty u (a + b)} (h : P.IsEclipsed α ea eb c) :
    s + s' < u := by
  obtain ⟨hα, h0, ⟨β, hβ, hc⟩, -⟩ := h
  have hw := P.weaklyDetects_mul (Or.inl hα) (Or.inl hβ)
  rw [h0] at hw
  rcases hw with ⟨hne, -⟩ | ⟨-, hmem⟩
  · exact absurd rfl hne
  · by_contra hle
    exact hc.not_mem_filtration (Z.filtration_mono (by omega) _ hmem)

/-- An eclipsed multiplication is not a hidden extension.
Catalogue: ht-def-eclipsed-hidden-extension. -/
theorem IsEclipsed.not_hiddenExtension {a b : ℤ} {α : X.D 0 a} {s s' u : ℕ}
    {ea : X.pageInfty s a} {eb : Y.pageInfty s' b} {c : Z.pageInfty u (a + b)}
    (h : P.IsEclipsed α ea eb c) : ¬ P.HiddenExtension α ea eb c :=
  fun hh => hh.2.2.2 h.2.2.2

end Pairing

/-- On the tower couple, `2ˢ c` with `c` odd is detected by `[j c]` in filtration `s`. -/
theorem tower_detects_of {s : ℕ} {n : ℤ} {c y : ℤ} (hy : 2 ^ s * c = y) (hc : (c : ZMod 2) ≠ 0) :
    towerCouple.Detects (n := n) y s (towerCouple.toPageInfty s n c) :=
  ⟨fun h => hc ((towerInftyVal_toPageInfty s n c).symm.trans (by rw [h, map_zero])),
    c, (tower_iIter s 0 s n _ c).trans hy, rfl⟩

/-- The pairing `(α, β) ↦ 2αβ` of the tower couple with itself, with zero `E_∞`-pairing
(a product of classes of filtrations `s` and `s'` lies in filtration `s + s' + 1`). -/
def twiceMul : Pairing towerCouple towerCouple towerCouple where
  mul _ _ := (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ).comp (AddMonoidHom.mulLeft (2 : ℤ))
  mulInfty _ _ _ _ := 0
  weaklyDetects_mul {a b α β s s' x y} hα hβ := by
    obtain ⟨y₁, h₁, -⟩ := tower_weaklyDetects_iff.1 hα
    obtain ⟨y₂, h₂, -⟩ := tower_weaklyDetects_iff.1 hβ
    refine Or.inr ⟨rfl, tower_mem_filtration.2 ⟨y₁ * y₂, ?_⟩⟩
    change _ = 2 * (show ℤ from α) * (show ℤ from β)
    rw [← h₁, ← h₂]; ring

/-- `twiceMul` is `(α, β) ↦ 2αβ`. -/
theorem twiceMul_mul (a b : ℤ) (α β : ℤ) : twiceMul.mul a b α β = 2 * α * β := rfl

/-- For `twiceMul`, `1 · 1 = 2` is a hidden extension from `[1]` (filtration `0`) to `h₀ = [1]`
(filtration `1`): the `E_∞`-product vanishes, and no class of higher filtration multiplies to a
class detected by `h₀`.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
theorem twiceMul_hiddenExtension :
    twiceMul.HiddenExtension (a := 0) (b := 0) (1 : ℤ) (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ))
      (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ))
      (towerCouple.toPageInfty (1 : ℕ) (0 + 0) (1 : ℤ)) := by
  have hd : towerCouple.Detects (n := 0) (1 : ℤ) 0 (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ)) :=
    tower_detects_of (by norm_num) (by decide)
  refine ⟨hd, rfl, ⟨(1 : ℤ), hd, tower_detects_of (by rw [twiceMul_mul]; norm_num) (by decide)⟩, ?_⟩
  rintro ⟨β, s'', e, hlt, hβ, hc⟩
  obtain ⟨q, hq⟩ := tower_mem_filtration.1 hβ.mem_filtration
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine hc.not_mem_filtration (tower_mem_filtration.2 ⟨2 ^ r * q, ?_⟩)
  subst hq
  change (2 : ℤ) ^ (1 + 1) * (2 ^ r * q) = 2 * 1 * (2 ^ (0 + r + 1) * q)
  ring

/-- For `twiceMul`, the same product is not a hidden extension to `[1]` in filtration `2`: `2` has
Adams filtration exactly `1`.
Catalogue: ht-def-hidden-extension-adams-spectral-sequence. -/
theorem twiceMul_not_hiddenExtension_two :
    ¬ twiceMul.HiddenExtension (a := 0) (b := 0) (1 : ℤ)
      (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ)) (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ))
      (towerCouple.toPageInfty (2 : ℕ) (0 + 0) (1 : ℤ)) := by
  rintro ⟨-, -, ⟨β, hβ, hc⟩, -⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℤ, (b : towerCouple.D 0 0) = β := ⟨β, rfl⟩
  obtain ⟨q, hq⟩ := tower_mem_filtration.1 hc.mem_filtration
  refine hβ.not_mem_filtration (tower_mem_filtration.2 ⟨q, ?_⟩)
  change (2 : ℤ) ^ 2 * q = 2 * 1 * b at hq
  norm_num at hq ⊢
  omega

/-- The sum of two `h₀`-tower couples, `D^{s,n} = ℤ²`, `i = 2·`, `E^{s,n} = (ℤ/2)²`, `j` the
reduction, `k = 0`. -/
def towerCouple₂ : ExactCouple.{0} where
  D _ _ := AddCommGrpCat.of (ℤ × ℤ)
  E _ _ := AddCommGrpCat.of (ZMod 2 × ZMod 2)
  i _ _ _ _ :=
    AddCommGrpCat.ofHom ((AddMonoidHom.mulLeft (2 : ℤ)).prodMap (AddMonoidHom.mulLeft (2 : ℤ)))
  j _ _ := AddCommGrpCat.ofHom ((Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 2)))
  k _ _ _ _ _ _ := 0
  i_j _ _ _ _ := by
    ext x
    all_goals
      change (((2 : ℤ) * _ : ℤ) : ZMod 2) = 0
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ℤ × ℤ) hx
    have hx' : (((x.1 : ℤ) : ZMod 2), ((x.2 : ℤ) : ZMod 2)) = 0 := hx
    have h₁ := congrArg _root_.Prod.fst hx'
    have h₂ := congrArg _root_.Prod.snd hx'
    simp only [_root_.Prod.fst_zero, _root_.Prod.snd_zero] at h₁ h₂
    obtain ⟨y₁, hy₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.1 2).1 h₁
    obtain ⟨y₂, hy₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.2 2).1 h₂
    exact ⟨(y₁, y₂), Prod.ext hy₁.symm hy₂.symm⟩
  exact_j_k _ _ _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ZMod 2 × ZMod 2) _
    refine ⟨((x.1.val : ℤ), (x.2.val : ℤ)), Prod.ext ?_ ?_⟩
    · change (((x.1.val : ℕ) : ℤ) : ZMod 2) = x.1; simp
    · change (((x.2.val : ℕ) : ℤ) : ZMod 2) = x.2; simp
  exact_k_i _ _ _ _ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : ℤ × ℤ) hx
    have hx' : ((2 * x.1, 2 * x.2) : ℤ × ℤ) = 0 := hx
    have h₁ := congrArg _root_.Prod.fst hx'
    have h₂ := congrArg _root_.Prod.snd hx'
    simp only [_root_.Prod.fst_zero, _root_.Prod.snd_zero] at h₁ h₂
    exact ⟨0, by change ((0 : ℤ), (0 : ℤ)) = x; exact Prod.ext (by omega) (by omega)⟩

/-- `iᵐ = 2ᵐ ·` on `towerCouple₂`. -/
theorem tower₂_iIter (m : ℕ) : ∀ (s t n : ℤ) (h : s + m = t) (y : ℤ × ℤ),
    ((towerCouple₂.iIter m s t n h).hom y : ℤ × ℤ) = (2 ^ m * y.1, 2 ^ m * y.2) := by
  induction m with
  | zero =>
    intro s t n h y
    obtain rfl : t = s := by omega
    simp [ExactCouple.iIter]
    rfl
  | succ m ih =>
    intro s t n h y
    have := ih (s + 1) t n (by omega) y
    simp only [ExactCouple.iIter, AddCommGrpCat.hom_comp]
    change ((2 : ℤ) * ((towerCouple₂.iIter m (s + 1) t n _).hom y : ℤ × ℤ).1,
      (2 : ℤ) * ((towerCouple₂.iIter m (s + 1) t n _).hom y : ℤ × ℤ).2) = _
    rw [this]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- `F^s = 2ˢℤ²` on `towerCouple₂`. -/
theorem tower₂_mem_filtration {s : ℕ} {n : ℤ} {y : ℤ × ℤ} :
    (y : towerCouple₂.D 0 n) ∈ towerCouple₂.filtration s n ↔
      ∃ z : ℤ × ℤ, (2 ^ s * z.1, 2 ^ s * z.2) = y :=
  AddMonoidHom.mem_range.trans ⟨fun ⟨z, hz⟩ => ⟨z, (tower₂_iIter s 0 s n _ z).symm.trans hz⟩,
    fun ⟨z, hz⟩ => ⟨z, (tower₂_iIter s 0 s n _ z).trans hz⟩⟩

/-- On `towerCouple₂` `i` is injective, so there are no boundaries in `E_∞`. -/
theorem tower₂_kernelIter (m : ℕ) : ∀ s n, towerCouple₂.kernelIter m s n = ⊥ := by
  induction m with
  | zero => intro s n; rfl
  | succ m ih =>
    intro s n
    rw [ExactCouple.kernelIter, ih]
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : ((2 * (x : ℤ × ℤ).1, 2 * (x : ℤ × ℤ).2) : ℤ × ℤ) = 0 :=
      AddSubgroup.mem_bot.1 (AddSubgroup.mem_comap.1 hx)
    have h₁ := congrArg _root_.Prod.fst hx'
    have h₂ := congrArg _root_.Prod.snd hx'
    simp only [_root_.Prod.fst_zero, _root_.Prod.snd_zero] at h₁ h₂
    exact AddSubgroup.mem_bot.2
      (Prod.ext (show (x : ℤ × ℤ).1 = 0 by omega) (show (x : ℤ × ℤ).2 = 0 by omega))

/-- `E_∞^{s,n} → (ℤ/2)²` on `towerCouple₂`, the class of a cycle (`B_∞ = 0` there). -/
def tower₂InftyVal (s n : ℤ) : towerCouple₂.pageInfty s n →+ ZMod 2 × ZMod 2 :=
  QuotientAddGroup.lift _ (AddSubgroup.subtype _) fun x hx => by
    have hx' := AddSubgroup.mem_addSubgroupOf.1 hx
    simp only [tower₂_kernelIter, AddSubgroup.map_bot, iSup_bot] at hx'
    exact AddSubgroup.mem_bot.1 hx'

/-- The `E_∞`-class of `[j y]` is `y mod 2`. -/
theorem tower₂InftyVal_toPageInfty (s n : ℤ) (y : ℤ × ℤ) :
    tower₂InftyVal s n (towerCouple₂.toPageInfty s n y) = ((y.1 : ZMod 2), (y.2 : ZMod 2)) := rfl

/-- On `towerCouple₂`, `2ˢ c` with `c ≢ 0 mod 2` is detected by `[j c]` in filtration
`s`. -/
theorem tower₂_detects_of {s : ℕ} {n : ℤ} {c y : ℤ × ℤ} (hy : (2 ^ s * c.1, 2 ^ s * c.2) = y)
    (hc : ((c.1 : ZMod 2), (c.2 : ZMod 2)) ≠ 0) :
    towerCouple₂.Detects (n := n) y s (towerCouple₂.toPageInfty s n c) :=
  ⟨fun h => hc ((tower₂InftyVal_toPageInfty s n c).symm.trans (by rw [h, map_zero])),
    c, (tower₂_iIter s 0 s n _ c).trans hy, rfl⟩

/-- On `towerCouple₂`, a class weakly detected by `x` in filtration `s` is `2ˢ c` with the
second coordinate of `c` reducing to that of `x`. -/
theorem tower₂_weaklyDetects {n : ℤ} {β : ℤ × ℤ} {s : ℕ} {x : towerCouple₂.pageInfty s n}
    (h : towerCouple₂.WeaklyDetects (n := n) β s x) :
    ∃ c : ℤ × ℤ, 2 ^ s * c.1 = β.1 ∧ 2 ^ s * c.2 = β.2 ∧
      (c.2 : ZMod 2) = (tower₂InftyVal s n x).2 := by
  rcases h with ⟨-, y, hy, rfl⟩ | ⟨rfl, hmem⟩
  · have h' := (tower₂_iIter s 0 s n _ y).symm.trans hy
    have h₁ := congrArg _root_.Prod.fst h'
    have h₂ := congrArg _root_.Prod.snd h'
    exact ⟨y, h₁, h₂, rfl⟩
  · obtain ⟨z, rfl⟩ := tower₂_mem_filtration.1 hmem
    refine ⟨(2 * z.1, 2 * z.2), by dsimp only; ring, by dsimp only; ring, ?_⟩
    rw [map_zero]; push_cast
    exact mul_eq_zero_of_left rfl _

/-- The pairing of the tower couple with `towerCouple₂` given by `α · (m, n) = α (2m + n)`
on `π_*` and `x · (y₁, y₂) = x y₂` on `E_∞`. -/
def eclipsePairing : Pairing towerCouple towerCouple₂ towerCouple where
  mul _ _ := (AddMonoidHom.mk' (fun α : ℤ => AddMonoidHom.mk' (fun β : ℤ × ℤ => α * (2 * β.1 + β.2))
      (fun β β' => by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun α α' => AddMonoidHom.ext fun β => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring) : ℤ →+ ℤ × ℤ →+ ℤ)
  mulInfty s s' a b := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
      towerInftyOf _ _ (towerInftyVal s a x * (tower₂InftyVal s' b y).2))
      (fun y y' => by rw [map_add, Prod.snd_add, mul_add, map_add]))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp only [map_add, add_mul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply])
  weaklyDetects_mul {a b α β s s' x y} hα hβ := by
    obtain ⟨y₁, h₁, hx⟩ := tower_weaklyDetects_iff.1 hα
    obtain ⟨c, hc₁, hc₂, hy⟩ := tower₂_weaklyDetects hβ
    refine tower_weaklyDetects_iff.2 ⟨y₁ * (2 * c.1 + c.2), ?_, ?_⟩
    · change 2 ^ (s + s') * (y₁ * (2 * c.1 + c.2)) =
        (show ℤ from α) * (2 * (show ℤ × ℤ from β).1 + (show ℤ × ℤ from β).2)
      rw [← h₁, ← hc₁, ← hc₂]; ring
    · change _ = towerInftyVal _ _ (towerInftyOf _ _ _)
      rw [towerInftyVal_towerInftyOf, ← hx, ← hy]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- `eclipsePairing` is `(α, (m, n)) ↦ α (2m + n)` on `π_*`. -/
theorem eclipsePairing_mul (a b : ℤ) (α : ℤ) (β : ℤ × ℤ) :
    eclipsePairing.mul a b α β = α * (2 * β.1 + β.2) := rfl

/-- The `1`-multiplication from `[(1, 0)]` (filtration `0`) to `h₀ = [1]` (filtration `1`) is
eclipsed: the `E_∞`-product vanishes and `1 · (1, 0) = 2` is detected by `h₀`, but so is
`1 · (0, 2) = 2`, where `(0, 2)` is detected by `[(0, 1)]` in the higher filtration `1`.
Catalogue: ht-def-eclipsed-hidden-extension. -/
theorem eclipsePairing_isEclipsed :
    eclipsePairing.IsEclipsed (a := 0) (b := 0) (1 : ℤ)
      (towerCouple.toPageInfty (0 : ℕ) 0 (1 : ℤ))
      (towerCouple₂.toPageInfty (0 : ℕ) 0 ((1, 0) : ℤ × ℤ))
      (towerCouple.toPageInfty (1 : ℕ) (0 + 0) (1 : ℤ)) := by
  have hc (β : ℤ × ℤ) (hβ : 2 * β.1 + β.2 = 2) : towerCouple.Detects
      (eclipsePairing.mul 0 0 (1 : ℤ) β) 1 (towerCouple.toPageInfty (1 : ℕ) (0 + 0) (1 : ℤ)) :=
    tower_detects_of (by rw [eclipsePairing_mul, one_mul, hβ]; norm_num) (by decide)
  refine ⟨tower_detects_of (by norm_num) (by decide), ?_,
    ⟨((1, 0) : ℤ × ℤ), tower₂_detects_of (by norm_num) (by decide), hc _ (by norm_num)⟩,
    ((0, 2) : ℤ × ℤ), 1, towerCouple₂.toPageInfty (1 : ℕ) 0 ((0, 1) : ℤ × ℤ), Nat.zero_lt_one,
    tower₂_detects_of (by norm_num) (by decide), hc _ (by norm_num)⟩
  change towerInftyOf _ _ (((1 : ℤ) : ZMod 2) * ((0 : ℤ) : ZMod 2)) = 0
  rw [Int.cast_zero, mul_zero, map_zero]

variable {P : SteenrodAlgebra.MinimalResolution}

/-- `Θ_i` has Adams filtration exactly `2`: it is not in `F³`.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem IsKervaireElement.not_mem_filtration {ι : X.ExtIdentification P} {i : ℕ} {hi : 1 ≤ i}
    {l : P.CocycleLift 1 (P.adamsH i)} {θ : X.D 0 ((2 : ℕ) - (2 ^ (i + 1) : ℕ))}
    (h : IsKervaireElement ι i hi l θ) : θ ∉ X.filtration (2 + 1) _ := by
  obtain ⟨x, -, hd⟩ := h
  exact hd.not_mem_filtration

/-- `Θ_i` is non-zero.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem IsKervaireElement.ne_zero {ι : X.ExtIdentification P} {i : ℕ} {hi : 1 ≤ i}
    {l : P.CocycleLift 1 (P.adamsH i)} {θ : X.D 0 ((2 : ℕ) - (2 ^ (i + 1) : ℕ))}
    (h : IsKervaireElement ι i hi l θ) : θ ≠ 0 := by
  rintro rfl
  exact h.not_mem_filtration (zero_mem _)

/-- If `h_i²` vanishes in `E₂`, there is no `Θ_i`: a zero permanent cycle has zero `E_∞`-class.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem not_isKervaireElement_of_eq_zero (ι : X.ExtIdentification P) (i : ℕ) (hi : 1 ≤ i)
    (l : P.CocycleLift 1 (P.adamsH i)) (θ : X.D 0 ((2 : ℕ) - (2 ^ (i + 1) : ℕ)))
    (h0 : ι.toPage 2 (2 ^ (i + 1)) (P.kervaireClass i hi l) = 0) :
    ¬ IsKervaireElement ι i hi l θ := by
  rintro ⟨x, ⟨z, hz, h2, hinf⟩, hx, -⟩
  rw [h0] at h2
  apply hx
  rw [← hinf]
  have h2' := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h2)
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    (AddSubgroup.mem_iSup_of_mem (2 : ℕ+).natPred h2'))

/-- Taking the degree-`t` part is idempotent. -/
theorem degreePart_idem (s t : ℕ)
    (φ : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ SteenrodAlgebra 2) →ₗ[SteenrodAlgebra 2]
      Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 2) (SteenrodAlgebra 2))
        (SteenrodAlgebra.augmentation 2)) :
    P.degreePart s t (P.degreePart s t φ) = P.degreePart s t φ := by
  apply Finsupp.lhom_ext
  intro g b
  by_cases hg : P.deg s g = t <;>
    simp [MinimalFreeResolution.degreePart, hg]

/-- The identification `E₂ ≅ Ext` kills a cochain exactly when its degree-`t` part is zero.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem ExtIdentification.toPage_eq_zero_iff (ι : X.ExtIdentification P) (s t : ℕ)
    (φ : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ SteenrodAlgebra 2) →ₗ[SteenrodAlgebra 2]
      Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 2) (SteenrodAlgebra 2))
        (SteenrodAlgebra.augmentation 2)) :
    ι.toPage s t φ = 0 ↔ P.degreePart s t φ = 0 := by
  constructor
  · intro h
    exact ι.injective s t _ (degreePart_idem s t φ) (by rw [ι.toPage_degreePart, h])
  · intro h
    rw [← ι.toPage_degreePart, h, map_zero]

section Collapsing

variable (P)

/-- The cochains `C_s → 𝔽₂` on a minimal resolution. -/
abbrev Cochain (s : ℕ) :=
  ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ SteenrodAlgebra 2) →ₗ[SteenrodAlgebra 2]
    Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 2) (SteenrodAlgebra 2))
      (SteenrodAlgebra.augmentation 2)

/-- Taking the degree-`t` part is additive. -/
def degreePartHom (s t : ℕ) : Cochain P s →+ Cochain P s :=
  AddMonoidHom.mk' (P.degreePart s t) fun φ ψ => by
    apply Finsupp.lhom_ext
    intro g b
    by_cases hg : P.deg s g = t <;> simp [MinimalFreeResolution.degreePart, hg]

/-- `E^{s,n}` of the collapsing couple of `P`, the cochains `C_s → 𝔽₂` of internal degree
`s - n` (zero unless `s ≥ 0` and `s - n ≥ 0`). -/
def collapsingE (s n : ℤ) : AddSubgroup (Cochain P s.toNat) where
  carrier := {φ | P.degreePart s.toNat (s - n).toNat φ = φ ∧ (s < 0 ∨ s - n < 0 → φ = 0)}
  zero_mem' := ⟨map_zero (degreePartHom P s.toNat (s - n).toNat), fun _ => rfl⟩
  add_mem' {φ ψ} hφ hψ := ⟨(map_add (degreePartHom P s.toNat (s - n).toNat) φ ψ).trans
    (congrArg₂ (· + ·) hφ.1 hψ.1), fun h => by rw [hφ.2 h, hψ.2 h, add_zero]⟩
  neg_mem' {φ} hφ := ⟨(map_neg (degreePartHom P s.toNat (s - n).toNat) φ).trans
    (congrArg Neg.neg hφ.1), fun h => by rw [hφ.2 h, neg_zero]⟩

theorem mem_collapsingE {s n : ℤ} {φ : Cochain P s.toNat} :
    φ ∈ collapsingE P s n ↔
      P.degreePart s.toNat (s - n).toNat φ = φ ∧ (s < 0 ∨ s - n < 0 → φ = 0) :=
  Iff.rfl

/-- `D^{s,n}` of the collapsing couple of `P`, the families in `∏_{s'} E^{s',n}` vanishing
below `s`. -/
def collapsingD (s n : ℤ) : AddSubgroup (∀ s' : ℤ, collapsingE P s' n) where
  carrier := {f | ∀ s' < s, f s' = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg s' hs := by rw [Pi.add_apply, hf s' hs, hg s' hs, add_zero]
  neg_mem' hf s' hs := by rw [Pi.neg_apply, hf s' hs, neg_zero]

theorem collapsingD_mono {s₀ s₁ : ℤ} (h : s₀ ≤ s₁) (n : ℤ) :
    collapsingD P s₁ n ≤ collapsingD P s₀ n :=
  fun _ hf s' hs => hf s' (lt_of_lt_of_le hs h)

/-- The collapsing couple of a minimal resolution `P`: `E^{s,n}` the degree-`(s - n)`
cochains on `C_s`, `D^{s,n} = ∏_{s' ≥ s} E^{s',n}`, `i` the inclusion of tails, `j` the projection,
`k = 0`; its spectral sequence has `E₂ = E_∞ = E = Ext_A(𝔽₂, 𝔽₂)`. -/
def collapsingCouple : ExactCouple.{0} where
  D s n := AddCommGrpCat.of (collapsingD P s n)
  E s n := AddCommGrpCat.of (collapsingE P s n)
  i _ _ h n := AddCommGrpCat.ofHom (AddSubgroup.inclusion (collapsingD_mono P (by omega) n))
  j s n := AddCommGrpCat.ofHom
    ((Pi.evalAddMonoidHom (fun s' => collapsingE P s' n) s).comp (collapsingD P s n).subtype)
  k _ _ _ _ _ _ := 0
  i_j s₀ _ h _ := by
    refine AddCommGrpCat.ext fun f => ?_
    exact f.2 s₀ (by omega)
  j_k _ _ _ _ _ _ := Limits.comp_zero
  k_i _ _ _ _ _ _ := Limits.zero_comp
  exact_i_j s₀ s₁ h n := by
    rw [ShortComplex.ab_exact_iff]
    intro (f : collapsingD P s₀ n) hf
    refine ⟨⟨f.1, fun s' hs => ?_⟩, rfl⟩
    rcases lt_or_eq_of_le (show s' ≤ s₀ by omega) with hs' | rfl
    · exact f.2 s' hs'
    · exact hf
  exact_j_k s₀ _ _ n₀ _ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (e : collapsingE P s₀ n₀) _
    refine ⟨⟨Pi.single (M := fun s' => collapsingE P s' n₀) s₀ e, fun s' hs => ?_⟩, ?_⟩
    · exact Pi.single_eq_of_ne (M := fun s' => collapsingE P s' n₀) (show s' ≠ s₀ by omega) e
    · exact Pi.single_eq_same (M := fun s' => collapsingE P s' n₀) s₀ e
  exact_k_i s₀ s₁ h n₀ n₁ _ := by
    rw [ShortComplex.ab_exact_iff]
    intro (f : collapsingD P s₁ n₁) hf
    refine ⟨0, ?_⟩
    rw [map_zero]
    have hf' : (f : ∀ s', collapsingE P s' n₁) = 0 := congrArg Subtype.val hf
    exact (Subtype.ext hf').symm

/-- On the collapsing couple `i` is injective, so there are no boundaries. -/
theorem collapsing_kernelIter (m : ℕ) : ∀ s n, (collapsingCouple P).kernelIter m s n = ⊥ := by
  induction m with
  | zero => intro s n; rfl
  | succ m ih =>
    intro s n
    rw [ExactCouple.kernelIter, ih]
    refine eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 (Subtype.ext ?_)
    have hx' := congrArg Subtype.val (AddSubgroup.mem_bot.1 (AddSubgroup.mem_comap.1 hx))
    exact hx'

/-- On the collapsing couple every class is a cycle (`k = 0`). -/
theorem collapsing_mem_cycles (m : ℕ) (s n : ℤ) (x : collapsingE P s n) :
    x ∈ ((collapsingCouple P).imageIter m (s + 1) (n + 1)).comap
      ((collapsingCouple P).k s (s + 1) rfl n (n + 1) rfl).hom := by
  change (0 : (collapsingCouple P).E s n ⟶ (collapsingCouple P).D (s + 1) (n + 1)).hom x ∈
    (collapsingCouple P).imageIter m (s + 1) (n + 1)
  exact zero_mem _

/-- The degree-`t` part of a cochain, as a class of `E^{s,s-t}`. -/
def collapsingCocycle (s t : ℕ) : Cochain P s →+ collapsingE P s ((s : ℤ) - t) :=
  (degreePartHom P s t).codRestrict _ fun φ => (mem_collapsingE P).2
    ⟨by
      rw [show ((s : ℤ) - ((s : ℤ) - t)).toNat = t by omega]
      exact degreePart_idem s t φ, fun h => absurd h (by omega)⟩

/-- The tautological identification `Ext^{s,t} → E₂^{s,s-t}` of the collapsing couple. -/
def collapsingToPage (s t : ℕ) : Cochain P s →+ (collapsingCouple P).page 2 s ((s : ℤ) - t) :=
  (QuotientAddGroup.mk' _).comp
    ((collapsingCocycle P s t).codRestrict _ fun _ => collapsing_mem_cycles P _ _ _ _)

/-- The tautological `ExtIdentification` of the collapsing couple. -/
def collapsingExtIdentification : (collapsingCouple P).ExtIdentification P where
  toPage := collapsingToPage P
  toPage_degreePart s t φ :=
    congrArg (QuotientAddGroup.mk' _) (Subtype.ext (Subtype.ext (degreePart_idem s t φ)))
  injective s t φ hφ h0 := by
    have h1 := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
    rw [collapsing_kernelIter, AddSubgroup.map_bot] at h1
    have h2 : P.degreePart s t φ = 0 := congrArg Subtype.val (AddSubgroup.mem_bot.1 h1)
    rw [← hφ, h2]
  surjective s t := by
    intro e
    induction e using QuotientAddGroup.induction_on with
    | H z =>
      obtain ⟨⟨ψ, hψ⟩, -⟩ := z
      have hdeg := ((mem_collapsingE P).1 hψ).1
      rw [show ((s : ℤ) - ((s : ℤ) - t)).toNat = t by omega] at hdeg
      exact ⟨ψ, congrArg (QuotientAddGroup.mk' _) (Subtype.ext (Subtype.ext hdeg))⟩

/-- On the collapsing couple of `P` with its tautological identification `E₂ = Ext`, a class `Θ_i`
exists as soon as `h_i²` is non-zero: `h_i²` placed in filtration `2` is detected by itself.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem collapsing_isKervaireElement (i : ℕ) (hi : 1 ≤ i) (l : P.CocycleLift 1 (P.adamsH i))
    (h : P.degreePart 2 (2 ^ (i + 1)) (P.kervaireClass i hi l) ≠ 0) :
    ∃ θ, IsKervaireElement (collapsingExtIdentification P) i hi l θ := by
  let c := collapsingCocycle P 2 (2 ^ (i + 1)) (P.kervaireClass i hi l)
  let y : (collapsingCouple P).D (2 : ℕ) ((2 : ℕ) - (2 ^ (i + 1) : ℕ)) :=
    ⟨Pi.single (M := fun s' => collapsingE P s' ((2 : ℕ) - (2 ^ (i + 1) : ℕ))) ((2 : ℕ) : ℤ) c,
      fun s' hs =>
        Pi.single_eq_of_ne (M := fun s' => collapsingE P s' ((2 : ℕ) - (2 ^ (i + 1) : ℕ)))
          (show s' ≠ ((2 : ℕ) : ℤ) by omega) c⟩
  refine ⟨((collapsingCouple P).iIter 2 0 (2 : ℕ) _ (zero_add _)).hom y,
    (collapsingCouple P).toPageInfty (2 : ℕ) _ y,
    ⟨c, AddSubgroup.mem_iInf.2 fun m => collapsing_mem_cycles P m _ _ c, rfl, ?_⟩, ?_, y, rfl, rfl⟩
  · exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext
      (Pi.single_eq_same (M := fun s' => collapsingE P s' ((2 : ℕ) - (2 ^ (i + 1) : ℕ))) _ c).symm)
  · intro h0
    rw [toPageInfty_eq_zero_iff] at h0
    simp only [collapsing_kernelIter, AddSubgroup.map_bot, iSup_bot, AddSubgroup.mem_bot] at h0
    have hc : c = 0 :=
      (Pi.single_eq_same (M := fun s' => collapsingE P s' ((2 : ℕ) - (2 ^ (i + 1) : ℕ))) _
        c).symm.trans h0
    exact h (congrArg Subtype.val hc)

end Collapsing

end CategoryTheory.ExactCouple

namespace SteenrodAlgebra.MinimalResolution

variable (P : MinimalResolution)

/-- `h_i²` is `1` on a generator of `C_2` that the lift of `h_i` sends to a generator of
internal degree `2^i`.
Catalogue: ht-def-kervaire-invariant-class. -/
theorem kervaireClass_single_of_deg (i : ℕ) (hi : 1 ≤ i) (l : P.CocycleLift 1 (P.adamsH i))
    (g : {g : ℕ // (g : ℕ∞) < P.rank 2}) (g' : {g : ℕ // (g : ℕ∞) < P.rank 1})
    (hl : l.f 1 (single g 1) = single g' 1) (hg : P.deg 1 g' = 2 ^ i) :
    P.kervaireClass i hi l (single g 1) = Submodule.Quotient.mk 1 := by
  show P.adamsH i (l.f 1 (single g 1)) = _
  rw [hl]
  simp [MinimalResolution.adamsH, MinimalFreeResolution.degreeClass, hg]

/-- `h_i²` is `0` on a generator of `C_2` that the lift sends to a generator of another degree
(so `h_i²` is not `h_{i+1}h_i` or a degree-`2^{i+1}` generator class).
Catalogue: ht-def-kervaire-invariant-class. -/
theorem kervaireClass_single_of_ne (i : ℕ) (hi : 1 ≤ i) (l : P.CocycleLift 1 (P.adamsH i))
    (g : {g : ℕ // (g : ℕ∞) < P.rank 2}) (g' : {g : ℕ // (g : ℕ∞) < P.rank 1})
    (hl : l.f 1 (single g 1) = single g' 1) (hg : P.deg 1 g' ≠ 2 ^ i) :
    P.kervaireClass i hi l (single g 1) = 0 := by
  show P.adamsH i (l.f 1 (single g 1)) = _
  rw [hl]
  simp [MinimalResolution.adamsH, MinimalFreeResolution.degreeClass, hg]

end SteenrodAlgebra.MinimalResolution

namespace SteenrodAlgebra.MinimalResolution.Prep

open Polynomial Finsupp

local notation "𝔸" => _root_.SteenrodAlgebra 2
local notation "𝔽A" => FreeAlgebra (ZMod 2) _root_.SteenrodAlgebra.Generator

/-- The quotient map `𝔽₂⟨β, Sqⁱ⟩ → A`. -/
noncomputable abbrev mkA : 𝔽A →ₐ[ZMod 2] 𝔸 :=
  RingQuot.mkAlgHom (ZMod 2) (_root_.SteenrodAlgebra.AdemRel 2)

/-- The weight map on the free algebra: `g ↦ [g] T^{|g|}`. -/
noncomputable def weightFree : 𝔽A →ₐ[ZMod 2] 𝔸[X] :=
  FreeAlgebra.lift (ZMod 2) fun g =>
    C (mkA (FreeAlgebra.ι (ZMod 2) g)) * X ^ _root_.SteenrodAlgebra.Generator.degree 2 g

/-- `w` is homogeneous of degree `n` for the weight map. -/
def IsWeighted (n : ℕ) (w : 𝔽A) : Prop :=
  weightFree w = C (mkA w) * X ^ n

theorem isWeighted_ι (g : _root_.SteenrodAlgebra.Generator) :
    IsWeighted (g.degree 2) (FreeAlgebra.ι (ZMod 2) g) := by
  simp [IsWeighted, weightFree, FreeAlgebra.lift_ι_apply]

theorem isWeighted_mul {n m : ℕ} {u v : 𝔽A} (hu : IsWeighted n u) (hv : IsWeighted m v) :
    IsWeighted (n + m) (u * v) := by
  unfold IsWeighted at *
  rw [map_mul, hu, hv, map_mul, map_mul, pow_add, mul_assoc, ← mul_assoc (X ^ n), X_pow_mul,
    mul_assoc, mul_assoc]

theorem isWeighted_add {n : ℕ} {u v : 𝔽A} (hu : IsWeighted n u) (hv : IsWeighted n v) :
    IsWeighted n (u + v) := by
  unfold IsWeighted at *
  rw [map_add, hu, hv, map_add, map_add, add_mul]

theorem isWeighted_smul {n : ℕ} (c : ZMod 2) {u : 𝔽A} (hu : IsWeighted n u) :
    IsWeighted n (c • u) := by
  unfold IsWeighted at *
  rw [map_smul, hu, map_smul, ← smul_C, smul_mul_assoc]

theorem isWeighted_sum {n : ℕ} {ι : Type*} (s : Finset ι) (u : ι → 𝔽A)
    (hu : ∀ i ∈ s, IsWeighted n (u i)) : IsWeighted n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsWeighted]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeighted_add (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem isWeighted_list (l : List _root_.SteenrodAlgebra.Generator) :
    IsWeighted (l.map (_root_.SteenrodAlgebra.Generator.degree 2)).sum
      (l.map (FreeAlgebra.ι (ZMod 2))).prod := by
  induction l with
  | nil => simp [IsWeighted]
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact isWeighted_mul (isWeighted_ι g) ih

/-- The weight map respects the Adem relations at `p = 2`. -/
theorem weightFree_rel ⦃x y : 𝔽A⦄ (h : _root_.SteenrodAlgebra.AdemRel 2 x y) :
    weightFree x = weightFree y := by
  have key : ∀ n, IsWeighted n x → IsWeighted n y → weightFree x = weightFree y := by
    intro n hx hy
    rw [hx, hy, RingQuot.mkAlgHom_rel (ZMod 2) h]
  cases h with
  | power_zero =>
    refine key 0 ?_ ?_
    · exact isWeighted_ι (.power 0)
    · simp [IsWeighted]
  | bockstein_two _ =>
    exact key 1 (isWeighted_ι .bockstein) (isWeighted_ι (.power 1))
  | adem_two a b _ ha hab =>
    refine key (a + b) (isWeighted_mul (isWeighted_ι (.power a)) (isWeighted_ι (.power b))) ?_
    refine isWeighted_sum _ _ fun j hj => isWeighted_smul _ ?_
    have hj : j ≤ a := by
      have := Finset.mem_range.mp hj
      omega
    have h := isWeighted_mul (isWeighted_ι (.power (a + b - j))) (isWeighted_ι (.power j))
    simp only [_root_.SteenrodAlgebra.Generator.degree, if_true] at h
    rwa [Nat.sub_add_cancel (by omega)] at h
  | bockstein_sq h => exact absurd rfl h
  | adem_odd _ _ h => exact absurd rfl h
  | adem_odd_bockstein _ _ h => exact absurd rfl h

/-- The weight map `Φ : A → A[T]`, `Sqⁱ ↦ Sqⁱ Tⁱ`. -/
noncomputable def weight : 𝔸 →ₐ[ZMod 2] 𝔸[X] :=
  RingQuot.liftAlgHom (ZMod 2) ⟨weightFree, weightFree_rel⟩

theorem weight_mkA (w : 𝔽A) : weight (mkA w) = weightFree w :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Products of homogeneous elements are homogeneous: `Aⁱ Aʲ ⊆ Aⁱ⁺ʲ`. -/
theorem homogeneous_mul {i j : ℕ} {a b : 𝔸} (ha : a ∈ _root_.SteenrodAlgebra.homogeneous 2 i)
    (hb : b ∈ _root_.SteenrodAlgebra.homogeneous 2 j) :
    a * b ∈ _root_.SteenrodAlgebra.homogeneous 2 (i + j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l₁, h₁, rfl⟩ := ha
      obtain ⟨l₂, h₂, rfl⟩ := hb
      refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
      · simp [h₁, h₂]
      · simp [List.prod_append]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem one_mem_homogeneous : (1 : 𝔸) ∈ _root_.SteenrodAlgebra.homogeneous 2 0 :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

/-- On `Aⁿ` the weight map is `x ↦ x Tⁿ`. -/
theorem weight_of_mem {n : ℕ} {x : 𝔸} (hx : x ∈ _root_.SteenrodAlgebra.homogeneous 2 n) :
    weight x = C x * X ^ n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have h := isWeighted_list l
    rw [hl] at h
    rw [weight_mkA]
    exact h
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_mul]
  | smul c x _ hx => rw [map_smul, hx, ← smul_C, smul_mul_assoc]

/-- Every coefficient of `Φ x` is homogeneous: the `n`-th lies in `Aⁿ`. -/
theorem coeff_weight_mem (x : 𝔸) (n : ℕ) :
    (weight x).coeff n ∈ _root_.SteenrodAlgebra.homogeneous 2 n := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) _ x
  rw [weight_mkA]
  induction w generalizing n with
  | grade0 r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r one_mem_homogeneous
    · exact zero_mem _
  | grade1 g =>
    rw [isWeighted_ι g, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      exact Submodule.subset_span ⟨[g], by simp, by simp⟩
    · exact zero_mem _
  | mul a b ha hb =>
    rw [map_mul, coeff_mul]
    refine sum_mem fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp]
    exact homogeneous_mul (ha p.1) (hb p.2)
  | add a b ha hb =>
    rw [map_add, coeff_add]
    exact add_mem (ha n) (hb n)

/-- Evaluation `A[T] → A` at `T = 1`. -/
noncomputable def evalOne : 𝔸[X] →+* 𝔸 :=
  eval₂RingHom' (RingHom.id 𝔸) 1 fun _ => Commute.one_right _

theorem evalOne_apply (p : 𝔸[X]) : evalOne p = ∑ n ∈ p.support, p.coeff n := by
  simp [evalOne, eval₂RingHom', eval₂_eq_sum, Polynomial.sum_def]

/-- `Φ` followed by `T ↦ 1` is the identity. -/
theorem evalOne_weight (x : 𝔸) : evalOne (weight x) = x := by
  let e : 𝔸[X] →ₐ[ZMod 2] 𝔸 :=
    { evalOne with
      commutes' := fun r => by
        simp [evalOne, eval₂RingHom', Polynomial.algebraMap_apply] }
  have h : e.comp weight = AlgHom.id (ZMod 2) 𝔸 := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    change e (weight (mkA (FreeAlgebra.ι (ZMod 2) g))) = mkA (FreeAlgebra.ι (ZMod 2) g)
    rw [weight_mkA, isWeighted_ι g]
    simp [e, evalOne, eval₂RingHom']
  exact congrArg (fun f : 𝔸 →ₐ[ZMod 2] 𝔸 => f x) h

theorem coeff_weight_coe (d : DirectSum ℕ fun n => _root_.SteenrodAlgebra.homogeneous 2 n)
    (k : ℕ) : (weight (DirectSum.coeAddMonoidHom _ d)).coeff k = (d k : 𝔸) := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [DirectSum.coeAddMonoidHom_of, weight_of_mem y.2, coeff_C_mul_X_pow]
    by_cases h : n = k
    · subst h
      simp
    · rw [if_neg (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      rfl
  | add a b ha hb => rw [map_add, map_add, coeff_add, ha, hb, DirectSum.add_apply,
      Submodule.coe_add]

/-- The degree-`n` parts `Aⁿ` form an internal direct sum decomposition of `A`. -/
theorem isInternal_homogeneous :
    DirectSum.IsInternal (_root_.SteenrodAlgebra.homogeneous 2) := by
  constructor
  · intro d₁ d₂ h
    ext k
    have := congrArg (fun x => (weight x).coeff k) h
    simpa [coeff_weight_coe] using this
  · intro x
    refine ⟨∑ n ∈ (weight x).support,
      DirectSum.of (fun n => _root_.SteenrodAlgebra.homogeneous 2 n) n
        ⟨(weight x).coeff n, coeff_weight_mem x n⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← evalOne_apply, evalOne_weight]

section Existence

open DirectSum

/-- `C[R, r]`: the free module on the generators `s*_g`, `g < r`. -/
local notation "C[" R ", " r "]" => {g : ℕ // (g : ℕ∞) < r} →₀ R

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedRing 𝒜]

/-- The component of `a` in degree `t - j` if `j ≤ t`, else `0`. -/
noncomputable def cmp (t j : ℕ) (a : R) : R :=
  if j ≤ t then (decompose 𝒜 a (t - j) : R) else 0

theorem cmp_zero (t j : ℕ) : cmp 𝒜 t j 0 = 0 := by simp [cmp]

theorem cmp_add (t j : ℕ) (a b : R) : cmp 𝒜 t j (a + b) = cmp 𝒜 t j a + cmp 𝒜 t j b := by
  unfold cmp; split_ifs <;> simp

variable {ι : Type*} (deg : ι → ℕ)

/-- The internal-degree-`t` part of an element of the free module on generators of degree `deg`. -/
noncomputable def piT (t : ℕ) : (ι →₀ R) →+ (ι →₀ R) where
  toFun x := Finsupp.onFinset x.support (fun g => cmp 𝒜 t (deg g) (x g)) fun g hg => by
    rw [Finsupp.mem_support_iff]
    intro h
    rw [h, cmp_zero] at hg
    exact hg rfl
  map_zero' := by ext; simp [cmp_zero]
  map_add' x y := by ext; simp [cmp_add]

theorem piT_apply (t : ℕ) (x : ι →₀ R) (g : ι) :
    piT 𝒜 deg t x g = cmp 𝒜 t (deg g) (x g) := rfl

/-- The elements of internal degree `t`. -/
def HomDeg (t : ℕ) : Submodule k (ι →₀ R) where
  carrier := {x | ∀ g, x g ∈ 𝒜 (t - deg g) ∧ (t < deg g → x g = 0)}
  add_mem' hx hy g := ⟨add_mem (hx g).1 (hy g).1, fun h => by simp [(hx g).2 h, (hy g).2 h]⟩
  zero_mem' _ := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' c x hx g := ⟨by simpa using Submodule.smul_mem _ c (hx g).1,
    fun h => by simp [(hx g).2 h]⟩

theorem piT_mem (t : ℕ) (x : ι →₀ R) : piT 𝒜 deg t x ∈ HomDeg 𝒜 deg t := fun g => by
  rw [piT_apply, cmp]
  split_ifs with h
  · exact ⟨(decompose 𝒜 (x g) (t - deg g)).2, fun h' => absurd h (not_le.2 h')⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem sum_range_decompose (a : R) :
    ∃ M, ∀ M', M ≤ M' → ∑ i ∈ Finset.range M', (decompose 𝒜 a i : R) = a := by
  classical
  refine ⟨(decompose 𝒜 a).support.sup id + 1, fun M' hM => ?_⟩
  conv_rhs => rw [← sum_support_decompose 𝒜 a]
  symm
  refine Finset.sum_subset (fun i hi => Finset.mem_range.2 ?_) (fun i _ hi => ?_)
  · have := Finset.le_sup (f := id) hi
    simp only [id] at this
    omega
  · rw [DFinsupp.notMem_support_iff] at hi
    rw [hi]
    rfl

theorem sum_piT (x : ι →₀ R) : ∃ N, ∑ t ∈ Finset.range N, piT 𝒜 deg t x = x := by
  classical
  choose M hM using fun g => sum_range_decompose 𝒜 (x g)
  refine ⟨x.support.sup (fun g => deg g + M g) + 1, ?_⟩
  ext g
  rw [Finsupp.finset_sum_apply]
  simp only [piT_apply]
  by_cases hg : g ∈ x.support
  · have hle : deg g + M g ≤ x.support.sup (fun g => deg g + M g) :=
      Finset.le_sup (f := fun g => deg g + M g) hg
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : deg g ≤ _), Finset.sum_Ico_eq_sum_range,
      Finset.sum_eq_zero (fun t ht => by
        rw [cmp, if_neg (by simp only [Finset.mem_range] at ht; omega)]), zero_add]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [cmp, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]]
    apply hM g
    omega
  · rw [Finsupp.notMem_support_iff] at hg
    simp [hg, cmp_zero]

theorem piT_smul_of_mem {u : ℕ} {b : ι →₀ R} (hb : b ∈ HomDeg 𝒜 deg u) (t : ℕ) (c : R) :
    piT 𝒜 deg t (c • b) = if u ≤ t then (decompose 𝒜 c (t - u) : R) • b else 0 := by
  ext g
  rw [piT_apply, Finsupp.smul_apply, smul_eq_mul, cmp]
  obtain ⟨hbg, hbz⟩ := hb g
  by_cases hgu : deg g ≤ u
  · split_ifs with h1 h2 h2
    · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 hbg (by omega), Finsupp.smul_apply,
        smul_eq_mul, show t - deg g - (u - deg g) = t - u by omega]
    · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 hbg (by omega), Finsupp.zero_apply]
    · omega
    · rfl
  · have hb0 : b g = 0 := hbz (by omega)
    split_ifs <;> simp [hb0]

theorem smul_mem_homDeg {i u : ℕ} {a : R} (ha : a ∈ 𝒜 i) {z : ι →₀ R}
    (hz : z ∈ HomDeg 𝒜 deg u) : a • z ∈ HomDeg 𝒜 deg (i + u) := fun g => by
  obtain ⟨h1, h2⟩ := hz g
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hg : deg g ≤ u
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    have := SetLike.GradedMul.mul_mem ha h1
    rwa [show i + (u - deg g) = i + u - deg g by omega] at this
  · rw [h2 (by omega), mul_zero]
    exact ⟨zero_mem _, fun _ => rfl⟩

theorem finiteDimensional_homDeg [∀ n, FiniteDimensional k (𝒜 n)] (t : ℕ)
    (hfin : Set.Finite {g | deg g ≤ t}) : FiniteDimensional k (HomDeg 𝒜 deg t) := by
  have : Finite {g | deg g ≤ t} := hfin.to_subtype
  let f : HomDeg 𝒜 deg t →ₗ[k] (g : {g | deg g ≤ t}) → 𝒜 (t - deg g) :=
    { toFun := fun x g => ⟨(x : ι →₀ R) g, (x.2 g).1⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  refine FiniteDimensional.of_injective f fun x y hxy => Subtype.ext (Finsupp.ext fun g => ?_)
  by_cases hg : deg g ≤ t
  · exact congrArg Subtype.val (congrFun hxy ⟨g, hg⟩)
  · rw [(x.2 g).2 (by omega), (y.2 g).2 (by omega)]

theorem finite_of_lt {r : ℕ∞} (M : ℕ) (P : {g : ℕ // (g : ℕ∞) < r} → Prop)
    (h : ∀ g, P g → g.1 < M) : Set.Finite {g | P g} :=
  ((Set.finite_Iio M).preimage Subtype.val_injective.injOn).subset fun g hg =>
    Set.mem_Iio.2 (h g hg)

theorem mem_hopfQuotientIdeal_top (ε : R →ₐ[k] k) (a : R) :
    a ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε ↔ ε a = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨Algebra.mem_top, h⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact map_zero ε
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

theorem map_eq_zero_of_aug (ε : R →ₐ[k] k)
    (φ : (ι →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) (v : ι →₀ R)
    (hv : ∀ g, ε (v g) = 0) : φ v = 0 := by
  rw [← Finsupp.sum_single v, map_finsuppSum]
  refine Finset.sum_eq_zero fun g _ => ?_
  show φ (Finsupp.single g (v g)) = 0
  rw [← Finsupp.smul_single_one, map_smul]
  obtain ⟨r, hr⟩ := Submodule.mkQ_surjective _ (φ (Finsupp.single g 1))
  rw [← hr, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_hopfQuotientIdeal_top, smul_eq_mul, map_mul, hv, zero_mul]

/-- A stage of the construction: the free module `C_s` with its generator degrees, finitely many
in each degree, and the kernel `K ⊆ C_s` still to be covered, graded and inside `I·C_s`. -/
structure GStage (ε : R →ₐ[k] k) where
  r : ℕ∞
  deg : {g : ℕ // (g : ℕ∞) < r} → ℕ
  mono : Monotone deg
  fin : ∀ t, Set.Finite {g | deg g ≤ t}
  K : Submodule R (C[R, r])
  graded : ∀ x ∈ K, ∀ t, piT 𝒜 deg t x ∈ K
  augK : ∀ x ∈ K, ∀ g, ε (x g) = 0

namespace GStage

variable {𝒜} {ε : R →ₐ[k] k} (S : GStage 𝒜 ε)

/-- The degree-`t` part of `K`. -/
noncomputable def V (t : ℕ) : Submodule k (C[R, S.r]) := S.K.restrictScalars k ⊓ HomDeg 𝒜 S.deg t

/-- The decomposable part of `V t`: sums of `a • z`, `a` of positive degree `i`, `z ∈ V (t - i)`. -/
noncomputable def U (t : ℕ) : Submodule k (C[R, S.r]) :=
  Submodule.span k {y | ∃ i a z, 0 < i ∧ i ≤ t ∧ a ∈ 𝒜 i ∧ z ∈ S.V (t - i) ∧ a • z = y}

theorem U_le_V (t : ℕ) : S.U t ≤ S.V t := by
  rw [U, Submodule.span_le]
  rintro _ ⟨i, a, z, _, hit, ha, hz, rfl⟩
  refine ⟨S.K.smul_mem a hz.1, ?_⟩
  have := smul_mem_homDeg 𝒜 S.deg ha hz.2
  rwa [show i + (t - i) = t by omega] at this

variable [∀ n, FiniteDimensional k (𝒜 n)]

instance (t : ℕ) : Module.Finite k (S.V t) :=
  haveI := finiteDimensional_homDeg 𝒜 S.deg t (S.fin t)
  Submodule.finiteDimensional_of_le inf_le_right

/-- A complement of the decomposables `U t`. -/
noncomputable def W0 (t : ℕ) : Submodule k (C[R, S.r]) := (Submodule.exists_isCompl (S.U t)).choose

theorem isCompl_W0 (t : ℕ) : IsCompl (S.U t) (S.W0 t) :=
  (Submodule.exists_isCompl (S.U t)).choose_spec

/-- The projection onto `W0 t` along `U t`. -/
noncomputable def P (t : ℕ) : C[R, S.r] →ₗ[k] C[R, S.r] :=
  (S.W0 t).projection (S.U t) (S.isCompl_W0 t).symm

theorem P_mem (t : ℕ) (x : C[R, S.r]) : S.P t x ∈ S.W0 t := Submodule.projection_apply_mem _ _

theorem P_of_mem_W0 (t : ℕ) {x : C[R, S.r]} (hx : x ∈ S.W0 t) : S.P t x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem P_of_mem_U (t : ℕ) {x : C[R, S.r]} (hx : x ∈ S.U t) : S.P t x = 0 :=
  Submodule.projection_apply_of_mem_right _ hx

theorem sub_P_mem (t : ℕ) (x : C[R, S.r]) : x - S.P t x ∈ S.U t := by
  have h := Submodule.projection_add_projection_eq_self (S.isCompl_W0 t).symm x
  have : x - S.P t x = (S.U t).projection (S.W0 t) (S.isCompl_W0 t) x := by
    rw [sub_eq_iff_eq_add']
    exact h.symm
  rw [this]
  exact Submodule.projection_apply_mem _ _

/-- The indecomposables of `K` in degree `t`, as the image of `V t` in `W0 t`. -/
noncomputable def Wt (t : ℕ) : Submodule k (C[R, S.r]) := (S.V t).map (S.P t)

/-- The number of new generators in degree `t`. -/
noncomputable def n (t : ℕ) : ℕ := Module.finrank k (S.Wt t)

/-- A basis of the indecomposables in degree `t`. -/
noncomputable def bas (t : ℕ) : Module.Basis (Fin (S.n t)) k (S.Wt t) :=
  haveI : Module.Free k (S.Wt t) := @Module.Free.of_divisionRing k (S.Wt t) _ _ _
  haveI : Module.Finite k (S.Wt t) := Module.Finite.map _ _
  Module.finBasis k (S.Wt t)

/-- The basis vector, in `V t`. -/
noncomputable def lift (t : ℕ) (i : Fin (S.n t)) : S.V t :=
  ⟨S.bas t i, by
    obtain ⟨v, hv, hvP⟩ := Submodule.mem_map.1 (S.bas t i).2
    rw [← hvP, show S.P t v = v - (v - S.P t v) by abel]
    exact sub_mem hv (S.U_le_V t (S.sub_P_mem t v))⟩

theorem P_lift (t : ℕ) (i : Fin (S.n t)) : S.P t (S.lift t i) = S.bas t i := by
  obtain ⟨v, _, hvP⟩ := Submodule.mem_map.1 (S.bas t i).2
  show S.P t (S.bas t i : C[R, S.r]) = _
  rw [← hvP, S.P_of_mem_W0 t (S.P_mem t v)]

/-- The number of new generators in degrees `< t`. -/
noncomputable def N (t : ℕ) : ℕ := ∑ u ∈ Finset.range t, S.n u

theorem N_succ (t : ℕ) : S.N (t + 1) = S.N t + S.n t := Finset.sum_range_succ _ _

theorem N_mono : Monotone S.N := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- The rank of the next stage. -/
noncomputable def r' : ℕ∞ := ⨆ t, (S.N t : ℕ∞)

theorem exists_lt (g : {g : ℕ // (g : ℕ∞) < S.r'}) : ∃ t, g.1 < S.N (t + 1) := by
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 g.2
  exact ⟨t, lt_of_lt_of_le (by exact_mod_cast ht) (S.N_mono t.le_succ)⟩

/-- The internal degree of the new generator `g`. -/
noncomputable def deg' (g : {g : ℕ // (g : ℕ∞) < S.r'}) : ℕ := Nat.find (S.exists_lt g)

theorem lt_N_deg' (g : {g : ℕ // (g : ℕ∞) < S.r'}) : g.1 < S.N (S.deg' g + 1) :=
  Nat.find_spec (S.exists_lt g)

theorem N_deg'_le (g : {g : ℕ // (g : ℕ∞) < S.r'}) : S.N (S.deg' g) ≤ g.1 := by
  rcases h : S.deg' g with _ | t
  · simp [N]
  · exact not_lt.1 (Nat.find_min (S.exists_lt g) (show t < S.deg' g by omega))

theorem deg'_mono : Monotone S.deg' := fun g g' h =>
  Nat.find_mono fun _ ht => lt_of_le_of_lt (show g.1 ≤ g'.1 from h) ht

theorem deg'_fin (t : ℕ) : Set.Finite {g | S.deg' g ≤ t} :=
  finite_of_lt (S.N (t + 1)) _ fun g hg => by
    have := S.lt_N_deg' g
    have := S.N_mono (show S.deg' g + 1 ≤ t + 1 by simpa using hg)
    omega

/-- The position of `g` among the new generators of its degree. -/
noncomputable def idx (g : {g : ℕ // (g : ℕ∞) < S.r'}) : Fin (S.n (S.deg' g)) :=
  ⟨g.1 - S.N (S.deg' g), by
    have := S.lt_N_deg' g
    have := S.N_deg'_le g
    rw [N_succ] at *
    omega⟩

/-- The image of the new generator `g`. -/
noncomputable def gen (g : {g : ℕ // (g : ℕ∞) < S.r'}) : C[R, S.r] :=
  (S.lift (S.deg' g) (S.idx g) : C[R, S.r])

theorem gen_mem (g : {g : ℕ // (g : ℕ∞) < S.r'}) : S.gen g ∈ S.V (S.deg' g) :=
  (S.lift _ _).2

theorem gen_eq_lift {g : {g : ℕ // (g : ℕ∞) < S.r'}} {t : ℕ} (h : S.deg' g = t) :
    ∃ j : Fin (S.n t), S.gen g = S.lift t j ∧ g.1 = S.N t + j.1 := by
  subst h
  exact ⟨S.idx g, rfl, by have := S.N_deg'_le g; simp only [idx]; omega⟩

/-- The new generator in degree `t` at position `i`. -/
noncomputable def ofIdx (t : ℕ) (i : Fin (S.n t)) : {g : ℕ // (g : ℕ∞) < S.r'} :=
  ⟨S.N t + i, lt_of_lt_of_le
    (by exact_mod_cast (show S.N t + i < S.N (t + 1) by rw [N_succ]; omega))
    (le_iSup (fun t => (S.N t : ℕ∞)) (t + 1))⟩

theorem deg'_ofIdx (t : ℕ) (i : Fin (S.n t)) : S.deg' (S.ofIdx t i) = t := by
  rw [deg', Nat.find_eq_iff]
  refine ⟨by rw [N_succ]; simp only [ofIdx]; omega, fun u hu => ?_⟩
  have := S.N_mono (show u + 1 ≤ t by omega)
  simp only [ofIdx]
  omega

theorem gen_ofIdx (t : ℕ) (i : Fin (S.n t)) : S.gen (S.ofIdx t i) = S.lift t i := by
  obtain ⟨j, hj, hv⟩ := S.gen_eq_lift (S.deg'_ofIdx t i)
  rw [hj, show j = i from Fin.ext (by simp only [ofIdx] at hv; omega)]

/-- The boundary from the next stage. -/
noncomputable def d : C[R, S.r'] →ₗ[R] C[R, S.r] := Finsupp.linearCombination R S.gen

theorem d_single (g : {g : ℕ // (g : ℕ∞) < S.r'}) (a : R) :
    S.d (Finsupp.single g a) = a • S.gen g := Finsupp.linearCombination_single _ _ _

theorem V_le_range (t : ℕ) : ∀ v ∈ S.V t, v ∈ LinearMap.range S.d := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro v hv
  have hv' : v = (v - S.P t v) + S.P t v := by abel
  rw [hv']
  refine add_mem ?_ ?_
  · have hU : S.U t ≤ (LinearMap.range S.d).restrictScalars k := by
      rw [U, Submodule.span_le]
      rintro _ ⟨i, a, z, hi, hit, ha, hz, rfl⟩
      exact Submodule.smul_mem _ a (ih (t - i) (by omega) z hz)
    exact hU (S.sub_P_mem t v)
  · have hw : S.P t v ∈ S.Wt t := Submodule.mem_map_of_mem hv
    have hrep := (S.bas t).sum_repr ⟨_, hw⟩
    have : S.P t v = ∑ i, (S.bas t).repr ⟨_, hw⟩ i • (S.lift t i : C[R, S.r]) := by
      conv_lhs => rw [show S.P t v = ((⟨_, hw⟩ : S.Wt t) : C[R, S.r]) from rfl, ← hrep]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rfl
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← S.gen_ofIdx]
    exact ((LinearMap.range S.d).restrictScalars k).smul_mem _
      ⟨Finsupp.single (S.ofIdx t i) 1, by rw [d_single, one_smul]⟩

theorem range_d : LinearMap.range S.d = S.K := by
  apply le_antisymm
  · rw [d, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact (S.gen_mem g).1
  · intro x hx
    obtain ⟨M, hM⟩ := sum_piT 𝒜 S.deg x
    rw [← hM]
    exact Submodule.sum_mem _ fun t _ => S.V_le_range t _ ⟨S.graded x hx t, piT_mem 𝒜 S.deg t x⟩

theorem piT_d (t : ℕ) (c : C[R, S.r']) :
    piT 𝒜 S.deg t (S.d c) = S.d (piT 𝒜 S.deg' t c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | single g a =>
    have : piT 𝒜 S.deg' t (Finsupp.single g a) = Finsupp.single g (cmp 𝒜 t (S.deg' g) a) := by
      ext g'
      rw [piT_apply]
      by_cases h : g = g'
      · subst h; simp
      · simp [Finsupp.single_apply, h, cmp_zero]
    rw [this, d_single, d_single, piT_smul_of_mem 𝒜 S.deg (S.gen_mem g).2, cmp]
    split_ifs <;> simp

theorem decompose_zero_eq (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) (a : R) :
    (decompose 𝒜 a 0 : R) = algebraMap k R (ε a) := by
  obtain ⟨M, hM⟩ := sum_range_decompose 𝒜 a
  have h := congrArg ε (hM (M + 1) (by omega))
  rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero
    (fun i _ => hpos (i + 1) _ (by omega) (decompose 𝒜 a (i + 1)).2), zero_add] at h
  rw [← h, h0 _ (decompose 𝒜 a 0).2]

theorem aug_ker (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) (c : C[R, S.r']) (hc : S.d c = 0)
    (g0 : {g : ℕ // (g : ℕ∞) < S.r'}) : ε (c g0) = 0 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, S.deg' g0 = t := ⟨_, rfl⟩
  obtain ⟨i0, -, hi0⟩ := S.gen_eq_lift ht
  let c' := piT 𝒜 S.deg' t c
  have hc' : S.d c' = 0 := by rw [← S.piT_d, hc, map_zero]
  have hmem : ∀ g, c' g ∈ 𝒜 (t - S.deg' g) ∧ (t < S.deg' g → c' g = 0) :=
    piT_mem 𝒜 S.deg' t c
  have hc'g0 : c' g0 = algebraMap k R (ε (c g0)) := by
    show cmp 𝒜 t (S.deg' g0) (c g0) = _
    rw [cmp, if_pos ht.le, ht, Nat.sub_self, decompose_zero_eq h0 hpos]
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend ((S.bas t).coord i0)
  let Φ' : C[R, S.r] →ₗ[k] k := Ψ ∘ₗ S.P t
  have key3 : ∀ g, S.deg' g = t → Φ' (S.gen g) = if g = g0 then 1 else 0 := by
    intro g hg
    obtain ⟨j, hj, hjv⟩ := S.gen_eq_lift hg
    rw [hj]
    simp only [Φ', LinearMap.comp_apply, S.P_lift]
    rw [show Ψ (S.bas t j : C[R, S.r]) = (S.bas t).coord i0 (S.bas t j) from
      LinearMap.congr_fun hΨ (S.bas t j)]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hg0 : g = g0
    · subst hg0
      rw [if_pos (Fin.ext (by omega)), if_pos rfl]
    · rw [if_neg (fun h => hg0 (Subtype.ext (by rw [hjv, hi0, h]))), if_neg hg0]
  let F := c'.support.filter (fun g => S.deg' g = t)
  let G := c'.support.filter (fun g => ¬ S.deg' g = t)
  have hsplit : S.d c' = ∑ g ∈ F, c' g • S.gen g + ∑ g ∈ G, c' g • S.gen g := by
    rw [Finset.sum_filter_add_sum_filter_not, d, Finsupp.linearCombination_apply, Finsupp.sum]
  have hlow : ∑ g ∈ G, c' g • S.gen g ∈ S.U t := by
    refine Submodule.sum_mem _ fun g hg => ?_
    obtain ⟨hgs, hgt⟩ := Finset.mem_filter.1 hg
    have hle : S.deg' g < t := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hgs ((hmem g).2 (by omega))
    refine Submodule.subset_span ⟨t - S.deg' g, c' g, S.gen g, by omega, by omega, (hmem g).1,
      ?_, rfl⟩
    rw [show t - (t - S.deg' g) = S.deg' g by omega]
    exact S.gen_mem g
  have htop : ∀ g ∈ F, c' g • S.gen g = ε (c' g) • S.gen g := by
    intro g hg
    have hgt := (Finset.mem_filter.1 hg).2
    have := (hmem g).1
    rw [hgt, Nat.sub_self] at this
    rw [← algebraMap_smul R (ε (c' g)) (S.gen g), h0 _ this]
  have htopV : ∀ g ∈ F, S.gen g ∈ S.V t := fun g hg =>
    (Finset.mem_filter.1 hg).2 ▸ S.gen_mem g
  have hsum : Φ' (∑ g ∈ F, c' g • S.gen g) = -Φ' (∑ g ∈ G, c' g • S.gen g) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, ← hsplit, hc', map_zero]
  have hG : Φ' (∑ g ∈ G, c' g • S.gen g) = 0 := by
    simp only [Φ', LinearMap.comp_apply]
    rw [S.P_of_mem_U t hlow, map_zero]
  rw [hG, neg_zero, Finset.sum_congr rfl htop, map_sum] at hsum
  simp only [map_smul] at hsum
  rw [Finset.sum_congr rfl (fun g hg => by rw [key3 g (Finset.mem_filter.1 hg).2])] at hsum
  simp only [smul_ite, smul_zero, smul_eq_mul, mul_one, Finset.sum_ite_eq',
    Finset.sum_ite_eq] at hsum
  by_cases hF : g0 ∈ F
  · have h1 : ε (c' g0) = 0 := by simpa [hF] using hsum
    rw [hc'g0, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  · have hz : c' g0 = 0 := by
      by_contra hne
      exact hF (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, ht⟩)
    rw [hc'g0] at hz
    have := congrArg ε hz
    rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_zero] at this

/-- The next stage: the new generators, with `K` the kernel of the new boundary. -/
noncomputable def next (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) : GStage 𝒜 ε where
  r := S.r'
  deg := S.deg'
  mono := S.deg'_mono
  fin := S.deg'_fin
  K := LinearMap.ker S.d
  graded x hx t := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← S.piT_d, hx, map_zero]
  augK x hx g := S.aug_ker h0 hpos x hx g

end GStage

variable {𝒜} {ε : R →ₐ[k] k} [∀ n, FiniteDimensional k (𝒜 n)]

/-- The augmentation `C_0 = R{0*} → R ⧸ R·ker ε`. -/
noncomputable def aug0 : C[R, 1] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε :=
  Submodule.mkQ _ ∘ₗ Finsupp.lapply ⟨0, by simp⟩

theorem eq_zero_of_lt_one (g : {g : ℕ // (g : ℕ∞) < 1}) : g = ⟨0, by simp⟩ :=
  Subtype.ext (by have := g.2; exact_mod_cast ENat.lt_one_iff_eq_zero.1 this)

theorem mem_ker_aug0 (x : C[R, 1]) :
    x ∈ LinearMap.ker (aug0 (ε := ε)) ↔ ∀ g, ε (x g) = 0 := by
  rw [LinearMap.mem_ker, aug0, LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_top]
  exact ⟨fun h g => by rw [eq_zero_of_lt_one g]; exact h, fun h => h _⟩

/-- The first stage: `C_0 = R{0*}` in degree `0`, `K = ker(C_0 → k)`. -/
noncomputable def stage0 (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) : GStage 𝒜 ε where
  r := 1
  deg _ := 0
  mono _ _ _ := le_rfl
  fin _ := finite_of_lt 1 _ fun g _ => by rw [eq_zero_of_lt_one g]; exact Nat.one_pos
  K := LinearMap.ker aug0
  graded x hx t := by
    rw [mem_ker_aug0] at hx ⊢
    intro g
    rw [piT_apply, cmp, if_pos (Nat.zero_le t), Nat.sub_zero]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [GStage.decompose_zero_eq h0 hpos, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, hx g]
    · exact hpos t _ ht (decompose 𝒜 (x g) t).2
  augK x hx := (mem_ker_aug0 x).1 hx

/-- The stages `C_0, C_1, …`. -/
noncomputable def stages (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) : ℕ → GStage 𝒜 ε :=
  fun s => Nat.rec (stage0 h0 hpos) (fun _ S => S.next h0 hpos) s

/-- A minimal free resolution of `k` over a connected graded `k`-algebra of finite type. -/
noncomputable def minimalFreeResolution (h0 : ∀ a ∈ 𝒜 0, algebraMap k R (ε a) = a)
    (hpos : ∀ n a, 0 < n → a ∈ 𝒜 n → ε a = 0) : MinimalFreeResolution k R ε 𝒜 where
  rank s := (stages h0 hpos s).r
  deg s := (stages h0 hpos s).deg
  deg_mono s := (stages h0 hpos s).mono
  d s := (stages h0 hpos s).d
  aug := aug0
  aug_surjective q := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Finsupp.single ⟨0, by show ((0 : ℕ) : ℕ∞) < 1; simp⟩ a,
      congrArg (Submodule.mkQ _) Finsupp.single_eq_same⟩
  ker_aug := (stages h0 hpos 0).range_d.symm
  exact s := (stages h0 hpos (s + 1)).range_d.symm
  homogeneous s x y := by
    have h := ((stages h0 hpos s).gen_mem x).2 y
    change (stages h0 hpos s).d (Finsupp.single x 1) y = 0 ∨
      ((stages h0 hpos s).deg y ≤ (stages h0 hpos s).deg' x ∧ _)
    erw [GStage.d_single, one_smul]
    by_cases hy : (stages h0 hpos s).deg y ≤ (stages h0 hpos s).deg' x
    · exact Or.inr ⟨hy, h.1⟩
    · exact Or.inl (h.2 (by omega))
  aug_homogeneous _ := Or.inr rfl
  minimal s φ := by
    refine Finsupp.lhom_ext fun g a => ?_
    show φ ((stages h0 hpos s).d (Finsupp.single g a)) = 0
    refine map_eq_zero_of_aug ε φ _ fun y => (stages h0 hpos s).augK _ ?_ y
    rw [← (stages h0 hpos s).range_d]
    exact LinearMap.mem_range_self _ _

end Existence

section SteenrodA

open _root_.SteenrodAlgebra

/-- `A = ⊕ₙ Aⁿ` as a graded ring. -/
noncomputable def gradedRingA : GradedRing (homogeneous 2) :=
  { isInternal_homogeneous.chooseDecomposition with
    one_mem := one_mem_homogeneous
    mul_mem := fun _ _ _ _ ha hb => homogeneous_mul ha hb }

theorem aug_mkA_ι (g : Generator) :
    augmentation 2 (mkA (FreeAlgebra.ι (ZMod 2) g)) = if g = .power 0 then 1 else 0 := by
  rw [augmentation, mkA, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem mkA_power_zero : mkA (FreeAlgebra.ι (ZMod 2) (.power 0)) = 1 := by
  rw [mkA, RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.power_zero (p := 2)), map_one]

theorem list_deg_zero : ∀ l : List Generator, (l.map (Generator.degree 2)).sum = 0 →
    mkA (l.map (FreeAlgebra.ι (ZMod 2))).prod = 1
  | [], _ => by simp
  | g :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul] at h ⊢
    have hd : g.degree 2 = 0 := by omega
    have hg : g = .power 0 := by
      cases g with
      | bockstein => simp [Generator.degree] at hd
      | power i => simp only [Generator.degree, if_true] at hd; rw [hd]
    rw [list_deg_zero l (by omega), hg, mkA_power_zero, one_mul]

theorem list_aug_pos : ∀ l : List Generator, 0 < (l.map (Generator.degree 2)).sum →
    augmentation 2 (mkA (l.map (FreeAlgebra.ι (ZMod 2))).prod) = 0
  | [], h => by simp at h
  | g :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul] at h ⊢
    rw [aug_mkA_ι]
    split_ifs with hg
    · subst hg
      rw [one_mul]
      exact list_aug_pos l (by simpa [Generator.degree] using h)
    · rw [zero_mul]

/-- `A⁰ = 𝔽₂`. -/
theorem h0A (a : 𝔸) (ha : a ∈ homogeneous 2 0) : algebraMap (ZMod 2) 𝔸 (augmentation 2 a) = a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [list_deg_zero l hl, map_one, map_one]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, smul_eq_mul, map_mul, hx, Algebra.smul_def]

/-- `ε` vanishes in positive degrees. -/
theorem hposA (n : ℕ) (a : 𝔸) (hn : 0 < n) (ha : a ∈ homogeneous 2 n) : augmentation 2 a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact list_aug_pos l (hl ▸ hn)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem exists_fin_list (n : ℕ) : ∀ l : List Generator, (l.map (Generator.degree 2)).sum ≤ n →
    ∃ l' : List (Fin (n + 1)), l'.length ≤ (l.map (Generator.degree 2)).sum ∧
      mkA (l.map (FreeAlgebra.ι (ZMod 2))).prod =
        mkA (l'.map fun i => FreeAlgebra.ι (ZMod 2) (.power i.1)).prod
  | [], _ => ⟨[], by simp, by simp⟩
  | g :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul] at h ⊢
    obtain ⟨l', hl', he⟩ := exists_fin_list n l (by omega)
    rw [he]
    cases g with
    | bockstein =>
      refine ⟨⟨1, by simp [Generator.degree] at h; omega⟩ :: l',
        by simp [Generator.degree]; omega, ?_⟩
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [mkA, RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two (p := 2) rfl)]
    | power i =>
      rcases i with _ | i
      · refine ⟨l', by simp [Generator.degree]; omega, ?_⟩
        rw [mkA_power_zero, one_mul]
      · refine ⟨⟨i + 1, by simp [Generator.degree] at h; omega⟩ :: l',
          by simp [Generator.degree]; omega, ?_⟩
        simp only [List.map_cons, List.prod_cons, map_mul]

/-- Each `Aⁿ` is finite-dimensional. -/
theorem finiteDimensional_homogeneous (n : ℕ) :
    FiniteDimensional (ZMod 2) (homogeneous 2 n) := by
  let T := (fun l' : List (Fin (n + 1)) =>
    mkA (l'.map fun i => FreeAlgebra.ι (ZMod 2) (.power i.1)).prod) '' {l' | l'.length ≤ n}
  have hT : T.Finite := (List.finite_length_le (Fin (n + 1)) n).image _
  have := FiniteDimensional.span_of_finite (ZMod 2) hT
  have hle : homogeneous 2 n ≤ Submodule.span (ZMod 2) T := Submodule.span_le.2 fun x hx => by
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', he⟩ := exists_fin_list n l hl.le
    exact Submodule.subset_span ⟨l', show l'.length ≤ n by omega, he.symm⟩
  exact Submodule.finiteDimensional_of_le hle

end SteenrodA

end SteenrodAlgebra.MinimalResolution.Prep

namespace SteenrodAlgebra.MinimalResolution

/-- A minimal free resolution `⋯ → C_1 → C_0 → 𝔽₂` of `𝔽₂` over the Steenrod algebra `A`, built
stage by stage from bases of the indecomposables of the successive kernels (`C_0 = A{0*}` in
degree `0`). Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
noncomputable def minimalResolutionA_prep : MinimalResolution :=
  letI := Prep.gradedRingA
  haveI := Prep.finiteDimensional_homogeneous
  Prep.minimalFreeResolution (𝒜 := homogeneous 2) Prep.h0A Prep.hposA

end SteenrodAlgebra.MinimalResolution

namespace CategoryTheory.ExactCouple

/-- The tautological identification `E₂ = Ext_A(𝔽₂, 𝔽₂)` on the collapsing couple of an actual
minimal resolution of `𝔽₂` over the Steenrod algebra: for each `(s, t)` an additive bijection from
the degree-`t` cochains on `C_s` onto `E₂^{s,s-t}`.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
noncomputable def extIdent_prepWitness :
    (collapsingCouple SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep).ExtIdentification
      SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep :=
  collapsingExtIdentification _

/-- The witness identification is not the zero map: the augmentation `C_0 → 𝔽₂` (the unit
`1 ∈ Ext_A^{0,0}`) goes to a non-zero class of `E₂^{0,0}`.
Catalogue: ht-con-kervaire-invariant-element-theta-i. -/
theorem extIdent_prepWitness_toPage_aug_ne_zero :
    extIdent_prepWitness.toPage 0 0
      SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep.aug ≠ 0 := by
  rw [Ne, ExtIdentification.toPage_eq_zero_iff]
  intro h
  let g0 : {g : ℕ // (g : ℕ∞) <
      SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep.rank 0} :=
    ⟨0, by show ((0 : ℕ) : ℕ∞) < 1; simp⟩
  have h1 := LinearMap.congr_fun h (single g0 1)
  have hdeg : SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep.deg 0 g0 = 0 := rfl
  have haug : SteenrodAlgebra.MinimalResolution.minimalResolutionA_prep.aug (single g0 1) =
      Submodule.Quotient.mk 1 := by
    show Submodule.mkQ _ (single g0 (1 : SteenrodAlgebra 2) g0) = _
    rw [single_eq_same, Submodule.mkQ_apply]
  simp only [MinimalFreeResolution.degreePart, linearCombination_single, hdeg, if_true, haug,
    one_smul, LinearMap.zero_apply] at h1
  rw [Submodule.Quotient.mk_eq_zero,
    SteenrodAlgebra.MinimalResolution.Prep.mem_hopfQuotientIdeal_top, map_one] at h1
  exact one_ne_zero h1

end CategoryTheory.ExactCouple
