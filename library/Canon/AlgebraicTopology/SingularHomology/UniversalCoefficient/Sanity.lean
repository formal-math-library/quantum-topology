import Canon.AlgebraicTopology.SingularHomology.UniversalCoefficient
import Canon.Lemmas.GroupTheory.InvariantFactors
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Map

namespace SingularHomology.UniversalCoefficient.Sanity

open CategoryTheory Limits AlgebraicTopology TensorProduct

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit

instance : Unique pt := inferInstanceAs (Unique PUnit)

instance : TotallyDisconnectedSpace pt := ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩

/-- `H_0(pt; ℤ) ≃+ ℤ`. -/
noncomputable def homologyZeroPointEquiv :
    ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj pt) ≃+ ℤ :=
  ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} (ULift.{0} ℤ))
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) pt ≪≫
      coproductUniqueIso _).toLinearEquiv.toAddEquiv).trans AddEquiv.ulift

/-- `H_{q+1}(pt; ℤ) = 0`. -/
theorem homology_succ_point_subsingleton (q : ℕ) :
    Subsingleton ((TopCat.singularHomology (ULift.{0} ℤ) (q + 1)).obj pt) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat (ULift.{0} ℤ)) (q + 1)
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) pt q.succ_ne_zero)

/-- The abelianization of a trivial group is trivial. -/
theorem abelianization_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    Subsingleton (Abelianization G) :=
  ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦
    congrArg _ (Subsingleton.elim x y)⟩

/-- `π_n(pt) = 0`. -/
theorem homotopyGroup_point_subsingleton (n : ℕ) :
    Subsingleton (HomotopyGroup.Pi n PUnit.{1} PUnit.unit) :=
  ⟨fun a b ↦ Quot.ind (β := fun a ↦ a = b) (fun f ↦ Quot.ind (β := fun b ↦ Quot.mk _ f = b)
    (fun g ↦ congrArg (Quot.mk _)
      (Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _) : f = g)) b) a⟩

/-- In `ZMod 2`, `2 • z = 0`, for a modulus that is only propositionally `2`. -/
theorem two_zsmul_zmod_eq_zero (p : ℕ) (hp : p = 2) (z : ZMod p) : (2 : ℤ) • z = 0 := by
  subst hp; revert z; decide

/-- `ℤ/6` has the torsion coefficient `6`. The orders `2` and `3` of the decomposition
`ℤ/6 ≅ ℤ/2 ⊕ ℤ/3` are no torsion coefficients, as neither divides the other. -/
theorem isTorsionCoefficients_zmod_six :
    AddCommGroup.IsTorsionCoefficients (ZMod 6) {6} ∧
      ¬ AddCommGroup.IsTorsionCoefficients (ZMod 6) {2, 3} := by
  refine ⟨⟨0, 1, ![6], fun i ↦ by fin_cases i; decide, fun i j _ ↦ by rw [Subsingleton.elim i j],
    rfl, ⟨?_⟩⟩, ?_⟩
  · exact (AddEquiv.piUnique fun i : Fin 1 ↦ ZMod (![6] i)).symm.trans AddEquiv.uniqueProd.symm
  · rintro ⟨r, k, m, -, hd, hs, -⟩
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (hs ▸ by simp : (2 : ℕ) ∈ Finset.univ.val.map m)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (hs ▸ by simp : (3 : ℕ) ∈ Finset.univ.val.map m)
    have := (le_total i j).imp (hd i j) (hd j i)
    rw [hi, hj] at this
    revert this
    decide

/-- The torsion coefficients of `ℤ/4 ⊕ ℤ/6` are `2` and `12`. -/
theorem isTorsionCoefficients_zmod_four_prod_zmod_six :
    AddCommGroup.IsTorsionCoefficients (ZMod 4 × ZMod 6) {2, 12} := by
  refine ⟨0, 2, ![2, 12], fun i ↦ by fin_cases i <;> decide, by decide, rfl, ⟨?_⟩⟩
  have e : ZMod 4 × ZMod 6 ≃+ ZMod 2 × ZMod 12 :=
    ((AddEquiv.refl _).prodCongr
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv).trans <|
    AddEquiv.prodAssoc.symm.trans <| (AddEquiv.prodComm.prodCongr (AddEquiv.refl _)).trans <|
    AddEquiv.prodAssoc.trans <| (AddEquiv.refl _).prodCongr
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toAddEquiv.symm
  exact (e.trans (LinearEquiv.piFinTwo ℤ fun i ↦ ZMod (![2, 12] i)).symm.toAddEquiv).trans
    AddEquiv.uniqueProd.symm

/-- A finitely generated group has torsion coefficients, and only one multiset of them. -/
theorem existsUnique_isTorsionCoefficients (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    ∃! s, AddCommGroup.IsTorsionCoefficients A s := by
  obtain ⟨r, k, m, hm, hd, ⟨e⟩⟩ := InvariantFactors.exists_addEquiv A
  refine ⟨_, ⟨r, k, m, hm, hd, rfl, ⟨e⟩⟩, ?_⟩
  rintro _ ⟨r', k', m', hm', hd', rfl, ⟨e'⟩⟩
  exact InvariantFactors.map_eq_of_addEquiv hm' hm hd' hd (e'.symm.trans e)

/-- The orders of the finite summands in any decomposition of a group into cyclic groups determine
its torsion coefficients: for every `N ≠ 0` the greatest common divisors with `N` have the same
product for both. -/
theorem prod_gcd_eq_of_addEquiv {A : Type*} [AddCommGroup A] {s : Multiset ℕ}
    (hs : AddCommGroup.IsTorsionCoefficients A s) {r k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 2 ≤ n i)
    (e : A ≃+ (Fin r → ℤ) × ((i : Fin k) → ZMod (n i))) {N : ℕ} (hN : N ≠ 0) :
    (s.map (·.gcd N)).prod = ∏ i, (n i).gcd N := by
  obtain ⟨r', k', m, hm, -, rfl, ⟨f⟩⟩ := hs
  rw [Multiset.map_map, ← InvariantFactors.card_nsmul_eq_zero (r := r) hN hn]
  refine (InvariantFactors.card_nsmul_eq_zero (r := r') hN hm).symm.trans
    (Nat.card_congr ((f.symm.trans e).toEquiv.subtypeEquiv fun x => ?_))
  change N • x = 0 ↔ N • (f.symm.trans e) x = 0
  rw [← map_nsmul, map_eq_zero_iff _ (f.symm.trans e).injective]

/-- Non-instance: the trivial group has no torsion coefficient `1` (`ℤ/1` is not a summand).
Catches trivial summands `ℤ/1` allowed.
Catalogue: ht-def-torsion-coefficient. -/
theorem not_isTorsionCoefficients_punit_one :
    ¬ AddCommGroup.IsTorsionCoefficients PUnit {1} := by
  rintro ⟨r, k, m, hm, -, hs, -⟩
  have h1 : (1 : ℕ) ∈ Finset.univ.val.map m := hs ▸ Multiset.mem_singleton_self 1
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  have := hm i
  omega

/-- Non-instance: `ℤ/4 ≇ ℤ/2 ⊕ ℤ/2`, so `{2, 2}` are not torsion coefficients of `ℤ/4` (though
the orders multiply to `4`).
Catches a bijection of sets (cardinality) in place of a
group isomorphism.
Catalogue: ht-def-torsion-coefficient. -/
theorem not_isTorsionCoefficients_zmod_four :
    ¬ AddCommGroup.IsTorsionCoefficients (ZMod 4) {2, 2} := by
  rintro ⟨r, k, m, hm, -, hs, ⟨e⟩⟩
  have hm2 : ∀ i, m i = 2 := fun i ↦ by
    have h : m i ∈ Finset.univ.val.map m := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [hs] at h
    simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      using h
  have h4 : (4 : ℤ) • e 1 = 0 := by
    rw [← map_zsmul]; exact (congrArg e (by decide)).trans e.map_zero
  have h2 : (2 : ℤ) • e 1 = 0 := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ two_zsmul_zmod_eq_zero _ (hm2 i) _)
    have h4j := congrFun (congrArg Prod.fst h4) j
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply] at h4j ⊢
    omega
  have h21 : (2 : ℤ) • (1 : ZMod 4) = 0 := e.injective (by rw [map_zsmul, h2, map_zero])
  exact absurd h21 (by decide)

/-- `H_q(pt; ℤ)` has no torsion coefficients (`∅`), in every degree `q`.
Catches the wrong coefficients, e.g. `H_n(X; ℤ/2)`.
Catalogue: ht-def-torsion-coefficient. -/
theorem isTorsionCoefficients_point (q : ℕ) : TopCat.IsTorsionCoefficients pt q ∅ := by
  rcases q with _ | q
  · exact ⟨1, 0, ![], fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, ⟨homologyZeroPointEquiv.trans
      ((AddEquiv.piUnique fun _ : Fin 1 ↦ ℤ).symm.trans AddEquiv.prodUnique.symm)⟩⟩
  · have := homology_succ_point_subsingleton q
    exact ⟨0, 0, ![], fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, ⟨
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ (add_zero 0).symm }⟩⟩

/-- Non-instance: `2` is not a torsion coefficient of `H_1(pt; ℤ) = 0`.
Catches trivial summands allowed and the wrong
coefficients.
Catalogue: ht-def-torsion-coefficient. -/
theorem not_isTorsionCoefficients_point_one : ¬ TopCat.IsTorsionCoefficients pt 1 {2} := by
  rintro ⟨r, k, m, hm, -, hs, ⟨e⟩⟩
  have := homology_succ_point_subsingleton 0
  have h2 : (2 : ℕ) ∈ Finset.univ.val.map m := hs ▸ Multiset.mem_singleton_self 2
  obtain ⟨i, -, -⟩ := Multiset.mem_map.1 h2
  have : Nontrivial (ZMod (m i)) := ZMod.nontrivial_iff.2 (by have := hm i; omega)
  have hy : ((0 : Fin r → ℤ), (Pi.single i 1 : (j : Fin k) → ZMod (m j))) = 0 :=
    e.symm.injective (Subsingleton.elim _ _)
  have := congrFun (congrArg Prod.snd hy) i
  simp only [Pi.single_eq_same, Prod.snd_zero, Pi.zero_apply, one_ne_zero] at this

/-- Characterisation: rationalisation kills torsion: if `g ^ k = 1` in `π_n(X, x)` with `k ≠ 0`,
then `1 ⊗ g = 0` in `π_n(X, x) ⊗ ℚ`.
Catches `π_n` not rationalised (`⊗ ℤ`).
Catalogue: ht-def-rational-homotopy-groups. -/
theorem rationalHomotopyGroup_tmul_eq_zero_of_pow (n : ℕ) [NeZero n] (X : Type*)
    [TopologicalSpace X] (x : X) (g : HomotopyGroup.Pi n X x) (k : ℕ) (hk : k ≠ 0)
    (hg : g ^ k = 1) :
    ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g) : RationalHomotopyGroup n X x) = 0 := by
  have hq : (1 : ℚ) = (k : ℤ) • (k : ℚ)⁻¹ := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk)]
  rw [hq, smul_tmul, ← ofMul_zpow, ← map_zpow, zpow_natCast, hg, map_one, ofMul_one,
    tmul_zero]

/-- Agreement: for `n ≥ 2`, `π_n(X, x) ⊗ ℚ` is Hatcher's literal `π_n(X, x) ⊗_ℤ ℚ`, written
`ℚ ⊗_ℤ π_n(X, x)` (no abelianization needed, `π_n` being abelian).
Catches `π_n` not rationalised, or a carrier other than
Hatcher's `π_n ⊗ ℚ`.
Catalogue: ht-def-rational-homotopy-groups. -/
theorem rationalHomotopyGroup_equiv_tensor (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) :
    Nonempty (RationalHomotopyGroup (n + 2) X x ≃ₗ[ℤ]
      TensorProduct ℤ ℚ (Additive (HomotopyGroup.Pi (n + 2) X x))) :=
  ⟨TensorProduct.congr (LinearEquiv.refl ℤ ℚ)
    (MulEquiv.toAdditive Abelianization.equivOfComm.symm).toIntLinearEquiv⟩

/-- Characterisation: `π_n(X, x) ⊗ ℚ` is a `ℚ`-vector space, `ℚ` acting through the `ℚ` factor:
`q • (r ⊗ a) = (q * r) ⊗ a`, in particular `q • (1 ⊗ a) = q ⊗ a`.
Catches `π_n` not rationalised (no `ℚ`-action on `ℤ ⊗ π_n^{ab}`).
Catalogue: ht-def-rational-homotopy-groups. -/
theorem rationalHomotopyGroup_smul_tmul (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X]
    (x : X) (q r : ℚ) (a : Additive (Abelianization (HomotopyGroup.Pi n X x))) :
    q • (r ⊗ₜ[ℤ] a : RationalHomotopyGroup n X x) = (q * r) ⊗ₜ[ℤ] a := by
  rw [smul_tmul', smul_eq_mul]

/-- Characterisation: the `ℚ`-action divides the group: for `k ≠ 0`, `k • (k⁻¹ • t) = t` in
`π_n(X, x) ⊗ ℚ`, the `ℤ`-multiple being the group's own (`π_n ⊗ ℚ` is uniquely divisible).
Catches `π_n` not rationalised (`ℤ ⊗ π_n^{ab}` carries no `ℚ`-action, and
`π_n^{ab}` is not divisible in general).
Catalogue: ht-def-rational-homotopy-groups. -/
theorem rationalHomotopyGroup_zsmul_inv_smul (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X]
    (x : X) (t : RationalHomotopyGroup n X x) (k : ℕ) (hk : k ≠ 0) :
    (k : ℤ) • ((k : ℚ)⁻¹ • t) = t := by
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul]

/-- Degenerate: `π_n(pt) ⊗ ℚ = 0`.
Catches a nonzero junk carrier at the trivial space.
Catalogue: ht-def-rational-homotopy-groups. -/
theorem rationalHomotopyGroup_point_subsingleton (n : ℕ) [NeZero n] :
    Subsingleton (RationalHomotopyGroup n PUnit.{1} PUnit.unit) := by
  have := homotopyGroup_point_subsingleton n
  have hA := abelianization_subsingleton (HomotopyGroup.Pi n PUnit.{1} PUnit.unit)
  have h0 : ∀ t : RationalHomotopyGroup n PUnit.{1} PUnit.unit, t = 0 := fun t ↦
    TensorProduct.induction_on t rfl
      (fun q a ↦ by
        rw [show a = 0 from @Subsingleton.elim
          (Additive (Abelianization (HomotopyGroup.Pi n PUnit.{1} PUnit.unit))) hA a 0, tmul_zero])
      (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

end SingularHomology.UniversalCoefficient.Sanity
