/-
Tests for factorisable and standard data of the braiding: the standard data exist and are
non-degenerate on weights, every non-degenerate bicharacter occurs, and tori separate the notions.
-/
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.ChainFactorization.RootOfUnityAssumption.Sanity
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.ShortProofs.CharacterVariety.TorusBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.QuantumGroup.FrobeniusBraiding
import Canon.QuantumGroup.LusztigRepBraiding.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.ChainFactorization.CharacterVariety.BraidingData.Witnesses.SlTwoRMatrix
import Canon.Lemmas.Supplements.BraidingData.AdjointGroups
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.ShortProofs.CharacterVariety.NormalisedRoot
import Canon.Lemmas.StatementNotions.SmallHopf.OtherRoot

/-!
# Tests for the data of the braiding at a root of unity

* Factorisable data are those whose bicharacter `q^B` passes to `Λ / ℓ Λ`, the weights of the small
  quantum group, with non-degenerate double braiding there (`factorisable_iff`).  So the notion
  depends on the bicharacter only (`factorisable_congr`), and a root of `q` of `ℓ`-th power one, as
  in the source, can always be had (`exists_factorisable_of_nondegenerate`).  For such a root data
  are factorisable exactly when the lattice `X^M` of the source is `ℓ Λ`
  (`factorisable_iff_lattice`).
* Under the standing assumption standard data exist, and standard data are factorisable
  (`exists_standard_and_factorisable`, `factorisable_of_standard`).
* For a semisimple group every root of `q` of `ℓ`-th power one gives factorisable data when `ℓ` is
  prime to the Cartan determinant; for `SL₃` at the order three no data are factorisable.
* The small quantum group has dimension `ℓ ^ (2 N + n)` (`finrank_smallHopf`).  For `SL₂` it is that
  of `sl₂`, and the element `R` is its R-matrix (`rMatrix_sl2`).
* On the torus of rank one standard data have the form `(x, y) ↦ x y`; on tori they are positive.
* Tori give data that are factorisable and not standard, and data that are not factorisable; the
  standard data of the torus of rank two are factorisable although they have isotropic vectors
  modulo `5`.
* `GL_N` with `(ε_a, ε_b) = δ_ab` and `v = q` is one general linear factor with standard data.
* Standard data have odd order, prime to `3` beside a symmetrizer `3`; `PGL₃` and `G₂` have standard
  data exactly at the odd orders prime to `3`.
* For `SL₂` the root of `q` of `ℓ`-th power one gives standard data and the other root does not.
-/

namespace ShortProofs.BraidingDataTests

open QuantumGroup ChainFactorization Supplements

section General

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The standing assumption secures standard data, and these are factorisable. -/
theorem exists_standard_and_factorisable (h : SatisfiesRootOfUnityAssumption G q) :
    ∃ D : RibbonDatum G ℂ q, IsStandardBraiding D ∧ IsFactorisableBraiding D :=
  let ⟨D, hD⟩ := exists_isStandardBraiding h
  ⟨D, hD, hD.isFactorisableBraiding⟩

/-- Standard data are factorisable. -/
theorem factorisable_of_standard (hD : IsStandardBraiding D) : IsFactorisableBraiding D :=
  hD.isFactorisableBraiding

/-- Factorisability depends on the bicharacter `q^B` only. -/
theorem factorisable_congr {D' : RibbonDatum G ℂ q}
    (h : ∀ x y, D'.bicharacter x y = D.bicharacter x y) :
    IsFactorisableBraiding D' ↔ IsFactorisableBraiding D := by
  have hR : ∀ V W, rMatrix D' V W = rMatrix D V W := fun V W => by
    rw [rMatrix, rMatrix]
    simp only [h]
  exact ⟨fun ⟨R, h1, h2⟩ => ⟨R, fun V W => (h1 V W).trans (hR V W), h2⟩,
    fun ⟨R, h1, h2⟩ => ⟨R, fun V W => (h1 V W).trans (hR V W).symm, h2⟩⟩

/-- The R-matrix of factorisable data passes to the weights modulo `ℓ`. -/
theorem bicharacter_of_factorisable (hq : G.IsFrobeniusOrder q) (hD : IsFactorisableBraiding D)
    (x y : Λ) : D.bicharacter (orderOf q • x) y = 1 := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  obtain ⟨R, hR, -⟩ := hD.exists_isFactorizable
  exact SmallHopf.bicharacter_nsmul_left_of_forall_map_eq hR x y

/-- **Factorisability through weights**: data are factorisable exactly when `q^B` is a bicharacter
on `Λ / ℓ Λ`, the weights of the small quantum group, with non-degenerate double braiding there. -/
theorem factorisable_iff (hq : G.IsFrobeniusOrder q) :
    IsFactorisableBraiding D ↔ (∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) ∧
      ∀ x : Λ, (∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) →
        ∃ z : Λ, x = orderOf q • z :=
  ⟨fun hD => ⟨bicharacter_of_factorisable hq hD,
      fun x hx => (hD.doubleBraiding_eq_one_iff hq x).1 hx⟩,
    fun ⟨h, h'⟩ => by
      have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
      have hM : ∀ x ∈ mugerLattice D, ∃ z : Λ, x = orderOf q • z := fun x hx => by
        refine h' x fun y => ?_
        rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm y x, ← zpow_add,
          ← two_mul, ← orderOf_dvd_iff_zpow_eq_one]
        exact hx y
      obtain ⟨R, hR, -⟩ := SmallHopf.existsUnique_forall_map_eq_rMatrix h
      exact ⟨R, hR, SmallHopf.isFactorizable_of_mugerLattice hM hR⟩⟩

/-- For a root of `q` of `ℓ`-th power one, data are factorisable exactly when the lattice `X^M` of
the source, of the `x` with `2 d B(x, y)` divisible by `ℓ` for every `y`, is `ℓ Λ`. -/
theorem factorisable_iff_lattice (hq : G.IsFrobeniusOrder q) (hr : D.qRoot ^ orderOf q = 1) :
    IsFactorisableBraiding D ↔ ∀ x : Λ, (∀ y : Λ, (orderOf q : ℤ) ∣ 2 * D.form x y) ↔
      ∃ z : Λ, x = orderOf q • z :=
  ⟨fun hD x => (ShortProofs.mem_mugerLattice_iff hr x).symm.trans (hD.mem_mugerLattice_iff hq x),
    fun h => isFactorisableBraiding_of_mugerLattice hq hr fun x hx =>
      (h x).1 ((ShortProofs.mem_mugerLattice_iff hr x).1 hx)⟩

/-- **No braiding is lost**: every bicharacter on `Λ / ℓ Λ` with non-degenerate double braiding is that
of non-degenerate data, with the same signs of the ribbon structure. -/
theorem exists_factorisable_of_nondegenerate (h : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (h' : ∀ x : Λ, (∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) →
      ∃ z : Λ, x = orderOf q • z) :
    ∃ D' : RibbonDatum G ℂ q,
      (D'.qRoot ^ orderOf q = 1 ∧ ∀ x : Λ, x ∈ mugerLattice D' ↔ ∃ z : Λ, x = orderOf q • z) ∧
      (∀ x y, D'.bicharacter x y = D.bicharacter x y) ∧ D'.parity = D.parity := by
  have key : ∀ D' : RibbonDatum G ℂ q, (∀ x y, D'.bicharacter x y = D.bicharacter x y) →
      ∀ x : Λ, x ∈ mugerLattice D' ↔ ∃ z : Λ, x = orderOf q • z := fun D' hb x => by
    refine ⟨fun hx => h' x fun y => ?_, ?_⟩
    · rw [← hb, ← hb, RibbonDatum.bicharacter, RibbonDatum.bicharacter, D'.form_symm y x,
        ← zpow_add, ← two_mul, ← orderOf_dvd_iff_zpow_eq_one]
      exact hx y
    · rintro ⟨z, rfl⟩ y
      change (orderOf D'.qRoot : ℤ) ∣ 2 * D'.form (orderOf q • z) y
      have h1 : D'.qRoot ^ D'.form (orderOf q • z) y = 1 :=
        (hb (orderOf q • z) y).trans (h z y)
      rw [orderOf_dvd_iff_zpow_eq_one, two_mul, zpow_add, h1, one_mul]
  rcases eq_or_ne (orderOf q) 0 with h0 | h0
  · exact ⟨D, ⟨by rw [h0, pow_zero], key D fun _ _ => rfl⟩, fun _ _ => rfl, rfl⟩
  have hl : (orderOf q : ℤ) ≠ 0 := by exact_mod_cast h0
  -- the order of the root is `ℓ m`, and `m` divides the denominator and the form
  obtain ⟨m, hm⟩ : orderOf q ∣ orderOf D.qRoot := by
    refine orderOf_dvd_of_pow_eq_one ?_
    calc q ^ orderOf D.qRoot = (D.qRoot ^ D.denom) ^ orderOf D.qRoot :=
          congrArg (fun z : ℂˣ => z ^ orderOf D.qRoot) D.qRoot_zpow.symm
      _ = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
            pow_orderOf_eq_one, one_zpow]
  obtain ⟨d, hd⟩ : (m : ℤ) ∣ D.denom := by
    have h1 : (orderOf D.qRoot : ℤ) ∣ D.denom * (orderOf q : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.2
        (by rw [zpow_mul, D.qRoot_zpow, zpow_natCast, pow_orderOf_eq_one])
    rw [hm, Nat.cast_mul, mul_comm D.denom] at h1
    exact (mul_dvd_mul_iff_left hl).1 h1
  have hm0 : (m : ℤ) ≠ 0 := fun h1 => D.denom_ne_zero (by rw [hd, h1, zero_mul])
  have hd0 : d ≠ 0 := fun h1 => D.denom_ne_zero (by rw [hd, h1, mul_zero])
  obtain ⟨B, hB⟩ : ∃ B : Λ →+ Λ →+ ℤ, ∀ x y, D.form x y = m * B x y := by
    have hdvd : ∀ x y : Λ, ∃ k : ℤ, D.form x y = m * k := fun x y => by
      have h1 : (orderOf D.qRoot : ℤ) ∣ D.form (orderOf q • x) y :=
        orderOf_dvd_iff_zpow_eq_one.2 (h x y)
      rw [hm, Nat.cast_mul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h1
      have h2 : (m : ℤ) ∣ D.form x y := (mul_dvd_mul_iff_left hl).1 h1
      exact h2
    choose f hf using hdvd
    have hr : ∀ x y z, f x (y + z) = f x y + f x z := fun x y z =>
      mul_left_cancel₀ hm0 (by rw [mul_add, ← hf, ← hf, ← hf, map_add])
    have hs : ∀ x z y, f (x + z) y = f x y + f z y := fun x z y =>
      mul_left_cancel₀ hm0 (by rw [mul_add, ← hf, ← hf, ← hf, map_add, AddMonoidHom.add_apply])
    exact ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (f x) (hr x))
      (fun x z => AddMonoidHom.ext fun y => hs x z y), hf⟩
  have hsymm : ∀ x y, B x y = B y x := fun x y =>
    mul_left_cancel₀ hm0 (by rw [← hB, ← hB, D.form_symm x y])
  have hq : (D.qRoot ^ m) ^ d = q := by
    rw [← zpow_natCast, ← zpow_mul, ← hd, D.qRoot_zpow]
  obtain ⟨D', hv, hf, hp⟩ : ∃ D' : RibbonDatum G ℂ q,
      D'.qRoot = D.qRoot ^ m ∧ D'.form = B ∧ D'.parity = D.parity := by
    clear key h' h
    refine' ⟨(RibbonDatum.mk (denom := d) (form := B) (qRoot := D.qRoot ^ m)
      (parity := D.parity) ..), rfl, rfl, rfl⟩
    all_goals first
      | exact hd0
      | exact hsymm
      | exact hq
      | (cases D; assumption)
      | (intros; apply mul_left_cancel₀ hm0; rw [← hB]; cases D; dsimp only at *; grind)
  have hb : ∀ x y, D'.bicharacter x y = D.bicharacter x y := fun x y => by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, hv, hf, hB, zpow_mul, zpow_natCast]
  exact ⟨D', ⟨by rw [hv, ← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one], key D' hb⟩, hb, hp⟩

/-- A root of `q` of `ℓ`-th power one, as in the source, can always be had: it gives factorisable
data with the same bicharacter and the same signs of the ribbon structure. -/
theorem exists_factorisable_root (hq : G.IsFrobeniusOrder q) (hD : IsFactorisableBraiding D) :
    ∃ D' : RibbonDatum G ℂ q, D'.qRoot ^ orderOf q = 1 ∧ IsFactorisableBraiding D' ∧
      (∀ x y, D'.bicharacter x y = D.bicharacter x y) ∧ D'.parity = D.parity :=
  let ⟨h, h'⟩ := (factorisable_iff hq).1 hD
  let ⟨D', ⟨h1, _⟩, h2, h3⟩ := exists_factorisable_of_nondegenerate h h'
  ⟨D', h1, (factorisable_congr h2).2 hD, h2, h3⟩

/-- At odd order `q^B (x, y) = 1` for all `y` exactly for `x` in `ℓ Λ`. -/
theorem bicharacter_eq_one_iff (hℓ : Odd (orderOf q))
    (hD : D.qRoot ^ orderOf q = 1 ∧ ∀ x : Λ, x ∈ mugerLattice D ↔ ∃ z : Λ, x = orderOf q • z)
    (x : Λ) :
    (∀ y, D.bicharacter x y = 1) ↔ ∃ z : Λ, x = orderOf q • z := by
  refine Iff.trans ⟨?_, ?_⟩ (hD.2 x)
  · intro h y
    change (orderOf D.qRoot : ℤ) ∣ 2 * D.form x y
    have h1 : (orderOf D.qRoot : ℤ) ∣ D.form x y := orderOf_dvd_iff_zpow_eq_one.2 (h y)
    exact h1.mul_left 2
  · intro h y
    obtain ⟨k, hk⟩ := hℓ
    have h1 : (orderOf D.qRoot : ℤ) ∣ (orderOf q : ℤ) :=
      Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hD.1)
    have h2 : (orderOf D.qRoot : ℤ) ∣ 2 * D.form x y := h y
    have h3 : D.form x y = (orderOf q : ℤ) * D.form x y - 2 * D.form x y * k := by
      rw [hk]
      push_cast
      ring
    have h4 : (orderOf D.qRoot : ℤ) ∣ D.form x y :=
      (dvd_sub (h1.mul_right _) (h2.mul_right _)).trans (dvd_of_eq h3.symm)
    exact orderOf_dvd_iff_zpow_eq_one.1 h4

/-- For a semisimple group the form is determined by the roots, so that every root of `q` of
`ℓ`-th power one gives factorisable data when `ℓ` is prime to the Cartan determinant. -/
theorem factorisable_of_semisimple [DecidableEq I] (hG : G.IsFrobeniusOrder q)
    (hss : ∀ x : Λ, (∀ i, G.coroot i x = 0) → x = 0)
    (hdet : (orderOf q).Coprime G.cartan.cartan.det.natAbs) (hr : D.qRoot ^ orderOf q = 1) :
    IsFactorisableBraiding D :=
  (factorisable_iff_lattice hG hr).2 fun x => (ShortProofs.mem_mugerLattice_iff hr x).symm.trans
    (RootOfUnityTests.mem_mugerLattice_iff_of_semisimple hG hss hdet hr x)

/-- Assumption 3.1 is part of standard data: the order is odd, and it is prime to `3` if some
symmetrizer is `3`, as beside a factor `G₂`. -/
theorem order_of_standard (hD : IsStandardBraiding D) :
    Odd (orderOf q) ∧ ∀ i, G.cartan.d i = 3 → ¬3 ∣ orderOf q :=
  ⟨hD.isFrobeniusOrder.odd, fun i hi h3 => by
    have h := hD.isFrobeniusOrder.coprime i
    rw [hi] at h
    exact absurd (Nat.dvd_gcd h3 dvd_rfl) (by rw [h]; norm_num)⟩

/-- The condition on a general linear factor contains that the summand is one. -/
theorem isGLFactor_of_standard {P : Submodule ℤ Λ} {S : Set I}
    (h : IsStandardGLFactor D P S) : IsGLFactor G P S :=
  let ⟨n, ε, e, he, _⟩ := h
  ⟨n, ε, e, he⟩

end General

/-- A root of unity of each order. -/
theorem exists_orderOf (n : ℕ) (hn : n ≠ 0) : ∃ v : ℂˣ, orderOf v = n :=
  ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _), by
    rw [← orderOf_units, Units.val_mk0]
    exact (Complex.isPrimitiveRoot_exp n hn).eq_orderOf.symm⟩

/-- On a torus standard data have a positive semidefinite form, up to the sign of `d`, and the
vectors of the bases `ε` of the factors have the value `d`. -/
theorem exists_squares_of_standard {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {q : ℂˣ} {D : RibbonDatum (ReductiveDatum.torus Λ) ℂ q}
    (hD : IsStandardBraiding D) (x : Λ) :
    0 ≤ D.denom * D.form x x := by
  classical
  obtain ⟨m, c, P, hP, -, -, hf, horth⟩ := hD.exists_orthogonal_factors
  have hmem : x ∈ ⨆ t, P t := hP.submodule_iSup_eq_top ▸ Submodule.mem_top
  obtain ⟨f, hfP, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).1 hmem
  rw [f.sum_fintype _ fun _ => rfl] at hsum
  have h1 : D.form x x = ∑ t, D.form (f t) (f t) := by
    conv_lhs => rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum]
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_eq_single t (fun s _ hs => horth s t hs _ (hfP s) _ (hfP t))
      (fun hn => absurd (Finset.mem_univ t) hn)
  rw [h1, Finset.mul_sum]
  refine Finset.sum_nonneg fun t _ => ?_
  rcases hf t with ⟨n, ε, e, -, hB⟩ | ⟨⟨i, -⟩, -⟩
  · have h2 : (f t : Λ) = ∑ b, ε.repr ⟨f t, hfP t⟩ b • (ε b : Λ) :=
      (congrArg Subtype.val (ε.sum_repr ⟨f t, hfP t⟩)).symm.trans (Submodule.coe_sum _ _ _)
    rw [h2]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, hB,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.mul_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    nlinarith [mul_self_nonneg (ε.repr ⟨f t, hfP t⟩ a * D.denom)]
  · exact i.elim0

/-- A form on the integers is fixed by its value at the pair of generators. -/
theorem form_int {q : ℂˣ} (D : RibbonDatum (ReductiveDatum.torus ℤ) ℂ q) (x y : ℤ) :
    D.form x y = x * y * D.form 1 1 := by
  have hx : D.form x y = x * D.form 1 y := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_zsmul, AddMonoidHom.smul_apply]
    rw [smul_eq_mul]
  have hy : D.form 1 y = y * D.form 1 1 := by
    conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_zsmul]
    rw [smul_eq_mul]
  rw [hx, hy, mul_assoc]

/-- On the torus of rank one standard data have the form `(x, y) ↦ x y`: the generator has the
value `d`. -/
theorem form_one_of_standard {q : ℂˣ} {D : RibbonDatum (ReductiveDatum.torus ℤ) ℂ q}
    (hD : IsStandardBraiding D) : D.form 1 1 = D.denom := by
  classical
  obtain ⟨m, c, P, hP, -, -, hf, -⟩ := hD.exists_orthogonal_factors
  obtain ⟨t, ht⟩ : ∃ t, P t ≠ ⊥ := by
    by_contra h
    have h0 : (⨆ t, P t) = ⊥ := iSup_eq_bot.2 fun t => not_not.1 fun ht => h ⟨t, ht⟩
    rw [hP.submodule_iSup_eq_top] at h0
    exact one_ne_zero (((Submodule.eq_bot_iff _).1 h0 (1 : ℤ)) Submodule.mem_top)
  rcases hf t with ⟨n, ε, e, -, hB⟩ | ⟨⟨i, -⟩, -⟩
  · obtain ⟨a⟩ : Nonempty (Fin n) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      refine ht ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      have h2 := ε.sum_repr ⟨x, hx⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h2
      exact (congrArg Subtype.val h2).symm
    set b : ℤ := (ε a : ℤ) with hb
    have hbb : b * b * D.form 1 1 = D.denom := by
      have h2 := hB a a
      rw [if_pos rfl] at h2
      rw [← h2, form_int D (ε a : ℤ) (ε a : ℤ)]
    obtain ⟨u, hu⟩ : ∃ u : ℤ, 1 = u * b := by
      have h1 : (1 : ℤ) ∈ ⨆ s, P s := hP.submodule_iSup_eq_top ▸ Submodule.mem_top
      have h2 : ∀ s, s ≠ t → P s = ⊥ := fun s hs => by
        by_contra hne
        obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hdis := hP.submodule_iSupIndep.pairwiseDisjoint hs
        have : y * b = 0 := (Submodule.disjoint_def.1 hdis) (y * b)
          (by rw [mul_comm, ← smul_eq_mul]; exact Submodule.smul_mem _ _ hy)
          (by rw [← smul_eq_mul]; exact Submodule.smul_mem _ _ (ε a).2)
        rcases mul_eq_zero.1 this with h | h
        · exact hy0 h
        · exact ε.ne_zero a (Subtype.ext h)
      have h3 : (⨆ s, P s) ≤ P t := iSup_le fun s => by
        by_cases hs : s = t
        · rw [hs]
        · rw [h2 s hs]; exact bot_le
      have h4 := h3 h1
      have h5 : ∀ a', a' = a := fun a' => by
        by_contra hne
        have := hB a' a
        rw [if_neg hne] at this
        have h6 : (ε a' : ℤ) * b * D.form 1 1 = 0 := by
          rw [hb, ← form_int D, this]
        have h7 : D.form 1 1 ≠ 0 := fun h => D.denom_ne_zero (by rw [← hbb, h, mul_zero])
        rcases mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h7) with h | h
        · exact ε.ne_zero a' (Subtype.ext h)
        · exact ε.ne_zero a (Subtype.ext h)
      refine ⟨ε.repr ⟨1, h4⟩ a, ?_⟩
      have h8 := congrArg Subtype.val (ε.sum_repr ⟨1, h4⟩)
      rw [Finset.sum_eq_single a (fun a' _ h => absurd (h5 a') h) (by simp)] at h8
      simpa [hb] using h8.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu.symm with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [← hbb, h] <;> ring
  · exact i.elim0

/-- The torus of rank one with `(x, y) ↦ x y` has standard data, whatever the denominator: here
`d = 2` and the form `d B` is `2 x y`. -/
theorem standard_torus (v : ℂˣ) (hv : v ^ orderOf (v ^ (2 : ℤ)) = 1)
    (hG : (ReductiveDatum.torus ℤ).IsFrobeniusOrder (v ^ (2 : ℤ))) :
    IsStandardBraiding (torusData 2 2 two_ne_zero v) := by
  classical
  refine ⟨hG, hv, 1, fun i => i.elim0, fun _ => ⊤, ?_, fun i => i.elim0, fun i => i.elim0,
    fun t => Or.inl ⟨1, (Module.Basis.singleton (Fin 1) ℤ).map
      (LinearEquiv.ofTop (⊤ : Submodule ℤ ℤ) rfl).symm,
      ⟨fun p => p.elim0, fun i => i.1.elim0, fun p => p.elim0, fun i => i.1.elim0⟩,
      fun p => p.elim0, fun a b => ?_⟩,
    fun s t hst => absurd (Subsingleton.elim s t) hst⟩
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
  · rw [torusData_form, if_pos (Subsingleton.elim a b)]
    simp [torusData]

/-- A torus allows every odd order above one. -/
theorem isFrobeniusOrder_torus {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {q : ℂˣ} (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    (ReductiveDatum.torus Λ).IsFrobeniusOrder q :=
  ⟨h1, h2, fun i => i.elim0⟩

/-- The form `(x, y) ↦ 2 x y` on the torus of rank one is factorisable at every odd order and is
not standard. -/
theorem factorisable_not_standard (v : ℂˣ) (h1 : 1 < orderOf v) (h2 : Odd (orderOf v)) :
    IsFactorisableBraiding (torusData 2 1 one_ne_zero v) ∧
      ¬ IsStandardBraiding (torusData 2 1 one_ne_zero v) := by
  have hq : orderOf (v ^ (1 : ℤ)) = orderOf v := by rw [zpow_one]
  have hr : (torusData 2 1 one_ne_zero v).qRoot ^ orderOf (v ^ (1 : ℤ)) = 1 := by
    change v ^ _ = 1
    rw [hq, pow_orderOf_eq_one]
  refine ⟨isFactorisableBraiding_of_mugerLattice (isFrobeniusOrder_torus (by rw [hq]; exact h1)
    (by rw [hq]; exact h2)) hr fun x hx => ?_, fun h => ?_⟩
  · have h := (ShortProofs.mem_mugerLattice_iff hr x).1 hx 1
    rw [torusData_form, hq] at h
    obtain ⟨k, hk⟩ := h2
    have h4 : (orderOf v : ℤ) ∣ x := by
      refine (Int.isCoprime_iff_nat_coprime.2 ?_ : IsCoprime (orderOf v : ℤ) 4).dvd_of_dvd_mul_left
        (h.trans (dvd_of_eq (by ring)))
      rw [Int.natAbs_natCast]
      exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ⟨k, hk⟩)
    obtain ⟨z, hz⟩ := h4
    exact ⟨z, by rw [hq, nsmul_eq_mul]; exact hz⟩
  · have h3 := form_one_of_standard h
    rw [torusData_form] at h3
    simp [torusData] at h3

/-- The zero form of a torus is not factorisable. -/
theorem not_factorisable_zero (v : ℂˣ) (h1 : 1 < orderOf v) (h2 : Odd (orderOf v)) :
    ¬ IsFactorisableBraiding (torusData 0 1 one_ne_zero v) := fun h => by
  have hq : orderOf (v ^ (1 : ℤ)) = orderOf v := by rw [zpow_one]
  obtain ⟨z, hz⟩ := ((factorisable_iff (isFrobeniusOrder_torus (hq ▸ h1) (hq ▸ h2))).1 h).2 1
    fun y => by simp [RibbonDatum.bicharacter, torusData_form]
  rw [hq, nsmul_eq_mul] at hz
  have h3 := Int.eq_one_of_mul_eq_one_right (by omega) hz.symm
  omega

/-- A root of order nine of a `q` of order three with the form `d B = x y` does not give a
braiding of the small quantum group, although `q^B` is trivial between two multiples of `3`. -/
theorem not_factorisable_nine (v : ℂˣ) (hv : orderOf v = 9) :
    orderOf (v ^ (3 : ℤ)) = 3 ∧ ¬ IsFactorisableBraiding (torusData 1 3 three_ne_zero v) ∧
      ∀ x y : ℤ, (torusData 1 3 three_ne_zero v).bicharacter
        (orderOf (v ^ (3 : ℤ)) • x) (orderOf (v ^ (3 : ℤ)) • y) = 1 := by
  have hq : orderOf (v ^ (3 : ℤ)) = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, orderOf_pow' _ (by norm_num), hv]
    norm_num
  refine ⟨hq, fun h => ?_, fun x y => ?_⟩
  · have h3 := bicharacter_of_factorisable
      (isFrobeniusOrder_torus (by rw [hq]; norm_num) (by rw [hq]; decide)) h (1 : ℤ) (1 : ℤ)
    rw [RibbonDatum.bicharacter, torusData_form, hq] at h3
    have h4 := orderOf_dvd_iff_zpow_eq_one.2 (show v ^ (1 * (3 • (1 : ℤ) * 1)) = 1 from h3)
    rw [hv] at h4
    norm_num at h4
  · rw [RibbonDatum.bicharacter, torusData_form, hq]
    change v ^ _ = 1
    rw [← orderOf_dvd_iff_zpow_eq_one, hv, nsmul_eq_mul, nsmul_eq_mul]
    exact ⟨x * y, by push_cast; ring⟩

/-- A root of order six of a `q` of order three with the form `d B = x y`: the weights of the
transparent objects are the multiples of `3`, but `q^B` has the value `-1` between `3` and `1`, so
the data are not factorisable. -/
theorem not_factorisable_six (v : ℂˣ) (hv : orderOf v = 6) :
    orderOf (v ^ (2 : ℤ)) = 3 ∧
      (∀ x : ℤ, x ∈ mugerLattice (torusData 1 2 two_ne_zero v) ↔
        ∃ z : ℤ, x = orderOf (v ^ (2 : ℤ)) • z) ∧
      ¬ IsFactorisableBraiding (torusData 1 2 two_ne_zero v) := by
  have hq : orderOf (v ^ (2 : ℤ)) = 3 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, orderOf_pow' _ (by norm_num), hv]
    norm_num
  refine ⟨hq, fun x => ⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · have h1 : (orderOf v : ℤ) ∣ _ := h 1
    rw [torusData_form, hv] at h1
    refine ⟨x / 3, ?_⟩
    rw [hq, nsmul_eq_mul]
    push_cast at h1 ⊢
    omega
  · rintro ⟨z, rfl⟩ y
    change (orderOf v : ℤ) ∣ _
    rw [torusData_form, hv, hq, nsmul_eq_mul]
    exact ⟨z * y, by push_cast; ring⟩
  · have h3 := bicharacter_of_factorisable
      (isFrobeniusOrder_torus (by rw [hq]; norm_num) (by rw [hq]; decide)) h (1 : ℤ) (1 : ℤ)
    rw [RibbonDatum.bicharacter, torusData_form, hq] at h3
    have h4 := orderOf_dvd_iff_zpow_eq_one.2 (show v ^ (1 * (3 • (1 : ℤ) * 1)) = 1 from h3)
    rw [hv] at h4
    norm_num at h4

/-- The same root of order six with the form `d B = 2 x y`: its `3`rd power is `-1`, but `q^B` is
`(x, y) ↦ q ^ (x y)`, and the data are factorisable. -/
theorem factorisable_other_root (v : ℂˣ) (hv : orderOf v = 6) :
    (torusData 2 2 two_ne_zero v).qRoot ^ orderOf (v ^ (2 : ℤ)) ≠ 1 ∧
      IsFactorisableBraiding (torusData 2 2 two_ne_zero v) := by
  have hq : orderOf (v ^ (2 : ℤ)) = 3 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, orderOf_pow' _ (by norm_num), hv]
    norm_num
  refine ⟨fun h => ?_, ⟨SmallHopf.exists_isFactorizable_torus (by rw [hq]; decide) fun x y => ?_⟩⟩
  · have h1 := orderOf_dvd_of_pow_eq_one (show v ^ orderOf (v ^ (2 : ℤ)) = 1 from h)
    rw [hq, hv] at h1
    norm_num at h1
  · rw [RibbonDatum.bicharacter, torusData_form, ← zpow_mul]
    rfl

/-- For `SL₃` no data at the order three are factorisable: `q^B` has the value `q ^ 2` between
three times the first fundamental weight and that weight. -/
theorem not_factorisable_sl3 {q : ℂˣ} (hq : orderOf q = 3)
    (D : RibbonDatum ReductiveDatum.sl3 ℂ q) : ¬ IsFactorisableBraiding D := fun h => by
  have h3 := bicharacter_of_factorisable
    ⟨by rw [hq]; norm_num, by rw [hq]; decide, fun i => Nat.coprime_one_right _⟩ h
    (Pi.single 0 1) (Pi.single 0 1)
  have h0 : 3 • (Pi.single 0 1 : Fin 2 → ℤ) =
      (2 : ℤ) • ReductiveDatum.sl3.root 0 + ReductiveDatum.sl3.root 1 := by decide
  have r0 : ReductiveDatum.sl3.rootPairing 0 (Pi.single 0 1) = 1 := by decide
  have r1 : ReductiveDatum.sl3.rootPairing 1 (Pi.single 0 1) = 0 := by decide
  rw [hq, RibbonDatum.bicharacter, D.form_symm, h0, map_add, map_zsmul, D.form_root, D.form_root,
    r0, r1, mul_one, mul_zero, add_zero, smul_eq_mul, mul_comm, zpow_mul, D.qRoot_zpow,
    ← orderOf_dvd_iff_zpow_eq_one, hq] at h3
  norm_num at h3

/-- Cross terms between two factors are not allowed: a form `1, 2; 2, 1` is not standard. -/
theorem not_standard_cross (v : ℂˣ) : ¬ IsStandardBraiding (torusData₂ 1 2 v) := fun h => by
  have h1 := exists_squares_of_standard h ![1, -1]
  rw [torusData₂_form] at h1
  simp [torusData₂] at h1

/-- The standard data of the torus of rank two are factorisable at `ℓ = 5`, although the weight
`(1, 2)` has a trivial double braiding with itself. -/
theorem factorisable_torus₂ (v : ℂˣ) (hv : orderOf v = 5) :
    IsFactorisableBraiding (torusData₂ 1 0 v) ∧
      ((torusData₂ 1 0 v).bicharacter ![1, 2] ![1, 2] *
        (torusData₂ 1 0 v).bicharacter ![1, 2] ![1, 2] = 1) := by
  have hq : orderOf (v ^ (1 : ℤ)) = 5 := by rw [zpow_one, hv]
  have hr : (torusData₂ 1 0 v).qRoot ^ orderOf (v ^ (1 : ℤ)) = 1 := by
    change v ^ _ = 1
    rw [hq, ← hv, pow_orderOf_eq_one]
  refine ⟨isFactorisableBraiding_of_mugerLattice (isFrobeniusOrder_torus (by rw [hq]; norm_num)
    (by rw [hq]; decide)) hr fun x hx => ?_, ?_⟩
  · have key : ∀ y : Fin 2 → ℤ, (5 : ℤ) ∣ 2 * (x 0 * y 0 + x 1 * y 1) := fun y => by
      have h := (ShortProofs.mem_mugerLattice_iff hr x).1 hx y
      rw [torusData₂_form, hq, one_mul, zero_mul, add_zero] at h
      exact_mod_cast h
    obtain ⟨c, hc⟩ := key ![1, 0]
    obtain ⟨d, hd⟩ := key ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc hd
    refine ⟨![3 * c - x 0, 3 * d - x 1], funext fun i => ?_⟩
    rw [hq, Pi.smul_apply, nsmul_eq_mul]
    fin_cases i <;> simp <;> omega
  · rw [RibbonDatum.bicharacter, torusData₂_form]
    change v ^ _ * v ^ _ = 1
    rw [← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hv]
    simp

/-- `GL_N` is one general linear factor, on which the form `δ_ab` with the root `q` gives standard
data. -/
theorem standard_gl (N : ℕ) (q : ℂˣ) (hG : (ReductiveDatum.gl N).IsFrobeniusOrder q) :
    IsStandardGLFactor (glData N q) ⊤ Set.univ ∧ IsStandardBraiding (glData N q) := by
  classical
  let ε : Module.Basis (Fin N) ℤ (⊤ : Submodule ℤ (Fin N → ℤ)) :=
    (Pi.basisFun ℤ (Fin N)).map (LinearEquiv.ofTop _ rfl).symm
  have hε : ∀ a, ((ε a : Fin N → ℤ)) = Pi.single a 1 := fun a => by simp [ε]
  have hroot : ∀ p : Fin (N - 1),
      (ReductiveDatum.gl N).root p = (ε ⟨p, by omega⟩ : Fin N → ℤ) - ε ⟨p + 1, by omega⟩ ∧
      ∀ a, (ReductiveDatum.gl N).coroot p (ε a) =
        (if a = ⟨p, by omega⟩ then 1 else 0) - if a = ⟨p + 1, by omega⟩ then 1 else 0 := fun p =>
    ⟨by rw [hε, hε]; rfl, fun a => by
      rw [hε]; simp [ReductiveDatum.gl, Pi.single_apply, eq_comm]⟩
  have hform : ∀ a b, (glData N q).form (ε a) (ε b) = if a = b then (glData N q).denom else 0 :=
    fun a b => by rw [hε, hε]; simp [glData, Pi.single_apply, eq_comm]
  refine ⟨⟨N, ε, (Equiv.Set.univ _).symm, hroot, hform⟩, hG, pow_orderOf_eq_one q, 1, fun _ => 0,
    fun _ => ⊤, ?_, fun _ => Submodule.mem_top, fun _ t ht => absurd (Subsingleton.elim _ _) ht,
    fun _ => Or.inl ⟨N, ε, (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).symm, hroot,
      hform⟩, fun s t hst => absurd (Subsingleton.elim s t) hst⟩
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩

/-- At a `q` of order two the same datum of `GL₁` is not standard, since Assumption 3.1 asks for
an odd order. -/
theorem not_standard_even (q : ℂˣ) (hq : orderOf q = 2) : ¬ IsStandardBraiding (glData 1 q) :=
  fun h => absurd h.isFrobeniusOrder.odd (by rw [hq]; decide)

/-- For `SL₂` at odd `ℓ` the root of `q` of `ℓ`-th power one gives standard data, and minus that
root does not. -/
theorem standard_sl2 (r : ℂˣ) (h1 : 1 < orderOf r) (h2 : Odd (orderOf r)) :
    IsStandardBraiding (LusztigRep.sl2RibbonDatum ℂ r) ∧
      ¬ IsStandardBraiding (LusztigRep.sl2RibbonDatum ℂ (-r)) := by
  classical
  have hord : orderOf (r ^ 2) = orderOf r :=
    (Nat.coprime_two_right.2 h2).orderOf_pow
  refine ⟨⟨⟨by rwa [hord], by rwa [hord], fun i => ?_⟩, ?_, 1, fun _ => 0, fun _ => ⊤, ?_,
    fun _ => Submodule.mem_top, fun i t ht => ?_,
    fun t => Or.inr ⟨⟨0, Subsingleton.elim _ _⟩, fun A hA hne hAne => ?_, fun x _ hx => ?_,
      fun T _ hT => ?_⟩, fun s t hst => absurd (Subsingleton.elim s t) hst⟩, fun h => ?_⟩
  · exact Nat.coprime_one_right _
  · change r ^ orderOf (r ^ 2) = 1
    rw [hord, pow_orderOf_eq_one]
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
  · exact absurd (Subsingleton.elim _ _) ht
  · refine absurd (Set.eq_of_subset_of_subset hA fun i _ => ?_) hAne
    obtain ⟨j, hj⟩ := hne
    rwa [Subsingleton.elim i j]
  · exact hx 0 (Subsingleton.elim _ _)
  · obtain rfl : T = Finset.univ := Finset.eq_univ_of_forall fun i => by
      rw [← Finset.mem_coe, hT]; exact Subsingleton.elim _ _
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, Finset.mem_univ 0⟩, hord]
    exact Nat.coprime_two_right.2 h2
  · have h3 := h.qRoot_pow
    change (-r) ^ orderOf ((-r) ^ 2) = 1 at h3
    rw [neg_sq, hord, Odd.neg_pow h2, pow_orderOf_eq_one] at h3
    exact absurd (congrArg Units.val h3) (by norm_num)

/-- `PGL₃` has standard data exactly at the odd orders prime to its Cartan determinant `3`. -/
theorem exists_standard_pgl3_iff (q : ℂˣ) :
    (∃ D : RibbonDatum pgl3 ℂ q, IsStandardBraiding D) ↔
      1 < orderOf q ∧ Odd (orderOf q) ∧ ¬ 3 ∣ orderOf q := by
  classical
  refine ⟨fun ⟨D, hD⟩ => ⟨hD.isFrobeniusOrder.one_lt, hD.isFrobeniusOrder.odd, ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨adjointData _ _ _ q, ⟨h1, h2, fun i => ?_⟩, pow_orderOf_eq_one q, 1,
      fun _ => 0, fun _ => ⊤, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩, fun _ => Submodule.mem_top,
      fun _ t ht => absurd (Subsingleton.elim _ _) ht,
      fun t => Or.inr (isSimpleFactor_adjoint _ _ (by decide) (by decide) (by decide)
        (by
          rw [show (CartanDatum.typeA 2).cartan.det.natAbs = 3 by decide]
          exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm)
        (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _)),
      fun s t hst => absurd (Subsingleton.elim s t) hst⟩⟩
  · -- the weight `(ℓ / 3) (α₀ - α₁)` has trivial double braiding with every weight
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h => by
      have := hD.isFrobeniusOrder.one_lt
      omega
    have hy (y : Fin 2 → ℤ) : y = y 0 • pgl3.root 0 + y 1 • pgl3.root 1 := by
      funext i
      fin_cases i <;> simp [pgl3, ReductiveDatum.adjoint]
    have h0 : pgl3.rootPairing 0 ![(k : ℤ), -k] = 3 * k := by
      change ((1 : ℕ) : ℤ) • ∑ j, (![2, -1] : Fin 2 → ℤ) j * ![(k : ℤ), -k] j = 3 * k
      simp
      ring
    have h1 : pgl3.rootPairing 1 ![(k : ℤ), -k] = -(3 * k) := by
      change ((1 : ℕ) : ℤ) • ∑ j, (![-1, 2] : Fin 2 → ℤ) j * ![(k : ℤ), -k] j = -(3 * k)
      simp
      ring
    obtain ⟨z, hz⟩ := (hD.mem_mugerLattice_iff ![(k : ℤ), -k]).1
      ((ShortProofs.mem_mugerLattice_iff hD.qRoot_pow _).2 fun y => by
        rw [hy y, map_add, map_zsmul, map_zsmul, D.form_root, D.form_root, h0, h1, hk]
        exact ⟨2 * (D.denom * (y 0 - y 1)), by simp only [smul_eq_mul]; push_cast; ring⟩)
    have h2 := congrFun hz 0
    rw [Pi.smul_apply, nsmul_eq_mul, hk] at h2
    simp only [Matrix.cons_val_zero, Nat.cast_mul, Nat.cast_ofNat] at h2
    have h3 : (k : ℤ) * (3 * z 0 - 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact hk0 (by exact_mod_cast h)
    · omega
  · fin_cases i <;> exact Nat.coprime_one_right _

/-- `G₂` has standard data exactly at the odd orders prime to `3`. -/
theorem exists_standard_g2_iff (q : ℂˣ) :
    (∃ D : RibbonDatum g2 ℂ q, IsStandardBraiding D) ↔
      1 < orderOf q ∧ Odd (orderOf q) ∧ ¬ 3 ∣ orderOf q := by
  classical
  refine ⟨fun ⟨D, hD⟩ => ⟨hD.isFrobeniusOrder.one_lt, hD.isFrobeniusOrder.odd, fun h3 => ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨adjointData _ _ _ q, ⟨h1, h2, fun i => ?_⟩, pow_orderOf_eq_one q, 1,
      fun _ => 0, fun _ => ⊤, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩, fun _ => Submodule.mem_top,
      fun _ t ht => absurd (Subsingleton.elim _ _) ht,
      fun t => Or.inr (isSimpleFactor_adjoint _ _ (by decide) (by decide) (by decide)
        (Nat.coprime_one_right _) (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _)),
      fun s t hst => absurd (Subsingleton.elim s t) hst⟩⟩
  · have h : ∃ i, g2.cartan.d i = 3 := by decide
    obtain ⟨i, hi⟩ := h
    exact (order_of_standard hD).2 i hi h3
  · have h : ∀ i, g2.cartan.d i = 1 ∨ g2.cartan.d i = 3 := by decide
    rcases h i with h | h <;> rw [h]
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)

open StatementNotions.SmallHopf in
/-- In the small quantum group `K_μ ^ ℓ = 1` and `E_i ^ ℓ = F_i ^ ℓ = 0`, and its dimension is
`ℓ ^ (2 N + n)` for `N` positive roots and weights of rank `n`. -/
theorem finrank_smallHopf {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q) {w : List I}
    (hw : G.cartan.IsLongestWord w) :
    (∀ μ, K G q μ ^ orderOf q = 1) ∧ (∀ i, E G q i ^ orderOf q = 0 ∧ F G q i ^ orderOf q = 0) ∧
      Module.finrank ℂ (StatementNotions.SmallHopf G q) =
        orderOf q ^ (2 * w.length + Module.finrank ℤ Λ) :=
  have := Fact.mk hq
  ⟨K_pow_orderOf, fun i => ⟨E_pow_orderOf hq i, F_pow_orderOf hq i⟩, SmallHopf.finrank_eq hw⟩

open StatementNotions.SmallHopf in
/-- For `SL₂` the small quantum group is that of `sl₂`, given by `E`, `F` and `K`, and its R-matrix
is the explicit one, a truncated sum of powers of `E` and `F` times a Gauss sum in `K`. -/
theorem rMatrix_sl2 {q : ℂˣ} (h1 : 1 < orderOf q) [Fact (Odd (orderOf q))]
    [Fact (IsPrimitiveRoot (q : ℂ) (orderOf q))] {D : RibbonDatum ReductiveDatum.sl2 ℂ q}
    (hr : D.qRoot ^ orderOf q = 1) :
    ∃ e : SmallSlTwo q (orderOf q) ≃ₐc[ℂ] StatementNotions.SmallHopf ReductiveDatum.sl2 q,
      ∀ V W : FreeLusztigRep ReductiveDatum.sl2 ℂ q,
        Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map (rep V) (rep W) (Algebra.TensorProduct.map
            e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom (SmallSlTwo.rMatrix q _))) =
          rMatrix D V W :=
  let ⟨e, hE, hF, hK⟩ := SmallHopf.exists_smallSlTwo_equiv h1
  ⟨e, SmallHopf.pairRep_rMatrix_smallSlTwo hr e.toAlgEquiv.toAlgHom hE hF hK⟩

end ShortProofs.BraidingDataTests
