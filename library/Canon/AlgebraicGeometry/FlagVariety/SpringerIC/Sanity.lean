import Canon.AlgebraicGeometry.FlagVariety.SpringerIC
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Atoms
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.PrincipalIdealDomain

open CategoryTheory

/-- The root datum of `SL₂`: `M = N = ℤ` with the multiplication pairing, roots `true ↦ 2`,
`false ↦ -2`, coroots `true ↦ 1`, `false ↦ -1`, each reflection swapping the two roots. -/
def sl2RootDatum : RootDatum Bool ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap :=
    ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
      ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
  root := ⟨fun b => if b then 2 else -2, by intro a b h; cases a <;> cases b <;> simp_all⟩
  coroot := ⟨fun b => if b then 1 else -1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := ⟨not, not, Bool.not_not, Bool.not_not⟩
  reflectionPerm_root i j := by cases i <;> cases j <;> rfl
  reflectionPerm_coroot i j := by cases i <;> cases j <;> rfl

/-- The root datum of `SL₂` is reduced: its roots are `±2`. -/
instance : sl2RootDatum.IsReduced :=
  ⟨fun i j _ => by cases i <;> cases j <;> first | exact Or.inl rfl | exact Or.inr rfl⟩

private lemma pairing_true (c : ℤ) :
    sl2RootDatum.toLinearMap (sl2RootDatum.root true) c = 2 * c := rfl

private lemma pairing_false (c : ℤ) :
    sl2RootDatum.toLinearMap (sl2RootDatum.root false) c = -2 * c := rfl

private lemma finrank_span_coroot_univ :
    Module.finrank ℤ (Submodule.span ℤ (sl2RootDatum.coroot '' Set.univ)) = 1 := by
  have h1 : (1 : ℤ) ∈ Submodule.span ℤ (sl2RootDatum.coroot '' Set.univ) :=
    Submodule.subset_span ⟨true, Set.mem_univ _, rfl⟩
  have : Submodule.span ℤ (sl2RootDatum.coroot '' Set.univ) = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => by simpa using Submodule.smul_mem _ x h1
  rw [this, finrank_top, Module.finrank_self]

namespace RootPairing.BalaCarterDatum

/-- `(G, α^∨)` is a Bala–Carter datum of `SL₂` (the regular orbit): `rank (𝔩')_0 = rank 𝔱 = 1 =
rank 𝔤_α = rank (𝔩')_2`. Catches a rank count omitting the Cartan `𝔱'`.
Catalogue: rt-def-bala-carter-datum. -/
theorem sl2_regular : ∃ d : sl2RootDatum.BalaCarterDatum, d.levi = Set.univ ∧ d.cochar = 1 := by
  refine ⟨⟨Set.univ, ⟨0, fun i => by simp⟩, 1, ⟨1, one_ne_zero, ?_⟩, ?_⟩, rfl, rfl⟩
  · rw [one_smul]; exact Submodule.subset_span ⟨true, Set.mem_univ _, rfl⟩
  · have h0 : {i | i ∈ (Set.univ : Set Bool) ∧
        sl2RootDatum.toLinearMap (sl2RootDatum.root i) 1 = 0} = ∅ := by
      ext b; cases b <;> simp [pairing_true, pairing_false]
    have h2 : {i | i ∈ (Set.univ : Set Bool) ∧
        sl2RootDatum.toLinearMap (sl2RootDatum.root i) 1 = 2} = {true} := by
      ext b; cases b <;> simp [pairing_true, pairing_false]
    simp only [h0, h2, finrank_span_coroot_univ, Set.ncard_empty, Set.ncard_singleton]

/-- The Bala–Carter datum `(G, α^∨)` of `SL₂` attached to the regular nilpotent orbit:
`Φ_L = Φ` (`μ = 0`), `λ = α^∨ = 1`, `rank (𝔩')_0 = rank 𝔱 = 1 = rank 𝔤_α = rank (𝔩')_2`.
See more: Bezrukavnikov–Mirković–Rumynin, §7.1, p. 33 (pdf p. 36).
Catalogue: rt-def-bala-carter-datum. -/
def sl2RegularDatum : sl2RootDatum.BalaCarterDatum where
  levi := Set.univ
  isLevi := ⟨0, fun i => by simp⟩
  cochar := 1
  cochar_mem := ⟨1, one_ne_zero, by
    rw [one_smul]; exact Submodule.subset_span ⟨true, Set.mem_univ _, rfl⟩⟩
  rank_eq := by
    have h0 : {i | i ∈ (Set.univ : Set Bool) ∧
        sl2RootDatum.toLinearMap (sl2RootDatum.root i) 1 = 0} = ∅ := by
      ext b; cases b <;> simp [pairing_true, pairing_false]
    have h2 : {i | i ∈ (Set.univ : Set Bool) ∧
        sl2RootDatum.toLinearMap (sl2RootDatum.root i) 1 = 2} = {true} := by
      ext b; cases b <;> simp [pairing_true, pairing_false]
    simp only [h0, h2, finrank_span_coroot_univ, Set.ncard_empty, Set.ncard_singleton]

/-- Test (Bala–Carter for `SL₂`): a datum with `L = G` has `λ = ±α^∨`, so the data with `L = G`
form one `W`-orbit, the regular orbit. Catches `⟨α, λ⟩ ≥ 2` in place of `= 2` (accepts `λ = 2α^∨`).
Catalogue: rt-def-bala-carter-datum. -/
theorem sl2_levi_univ (d : sl2RootDatum.BalaCarterDatum) (h : d.levi = Set.univ) :
    d.cochar = 1 ∨ d.cochar = -1 := by
  by_contra hc
  have hc1 : d.cochar ≠ 1 := fun h => hc (Or.inl h)
  have hc2 : d.cochar ≠ -1 := fun h => hc (Or.inr h)
  have h2 : {i | i ∈ d.levi ∧ sl2RootDatum.toLinearMap (sl2RootDatum.root i) d.cochar = 2} =
      ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    cases b
    · rw [pairing_false]; omega
    · rw [pairing_true]; omega
  have := d.rank_eq
  rw [h2, Set.ncard_empty, h, finrank_span_coroot_univ] at this
  omega

/-- For `L = T` the cocharacter is `0` (`T ∩ L' = 1`): the only datum with `L = T` is `(T, 0)`,
the zero orbit. Catches dropping the condition that `λ` factor through `T ∩ L'`.
Catalogue: rt-def-bala-carter-datum. -/
theorem sl2_levi_empty (d : sl2RootDatum.BalaCarterDatum) (h : d.levi = ∅) : d.cochar = 0 := by
  obtain ⟨m, hm, hmem⟩ := d.cochar_mem
  rw [h, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, smul_eq_mul] at hmem
  exact (mul_eq_zero.mp hmem).resolve_left hm

/-- Non-instance: `{α}` alone is not the root set of a Levi of `SL₂` (it is not `Φ ∩ ker μ`).
Catches dropping the Levi condition (`({α}, α^∨)` passes the rank test).
Catalogue: rt-def-bala-carter-datum. -/
theorem sl2_levi_ne_singleton (d : sl2RootDatum.BalaCarterDatum) : d.levi ≠ {true} := by
  intro h
  obtain ⟨μ, hμ⟩ := d.isLevi
  have ht := hμ true
  have hf := hμ false
  rw [h, pairing_true] at ht
  rw [h, pairing_false] at hf
  simp only [Set.mem_singleton_iff, true_iff] at ht
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, false_iff] at hf
  omega

end RootPairing.BalaCarterDatum

namespace Submodule.FilteredModification

/-- A filtered modification of length `i` is the same as a composition series of submodules of
length `i` ending at `⊤`: Mathlib's `CompositionSeries (Submodule R M)` (maximality in the modular
lattice `Submodule R M` is the covering relation `⋖`).
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
def compositionSeriesEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (i : ℕ) :
    FilteredModification R M i ≃
      {s : CompositionSeries (Submodule R M) // s.length = i ∧ s.last = ⊤} where
  toFun c := ⟨⟨i, c.step, fun j => c.covBy j⟩, rfl, c.step_last⟩
  invFun s :=
    { step := fun j => s.1 (Fin.cast (congrArg (· + 1) s.2.1.symm) j)
      step_last := by obtain ⟨s, rfl, hl⟩ := s; exact hl
      covBy := fun j => by obtain ⟨s, rfl, -⟩ := s; exact s.step j }
  left_inv _ := rfl
  right_inv s := by obtain ⟨s, rfl, -⟩ := s; rfl

/-- Under `compositionSeriesEquiv`, `p` is the head of the composition series: `M_0 = M'`.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem compositionSeriesEquiv_head {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {i : ℕ} (c : FilteredModification R M i) :
    (compositionSeriesEquiv R M i c).1.head = c.toModification :=
  rfl

/-- A flag of length `0` is the trivial modification `M' = M`.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem toModification_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : FilteredModification R M 0) : c.toModification = ⊤ :=
  c.step_last

/-- Non-instance: `4ℤ ⊂ ℤ` (quotient `ℤ/4`, of length two) is not a modification of length one.
Catches `M_{j-1} < M_j` (any quotient) in place of a simple quotient.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem int_four_not_length_one (c : FilteredModification ℤ ℤ 1) :
    c.toModification ≠ Ideal.span {4} := by
  intro h
  have hc := c.covBy 0
  have h0 : c.step (Fin.castSucc 0) = Ideal.span {4} := h
  have h1 : c.step (Fin.succ 0) = ⊤ := c.step_last
  rw [h0, h1] at hc
  have h42 : (Ideal.span {4} : Ideal ℤ) < Ideal.span {2} := by
    refine lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.2 ⟨2, by norm_num⟩) ?_
    intro heq
    have h2 : (2 : ℤ) ∈ (Ideal.span {4} : Ideal ℤ) := heq ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_span_singleton] at h2
    omega
  have h2t : (Ideal.span {2} : Ideal ℤ) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro heq
    have h1' : (1 : ℤ) ∈ (Ideal.span {2} : Ideal ℤ) := heq ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1'
    omega
  exact hc.2 h42 h2t

/-- Over a field `k` (the curve reduced to a point, `M = k`), `0 ⊂ k` is a flag of length one and
its support is the point `(0)` of `Spec k`. Catches the support `M_j.colon M_{j-1}` (always `⊤`)
and `p` remembering `M_i` in place of `M_0`.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem field_length_one (k : Type*) [Field k] :
    ∃ c : FilteredModification k k 1, c.toModification = ⊥ ∧ c.support 0 = ⊥ := by
  refine ⟨⟨![⊥, ⊤], rfl, fun j => ?_⟩, rfl, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact bot_covBy_top
  · show (⊥ : Submodule k k).colon ((⊤ : Submodule k k) : Set k) = ⊥
    ext r
    rw [Submodule.mem_colon, Submodule.mem_bot]
    constructor
    · intro h; simpa using h 1 Submodule.mem_top
    · rintro rfl s -; simp

/-- Over `ℤ`, `2ℤ ⊂ ℤ` is a flag of length one supported at the point `(2)` of `Spec ℤ`.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem int_two_length_one :
    ∃ c : FilteredModification ℤ ℤ 1,
      c.toModification = Ideal.span {2} ∧ c.support 0 = Ideal.span {2} := by
  have hmax : (Ideal.span {2} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  refine ⟨⟨![Ideal.span {2}, ⊤], rfl, fun j => ?_⟩, rfl, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact covBy_top_iff.2 (Ideal.isMaximal_def.1 hmax)
  · show (Ideal.span {2} : Ideal ℤ).colon ((⊤ : Submodule ℤ ℤ) : Set ℤ) = Ideal.span {2}
    ext r
    rw [Submodule.mem_colon]
    constructor
    · intro h; simpa using h 1 Submodule.mem_top
    · intro hr s _
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ s hr

/-- `4ℤ ⋖ 2ℤ`: the quotient `2ℤ/4ℤ ≅ 𝔽₂` is simple. -/
private lemma int_four_covBy_two : (Ideal.span {4} : Ideal ℤ) ⋖ Ideal.span {2} := by
  refine ⟨lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.2 ⟨2, by norm_num⟩) ?_,
    fun I h4 h2 => ?_⟩
  · intro heq
    have h2 : (2 : ℤ) ∈ (Ideal.span {4} : Ideal ℤ) := heq ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_span_singleton] at h2
    omega
  · obtain ⟨x, hxI, hx4⟩ := SetLike.exists_of_lt h4
    have hx2 : x ∈ (Ideal.span {2} : Ideal ℤ) := h2.le hxI
    rw [Ideal.mem_span_singleton] at hx2 hx4
    obtain ⟨a, rfl⟩ := hx2
    have hsub : Ideal.span {2} ≤ I := by
      rw [Ideal.span_singleton_le_iff_mem]
      have h4a : (4 * (a / 2) : ℤ) ∈ I :=
        h4.le (Ideal.mem_span_singleton.2 ⟨a / 2, rfl⟩)
      have : (2 : ℤ) = 2 * a - 4 * (a / 2) := by
        have : ¬ (2 : ℤ) ∣ a := fun ⟨b, hb⟩ => hx4 ⟨b, by rw [hb]; ring⟩
        omega
      rw [this]
      exact I.sub_mem hxI h4a
    exact (lt_irrefl _ (h2.trans_le hsub))

/-- The filtered modification `4ℤ ⊂ 2ℤ ⊂ ℤ` of length two of the trivial line bundle on
`Spec ℤ`, both points of `s̃upp` at `(2)`: a point of `Mod~^{-2}_1` over the modification
`4ℤ ⊂ ℤ` (quotient `ℤ/4`, of length two).
See more: Frenkel–Gaitsgory–Vilonen, proof of Proposition 1.5, p. 5.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
def intFourTwoFlag : FilteredModification ℤ ℤ 2 where
  step := ![Ideal.span {4}, Ideal.span {2}, ⊤]
  step_last := rfl
  covBy j := by
    fin_cases j
    · exact int_four_covBy_two
    · exact covBy_top_iff.2 (Ideal.isMaximal_def.1
        (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible))

end Submodule.FilteredModification

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism

open Limits

variable {C : Type*} [Category C] [HasTerminal C] {D : C → Type*} [∀ X, Category (D X)]
  [∀ X, Preadditive (D X)] [∀ X, Limits.HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (P : PerverseFourFunctorFormalism C D)

/-- For the identity resolution (`p = 𝟙`) and `i = 0`, `Spr` is the constant sheaf `a_X^*Λpt`
(`a_X : X ⟶ pt`). Catches a coefficient other than the constant sheaf (e.g. `a_X^!Λpt`).
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem springerSheaf_id_zero (X : C) (Λpt : D (⊤_ C)) (n : ℕ) :
    Nonempty (P.springerSheaf (𝟙 X) Λpt 0 n ≅ (P.pullback (terminal.from X)).obj Λpt) :=
  ⟨(shiftFunctorZero' (D X) _ (by simp)).app _ ≪≫ (P.pushforwardProperId X).app _⟩

/-- For the identity resolution `Spr ≅ (a_X^*Λpt)[i(n−1)]`, the constant sheaf shifted by
`+i(n−1)` (cohomological degree `−i(n−1)`), as for a constant sheaf placed in perverse degree on
a space of dimension `i(n−1)`. Catches the opposite sign of the shift.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem springerSheaf_id (X : C) (Λpt : D (⊤_ C)) (i n : ℕ) :
    Nonempty (P.springerSheaf (𝟙 X) Λpt i n ≅
      ((P.pullback (terminal.from X)).obj Λpt)⟦(i : ℤ) * ((n : ℤ) - 1)⟧) :=
  ⟨(shiftFunctor (D X) _).mapIso ((P.pushforwardProperId X).app _)⟩

/-- For line bundles (`n = 1`) there is no shift: `Spr ≅ p_!(a_Y^*Λpt)`, the proper pushforward
of the constant sheaf. Catches the shift `i·n` in place of `i(n−1)` and `p_*` in place of `p_!`.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
theorem springerSheaf_rank_one {Y X : C} (p : Y ⟶ X) (Λpt : D (⊤_ C)) (i : ℕ) :
    Nonempty (P.springerSheaf p Λpt i 1 ≅
      (P.pushforwardProper p).obj ((P.pullback (terminal.from Y)).obj Λpt)) :=
  ⟨(shiftFunctorZero' (D X) _ (by simp)).app _⟩

end CategoryTheory.Triangulated.PerverseFourFunctorFormalism

