/-
Objects of Temperley–Lieb type in a fusion category, read off its fusion rules.
-/
import Canon.FusionRules.SmallRank
import Canon.Lemmas.BraidRep.PathBasis
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# Objects of Temperley–Lieb type

A simple object `V` of a monoidal category is of Temperley–Lieb type at `r`, with the family
`W 1, …, W (r - 1)` of simple objects, when `W 1` is the unit object, `W 2` is `V` and
`V ⊗ W z` is the sum of `W (z - 1)` and `W (z + 1)` (only one of the two at the ends `z = 1` and
`z = r - 1` of the line). The members of the family of the same parity are pairwise
non-isomorphic; members of different parity may be isomorphic (the family may be folded,
`W z ≅ W (r - z)` for odd `r`).

* `BraidRep.SmallRank.IsTLType r V W`: the property.
* `IsTLType.hom_eq_zero`, `end_eq`, `id_ne_zero`, `nonempty_fusionData`: the input of the path
  basis of `Canon.Lemmas.BraidRep.PathBasis`.
* `IsTLType.nonempty_exactPairing`: `V` is its own dual.
* `IsTLRow N r w`, `isTLType_of_realisesFusionRules`: the property read off fusion rules, and
  `isTLType_fibonacci`, `isTLType_a15Half`, `isTLType_a17Half`, `isTLType_a13`,
  `isTLType_a13_two`, `isTLType_fibFib_one`, `isTLType_fibFib_two`: the objects of
  Temperley–Lieb type of the categories with the fusion rules of
  `Canon.FusionRules.SmallRank`.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u t

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The object `V` is of Temperley–Lieb type at `r` with the family `W 1, …, W (r - 1)`: these
are simple objects, `W 1` is the unit object and `W 2` is `V`, two members whose indices have
the same parity are isomorphic only when the indices agree, and `V ⊗ W z` is the direct sum of
`W (z - 1)` and `W (z + 1)`, with only `W 2` for `z = 1` and only `W (r - 2)` for `z = r - 1`
(inclusions and projections, those of a missing summand being zero). -/
structure IsTLType (r : ℕ) (V : C) (W : ℕ → C) : Prop where
  simple : ∀ l, 0 < l → l < r → Simple (W l)
  unit : Nonempty (W 1 ≅ 𝟙_ C)
  gen : Nonempty (W 2 ≅ V)
  eq_of_iso : ∀ l l', 0 < l → l < r → 0 < l' → l' < r → l % 2 = l' % 2 →
    Nonempty (W l ≅ W l') → l = l'
  fusion : ∀ z, 0 < z → z < r →
    ∃ (incD : W (z - 1) ⟶ V ⊗ W z) (prjD : V ⊗ W z ⟶ W (z - 1))
      (incU : W (z + 1) ⟶ V ⊗ W z) (prjU : V ⊗ W z ⟶ W (z + 1)),
      (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧
        prjD ≫ incD + prjU ≫ incU = 𝟙 _ ∧ (z = 1 → incD = 0) ∧ (z + 1 = r → incU = 0)

namespace IsTLType

variable {r : ℕ} {V : C} {W : ℕ → C}

/-- The generating object of a family of Temperley–Lieb type is simple. -/
theorem simple_gen (h : IsTLType r V W) (hr : 3 ≤ r) : Simple V := by
  obtain ⟨e⟩ := h.gen
  have := h.simple 2 (by omega) (by omega)
  exact Simple.of_iso e.symm

/-- The identity of a member of the family is not zero. -/
theorem id_ne_zero (h : IsTLType r V W) {l : ℕ} (h0 : 0 < l) (hl : l < r) : 𝟙 (W l) ≠ 0 :=
  have := h.simple l h0 hl
  id_nonzero (W l)

/-- There are no nonzero morphisms between two different members of the family whose indices
have the same parity. -/
theorem hom_eq_zero [HasKernels C] (h : IsTLType r V W) {l l' : ℕ} (h0 : 0 < l) (hl : l < r)
    (h0' : 0 < l') (hl' : l' < r) (hpar : l % 2 = l' % 2) (hne : l ≠ l') (f : W l ⟶ W l') :
    f = 0 := by
  have := h.simple l h0 hl
  have := h.simple l' h0' hl'
  by_contra hf
  have := isIso_of_hom_simple hf
  exact hne (h.eq_of_iso l l' h0 hl h0' hl' hpar ⟨asIso f⟩)

/-- The endomorphisms of a member of the family are scalars. -/
theorem end_eq (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsLocallyFinite k C]
    (h : IsTLType r V W) {l : ℕ} (h0 : 0 < l) (hl : l < r) (f : W l ⟶ W l) :
    ∃ c : k, f = c • 𝟙 (W l) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.finite_hom (k := k) (W l) (W l)
  have := h.simple l h0 hl
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

/-- Fusion data of Temperley–Lieb type for the family. -/
theorem nonempty_fusionData (h : IsTLType r V W) : Nonempty (PathBasis.FusionData r W V) :=
  PathBasis.nonempty_fusionData h.fusion

/-- The generating object of a family of Temperley–Lieb type in a multitensor category is its
own dual: the unit object is a summand of `V ⊗ V`. -/
theorem nonempty_exactPairing (k : Type w) [Field k] [Linear k C] [hC : IsMultitensor k C]
    (h : IsTLType r V W) (hr : 3 ≤ r) : Nonempty (ExactPairing V V) := by
  have := IsLocallyFinite.hasKernels k C
  have := hC.monoidalPreadditiveB
  have hV := h.simple_gen hr
  obtain ⟨e⟩ := h.gen
  obtain ⟨u⟩ := h.unit
  obtain ⟨V', ⟨p⟩⟩ := IsMultitensor.exists_rightDual k V
  have hV' : Simple V' := IsMultitensor.simple_of_exactPairing k V V'
  obtain ⟨incD, prjD, -, -, hD, -, -, -, -⟩ := h.fusion 2 (by omega) (by omega)
  have hne : incD ≠ 0 := fun h0 =>
    h.id_ne_zero (l := 1) (by omega) (by omega) (by rw [← hD (by omega), h0, zero_comp])
  -- the morphism `V' ⟶ V` corresponding to the inclusion of the unit into `V ⊗ V`
  let g : V' ⊗ W 1 ⟶ W 2 := (tensorLeftHomEquiv (W 1) V V' (W 2)).symm incD
  have hg : g ≠ 0 := by
    intro h0
    apply hne
    have h1 : incD = tensorLeftHomEquiv (W 1) V V' (W 2) g :=
      ((tensorLeftHomEquiv (W 1) V V' (W 2)).apply_symm_apply incD).symm
    rw [h1, h0]
    simp [tensorLeftHomEquiv]
  let g' : V' ⟶ V := (ρ_ V').inv ≫ V' ◁ u.inv ≫ g ≫ e.hom
  have hg' : g' ≠ 0 := by
    intro h0
    apply hg
    have h1 : g = V' ◁ u.hom ≫ (ρ_ V').hom ≫ g' ≫ e.inv := by
      simp only [g', Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, u.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [h1, h0]
    simp
  have := isIso_of_hom_simple hg'
  exact ⟨exactPairingCongrRight (asIso g').symm⟩

end IsTLType

section Rules

variable {ι : Type t} [Zero ι] [DecidableEq ι]

/-- The labels `w 1, …, w (r - 1)` form a line of Temperley–Lieb type in the fusion rules `N`:
`w 1` is the trivial label, labels at two different places of the same parity are different, and
the product of `w 2` with `w z` is `w (z - 1) + w (z + 1)`, where only the places `1, …, r - 1`
count. -/
structure IsTLRow (N : ι → ι → ι → ℕ) (r : ℕ) (w : ℕ → ι) : Prop where
  one : w 1 = 0
  inj : ∀ l < r, ∀ l' < r, 0 < l → 0 < l' → l % 2 = l' % 2 → w l = w l' → l = l'
  fusion : ∀ z < r, 0 < z → ∀ j, N (w 2) (w z) j =
    (if 1 < z ∧ w (z - 1) = j then 1 else 0) + (if z + 1 < r ∧ w (z + 1) = j then 1 else 0)

omit [Preadditive C] [MonoidalCategory C] [Zero ι] [DecidableEq ι] in
/-- A summand of a direct sum of labelled objects, with its label renamed. -/
private theorem exists_inc_prj {L : ι → C} [HasZeroMorphisms C] {n : ℕ} {c : Fin n → ι}
    (b : Bicone fun a => L (c a)) (a : Fin n) {j : ι} (hj : c a = j) :
    ∃ (i : L j ⟶ b.pt) (p : b.pt ⟶ L j), i ≫ p = 𝟙 _ ∧ p ≫ i = b.π a ≫ b.ι a := by
  subst hj
  exact ⟨b.ι a, b.π a, by simp, rfl⟩

/-- **Objects of Temperley–Lieb type from fusion rules.** If the labelled objects `L` of a
semisimple locally finite category over an algebraically closed field realise the fusion rules
`N`, and the labels `w 1, …, w (r - 1)` form a line of Temperley–Lieb type in `N`, then the
object `L (w 2)` is of Temperley–Lieb type at `r` with the family `L (w 1), …, L (w (r - 1))`. -/
theorem isTLType_of_realisesFusionRules {k : Type w} [Field k] [IsAlgClosed k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {N : ι → ι → ι → ℕ} {L : ι → C}
    (h : RealisesFusionRules k N L) {r : ℕ} {w : ℕ → ι} (hw : IsTLRow N r w) :
    IsTLType r (L (w 2)) fun z => L (w z) := by
  refine ⟨fun l _ _ => h.simple _, ?_, ⟨Iso.refl _⟩, ?_, ?_⟩
  · rw [hw.one]
    exact h.unit_iso
  · rintro l l' h0 hl h0' hl' hpar ⟨e⟩
    exact hw.inj l hl l' hl' h0 h0' hpar (h.eq_of_iso e)
  · intro z hz0 hzr
    obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hc⟩ := h.exists_bicone (w 2) (w z)
    have hN := hw.fusion z hzr hz0
    have hne : 1 < z → z + 1 < r → w (z - 1) ≠ w (z + 1) := fun h1 h2 heq => by
      have := hw.inj (z - 1) (by omega) (z + 1) h2 (by omega) (by omega) (by omega) heq
      omega
    -- the summand below `z`
    have keyD : ∃ (incD : L (w (z - 1)) ⟶ b.pt) (prjD : b.pt ⟶ L (w (z - 1))),
        (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z = 1 → incD = 0) ∧
          prjD ≫ incD = ∑ a, if 1 < z ∧ c a = w (z - 1) then b.π a ≫ b.ι a else 0 := by
      by_cases hz1 : 1 < z
      · have hcard : Nat.card {a // c a = w (z - 1)} = 1 := by
          rw [hc, hN, if_pos ⟨hz1, rfl⟩, if_neg, add_zero]
          rintro ⟨h2, heq⟩
          exact hne hz1 h2 heq.symm
        obtain ⟨hsub, ⟨a, ha⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
        obtain ⟨i, p, hip, hpi⟩ := exists_inc_prj b a ha
        refine ⟨i, p, fun _ => hip, fun h1 => by omega, ?_⟩
        rw [hpi, Finset.sum_eq_single a]
        · rw [if_pos ⟨hz1, ha⟩]
        · intro a' _ hne'
          rw [if_neg]
          rintro ⟨-, ha'⟩
          exact hne' (congrArg Subtype.val (hsub.elim ⟨a', ha'⟩ ⟨a, ha⟩))
        · intro hmem
          exact absurd (Finset.mem_univ a) hmem
      · refine ⟨0, 0, fun h1 => absurd h1 hz1, fun _ => rfl, ?_⟩
        rw [comp_zero]
        exact (Finset.sum_eq_zero fun a _ => if_neg fun h1 => hz1 h1.1).symm
    -- the summand above `z`
    have keyU : ∃ (incU : L (w (z + 1)) ⟶ b.pt) (prjU : b.pt ⟶ L (w (z + 1))),
        (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧ (z + 1 = r → incU = 0) ∧
          prjU ≫ incU = ∑ a, if z + 1 < r ∧ c a = w (z + 1) then b.π a ≫ b.ι a else 0 := by
      by_cases hz1 : z + 1 < r
      · have hcard : Nat.card {a // c a = w (z + 1)} = 1 := by
          rw [hc, hN, if_pos (⟨hz1, rfl⟩ : z + 1 < r ∧ w (z + 1) = w (z + 1)), if_neg, zero_add]
          rintro ⟨h2, heq⟩
          exact hne h2 hz1 heq
        obtain ⟨hsub, ⟨a, ha⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
        obtain ⟨i, p, hip, hpi⟩ := exists_inc_prj b a ha
        refine ⟨i, p, fun _ => hip, fun h1 => by omega, ?_⟩
        rw [hpi, Finset.sum_eq_single a]
        · rw [if_pos ⟨hz1, ha⟩]
        · intro a' _ hne'
          rw [if_neg]
          rintro ⟨-, ha'⟩
          exact hne' (congrArg Subtype.val (hsub.elim ⟨a', ha'⟩ ⟨a, ha⟩))
        · intro hmem
          exact absurd (Finset.mem_univ a) hmem
      · refine ⟨0, 0, fun h1 => absurd h1 hz1, fun _ => rfl, ?_⟩
        rw [comp_zero]
        exact (Finset.sum_eq_zero fun a _ => if_neg fun h1 => hz1 h1.1).symm
    obtain ⟨incD, prjD, hD, hD0, hDsum⟩ := keyD
    obtain ⟨incU, prjU, hU, hU0, hUsum⟩ := keyU
    have htot : prjD ≫ incD + prjU ≫ incU = 𝟙 b.pt := by
      rw [hDsum, hUsum, ← Finset.sum_add_distrib, ← IsBilimit.total hb]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpos : N (w 2) (w z) (c a) ≠ 0 := by
        rw [← hc]
        have : Nonempty {a' // c a' = c a} := ⟨⟨a, rfl⟩⟩
        exact Nat.card_pos.ne'
      rw [hN] at hpos
      by_cases hDa : 1 < z ∧ c a = w (z - 1)
      · have hUa : ¬ (z + 1 < r ∧ c a = w (z + 1)) := fun ⟨h2, heq⟩ =>
          hne hDa.1 h2 (hDa.2.symm.trans heq)
        rw [if_pos hDa, if_neg hUa, add_zero]
      · have hUa : z + 1 < r ∧ c a = w (z + 1) := by
          by_contra hUa
          apply hpos
          rw [if_neg fun h => hDa ⟨h.1, h.2.symm⟩, if_neg fun h => hUa ⟨h.1, h.2.symm⟩]
        rw [if_neg hDa, if_pos hUa, zero_add]
    refine ⟨incD ≫ e.inv, e.hom ≫ prjD, incU ≫ e.inv, e.hom ≫ prjU, fun h1 => ?_, fun h1 => ?_,
      ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [Category.assoc, e.inv_hom_id_assoc, hD h1]
    · rw [Category.assoc, e.inv_hom_id_assoc, hU h1]
    · calc (e.hom ≫ prjD) ≫ incD ≫ e.inv + (e.hom ≫ prjU) ≫ incU ≫ e.inv
          = e.hom ≫ (prjD ≫ incD + prjU ≫ incU) ≫ e.inv := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        _ = 𝟙 _ := by rw [htot, Category.id_comp, e.hom_inv_id]
    · rw [hD0 h1, zero_comp]
    · rw [hU0 h1, zero_comp]

end Rules

section SmallRank

/-- The line `1, τ, τ, 1` of the Fibonacci rules. -/
def fibonacciRow : ℕ → Fin 2 := fun z => [0, 0, 1, 1, 0].getD z 0

/-- The line `1, α, β, β, α, 1` of the rules of `(A₁, 5)_{1/2}`. -/
def a15HalfRow : ℕ → Fin 3 := fun z => [0, 0, 1, 2, 2, 1, 0].getD z 0

/-- The line `1, α, ω, ρ, ρ, ω, α, 1` of the rules of `(A₁, 7)_{1/2}`. -/
def a17HalfRow : ℕ → Fin 4 := fun z => [0, 0, 1, 2, 3, 3, 2, 1, 0].getD z 0

/-- The line `1, φ, τ, s` of the rules of `(A₁, 3)`. -/
def a13Row : ℕ → Fin 4 := fun z => [0, 0, 1, 2, 3].getD z 0

/-- The line `1, τ, τ, 1` of the rules of `(A₁, 3)`. -/
def a13RowTwo : ℕ → Fin 4 := fun z => [0, 0, 2, 2, 0].getD z 0

/-- The line `1, X, X, 1` of the rules of `Fib × Fib`. -/
def fibFibRowOne : ℕ → Fin 4 := fun z => [0, 0, 1, 1, 0].getD z 0

/-- The line `1, Y, Y, 1` of the rules of `Fib × Fib`. -/
def fibFibRowTwo : ℕ → Fin 4 := fun z => [0, 0, 2, 2, 0].getD z 0

/-- The row `fibonacciRow` is a line of Temperley–Lieb type with `r = 5` in the fusion rules
`FusionRules.fibonacci`. -/
theorem isTLRow_fibonacci : IsTLRow FusionRules.fibonacci 5 fibonacciRow :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `a15HalfRow` is a line of Temperley–Lieb type with `r = 7` in the fusion rules
`FusionRules.a15Half`. -/
theorem isTLRow_a15Half : IsTLRow FusionRules.a15Half 7 a15HalfRow :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `a17HalfRow` is a line of Temperley–Lieb type with `r = 9` in the fusion rules
`FusionRules.a17Half`. -/
theorem isTLRow_a17Half : IsTLRow FusionRules.a17Half 9 a17HalfRow :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `a13Row` is a line of Temperley–Lieb type with `r = 5` in the fusion rules
`FusionRules.a13`. -/
theorem isTLRow_a13 : IsTLRow FusionRules.a13 5 a13Row :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `a13RowTwo` is a line of Temperley–Lieb type with `r = 5` in the fusion rules
`FusionRules.a13`. -/
theorem isTLRow_a13_two : IsTLRow FusionRules.a13 5 a13RowTwo :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `fibFibRowOne` is a line of Temperley–Lieb type with `r = 5` in the fusion rules
`FusionRules.fibFib`. -/
theorem isTLRow_fibFib_one : IsTLRow FusionRules.fibFib 5 fibFibRowOne :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

/-- The row `fibFibRowTwo` is a line of Temperley–Lieb type with `r = 5` in the fusion rules
`FusionRules.fibFib`. -/
theorem isTLRow_fibFib_two : IsTLRow FusionRules.fibFib 5 fibFibRowTwo :=
  ⟨by decide, fun l hl l' hl' => by interval_cases l <;> interval_cases l' <;> decide, by decide⟩

variable [Linear ℂ C] [IsFusion ℂ C]

/-- In a fusion category with the Fibonacci rules, `τ` is of Temperley–Lieb type at `5` with
the family `1, τ, τ, 1`. -/
theorem isTLType_fibonacci {L : Fin 2 → C} (h : HasFusionRules ℂ FusionRules.fibonacci L) :
    IsTLType 5 (L 1) fun z => L (fibonacciRow z) :=
  isTLType_of_realisesFusionRules h isTLRow_fibonacci

/-- In a fusion category with the rules of `(A₁, 5)_{1/2}`, `α` is of Temperley–Lieb type at `7`
with the family `1, α, β, β, α, 1`. -/
theorem isTLType_a15Half {L : Fin 3 → C} (h : HasFusionRules ℂ FusionRules.a15Half L) :
    IsTLType 7 (L 1) fun z => L (a15HalfRow z) :=
  isTLType_of_realisesFusionRules h isTLRow_a15Half

/-- In a fusion category with the rules of `(A₁, 7)_{1/2}`, `α` is of Temperley–Lieb type at `9`
with the family `1, α, ω, ρ, ρ, ω, α, 1`. -/
theorem isTLType_a17Half {L : Fin 4 → C} (h : HasFusionRules ℂ FusionRules.a17Half L) :
    IsTLType 9 (L 1) fun z => L (a17HalfRow z) :=
  isTLType_of_realisesFusionRules h isTLRow_a17Half

/-- In a fusion category with the rules of `(A₁, 3)`, the object `φ` of spin `1/2` is of
Temperley–Lieb type at `5` with the family `1, φ, τ, s`. -/
theorem isTLType_a13 {L : Fin 4 → C} (h : HasFusionRules ℂ FusionRules.a13 L) :
    IsTLType 5 (L 1) fun z => L (a13Row z) :=
  isTLType_of_realisesFusionRules h isTLRow_a13

/-- In a fusion category with the rules of `(A₁, 3)`, the object `τ` of spin `1` is of
Temperley–Lieb type at `5` with the family `1, τ, τ, 1`. -/
theorem isTLType_a13_two {L : Fin 4 → C} (h : HasFusionRules ℂ FusionRules.a13 L) :
    IsTLType 5 (L 2) fun z => L (a13RowTwo z) :=
  isTLType_of_realisesFusionRules h isTLRow_a13_two

/-- In a fusion category with the rules of `Fib × Fib`, the object `X = τ × 1` is of
Temperley–Lieb type at `5` with the family `1, X, X, 1`. -/
theorem isTLType_fibFib_one {L : Fin 4 → C} (h : HasFusionRules ℂ FusionRules.fibFib L) :
    IsTLType 5 (L 1) fun z => L (fibFibRowOne z) :=
  isTLType_of_realisesFusionRules h isTLRow_fibFib_one

/-- In a fusion category with the rules of `Fib × Fib`, the object `Y = 1 × τ` is of
Temperley–Lieb type at `5` with the family `1, Y, Y, 1`. -/
theorem isTLType_fibFib_two {L : Fin 4 → C} (h : HasFusionRules ℂ FusionRules.fibFib L) :
    IsTLType 5 (L 2) fun z => L (fibFibRowTwo z) :=
  isTLType_of_realisesFusionRules h isTLRow_fibFib_two

end SmallRank

end BraidRep.SmallRank
