/-
The surgery sum of U(N) as a sum over the simple objects of a modular category.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Colours
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Period
import Canon.Lemmas.FrobeniusSchur.LoopConj
import Canon.TensorCat.GaussSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The surgery sum of `U(N)` in its modular category

Let the simple objects of a modular category be the colours of `U(N)` at level `k`, with the twists
`unitaryTwist`, the dimensions `unitaryDimension` and the complex conjugate of the S-matrix
`unitarySMatrix`.  A sum over colourings of a forest does not see the conjugation: a forest has a
colouring of its vertices by two colours, and the conjugate entries of the S-matrix are those at the
dual of one of the two objects.  So the surgery sum of `U(N)` is the value of the plumbing link in
this category.

## Main results

* `TensorCat.IsPremodular.sum_prod_conj_sMatrix`: conjugating the S-matrix on a forest.
* `ChernSimons.sum_eq_unitaryKirbySum`: the surgery sum as a sum over the simple objects.
* `ChernSimons.gaussSum_eq_unitaryKirbySum`: the values of the unknots are the Gauss sums.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open scoped ComplexConjugate

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

namespace TensorCat

open Classical in
/-- **Conjugating the S-matrix on a forest.**  A sum over colourings of a forest by simple objects,
with weights that are the same on dual objects, is the sum with the conjugate entries. -/
theorem IsPremodular.sum_prod_conj_sMatrix [IsFusion ℂ C] [Fintype (SimpleClass C)]
    (h : IsPremodular ℂ θ) {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsAcyclic)
    (a : Fin m → SimpleClass C → ℂ) (ha : ∀ i s, a i (SimpleClass.dual ℂ s) = a i s) :
    ∑ f : Fin m → SimpleClass C, (∏ i, a i (f i)) *
        ∏ p ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ T.Adj p.1 p.2,
          conj (sMatrix ℂ θ (f p.1) (f p.2)) =
      ∑ f : Fin m → SimpleClass C, (∏ i, a i (f i)) *
        ∏ p ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ T.Adj p.1 p.2,
          sMatrix ℂ θ (f p.1) (f p.2) := by
  let κ := hT.coloringTwo
  let D : Equiv.Perm (SimpleClass C) := (SimpleClass.dual_involutive ℂ).toPerm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => if κ i = 0 then D else Equiv.refl _) _ _
    fun f => ?_
  change Fin m → SimpleClass C at f
  have hf : ∀ i, (if κ i = 0 then D else Equiv.refl _) (f i) =
      if κ i = 0 then SimpleClass.dual ℂ (f i) else f i := fun i => by split_ifs <;> rfl
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, hf]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · split_ifs
    exacts [(ha i _).symm, rfl]
  · have hκ : κ p.1 ≠ κ p.2 := κ.valid (Finset.mem_filter.1 hp).2.2
    by_cases hi : κ p.1 = 0
    · rw [if_pos hi, if_neg (hi ▸ hκ.symm), sMatrix_symm, h.conj_sMatrix, sMatrix_symm]
    · rw [if_neg hi, if_pos (by omega), h.conj_sMatrix]

end TensorCat

namespace ChernSimons

open FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- For even `k` the fermion is a colour of degree `0`. -/
theorem fermion_mem_unitaryColours_zero (hN : 0 < N) (hk : Even k) :
    fermion N k ∈ unitaryColours N k 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hsum : ∑ i, weylVector (n + 1) i = 0 := by
    have h : ∑ i, weylVector (n + 1) i = ∑ i, -weylVector (n + 1) i := by
      rw [← Equiv.sum_comp Fin.revPerm]
      exact Finset.sum_congr rfl fun i _ => weylVector_rev _ i
    rw [Finset.sum_neg_distrib] at h
    linarith
  have hw : weylVector (n + 1) ∈ weights (n + 1) k 0 := by
    refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ⟨0, by simp⟩⟩
    · have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      simp only [weylVector]
      linarith
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      simp only [weylVector]
      push_cast at h1 ⊢
      linarith
  have hf : fermion (n + 1) k = flow n ((k + (n + 1) : ℕ) : ℝ) (weylVector (n + 1)) := by
    rw [fermion_eq, flow_apply]
  have hl : ((k + (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hfw : fermion (n + 1) k ∈ weights (n + 1) k 0 := hf ▸ flow_mem_iff.2 hw
  exact ⟨hfw.1, hfw.2.1, hfw.2.2, Or.inr ⟨hk, by
    rw [hf, sum_flow, hsum, zero_add, div_self hl, Int.floor_one]⟩⟩

/-- For odd `k` every colour has every degree. -/
theorem unitaryColours_eq_iUnion (hk : Odd k) (s : ℤ) :
    unitaryColours N k s = ⋃ t, unitaryColours N k t := by
  refine (Set.subset_iUnion _ s).antisymm (Set.iUnion_subset fun t => (unitaryColours_congr ?_).le)
  have hev : Even ((k : ℤ) + 1) := ((Int.odd_coe_nat k).2 hk).add_one
  exact (Int.emod_eq_zero_of_dvd ((even_iff_two_dvd.1 hev).mul_right t)).trans
    (Int.emod_eq_zero_of_dvd ((even_iff_two_dvd.1 hev).mul_right s)).symm

/-- At even level a colour has one degree modulo `2`. -/
theorem even_sub_of_mem_unitaryColours (hN : 0 < N) (hk : Even k) {a : Fin N → ℝ} {s t : ℤ}
    (hs : a ∈ unitaryColours N k s) (ht : a ∈ unitaryColours N k t) : Even (s - t) := by
  obtain ⟨x, hx⟩ := hs.2.2.1 ⟨0, hN⟩
  obtain ⟨y, hy⟩ := ht.2.2.1 ⟨0, hN⟩
  rw [hx] at hy
  have h : ((k : ℤ) + 1) * (s - t) = 2 * (y - x) := by
    have : (((k : ℤ) + 1) * (s - t) : ℝ) = 2 * (y - x) := by
      push_cast at hy ⊢
      linarith
    exact_mod_cast this
  exact (Int.even_mul.1 (h ▸ even_two_mul _)).resolve_left
    (Int.not_even_iff_odd.2 ((Int.even_coe_nat k).2 hk).add_one)

section Category

variable {e : SimpleClass C ≃ ⋃ t, unitaryColours N k t}
  (hdim : ∀ c, ribbonScalarDim ℂ θ c.out = unitaryDimension N k (e c).1)
  (hS : ∀ c d, sMatrix ℂ θ c d = conj (unitarySMatrix N k (e c).1 (e d).1 /
    unitarySMatrix N k (weylVector N) (weylVector N)))

include hdim hS

/-- **Dual objects have the same degree**, as the degree is the braiding with the fermion. -/
theorem neg_one_zpow_eq_of_dual [IsFusion ℂ C] (h : IsPremodular ℂ θ) (hN : 0 < N) (hk : Even k)
    {c : SimpleClass C} {s t : ℤ} (hs : (e c).1 ∈ unitaryColours N k s)
    (ht : (e (SimpleClass.dual ℂ c)).1 ∈ unitaryColours N k t) : (-1 : ℤˣ) ^ s = (-1) ^ t := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  let f : SimpleClass C :=
    e.symm ⟨fermion N k, Set.mem_iUnion.2 ⟨0, fermion_mem_unitaryColours_zero hN hk⟩⟩
  have hef : (e f).1 = fermion N k := congrArg Subtype.val (e.apply_symm_apply _)
  have hrow : ∀ {d : SimpleClass C} {r : ℤ}, (e d).1 ∈ unitaryColours N k r →
      conj (sMatrix ℂ θ f d) = (-1) ^ r * ribbonScalarDim ℂ θ d.out := fun {d r} hr => by
    have hodd : (-1 : ℂ) ^ (((k : ℤ) + 1) * r) = (-1) ^ r := by
      rw [add_mul, one_mul, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
        (((Int.even_coe_nat k).2 hk).mul_right r).neg_one_zpow, one_mul]
    rw [hS, Complex.conj_conj, hef, unitarySMatrix_fermion hN hr.2.2.1, hodd, mul_div_assoc, hdim,
      unitaryDimension]
  have h1 : (-1 : ℂ) ^ s * ribbonScalarDim ℂ θ c.out = (-1) ^ t * ribbonScalarDim ℂ θ c.out := by
    rw [← h.2.ribbonScalarDim_dual_out ℂ c, ← hrow ht, ← h.conj_sMatrix, hrow hs, map_mul,
      h.conj_ribbonScalarDim, h.2.ribbonScalarDim_dual_out ℂ c, map_zpow₀, map_neg, map_one]
  have h2 := mul_right_cancel₀ (ribbonScalarDim_ne_zero ℂ θ c.out) h1
  refine Units.map_injective (f := (Int.castRingHom ℂ : ℤ →* ℂ)) Int.cast_injective (Units.ext ?_)
  simpa [Units.val_zpow_eq_zpow_val] using h2

/-- A colour and its dual have the same degrees. -/
theorem dual_mem_unitaryColours_iff [IsFusion ℂ C] (h : IsPremodular ℂ θ) (hN : 0 < N)
    {c : SimpleClass C} {s : ℤ} :
    (e (SimpleClass.dual ℂ c)).1 ∈ unitaryColours N k s ↔ (e c).1 ∈ unitaryColours N k s := by
  rcases Nat.even_or_odd k with hk | hk
  · have key : ∀ c, (e c).1 ∈ unitaryColours N k s →
        (e (SimpleClass.dual ℂ c)).1 ∈ unitaryColours N k s := fun c hc => by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (e (SimpleClass.dual ℂ c)).2
      have hst : Even (s - t) :=
        (Int.negOnePow_eq_iff _ _).1 (neg_one_zpow_eq_of_dual hdim hS h hN hk hc ht)
      exact unitaryColours_congr
        ((Int.modEq_iff_dvd.2 (even_iff_two_dvd.1 hst)).mul_left _) ▸ ht
    exact ⟨fun hc => SimpleClass.dual_involutive ℂ c ▸ key _ hc, key c⟩
  · rw [unitaryColours_eq_iUnion hk]
    exact iff_of_true (e _).2 (e _).2

open Classical in
/-- **The surgery sum of `U(N)` in its modular category**: the sum over the colourings of the
vertices by simple objects of given degrees of the dimensions times the value of the coloured
plumbing link. -/
theorem sum_eq_unitaryKirbySum [IsFusion ℂ C] [Fintype (SimpleClass C)] (h : IsPremodular ℂ θ)
    (htwist : ∀ c, twistScalar ℂ θ c.out = unitaryTwist N k (e c).1) {m : ℕ}
    {Γ : Plumbing.Graph m} (hΓ : Γ.graph.IsAcyclic) {G : Type*} {deg : SimpleClass C → G}
    {d : Fin m → G} (hdual : ∀ i c, deg (SimpleClass.dual ℂ c) = d i ↔ deg c = d i)
    {T : Fin m → Set (Fin N → ℝ)} (hT : ∀ i, T i ⊆ ⋃ t, unitaryColours N k t)
    (hdeg : ∀ i c, deg c = d i ↔ (e c).1 ∈ T i) :
    ∑ f : Fin m → SimpleClass C, (if ∀ i, deg (f i) = d i then
      (∏ i, ribbonScalarDim ℂ θ (f i).out) *
        ((∏ i, ribbonScalarDim ℂ θ (f i).out ^ (1 - (Γ.degree i : ℤ)) *
            twistScalar ℂ θ (f i).out ^ Γ.weight i) *
          ∏ p ∈ Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ Γ.graph.Adj p.1 p.2,
            sMatrix ℂ θ (f p.1) (f p.2)) else 0) = unitaryKirbySum N k Γ T := by
  let a : Fin m → SimpleClass C → ℂ := fun i c =>
    (if deg c = d i then ribbonScalarDim ℂ θ c.out else 0) *
      (ribbonScalarDim ℂ θ c.out ^ (1 - (Γ.degree i : ℤ)) * twistScalar ℂ θ c.out ^ Γ.weight i)
  have ha : ∀ i c, a i (SimpleClass.dual ℂ c) = a i c := fun i c => by
    simp only [a, hdual, h.2.ribbonScalarDim_dual_out ℂ c, h.2.twistScalar_dual_out ℂ c]
  have h1 : ∀ (f : Fin m → SimpleClass C) (z : ℂ), (∏ i, a i (f i)) * z =
      if ∀ i, deg (f i) = d i then (∏ i, ribbonScalarDim ℂ θ (f i).out) *
        ((∏ i, ribbonScalarDim ℂ θ (f i).out ^ (1 - (Γ.degree i : ℤ)) *
          twistScalar ℂ θ (f i).out ^ Γ.weight i) * z) else 0 := fun f z => by
    split_ifs with hf
    · simp only [a, hf, if_true, Finset.prod_mul_distrib, mul_assoc]
    · obtain ⟨i, hi⟩ := not_forall.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [a, hi, if_false, zero_mul]),
        zero_mul]
  simp only [← h1]
  rw [← h.sum_prod_conj_sMatrix hΓ a ha]
  let ι : (Fin m → SimpleClass C) → Fin m → Fin N → ℝ := fun f i => e (f i)
  have hι : Function.Injective ι := fun f f' hf => funext fun i =>
    e.injective (Subtype.val_injective (congrFun hf i))
  have himage : Set.univ.pi T = ι '' {f | ∀ i, deg (f i) = d i} := by
    ext α
    refine ⟨fun hα => ⟨fun i => e.symm ⟨α i, hT i (hα i trivial)⟩, fun i => ?_,
      funext fun i => ?_⟩, ?_⟩
    · simpa [hdeg] using hα i trivial
    · simp [ι]
    · rintro ⟨f, hf, rfl⟩ i -
      exact (hdeg i _).1 (hf i)
  rw [unitaryKirbySum, himage, finsum_mem_image hι.injOn, finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [h1, Set.indicator_apply]
  refine if_congr Iff.rfl ?_ rfl
  simp only [hdim, htwist, hS, Complex.conj_conj, unitaryLinkValue, ι]

omit hS in
/-- **The values of the framed unknots** in the Kirby colour are the Gauss sums. -/
theorem gaussSum_eq_unitaryKirbySum (h : IsPremodular ℂ θ)
    (htwist : ∀ c, twistScalar ℂ θ c.out = unitaryTwist N k (e c).1) (ε : ℤˣ) :
    TensorCat.gaussSum ℂ θ ε =
      unitaryKirbySum N k (Plumbing.singleVertex ε) fun _ => ⋃ t, unitaryColours N k t := by
  rw [TensorCat.gaussSum, if_pos h, gaussSumAux, unitaryKirbySum_singleVertex,
    ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv e]
  exact finsum_congr fun c => by rw [htwist, hdim, mul_comm]

end Category

end ChernSimons

end
