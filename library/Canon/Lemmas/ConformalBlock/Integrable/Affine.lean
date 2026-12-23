/-
Irreducible highest weight modules of the affine Lie algebra on Laurent series.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Lemmas.ConformalBlock.Integrable.HighestWeight

/-!
# Highest weight modules of affine Lie algebras

Let a complex Lie algebra `g` have a filtration `G` by the integers which is zero up to `-c` and
everything from `c - 1` on, is compatible with the bracket and with the form, and has
`g = n₋ + h + G (-1)` with `h` abelian.  The affine Lie algebra on Laurent series is then filtered
with `t` of degree `-c`, and every linear form on `h` and every level have an irreducible smooth
highest weight module.

## Main results

* `LieAlgebra.AffineLaurent.loop_lie_loop`: the bracket of two loops.
* `LieAlgebra.AffineLaurent.exists_irreducible_highestWeight`: the highest weight module.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open LieModule.Cohomology LaurentSeries

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}


/-- The bracket of two loops. -/
theorem loop_lie_loop (f h : LaurentSeries ℂ) (x y : g) :
    ⁅(loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x), (loop (g := g) (κ := κ) hκ hκs) (h ⊗ₜ y)⁆ =
      (loop (g := g) (κ := κ) hκ hκs) ((f * h) ⊗ₜ ⁅x, y⁆) + (residuePairing ℂ f h * κ x y) • (center (g := g) (κ := κ) hκ hκs) := by
  rw [bracket_ofTwoCocycle]
  simp only [loop, center, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    ← of_smul, ← of_add]
  refine congrArg _ ?_
  rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, lie_zero, lie_zero,
    add_zero, sub_zero, ExtendScalars.bracket_tmul, ← map_smul, smul_eq_mul, mul_one]
  congr 1
  simp only [kacMoodyCocycle, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm (κ x y)]

/-- The central element commutes with everything. -/
theorem center_lie (u : (AffineLaurent κ hκ hκs)) : ⁅(center (g := g) (κ := κ) hκ hκs), u⁆ = 0 := by
  rw [bracket_ofTwoCocycle, center, Equiv.symm_apply_apply]
  simp only [zero_lie, map_zero, LinearMap.zero_apply, trivial_lie_zero, sub_self, add_zero]
  exact congrArg _ (Prod.ext rfl rfl)

/-- The central element commutes with everything, the other order. -/
theorem lie_center_eq_zero (u : (AffineLaurent κ hκ hκs)) : ⁅u, (center (g := g) (κ := κ) hκ hκs)⁆ = 0 := by
  rw [← lie_skew, center_lie, neg_zero]

/-- Every element is a loop plus a multiple of the central element. -/
theorem exists_eq_loop_add (u : (AffineLaurent κ hκ hκs)) : ∃ l a, u = (loop (g := g) (κ := κ) hκ hκs) l + (a : ℂ) • (center (g := g) (κ := κ) hκ hκs) := by
  obtain ⟨⟨l, t⟩, rfl⟩ := (ofProd _).surjective u
  refine ⟨l, TrivialLieModule.equiv ℂ _ ℂ t, ?_⟩
  simp only [loop, center, LinearMap.coe_mk, AddHom.coe_mk, ← of_smul,
    ← of_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp
  · simp [← map_smul]

/-- An element of the span of a set of loops and the centre is checked on loops of pure tensors
and the centre. -/
theorem eq_top_of_loop_mem {S : Submodule ℂ (AffineLaurent κ hκ hκs)} (h : ∀ f x, (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x) ∈ S) (hK : (center (g := g) (κ := κ) hκ hκs) ∈ S) :
    S = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨l, a, rfl⟩ := exists_eq_loop_add u
  refine add_mem ?_ (S.smul_mem a hK)
  clear * - h
  induction l using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f x => exact h f x
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- A non-zero coefficient of a product comes from non-zero coefficients of the factors. -/
theorem exists_coeff_ne_zero_of_coeff_mul_ne_zero {f h : LaurentSeries ℂ} {n : ℤ}
    (hn : (f * h).coeff n ≠ 0) :
    ∃ i j, i + j = n ∧ f.coeff i ≠ 0 ∧ h.coeff j ≠ 0 := by
  rw [HahnSeries.coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hi, hj, hsum⟩ := Finset.mem_antidiagonal.1 hij
  exact ⟨i, j, hsum, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- A non-zero residue pairing comes from opposite non-zero coefficients of non-zero degree. -/
theorem exists_coeff_ne_zero_of_residuePairing_ne_zero {f h : LaurentSeries ℂ}
    (hn : residuePairing ℂ f h ≠ 0) :
    ∃ i j, i + j = 0 ∧ i ≠ 0 ∧ f.coeff i ≠ 0 ∧ h.coeff j ≠ 0 := by
  have hn' : (eulerOperator ℂ f * h).coeff 0 ≠ 0 := hn
  obtain ⟨i, j, hij, hi, hj⟩ := exists_coeff_ne_zero_of_coeff_mul_ne_zero hn'
  have hi' : (i : ℂ) * f.coeff i ≠ 0 := hi
  exact ⟨i, j, hij, fun h0 => by simp [h0] at hi', right_ne_zero_of_mul hi', hj⟩

/-- The residue pairing with a constant on the left vanishes. -/
theorem residuePairing_one_left (h : LaurentSeries ℂ) : residuePairing ℂ 1 h = 0 := by
  by_contra hne
  obtain ⟨i, j, -, hi, hf, -⟩ := exists_coeff_ne_zero_of_residuePairing_ne_zero hne
  exact hf (by rw [HahnSeries.coeff_one, if_neg hi])

/-- The residue pairing with a constant on the right vanishes. -/
theorem residuePairing_one_right (f : LaurentSeries ℂ) : residuePairing ℂ f 1 = 0 := by
  by_contra hne
  obtain ⟨i, j, hij, hi, -, hh⟩ := exists_coeff_ne_zero_of_residuePairing_ne_zero hne
  exact hh (by rw [HahnSeries.coeff_one, if_neg (by omega)])

/-- The bracket of a constant loop with a loop. -/
theorem loop_one_lie_loop (h : LaurentSeries ℂ) (x y : g) :
    ⁅(loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x), (loop (g := g) (κ := κ) hκ hκs) (h ⊗ₜ y)⁆ = (loop (g := g) (κ := κ) hκ hκs) (h ⊗ₜ ⁅x, y⁆) := by
  rw [loop_lie_loop, one_mul, residuePairing_one_left, zero_mul, zero_smul, add_zero]

/-- The part of a series with exponents in a set. -/
def partOn (S : Set ℤ) [DecidablePred (· ∈ S)] (f : LaurentSeries ℂ) : LaurentSeries ℂ :=
  ⟨fun n => if n ∈ S then f.coeff n else 0, f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    exact hn.2⟩

/-- The exponents of a part lie in its set. -/
theorem mem_of_coeff_partOn {S : Set ℤ} [DecidablePred (· ∈ S)] {f : LaurentSeries ℂ} {n : ℤ}
    (hn : (partOn S f).coeff n ≠ 0) : n ∈ S :=
  by_contra fun h => hn (if_neg h)

/-- A series is its negative part, its constant and its positive part. -/
theorem partOn_add_partOn (f : LaurentSeries ℂ) :
    partOn (Set.Iio 0) f + f.coeff 0 • (1 : LaurentSeries ℂ) + partOn (Set.Ioi 0) f = f := by
  refine HahnSeries.ext (funext fun n => ?_)
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_one, partOn,
    Set.mem_Iio, Set.mem_Ioi, smul_eq_mul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [hn, hn.ne, hn.not_gt]
  · simp
  · simp [hn, hn.ne', hn.not_gt]

variable (G : ℤ → Submodule ℂ g) (c : ℤ)

/-- The filtration of the affine algebra in which `f ⊗ x`, `x` of degree `p`, has degree at most
the largest `p - c n` over the exponents `n` of `f`, and the centre degree `0`. -/
def filtration (q : ℤ) : Submodule ℂ (AffineLaurent κ hκ hκs) :=
  Submodule.span ℂ ({u | ∃ f x p, x ∈ G p ∧ (∀ n, f.coeff n ≠ 0 → p - c * n ≤ q) ∧
    u = (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)} ∪ {u | u = (center (g := g) (κ := κ) hκ hκs) ∧ 0 ≤ q})

/-- The generators of the filtration. -/
theorem loop_mem_filtration {f : LaurentSeries ℂ} {x : g} {p q : ℤ} (hx : x ∈ G p)
    (hf : ∀ n, f.coeff n ≠ 0 → p - c * n ≤ q) :
    (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x) ∈ filtration (hκ := hκ) (hκs := hκs) G c q :=
  Submodule.subset_span (Or.inl ⟨f, x, p, hx, hf, rfl⟩)

/-- The centre has degree zero. -/
theorem center_mem_filtration {q : ℤ} (hq : 0 ≤ q) :
    (center (g := g) (κ := κ) hκ hκs) ∈ filtration (hκ := hκ) (hκs := hκs) G c q :=
  Submodule.subset_span (Or.inr ⟨rfl, hq⟩)

/-- The filtration is respected by the bracket. -/
theorem lie_mem_filtration (hGbr : ∀ {p q x y}, x ∈ G p → y ∈ G q → ⁅x, y⁆ ∈ G (p + q))
    (hGκ : ∀ {p q x y}, x ∈ G p → y ∈ G q → p + q < 0 → κ x y = 0) {p q : ℤ} {u w : (AffineLaurent κ hκ hκs)}
    (hu : u ∈ filtration (hκ := hκ) (hκs := hκs) G c p)
    (hw : w ∈ filtration (hκ := hκ) (hκs := hκs) G c q) :
    ⁅u, w⁆ ∈ filtration (hκ := hκ) (hκs := hκs) G c (p + q) := by
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem u w hu hw =>
    rcases hu with ⟨f, x, a, hx, hf, rfl⟩ | ⟨rfl, -⟩
    · rcases hw with ⟨h, y, b, hy, hh, rfl⟩ | ⟨rfl, -⟩
      · rw [loop_lie_loop]
        refine add_mem (loop_mem_filtration G c (hGbr hx hy) fun n hn => ?_) ?_
        · obtain ⟨i, j, rfl, hi, hj⟩ := exists_coeff_ne_zero_of_coeff_mul_ne_zero hn
          have := hf i hi
          have := hh j hj
          linarith
        · by_cases h0 : residuePairing ℂ f h * κ x y = 0
          · rw [h0, zero_smul]; exact zero_mem _
          refine Submodule.smul_mem _ _ (center_mem_filtration G c ?_)
          obtain ⟨i, j, hij, -, hi, hj⟩ :=
            exists_coeff_ne_zero_of_residuePairing_ne_zero (left_ne_zero_of_mul h0)
          have hab : 0 ≤ a + b := le_of_not_gt fun h => right_ne_zero_of_mul h0 (hGκ hx hy h)
          have := hf i hi
          have := hh j hj
          have hc : c * i + c * j = 0 := by rw [← mul_add, hij, mul_zero]
          linarith
      · rw [lie_center_eq_zero]; exact zero_mem _
    · rw [center_lie]; exact zero_mem _
  | zero_left => rw [zero_lie]; exact zero_mem _
  | zero_right => rw [lie_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h

/-- The filtration exhausts the affine algebra. -/
theorem exists_mem_filtration (hc : 0 ≤ c) (hGtop : G (c - 1) = ⊤) (u : (AffineLaurent κ hκ hκs)) :
    ∃ q, u ∈ filtration (hκ := hκ) (hκs := hκs) G c q := by
  have hmono : Monotone (filtration (hκ := hκ) (hκs := hκs) G c) := fun a b hab =>
    Submodule.span_mono fun u hu => by
      rcases hu with ⟨f, x, p, hx, hf, rfl⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨f, x, p, hx, fun n hn => (hf n hn).trans hab, rfl⟩
      · exact Or.inr ⟨rfl, h.trans hab⟩
  have htop : (⨆ q, filtration (hκ := hκ) (hκs := hκs) G c q) = ⊤ := eq_top_of_loop_mem
    (fun f x => Submodule.mem_iSup_of_mem (c - 1 - c * f.order) (loop_mem_filtration G c
      (hGtop ▸ Submodule.mem_top : x ∈ G (c - 1)) fun n hn => by
        have := mul_le_mul_of_nonneg_left (HahnSeries.order_le_of_coeff_ne_zero hn) hc
        linarith))
    (Submodule.mem_iSup_of_mem 0 (center_mem_filtration G c le_rfl))
  exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 (htop ▸ Submodule.mem_top)

/-- The span of the constant loops of a subspace and of the loops supported in a set of
exponents. -/
def part (nm : Submodule ℂ g) (S : Set ℤ) : Submodule ℂ (AffineLaurent κ hκ hκs) :=
  Submodule.span ℂ ({u | ∃ f x, (∀ n, f.coeff n ≠ 0 → n ∈ S) ∧ u = (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)} ∪
    {u | ∃ x ∈ nm, u = (loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)})

/-- A loop with exponents in `S` is in the part of `S`. -/
theorem loop_mem_part {nm : Submodule ℂ g} {S : Set ℤ} {f : LaurentSeries ℂ} {x : g}
    (hf : ∀ n, f.coeff n ≠ 0 → n ∈ S) : (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x) ∈ part (hκ := hκ) (hκs := hκs) nm S :=
  Submodule.subset_span (Or.inl ⟨f, x, hf, rfl⟩)

/-- A constant loop from the subspace is in the part. -/
theorem loop_one_mem_part {nm : Submodule ℂ g} {S : Set ℤ} {x : g} (hx : x ∈ nm) :
    (loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x) ∈ part (hκ := hκ) (hκs := hκs) nm S :=
  Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)

/-- A part by a set closed under sums, without zero sums, and a subalgebra is a subalgebra. -/
theorem lie_mem_part {nm : Submodule ℂ g} (hnm : ∀ x ∈ nm, ∀ y ∈ nm, ⁅x, y⁆ ∈ nm) {S : Set ℤ}
    (hS : ∀ i ∈ S, ∀ j ∈ S, i + j ∈ S ∧ i + j ≠ 0) {u w : (AffineLaurent κ hκ hκs)}
    (hu : u ∈ part (hκ := hκ) (hκs := hκs) nm S) (hw : w ∈ part (hκ := hκ) (hκs := hκs) nm S) :
    ⁅u, w⁆ ∈ part (hκ := hκ) (hκs := hκs) nm S := by
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem u w hu hw =>
    rcases hu with ⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hw with ⟨h, y, hh, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [loop_lie_loop]
      refine add_mem (loop_mem_part fun n hn => ?_) ?_
      · obtain ⟨i, j, rfl, hi, hj⟩ := exists_coeff_ne_zero_of_coeff_mul_ne_zero hn
        exact (hS i (hf i hi) j (hh j hj)).1
      · by_cases h0 : residuePairing ℂ f h = 0
        · rw [h0, zero_mul, zero_smul]; exact zero_mem _
        obtain ⟨i, j, hij, -, hi, hj⟩ := exists_coeff_ne_zero_of_residuePairing_ne_zero h0
        exact absurd hij (hS i (hf i hi) j (hh j hj)).2
    · rw [loop_lie_loop, mul_one, residuePairing_one_right, zero_mul, zero_smul, add_zero]
      exact loop_mem_part hf
    · rw [loop_one_lie_loop]
      exact loop_mem_part hh
    · rw [loop_one_lie_loop]
      exact loop_one_mem_part (hnm x hx y hy)
  | zero_left => rw [zero_lie]; exact zero_mem _
  | zero_right => rw [lie_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h

/-- The constant loops of a subspace and the centre. -/
def constPart (hh : Submodule ℂ g) : Submodule ℂ (AffineLaurent κ hκ hκs) :=
  Submodule.span ℂ (insert (center (g := g) (κ := κ) hκ hκs) {u | ∃ x ∈ hh, u = (loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)})

/-- The bracket of the constant part with a part, for a stable subspace. -/
theorem constPart_lie_part {hh nm : Submodule ℂ g} (hbr : ∀ x ∈ hh, ∀ y ∈ nm, ⁅x, y⁆ ∈ nm)
    {S : Set ℤ} {u w : (AffineLaurent κ hκ hκs)} (hu : u ∈ constPart (hκ := hκ) (hκs := hκs) hh)
    (hw : w ∈ part (hκ := hκ) (hκs := hκs) nm S) :
    ⁅u, w⁆ ∈ part (hκ := hκ) (hκs := hκs) nm S := by
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem u w hu hw =>
    rcases hu with rfl | ⟨x, hx, rfl⟩
    · rw [center_lie]; exact zero_mem _
    rcases hw with ⟨h, y, hh, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [loop_one_lie_loop]; exact loop_mem_part hh
    · rw [loop_one_lie_loop]; exact loop_one_mem_part (hbr x hx y hy)
  | zero_left => rw [zero_lie]; exact zero_mem _
  | zero_right => rw [lie_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
  | smul_left _ _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h

/-- The bracket on the constant part of an abelian subspace vanishes. -/
theorem constPart_lie_constPart {hh : Submodule ℂ g} (hab : ∀ x ∈ hh, ∀ y ∈ hh, ⁅x, y⁆ = 0)
    {u w : (AffineLaurent κ hκ hκs)} (hu : u ∈ constPart (hκ := hκ) (hκs := hκs) hh)
    (hw : w ∈ constPart (hκ := hκ) (hκs := hκs) hh) : ⁅u, w⁆ = 0 := by
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem u w hu hw =>
    rcases hu with rfl | ⟨x, hx, rfl⟩
    · exact center_lie _
    rcases hw with rfl | ⟨y, hy, rfl⟩
    · exact lie_center_eq_zero _
    · rw [loop_one_lie_loop, hab x hx y hy, TensorProduct.tmul_zero, map_zero]
  | zero_left => rw [zero_lie]
  | zero_right => rw [lie_zero]
  | add_left _ _ _ _ _ _ h h' => rw [add_lie, h, h', add_zero]
  | add_right _ _ _ _ _ _ h h' => rw [lie_add, h, h', add_zero]
  | smul_left _ _ _ _ _ h => rw [smul_lie, h, smul_zero]
  | smul_right _ _ _ _ _ h => rw [lie_smul, h, smul_zero]

/-- The character of a weight and a level. -/
def character (lam : g →ₗ[ℂ] ℂ) (ℓ : ℂ) : (AffineLaurent κ hκ hκs) →ₗ[ℂ] ℂ where
  toFun u := lam (TensorProduct.lid ℂ g ((HahnSeries.coeff.linearMap 0).rTensor g
      ((ofProd _).symm u).1)) + ℓ * TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm u).2
  map_add' u w := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' r u := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The character of a loop. -/
theorem character_loop (lam : g →ₗ[ℂ] ℂ) (ℓ : ℂ) (f : LaurentSeries ℂ) (x : g) :
    character (hκ := hκ) (hκs := hκs) lam ℓ ((loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)) = f.coeff 0 * lam x := by
  simp [character, loop, smul_eq_mul]

/-- The character of the centre. -/
theorem character_center (lam : g →ₗ[ℂ] ℂ) (ℓ : ℂ) :
    character (hκ := hκ) (hκs := hκs) lam ℓ (center (g := g) (κ := κ) hκ hκs) = ℓ := by
  simp [character, center]

/-- The character vanishes on a part without the exponent zero where the weight vanishes. -/
theorem character_part {nm : Submodule ℂ g} {S : Set ℤ} (hS : (0 : ℤ) ∉ S) {lam : g →ₗ[ℂ] ℂ}
    (hlam : ∀ x ∈ nm, lam x = 0) (ℓ : ℂ) {u : (AffineLaurent κ hκ hκs)}
    (hu : u ∈ part (hκ := hκ) (hκs := hκs) nm S) :
    character (hκ := hκ) (hκs := hκs) lam ℓ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [character_loop, not_ne_iff.1 (fun h => hS (hf 0 h)), zero_mul]
    · rw [character_loop, hlam x hx, mul_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ h h' => rw [map_add, h, h', add_zero]
  | smul _ _ _ h => rw [map_smul, h, smul_zero]

variable {G c}

/-- The affine algebra is the sum of the lowering part, the constant part and the raising
part. -/
theorem part_sup_constPart_sup_part {nm hh : Submodule ℂ g} (htop : nm ⊔ hh ⊔ G (-1) = ⊤) :
    part (hκ := hκ) (hκs := hκs) nm (Set.Iio 0) ⊔
      (constPart hh ⊔ part (G (-1)) (Set.Ioi 0)) = ⊤ := by
  refine eq_top_of_loop_mem (fun f x => ?_)
      (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span (Or.inl rfl))))
  rw [← partOn_add_partOn f, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
    ← TensorProduct.smul_tmul', map_smul]
  refine add_mem (add_mem (Submodule.mem_sup_left (loop_mem_part fun n hn => ?_))
    (Submodule.smul_mem _ _ ?_))
    (Submodule.mem_sup_right (Submodule.mem_sup_right (loop_mem_part fun n hn => ?_)))
  · exact mem_of_coeff_partOn hn
  · have hx : x ∈ nm ⊔ hh ⊔ G (-1) := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.1 ha
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add]
    exact add_mem (add_mem (Submodule.mem_sup_left (loop_one_mem_part hy))
      (Submodule.mem_sup_right (Submodule.mem_sup_left
        (Submodule.subset_span (Or.inr ⟨b, hb, rfl⟩)))))
      (Submodule.mem_sup_right (Submodule.mem_sup_right (loop_one_mem_part hz)))
  · exact mem_of_coeff_partOn hn

/-- The negative steps of the filtration lie in the raising part and the step zero in the sum
with the constant part. -/
theorem filtration_le_of_nonpos (hc : 1 ≤ c) (hGmono : Monotone G) (hGbot : G (-c) = ⊥)
    {hh : Submodule ℂ g} (hG0 : G 0 ≤ hh ⊔ G (-1)) {q : ℤ} (hq : q ≤ 0) :
    filtration (hκ := hκ) (hκs := hκs) G c q ≤
      (if q ≤ -1 then part (G (-1)) (Set.Ioi 0)
        else constPart hh ⊔ part (G (-1)) (Set.Ioi 0)) := by
  refine Submodule.span_le.2 fun u hu => ?_
  rcases hu with ⟨f, x, p, hx, hf, rfl⟩ | ⟨rfl, h⟩
  swap
  · rw [if_neg (by omega)]
    exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl rfl))
  have hNle : part (hκ := hκ) (hκs := hκs) (G (-1)) (Set.Ioi 0) ≤
      (if q ≤ -1 then part (G (-1)) (Set.Ioi 0)
        else constPart hh ⊔ part (G (-1)) (Set.Ioi 0)) := by
    split
    · exact le_rfl
    · exact le_sup_right
  by_cases hx0 : x = 0
  · simp [hx0]
  have hneg : partOn (Set.Iio 0) f = 0 := HahnSeries.ext (funext fun n => by
    show ite _ _ _ = (0 : ℂ)
    split
    · next hn =>
      by_contra h
      have hn' : n ≤ -1 := Int.le_sub_one_of_lt hn
      have h1 : p ≤ -c := by
        have := hf n h
        have : c * n ≤ -c := by nlinarith
        omega
      exact hx0 ((Submodule.mem_bot ℂ).1 (hGbot ▸ hGmono h1 hx))
    · rfl)
  rw [← partOn_add_partOn f, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
    hneg, TensorProduct.zero_tmul, map_zero, zero_add, ← TensorProduct.smul_tmul', map_smul]
  refine add_mem ?_ (hNle (loop_mem_part fun n hn => ?_))
  · by_cases h0 : f.coeff 0 = 0
    · rw [h0, zero_smul]; exact zero_mem _
    refine Submodule.smul_mem _ _ ?_
    have hpq : p ≤ q := by simpa using hf 0 h0
    split
    · next h => exact loop_one_mem_part (hGmono (by omega) hx)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hG0 (hGmono (hpq.trans hq) hx))
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩)))
        (Submodule.mem_sup_right (loop_one_mem_part hb))
  · exact mem_of_coeff_partOn hn

/-- The raising part has degree at most `-1`. -/
theorem part_le_filtration (hc : 1 ≤ c) (hGtop : G (c - 1) = ⊤) :
    part (hκ := hκ) (hκs := hκs) (G (-1)) (Set.Ioi 0) ≤ filtration G c (-1) := by
  refine Submodule.span_le.2 fun u hu => ?_
  rcases hu with ⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩
  · refine loop_mem_filtration G c (hGtop ▸ Submodule.mem_top : x ∈ G (c - 1)) fun n hn => ?_
    have : 1 ≤ n := hf n hn
    nlinarith
  · refine loop_mem_filtration G c hx fun n hn => ?_
    rw [show n = 0 by by_contra h; exact hn (by rw [HahnSeries.coeff_one, if_neg h])]
    simp

/-- The highest weight module of a weight `lam` and a level `ℓ`: irreducible and smooth, with a
highest weight vector `v`, to whose multiples every vector killed by `G (-1)` and by the loops in
positive powers is equal, and a linear form which is one at `v` and zero on the image of the
lowering operators. -/
theorem exists_irreducible_highestWeight (hc : 1 ≤ c) (hGmono : Monotone G)
    (hGbot : G (-c) = ⊥) (hGtop : G (c - 1) = ⊤)
    (hGbr : ∀ {p q x y}, x ∈ G p → y ∈ G q → ⁅x, y⁆ ∈ G (p + q))
    (hGκ : ∀ {p q x y}, x ∈ G p → y ∈ G q → p + q < 0 → κ x y = 0)
    (nm hh : Submodule ℂ g) (hG0 : G 0 ≤ hh ⊔ G (-1)) (hhG : hh ≤ G 0)
    (htop : nm ⊔ hh ⊔ G (-1) = ⊤) (hnm : ∀ x ∈ nm, ∀ y ∈ nm, ⁅x, y⁆ ∈ nm)
    (hhn : ∀ x ∈ hh, ∀ y ∈ nm, ⁅x, y⁆ ∈ nm) (hab : ∀ x ∈ hh, ∀ y ∈ hh, ⁅x, y⁆ = 0)
    (lam : g →ₗ[ℂ] ℂ) (hlamm : ∀ x ∈ nm, lam x = 0) (hlamp : ∀ x ∈ G (-1), lam x = 0) (ℓ : ℂ) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : LevelModule hκ hκs ℓ M) (v : M),
      (∀ x ∈ hh, ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)) v = lam x • v) ∧
      (∀ x ∈ G (-1), ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)) v = 0) ∧
      (∀ (f : LaurentSeries ℂ) (x : g), (∀ n ≤ 0, f.coeff n = 0) →
        ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)) v = 0) ∧
      (∀ S : Submodule ℂ M, (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∀ w, ∃ m : ℤ, ∀ (f : LaurentSeries ℂ) (x : g), (∀ n < m, f.coeff n = 0) →
        ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)) w = 0) ∧
      (∀ w, (∀ x ∈ G (-1), ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)) w = 0) →
        (∀ (f : LaurentSeries ℂ) (x : g), (∀ n ≤ 0, f.coeff n = 0) →
          ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)) w = 0) → ∃ a : ℂ, w = a • v) ∧
      ∃ ψ : M →ₗ[ℂ] ℂ, ψ v = 1 ∧
        (∀ x ∈ nm, ∀ w, ψ (ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (1 ⊗ₜ x)) w) = 0) ∧
        ∀ (f : LaurentSeries ℂ) (x : g), (∀ n, 0 ≤ n → f.coeff n = 0) →
          ∀ w, ψ (ρ.toLieHom ((loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x)) w) = 0 := by
  let A : LieSubalgebra ℂ (AffineLaurent κ hκ hκs) :=
    { part (hκ := hκ) (hκs := hκs) nm (Set.Iio 0) with
      lie_mem' := fun {a b} ha hb => lie_mem_part hnm (fun i (hi : i < 0) j (hj : j < 0) =>
        ⟨show i + j < 0 by omega, by omega⟩) ha hb }
  let N := part (hκ := hκ) (hκs := hκs) (G (-1)) (Set.Ioi 0)
  let H := constPart (hκ := hκ) (hκs := hκs) hh
  have hNN : ∀ u ∈ N, ∀ w ∈ N, ⁅u, w⁆ ∈ N := fun u hu w hw => lie_mem_part
    (fun x hx y hy => hGmono (by norm_num) (hGbr hx hy))
    (fun i (hi : 0 < i) j (hj : 0 < j) => ⟨show 0 < i + j by omega, by omega⟩) hu hw
  have hHN : ∀ u ∈ H, ∀ w ∈ N, ⁅u, w⁆ ∈ N := fun u hu w hw => constPart_lie_part
    (fun x hx y hy => by simpa using hGbr (hhG hx) hy) hu hw
  have hPN : ∀ p ∈ H ⊔ N, ∀ q ∈ H ⊔ N, ⁅p, q⁆ ∈ N := by
    intro p hp q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hq
    rw [add_lie, lie_add, lie_add, constPart_lie_constPart hab ha ha', zero_add]
    refine add_mem (hHN a ha b' hb') (add_mem ?_ (hNN b hb b' hb'))
    rw [← lie_skew]
    exact neg_mem (hHN a' ha' b hb)
  let P : LieSubalgebra ℂ (AffineLaurent κ hκ hκs) :=
    { H ⊔ N with lie_mem' := fun {a b} ha hb => Submodule.mem_sup_right (hPN a ha b hb) }
  have hχN : ∀ n ∈ N, character (hκ := hκ) (hκs := hκs) lam ℓ n = 0 := fun n hn =>
    character_part (by simp) hlamp ℓ hn
  have hAP : A.toSubmodule ⊔ (H ⊔ N) = ⊤ := part_sup_constPart_sup_part htop
  have hlow : ∀ {q : ℤ}, q ≤ 0 → filtration (hκ := hκ) (hκs := hκs) G c q ≤
      (if q ≤ -1 then N else H ⊔ N) := filtration_le_of_nonpos hc hGmono hGbot hG0
  have hNFil : N ≤ filtration (hκ := hκ) (hκs := hκs) G c (-1) :=
    part_le_filtration hc hGtop
  obtain ⟨M, _, _, ρ, v, hv, hirr, hgenA, hsm, hsing, ψ, hψv, hψA⟩ :=
    LieAlgebra.exists_irreducible_highestWeight (filtration (hκ := hκ) (hκs := hκs) G c)
      (lie_mem_filtration G c hGbr hGκ) (exists_mem_filtration G c (by omega) hGtop) A P H N
      (character (hκ := hκ) (hκs := hκs) lam ℓ)
      (fun u => by
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hAP ▸ Submodule.mem_top (x := u))
        exact ⟨a, ha, by rw [← hab, add_sub_cancel_left]; exact hb⟩)
      (fun p hp => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
        exact ⟨a, ha, by rwa [add_sub_cancel_left]⟩)
      (fun h hh => Submodule.mem_sup_left hh) (fun n hn => Submodule.mem_sup_right hn)
      (fun h hh a ha => constPart_lie_part hhn hh ha) hHN
      (fun {q x} hq hx => by
        have := hlow hq hx
        split at this
        · exact Submodule.mem_sup_right this
        · exact this)
      (fun {q x} hq hx => by simpa [hq] using hlow (q := q) (by omega) hx)
      hNFil (fun a ha => character_part (by simp) hlamm ℓ ha) hχN
      (fun p hp q hq => hχN _ (hPN p hp q hq))
  have hK : ρ (center (g := g) (κ := κ) hκ hκs) = ℓ • 1 := by
    refine LinearMap.ext fun w => ?_
    have hS := hgenA (LinearMap.ker (ρ (center (g := g) (κ := κ) hκ hκs) - ℓ • 1)) (LinearMap.mem_ker.2 (by
        rw [LinearMap.sub_apply, hv _ (Submodule.mem_sup_left (Submodule.subset_span (Or.inl rfl))),
          character_center, LinearMap.smul_apply, Module.End.one_apply, sub_self]))
      fun a _ w hw => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
          Module.End.one_apply] at hw ⊢
        rw [show ρ (center (g := g) (κ := κ) hκ hκs) (ρ a w) = ρ a (ρ (center (g := g) (κ := κ) hκ hκs) w) + ρ ⁅(center (g := g) (κ := κ) hκ hκs), a⁆ w by rw [rep_lie_apply]; abel,
          center_lie, map_zero, LinearMap.zero_apply, add_zero, hw, map_smul]
    exact sub_eq_zero.1 (LinearMap.mem_ker.1 (hS ▸ Submodule.mem_top :
      w ∈ LinearMap.ker (ρ (center (g := g) (κ := κ) hκ hκs) - ℓ • 1)))
  refine ⟨M, inferInstance, inferInstance, ⟨ρ, hK⟩, v, fun x hx => ?_, fun x hx => ?_,
    fun f x hf => ?_, hirr, fun w => ?_, fun w h1 h2 => hsing w ?_, ψ, hψv, fun x hx w => ?_,
    fun f x hf w => ?_⟩
  · show ρ _ v = _
    rw [hv _ (Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩))),
      character_loop, HahnSeries.coeff_one, if_pos rfl, one_mul]
  · show ρ _ v = _
    rw [hv _ (Submodule.mem_sup_right (loop_one_mem_part hx)),
      hχN _ (loop_one_mem_part hx), zero_smul]
  · have hm : (loop (g := g) (κ := κ) hκ hκs) (f ⊗ₜ x) ∈ N := loop_mem_part fun n hn =>
      show 0 < n from lt_of_not_ge fun h => hn (hf n h)
    show ρ _ v = _
    rw [hv _ (Submodule.mem_sup_right hm), hχN _ hm, zero_smul]
  · obtain ⟨q, hq⟩ := hsm w
    refine ⟨max 1 (c - 1 - q), fun f x hf => hq _ (loop_mem_filtration G c
      (hGtop ▸ Submodule.mem_top : x ∈ G (c - 1)) fun n hn => ?_)⟩
    have h1 : max 1 (c - 1 - q) ≤ n := le_of_not_gt fun h => hn (hf n h)
    have : n ≤ c * n := by nlinarith [le_max_left 1 (c - 1 - q)]
    have := le_max_right 1 (c - 1 - q)
    omega
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩
      · exact h2 f x fun n hn => not_ne_iff.1 fun h => absurd (hf n h) (not_lt.2 hn)
      · exact h1 x hx
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add _ _ _ _ h h' => rw [map_add, LinearMap.add_apply, h, h', add_zero]
    | smul _ _ _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  · exact hψA _ (loop_one_mem_part hx) w
  · exact hψA _ (loop_mem_part fun n hn =>
      show n < 0 from lt_of_not_ge fun h => hn (hf n h)) w

end LieAlgebra.AffineLaurent
