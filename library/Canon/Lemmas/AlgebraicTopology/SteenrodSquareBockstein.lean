import Canon.Lemmas.AlgebraicTopology.CupI.Codimension
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare

/-!
# The first Steenrod square is the Bockstein homomorphism

The Bockstein homomorphism `β : Hⁿ(X, S; ℤ/2) → Hⁿ⁺¹(X, S; ℤ/2)` of the coefficient sequence
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, in which the first map is multiplication by `2` and the second is
reduction modulo 2, is the connecting homomorphism of the sequence of cochain complexes: a class
is represented by the reduction of a relative cochain `a` with values in `ℤ/4`, the coboundary
of `a` is `2 y` for a unique cochain `y` modulo 2, and `β` sends the class to the class of `y`.

Here it is proved that the Steenrod square `Sq¹` does the same: if `δ a = 2 y`, then `Sq¹` sends
the class of the reduction of `a` to the class of `y`.  On a simplex `σ` with faces `δ_j σ`, the
cup-`(n - 1)` square of the reduction `z` of `a` is the sum of the products
`z(δ_i σ) z(δ_j σ)` over the pairs `i < j` of the same parity.  These products are the carries
of the additions modulo 4 of the values `a(δ_j σ)` with `j` even and with `j` odd, and the two
sums differ by `2 y(σ)`; so the square is `y` plus the coboundary of the cochain of the second
binary digits of `a`.

## Main results

* `ZMod.natCast_val_div_two_sum`: the second binary digit of a sum of residues modulo 4.
* `AlgebraicTopology.steenrodSq_one_mk_castHom`: `Sq¹` of the class of the reduction of `a` is
  the class of `y`, when `δ a = 2 y`.
* `AlgebraicTopology.exists_steenrodSq_one_eq`: every class is the class of such a reduction.
* `AlgebraicTopology.steenrodSq_one_steenrodSq_one`: `Sq¹ Sq¹ = 0`.
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace ZMod

/-- The carries of an addition modulo 4: the second binary digit of a sum of residues modulo 4
is the sum of their second digits and of the products of the first digits of all pairs. -/
theorem natCast_val_div_two_sum {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ZMod 4) :
    (((∑ j ∈ s, f j).val / 2 : ℕ) : ZMod 2) =
      ∑ j ∈ s, (((f j).val / 2 : ℕ) : ZMod 2) +
        ∑ a ∈ s, ∑ b ∈ s, if a < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f b) else 0 := by
  have carry : ∀ x y : ZMod 4, (((x + y).val / 2 : ℕ) : ZMod 2) =
      ((x.val / 2 : ℕ) : ZMod 2) + ((y.val / 2 : ℕ) : ZMod 2) +
        ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) x *
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) y := by decide
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hpair : ∑ b ∈ s, (if c < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f c) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f b) else 0) +
        ∑ a ∈ s, (if a < c then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f c) else 0) =
        ∑ j ∈ s, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f c) *
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (fun h : c = j => hc (h ▸ hj)) with h | h
      · rw [if_pos h, if_neg (not_lt_of_gt h), add_zero]
      · rw [if_neg (not_lt_of_gt h), if_pos h, zero_add, mul_comm]
    rw [sum_insert hc, sum_insert hc, sum_insert hc, carry, ih, map_sum, mul_sum, ← hpair]
    simp only [sum_insert hc, lt_irrefl, if_false, zero_add, sum_add_distrib]
    ring

/-- Let `x₀, x₁, …` be residues modulo 4 whose alternating sum is `2 y`, for a residue `y`
modulo 2.  Then `y` plus the sum of the second binary digits of the `x_i` is the sum of the
products of the first binary digits of `x_a` and `x_b` over the pairs `a < b` of the same
parity. -/
theorem add_sum_natCast_val_div_two_eq {m : ℕ} (x : Fin m → ZMod 4) (y : ZMod 2)
    (h : ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • x i = 2 * (y.cast : ZMod 4)) :
    y + ∑ i : Fin m, (((x i).val / 2 : ℕ) : ZMod 2) =
      ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ Even ((a : ℕ) + b) then
        ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0 := by
  have hsplit : ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • x i =
      ∑ i ∈ univ.filter (fun i : Fin m => Even (i : ℕ)), x i -
        ∑ i ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)), x i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => Even (i : ℕ)), sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2.neg_one_pow, one_smul]
    · exact sum_congr rfl fun i hi => by
        rw [(Nat.not_even_iff_odd.1 (mem_filter.1 hi).2).neg_one_pow, neg_one_smul]
  have hB : ∀ (o : ZMod 4) (y : ZMod 2), (((o + 2 * (y.cast : ZMod 4)).val / 2 : ℕ) : ZMod 2) =
      ((o.val / 2 : ℕ) : ZMod 2) + y := by decide
  have hE := natCast_val_div_two_sum (univ.filter (fun i : Fin m => Even (i : ℕ))) x
  have hO := natCast_val_div_two_sum (univ.filter (fun i : Fin m => ¬ Even (i : ℕ))) x
  rw [hsplit, sub_eq_iff_eq_add'] at h
  rw [h, hB, hO] at hE
  have hq : ∑ i : Fin m, (((x i).val / 2 : ℕ) : ZMod 2) =
      ∑ i ∈ univ.filter (fun i : Fin m => Even (i : ℕ)), (((x i).val / 2 : ℕ) : ZMod 2) +
        ∑ i ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)), (((x i).val / 2 : ℕ) : ZMod 2) :=
    (sum_filter_add_sum_filter_not univ (fun i : Fin m => Even (i : ℕ)) _).symm
  have hpairs : (∑ a : Fin m, ∑ b : Fin m, if a < b ∧ Even ((a : ℕ) + b) then
        ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0) =
      (∑ a ∈ univ.filter (fun i : Fin m => Even (i : ℕ)),
        ∑ b ∈ univ.filter (fun i : Fin m => Even (i : ℕ)), if a < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0) +
      ∑ a ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)),
        ∑ b ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)), if a < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0 := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : Even (a : ℕ)
    · simp only [ha, if_true, not_true, if_false, add_zero, Nat.even_add, true_iff]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : Even (b : ℕ) <;> simp [hb]
    · simp only [ha, if_false, not_false_iff, if_true, zero_add, Nat.even_add, false_iff]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : Even (b : ℕ) <;> simp [hb]
  rw [hq, hpairs]
  generalize (∑ a ∈ univ.filter (fun i : Fin m => Even (i : ℕ)),
        ∑ b ∈ univ.filter (fun i : Fin m => Even (i : ℕ)), if a < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0) = DE at hE ⊢
  generalize (∑ a ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)),
        ∑ b ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)), if a < b then
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x a) *
            ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (x b) else 0) = DO at hE ⊢
  generalize (∑ i ∈ univ.filter (fun i : Fin m => Even (i : ℕ)),
    (((x i).val / 2 : ℕ) : ZMod 2)) = sE at hE ⊢
  generalize (∑ i ∈ univ.filter (fun i : Fin m => ¬ Even (i : ℕ)),
    (((x i).val / 2 : ℕ) : ZMod 2)) = sO at hE ⊢
  clear h hq hpairs hsplit
  revert y sE sO DE DO
  decide

end ZMod

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary of singular cochains commutes with a change of coefficients along an additive
map `f`: the coboundary of `f ∘ φ` is `f ∘ δ φ`. -/
theorem singularCoboundary_map_apply {R R' A B F : Type*} [CommRing R] [CommRing R']
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R' B] [FunLike F A B]
    [AddMonoidHomClass F A B] (f : F) (n : ℕ) (φ : singularCochain X A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary R' X B n (fun τ => f (φ τ)) σ = f (singularCoboundary R X A n φ σ) := by
  rw [singularCoboundary_apply, singularCoboundary_apply, map_sum]
  exact sum_congr rfl fun i _ => (map_zsmul _ _ _).symm

section Bockstein

variable {S : Set X} {n : ℕ} {a : singularCochain X (ZMod 4) n}
  {y : singularCochain X (ZMod 2) (n + 1)}

/-- The reduction modulo 2 of a relative cochain with values in `ℤ/4` whose coboundary is twice
a cochain is a relative cocycle. -/
theorem castHom_comp_mem_relativeCocycles (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
    (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)) :
    (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ)) ∈
      relativeCocycles (ZMod 2) X (ZMod 2) S n := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, ?_⟩
  · rw [mem_relativeCochains_iff_forall.1 ha τ hτ, map_zero]
  · funext σ
    have hr : ∀ t : ZMod 2,
      ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (2 * (t.cast : ZMod 4)) = 0 := by decide
    rw [singularCoboundary_map_apply (R := ZMod 4), h, hr]
    rfl

/-- If the coboundary of a relative cochain `a` with values in `ℤ/4` is twice a cochain `y`
modulo 2, then `y` is a relative cocycle. -/
theorem mem_relativeCocycles_of_singularCoboundary_eq_two_mul
    (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
    (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)) :
    y ∈ relativeCocycles (ZMod 2) X (ZMod 2) S (n + 1) := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · have h0 := mem_relativeCochains_iff_forall.1
      (singularCoboundary_mem_relativeCochains_of_mem ha) σ hσ
    rw [h] at h0
    exact (by decide : ∀ t : ZMod 2, 2 * (t.cast : ZMod 4) = 0 → t = 0) (y σ) h0
  · funext ρ
    have h0 : ∑ i : Fin (n + 1 + 2), (-1 : ℤ) ^ (i : ℕ) •
        (2 * ((y ((TopCat.toSSet.obj (TopCat.of X)).δ i ρ)).cast : ZMod 4)) =
          2 * (((0 : ZMod 2)).cast : ZMod 4) := by
      have h1 := congrFun (singularCoboundary_singularCoboundary (R := ZMod 4) n a) ρ
      rw [singularCoboundary_apply] at h1
      simp only [h] at h1
      rw [h1]
      rfl
    have h2 := ZMod.add_sum_natCast_val_div_two_eq _ _ h0
    have hq : ∀ t : ZMod 2, ((((2 * (t.cast : ZMod 4)).val / 2 : ℕ)) : ZMod 2) = t := by decide
    have hr : ∀ t : ZMod 2,
      ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (2 * (t.cast : ZMod 4)) = 0 := by decide
    simp only [hq, hr, zero_mul, ite_self, sum_const_zero, zero_add] at h2
    rw [singularCoboundary_zmod_two]
    exact h2

/-- If the coboundary of a cochain `a` with values in `ℤ/4` is twice a cochain `y` modulo 2,
then on every simplex `σ` the value of `y` plus that of the coboundary of the cochain of the
second binary digits of `a` is the sum of the products of the values of the reduction of `a`
on the faces `δ_i σ` and `δ_j σ`, over the pairs `i < j` of the same parity. -/
theorem add_singularCoboundary_natCast_val_div_two
    (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    y σ + singularCoboundary (ZMod 2) X (ZMod 2) n
        (fun τ => (((a τ).val / 2 : ℕ) : ZMod 2)) σ =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if i < j ∧ Even ((i : ℕ) + j) then
        ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
            (a ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) *
          ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
            (a ((TopCat.toSSet.obj (TopCat.of X)).δ j σ)) else 0 := by
  rw [singularCoboundary_zmod_two]
  exact ZMod.add_sum_natCast_val_div_two_eq _ _
    (by rw [← singularCoboundary_apply (R := ZMod 4)]; exact h σ)

/-- The cochain of the second binary digits of a relative cochain with values in `ℤ/4` is a
relative cochain. -/
theorem natCast_val_div_two_mem_relativeCochains
    (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n) :
    (fun τ => (((a τ).val / 2 : ℕ) : ZMod 2)) ∈ relativeCochains (ZMod 2) X (ZMod 2) S n :=
  mem_relativeCochains_iff_forall.2 fun τ hτ => by
    rw [mem_relativeCochains_iff_forall.1 ha τ hτ]
    rfl

/-- **`Sq¹` is the Bockstein homomorphism** of the coefficient sequence
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`.  Let `a` be a relative cochain of `(X, S)` with values in `ℤ/4` whose
coboundary is `2 y`, the image of a cochain `y` modulo 2 under the multiplication by `2` from
`ℤ/2` to `ℤ/4`.  Then the reduction of `a` modulo 2 and `y` are relative cocycles, and `Sq¹`
sends the class of the reduction of `a` to the class of `y`. -/
theorem steenrodSq_one_mk_castHom (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
    (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)) :
    steenrodSq 1 S rfl (Submodule.Quotient.mk
        ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ),
          castHom_comp_mem_relativeCocycles ha h⟩) =
      Submodule.Quotient.mk
        ⟨y, mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha h⟩ := by
  have hw := natCast_val_div_two_mem_relativeCochains ha
  cases n with
  | zero =>
    rw [steenrodSq_eq_zero_of_lt S rfl (by decide), LinearMap.zero_apply, eq_comm,
      Submodule.Quotient.mk_eq_zero]
    change y ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S 1
    refine mem_relativeCoboundaries_succ_iff.2 ⟨_, hw, ?_⟩
    funext σ
    have h1 := add_singularCoboundary_natCast_val_div_two h σ
    have h2 : ∀ i j : Fin 2, ¬ (i < j ∧ Even ((i : ℕ) + j)) := by decide
    simp only [h2, if_false, sum_const_zero] at h1
    exact (CharTwo.add_eq_zero.1 h1).symm
  | succ k =>
    rw [steenrodSq_mk, Submodule.Quotient.eq]
    change cochainCupI k (k + 1) (k + 1) (k + 2)
        (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ))
        (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ)) - y ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S (k + 2)
    refine mem_relativeCoboundaries_succ_iff.2 ⟨_, hw, ?_⟩
    funext σ
    have h1 := add_singularCoboundary_natCast_val_div_two h σ
    rw [Pi.sub_apply, cochainCupI_succ_succ_self, ← h1]
    ring

end Bockstein

/-- **`Sq¹` is the Bockstein homomorphism**, on every class.  Every class `c` of
`Hⁿ(X, S; ℤ/2)` is the class of the reduction modulo 2 of a relative cochain `a` with values in
`ℤ/4` whose coboundary is `2 y` for a cochain `y` modulo 2; for every such `a` and `y`, the
class `Sq¹ c` is the class of `y`. -/
theorem exists_steenrodSq_one_eq (S : Set X) (n : ℕ)
    (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    ∃ (a : singularCochain X (ZMod 4) n) (ha : a ∈ relativeCochains (ZMod 4) X (ZMod 4) S n)
      (y : singularCochain X (ZMod 2) (n + 1))
      (h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n a σ = 2 * ((y σ).cast : ZMod 4)),
      c = Submodule.Quotient.mk
          ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ),
            castHom_comp_mem_relativeCocycles ha h⟩ ∧
        steenrodSq 1 S rfl c = Submodule.Quotient.mk
          ⟨y, mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha h⟩ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hr : ∀ t : ZMod 2,
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (t.cast : ZMod 4) = t := by decide
  have hred : (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
      ((u τ).cast : ZMod 4)) = u := funext fun τ => hr (u τ)
  have ha : (fun τ => ((u τ).cast : ZMod 4)) ∈ relativeCochains (ZMod 4) X (ZMod 4) S n :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      rw [mem_relativeCochains_iff_forall.1 (mem_relativeCocycles_iff.1 hu).1 τ hτ]
      rfl
  have h : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n (fun τ => ((u τ).cast : ZMod 4)) σ =
      2 * (((((singularCoboundary (ZMod 4) X (ZMod 4) n
        (fun τ => ((u τ).cast : ZMod 4)) σ).val / 2 : ℕ) : ZMod 2)).cast : ZMod 4) := by
    intro σ
    have h0 := singularCoboundary_map_apply (R := ZMod 4) (R' := ZMod 2)
      (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) n (fun τ => ((u τ).cast : ZMod 4)) σ
    rw [hred, (mem_relativeCocycles_iff.1 hu).2] at h0
    have hd : ∀ t : ZMod 4, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) t = 0 →
      t = 2 * ((((t.val / 2 : ℕ) : ZMod 2)).cast : ZMod 4) := by decide
    exact hd _ h0.symm
  refine ⟨_, ha, _, h, ?_, ?_⟩
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hred.symm)
  · rw [← steenrodSq_one_mk_castHom ha h]
    exact congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext hred.symm))

/-- **`Sq¹ Sq¹ = 0`**.  A class modulo 2 is the reduction of an integral cochain `A` whose
coboundary is `2 Y` for an integral cocycle `Y`; the square `Sq¹` of the class is the class of
the reduction of `Y`, and the square `Sq¹` of that is the class of the reduction of half of the
coboundary of `Y`, which is zero. -/
theorem steenrodSq_one_steenrodSq_one (S : Set X) {n m l : ℕ} (h : n + 1 = m) (h' : m + 1 = l)
    (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    steenrodSq 1 S h' (steenrodSq 1 S h c) = 0 := by
  subst h h'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hr : ∀ t : ℤ, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (Int.castRingHom (ZMod 4) t) =
      Int.castRingHom (ZMod 2) t := fun t => map_intCast _ t
  have key : ∀ t : ℤ, Int.castRingHom (ZMod 4) (2 * t) =
      2 * ((Int.castRingHom (ZMod 2) t).cast : ZMod 4) := by
    intro t
    have hd : ∀ w : ZMod 4,
      2 * w = 2 * ((ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) w).cast : ZMod 4) := by decide
    rw [← hr, map_mul]
    exact hd _
  -- the integral lift `A` of `u`, and half of its coboundary
  have hA : ∃ A : singularCochain X ℤ n, A ∈ relativeCochains ℤ X ℤ S n ∧
      ∀ τ, Int.castRingHom (ZMod 2) (A τ) = u τ := by
    refine ⟨fun τ => ((u τ).val : ℤ), mem_relativeCochains_iff_forall.2 fun τ hτ => ?_,
      fun τ => ?_⟩
    · rw [mem_relativeCochains_iff_forall.1 (mem_relativeCocycles_iff.1 hu).1 τ hτ]
      rfl
    · simp
  obtain ⟨A, hA, hAu⟩ := hA
  have hY : ∃ Y : singularCochain X ℤ (n + 1),
      ∀ σ, singularCoboundary ℤ X ℤ n A σ = 2 * Y σ := by
    refine ⟨fun σ => singularCoboundary ℤ X ℤ n A σ / 2, fun σ => ?_⟩
    have h0 := singularCoboundary_map_apply (R := ℤ) (R' := ZMod 2) (Int.castRingHom (ZMod 2))
      n A σ
    rw [show (fun τ => Int.castRingHom (ZMod 2) (A τ)) = u from funext hAu,
      (mem_relativeCocycles_iff.1 hu).2] at h0
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0.symm)).symm
  obtain ⟨Y, hY⟩ := hY
  have hYrel : Y ∈ relativeCochains ℤ X ℤ S (n + 1) :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      have h0 := mem_relativeCochains_iff_forall.1
        (singularCoboundary_mem_relativeCochains_of_mem hA) σ hσ
      rw [hY] at h0
      exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
  have hYcocycle : ∀ ρ, singularCoboundary ℤ X ℤ (n + 1) Y ρ = 0 := by
    intro ρ
    have h0 := congrFun (singularCoboundary_singularCoboundary (R := ℤ) n A) ρ
    rw [show singularCoboundary ℤ X ℤ n A = (2 : ℤ) • Y from funext fun σ => by
      rw [hY, Pi.smul_apply, smul_eq_mul], map_smul, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
  -- the two cochains with values in `ℤ/4`
  have ha : (fun τ => Int.castRingHom (ZMod 4) (A τ)) ∈
      relativeCochains (ZMod 4) X (ZMod 4) S n :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      rw [mem_relativeCochains_iff_forall.1 hA τ hτ, map_zero]
  have hay : ∀ σ, singularCoboundary (ZMod 4) X (ZMod 4) n
      (fun τ => Int.castRingHom (ZMod 4) (A τ)) σ =
        2 * ((Int.castRingHom (ZMod 2) (Y σ)).cast : ZMod 4) := fun σ => by
    rw [singularCoboundary_map_apply (R := ℤ), hY, key]
  have ha' : (fun σ => Int.castRingHom (ZMod 4) (Y σ)) ∈
      relativeCochains (ZMod 4) X (ZMod 4) S (n + 1) :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [mem_relativeCochains_iff_forall.1 hYrel σ hσ, map_zero]
  have hay' : ∀ ρ, singularCoboundary (ZMod 4) X (ZMod 4) (n + 1)
      (fun σ => Int.castRingHom (ZMod 4) (Y σ)) ρ =
        2 * (((0 : singularCochain X (ZMod 2) (n + 1 + 1)) ρ).cast : ZMod 4) := fun ρ => by
    rw [singularCoboundary_map_apply (R := ℤ), hYcocycle, map_zero]
    rfl
  have h1 := steenrodSq_one_mk_castHom ha hay
  have h2 := steenrodSq_one_mk_castHom ha' hay'
  have e1 : (Submodule.Quotient.mk ⟨u, hu⟩ : relativeCohomology (ZMod 2) X (ZMod 2) S n) =
      Submodule.Quotient.mk ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
        (Int.castRingHom (ZMod 4) (A τ)), castHom_comp_mem_relativeCocycles ha hay⟩ :=
    congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun τ => ((hr (A τ)).trans (hAu τ)).symm))
  have e2 : (Submodule.Quotient.mk ⟨fun σ => Int.castRingHom (ZMod 2) (Y σ),
        mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha hay⟩ :
        relativeCohomology (ZMod 2) X (ZMod 2) S (n + 1)) =
      Submodule.Quotient.mk ⟨fun σ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
        (Int.castRingHom (ZMod 4) (Y σ)), castHom_comp_mem_relativeCocycles ha' hay'⟩ :=
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => (hr (Y σ)).symm))
  rw [e1, h1, e2, h2]
  exact Submodule.Quotient.mk_zero _

end AlgebraicTopology
