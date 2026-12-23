/-
The second adjunction of Rouquier's 2-category `Ā′` can be eliminated: its unit and counit are
2-morphisms of Rouquier's 2-category `A`.
-/
import Canon.Lemmas.KacMoody.BarPrime
import Canon.Lemmas.KacMoody.Brundan.CalcLeft

/-!
# Elimination of the second adjunction

In Rouquier's 2-category `Ā′` the unit `η^l` and the counit `ε^l` of the second adjunction are equal
to the candidates `η̂` and `ε̃`, which are written in the generators of Rouquier's 2-category `A`.
So a diagram of `Ā′` is equal to a span of diagrams of `A`: the one in which every `η^l` is replaced
by `η̂` and every `ε^l` by `ε̃`.

The candidates are the cups and caps of the library's proof of Brundan's theorem
(`KacMoody.imgUA`), with the signs `(-1)^{⟨h_i, λ⟩ + 1}` as bubble parameters
(`ComplementaryLemmas.BarPrime.imgUA_lunit_eq_unitHat`,
`ComplementaryLemmas.BarPrime.imgUA_lcounit_eq_counitTilde`).
-/

universe u v w

open PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ)

/-- The signs `(-1)^{⟨h_i, λ⟩ + 1}` of the candidate unit and counit, as bubble parameters. -/
def signs : X → I → kˣ := fun lam i => (-1) ^ (h i lam + 1)

variable {h} in
/-- The signs over a weight with `⟨h_i, λ⟩ ≥ 0`. -/
theorem signs_of_nonneg {lam : X} {i : I} (hd : 0 ≤ h i lam) :
    (signs k h lam i : k) = (-1) ^ ((h i lam).toNat + 1) := by
  have e : h i lam + 1 = (((h i lam).toNat + 1 : ℕ) : ℤ) := by omega
  rw [signs, e, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable {h} in
/-- The signs over a weight with `⟨h_i, λ⟩ ≤ 0`. -/
theorem signs_of_nonpos {lam : X} {i : I} (hd : h i lam ≤ 0) :
    (signs k h lam i : k) = (-1) ^ ((-h i lam).toNat + 1) := by
  have e : h i lam + 1 = -(((-h i lam).toNat + 1 : ℕ) : ℤ) + 2 := by omega
  have e2 : ((-1 : kˣ) ^ (2 : ℤ)) = 1 := by norm_num
  rw [signs, e, zpow_add, e2, mul_one, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable {k h} in
/-- The signs are their own inverses. -/
theorem signs_inv (lam : X) (i : I) : (signs k h lam i)⁻¹ = signs k h lam i := by
  rw [signs, ← inv_zpow, inv_neg, inv_one]

/-- The candidate unit `η̂_{i,λ}` is the image of the cup `η'_{i,λ}` of Khovanov and Lauda for
the bubble parameters `(-1)^{⟨h_i, λ⟩ + 1}`. -/
theorem imgUA_lunit_eq_unitHat (i : I) (lam : X) :
    imgUA k α h (signs k h) (Gen.lunit i lam) = unitHat k α h lam i := by
  by_cases hd : 0 < h i lam
  · rw [imgUA_lunit_of_pos i lam hd, unitHat, dif_pos hd, signs_of_nonneg k hd.le]
  · rw [imgUA_lunit_of_nonpos i lam (not_lt.1 hd), unitHat, dif_neg hd,
      signs_of_nonpos k (not_lt.1 hd), ← neg_smul, pow_succ, mul_neg, mul_one, neg_neg]

/-- The candidate counit `ε̃_{i,λ}` is the image of the cap `ε'_{i,λ}` of Khovanov and Lauda for
the bubble parameters `(-1)^{⟨h_i, λ⟩ + 1}`. -/
theorem imgUA_lcounit_eq_counitTilde (i : I) (lam : X) :
    imgUA k α h (signs k h) (Gen.lcounit i lam) = counitTilde k α h lam i := by
  by_cases hd : h i lam < 0
  · rw [imgUA_lcounit_of_neg i lam hd, counitTilde, dif_pos hd, signs_inv,
      signs_of_nonpos k hd.le]
  · rw [imgUA_lcounit_of_nonneg i lam (not_lt.1 hd), counitTilde, dif_neg hd, signs_inv,
      signs_of_nonneg k (not_lt.1 hd)]

/-- The assignment on the generators of `Ā′` that keeps the generators of `A` and replaces the
unit `η^l` by the candidate `η̂` and the counit `ε^l` by the candidate `ε̃`. -/
noncomputable def elim : Gen I X (BarGen h) → PreCell k (Letter I) (Gen I X (InvGen h)) :=
  Gen.substEx (Sum.elim (fun e => FreeAlgebra.ι k ([], Gen.extra e, []))
    fun e => imgUA k α h (signs k h) (Gen.extra e))

/-- The replacement respects the words of the generators. -/
theorem elim_mem_cells (g : Gen I X (BarGen h)) :
    elim k α h g ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (Gen.reg (barReg h) g) (Gen.dom (barDom h) g) (Gen.cod (barCod h) g) := by
  refine substEx_mem_cells _ (fun e => ?_) g
  rcases e with e | e
  · exact ι_mem_cells_invGen h (Gen.extra e)
  · exact imgUA_mem_cells k α h (signs k h) (Gen.extra e)

variable {k α h}

/-- The replacement keeps the diagrams of `A`. -/
theorem subst_elim_mapEx_inl (m : PreCell k (Letter I) (Gen I X (InvGen h))) :
    subst (elim k α h) (mapEx k Sum.inl m) = m := by
  have e : (subst (elim k α h)).comp (mapEx k Sum.inl) = AlgHom.id k _ := by
    apply FreeAlgebra.hom_ext
    funext l
    obtain ⟨u, g, v⟩ := l
    rcases g with p | p | p | p | e <;>
      simp [elim, Gen.substEx, Gen.mapEx, Gen.extra]
  exact DFunLike.congr_fun e m

/-- On the diagrams made of dots, crossings and the units and counits of the two adjunctions,
the replacement is the substitution of the library's proof of Brundan's theorem. -/
theorem subst_elim_mapEx_inr (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    subst (elim k α h) (mapEx k Sum.inr m) = subst (imgUA k α h (signs k h)) m := by
  have e : (subst (elim k α h)).comp (mapEx k Sum.inr) = subst (imgUA k α h (signs k h)) := by
    rw [imgUA_eq_substEx]
    apply FreeAlgebra.hom_ext
    funext l
    obtain ⟨u, g, v⟩ := l
    rcases g with p | p | p | p | e <;>
      simp [elim, Gen.substEx, Gen.mapEx]
  exact DFunLike.congr_fun e m

section Letters

variable (h) (i : I)

/-- The unit of the letter `E_i` is `η_i`. -/
theorem unitOf_E : Gen.unitOf h ((1 : ℤˣ), i) = Gen.unit i :=
  funext fun _ => if_pos rfl

/-- The unit of the letter `F_i` is `η^l_i`. -/
theorem unitOf_F : Gen.unitOf h ((-1 : ℤˣ), i) = Gen.unitL h i :=
  funext fun _ => if_neg (show (-1 : ℤˣ) ≠ 1 by decide)

/-- The counit of the letter `E_i` is `ε_i`. -/
theorem counitOf_E : Gen.counitOf h ((1 : ℤˣ), i) = Gen.counit i :=
  funext fun _ => if_pos rfl

/-- The counit of the letter `F_i` is `ε^l_i`. -/
theorem counitOf_F : Gen.counitOf h ((-1 : ℤˣ), i) = Gen.counitL h i :=
  funext fun _ => if_neg (show (-1 : ℤˣ) ≠ 1 by decide)

end Letters

section Generators

variable (lam : X) (u : List (Letter I)) (i j : I) (v : List (Letter I))

/-- The replacement keeps crossings. -/
theorem subst_elim_gen_cross :
    subst (elim k α h) (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross i j) v :=
  subst_substEx_gen_cross _ lam u i j v

/-- The replacement keeps the units of the first adjunction. -/
theorem subst_elim_gen_unit :
    subst (elim k α h) (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v :=
  subst_substEx_gen_unit _ lam u i v

/-- The replacement keeps the counits of the first adjunction. -/
theorem subst_elim_gen_counit :
    subst (elim k α h) (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.counit i) v :=
  subst_substEx_gen_counit _ lam u i v

/-- The replacement sends a unit of the second adjunction to the candidate unit. -/
theorem subst_elim_gen_unitL :
    subst (elim k α h) (gen k α lam u (Gen.unitL h i) v) =
      whisk k u v (imgUA k α h (signs k h) (Gen.lunit i (wordAct (act α) v lam))) :=
  subst_ι _ _

/-- The replacement sends a counit of the second adjunction to the candidate counit. -/
theorem subst_elim_gen_counitL :
    subst (elim k α h) (gen k α lam u (Gen.counitL h i) v) =
      whisk k u v (imgUA k α h (signs k h) (Gen.lcounit i (wordAct (act α) v lam))) :=
  subst_ι _ _

end Generators

end ComplementaryLemmas.BarPrime
