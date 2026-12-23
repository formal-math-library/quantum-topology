/-
Unbiased semistrict symmetric monoidal bicategories are Crans semistrict.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Blocks

/-!
# Unbiased semistrict symmetric monoidal bicategories are Crans semistrict

In the symmetric monoidal bicategory of an unbiased semistrict structure the braiding with the
unit object and the hexagonators with a unit argument are identities, because the unit is the
tensor product of an empty block.

* `ComplementaryLemmas.UnbiasedStrings.hexR_boundary`, `hexS_boundary`: the hexagonators have the same
  source and target as the cells `(X^{σ,σ'})⁻¹` to which they are pinned.
* `ComplementaryLemmas.UnbiasedStrings.isCransSemistrict`: the structure is Crans semistrict.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedStrings

/-- `τ ⊔ 1`: the exchange of the first two of three letters. -/
abbrev swapLeft : Equiv.Perm (Fin 3) :=
  (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))

/-- `1 ⊔ τ`: the exchange of the last two of three letters. -/
abbrev swapRight : Equiv.Perm (Fin 3) :=
  (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S} {ν : TwoUnitors U} [Bicategory.Strict M]

/-- The unit and two letters as blocks. -/
theorem blockWord_unit₁ (hM : IsGrayMonoid S π ν) (x y : M) : ![U.unit, x, y] =
    blockWord S U ![0, 1, 1] fun i => ![x, y] (Fin.cast (by decide) i) := by
  refine funext fun j => ?_
  fin_cases j
  · rfl
  · exact (hM.tensorObj_unit_right x).symm
  · exact (hM.tensorObj_unit_right y).symm

/-- Two letters around the unit as blocks. -/
theorem blockWord_unit₂ (hM : IsGrayMonoid S π ν) (x y : M) : ![x, U.unit, y] =
    blockWord S U ![1, 0, 1] fun i => ![x, y] (Fin.cast (by decide) i) := by
  refine funext fun j => ?_
  fin_cases j
  · exact (hM.tensorObj_unit_right x).symm
  · rfl
  · exact (hM.tensorObj_unit_right y).symm

/-- Two letters and the unit as blocks. -/
theorem blockWord_unit₃ (hM : IsGrayMonoid S π ν) (x y : M) : ![x, y, U.unit] =
    blockWord S U ![1, 1, 0] fun i => ![x, y] (Fin.cast (by decide) i) := by
  refine funext fun j => ?_
  fin_cases j
  · exact (hM.tensorObj_unit_right x).symm
  · exact (hM.tensorObj_unit_right y).symm
  · rfl

variable (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

variable [IsNormal E]

/-- `X^{σ,σ'}` is an identity if `σ` or `σ'` moves no letter, only empty blocks. -/
theorem isId_X_of_blocks {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n))
    (x : Fin (∑ i, m i) → M) {y : Fin n → M} (hy : y = blockWord S U m x)
    (h : Equiv.Perm.blockSlotMap m σ (fun _ => 1) = 1 ∨ blockSecond m σ σ' = 1) :
    ∃ e, (E.X σ σ' y).hom = eqToHom e := by
  subst hy
  refine isId_X_blocks E m σ σ' x ?_
  rcases h with h | h
  · rw [h]
    exact isId_X_left E _ _
  · rw [h]
    exact isId_X_right E _ _

/-- `X^{τ ⊔ 1, 1 ⊔ τ}` is an identity if one of the letters is the unit. -/
theorem isId_X_swapLeft (x y : M) :
    (∃ e, (E.X swapLeft swapRight ![U.unit, x, y]).hom = eqToHom e) ∧
      (∃ e, (E.X swapLeft swapRight ![x, U.unit, y]).hom = eqToHom e) ∧
      ∃ e, (E.X swapLeft swapRight ![x, y, U.unit]).hom = eqToHom e :=
  ⟨isId_X_of_blocks E _ _ _ _ (blockWord_unit₁ E.isGrayMonoid x y) (by decide),
    isId_X_of_blocks E _ _ _ _ (blockWord_unit₂ E.isGrayMonoid x y) (by decide),
    isId_X_of_blocks E _ _ _ _ (blockWord_unit₃ E.isGrayMonoid x y) (by decide)⟩

/-- `X^{1 ⊔ τ, τ ⊔ 1}` is an identity if one of the letters is the unit. -/
theorem isId_X_swapRight (x y : M) :
    (∃ e, (E.X swapRight swapLeft ![U.unit, x, y]).hom = eqToHom e) ∧
      (∃ e, (E.X swapRight swapLeft ![x, U.unit, y]).hom = eqToHom e) ∧
      ∃ e, (E.X swapRight swapLeft ![x, y, U.unit]).hom = eqToHom e :=
  ⟨isId_X_of_blocks E _ _ _ _ (blockWord_unit₁ E.isGrayMonoid x y) (by decide),
    isId_X_of_blocks E _ _ _ _ (blockWord_unit₂ E.isGrayMonoid x y) (by decide),
    isId_X_of_blocks E _ _ _ _ (blockWord_unit₃ E.isGrayMonoid x y) (by decide)⟩

omit [Bicategory.Strict M] in
/-- A 1-cell that agrees with an identity is an identification of its ends. -/
theorem exists_eqToHom_of_heq {a b c : M} (ha : a = c) (hb : b = c) {f : a ⟶ b} (h : f ≍ 𝟙 c) :
    ∃ e, f = eqToHom e := by
  subst ha hb; exact ⟨rfl, eq_of_heq h⟩

/-- `x ⊗ y` as the tensor product of a word. -/
theorem tensorPow_two (hM : IsGrayMonoid S π ν) (x y : M) :
    S.tensorObj x y = tensorPow S U ![x, y] :=
  congrArg (S.tensorObj x) (hM.tensorObj_unit_right y).symm

/-- `x ⊗ (y ⊗ z)` as the tensor product of a word. -/
theorem tensorPow_three (hM : IsGrayMonoid S π ν) (x y z : M) :
    S.tensorObj x (S.tensorObj y z) = tensorPow S U ![x, y, z] :=
  congrArg (S.tensorObj x) (tensorPow_two hM y z)

/-- `β^τ ⊗ 1 = β^{τ ⊔ 1}`. -/
theorem braid_swapLeft (x y z : M) {b : S.tensorObj x y ⟶ S.tensorObj y x}
    (hb : b ≍ E.braid (Equiv.swap 0 1) ![x, y]) :
    S.tensorHom b (𝟙 z) ≍ E.braid swapLeft ![x, y, z] := by
  have h₁ : (fun i : Fin 2 => ![x, y, z] (Fin.castAdd 1 i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have h₂ : tensorPow S U (fun i : Fin 1 => ![x, y, z] (Fin.natAdd 2 i)) = z :=
    E.isGrayMonoid.tensorObj_unit_right z
  refine HEq.trans ?_ (E.braid_sum_right (n := 2) (k := 1) (Equiv.swap 0 1) ![x, y, z]).symm
  rw [h₁, h₂]
  exact tensorHom_heq (tensorPow_two E.isGrayMonoid x y) (tensorPow_two E.isGrayMonoid y x) rfl rfl
    hb HEq.rfl

/-- `1 ⊗ β^τ = β^{1 ⊔ τ}`. -/
theorem braid_swapRight (x y z : M) {b : S.tensorObj y z ⟶ S.tensorObj z y}
    (hb : b ≍ E.braid (Equiv.swap 0 1) ![y, z]) :
    S.tensorHom (𝟙 x) b ≍ E.braid swapRight ![x, y, z] := by
  have h₁ : (fun i : Fin 2 => ![x, y, z] (Fin.natAdd 1 i)) = ![y, z] := by
    funext i; fin_cases i <;> rfl
  have h₂ : tensorPow S U (fun i : Fin 1 => ![x, y, z] (Fin.castAdd 2 i)) = x :=
    E.isGrayMonoid.tensorObj_unit_right x
  refine HEq.trans ?_ (E.braid_sum_left (k := 1) (n := 2) (Equiv.swap 0 1) ![x, y, z]).symm
  rw [h₁, h₂]
  exact tensorHom_heq rfl rfl (tensorPow_two E.isGrayMonoid y z) (tensorPow_two E.isGrayMonoid z y)
    HEq.rfl hb

/-- `β^σ` depends only on the values of the permutation and on the letters. -/
private theorem braid_heq_of_val (F : UnbiasedSemistrictSymmetricMonoidal S π ν) {k k' : ℕ}
    (h : k = k') (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin k')) (x : Fin k → M)
    (y : Fin k' → M) (hσ : ∀ i, (σ i : ℕ) = (τ (Fin.cast h i) : ℕ))
    (hx : ∀ i, x i = y (Fin.cast h i)) : F.braid σ x ≍ F.braid τ y := by
  subst h
  obtain rfl : σ = τ := Equiv.ext fun i => Fin.ext (hσ i)
  obtain rfl : x = y := funext fun i => hx i
  exact HEq.rfl

/-- `β^τ` at `(x, y ⊗ z)` moves `x` past `y` and `z`. -/
theorem braid_oneTwo (x y z : M) : E.braid (Equiv.swap 0 1) ![x, S.tensorObj y z] ≍
    E.braid (swapLeft * swapRight) ![x, y, z] := by
  have h : ![x, S.tensorObj y z] =
      blockWord S U ![1, 2] fun i => ![x, y, z] (Fin.cast (by decide) i) := by
    refine funext fun j => ?_
    fin_cases j
    · exact (E.isGrayMonoid.tensorObj_unit_right x).symm
    · exact tensorPow_two E.isGrayMonoid y z
  rw [h]
  exact (braid_blocks E _ _ _).trans
    (braid_heq_of_val E (by decide) _ _ _ _ (by decide) fun _ => rfl)

/-- `β^τ` at `(x ⊗ y, z)` moves `x` and `y` past `z`. -/
theorem braid_twoOne (x y z : M) : E.braid (Equiv.swap 0 1) ![S.tensorObj x y, z] ≍
    E.braid (swapRight * swapLeft) ![x, y, z] := by
  have h : ![S.tensorObj x y, z] =
      blockWord S U ![2, 1] fun i => ![x, y, z] (Fin.cast (by decide) i) := by
    refine funext fun j => ?_
    fin_cases j
    · exact tensorPow_two E.isGrayMonoid x y
    · exact (E.isGrayMonoid.tensorObj_unit_right z).symm
  rw [h]
  exact (braid_blocks E _ _ _).trans
    (braid_heq_of_val E (by decide) _ _ _ _ (by decide) fun _ => rfl)

section Bicat

variable {hπ : π.Associahedron} {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  (hb : ∀ x y, Sm.braiding.bApp x y ≍ E.braid (Equiv.swap 0 1) ![x, y])
include hb

/-- The source and target of the hexagonator `R` are those of `(X^{τ ⊔ 1, 1 ⊔ τ})⁻¹`. -/
theorem hexR_boundary (x y z : M) :
    (S.assocApp x y z ≫ Sm.braiding.bApp x (S.tensorObj y z) ≫ S.assocApp y z x ≍
      E.braid (swapLeft * swapRight) ![x, y, z]) ∧
    (S.tensorHom (Sm.braiding.bApp x y) (𝟙 z) ≫ S.assocApp y x z ≫
        S.tensorHom (𝟙 y) (Sm.braiding.bApp x z) ≍
      E.braid swapLeft ![x, y, z] ≫ E.braid swapRight (![x, y, z] ∘ swapLeft)) := by
  have hM := E.isGrayMonoid
  constructor
  · rw [hM.assocApp, hM.assocApp]
    exact (eqToHom_comp_comp_heq _ _ _).trans ((hb x _).trans (braid_oneTwo E x y z))
  · have hw : ![x, y, z] ∘ swapLeft = ![y, x, z] := by
      funext i; fin_cases i <;> rfl
    rw [hM.assocApp]
    refine comp_heq ((hM.tensorObj_assoc x y z).trans (tensorPow_three hM x y z)) ?_ ?_
      (braid_swapLeft E x y z (hb x y)) ?_
    · exact (hM.tensorObj_assoc y x z).trans ((tensorPow_three hM y x z).trans (by rw [hw]))
    · exact (tensorPow_three hM y z x).trans (congrArg _ (by funext i; fin_cases i <;> rfl))
    · exact (eqToHom_comp_heq _ _).trans ((braid_swapRight E y x z (hb x z)).trans (by rw [hw]))

/-- The source and target of the hexagonator `S` are those of `(X^{1 ⊔ τ, τ ⊔ 1})⁻¹`. -/
theorem hexS_boundary (x y z : M) :
    (S.assocInvApp x y z ≫ Sm.braiding.bApp (S.tensorObj x y) z ≫ S.assocInvApp z x y ≍
      E.braid (swapRight * swapLeft) ![x, y, z]) ∧
    (S.tensorHom (𝟙 x) (Sm.braiding.bApp y z) ≫ S.assocInvApp x z y ≫
        S.tensorHom (Sm.braiding.bApp x z) (𝟙 y) ≍
      E.braid swapRight ![x, y, z] ≫ E.braid swapLeft (![x, y, z] ∘ swapRight)) := by
  have hM := E.isGrayMonoid
  constructor
  · rw [hM.assocInvApp, hM.assocInvApp]
    exact (eqToHom_comp_comp_heq _ _ _).trans ((hb _ z).trans (braid_twoOne E x y z))
  · have hw : ![x, y, z] ∘ swapRight = ![x, z, y] := by
      funext i; fin_cases i <;> rfl
    rw [hM.assocInvApp]
    refine comp_heq (tensorPow_three hM x y z) ?_ ?_ (braid_swapRight E x y z (hb y z)) ?_
    · exact (tensorPow_three hM x z y).trans (by rw [hw])
    · exact (hM.tensorObj_assoc z x y).trans ((tensorPow_three hM z x y).trans
        (congrArg _ (by funext i; fin_cases i <;> rfl)))
    · exact (eqToHom_comp_heq _ _).trans ((braid_swapLeft E x z y (hb x z)).trans (by rw [hw]))

variable
  (hR : ∀ x y z, (Sm.hexagonators.hexR x y z).hom ≍ (E.X swapLeft swapRight ![x, y, z]).inv)
  (hS : ∀ x y z, (Sm.hexagonators.hexS x y z).hom ≍ (E.X swapRight swapLeft ![x, y, z]).inv)

include hR in
/-- The hexagonator `R` is an identity where `X^{τ ⊔ 1, 1 ⊔ τ}` is one. -/
theorem isId_hexR {x y z : M} (h : ∃ e, (E.X swapLeft swapRight ![x, y, z]).hom = eqToHom e) :
    ∃ e, Sm.hexagonators.hexR x y z = eqToIso e := by
  have hM := E.isGrayMonoid
  obtain ⟨e, he⟩ := isId_of_heq ((hM.tensorObj_assoc x y z).trans (tensorPow_three hM x y z))
    ((tensorPow_three hM y z x).trans (congrArg _ (by funext i; fin_cases i <;> rfl)))
    (hexR_boundary E hb x y z).1 (hexR_boundary E hb x y z).2 (hR x y z) (exists_inv_eqToHom h)
  exact ⟨e, Iso.ext he⟩

include hS in
/-- The hexagonator `S` is an identity where `X^{1 ⊔ τ, τ ⊔ 1}` is one. -/
theorem isId_hexS {x y z : M} (h : ∃ e, (E.X swapRight swapLeft ![x, y, z]).hom = eqToHom e) :
    ∃ e, Sm.hexagonators.hexS x y z = eqToIso e := by
  have hM := E.isGrayMonoid
  obtain ⟨e, he⟩ := isId_of_heq (tensorPow_three hM x y z)
    ((hM.tensorObj_assoc z x y).trans ((tensorPow_three hM z x y).trans
      (congrArg _ (by funext i; fin_cases i <;> rfl))))
    (hexS_boundary E hb x y z).1 (hexS_boundary E hb x y z).2 (hS x y z) (exists_inv_eqToHom h)
  exact ⟨e, Iso.ext he⟩

/-- The braiding with the unit object is an identity. -/
theorem isId_bApp_unit (x : M) :
    (∃ e, Sm.braiding.bApp U.unit x = eqToHom e) ∧
      ∃ e, Sm.braiding.bApp x U.unit = eqToHom e := by
  have hM := E.isGrayMonoid
  have h (m : Fin 2 → ℕ) (w : Fin (∑ i, m i) → M) {a b : M} (hw : ![a, b] = blockWord S U m w)
      (hm : Equiv.Perm.blockSlotMap m (Equiv.swap 0 1) (fun _ => 1) = 1)
      (hab : S.tensorObj b a = S.tensorObj a b) :
      ∃ e, Sm.braiding.bApp a b = eqToHom e := by
    have ha := (tensorPow_two hM a b).trans ((congrArg _ hw).trans (tensorPow_blockWord hM m w))
    have hb := (hb a b).trans ((congr_arg_heq _ hw).trans (braid_blocks E m _ w))
    rw [hm, braid_one] at hb
    exact exists_eqToHom_of_heq ha (hab.trans ha) hb
  refine ⟨h ![0, 1] (fun _ => x) (funext fun j => ?_) (by decide) ?_,
    h ![1, 0] (fun _ => x) (funext fun j => ?_) (by decide) ?_⟩
  · fin_cases j
    · rfl
    · exact (hM.tensorObj_unit_right x).symm
  · rw [hM.tensorObj_unit_left, hM.tensorObj_unit_right]
  · fin_cases j
    · exact (hM.tensorObj_unit_right x).symm
    · rfl
  · rw [hM.tensorObj_unit_left, hM.tensorObj_unit_right]

include hR hS in
/-- Lemma 2.36: an unbiased semistrict symmetric monoidal bicategory is Crans semistrict if `X^e` is
an identity on the empty word. -/
theorem isCransSemistrict : IsCransSemistrict Sm where
  isGrayMonoid := E.isGrayMonoid
  bApp_unit_left x := (isId_bApp_unit E hb x).1
  bApp_unit_right x := (isId_bApp_unit E hb x).2
  hexR_unit₁ x y := isId_hexR E hb hR (isId_X_swapLeft E x y).1
  hexR_unit₂ x y := isId_hexR E hb hR (isId_X_swapLeft E x y).2.1
  hexR_unit₃ x y := isId_hexR E hb hR (isId_X_swapLeft E x y).2.2
  hexS_unit₁ x y := isId_hexS E hb hS (isId_X_swapRight E x y).1
  hexS_unit₂ x y := isId_hexS E hb hS (isId_X_swapRight E x y).2.1
  hexS_unit₃ x y := isId_hexS E hb hS (isId_X_swapRight E x y).2.2

end Bicat

end ComplementaryLemmas.UnbiasedStrings
