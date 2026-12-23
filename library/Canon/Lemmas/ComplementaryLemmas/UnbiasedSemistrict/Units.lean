/-
The operations of an unbiased semistrict symmetric monoidal 2-category at identity permutations.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Basic
import Canon.Lemmas.Bicategory.GrayMonoidAxioms

/-!
# Identity permutations in an unbiased semistrict symmetric monoidal 2-category

The structure asks that `β^e` is an identity on the empty word. Then it is one on every word. If
`X^e` is an identity on the empty word, it is one on every word as well, and so are `X^{e,σ}` and
`X^{σ,e}`.

* `ComplementaryLemmas.UnbiasedStrings.braid_one`, `isId_Xe`: `β^e` and `X^e`.
* `ComplementaryLemmas.UnbiasedStrings.isId_X_left`, `isId_X_right`: `X^{e,σ}` and `X^{σ,e}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedStrings

variable {M : Type u} [Bicategory.{w, v} M]

/-- A 2-cell that agrees with an identity, boundaries included, is an identity. -/
theorem isId_of_heq {a b a' b' : M} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : f ≍ f') (hg : g ≍ g') {η : f ⟶ g} {θ : f' ⟶ g'} (h : η ≍ θ)
    (hθ : ∃ e, θ = eqToHom e) : ∃ e, η = eqToHom e := by
  subst ha hb; cases hf; cases hg; cases h; exact hθ

/-- A 2-cell whose composite with an identity is an identity is an identity. -/
theorem isId_of_comp_isId {a b : M} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : ∃ e, η = eqToHom e) (h : ∃ e, η ≫ θ = eqToHom e) : ∃ e, θ = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := hη
  simpa using h

/-- A 2-cell whose composite with an identity is an identity is an identity. -/
theorem isId_of_isId_comp {a b : M} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hθ : ∃ e, θ = eqToHom e) (h : ∃ e, η ≫ θ = eqToHom e) : ∃ e, η = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := hθ
  simpa using h

variable [Bicategory.Strict M]

/-- A 2-cell that is an identity next to an identity 1-cell is an identity. -/
theorem isId_of_whiskerRight {a b : M} {f g : a ⟶ b} {η : f ⟶ g} {k : b ⟶ b} (hk : k = 𝟙 b)
    (h : ∃ e, η ▷ k = eqToHom e) : ∃ e, η = eqToHom e := by
  subst hk
  obtain ⟨e, he⟩ := h
  obtain ⟨hf, hg, hη⟩ := (SameCell.whiskerRight_id η).symm
  exact ⟨hf.trans (e.trans hg.symm), by rw [hη, he, eqToHom_trans, eqToHom_trans]⟩

variable {S : TensorAssociator M} {U : TensorUnit S} {π : Pentagonator S} {ν : TwoUnitors U}
  (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

include E in
/-- The tensor product of two identities is the identity. -/
private theorem unbiased_tensorHom_id_id (X Y : M) :
    S.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (S.tensorObj X Y) := by
  obtain ⟨e, -⟩ := E.isGrayMonoid.isCubical.1 (X, Y)
  exact e

/-- The identity of a sum of identities. -/
theorem sumCongr_one (k n : ℕ) :
    finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin n))) =
      1 := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.permCongr_apply]
  exact (congrArg finSumFinEquiv (congrFun Sum.map_id_id _)).trans (Equiv.apply_symm_apply _ i)

/-- `β^e` is the identity on the empty word. -/
theorem braid_one_zero (x : Fin 0 → M) : E.braid 1 x = 𝟙 (tensorPow S U x) :=
  (E.braid_zero x).choose_spec

/-- `β^e` is the identity on every word. -/
theorem braid_one {n : ℕ} (x : Fin n → M) : E.braid 1 x = 𝟙 (tensorPow S U x) := by
  have h := E.braid_sum_left (k := n) (n := 0) 1 x
  rw [sumCongr_one, braid_one_zero] at h
  refine eq_of_heq (h.trans ((heq_of_eq (unbiased_tensorHom_id_id E _ _)).trans ?_))
  exact congr_arg_heq (fun a => 𝟙 a) (E.isGrayMonoid.tensorObj_unit_right (tensorPow S U x))

/-- The left unit law (USS.1.c): `X^{e,σ}` is an identity when `X^e` is. -/
theorem isId_X_left_of_isId_Xe {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M)
    (h : ∃ e, (E.Xe x).hom = eqToHom e) : ∃ e, (E.X 1 σ x).hom = eqToHom e :=
  isId_of_comp_isId (exists_whiskerRight_eqToHom (E.braid σ x) h)
    ⟨Bicategory.Strict.id_comp _,
      (E.X_left_unit σ x).trans (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso _))⟩

/-- The right unit law (USS.1.b): `X^{σ,e}` is an identity when `X^e` is. -/
theorem isId_X_right_of_isId_Xe {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M)
    (h : ∃ e, (E.Xe (x ∘ σ)).hom = eqToHom e) : ∃ e, (E.X σ 1 x).hom = eqToHom e :=
  isId_of_comp_isId (exists_whiskerLeft_eqToHom (E.braid σ x) h)
    ⟨Bicategory.Strict.comp_id _,
      (E.X_right_unit σ x).trans (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso _))⟩

/-- `β^e ≫ β^e` is the identity. -/
theorem braid_one_comp {n : ℕ} (x : Fin n → M) :
    E.braid 1 x ≫ E.braid 1 x = 𝟙 (tensorPow S U x) :=
  (congrArg₂ (fun f g : tensorPow S U x ⟶ tensorPow S U x => f ≫ g) (braid_one E x)
    (braid_one E x)).trans (Bicategory.Strict.id_comp _)

variable [IsNormal E]

/-- `X^e` is an identity on every word. -/
theorem isId_Xe {n : ℕ} (x : Fin n → M) : ∃ e, (E.Xe x).hom = eqToHom e := by
  have h₀ (y : Fin 0 → M) : ∃ e, (E.X 1 1 y).hom = eqToHom e :=
    isId_X_left_of_isId_Xe E 1 y (IsNormal.exists_eqToHom y)
  have h := E.X_sum_left (k := n) (n := 0) 1 1 x
  rw [sumCongr_one] at h
  have hA : tensorPow S U x = S.tensorObj (tensorPow S U x) U.unit :=
    (E.isGrayMonoid.tensorObj_unit_right _).symm
  have hf (g : U.unit ⟶ U.unit) (hg : g = 𝟙 U.unit) :
      𝟙 (tensorPow S U x) ≍ S.tensorHom (𝟙 (tensorPow S U x)) g := by
    subst hg
    exact (congr_arg_heq (fun a => 𝟙 a) hA).trans
      (heq_of_eq (unbiased_tensorHom_id_id E _ _).symm)
  have h₁ : ∃ e, (E.X 1 1 x).hom = eqToHom e := isId_of_heq hA hA
    ((heq_of_eq (braid_one_comp E x)).trans (hf _ (braid_one_comp E _)))
    ((heq_of_eq (braid_one E x)).trans (hf _ (braid_one E _))) h
    (exists_map₂_eqToHom _ (exists_prod_eqToHom ⟨rfl, rfl⟩ (h₀ _)))
  have h₂ : ∃ e, (E.Xe x).hom ▷ E.braid 1 x = eqToHom e := isId_of_isId_comp h₁
    ⟨Bicategory.Strict.id_comp _,
      (E.X_left_unit 1 x).trans (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso _))⟩
  exact isId_of_whiskerRight (braid_one E x) h₂

/-- `X^{e,σ}` is an identity. -/
theorem isId_X_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    ∃ e, (E.X 1 σ x).hom = eqToHom e :=
  isId_X_left_of_isId_Xe E σ x (isId_Xe E x)

/-- `X^{σ,e}` is an identity. -/
theorem isId_X_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    ∃ e, (E.X σ 1 x).hom = eqToHom e :=
  isId_X_right_of_isId_Xe E σ x (isId_Xe E _)

end ComplementaryLemmas.UnbiasedStrings
