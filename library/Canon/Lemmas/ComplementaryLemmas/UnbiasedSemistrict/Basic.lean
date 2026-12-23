/-
Transport of the operations of an unbiased semistrict symmetric monoidal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict

/-!
# Transport in an unbiased semistrict symmetric monoidal 2-category

Objects that are equal need not be so by definition, so 1-cells are compared by heterogeneous
equality.

* `ComplementaryLemmas.UnbiasedStrings.comp_heq`, `tensorHom_heq`: composition and tensor product respect
  heterogeneous equality.
* `ComplementaryLemmas.UnbiasedStrings.tensorHom_id_id`: the tensor product of two identities.
* `ComplementaryLemmas.UnbiasedStrings.tensorPow_eq_tensorObj`: the last letter of a word split off.
* `ComplementaryLemmas.UnbiasedStrings.braid_heq`: `β^σ` does not depend on how the number of letters is
  written.
* `ComplementaryLemmas.UnbiasedStrings.IsNormal`: `X^e` is an identity on the empty word.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UnbiasedStrings

variable {M : Type u} [Bicategory.{w, v} M]

/-- Composition respects heterogeneous equality. -/
theorem comp_heq {a b c a' b' c' : M} (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b}
    {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc hf hg
  rfl

/-- The tensor product of 1-cells respects heterogeneous equality. -/
theorem tensorHom_heq {S : TensorAssociator M} {A A' B B' C C' D D' : M} {f : A ⟶ A'} {g : B ⟶ B'}
    {f' : C ⟶ C'} {g' : D ⟶ D'} (hA : A = C) (hA' : A' = C') (hB : B = D) (hB' : B' = D')
    (hf : f ≍ f') (hg : g ≍ g') : S.tensorHom f g ≍ S.tensorHom f' g' := by
  subst hA hA' hB hB' hf hg
  rfl

variable [Bicategory.Strict M] {S : TensorAssociator M} {U : TensorUnit S} {π : Pentagonator S}
  {ν : TwoUnitors U}

/-- A 1-cell between identifications of its ends. -/
theorem eqToHom_comp_comp_heq {a b c d : M} (p : a = b) (f : b ⟶ c) (q : c = d) :
    eqToHom p ≫ f ≫ eqToHom q ≍ f := by
  subst p q
  exact heq_of_eq ((Bicategory.Strict.id_comp _).trans (Bicategory.Strict.comp_id f))

/-- The tensor product of two identities is an identity. -/
theorem tensorHom_id_id (hM : IsGrayMonoid S π ν) (A B : M) :
    S.tensorHom (𝟙 A) (𝟙 B) = 𝟙 (S.tensorObj A B) :=
  (hM.isCubical.1 (A, B)).fst

/-- The tensor product of a word is that of its beginning with its last letter. -/
theorem tensorPow_eq_tensorObj (hM : IsGrayMonoid S π ν) {z : M} : ∀ {n : ℕ} {X : Fin (n + 1) → M}
    {x : Fin n → M} (_ : ∀ i, X i.castSucc = x i) (_ : X (Fin.last n) = z),
    tensorPow S U X = S.tensorObj (tensorPow S U x) z
  | 0, X, x, _, hz => by
    change S.tensorObj (X (Fin.last 0)) U.unit = S.tensorObj U.unit z
    rw [hz, hM.tensorObj_unit_left, hM.tensorObj_unit_right]
  | n + 1, X, x, hx, hz => by
    change S.tensorObj (X (Fin.castSucc 0)) (tensorPow S U fun i => X i.succ) =
      S.tensorObj (S.tensorObj (x 0) (tensorPow S U fun i => x i.succ)) z
    rw [hx, tensorPow_eq_tensorObj hM (X := fun i => X i.succ) (x := fun i => x i.succ)
      (fun i => (congrArg X (Fin.succ_castSucc i)).trans (hx i.succ))
      ((congrArg X (Fin.succ_last n)).trans hz), hM.tensorObj_assoc]

/-- The cell `X^e` of the empty word is an identity. -/
class IsNormal (E : UnbiasedSemistrictSymmetricMonoidal S π ν) : Prop where
  exists_eqToHom (x : Fin 0 → M) : ∃ e, (E.Xe x).hom = eqToHom e

/-- `β^σ` does not depend on how the number of letters is written. -/
theorem braid_heq (E : UnbiasedSemistrictSymmetricMonoidal S π ν) {m n : ℕ} (h : m = n)
    (σ : Equiv.Perm (Fin m)) (σ' : Equiv.Perm (Fin n)) (x : Fin m → M) (x' : Fin n → M)
    (hσ : ∀ i, σ' (Fin.cast h i) = Fin.cast h (σ i)) (hx : ∀ i, x' (Fin.cast h i) = x i) :
    E.braid σ x ≍ E.braid σ' x' := by
  subst h
  obtain rfl : σ = σ' := Equiv.ext fun i => (hσ i).symm
  obtain rfl : x = x' := funext fun i => (hx i).symm
  rfl

end ComplementaryLemmas.UnbiasedStrings
