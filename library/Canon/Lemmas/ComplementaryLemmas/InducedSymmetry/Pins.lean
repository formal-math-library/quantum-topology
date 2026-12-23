/-
Isomorphisms that are prescribed by the unbiased operations at the transposition.
-/
import Canon.Lemmas.RefinedNotions.StringDiagram.Blocks
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Basic

/-!
# Isomorphisms prescribed by `X^{τ,τ}` and `X^e`

The counit of the braiding and the full twist of an unbiased semistrict symmetric monoidal
bicategory are isomorphisms `p ≫ q ≅ 1`, where `p` and `q` are the operation `β^τ` at two objects.
They are prescribed through `X^{τ,τ}` and `X^e`, and this determines them.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.InducedSymmetry

variable {M : Type u}

/-- The word `x y` with its letters exchanged. -/
theorem pair_comp_swap (x y : M) : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
  funext i
  fin_cases i <;> rfl

variable [Bicategory.{w, v} M]

/-- Isomorphisms with the same composite with a given one are equal. -/
theorem iso_heq {a a₀ b₀ b₁ : M} {f f' : a ⟶ a} (h : f = f') (ha : a₀ = a) (hb : b₀ = a)
    {g k : a₀ ⟶ b₀} {k' : a₀ ⟶ b₁} (e : g ≅ k) (hg : g ≍ f) (hk : k ≍ k') {T : Type w} {r : T}
    {i : f ≅ 𝟙 a} {i' : f' ≅ 𝟙 a}
    (H : ∀ {c : a ⟶ a} (_ : c ≍ k') (φ : f ⟶ c) (_ : φ ≍ e.hom), i.inv ≫ φ ≍ r)
    (H' : ∀ {c : a ⟶ a} (_ : c ≍ k') (φ : f' ⟶ c) (_ : φ ≍ e.hom), i'.inv ≫ φ ≍ r) :
    i.hom ≍ i'.hom := by
  subst h ha hb
  obtain rfl := eq_of_heq hg
  have e₂ := eq_of_heq ((H hk e.hom HEq.rfl).trans (H' hk e.hom HEq.rfl).symm)
  have : i = i' := Iso.symm_eq_iff.1 (Iso.ext ((cancel_mono _).1 e₂))
  rw [this]

variable [Bicategory.Strict M] {S : TensorAssociator M} {π : Pentagonator S} {U : TensorUnit S}
  {ν : TwoUnitors U} (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

include E in
/-- The tensor product of a word with two letters. -/
theorem tensorPow_pair (x y : M) : tensorPow S U ![x, y] = S.tensorObj x y :=
  congrArg (S.tensorObj x) (E.isGrayMonoid.tensorObj_unit_right y)

/-- An isomorphism `β^τ ≫ β^τ ≅ 1` is determined by its composite with `X^{τ,τ}`. -/
theorem twist_heq (x y : M) {p p' : S.tensorObj x y ⟶ S.tensorObj y x}
    {q q' : S.tensorObj y x ⟶ S.tensorObj x y}
    (hp : p ≍ E.braid (Equiv.swap 0 1) ![x, y]) (hp' : p' ≍ E.braid (Equiv.swap 0 1) ![x, y])
    (hq : q ≍ E.braid (Equiv.swap 0 1) ![y, x]) (hq' : q' ≍ E.braid (Equiv.swap 0 1) ![y, x])
    {i : p ≫ q ≅ 𝟙 _} {i' : p' ≫ q' ≅ 𝟙 _}
    (H : ∀ {c : S.tensorObj x y ⟶ S.tensorObj x y} (_ : c ≍ E.braid 1 ![x, y]) (φ : p ≫ q ⟶ c)
      (_ : φ ≍ (E.X (Equiv.swap 0 1) (Equiv.swap 0 1) ![x, y]).hom),
      i.inv ≫ φ ≍ (E.Xe ![x, y]).hom)
    (H' : ∀ {c : S.tensorObj x y ⟶ S.tensorObj x y} (_ : c ≍ E.braid 1 ![x, y])
      (φ : p' ≫ q' ⟶ c) (_ : φ ≍ (E.X (Equiv.swap 0 1) (Equiv.swap 0 1) ![x, y]).hom),
      i'.inv ≫ φ ≍ (E.Xe ![x, y]).hom) : i.hom ≍ i'.hom := by
  have h (x y : M) : tensorPow S U (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = S.tensorObj y x :=
    (congrArg (tensorPow S U) (pair_comp_swap x y)).trans (tensorPow_pair E y x)
  have h' : tensorPow S U ((![x, y] ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1) =
      S.tensorObj x y :=
    (congrArg (fun z => tensorPow S U (z ∘ Equiv.swap (0 : Fin 2) 1)) (pair_comp_swap x y)).trans
      (h y x)
  exact iso_heq (congrArg₂ (· ≫ ·) (eq_of_heq (hp.trans hp'.symm)) (eq_of_heq (hq.trans hq'.symm)))
    (tensorPow_pair E x y) h' (E.X _ _ ![x, y])
    (RefinedNotions.StringDiagram.comp_heq (tensorPow_pair E x y) (h x y) h' hp.symm
      ((congr_arg_heq (E.braid _) (pair_comp_swap x y)).trans hq.symm))
    (congr_arg_heq (fun σ => E.braid σ ![x, y]) (Equiv.swap_mul_self 0 1)) H H'

end ComplementaryLemmas.InducedSymmetry
