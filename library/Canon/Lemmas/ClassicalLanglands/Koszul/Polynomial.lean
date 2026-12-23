import Canon.Lemmas.ClassicalLanglands.Koszul.Iterated
import Canon.Lemmas.ClassicalLanglands.Koszul.Variables
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Koszul complex of the variables of a polynomial object

The polynomial object `M[x₀, …, x_{n-1}]` is the coproduct of copies of `M` over the exponents
`Fin n → ℕ`, on which the variables act by shifting the exponent. Their Koszul complex resolves
`M`, concentrated at the top. For `M = Q` quasi-coherent and the variables acting as a basis of
invariant vector fields on `D ⊗ Q`, this says that the de Rham complex of an induced `D`-module
is `Q` in the top degree.

## Main results

* `CochainComplex.polyAug`: the coefficient of exponent zero.
* `CochainComplex.quasiIso_koszulAug`: the Koszul complex of the variables resolves `M`.
* `CochainComplex.exists_quasiIso_iteratedCone_of_polyIso`: the same for any complex with
  commuting endomorphisms that is equivariantly a polynomial object.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableCoproducts C]
  (M : CochainComplex C ℤ)

/-- The complexes of an abelian category with countable coproducts have coproducts over
exponents. -/
local instance hasExponentCoproducts (n : ℕ) :
    HasCoproductsOfShape (Fin n → ℕ) (CochainComplex C ℤ) :=
  haveI : HasCoproductsOfShape (Fin n → ℕ) C := HasCountableCoproducts.out _
  inferInstance

/-- The quotient by the first variable. -/
def polyQuot (n : ℕ) : polyObj M (n + 1) ⟶ polyObj M n :=
  Sigma.desc fun a => if a 0 = 0 then Sigma.ι (fun _ : Fin n → ℕ => M) (Fin.tail a) else 0

@[reassoc]
theorem ι_polyQuot (n : ℕ) (a : Fin (n + 1) → ℕ) :
    Sigma.ι (fun _ : Fin (n + 1) → ℕ => M) a ≫ polyQuot M n =
      if a 0 = 0 then Sigma.ι (fun _ : Fin n → ℕ => M) (Fin.tail a) else 0 :=
  Sigma.ι_desc _ _

/-- The quotient by the first variable intertwines the other variables. -/
theorem polyVar_succ_polyQuot (n : ℕ) (i : Fin n) :
    polyVar M (n + 1) i.succ ≫ polyQuot M n = polyQuot M n ≫ polyVar M n i :=
  Sigma.hom_ext _ _ fun a => by
    have h0 : (a + Pi.single i.succ 1 : Fin (n + 1) → ℕ) 0 = a 0 := by
      simp [(Fin.succ_ne_zero i).symm]
    have ht : Fin.tail (a + Pi.single i.succ 1 : Fin (n + 1) → ℕ) =
        Fin.tail a + Pi.single i 1 := by
      ext j
      simp [Fin.tail, Pi.single_apply, Fin.succ_inj]
    rw [ι_polyVar_assoc, ι_polyQuot, ι_polyQuot_assoc, h0, ht]
    split <;> simp

/-- Multiplication by the first variable and the quotient by it. -/
abbrev polySequence (n : ℕ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (polyVar M (n + 1) 0) (polyQuot M n) <| Sigma.hom_ext _ _ fun a => by
    simp [ι_polyQuot]

/-- Division by the first variable splits the sequence of the first variable. -/
def polySplitting (n : ℕ) : (polySequence M n).Splitting where
  r := Sigma.desc fun a => if a 0 = 0 then 0 else
    Sigma.ι (fun _ : Fin (n + 1) → ℕ => M) (a - Pi.single 0 1)
  s := Sigma.desc fun b => Sigma.ι (fun _ : Fin (n + 1) → ℕ => M) (Fin.cons 0 b)
  f_r := Sigma.hom_ext _ _ fun a => by
    simp [show a + Pi.single (0 : Fin (n + 1)) 1 - Pi.single 0 1 = a from
      funext fun j => Nat.add_sub_cancel (a j) _]
  s_g := Sigma.hom_ext _ _ fun b => by simp [ι_polyQuot]
  id := Sigma.hom_ext _ _ fun a => by
    simp only [Preadditive.comp_add, Sigma.ι_desc_assoc, ι_polyQuot_assoc, Category.comp_id]
    split_ifs with h
    · have : Fin.cons 0 (Fin.tail a) = a := by rw [← h, Fin.cons_self_tail]
      simp [this]
    · have : a - Pi.single 0 1 + Pi.single 0 1 = a :=
        funext fun j => by
          rcases eq_or_ne j 0 with rfl | hj
          · simpa using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)
          · simp [hj]
      simp [this]

/-- The sequence of the first variable is short exact. -/
theorem polySequence_shortExact (n : ℕ) : (polySequence M n).ShortExact :=
  (polySplitting M n).shortExact

/-- The coefficient of exponent zero. -/
def polyAug (n : ℕ) : polyObj M n ⟶ M :=
  Sigma.desc fun a => if a = 0 then 𝟙 M else 0

/-- In no variables the coefficient of exponent zero is an isomorphism. -/
instance isIso_polyAug_zero : IsIso (polyAug M 0) :=
  ⟨Sigma.ι (fun _ : Fin 0 → ℕ => M) 0,
    Sigma.hom_ext _ _ fun a => by simp [polyAug, Subsingleton.elim a 0],
    by simp [polyAug]⟩

/-- The variables vanish on the coefficient of exponent zero. -/
theorem polyVar_polyAug (n : ℕ) (i : Fin n) : polyVar M n i ≫ polyAug M n = 0 :=
  Sigma.hom_ext _ _ fun a => by
    have : a + Pi.single i 1 ≠ 0 := fun h => by simpa using congrFun h i
    simp [polyAug, this]

/-- The coefficient of exponent zero is the only map killing the variables and fixing the
constants. -/
theorem eq_polyAug (n : ℕ) (b : polyObj M n ⟶ M) (hb : ∀ i, polyVar M n i ≫ b = 0)
    (h₀ : Sigma.ι (fun _ : Fin n → ℕ => M) 0 ≫ b = 𝟙 M) : b = polyAug M n :=
  Sigma.hom_ext _ _ fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [polyAug, h₀]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have : a - Pi.single i 1 + Pi.single i 1 = a := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)
        · simp [hj]
      rw [← this, ← ι_polyVar_assoc, hb, comp_zero]
      simp [polyAug, this, ha]

/-- The quotient by the first variable preserves the coefficient of exponent zero. -/
theorem polyQuot_polyAug (n : ℕ) : polyQuot M n ≫ polyAug M n = polyAug M (n + 1) :=
  Sigma.hom_ext _ _ fun a => by
    rw [ι_polyQuot_assoc]
    by_cases ha : a = 0
    · subst ha
      simp [polyAug, show Fin.tail (0 : Fin (n + 1) → ℕ) = 0 from rfl]
    · by_cases h0 : a 0 = 0
      · have ht : Fin.tail a ≠ 0 := fun h => ha <| by
          rw [← Fin.cons_self_tail a, h0, h]
          exact funext (Fin.cases rfl fun _ => rfl)
        simp [polyAug, h0, ht, ha]
      · simp [polyAug, h0, ha]

/-- The augmentation of the Koszul complex of the variables to the coefficient of exponent zero. -/
abbrev koszulAug (n : ℕ) :
    iteratedCone n (polyObj M n) (polyVar M n) (polyVar_comm M n) ⟶ M :=
  iteratedConeAug n _ _ (polyAug M n) (polyVar_polyAug M n)

/-- The Koszul complex of the variables of a polynomial object resolves the coefficients. -/
theorem quasiIso_koszulAug : ∀ n : ℕ, QuasiIso (koszulAug M n)
  | 0 => (inferInstance : QuasiIso (polyAug M 0))
  | n + 1 => by
    have key : koszulAug M (n + 1) =
        iteratedConeMap n _ _ _ (polyVar_comm M n)
          (mappingCone.descShortComplex (polySequence M n)) (fun i =>
            mappingCone.map_descShortComplex (polySequence M n) (polySequence M n)
              { τ₁ := polyVar M (n + 1) i.succ
                τ₂ := polyVar M (n + 1) i.succ
                τ₃ := polyVar M n i
                comm₁₂ := polyVar_comm M _ _ _
                comm₂₃ := polyVar_succ_polyQuot M n i }) ≫ koszulAug M n := by
      refine Eq.trans ?_ (iteratedConeMap_aug n _ _ _ _ _ _ _ _).symm
      simp only [koszulAug, iteratedConeAug, descShortComplex_comp]
      have hg : ∀ (g g' : polyObj M (n + 1) ⟶ M) (w : polyVar M (n + 1) 0 ≫ g = 0)
          (w' : polyVar M (n + 1) 0 ≫ g' = 0), g = g' →
          mappingCone.descShortComplex (ShortComplex.mk _ g w) =
            mappingCone.descShortComplex (ShortComplex.mk _ g' w') := by
        rintro g _ _ _ rfl
        rfl
      exact iteratedConeAug_congr n _ _ (hg _ _ _ _ (polyQuot_polyAug M n).symm)
    rw [key]
    have := quasiIso_koszulAug n
    apply (config := { allowSynthFailures := true }) quasiIso_comp
    exact quasiIso_iteratedConeMap n _ _ _ _ _ _
      (mappingCone.quasiIso_descShortComplex (polySequence_shortExact M n))

/-- If commuting endomorphisms of a complex act as the variables of a polynomial object over `M`,
their Koszul complex is quasi-isomorphic to `M`. -/
theorem exists_quasiIso_iteratedCone_of_polyIso (n : ℕ) {L : CochainComplex C ℤ}
    (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) (e : L ≅ polyObj M n)
    (he : ∀ i, f i ≫ e.hom = e.hom ≫ polyVar M n i) :
    ∃ φ : iteratedCone n L f h ⟶ M, QuasiIso φ := by
  refine ⟨(iteratedConeIso n f _ h (polyVar_comm M n) e he).hom ≫ koszulAug M n, ?_⟩
  have := quasiIso_koszulAug M n
  exact quasiIso_comp _ _

end CochainComplex

end
