/-
Products of a braided category of representations with its braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.AssociatedBraiding
import Canon.Lemmas.BraidedDualizability.ProductExtension.Braiding
import Canon.Lemmas.BraidedDualizability.RepDual.Product
import Canon.Lemmas.PrTensor.RepBrTensCat

/-!
# Products of representation categories with their braiding reverses

* `BraidedDualizability.RepDual.exists_bopPresentations`: for the representations of a finite
  commutative group with orthogonal characters, with any braiding, the products that a duality
  with the braiding reverse needs exist, with their associativity.
* `BraidedDualizability.RepDual.isCharBasis_klein`: the characters of `ℤˣ × ℤˣ`.
-/

universe u

namespace BraidedDualizability.RepDual

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

variable {k : Type u} [Field k] {G : Type} [CommGroup G] [Fintype G]

/-- A braiding on the representations of a group gives a braided tensor category. -/
noncomputable def repWithBraiding (br : BraidedCategory (Action (ModuleCat.{u} k) G)) :
    BrTensCat k where
  carrier := Action (ModuleCat.{u} k) G
  braided := br
  isPrTensor := isPrTensor_action k G

variable {S : Type u} [Fintype S] {χ : S → G →* k}

/-- With orthogonal characters, all products that a duality with the braiding reverse needs
exist for the representations of `G` with any braiding, associated in both zigzags. -/
theorem exists_bopPresentations (hχ : IsCharBasis χ)
    (br : BraidedCategory (Action (ModuleCat.{u} k) G)) :
    ∃ (P Q W W' : BrTensCat k)
      (π : BrTensCat.Product (repWithBraiding br) (repWithBraiding br).bop P)
      (ρ : BrTensCat.Product (repWithBraiding br).bop (repWithBraiding br) Q)
      (T : BrTensCat.Product (repWithBraiding br) Q W)
      (T' : BrTensCat.Product P (repWithBraiding br) W)
      (V : BrTensCat.Product (repWithBraiding br).bop P W')
      (V' : BrTensCat.Product Q (repWithBraiding br).bop W'),
      IsAssociatedProduct π.functor ρ.functor T.functor T'.functor ∧
        IsAssociatedProduct ρ.functor π.functor V.functor V'.functor := by
  let A := repWithBraiding br
  have h₂ : Function.Bijective fun r : G × G =>
      (MonoidHom.fst G G r, MonoidHom.snd G G r) := Function.bijective_id
  have hχ₂ := hχ.prod hχ h₂
  have h₃ : Function.Bijective fun r : G × (G × G) =>
      (MonoidHom.fst G (G × G) r, MonoidHom.snd G (G × G) r) := Function.bijective_id
  let ab : G × (G × G) →* G × G :=
    (MonoidHom.fst G (G × G)).prod ((MonoidHom.fst G G).comp (MonoidHom.snd G (G × G)))
  let c : G × (G × G) →* G := (MonoidHom.snd G G).comp (MonoidHom.snd G (G × G))
  have h₃' : Function.Bijective fun r : G × (G × G) => (ab r, c r) :=
    (Equiv.prodAssoc G G G).symm.bijective
  let B₂ := repProduct hχ hχ (MonoidHom.fst G G) (MonoidHom.snd G G) h₂
  let T₀ := repProduct hχ hχ₂ (MonoidHom.fst G (G × G)) (MonoidHom.snd G (G × G)) h₃
  let T₁ := repProduct hχ₂ hχ ab c h₃'
  obtain ⟨brP, hP⟩ := exists_isProdBraided A A.bop (P := (repBrTensCat k (G × G)).toTensCat) B₂
  obtain ⟨brQ, hQ⟩ := exists_isProdBraided A.bop A (P := (repBrTensCat k (G × G)).toTensCat) B₂
  let π : BrTensCat.Product A A.bop (repWithBraiding brP) :=
    @BrTensCat.Product.mk k _ A A.bop _ B₂.functor B₂.monoidal hP B₂.isDeligneKellyProduct
  let ρ : BrTensCat.Product A.bop A (repWithBraiding brQ) :=
    @BrTensCat.Product.mk k _ A.bop A _ B₂.functor B₂.monoidal hQ B₂.isDeligneKellyProduct
  obtain ⟨brW, hW⟩ := exists_isProdBraided A (repWithBraiding brQ)
    (P := (repBrTensCat k (G × (G × G))).toTensCat) T₀
  obtain ⟨brV, hV⟩ := exists_isProdBraided A.bop (repWithBraiding brP)
    (P := (repBrTensCat k (G × (G × G))).toTensCat) T₀
  let T : BrTensCat.Product A (repWithBraiding brQ) (repWithBraiding brW) :=
    @BrTensCat.Product.mk k _ A (repWithBraiding brQ) _ T₀.functor T₀.monoidal hW
      T₀.isDeligneKellyProduct
  let V : BrTensCat.Product A.bop (repWithBraiding brP) (repWithBraiding brV) :=
    @BrTensCat.Product.mk k _ A.bop (repWithBraiding brP) _ T₀.functor T₀.monoidal hV
      T₀.isDeligneKellyProduct
  have hassoc : IsAssociatedProduct (repTensor (k := k) (MonoidHom.fst G G) (MonoidHom.snd G G))
      (repTensor (k := k) (MonoidHom.fst G G) (MonoidHom.snd G G))
      (repTensor (k := k) (MonoidHom.fst G (G × G)) (MonoidHom.snd G (G × G)))
      (repTensor (k := k) ab c) :=
    isAssociatedProduct_repTensor _ _ _ _ _ _ _ _ rfl rfl rfl
  let T' : BrTensCat.Product (repWithBraiding brP) A (repWithBraiding brW) :=
    @BrTensCat.Product.mk k _ (repWithBraiding brP) A _ T₁.functor T₁.monoidal
      (@isProdBraided_of_isAssociatedProduct k _ A A.bop A _ _ _ π ρ T T₁.functor T₁.monoidal
        T₁.isDeligneKellyProduct.isCocontinuousBilinear hassoc)
      T₁.isDeligneKellyProduct
  let V' : BrTensCat.Product (repWithBraiding brQ) A.bop (repWithBraiding brV) :=
    @BrTensCat.Product.mk k _ (repWithBraiding brQ) A.bop _ T₁.functor T₁.monoidal
      (@isProdBraided_of_isAssociatedProduct k _ A.bop A A.bop _ _ _ ρ π V T₁.functor T₁.monoidal
        T₁.isDeligneKellyProduct.isCocontinuousBilinear hassoc)
      T₁.isDeligneKellyProduct
  exact ⟨_, _, _, _, π, ρ, T, T', V, V', hassoc, hassoc⟩

/-- The four sign characters of the Klein four-group satisfy both orthogonality relations. -/
theorem isCharBasis_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    IsCharBasis fun st : ULift.{u} Bool × ULift.{u} Bool =>
      (signChars k st.1).comp (MonoidHom.fst ℤˣ ℤˣ) *
        (signChars k st.2).comp (MonoidHom.snd ℤˣ ℤˣ) :=
  (isCharBasis_sign k).prod (isCharBasis_sign k) Function.bijective_id

end BraidedDualizability.RepDual
