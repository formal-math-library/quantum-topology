import Canon.CategoryTheory.Bicategory.OplaxTransformation
import Canon.Lemmas.CategoryTheory.NatBicat
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

namespace CategoryTheory.Pseudofunctor.OplaxTrans

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G H : Pseudofunctor B C}

/-! ### The data and the laws of the source -/

/-- Oplax transformations are exactly the source's data subject to its laws: 1-morphisms
`σ_a : F a ⟶ G a` and 2-morphisms `σ_f : F f ≫ σ_b ⟶ σ_a ≫ G f`, natural in `f`, compatible
with the identity constraints `F.mapId`, `G.mapId` and the unitors, and with the composition
constraints `F.mapComp`, `G.mapComp` and the associators. -/
def equivData (F G : Pseudofunctor B C) :
    F.OplaxTrans G ≃
      {σ : (Σ' app : ∀ a : B, F.obj a ⟶ G.obj a,
          ∀ (a b : B) (f : a ⟶ b), F.map f ≫ app b ⟶ app a ≫ G.map f) //
        (∀ (a b : B) (f g : a ⟶ b) (η : f ⟶ g),
          F.map₂ η ▷ σ.1 b ≫ σ.2 a b g = σ.2 a b f ≫ σ.1 a ◁ G.map₂ η) ∧
        (∀ a : B, σ.2 a a (𝟙 a) ≫ σ.1 a ◁ (G.mapId a).hom =
          (F.mapId a).hom ▷ σ.1 a ≫ (λ_ (σ.1 a)).hom ≫ (ρ_ (σ.1 a)).inv) ∧
        (∀ (a b c : B) (f : a ⟶ b) (g : b ⟶ c),
          σ.2 a c (f ≫ g) ≫ σ.1 a ◁ (G.mapComp f g).hom =
            (F.mapComp f g).hom ▷ σ.1 c ≫ (α_ _ _ _).hom ≫ F.map f ◁ σ.2 b c g ≫
              (α_ _ _ _).inv ≫ σ.2 a b f ▷ G.map g ≫ (α_ _ _ _).hom)} where
  toFun σ := ⟨⟨σ.app, fun _ _ f => σ.naturality f⟩,
    fun _ _ _ _ η => σ.naturality_naturality η, σ.naturality_id,
    fun _ _ _ f g => σ.naturality_comp f g⟩
  invFun σ :=
    { app := σ.1.1
      naturality := fun {a b} f => σ.1.2 a b f
      naturality_naturality := fun {a b f g} η => σ.2.1 a b f g η
      naturality_id := σ.2.2.1
      naturality_comp := fun {a b c} f g => σ.2.2.2 a b c f g }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms `σ_f` of an oplax transformation form a natural transformation between the
functors `f ↦ F f ≫ σ_b` and `f ↦ σ_a ≫ G f` from the category of 1-morphisms `a ⟶ b` to the
category of 1-morphisms `F a ⟶ G b`. -/
def naturalityNatTrans (σ : F.OplaxTrans G) (a b : B) :
    F.mapFunctor a b ⋙ postcomp (F.obj a) (σ.app b) ⟶
      G.mapFunctor a b ⋙ precomp (G.obj b) (σ.app a) where
  app f := σ.naturality f
  naturality _ _ η := σ.naturality_naturality η

/-- The components of `naturalityNatTrans` are the 2-morphisms `σ_f`. -/
theorem naturalityNatTrans_app (σ : F.OplaxTrans G) {a b : B} (f : a ⟶ b) :
    (naturalityNatTrans σ a b).app f = σ.naturality f :=
  rfl

/-! ### Identities, composites and strong transformations -/

/-- The identity oplax transformation has identity 1-morphisms as components. -/
theorem id_app (F : Pseudofunctor B C) (a : B) :
    (Oplax.OplaxTrans.id F.toOplax : F.OplaxTrans F).app a = 𝟙 (F.obj a) :=
  rfl

/-- The 2-morphism of the identity oplax transformation at `f` is the composite of the unitors
`F f ≫ 𝟙 ⟶ F f ⟶ 𝟙 ≫ F f`, an isomorphism. -/
theorem id_naturality (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    (Oplax.OplaxTrans.id F.toOplax : F.OplaxTrans F).naturality f =
      (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv :=
  rfl

/-- Oplax transformations compose, componentwise on 1-morphisms. -/
theorem vcomp_app (σ : F.OplaxTrans G) (τ : G.OplaxTrans H) (a : B) :
    (Oplax.OplaxTrans.vcomp σ τ : F.OplaxTrans H).app a = σ.app a ≫ τ.app a :=
  rfl

/-- An oplax transformation comes from a strong transformation of pseudofunctors, whose
2-morphisms are invertible by definition, exactly when all its 2-morphisms `σ_f` are
invertible. -/
theorem exists_strongTrans_iff (σ : F.OplaxTrans G) :
    (∃ θ : StrongTrans F G, θ.toOplax.toOplax = σ) ↔
      ∀ (a b : B) (f : a ⟶ b), IsIso (σ.naturality f) := by
  constructor
  · rintro ⟨θ, rfl⟩ a b f
    exact (inferInstance : IsIso (θ.naturality f).hom)
  · intro h
    exact ⟨StrongTrans.mkOfOplax (Oplax.StrongTrans.mkOfOplax σ
      { naturality := fun f => @asIso _ _ _ _ (σ.naturality f) (h _ _ f)
        naturality_hom := fun _ => rfl }), rfl⟩

/-! ### The bicategory of natural numbers -/

open NatBicat

/-- The oplax transformation from `mulLeft j` to `mulLeft k`, for `j ≤ k`, with component `0`:
its 2-morphism at `m` is the inequality `j * m + 0 ≤ 0 + k * m`. -/
def ofLE {j k : ℕ} (h : j ≤ k) : (mulLeft j).OplaxTrans (mulLeft k) where
  app _ := (0 : ℕ)
  naturality m := @homOfLE ℕ _ (j * (m : ℕ) + 0) (0 + k * (m : ℕ)) (by
    have := Nat.mul_le_mul_right (m : ℕ) h
    omega)
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- Value: there is an oplax transformation from multiplication by `j` to multiplication by
`k` exactly when `j ≤ k`. -/
theorem nonempty_oplaxTrans_mulLeft_iff (j k : ℕ) :
    Nonempty ((mulLeft j).OplaxTrans (mulLeft k)) ↔ j ≤ k := by
  refine ⟨fun ⟨σ⟩ => ?_, fun h => ⟨ofLE h⟩⟩
  let s : ℕ := σ.app ()
  have h : j * 1 + s ≤ s + k * 1 := @leOfHom ℕ _ _ _ (σ.naturality (a := ()) (b := ()) (1 : ℕ))
  omega

/-- Example: there is an oplax transformation from the identity `mulLeft 1` to the doubling
`mulLeft 2`. There is no lax or strong transformation between them, and no oplax
transformation in the other direction. -/
theorem nonempty_oplaxTrans_one_two : Nonempty ((mulLeft 1).OplaxTrans (mulLeft 2)) :=
  (nonempty_oplaxTrans_mulLeft_iff 1 2).2 (by decide)

/-- Non-example: there is no oplax transformation from the doubling `mulLeft 2` to the identity
`mulLeft 1`, the direction of the 2-morphisms being fixed. -/
theorem isEmpty_oplaxTrans_two_one : IsEmpty ((mulLeft 2).OplaxTrans (mulLeft 1)) :=
  not_nonempty_iff.1 fun h => absurd ((nonempty_oplaxTrans_mulLeft_iff 2 1).1 h) (by decide)

/-- The oplax transformation from the identity `mulLeft 1` to the doubling `mulLeft 2` with
component `0`. -/
def toDouble : (mulLeft 1).OplaxTrans (mulLeft 2) :=
  ofLE (by decide)

/-- Example: the 2-morphisms of an oplax transformation between pseudofunctors need not be
invertible. The 2-morphism of `toDouble` at the 1-morphism `1` is the strict inequality
`1 * 1 + 0 < 0 + 2 * 1`. -/
theorem not_isIso_toDouble_naturality :
    ¬IsIso (toDouble.naturality (a := ()) (b := ()) (1 : ℕ)) := fun h =>
  absurd (@leOfHom ℕ _ (0 + 2 * 1) (1 * 1 + 0)
    (@inv _ _ _ _ (toDouble.naturality (a := ()) (b := ()) (1 : ℕ)) h)) (by decide)

/-- Non-example: `toDouble` does not come from any strong transformation. -/
theorem not_exists_strongTrans_toDouble :
    ¬∃ θ : StrongTrans (mulLeft 1) (mulLeft 2), θ.toOplax.toOplax = toDouble :=
  fun h => not_isIso_toDouble_naturality ((exists_strongTrans_iff _).1 h () () (1 : ℕ))

end CategoryTheory.Pseudofunctor.OplaxTrans
