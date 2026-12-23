import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Transport

universe v u

open CategoryTheory MonoidalCategory ComonObj MonObj HopfObj Simplicial

namespace CategoryTheory

variable {O : Type u} [Category.{v} O] [MonoidalCategory O]

/-- The level `co-Bar_n(A, M) = A ⊗ (A ⊗ ⋯ ⊗ (A ⊗ M))` (`n` factors `A`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
def coBarLevel (A M : O) : ℕ → O := fun n => match n with
  | 0 => M
  | n + 1 => A ⊗ coBarLevel A M n

/-- A left comodule over a coalgebra `A` of `O`: an object `M` with a coaction `M → A ⊗ M`,
counital and coassociative.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
structure Comon.Comod (A : Comon O) where
  /-- The underlying object. -/
  X : O
  /-- The coaction `M → A ⊗ M`. -/
  coact : X ⟶ A.X ⊗ X
  coact_counit : coact ≫ ε[A.X] ▷ X = (λ_ X).inv
  coact_assoc : coact ≫ A.X ◁ coact = coact ≫ Δ[A.X] ▷ X ≫ (α_ A.X A.X X).hom

/-- A map of `A`-comodules: a map commuting with the coactions.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[ext]
structure Comon.Comod.Hom {A : Comon O} (M N : A.Comod) where
  /-- The underlying map. -/
  hom : M.X ⟶ N.X
  comm : M.coact ≫ A.X ◁ hom = hom ≫ N.coact

/-- The category `A-comod(O)` of left `A`-comodules.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance Comon.Comod.category (A : Comon O) : Category A.Comod where
  Hom := Comon.Comod.Hom
  id M := ⟨𝟙 M.X, by
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [MonoidalCategory.whiskerLeft_comp, reassoc_of% f.comm, g.comm, Category.assoc]⟩
  id_comp f := Comon.Comod.Hom.ext (Category.id_comp f.hom)
  comp_id f := Comon.Comod.Hom.ext (Category.comp_id f.hom)
  assoc f g h := Comon.Comod.Hom.ext (Category.assoc f.hom g.hom h.hom)

section Symmetric

variable [SymmetricCategory O]

/-- The braiding `β_X,Y` of two coalgebras is a coalgebra map (`O` symmetric).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
instance Comon.isComonHom_braiding (X Y : O) [ComonObj X] [ComonObj Y] :
    IsComonHom (β_ X Y).hom where
  hom_counit := by
    simp only [Comon.tensorObj_counit]
    rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
    monoidal
  hom_comul := by
    have key : (β_ (X ⊗ X) (Y ⊗ Y)).hom ≫ tensorμ Y Y X X =
        tensorμ X X Y Y ≫ ((β_ X Y).hom ⊗ₘ (β_ X Y).hom) := by
      calc _ = 𝟙 _ ⊗≫ X ◁ (β_ X Y).hom ▷ Y ⊗≫ (β_ X Y).hom ▷ X ▷ Y ⊗≫
            Y ◁ X ◁ (β_ X Y).hom ⊗≫ Y ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ X ⊗≫ 𝟙 _ := by
              simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
                BraidedCategory.braiding_tensor_right_hom]
              monoidal
        _ = 𝟙 _ ⊗≫ X ◁ (β_ X Y).hom ▷ Y ⊗≫ (β_ X Y).hom ▷ X ▷ Y ⊗≫
            Y ◁ X ◁ (β_ X Y).hom ⊗≫ 𝟙 _ := by rw [SymmetricCategory.symmetry]; monoidal
        _ = 𝟙 _ ⊗≫ X ◁ (β_ X Y).hom ▷ Y ⊗≫ ((β_ X Y).hom ⊗ₘ (β_ X Y).hom) := by
              rw [MonoidalCategory.tensorHom_def]; monoidal
        _ = _ := by simp only [tensorμ]; monoidal
    simp only [Comon.tensorObj_comul]
    rw [Category.assoc, ← key, BraidedCategory.braiding_naturality_assoc]

/-- `co-Alg(O)` is braided by the braiding of `O` (induced along the faithful `Comon.forget O`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
instance Comon.braidedCategory : BraidedCategory (Comon O) :=
  BraidedCategory.ofFaithful (Comon.forget O) (fun A B =>
    @Comon.mkIso' _ _ _ (A ⊗ B) (B ⊗ A) (β_ A.X B.X) (Comon.isComonHom_braiding A.X B.X))
    fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- `Comon.forget O` is braided.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
instance Comon.forget_braided : (Comon.forget O).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The symmetric monoidal category `co-Alg(O)` of coalgebras of `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
instance Comon.symmetricCategory : SymmetricCategory (Comon O) :=
  SymmetricCategory.ofFaithful (Comon.forget O)

variable {A B : Comon O} in
/-- The tensor product `M ⊗ N` of an `A`-comodule and a `B`-comodule, an `A ⊗ B`-comodule with
coaction `(ρ_M ⊗ ρ_N) ≫ tensorμ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def Comon.Comod.tensor (M : A.Comod) (N : B.Comod) : (A ⊗ B).Comod where
  X := M.X ⊗ N.X
  coact := (M.coact ⊗ₘ N.coact) ≫ tensorμ A.X M.X B.X N.X
  coact_counit := by
    change ((M.coact ⊗ₘ N.coact) ≫ tensorμ A.X M.X B.X N.X) ≫
      ((ε[A.X] ⊗ₘ ε[B.X]) ≫ (λ_ (𝟙_ O)).hom) ▷ (M.X ⊗ N.X) = (λ_ (M.X ⊗ N.X)).inv
    have h := tensorμ_natural ε[A.X] (𝟙 M.X) ε[B.X] (𝟙 N.X)
    simp only [tensorHom_id, id_whiskerRight] at h
    rw [comp_whiskerRight, Category.assoc, ← reassoc_of% h, tensorHom_comp_tensorHom_assoc,
      M.coact_counit, N.coact_counit]
    simp only [tensorμ, braiding_tensorUnit_right]
    monoidal
  coact_assoc := by
    have hΔ : Δ[(A ⊗ B).X] = (Δ[A.X] ⊗ₘ Δ[B.X]) ≫ tensorμ A.X A.X B.X B.X :=
      Comon.tensorObj_comul A.X B.X
    have hc : ((α_ A.X A.X M.X).hom ⊗ₘ (α_ B.X B.X N.X).hom) ≫
        tensorμ A.X (A.X ⊗ M.X) B.X (B.X ⊗ N.X) ≫ (A.X ⊗ B.X) ◁ tensorμ A.X M.X B.X N.X =
        tensorμ (A.X ⊗ A.X) M.X (B.X ⊗ B.X) N.X ≫ tensorμ A.X A.X B.X B.X ▷ (M.X ⊗ N.X) ≫
          (α_ _ _ _).hom := by
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      calc _ = 𝟙 _ ⊗≫ A.X ◁ A.X ◁ (β_ M.X B.X).hom ▷ B.X ▷ N.X ⊗≫
            A.X ◁ ((β_ A.X B.X).hom ▷ (M.X ⊗ B.X) ≫ (B.X ⊗ A.X) ◁ (β_ M.X B.X).hom) ▷ N.X ⊗≫
              𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    have h1 := tensorμ_natural (𝟙 A.X) M.coact (𝟙 B.X) N.coact
    simp only [id_tensorHom, MonoidalCategory.whiskerLeft_id] at h1
    have h2 := tensorμ_natural Δ[A.X] (𝟙 M.X) Δ[B.X] (𝟙 N.X)
    simp only [tensorHom_id, id_whiskerRight] at h2
    have key : ((M.coact ⊗ₘ N.coact) ≫ tensorμ A.X M.X B.X N.X) ≫
        (A.X ⊗ B.X) ◁ ((M.coact ⊗ₘ N.coact) ≫ tensorμ A.X M.X B.X N.X) =
        ((M.coact ⊗ₘ N.coact) ≫ tensorμ A.X M.X B.X N.X) ≫
        ((Δ[A.X] ⊗ₘ Δ[B.X]) ≫ tensorμ A.X A.X B.X B.X) ▷ (M.X ⊗ N.X) ≫
        (α_ (A.X ⊗ B.X) (A.X ⊗ B.X) (M.X ⊗ N.X)).hom := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% h1,
        tensorHom_comp_tensorHom_assoc, M.coact_assoc, N.coact_assoc,
        ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        hc, reassoc_of% h2, comp_whiskerRight, Category.assoc, Category.assoc]
    rw [hΔ]
    exact key

variable (O) in
/-- The unit comodule: `𝟙_ O` over the unit coalgebra `𝟙_ (Comon O)`, with coaction
`λ⁻¹ : 𝟙 → 𝟙 ⊗ 𝟙`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def Comon.Comod.tensorUnit : (𝟙_ (Comon O)).Comod where
  X := 𝟙_ O
  coact := (λ_ (𝟙_ O)).inv
  coact_counit := by
    change (λ_ (𝟙_ O)).inv ≫ 𝟙 (𝟙_ O) ▷ 𝟙_ O = (λ_ (𝟙_ O)).inv
    rw [id_whiskerRight, Category.comp_id]
  coact_assoc := by
    change (λ_ (𝟙_ O)).inv ≫ 𝟙_ O ◁ (λ_ (𝟙_ O)).inv =
      (λ_ (𝟙_ O)).inv ≫ (λ_ (𝟙_ O)).inv ▷ 𝟙_ O ≫ (α_ (𝟙_ O) (𝟙_ O) (𝟙_ O)).hom
    monoidal

variable (O) in
/-- An object of `coAlg+comod(O)`: an augmented coalgebra `A` (a coalgebra map `𝟙 → A`) and an
`A`-comodule `M`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
structure CoalgComodPair where
  /-- The augmented coalgebra. -/
  A : Under (𝟙_ (Comon O))
  /-- The comodule. -/
  M : A.right.Comod

namespace CoalgComodPair

/-- A map `(A, M) → (B, N)` of pairs: a map `f : A → B` of augmented coalgebras and `g : M → N`
with `(f ⊗ g) ∘ coact = coact ∘ g`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[ext]
structure Hom (P Q : CoalgComodPair O) where
  /-- The map of augmented coalgebras. -/
  f : P.A ⟶ Q.A
  /-- The map of comodules. -/
  g : P.M.X ⟶ Q.M.X
  comm : P.M.coact ≫ (f.right.hom ⊗ₘ g) = g ≫ Q.M.coact

/-- The category `coAlg+comod(O)` of coalgebra–comodule pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance category : Category (CoalgComodPair O) where
  Hom := Hom
  id P := ⟨𝟙 P.A, 𝟙 P.M.X, by
    simp only [Under.id_right, Comon.id_hom', id_tensorHom_id, Category.comp_id,
      Category.id_comp]⟩
  comp a b := ⟨a.f ≫ b.f, a.g ≫ b.g, by
    simp only [Under.comp_right, Comon.comp_hom', ← tensorHom_comp_tensorHom,
      reassoc_of% a.comm, b.comm, Category.assoc]⟩
  id_comp a := Hom.ext (Category.id_comp a.f) (Category.id_comp a.g)
  comp_id a := Hom.ext (Category.comp_id a.f) (Category.comp_id a.g)
  assoc a b c := Hom.ext (Category.assoc a.f b.f c.f) (Category.assoc a.g b.g c.g)

variable (P : CoalgComodPair O)

/-- The coaugmentation `𝟙 → A` of a pair, as a map of `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def coaug : 𝟙_ O ⟶ P.A.right.X := P.A.hom.hom

/-- An isomorphism of pairs from isomorphisms of the coalgebras and of the comodules.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def isoMk {P Q : CoalgComodPair O} (e : P.A ≅ Q.A) (i : P.M.X ≅ Q.M.X)
    (comm : P.M.coact ≫ (e.hom.right.hom ⊗ₘ i.hom) = i.hom ≫ Q.M.coact) : P ≅ Q where
  hom := ⟨e.hom, i.hom, comm⟩
  inv := ⟨e.inv, i.inv, by
    have he : e.hom.right.hom ≫ e.inv.right.hom = 𝟙 _ := by
      rw [← Comon.comp_hom', ← Under.comp_right, e.hom_inv_id, Under.id_right, Comon.id_hom']
    calc Q.M.coact ≫ (e.inv.right.hom ⊗ₘ i.inv)
        _ = i.inv ≫ (i.hom ≫ Q.M.coact) ≫ (e.inv.right.hom ⊗ₘ i.inv) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = i.inv ≫ P.M.coact := by
          rw [← comm, Category.assoc, tensorHom_comp_tensorHom, he, i.hom_inv_id,
            id_tensorHom_id, Category.comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id i.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id i.inv_hom_id

/-- The tensor product `(A₁, M₁) ⊗ (A₂, M₂) = (A₁ ⊗ A₂, M₁ ⊗ M₂)` of pairs: coaugmentation
`λ⁻¹ ≫ (e₁ ⊗ e₂)`, coaction `(ρ₁ ⊗ ρ₂) ≫ tensorμ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def tensorObj (P Q : CoalgComodPair O) : CoalgComodPair O :=
  ⟨Under.mk ((λ_ (𝟙_ (Comon O))).inv ≫ (P.A.hom ⊗ₘ Q.A.hom)), P.M.tensor Q.M⟩

/-- The tensor product `(f₁ ⊗ f₂, g₁ ⊗ g₂)` of maps of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def tensorHom {P₁ Q₁ P₂ Q₂ : CoalgComodPair O} (h₁ : P₁ ⟶ Q₁) (h₂ : P₂ ⟶ Q₂) :
    tensorObj P₁ P₂ ⟶ tensorObj Q₁ Q₂ :=
  ⟨Under.homMk (h₁.f.right ⊗ₘ h₂.f.right) (by
    change ((λ_ _).inv ≫ (P₁.A.hom ⊗ₘ P₂.A.hom)) ≫ (h₁.f.right ⊗ₘ h₂.f.right) =
      (λ_ _).inv ≫ (Q₁.A.hom ⊗ₘ Q₂.A.hom)
    rw [Category.assoc, tensorHom_comp_tensorHom, Under.w h₁.f, Under.w h₂.f]),
    h₁.g ⊗ₘ h₂.g, by
    show ((P₁.M.coact ⊗ₘ P₂.M.coact) ≫ tensorμ _ _ _ _) ≫
        ((h₁.f.right.hom ⊗ₘ h₂.f.right.hom) ⊗ₘ (h₁.g ⊗ₘ h₂.g)) =
      (h₁.g ⊗ₘ h₂.g) ≫ (Q₁.M.coact ⊗ₘ Q₂.M.coact) ≫ tensorμ _ _ _ _
    rw [Category.assoc, ← tensorμ_natural, tensorHom_comp_tensorHom_assoc, h₁.comm, h₂.comm,
      ← tensorHom_comp_tensorHom_assoc]⟩

/-- The monoidal data on pairs; the unit is `(𝟙, 𝟙)` with coaction `λ⁻¹`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (CoalgComodPair O) where
  tensorObj := tensorObj
  whiskerLeft X _ _ h := tensorHom (𝟙 X) h
  whiskerRight h X := tensorHom h (𝟙 X)
  tensorHom := tensorHom
  tensorUnit := ⟨Under.mk (𝟙 (𝟙_ (Comon O))), Comon.Comod.tensorUnit O⟩
  associator P Q R := isoMk (Under.isoMk (α_ P.A.right Q.A.right R.A.right) (by
      have key : ∀ {a b c : Comon O} (ea : 𝟙_ _ ⟶ a) (eb : 𝟙_ _ ⟶ b) (ec : 𝟙_ _ ⟶ c),
          ((λ_ _).inv ≫ (((λ_ _).inv ≫ (ea ⊗ₘ eb)) ⊗ₘ ec)) ≫ (α_ a b c).hom =
            (λ_ _).inv ≫ (ea ⊗ₘ ((λ_ _).inv ≫ (eb ⊗ₘ ec))) := by
        intro a b c ea eb ec
        have e1 : ((λ_ (𝟙_ (Comon O))).inv ≫ (ea ⊗ₘ eb)) ⊗ₘ ec =
            (λ_ _).inv ▷ 𝟙_ _ ≫ ((ea ⊗ₘ eb) ⊗ₘ ec) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
        have e2 : ea ⊗ₘ ((λ_ (𝟙_ (Comon O))).inv ≫ (eb ⊗ₘ ec)) =
            𝟙_ _ ◁ (λ_ _).inv ≫ (ea ⊗ₘ (eb ⊗ₘ ec)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        rw [e1, e2, Category.assoc, Category.assoc, associator_naturality,
          leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
          leftUnitor_inv_naturality_assoc]
      exact key P.A.hom Q.A.hom R.A.hom)) (α_ P.M.X Q.M.X R.M.X) (by
      have hα : (α_ P.A.right Q.A.right R.A.right).hom.hom =
          (α_ P.A.right.X Q.A.right.X R.A.right.X).hom := by
        refine (Functor.Monoidal.map_associator (Comon.forget O) _ _ _).trans ?_
        simp only [Comon.forget_δ, Comon.forget_μ]
        monoidal
      have key : ∀ {A₁ A₂ A₃ M₁ M₂ M₃ : O} (ρ₁ : M₁ ⟶ A₁ ⊗ M₁) (ρ₂ : M₂ ⟶ A₂ ⊗ M₂)
          (ρ₃ : M₃ ⟶ A₃ ⊗ M₃),
          ((((ρ₁ ⊗ₘ ρ₂) ≫ tensorμ _ _ _ _) ⊗ₘ ρ₃) ≫ tensorμ _ _ _ _) ≫
            ((α_ A₁ A₂ A₃).hom ⊗ₘ (α_ M₁ M₂ M₃).hom) =
          (α_ M₁ M₂ M₃).hom ≫ (ρ₁ ⊗ₘ ((ρ₂ ⊗ₘ ρ₃) ≫ tensorμ _ _ _ _)) ≫ tensorμ _ _ _ _ := by
        intro A₁ A₂ A₃ M₁ M₂ M₃ ρ₁ ρ₂ ρ₃
        have e1 : ((ρ₁ ⊗ₘ ρ₂) ≫ tensorμ A₁ M₁ A₂ M₂) ⊗ₘ ρ₃ =
            ((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₃) ≫ tensorμ A₁ M₁ A₂ M₂ ▷ (A₃ ⊗ M₃) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
        have e2 : ρ₁ ⊗ₘ ((ρ₂ ⊗ₘ ρ₃) ≫ tensorμ A₂ M₂ A₃ M₃) =
            (ρ₁ ⊗ₘ (ρ₂ ⊗ₘ ρ₃)) ≫ (A₁ ⊗ M₁) ◁ tensorμ A₂ M₂ A₃ M₃ := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
        rw [e1, e2, Category.assoc, Category.assoc, tensor_associativity,
          associator_naturality_assoc, Category.assoc]
      change ((((P.M.coact ⊗ₘ Q.M.coact) ≫ tensorμ _ _ _ _) ⊗ₘ R.M.coact) ≫ tensorμ _ _ _ _) ≫
          ((α_ P.A.right Q.A.right R.A.right).hom.hom ⊗ₘ (α_ P.M.X Q.M.X R.M.X).hom) =
        (α_ P.M.X Q.M.X R.M.X).hom ≫
          (P.M.coact ⊗ₘ ((Q.M.coact ⊗ₘ R.M.coact) ≫ tensorμ _ _ _ _)) ≫ tensorμ _ _ _ _
      rw [hα]
      exact key P.M.coact Q.M.coact R.M.coact)
  leftUnitor P := isoMk (Under.isoMk (λ_ P.A.right) (by
      have key : ∀ {a : Comon O} (ea : 𝟙_ _ ⟶ a),
          ((λ_ _).inv ≫ (𝟙 _ ⊗ₘ ea)) ≫ (λ_ a).hom = ea := by
        intro a ea
        rw [id_tensorHom, Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
      exact key P.A.hom)) (λ_ P.M.X) (by
      have hl : (λ_ P.A.right).hom.hom = (λ_ P.A.right.X).hom := by
        refine (Functor.Monoidal.map_leftUnitor (Comon.forget O) _).trans ?_
        simp only [Comon.forget_δ, Comon.forget_η]
        monoidal
      have key : ∀ {A M : O} (ρ : M ⟶ A ⊗ M),
          (((λ_ (𝟙_ O)).inv ⊗ₘ ρ) ≫ tensorμ _ _ _ _) ≫ ((λ_ A).hom ⊗ₘ (λ_ M).hom) =
            (λ_ M).hom ≫ ρ := by
        intro A M ρ
        rw [tensorHom_def', Category.assoc, Category.assoc, ← tensor_left_unitality,
          leftUnitor_naturality]
      change (((λ_ (𝟙_ O)).inv ⊗ₘ P.M.coact) ≫ tensorμ _ _ _ _) ≫
          ((λ_ P.A.right).hom.hom ⊗ₘ (λ_ P.M.X).hom) = (λ_ P.M.X).hom ≫ P.M.coact
      rw [hl]
      exact key P.M.coact)
  rightUnitor P := isoMk (Under.isoMk (ρ_ P.A.right) (by
      have key : ∀ {a : Comon O} (ea : 𝟙_ _ ⟶ a),
          ((λ_ _).inv ≫ (ea ⊗ₘ 𝟙 _)) ≫ (ρ_ a).hom = ea := by
        intro a ea
        rw [tensorHom_id, Category.assoc, rightUnitor_naturality, ← unitors_equal,
          Iso.inv_hom_id_assoc]
      exact key P.A.hom)) (ρ_ P.M.X) (by
      have hr : (ρ_ P.A.right).hom.hom = (ρ_ P.A.right.X).hom := by
        refine (Functor.Monoidal.map_rightUnitor (Comon.forget O) _).trans ?_
        simp only [Comon.forget_δ, Comon.forget_η]
        monoidal
      have key : ∀ {A M : O} (ρ : M ⟶ A ⊗ M),
          ((ρ ⊗ₘ (λ_ (𝟙_ O)).inv) ≫ tensorμ _ _ _ _) ≫ ((ρ_ A).hom ⊗ₘ (ρ_ M).hom) =
            (ρ_ M).hom ≫ ρ := by
        intro A M ρ
        rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
          ← tensor_right_unitality,
          rightUnitor_naturality]
      change ((P.M.coact ⊗ₘ (λ_ (𝟙_ O)).inv) ≫ tensorμ _ _ _ _) ≫
          ((ρ_ P.A.right).hom.hom ⊗ₘ (ρ_ P.M.X).hom) = (ρ_ P.M.X).hom ≫ P.M.coact
      rw [hr]
      exact key P.M.coact)

/-- The coalgebra component of the identity of a pair.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem id_f (P : CoalgComodPair O) : (𝟙 P : P ⟶ P).f = 𝟙 P.A := rfl
/-- The comodule component of the identity of a pair.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem id_g (P : CoalgComodPair O) : (𝟙 P : P ⟶ P).g = 𝟙 P.M.X := rfl
/-- The coalgebra component of a composite of maps of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem comp_f {P Q R : CoalgComodPair O} (h : P ⟶ Q) (k : Q ⟶ R) :
    (h ≫ k).f = h.f ≫ k.f := rfl
/-- The comodule component of a composite of maps of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem comp_g {P Q R : CoalgComodPair O} (h : P ⟶ Q) (k : Q ⟶ R) :
    (h ≫ k).g = h.g ≫ k.g := rfl

/-- Maps of pairs agreeing on the underlying coalgebra map and on the comodule map
are equal.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem hom_ext' {P Q : CoalgComodPair O} {h k : P ⟶ Q} (hf : h.f.right = k.f.right)
    (hg : h.g = k.g) : h = k :=
  Hom.ext (Under.UnderMorphism.ext hf) hg

section
variable {P₁ Q₁ P₂ Q₂ : CoalgComodPair O} (h₁ : P₁ ⟶ Q₁) (h₂ : P₂ ⟶ Q₂)
/-- The coalgebra component of `h₁ ⊗ h₂` is `f₁ ⊗ f₂`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem tensorHom_f_right : (h₁ ⊗ₘ h₂).f.right = h₁.f.right ⊗ₘ h₂.f.right := rfl
/-- The comodule component of `h₁ ⊗ h₂` is `g₁ ⊗ g₂`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem tensorHom_g : (h₁ ⊗ₘ h₂).g = h₁.g ⊗ₘ h₂.g := rfl
end
/-- The coalgebra component of `P ◁ h`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem whiskerLeft_f_right (P : CoalgComodPair O) {Q R : CoalgComodPair O} (h : Q ⟶ R) :
    (P ◁ h).f.right = P.A.right ◁ h.f.right := by
  change 𝟙 P.A.right ⊗ₘ h.f.right = _; rw [id_tensorHom]
/-- The comodule component of `P ◁ h`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem whiskerLeft_g (P : CoalgComodPair O) {Q R : CoalgComodPair O} (h : Q ⟶ R) :
    (P ◁ h).g = P.M.X ◁ h.g := id_tensorHom _ _
/-- The coalgebra component of `h ▷ P`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem whiskerRight_f_right {Q R : CoalgComodPair O} (h : Q ⟶ R) (P : CoalgComodPair O) :
    (h ▷ P).f.right = h.f.right ▷ P.A.right := by
  change h.f.right ⊗ₘ 𝟙 P.A.right = _; rw [tensorHom_id]
/-- The comodule component of `h ▷ P`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem whiskerRight_g {Q R : CoalgComodPair O} (h : Q ⟶ R) (P : CoalgComodPair O) :
    (h ▷ P).g = h.g ▷ P.M.X := tensorHom_id _ _
section
variable (P Q R : CoalgComodPair O)
/-- The coalgebra component of the associator of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem associator_hom_f_right :
    (α_ P Q R).hom.f.right = (α_ P.A.right Q.A.right R.A.right).hom := rfl
/-- The comodule component of the associator of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem associator_hom_g : (α_ P Q R).hom.g = (α_ P.M.X Q.M.X R.M.X).hom := rfl
/-- The coalgebra component of the inverse associator.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem associator_inv_f_right :
    (α_ P Q R).inv.f.right = (α_ P.A.right Q.A.right R.A.right).inv := rfl
/-- The comodule component of the inverse associator.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem associator_inv_g : (α_ P Q R).inv.g = (α_ P.M.X Q.M.X R.M.X).inv := rfl
/-- The coalgebra component of the left unitor of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem leftUnitor_hom_f_right : (λ_ P).hom.f.right = (λ_ P.A.right).hom := rfl
/-- The comodule component of the left unitor of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem leftUnitor_hom_g : (λ_ P).hom.g = (λ_ P.M.X).hom := rfl
/-- The coalgebra component of the inverse left unitor.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem leftUnitor_inv_f_right : (λ_ P).inv.f.right = (λ_ P.A.right).inv := rfl
/-- The comodule component of the inverse left unitor.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem leftUnitor_inv_g : (λ_ P).inv.g = (λ_ P.M.X).inv := rfl
/-- The coalgebra component of the right unitor of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem rightUnitor_hom_f_right : (ρ_ P).hom.f.right = (ρ_ P.A.right).hom := rfl
/-- The comodule component of the right unitor of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem rightUnitor_hom_g : (ρ_ P).hom.g = (ρ_ P.M.X).hom := rfl
/-- The coalgebra component of the inverse right unitor.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem rightUnitor_inv_f_right : (ρ_ P).inv.f.right = (ρ_ P.A.right).inv := rfl
/-- The comodule component of the inverse right unitor.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem rightUnitor_inv_g : (ρ_ P).inv.g = (ρ_ P.M.X).inv := rfl
end

/-- Reduce a law on pairs to its coalgebra and comodule components.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
scoped macro "pair_simp" : tactic => `(tactic| simp only [id_f, id_g, comp_f, comp_g,
  Under.comp_right, Under.id_right, tensorHom_f_right, tensorHom_g, whiskerLeft_f_right,
  whiskerLeft_g, whiskerRight_f_right, whiskerRight_g, associator_hom_f_right, associator_hom_g,
  leftUnitor_hom_f_right, leftUnitor_hom_g, rightUnitor_hom_f_right, rightUnitor_hom_g])

/-- The monoidal category `coAlg+comod(O)`: every law is checked componentwise, on the
coalgebra component in `Comon O` and on the comodule component in `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance monoidalCategory : MonoidalCategory (CoalgComodPair O) where
  tensorHom_def _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.tensorHom_def _ _)
    (by pair_simp; exact MonoidalCategory.tensorHom_def _ _)
  id_tensorHom_id _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.id_tensorHom_id _ _)
    (by pair_simp; exact MonoidalCategory.id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
    (by pair_simp; exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.whiskerLeft_id _ _)
    (by pair_simp; exact MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.id_whiskerRight _ _)
    (by pair_simp; exact MonoidalCategory.id_whiskerRight _ _)
  associator_naturality _ _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.associator_naturality _ _ _)
    (by pair_simp; exact MonoidalCategory.associator_naturality _ _ _)
  leftUnitor_naturality _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.leftUnitor_naturality _)
    (by pair_simp; exact MonoidalCategory.leftUnitor_naturality _)
  rightUnitor_naturality _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.rightUnitor_naturality _)
    (by pair_simp; exact MonoidalCategory.rightUnitor_naturality _)
  pentagon _ _ _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.pentagon _ _ _ _)
    (by pair_simp; exact MonoidalCategory.pentagon _ _ _ _)
  triangle _ _ := hom_ext'
    (by pair_simp; exact MonoidalCategory.triangle _ _)
    (by pair_simp; exact MonoidalCategory.triangle _ _)

/-- The braiding `(A₁, M₁) ⊗ (A₂, M₂) ≅ (A₂, M₂) ⊗ (A₁, M₁)` of pairs: the braiding of
`co-Alg(O)` on coalgebras and `β_{M₁,M₂}` on comodules (compatible with the coactions).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def braiding (P Q : CoalgComodPair O) : P ⊗ Q ≅ Q ⊗ P :=
  isoMk (Under.isoMk (β_ P.A.right Q.A.right) (by
      have key : ∀ {a b : Comon O} (ea : 𝟙_ _ ⟶ a) (eb : 𝟙_ _ ⟶ b),
          ((λ_ _).inv ≫ (ea ⊗ₘ eb)) ≫ (β_ a b).hom = (λ_ _).inv ≫ (eb ⊗ₘ ea) := by
        intro a b ea eb
        rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
          Category.assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal]
      exact key P.A.hom Q.A.hom)) (β_ P.M.X Q.M.X) (by
      have braiding_tensorμ : ∀ (X₁ X₂ Y₁ Y₂ : O),
          (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ =
            tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
        intro X₁ X₂ Y₁ Y₂
        calc _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ X₂ ▷ Y₂ ⊗≫
              Y₁ ◁ X₁ ◁ (β_ X₂ Y₂).hom ⊗≫ Y₁ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂ ⊗≫
                𝟙 _ := by
                simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
                  BraidedCategory.braiding_tensor_right_hom]
                monoidal
          _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ X₂ ▷ Y₂ ⊗≫
              Y₁ ◁ X₁ ◁ (β_ X₂ Y₂).hom ⊗≫ 𝟙 _ := by rw [SymmetricCategory.symmetry]; monoidal
          _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) := by
                rw [MonoidalCategory.tensorHom_def]; monoidal
          _ = _ := by simp only [tensorμ]; monoidal
      change ((P.M.coact ⊗ₘ Q.M.coact) ≫ tensorμ _ _ _ _) ≫
          ((β_ P.A.right.X Q.A.right.X).hom ⊗ₘ (β_ P.M.X Q.M.X).hom) =
        (β_ P.M.X Q.M.X).hom ≫ (Q.M.coact ⊗ₘ P.M.coact) ≫ tensorμ _ _ _ _
      rw [Category.assoc, ← braiding_tensorμ, BraidedCategory.braiding_naturality_assoc])

/-- The coalgebra component of the braiding of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem braiding_hom_f_right (P Q : CoalgComodPair O) :
    (braiding P Q).hom.f.right = (β_ P.A.right Q.A.right).hom := rfl
/-- The comodule component of the braiding of pairs.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
@[simp] theorem braiding_hom_g (P Q : CoalgComodPair O) :
    (braiding P Q).hom.g = (β_ P.M.X Q.M.X).hom := rfl

/-- `coAlg+comod(O)` is braided by `braiding` (laws checked componentwise).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance braidedCategory : BraidedCategory (CoalgComodPair O) where
  braiding := braiding
  braiding_naturality_right _ _ _ _ := hom_ext'
    (by
      pair_simp; simp only [braiding_hom_f_right]
      exact BraidedCategory.braiding_naturality_right _ _)
    (by
      pair_simp; simp only [braiding_hom_g]
      exact BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ := hom_ext'
    (by
      pair_simp; simp only [braiding_hom_f_right]
      exact BraidedCategory.braiding_naturality_left _ _)
    (by
      pair_simp; simp only [braiding_hom_g]
      exact BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := hom_ext'
    (by
      pair_simp; simp only [braiding_hom_f_right]
      exact BraidedCategory.hexagon_forward _ _ _)
    (by
      pair_simp; simp only [braiding_hom_g]
      exact BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := hom_ext'
    (by
      pair_simp; simp only [braiding_hom_f_right, associator_inv_f_right]
      exact BraidedCategory.hexagon_reverse _ _ _)
    (by
      pair_simp; simp only [braiding_hom_g, associator_inv_g]
      exact BraidedCategory.hexagon_reverse _ _ _)

/-- The symmetric monoidal category `coAlg+comod(O)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
instance symmetricCategory : SymmetricCategory (CoalgComodPair O) where
  symmetry _ _ := hom_ext'
    (by pair_simp; exact SymmetricCategory.symmetry _ _)
    (by pair_simp; exact SymmetricCategory.symmetry _ _)

variable (O) in
/-- The forgetful functor `coAlg+comod(O) → co-Alg_aug(O) = Under (𝟙_ (Comon O))`, `(A, M) ↦ A`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, unnumbered.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
def forget : CoalgComodPair O ⥤ Under (𝟙_ (Comon O)) where
  obj P := P.A
  map h := h.f

/-- The coface `dⁱ : co-Bar_n → co-Bar_{n+1}`: `d⁰` inserts the coaugmentation, `dⁱ`
(`0 < i ≤ n`) comultiplies the `i`-th factor `A`, `dⁿ⁺¹` is the coaction on `M`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
def coBarFace : (n : ℕ) → Fin (n + 2) →
    (coBarLevel P.A.right.X P.M.X n ⟶ coBarLevel P.A.right.X P.M.X (n + 1)) := fun n i =>
  match n, i with
  | n, ⟨0, _⟩ => (λ_ _).inv ≫ P.coaug ▷ coBarLevel P.A.right.X P.M.X n
  | 0, ⟨1, _⟩ => P.M.coact
  | n + 1, ⟨1, _⟩ => Δ[P.A.right.X] ▷ coBarLevel P.A.right.X P.M.X n ≫ (α_ _ _ _).hom
  | n + 1, ⟨i + 2, h⟩ => P.A.right.X ◁ coBarFace n ⟨i + 1, by omega⟩
  | 0, ⟨_ + 2, h⟩ => absurd h (by omega)

/-- The codegeneracy `sʲ : co-Bar_{n+1} → co-Bar_n`, the counit on the `(j+1)`-th factor `A`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
def coBarDegen : (n : ℕ) → Fin (n + 1) →
    (coBarLevel P.A.right.X P.M.X (n + 1) ⟶ coBarLevel P.A.right.X P.M.X n) := fun n i =>
  match n, i with
  | n, ⟨0, _⟩ => ε[P.A.right.X] ▷ coBarLevel P.A.right.X P.M.X n ≫ (λ_ _).hom
  | n + 1, ⟨j + 1, h⟩ => P.A.right.X ◁ coBarDegen n ⟨j, by omega⟩
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The value `co-Bar_•(A, M) ∈ O^Δ` of `(E.1)` on a pair: a cosimplicial object of `O` with
identifications of its levels, cofaces and codegeneracies with `coBarLevel`, `coBarFace`,
`coBarDegen`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
structure CoBar where
  /-- The cosimplicial object. -/
  obj : CosimplicialObject O
  /-- `obj([n]) ≅ co-Bar_n(A, M)`. -/
  iso (n : ℕ) : obj.obj ⦋n⦌ ≅ coBarLevel P.A.right.X P.M.X n
  δ_eq (n : ℕ) (i : Fin (n + 2)) : obj.δ i = (iso n).hom ≫ P.coBarFace n i ≫ (iso (n + 1)).inv
  σ_eq (n : ℕ) (i : Fin (n + 1)) : obj.σ i = (iso (n + 1)).hom ≫ P.coBarDegen n i ≫ (iso n).inv

variable {P} in
/-- The action of `(E.1)` on a map of pairs `(f, g) : (A, M) → (B, N)`, levelwise
`f^{⊗n} ⊗ g : co-Bar_n(A, M) → co-Bar_n(B, N)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
def coBarLevelMap {Q : CoalgComodPair O} (h : P ⟶ Q) :
    (n : ℕ) → (coBarLevel P.A.right.X P.M.X n ⟶ coBarLevel Q.A.right.X Q.M.X n) :=
  fun n => match n with
  | 0 => h.g
  | n + 1 => h.f.right.hom ⊗ₘ coBarLevelMap h n

/-- The map `co-Bar_•(A, M) → co-Bar_•(B, N)` of `(E.1)` on a map of pairs, pinned: a map of the
cosimplicial objects which is `coBarLevelMap` on each level.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
@[ext]
structure CoBar.Hom {Q : CoalgComodPair O} (h : P ⟶ Q) (B : P.CoBar) (B' : Q.CoBar) where
  /-- The map of cosimplicial objects. -/
  τ : B.obj ⟶ B'.obj
  τ_eq (n : ℕ) : τ.app ⦋n⦌ = (B.iso n).hom ≫ coBarLevelMap h n ≫ (B'.iso n).inv

/-- The monoidal comparison `co-Bar_n(P ⊗ Q) ≅ co-Bar_n(P) ⊗ co-Bar_n(Q)` of `(E.1)`, levelwise by
`tensorμ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
def coBarTensorIso (Q : CoalgComodPair O) : (n : ℕ) →
    (coBarLevel (P ⊗ Q).A.right.X (P ⊗ Q).M.X n ≅
      coBarLevel P.A.right.X P.M.X n ⊗ coBarLevel Q.A.right.X Q.M.X n) := fun n =>
  match n with
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (P.A.right.X ⊗ Q.A.right.X) (coBarTensorIso Q n) ≪≫
      ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩

end CoalgComodPair

variable (A : O) [BimonObj A]

/-- The functor `(E.2)` on underlying pairs: `M ↦ (A, M)`, the bialgebra `A` augmented by its
unit `η`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def Comon.Comod.toPair : (Comon.mk A).Comod ⥤ CoalgComodPair O where
  obj M := ⟨Under.mk (Comon.Hom.mk' (M := 𝟙_ (Comon O)) (N := Comon.mk A) η[A]
    (BimonObj.one_counit A) (Bimon.one_comul A)), M⟩
  map f := ⟨𝟙 _, f.hom, by
    rw [Under.id_right, Comon.id_hom', id_tensorHom]
    exact f.comm⟩
  map_id _ := CoalgComodPair.Hom.ext rfl rfl
  map_comp _ _ := CoalgComodPair.Hom.ext (Category.comp_id _).symm rfl

/-- The unit `η : 𝟙 → A` of a bimonoid, a map of coalgebras.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def Comon.unitHom : 𝟙_ (Comon O) ⟶ Comon.mk A :=
  Comon.Hom.mk' (M := 𝟙_ (Comon O)) (N := Comon.mk A) η[A] (BimonObj.one_counit A)
    (Bimon.one_comul A)

/-- The multiplication `μ : A ⊗ A → A` of a bimonoid, a map of coalgebras.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def Comon.mulHom : Comon.mk A ⊗ Comon.mk A ⟶ Comon.mk A :=
  Comon.Hom.mk' (M := Comon.mk A ⊗ Comon.mk A) (N := Comon.mk A) μ[A] (BimonObj.mul_counit A)
    (by
      change μ[A] ≫ Δ[A] = Δ[A ⊗ A] ≫ (μ[A] ⊗ₘ μ[A])
      rw [Comon.tensorObj_comul, Category.assoc]; exact BimonObj.mul_comul A)

/-- The trivial `A`-comodule on `X`, with coaction `λ⁻¹ ≫ η ▷ X`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def Comon.Comod.trivial (X : O) : (Comon.mk A).Comod where
  X := X
  coact := (λ_ X).inv ≫ η[A] ▷ X
  coact_counit := by
    change ((λ_ X).inv ≫ η[A] ▷ X) ≫ ε[A] ▷ X = (λ_ X).inv
    rw [Category.assoc, ← comp_whiskerRight, BimonObj.one_counit, id_whiskerRight,
      Category.comp_id]
  coact_assoc := by
    change ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ ((λ_ X).inv ≫ η[A] ▷ X) =
      ((λ_ X).inv ≫ η[A] ▷ X) ≫ Δ[A] ▷ X ≫ (α_ A A X).hom
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, Bimon.one_comul, MonoidalCategory.tensorHom_def]
    monoidal

/-- The pair `(A, 𝟙)`: `A` coaugmented by `η`, and `𝟙` with the trivial coaction
`λ⁻¹ ≫ η ▷ 𝟙`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def CoalgComodPair.unitPair : CoalgComodPair O :=
  ⟨Under.mk (Comon.unitHom A), Comon.Comod.trivial A (𝟙_ O)⟩

/-- The left unitor of `co-Alg(O)` lies over that of `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem Comon.leftUnitor_hom_hom (X : Comon O) : (λ_ X).hom.hom = (λ_ X.X).hom := by
  refine (Functor.Monoidal.map_leftUnitor (Comon.forget O) _).trans ?_
  simp only [Comon.forget_δ, Comon.forget_η]
  monoidal

/-- The right unitor of `co-Alg(O)` lies over that of `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem Comon.rightUnitor_hom_hom (X : Comon O) : (ρ_ X).hom.hom = (ρ_ X.X).hom := by
  refine (Functor.Monoidal.map_rightUnitor (Comon.forget O) _).trans ?_
  simp only [Comon.forget_δ, Comon.forget_η]
  monoidal

/-- The associator of `co-Alg(O)` lies over that of `O`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.1, unnumbered.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem Comon.associator_hom_hom (X Y Z : Comon O) :
    (α_ X Y Z).hom.hom = (α_ X.X Y.X Z.X).hom := by
  refine (Functor.Monoidal.map_associator (Comon.forget O) _ _ _).trans ?_
  simp only [Comon.forget_δ, Comon.forget_μ]
  monoidal

namespace CoalgComodPair

/-- The action `(μ, λ_M) : (A, 𝟙) ⊗ (A, M) → (A, M)` of `(E.2)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def actHom (M : (Comon.mk A).Comod) :
    unitPair A ⊗ (Comon.Comod.toPair A).obj M ⟶ (Comon.Comod.toPair A).obj M :=
  ⟨Under.homMk (Comon.mulHom A) (by
    change ((λ_ _).inv ≫ (Comon.unitHom A ⊗ₘ Comon.unitHom A)) ≫ Comon.mulHom A =
      Comon.unitHom A
    rw [Category.assoc, Iso.inv_comp_eq]
    ext
    rw [Comon.comp_hom', Comon.comp_hom', Comon.leftUnitor_hom_hom]
    change (η[A] ⊗ₘ η[A]) ≫ μ[A] = (λ_ (𝟙_ O)).hom ≫ η[A]
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality,
      unitors_equal]), (λ_ M.X).hom, by
    have key_act : ∀ (ρ : M.X ⟶ A ⊗ M.X),
        ((((λ_ (𝟙_ O)).inv ≫ η[A] ▷ 𝟙_ O) ⊗ₘ ρ) ≫ tensorμ A (𝟙_ O) A M.X) ≫
          (μ[A] ⊗ₘ (λ_ M.X).hom) = (λ_ M.X).hom ≫ ρ := by
      intro ρ
      have h := tensorμ_natural_left η[A] (𝟙 (𝟙_ O)) A M.X
      rw [tensorHom_id, id_whiskerRight] at h
      calc _ = (((λ_ (𝟙_ O)).inv ⊗ₘ ρ) ≫ tensorμ (𝟙_ O) (𝟙_ O) A M.X) ≫
            ((λ_ A).hom ⊗ₘ (λ_ M.X).hom) := by
            rw [← Category.comp_id ρ, ← tensorHom_comp_tensorHom, Category.comp_id,
              tensorHom_id]
            simp only [Category.assoc]
            rw [reassoc_of% h, tensorHom_comp_tensorHom, MonObj.one_mul, Category.id_comp]
        _ = _ := by
            rw [tensorHom_def', Category.assoc, Category.assoc, ← tensor_left_unitality,
              leftUnitor_naturality]
    exact key_act _⟩

/-- The unit `(η, 𝟙) : (𝟙, 𝟙) → (A, 𝟙)` of the algebra `(A, 𝟙)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def oneHom : 𝟙_ (CoalgComodPair O) ⟶ unitPair A :=
  ⟨Under.homMk (Comon.unitHom A) (Category.id_comp _), 𝟙 _, by
    change (λ_ (𝟙_ O)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ O)) = 𝟙 _ ≫ ((λ_ (𝟙_ O)).inv ≫ η[A] ▷ 𝟙_ O)
    rw [tensorHom_id, Category.id_comp]⟩

/-- The multiplication `(μ, λ) : (A, 𝟙) ⊗ (A, 𝟙) → (A, 𝟙)`. The formula `(μ, λ_𝟙)` is
our reading (the source says only that `(A, 1_O)` is naturally an algebra object);
`oneHom` is the unit, `unitPair.monObj` the laws. 1-categorical shadow: `O` an ordinary symmetric
monoidal category, `A` a bimonoid; the source's case of a symmetric monoidal ∞-category `O` is
not covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def mulHom' : unitPair A ⊗ unitPair A ⟶ unitPair A := actHom A (Comon.Comod.trivial A (𝟙_ O))

/-- The coalgebra component of the action is `μ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem actHom_f_right (M : (Comon.mk A).Comod) :
    (actHom A M).f.right = Comon.mulHom A := rfl
/-- The comodule component of the action is `λ_M`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem actHom_g (M : (Comon.mk A).Comod) : (actHom A M).g = (λ_ M.X).hom := rfl
/-- The coalgebra component of the unit is `η`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem oneHom_f_right : (oneHom A).f.right = Comon.unitHom A := rfl
/-- The comodule component of the unit is the identity.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem oneHom_g : (oneHom A).g = 𝟙 (𝟙_ O) := rfl
/-- The coalgebra component of the multiplication.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem mulHom'_f_right : (mulHom' A).f.right = Comon.mulHom A := rfl
/-- The comodule component of the multiplication.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
@[simp] theorem mulHom'_g : (mulHom' A).g = (λ_ (𝟙_ O)).hom := rfl

/-- Left unit law of `μ` in `co-Alg(O)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
private theorem unitHom_mulHom_left :
    Comon.unitHom A ▷ Comon.mk A ≫ Comon.mulHom A = (λ_ _).hom := by
  ext
  rw [Comon.comp_hom', Comon.leftUnitor_hom_hom]
  exact MonObj.one_mul A

/-- Right unit law of `μ` in `co-Alg(O)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
private theorem unitHom_mulHom_right :
    Comon.mk A ◁ Comon.unitHom A ≫ Comon.mulHom A = (ρ_ _).hom := by
  ext
  rw [Comon.comp_hom', Comon.rightUnitor_hom_hom]
  exact MonObj.mul_one A

/-- Associativity of `μ` in `co-Alg(O)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
private theorem mulHom_assoc : Comon.mulHom A ▷ Comon.mk A ≫ Comon.mulHom A =
    (α_ _ _ _).hom ≫ Comon.mk A ◁ Comon.mulHom A ≫ Comon.mulHom A := by
  ext
  rw [Comon.comp_hom', Comon.comp_hom', Comon.comp_hom', Comon.associator_hom_hom]
  exact MonObj.mul_assoc A

/-- The algebra object `(A, 𝟙)` of `coAlg+comod(O)`: multiplication `(μ, λ)`, unit
`(η, 𝟙)`. 1-categorical shadow: `O` a symmetric monoidal 1-category, `A` a bimonoid; the source's
case of a symmetric monoidal ∞-category `O` is not covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
instance unitPair.monObj : MonObj (unitPair A) where
  one := oneHom A
  mul := mulHom' A
  one_mul := hom_ext'
    (by pair_simp; simp only [oneHom_f_right, mulHom'_f_right]; exact unitHom_mulHom_left A)
    (by
      pair_simp; simp only [oneHom_g, mulHom'_g]
      exact (by simp only [id_whiskerRight, Category.id_comp] :
        𝟙 (𝟙_ O) ▷ 𝟙_ O ≫ (λ_ (𝟙_ O)).hom = (λ_ (𝟙_ O)).hom))
  mul_one := hom_ext'
    (by pair_simp; simp only [oneHom_f_right, mulHom'_f_right]; exact unitHom_mulHom_right A)
    (by
      pair_simp
      simp only [oneHom_g, mulHom'_g]
      exact (by simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, unitors_equal] :
        𝟙_ O ◁ 𝟙 (𝟙_ O) ≫ (λ_ (𝟙_ O)).hom = (ρ_ (𝟙_ O)).hom))
  mul_assoc := hom_ext'
    (by pair_simp; simp only [mulHom'_f_right]; exact mulHom_assoc A)
    (by
      pair_simp
      simp only [mulHom'_g]
      exact (by monoidal : (λ_ (𝟙_ O)).hom ▷ 𝟙_ O ≫ (λ_ (𝟙_ O)).hom =
        (α_ (𝟙_ O) (𝟙_ O) (𝟙_ O)).hom ≫ 𝟙_ O ◁ (λ_ (𝟙_ O)).hom ≫ (λ_ (𝟙_ O)).hom))

/-- The `(A, 𝟙)`-module structure on `(A, M)`, with action `(μ, λ_M)` (on the left; our reading
of the source's canonical action). 1-categorical shadow of the object part of `(E.2)`,
whose functor is `Comon.Comod.toMod`; the source's ∞-categorical case is not covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
instance toPair.modObj (M : (Comon.mk A).Comod) :
    ModObj (unitPair A) ((Comon.Comod.toPair A).obj M) where
  smul := actHom A M
  one_smul := by
    change oneHom A ▷ _ ≫ actHom A M = (λ_ _).hom
    exact hom_ext'
      (by pair_simp; simp only [oneHom_f_right, actHom_f_right]; exact unitHom_mulHom_left A)
      (by
        pair_simp; simp only [oneHom_g, actHom_g]
        exact (by simp only [id_whiskerRight, Category.id_comp] :
          𝟙 (𝟙_ O) ▷ M.X ≫ (λ_ M.X).hom = (λ_ M.X).hom))
  mul_smul := by
    change mulHom' A ▷ _ ≫ actHom A M = (α_ _ _ _).hom ≫ _ ◁ actHom A M ≫ actHom A M
    exact hom_ext'
      (by pair_simp; simp only [mulHom'_f_right, actHom_f_right]; exact mulHom_assoc A)
      (by
        pair_simp; simp only [mulHom'_g, actHom_g]
        exact (by monoidal : (λ_ (𝟙_ O)).hom ▷ M.X ≫ (λ_ M.X).hom =
          (α_ (𝟙_ O) (𝟙_ O) M.X).hom ≫ 𝟙_ O ◁ (λ_ M.X).hom ≫ (λ_ M.X).hom))

end CoalgComodPair

open CoalgComodPair in
/-- The functor `(E.2)` `A-comod(O) → (A, 𝟙)-mod(coAlg+comod(O))`, `M ↦ (A, M)` with the
action `(μ, λ_M)`, lifting `Comon.Comod.toPair`. 1-categorical shadow of `(E.2)`: `O` an
ordinary symmetric monoidal category, `A` a bimonoid; the source's ∞-categorical case is not
covered. Choices not printed in the source: left comodules, left modules, the coaugmentation `η`,
the action `(μ, λ_M)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.2).
Catalogue: rt-con-functor-comod-mod. -/
def Comon.Comod.toMod : (Comon.mk A).Comod ⥤ Mod (CoalgComodPair O) (unitPair A) where
  obj M := Mod.mk (A := unitPair A) ((Comon.Comod.toPair A).obj M)
  map {M N} f := Mod.Hom.mk'' ((Comon.Comod.toPair A).map f) (by
    change actHom A M ≫ _ = _ ◁ _ ≫ actHom A N
    exact hom_ext'
      (by
        pair_simp; simp only [actHom_f_right]
        change Comon.mulHom A ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ Comon.mulHom A
        simp only [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp])
      (by
        pair_simp; simp only [actHom_g]
        exact (leftUnitor_naturality f.hom).symm))
  map_id _ := Mod.Hom.ext ((Comon.Comod.toPair A).map_id _)
  map_comp _ _ := Mod.Hom.ext ((Comon.Comod.toPair A).map_comp _ _)

/-- The action `co-Bar_n(A) ⊗ co-Bar_n(A, M) → co-Bar_n(A, M)` of `(E.3)`, `co-Bar(A)` being
`co-Bar(A, 𝟙)`: on `(A ⊗ B) ⊗ (A ⊗ C)` it is `μ ⊗ act` after `tensorμ`, on level `0` it is `λ_M`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.3).
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
def coBarAct (M : O) : (n : ℕ) → coBarLevel A (𝟙_ O) n ⊗ coBarLevel A M n ⟶ coBarLevel A M n :=
  fun n => match n with
  | 0 => (λ_ M).hom
  | n + 1 => tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct M n)

/-- The algebra `co-Bar_n(A) = A ⊗ (A ⊗ ⋯ ⊗ 𝟙)`, by recursion from Mathlib's `MonObj (𝟙_ C)`
and `MonObj (M ⊗ N)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.3).
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
@[instance_reducible]
def coBarMonObj : (n : ℕ) → MonObj (coBarLevel A (𝟙_ O) n) := fun n => match n with
  | 0 => inferInstanceAs (MonObj (𝟙_ O))
  | n + 1 =>
    letI := coBarMonObj n
    inferInstanceAs (MonObj (A ⊗ coBarLevel A (𝟙_ O) n))

/-- The algebra structure on `co-Bar_n(A)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.3).
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
instance coBarLevel.monObj (n : ℕ) : MonObj (coBarLevel A (𝟙_ O) n) := coBarMonObj A n

/-- The `co-Bar_n(A)`-module `co-Bar_n(A, M)` of `(E.3)`, with action `coBarAct A M n` (laws by
recursion on `n`: at level `0` the unit `𝟙` acts by `λ_M`, at level `n + 1` the algebra
`A ⊗ co-Bar_n(A)` acts factorwise on `A ⊗ co-Bar_n(A, M)`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.3).
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
instance coBarLevel.modObj (M : O) (n : ℕ) :
    ModObj (coBarLevel A (𝟙_ O) n) (coBarLevel A M n) where
  smul := coBarAct A M n
  one_smul := by
    induction n with
    | zero =>
      change 𝟙 (𝟙_ O) ▷ M ≫ (λ_ M).hom = (λ_ M).hom
      rw [id_whiskerRight, Category.id_comp]
    | succ n ih =>
      change η[coBarLevel A (𝟙_ O) n] ▷ coBarLevel A M n ≫ coBarAct A M n =
        (λ_ (coBarLevel A M n)).hom at ih
      change ((λ_ (𝟙_ O)).inv ≫ (η[A] ⊗ₘ η[coBarLevel A (𝟙_ O) n])) ▷
          (A ⊗ coBarLevel A M n) ≫ tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct A M n) =
        (λ_ (A ⊗ coBarLevel A M n)).hom
      rw [comp_whiskerRight_assoc, reassoc_of% (tensorμ_natural_left η[A]
          η[coBarLevel A (𝟙_ O) n] A (coBarLevel A M n)), tensorHom_comp_tensorHom,
        MonObj.one_mul, ih]
      exact (tensor_left_unitality A (coBarLevel A M n)).symm
  mul_smul := by
    induction n with
    | zero =>
      change (λ_ (𝟙_ O)).hom ▷ M ≫ (λ_ M).hom =
        (α_ (𝟙_ O) (𝟙_ O) M).hom ≫ 𝟙_ O ◁ (λ_ M).hom ≫ (λ_ M).hom
      monoidal
    | succ n ih =>
      change μ[coBarLevel A (𝟙_ O) n] ▷ coBarLevel A M n ≫ coBarAct A M n =
        (α_ _ _ _).hom ≫ coBarLevel A (𝟙_ O) n ◁ coBarAct A M n ≫ coBarAct A M n at ih
      change (tensorμ A _ A _ ≫ (μ[A] ⊗ₘ μ[coBarLevel A (𝟙_ O) n])) ▷ (A ⊗ coBarLevel A M n) ≫
          tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct A M n) =
        (α_ (A ⊗ coBarLevel A (𝟙_ O) n) (A ⊗ coBarLevel A (𝟙_ O) n)
          (A ⊗ coBarLevel A M n)).hom ≫
          (A ⊗ coBarLevel A (𝟙_ O) n) ◁ (tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct A M n)) ≫
          tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct A M n)
      simp only [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 2 3 => rw [tensorμ_natural_left]
      slice_lhs 3 4 => rw [tensorHom_comp_tensorHom, MonObj.mul_assoc, ih,
        ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
      slice_lhs 1 3 => rw [tensor_associativity]
      slice_lhs 3 4 => rw [← tensorμ_natural_right]
      simp only [Category.assoc]

/-- The restriction `x → A ⊗ y` of a map of free modules `A ⊗ x → A ⊗ y` along the unit
`x ≅ 𝟙 ⊗ x → A ⊗ x`, which determines it: the hom-equivalence of Canon's free–forgetful
adjunction `Mod.freeForgetAdj A`, `f ↦ (λ_ X).inv ≫ η ▷ X ≫ f`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.3, unnumbered.
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
def Mod.restrictUnit {X Y : O} (f : (Mod.free A).obj X ⟶ (Mod.free A).obj Y) : X ⟶ A ⊗ Y :=
  (Mod.freeForgetAdj A).homEquiv X ((Mod.free A).obj Y) f

/-- A map of free modules is determined by its restriction along the unit.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem Mod.restrictUnit_injective {X Y : O} {g g' : (Mod.free A).obj X ⟶ (Mod.free A).obj Y}
    (h : Mod.restrictUnit A g = Mod.restrictUnit A g') : g = g' :=
  ((Mod.freeForgetAdj A).homEquiv _ _).injective h

/-- The identity restricts to the unit `λ⁻¹ ≫ η ▷ X`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem Mod.restrictUnit_id (X : O) :
    Mod.restrictUnit A (𝟙 ((Mod.free A).obj X)) = (λ_ X).inv ≫ η[A] ▷ X :=
  (Mod.freeForgetAdj A).homEquiv_id X

/-- An object of `Tot(co-Bar_•(A)-mod)`, a descent datum: `x ∈ O = co-Bar₀(A)-mod`, an
automorphism `φ` of the free module `A ⊗ x` in `co-Bar₁(A)-mod = A-mod`, with the cocycle
`d¹*φ = d⁰*φ ∘ d²*φ` over `co-Bar₂(A) = A ⊗ A` and `s⁰*φ = id`, read on generators `x → A ⊗ x`.
1-categorical shadow: `O` an ordinary symmetric monoidal category, levels `0, 1, 2` only. Not
claimed: an equivalence with the pseudo-limit over `Δ` of `[n] ↦ Mod O (coBarLevel A (𝟙_ O) n)`
(the cosimplicial category `co-Bar_•(A)-mod` is not declared).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.3, unnumbered.
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
structure CoBarDescent where
  /-- The object of `co-Bar₀(A)-mod = O`. -/
  X : O
  /-- The gluing automorphism of `A ⊗ x` in `A-mod`. -/
  φ : (Mod.free A).obj X ≅ (Mod.free A).obj X
  cocycle : Mod.restrictUnit A φ.hom ≫ A ◁ Mod.restrictUnit A φ.hom =
    Mod.restrictUnit A φ.hom ≫ Δ[A] ▷ X ≫ (α_ A A X).hom
  normal : Mod.restrictUnit A φ.hom ≫ ε[A] ▷ X = (λ_ X).inv

/-- A map of descent data: a map `x → y` of `O` intertwining the gluing automorphisms.
1-categorical shadow (descent data at levels `0, 1, 2`); the source's ∞-categorical case is not
covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.3, unnumbered.
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
@[ext]
structure CoBarDescent.Hom (D E : CoBarDescent A) where
  /-- The underlying map. -/
  hom : D.X ⟶ E.X
  comm : D.φ.hom ≫ (Mod.free A).map hom = (Mod.free A).map hom ≫ E.φ.hom

/-- The category of descent data, a 1-categorical model of `Tot(co-Bar_•(A)-mod)`.
1-categorical shadow (descent data at levels `0, 1, 2`, `O` an ordinary symmetric monoidal
category); the source's ∞-categorical case is not covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.1.3, unnumbered.
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
instance CoBarDescent.category : Category (CoBarDescent A) where
  Hom := CoBarDescent.Hom A
  id D := ⟨𝟙 D.X, by rw [Functor.map_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [Functor.map_comp, reassoc_of% f.comm, g.comm, Category.assoc]⟩
  id_comp f := CoBarDescent.Hom.ext (Category.id_comp f.hom)
  comp_id f := CoBarDescent.Hom.ext (Category.comp_id f.hom)
  assoc f g h := CoBarDescent.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Interface for `(E.4)`, not the functor itself: the level-one gluing datum (coface
`d¹ : [0] → [1]`), unique if it exists: for each comodule `M` the
`A`-linear automorphism `φ_M(a ⊗ m) = a m₋₁ ⊗ m₀` of `A ⊗ M`, given by its restriction, the
coaction.
For `A` Hopf, `φ_M` is invertible (inverse `a ⊗ m ↦ a S(m₋₁) ⊗ m₀`): a term is
`ComodToTot.ofHopf`, and the functor `(E.4)` is then `(ComodToTot.ofHopf A).functor`.
1-categorical shadow; the source's ∞-categorical case is not covered.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
structure ComodToTot where
  /-- The gluing automorphism attached to a comodule. -/
  φ (M : (Comon.mk A).Comod) : (Mod.free A).obj M.X ≅ (Mod.free A).obj M.X
  restrict (M : (Comon.mk A).Comod) : Mod.restrictUnit A (φ M).hom = M.coact

/-- The functor `(E.4)` `A-comod → Tot(co-Bar_•(A)-mod)` of a realisation `T`: `M ↦ (M, φ_M)`,
`f ↦ f` (a comodule map intertwines the `φ`, both being determined by their restrictions).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
def ComodToTot.functor (T : ComodToTot A) : (Comon.mk A).Comod ⥤ CoBarDescent A where
  obj M := ⟨M.X, T.φ M, by rw [T.restrict]; exact M.coact_assoc,
    by rw [T.restrict]; exact M.coact_counit⟩
  map {M N} f := ⟨f.hom, by
    apply Mod.restrictUnit_injective
    change (Mod.freeForgetAdj A).homEquiv _ _ ((T.φ M).hom ≫ (Mod.free A).map f.hom) =
      (Mod.freeForgetAdj A).homEquiv _ _ ((Mod.free A).map f.hom ≫ (T.φ N).hom)
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
    exact (congrArg (· ≫ A ◁ f.hom) (T.restrict M)).trans
      (f.comm.trans (congrArg (f.hom ≫ ·) (T.restrict N)).symm)⟩
  map_id _ := CoBarDescent.Hom.ext rfl
  map_comp _ _ := CoBarDescent.Hom.ext rfl

/-- The map of free modules `A ⊗ X → A ⊗ Y`, `A ◁ g ≫ α⁻¹ ≫ μ ▷ Y`, extending
`g : X → A ⊗ Y`: the inverse hom-equivalence of `Mod.freeForgetAdj A`, inverse to
`Mod.restrictUnit`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
def Mod.freeExt {X Y : O} (g : X ⟶ A ⊗ Y) : (Mod.free A).obj X ⟶ (Mod.free A).obj Y :=
  ((Mod.freeForgetAdj A).homEquiv X ((Mod.free A).obj Y)).symm g

/-- The underlying map of `Mod.freeExt`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem Mod.freeExt_hom {X Y : O} (g : X ⟶ A ⊗ Y) :
    (Mod.freeExt A g).hom = A ◁ g ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y := rfl

/-- `Mod.freeExt g` restricts to `g` along the unit.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem Mod.restrictUnit_freeExt {X Y : O} (g : X ⟶ A ⊗ Y) :
    Mod.restrictUnit A (Mod.freeExt A g) = g :=
  Equiv.apply_symm_apply _ g

/-- Restriction of a composite `Mod.freeExt g ≫ k`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem Mod.restrictUnit_freeExt_comp {X Y Z : O} (g : X ⟶ A ⊗ Y)
    (k : (Mod.free A).obj Y ⟶ (Mod.free A).obj Z) :
    Mod.restrictUnit A (Mod.freeExt A g ≫ k) = g ≫ k.hom :=
  ((Mod.freeForgetAdj A).homEquiv_naturality_right _ k).trans
    (congrArg (· ≫ k.hom) (Mod.restrictUnit_freeExt A g))

/-- The functor `(E.4)` for a Hopf monoid `A`: `φ_M = A ◁ ρ ≫ α⁻¹ ≫ μ ▷ M`, with inverse
`A ◁ ρ ≫ α⁻¹ ≫ (A ◁ S ≫ μ) ▷ M` (`S` the antipode).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.3, equation (E.4).
Catalogue: rt-con-functor-comod-tot-mod. -/
def ComodToTot.ofHopf (A : O) [HopfObj A] : ComodToTot A where
  φ M :=
    { hom := Mod.freeExt A M.coact
      inv := Mod.freeExt A (M.coact ≫ 𝒮[A] ▷ M.X)
      hom_inv_id := Mod.restrictUnit_injective A (by
        rw [Mod.restrictUnit_freeExt_comp, Mod.restrictUnit_id, Mod.freeExt_hom]
        calc M.coact ≫ A ◁ (M.coact ≫ 𝒮[A] ▷ M.X) ≫ (α_ A A M.X).inv ≫ μ[A] ▷ M.X
            _ = (M.coact ≫ A ◁ M.coact) ≫ A ◁ 𝒮[A] ▷ M.X ≫ (α_ A A M.X).inv ≫ μ[A] ▷ M.X := by
              simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
            _ = M.coact ≫ (Δ[A] ≫ A ◁ 𝒮[A] ≫ μ[A]) ▷ M.X := by
              rw [M.coact_assoc]; simp only [comp_whiskerRight, Category.assoc]; monoidal
            _ = _ := by
              rw [HopfObj.antipode_right, comp_whiskerRight, reassoc_of% M.coact_counit])
      inv_hom_id := Mod.restrictUnit_injective A (by
        rw [Mod.restrictUnit_freeExt_comp, Mod.restrictUnit_id, Mod.freeExt_hom]
        calc (M.coact ≫ 𝒮[A] ▷ M.X) ≫ A ◁ M.coact ≫ (α_ A A M.X).inv ≫ μ[A] ▷ M.X
            _ = (M.coact ≫ A ◁ M.coact) ≫ 𝒮[A] ▷ (A ⊗ M.X) ≫ (α_ A A M.X).inv ≫
                μ[A] ▷ M.X := by
              simp only [Category.assoc]; rw [← whisker_exchange_assoc]
            _ = M.coact ≫ (Δ[A] ≫ 𝒮[A] ▷ A ≫ μ[A]) ▷ M.X := by
              rw [M.coact_assoc]; simp only [comp_whiskerRight, Category.assoc]; monoidal
            _ = _ := by
              rw [HopfObj.antipode_left, comp_whiskerRight, reassoc_of% M.coact_counit]) }
  restrict M := Mod.restrictUnit_freeExt A M.coact

end Symmetric

section CoTensor

open MonoidalLeftAction MonoidalRightAction

variable (O) in
/-- The relative centre `Z_O(D) = Fun_{O-bimod}(O, D)` of an `(O, O)`-bimodule category `D`: the
`(O, O)`-bimodule functors `O ⥤ D` (`BimoduleFunctor`, with its category), `O` the
regular bimodule `BimoduleAction.regular O`.
A 1-categorical analogue of the source's co-tensor product `C_r ⊗^O C_l` of DG categories,
defined there as `Tot(co-Bar_•(C_r, O^∨, C_l))` for a monoidal DG category `O`:
there `O^∨ ⊗ E ≃ Fun(O, E)` leads to `O`-bimodule functors `O → C_r ⊗ C_l`. Here `O` is a
monoidal 1-category and `D` is an input standing for `C_r ⊗ C_l` (the right action of `O` on
`C_r`, the left one on `C_l`): no tensor product of module categories, no `O^∨`, no co-Bar of
categories and no `Tot` of DG categories are formalized here; dualizability and continuity are
not used. Not claimed: `Tot(co-Bar_•(C_r, O^∨, C_l)) ≃ Fun_{O-bimod}(O, C_r ⊗ C_l)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §D.4.1, unnumbered
(1-categorical analogue; the printed notion is `Tot(co-Bar_•(C_r, O^∨, C_l))`).
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
abbrev BimoduleCenter (D : Type*) [Category* D] [MonoidalLeftAction O D]
    [MonoidalRightAction O D] [BimoduleAction O O D] : Type _ :=
  letI : BimoduleAction O O O := BimoduleAction.regular O
  MonoidalCategory.BimoduleFunctor O O O D

variable (O) in
/-- Auxiliary: the category `BimoduleCenter O D` of `(O, O)`-bimodule functors from the regular
bimodule `O` to `D`, under the name of the source's co-tensor product. It is not
`Tot(co-Bar_•(C_r, O^∨, C_l))`, which is not declared here; `D` stands for `C_r ⊗ C_l`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §D.4.1, unnumbered
(auxiliary; the printed notion is `Tot(co-Bar_•(C_r, O^∨, C_l))`).
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
abbrev CoTensorProduct (D : Type*) [Category* D] [MonoidalLeftAction O D]
    [MonoidalRightAction O D] [BimoduleAction O O D] : Type _ :=
  letI : BimoduleAction O O O := BimoduleAction.regular O
  MonoidalCategory.BimoduleFunctor O O O D

end CoTensor

end CategoryTheory
