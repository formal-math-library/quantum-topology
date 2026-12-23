/-
The image of a Serre automorphism under a homomorphism, bundled and unbundled.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.Serre
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.OfData
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison

/-!
# Images of Serre automorphisms in the two encodings

For homomorphism data `H` between bundled symmetric monoidal bicategories, the comparison
`TensorComparison.serreSquarePasting`, taken at the images of an evaluation and
of its right adjoint between the comparisons of `H`, is inverse to the comparison
`SymmetricMonoidalHomomorphismData.imageSerreIso` of the unbundled data.

## Main results

* `Canon.Bridge.serreSquarePasting_eq`: the two comparisons agree.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

open Hom (OurData homData)

section Squares

variable {C : Type*} [Bicategory C]

/-- A vertical composite of squares, written with whiskerings up to coherence. -/
theorem comp_square_eq {a a' a'' b b' b'' : C} {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''}
    {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} (e : f ≫ v ≅ u ≫ g)
    (n : v ≫ g' ≅ f' ≫ w) :
    (Iso.refl ((f ≫ f') ≫ w) ≪⊗≫ whiskerLeftIso f n.symm ≪⊗≫ whiskerRightIso e g' ≪⊗≫
      Iso.refl (u ≫ g ≫ g')) = BicatSquare.comp e n.symm := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The square over inverses, written with whiskerings up to coherence. -/
theorem mateMap_square_eq {B : Type*} [Bicategory B] (F : B ⥤ᵖ C) {a' b' : B} (e' : a' ≌ b')
    {a b : C} (e : a ≌ b) {m n : C} {c : b ⟶ m} {d : m ⟶ F.obj b'} {f : a ⟶ n}
    {f' : n ⟶ F.obj a'} (ω : e.hom ≫ c ≫ d ≅ f ≫ f' ≫ F.map e'.hom) (c₀ : e.inv ≫ e.hom ≅ 𝟙 b)
    (hc : c₀ = e.counit)
    (u₀ : 𝟙 a' ≅ e'.hom ≫ e'.inv) (hu : u₀ = e'.unit) :
    (Iso.refl ((c ≫ d) ≫ F.map e'.inv) ≪⊗≫
      whiskerRightIso c₀.symm ((c ≫ d) ≫ F.map e'.inv) ≪⊗≫
      whiskerLeftIso e.inv (whiskerRightIso ω (F.map e'.inv)) ≪⊗≫
      whiskerLeftIso (e.inv ≫ f ≫ f')
        ((F.mapComp _ _).symm ≪≫ F.map₂Iso u₀.symm ≪≫ F.mapId _) ≪⊗≫
      Iso.refl (e.inv ≫ f ≫ f')) =
      BicatSquare.mateMap F
        (α_ f f' _ ≪≫ ω.symm : BicatSquare e.hom (F.map e'.hom) (f ≫ f') (c ≫ d)) := by
  subst hc hu
  ext
  simp only [bicategoricalIsoComp, BicatSquare.mateMap, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- A triangle transposed from a cell over the inverses, as the mate of that cell. -/
theorem triangle_square_eq {B : Type*} [Bicategory B] (F : B ⥤ᵖ C) {a' b' : B} (e' : a' ≌ b')
    {P Z : C} (e : F.obj a' ≌ P) {a : P ⟶ Z} {χ : Z ⟶ F.obj b'}
    (r : F.map e'.hom ≅ e.hom ≫ a ≫ χ) (u : 𝟙 P ≅ e.inv ≫ e.hom) (hu : u = e.counit.symm)
    (ε : F.map e'.hom ≫ F.map e'.inv ≅ 𝟙 (F.obj a'))
    (hε : ε = (F.mapComp _ _).symm ≪≫ F.map₂Iso e'.unit.symm ≪≫ F.mapId _) :
    α_ a χ (F.map e'.inv) ≪≫ Hom.triangleOfTranspose u ε r ≪≫ (ρ_ e.inv).symm =
      BicatSquare.mateMap F
        (λ_ _ ≪≫ r : BicatSquare e.hom (F.map e'.hom) (𝟙 (F.obj a')) (a ≫ χ)) := by
  subst hu hε
  ext
  simp only [Hom.triangleOfTranspose, bicategoricalIsoComp, BicatSquare.mateMap, Iso.trans_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- A composite of seven squares between identity sides, read in both directions. -/
theorem isoOfIdSides_paste₇ {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ : C} {L K : a₀ ⟶ a₇}
    {u₁ : a₀ ⟶ a₁} {u₂ : a₁ ⟶ a₂} {u₃ : a₂ ⟶ a₃} {u₄ : a₃ ⟶ a₄} {u₅ : a₄ ⟶ a₅} {u₆ : a₅ ⟶ a₆}
    {u₇ : a₆ ⟶ a₇} {v₁ : a₀ ⟶ b₁} {v₂ : b₁ ⟶ b₂} {v₃ : b₂ ⟶ b₃} {v₄ : b₃ ⟶ b₄} {v₅ : b₄ ⟶ b₅}
    {v₆ : b₅ ⟶ b₆} {v₇ : b₆ ⟶ a₇} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄}
    {f₅ : a₅ ⟶ b₅} {f₆ : a₆ ⟶ b₆} (m : L ≅ K) (m' : K ≅ v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅ ≫ v₆ ≫ v₇)
    {s₁ t₁ : BicatSquare u₁ v₁ (𝟙 a₀) f₁} {s₂ t₂ : BicatSquare u₂ v₂ f₁ f₂}
    {s₃ t₃ : BicatSquare u₃ v₃ f₂ f₃} {s₄ t₄ : BicatSquare u₄ v₄ f₃ f₄}
    {s₅ t₅ : BicatSquare u₅ v₅ f₄ f₅} {s₆ t₆ : BicatSquare u₆ v₆ f₅ f₆}
    {s₇ t₇ : BicatSquare u₇ v₇ f₆ (𝟙 a₇)} (h₁ : s₁ = t₁) (h₂ : s₂ = t₂) (h₃ : s₃ = t₃)
    (h₄ : s₄ = t₄) (h₅ : s₅ = t₅) (h₆ : s₆ = t₆) (h₇ : s₇ = t₇) :
    m ≪≫ m' ≪≫ (λ_ _).symm ≪≫
        pasteNat s₁ (pasteNat s₂ (pasteNat s₃ (pasteNat s₄ (pasteNat s₅ (pasteNat s₆ s₇))))) ≪≫
        ρ_ _ =
      (BicatSquare.isoOfIdSides (BicatSquare.paste t₁ <| BicatSquare.paste t₂ <|
          BicatSquare.paste t₃ <| BicatSquare.paste t₄ <| BicatSquare.paste t₅ <|
            BicatSquare.paste t₆ t₇) ≪≫ (m ≪≫ m').symm).symm := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
  ext
  simp [pasteNat]

end Squares

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMonData

/-- Tensoring a square with an identity square on the left. -/
theorem tensor_id_left_eq (Z : N.carrier) {a a' b b' : N.carrier} {u : a ⟶ b} {v : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (e : f ≫ v ≅ u ≫ g) :
    (N.monoidal.tensorCompLeft Z f v).symm ≪≫
        N.monoidal.tensorHomIso (Iso.refl (𝟙 Z)) e ≪≫ N.monoidal.tensorCompLeft Z u g =
      BicatSquare.tensor (BicatSquare.id (𝟙 Z)) e := by
  refine Iso.ext ?_
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso,
    Bicategory.tensorator, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc,
    SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorIso]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp [BicatSquare.id, unitors_equal]

/-- Tensoring a square with an identity square on the right. -/
theorem tensor_id_right_eq (Z : N.carrier) {a a' b b' : N.carrier} {u : a ⟶ b} {v : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (e : f ≫ v ≅ u ≫ g) :
    (N.monoidal.tensorCompRight f v Z).symm ≪≫
        N.monoidal.tensorHomIso e (Iso.refl (𝟙 Z)) ≪≫ N.monoidal.tensorCompRight u g Z =
      BicatSquare.tensor e (BicatSquare.id (𝟙 Z)) := by
  refine Iso.ext ?_
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso,
    Bicategory.tensorator, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc,
    SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorIso]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp [BicatSquare.id, unitors_equal]

variable (H : OurData M N)

/-- The cell `δ` is the triangle transposed from the cell of the right unitor `a ⟶ a ⊗ 1`. -/
theorem δ_eq_triangleOfTranspose (X : M.carrier) :
    H.δ X = Hom.ofDataδ (homData H) X := by
  refine Iso.ext ((cancel_epi (α_ _ _ _).hom).1 ?_)
  have h₁ := H.toMonoidalHomomorphismData.δFig_inv X
  have h₂ := Hom.transpose_ofDataδ (homData H) X
  unfold PrintedUnitAxiom.transpose at h₁ h₂
  exact (Equiv.injective _ (Equiv.injective _ (h₁.symm.trans h₂.symm)))

/-- The cell `δ` as a square is the mate of the square of the right unitor `a ⟶ a ⊗ 1`. -/
theorem δ_square_eq (X : M.carrier) :
    α_ _ _ _ ≪≫ H.δ X ≪≫ (ρ_ _).symm =
      BicatSquare.mateMap H.toPseudofunctor ((homData H).rightUnitorSquare X) := by
  rw [δ_eq_triangleOfTranspose H X]
  unfold Hom.ofDataδ
  exact triangle_square_eq H.toPseudofunctor
    (symmEquiv (appEquiv M.monoidal.tensorUnit.rightUnitor X))
    (symmEquiv (appEquiv N.monoidal.tensorUnit.rightUnitor (H.obj X))) _ _ rfl _ rfl

variable {X : M.carrier} (d : SerreData X)

/-- The comparisons of Serre automorphisms of the two encodings agree. -/
theorem serreSquarePasting_eq :
    TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u d.ev d.evRight
        ((homData H).imageEv d.ev) ((homData H).imageCoev d.evRight)
        ((homData H).imageEvSquare d.ev).symm ((homData H).imageCoevSquare d.evRight).symm =
      ((homData H).imageSerreIso d).symm := by
  refine isoOfIdSides_paste₇ _ _ rfl ?_ ?_ ?_ rfl ?_ ?_
  · exact (comp_square_eq _ _).trans
      (congrArg (fun t => BicatSquare.comp t _) (tensor_id_left_eq _ _))
  · exact mateMap_square_eq H.toPseudofunctor
      (appEquiv M.monoidal.associator ((X, X), d.dual))
      (appEquiv N.monoidal.associator ((H.obj X, H.obj X), H.obj d.dual)) _ _ rfl _ rfl
  · exact (comp_square_eq _ _).trans
      (congrArg (fun t => BicatSquare.comp t _) (tensor_id_right_eq _ _))
  · exact (comp_square_eq _ _).trans
      (congrArg (fun t => BicatSquare.comp t _) (tensor_id_left_eq _ _))
  · exact δ_square_eq H X

end Canon.Bridge
