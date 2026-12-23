/-
The composite of bundled homomorphism data, read unbundled.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Composite
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.OfData
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite

/-!
# The composite of homomorphism data, bundled and unbundled

The composite `SymBicatComp.compositeData` of bundled homomorphism data, read unbundled, has the
comparisons, squares and cells of the composite of the data read unbundled.

## Main results

* `Canon.Bridge.Hom.homData_compData_tensorEquiv`, `Canon.Bridge.Hom.homData_compData_assoc`
  and their companions: the two composites agree field by field.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

section Cells

variable {D : Type*} [Bicategory D]

/-- The two ways of pasting the associativity cell of a composite are inverse to one another. -/
theorem assocPasting_eq {P₀ P₁ P₂ P₃ Q₂ Q₃ S₁ S₂ U₁ U₂ R' R : D} {a : P₀ ⟶ P₁} {x : P₁ ⟶ P₂}
    {y y' : P₂ ⟶ P₃} {y'' : Q₂ ⟶ Q₃} {xy : P₁ ⟶ P₃} {c : P₂ ⟶ Q₂} {c' : P₃ ⟶ Q₃} {z : Q₃ ⟶ R}
    {u : P₀ ⟶ S₁} {v v' : S₁ ⟶ S₂} {v'' : U₁ ⟶ U₂} {uv : P₀ ⟶ S₂} {e : S₁ ⟶ U₁} {e' : S₂ ⟶ U₂}
    {g : U₁ ⟶ Q₂} {w : U₂ ⟶ R'} {h : R' ⟶ R} (T₂ : x ≫ y ≅ xy) (J₂ : y ≅ y')
    (n₂ : y' ≫ c' ≅ c ≫ y'') (T₁ : u ≫ v ≅ uv) (J₁ : v ≅ v') (n₁ : v' ≫ e' ≅ e ≫ v'')
    (ω : u ≫ e ≫ g ≅ a ≫ x ≫ c) (W : v'' ≫ w ≫ h ≅ g ≫ y'' ≫ z)
    (W' : g ≫ y'' ≫ z ≅ v'' ≫ w ≫ h) (hW : W'.hom = W.inv) :
    (whiskerRightIso T₁.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ e' w h) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (whiskerRightIso J₁ _ ≪≫ n₁) _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ W ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ω _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso n₂.symm _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ y' c' z) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (whiskerLeftIso x J₂.symm ≪≫ T₂) _)).inv =
    (whiskerLeftIso a (whiskerRightIso T₂.symm (c' ≫ z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso x ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso J₂ c' ≪≫ n₂) z ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ω.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u (α_ _ _ _ ≪≫ whiskerLeftIso e W' ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso J₁ e' ≪≫ n₁).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso v (α_ e' w h).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso T₁ _).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, hW]
  bicategory

/-- The two ways of pasting the left unit cell of a composite are inverse to one another. -/
theorem leftUnitPasting_eq {P S S₂ U U₂ R' R : D} {l : P ⟶ R} {u : P ⟶ S} {v v' : S ⟶ S₂}
    {uv : P ⟶ S₂} {e : S ⟶ U} {e' : S₂ ⟶ U₂} {v'' : U ⟶ U₂} {w : U₂ ⟶ R'} {h : R' ⟶ R}
    {g : U ⟶ R} (T : u ≫ v ≅ uv) (J : v ≅ v') (n : v' ≫ e' ≅ e ≫ v'') (γ : l ≅ u ≫ e ≫ g)
    (W : g ≅ v'' ≫ w ≫ h) (W' : v'' ≫ w ≫ h ≅ g) (hW : W'.hom = W.inv) :
    (γ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ W) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso n.symm _) ≪≫ whiskerLeftIso _ (α_ v' e' _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso u J.symm ≪≫ T) _ ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm).inv =
    (whiskerRightIso T.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ e' w h) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso J e' ≪≫ n) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ W') ≪≫ γ.symm).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, hW]
  bicategory

/-- The two ways of pasting the braiding cell of a composite are inverse to one another. -/
theorem braidPasting_eq {P P' Q Q' R R' : D} {b : P ⟶ P'} {c : P ⟶ Q} {c' : P' ⟶ Q'}
    {b' : Q ⟶ Q'} {w : Q ⟶ R} {w' : Q' ⟶ R'} {b'' : R ⟶ R'} (u : b ≫ c' ≅ c ≫ b')
    (S : b' ≫ w' ≅ w ≫ b'') (S' : w ≫ b'' ≅ b' ≫ w') (hS : S'.hom = S.inv) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso u w' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ S ≪≫
      (α_ _ _ _).symm).inv =
    (α_ _ _ _ ≪≫ whiskerLeftIso _ S' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso u.symm w' ≪≫
      α_ _ _ _).hom := by
  simp [hS]

/-- An isomorphism of composites of three reversed. -/
theorem mapComp₃_conj_inv {C : Type*} [Bicategory C] (K : C ⥤ᵖ D) {a b c d b' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (e : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') :
    (K.mapComp₃ f' g' h').symm.hom ≫ K.map₂ e.inv ≫ (K.mapComp₃ f g h).hom =
      ((K.mapComp₃ f g h).symm ≪≫ K.map₂Iso e ≪≫ K.mapComp₃ f' g' h').inv := by
  simp

/-- The transpose of a triangle precomposed with a 2-cell. -/
theorem transpose_whiskerRight_comp {P Y X : D} {l : P ⟶ Y} {l' : Y ⟶ P} {h : X ⟶ Y} {h' : Y ⟶ X}
    (al : l ⊣ l') (ah : h ⊣ h') {c d : P ⟶ X} (φ : c ⟶ d) (γ : d ≫ h ⟶ l) :
    PrintedUnitAxiom.transpose al ah (φ ▷ h ≫ γ) =
      l' ◁ φ ≫ PrintedUnitAxiom.transpose al ah γ := by
  rw [← cancel_mono (λ_ h').inv, Category.assoc,
    ← PrintedUnitAxiom.mateEquiv_comp_rightUnitor_inv,
    ← PrintedUnitAxiom.mateEquiv_comp_rightUnitor_inv, Category.assoc,
    PrintedUnitAxiom.mateEquiv_whiskerRight_comp]

/-- The transpose of two triangles pasted along an edge is pasted from their transposes. -/
theorem transpose_comp {P Y Z X : D} {l : P ⟶ Y} {l' : Y ⟶ P} {m : Z ⟶ Y} {m' : Y ⟶ Z}
    {h : X ⟶ Y} {h' : Y ⟶ X} (al : l ⊣ l') (am : m ⊣ m') (ah : h ⊣ h') {x : P ⟶ Z} {y : Z ⟶ X}
    (γ : x ≫ m ⟶ l) (γ' : y ≫ h ⟶ m) :
    PrintedUnitAxiom.transpose al ah ((α_ x y h).hom ≫ x ◁ γ' ≫ γ) =
      (α_ l' x y).inv ≫ PrintedUnitAxiom.transpose al am γ ▷ y ≫
        PrintedUnitAxiom.transpose am ah γ' := by
  rw [← cancel_mono (λ_ h').inv, ← PrintedUnitAxiom.mateEquiv_comp_rightUnitor_inv]
  simp only [Category.assoc]
  rw [PrintedUnitAxiom.mateEquiv_square_triangle ah al am (γ ≫ (ρ_ l).inv) γ',
    PrintedUnitAxiom.mateEquiv_comp_rightUnitor_inv]
  bicategory

/-- The transpose of the image of a triangle is the image of its transpose. -/
theorem transpose_map {C : Type*} [Bicategory C] (K : C ⥤ᵖ D) {P Y X : C} {l : P ⟶ Y}
    {l' : Y ⟶ P} {h : X ⟶ Y} {h' : Y ⟶ X} (al : l ⊣ l') (ah : h ⊣ h') {c : P ⟶ X}
    (γ : c ≫ h ⟶ l) :
    PrintedUnitAxiom.transpose (K.mapAdjunction al) (K.mapAdjunction ah)
        ((K.mapComp c h).inv ≫ K.map₂ γ) =
      (K.mapComp l' c).inv ≫ K.map₂ (PrintedUnitAxiom.transpose al ah γ) := by
  have hl : K.map₂ (λ_ h').hom = (K.mapComp (𝟙 Y) h').hom ≫ (K.mapId Y).hom ▷ K.map h' ≫
      (λ_ (K.map h')).hom := K.map₂_left_unitor h'
  have ha : ∀ {a b c' d : C} (f : a ⟶ b) (g : b ⟶ c') (k : c' ⟶ d), K.map₂ (α_ f g k).inv =
      (K.mapComp f (g ≫ k)).hom ≫ K.map f ◁ (K.mapComp g k).hom ≫ (α_ _ _ _).inv ≫
        (K.mapComp f g).inv ▷ K.map k ≫ (K.mapComp (f ≫ g) k).inv :=
    fun f g k => SymBicatComp.core_map₂_associator_inv K f g k
  simp only [PrintedUnitAxiom.transpose, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply]
  simp [Pseudofunctor.mapAdjunction, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, BicatSquare.map₂_rightUnitor_inv, hl, ha]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp

/-- The adjunction mapped by a composite is mapped by the factors in turn. -/
theorem mapAdjunction_comp {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C) (K : C ⥤ᵖ D)
    {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) :
    (F.comp K).mapAdjunction adj = K.mapAdjunction (F.mapAdjunction adj) := by
  have ext' : ∀ {x y : D} {u : x ⟶ y} {v : y ⟶ x} {A A' : u ⊣ v},
      A.unit = A'.unit → A.counit = A'.counit → A = A' := by
    rintro x y u v ⟨η, ε, _, _⟩ ⟨η', ε', _, _⟩ (rfl : η = η') (rfl : ε = ε')
    rfl
  refine ext' ?_ ?_ <;> simp only [Pseudofunctor.mapAdjunction, PrelaxFunctor.map₂_comp,
    Category.assoc, Pseudofunctor.comp] <;>
    erw [Iso.trans_inv, Iso.trans_hom] <;>
    simp only [PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom] <;>
    exact Category.assoc _ _ _

/-- The transpose of the pasted right unit cell of a composite. -/
theorem transpose_rightUnitPasting {P S S₂ U U₂ R' R : D} {l : P ⟶ R} {u : P ⟶ S} {v v' : S ⟶ S₂}
    {uv : P ⟶ S₂} {e : S ⟶ U} {e' : S₂ ⟶ U₂} {v'' : U ⟶ U₂} {w : U₂ ⟶ R'} {h : R' ⟶ R}
    {m : U ⟶ R} {l' : R ⟶ P} {m' : R ⟶ U} {h' : R ⟶ R'} (al : l ⊣ l') (am : m ⊣ m')
    (ah : h ⊣ h') (T : u ≫ v ≅ uv) (J : v ≅ v') (n : v' ≫ e' ≅ e ≫ v'')
    (γ' : v'' ≫ w ≫ h ≅ m) (γ : u ≫ e ≫ m ≅ l) (T' : uv ≅ u ≫ v')
    (hT : T'.hom = T.inv ≫ u ◁ J.hom) :
    PrintedUnitAxiom.transpose al ah ((α_ uv (e' ≫ w) h).hom ≫
        (whiskerRightIso T' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (α_ e' w h) ≪≫ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso _ (whiskerRightIso n _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ γ') ≪≫ γ).hom) =
      l' ◁ (α_ u e (v'' ≫ w) ≪≫ whiskerLeftIso u ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso J e' ≪≫ n).symm w ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso T (e' ≫ w)).inv ≫ (α_ _ _ _).inv ≫
        PrintedUnitAxiom.transpose al am ((α_ u e m).hom ≫ γ.hom) ▷ (v'' ≫ w) ≫
        PrintedUnitAxiom.transpose am ah ((α_ v'' w h).hom ≫ γ'.hom) := by
  rw [← transpose_comp al am ah, ← transpose_whiskerRight_comp]
  congr 1
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, hT]
  bicategory

/-- The transpose of the image of a triangle in three edges. -/
theorem transpose_map₃ {C : Type*} [Bicategory C] (K : C ⥤ᵖ D) {P S Y X : C} {l : P ⟶ Y}
    {l' : Y ⟶ P} {h : X ⟶ Y} {h' : Y ⟶ X} (al : l ⊣ l') (ah : h ⊣ h') {f : P ⟶ S} {g : S ⟶ X}
    (δ : f ≫ g ≫ h ≅ l) :
    PrintedUnitAxiom.transpose (K.mapAdjunction al) (K.mapAdjunction ah)
        ((α_ _ _ _).hom ≫ ((K.mapComp₃ f g h).symm ≪≫ K.map₂Iso δ).hom) =
      (K.mapComp₃ l' f g).inv ≫
        K.map₂ (PrintedUnitAxiom.transpose al ah ((α_ f g h).hom ≫ δ.hom)) := by
  have e : (α_ (K.map f) (K.map g) (K.map h)).hom ≫
      ((K.mapComp₃ f g h).symm ≪≫ K.map₂Iso δ).hom =
    (K.mapComp f g).inv ▷ K.map h ≫
      ((K.mapComp (f ≫ g) h).inv ≫ K.map₂ ((α_ f g h).hom ≫ δ.hom)) := by
    simp [Pseudofunctor.mapComp₃, Pseudofunctor.map₂_associator]
  rw [e, transpose_whiskerRight_comp, transpose_map K al ah]
  simp [Pseudofunctor.mapComp₃]

/-- The inverse of a pasted right unit cell. -/
theorem rightUnitPasting_inv {R P U R' : D} {h' h'' : R ⟶ R'} {l' : R ⟶ P} {x : P ⟶ U}
    {m' : R ⟶ U} {y : U ⟶ R'} {c : P ⟶ R'} (X : h' ≅ h'') (W : h'' ≅ m' ≫ y) (δ : m' ≅ l' ≫ x)
    (Φ : x ≫ y ≅ c) {tK : l' ≫ x ⟶ m'} {tH : m' ≫ y ⟶ h'} (hK : tK = δ.inv)
    (hH : tH = W.inv ≫ X.inv) :
    l' ◁ Φ.inv ≫ (α_ l' x y).inv ≫ tK ▷ y ≫ tH =
      (X ≪≫ W ≪≫ whiskerRightIso δ y ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso l' Φ).inv := by
  subst hK hH
  simp

/-- Adjoint equivalences on the same 1-morphisms with the same unit are equal. -/
theorem equivalence_eq {a b : D} {f : a ⟶ b} {g : b ⟶ a} {η η' : 𝟙 a ≅ f ≫ g}
    {ε ε' : g ≫ f ≅ 𝟙 b} {h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm}
    {h' : leftZigzagIso η' ε' = λ_ f ≪≫ (ρ_ f).symm} (e : η.hom = η'.hom) :
    (⟨f, g, η, ε, h⟩ : a ≌ b) = ⟨f, g, η', ε', h'⟩ := by
  obtain rfl : η = η' := Iso.ext e
  have he : ε.hom = ε'.hom := by
    refine Canon.whiskerLeft_injective_of_iso (f := f) (g := g) ε ?_
    have he' := congrArg Iso.hom (h.trans h'.symm)
    simp [leftZigzagIso, bicategoricalIsoComp] at he'
    rwa [cancel_epi, cancel_epi] at he'
  obtain rfl : ε = ε' := Iso.ext he
  rfl

/-- Two pastings of the unit of a composite equivalence agree. -/
theorem unitPasting_eq {a b c : D} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (u : 𝟙 a ≅ f ≫ f') (v : 𝟙 b ≅ g ≫ g') :
    (u ≪≫ whiskerLeftIso f ((λ_ _).symm ≪≫ whiskerRightIso v f') ≪≫
        whiskerLeftIso f (α_ g g' f') ≪≫ (α_ f g (g' ≫ f')).symm).hom =
      (u ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso v f' ≪≫ α_ g g' f') ≪≫
        (α_ f g (g' ≫ f')).symm).hom := by
  simp

/-- Two pastings of the unit of a composite equivalence agree. -/
theorem unitPasting_eq' {a b c : D} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    (u : 𝟙 a ≅ f ≫ f') (v : 𝟙 b ≅ g ≫ g') :
    (u ≪≫ whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso f v) f' ≪⊗≫
        Iso.refl ((f ≫ g) ≫ g' ≫ f')).hom =
      (u ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso v f' ≪≫ α_ g g' f') ≪≫
        (α_ f g (g' ≫ f')).symm).hom := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom]
  bicategory

end Cells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {L : SymMonBicat.{w₃, v₃, u₃}}

attribute [local instance] symMonData

variable (H : OurData M N) (K : OurData N L)

open SymmetricMonoidalHomomorphismData in
/-- The tensor squares of the two composites agree. -/
theorem homData_compData_nat {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    (homData (SymBicatComp.compositeData H K)).tensorComparisonNat f g =
      compTensorNat (homData H) (homData K) f g := by
  ext
  exact rfl

open SymmetricMonoidalHomomorphismData in
/-- The cells `ω` of the two composites agree. -/
theorem homData_compData_assoc (a b c : M.carrier) :
    (homData (SymBicatComp.compositeData H K)).associativityCell a b c =
      compAssociativityCell (homData H) (homData K) a b c := by
  refine Iso.ext ?_
  exact assocPasting_eq
    (SymmetricMonoidalBicategoryData.compTensorLeft (B := L.carrier) (K.obj (H.obj a))
      (K.χ.hom.app (H.obj b, H.obj c)) (K.map (H.χ.hom.app (b, c))))
    (SymmetricMonoidalBicategoryData.tensorIso (B := L.carrier) (K.mapId (H.obj a)).symm
      (Iso.refl (K.map (H.χ.hom.app (b, c)))))
    (Bicategory.tensorComparisonNat K.χ.hom (𝟙 (H.obj a)) (H.χ.hom.app (b, c)))
    (SymmetricMonoidalBicategoryData.compTensorRight (B := L.carrier)
      (K.χ.hom.app (H.obj a, H.obj b)) (K.map (H.χ.hom.app (a, b))) (K.obj (H.obj c)))
    (SymmetricMonoidalBicategoryData.tensorIso (B := L.carrier)
      (Iso.refl (K.map (H.χ.hom.app (a, b)))) (K.mapId (H.obj c)).symm)
    (Bicategory.tensorComparisonNat K.χ.hom (H.χ.hom.app (a, b)) (𝟙 (H.obj c)))
    (K.ω (H.obj a) (H.obj b) (H.obj c))
    ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.ω a b c) ≪≫ K.mapComp₃ _ _ _) _
    (mapComp₃_conj_inv K.toPseudofunctor (H.ω a b c))

open SymmetricMonoidalHomomorphismData in
/-- The cells `γ` of the two composites agree. -/
theorem homData_compData_left (a : M.carrier) :
    (homData (SymBicatComp.compositeData H K)).leftUnitCell a =
      compLeftUnitCell (homData H) (homData K) a := by
  refine Iso.ext ?_
  exact leftUnitPasting_eq
    (SymmetricMonoidalBicategoryData.compTensorRight (B := L.carrier)
      K.ι.hom (K.map H.ι.hom) (K.obj (H.obj a)))
    (SymmetricMonoidalBicategoryData.tensorIso (B := L.carrier)
      (Iso.refl (K.map H.ι.hom)) (K.mapId (H.obj a)).symm)
    (Bicategory.tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj a)))
    (K.γ (H.obj a))
    (K.map₂Iso (H.γ a) ≪≫ K.mapComp₃ _ _ _)
    ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.γ a).symm) rfl

open SymmetricMonoidalHomomorphismData in
/-- The cells for the right unit of the two composites agree. -/
theorem homData_compData_right (a : M.carrier) :
    (homData (SymBicatComp.compositeData H K)).rightUnitCell a =
      compRightUnitCell (homData H) (homData K) a := by
  refine Iso.ext_inv ?_
  refine (MonoidalHomomorphismData.δFig_inv
    (SymBicatComp.compMonoidal H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData) a).trans ?_
  refine ((congrArg (fun A => PrintedUnitAxiom.transpose _ A _)
    (mapAdjunction_comp H.toPseudofunctor K.toPseudofunctor
      (M.monoidal.tensorUnit.rAdjunction a))).trans
    (transpose_rightUnitPasting (L.monoidal.tensorUnit.rAdjunction (K.obj (H.obj a)))
      (K.mapAdjunction (N.monoidal.tensorUnit.rAdjunction (H.obj a)))
      (K.mapAdjunction (H.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a)))
      (SymmetricMonoidalBicategoryData.compTensorLeft (B := L.carrier) (K.obj (H.obj a))
        K.ι.hom (K.map H.ι.hom))
      (SymmetricMonoidalBicategoryData.tensorIso (B := L.carrier) (K.mapId (H.obj a)).symm
        (Iso.refl (K.map H.ι.hom)))
      (Bicategory.tensorComparisonNat K.χ.hom (𝟙 (H.obj a)) H.ι.hom)
      ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.δ a)) (K.δ (H.obj a))
      (L.monoidal.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
        (tensorator L.monoidal.tensor _ _ _ _).symm ≪≫
        whiskerLeftIso _ (L.monoidal.tensorHomIso (K.mapId _).symm (Iso.refl _)))
      ?_)).trans ?_
  · simp [TensorAssociator.tensorHomIso, tensorator]
    rfl
  exact rightUnitPasting_inv (K.map₂Iso (H.δFig a)) _ (K.δFig (H.obj a)) _
    (K.toMonoidalHomomorphismData.δFig_inv (H.obj a)).symm
    ((transpose_map₃ K.toPseudofunctor _ _ (H.δ a)).trans
      (congrArg (fun t => _ ≫ K.map₂ t) (H.toMonoidalHomomorphismData.δFig_inv a).symm))

open SymmetricMonoidalHomomorphismData in
/-- The cells `u` of the two composites agree. -/
theorem homData_compData_braiding (a b : M.carrier) :
    (homData (SymBicatComp.compositeData H K)).braidingCell a b =
      compBraidingCell (homData H) (homData K) a b := by
  refine Iso.ext ?_
  exact braidPasting_eq (K.u (H.obj a) (H.obj b)) (K.mapSquare (H.u a b))
    (BicatSquare.mapPseudofunctor K.toPseudofunctor (H.u a b).symm) 
    (by simp [Pseudofunctor.mapSquare]; rfl)

/-- The comparisons `χ` of the two composites agree. -/
theorem homData_compData_tensorEquiv (a b : M.carrier) :
    (homData (SymBicatComp.compositeData H K)).tensorComparison a b =
      SymmetricMonoidalHomomorphismData.compEquivalence (homData K)
        ((homData K).tensorComparison (H.obj a) (H.obj b)) ((homData H).tensorComparison a b) := by
  refine equivalence_eq ?_
  exact unitPasting_eq (SymBicatComp.unitIsoApp K.χ.unit (H.obj a, H.obj b))
    ((K.mapId _).symm ≪≫ K.map₂Iso (SymBicatComp.unitIsoApp H.χ.unit (a, b)) ≪≫ K.mapComp _ _)

/-- The comparisons `ι` of the two composites agree. -/
theorem homData_compData_unitEquiv :
    (homData (SymBicatComp.compositeData H K)).unitComparison =
      SymmetricMonoidalHomomorphismData.compEquivalence (homData K)
        (homData K).unitComparison (homData H).unitComparison := by
  refine equivalence_eq ?_
  exact unitPasting_eq' K.ι.unit ((K.mapId _).symm ≪≫ K.map₂Iso H.ι.unit ≪≫ K.mapComp _ _)

end Canon.Bridge.Hom
