/-
Monoidal transformations of functors of two variables and their restrictions to the two factors.
-/
import Canon.Lemmas.BraidedDualizability.ProductSections

/-!
# Transformations of functors of two variables from their restrictions

Let `F` and `F'` be monoidal functors of two variables. A monoidal transformation between them is
determined by its restrictions to the two factors (`natTrans_ext_of_sections`). If `F` and `F'` are
braided for the componentwise braiding, every pair of monoidal isomorphisms between their
restrictions comes from a monoidal isomorphism (`exists_natIso_of_sections`). The functor
`(X, Y) ↦ T X ⊗ S Y` restricts to `T` and `S` (`exists_section_isos`), and every braided functor
with these restrictions is isomorphic to it (`exists_iso_prod_tensor`).
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory MonoidalCategory TensorCat PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]
  {F F' : C × D ⥤ Z} [F.Monoidal] [F'.Monoidal]

/-- A monoidal transformation of functors of two variables is determined by its restrictions to the
two factors. -/
theorem natTrans_ext_of_sections {α β : F ⟶ F'} [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (hL : ∀ X : C, α.app (X, 𝟙_ D) = β.app (X, 𝟙_ D))
    (hR : ∀ Y : D, α.app (𝟙_ C, Y) = β.app (𝟙_ C, Y)) : α = β := by
  have key : ∀ γ : F ⟶ F', NatTrans.IsMonoidal γ → ∀ p : C × D,
      (prodSectIso F).hom.app p ≫ γ.app p =
        (γ.app (p.1, 𝟙_ D) ⊗ₘ γ.app (𝟙_ C, p.2)) ≫ (prodSectIso F').hom.app p := by
    intro γ hγ p
    change (μ F (p.1, 𝟙_ D) (𝟙_ C, p.2) ≫ F.map (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom)) ≫
      γ.app (p.1, p.2) = _ ≫ μ F' (p.1, 𝟙_ D) (𝟙_ C, p.2) ≫
        F'.map (Prod.mkHom (ρ_ p.1).hom (λ_ p.2).hom)
    rw [Category.assoc, γ.naturality, ← reassoc_of% (hγ.tensor (p.1, 𝟙_ D) (𝟙_ C, p.2))]
  ext p
  have h := key α inferInstance p
  rw [hL, hR, ← key β inferInstance p] at h
  exact (cancel_epi _).1 h

/-- A tensor product of morphisms, of which the second carries one morphism to the unit object to
another, is compatible with the right unit constraints. -/
theorem tensorHom_comp_rightUnitor {X X' U U' : Z} (a : X ⟶ X') (b : U ⟶ U') {e : U ⟶ 𝟙_ Z}
    {e' : U' ⟶ 𝟙_ Z} (h : b ≫ e' = e) :
    (a ⊗ₘ b) ≫ X' ◁ e' ≫ (ρ_ X').hom = (X ◁ e ≫ (ρ_ X).hom) ≫ a := by
  rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality, ← h]
  simp

/-- A tensor product of morphisms, of which the first carries one morphism to the unit object to
another, is compatible with the left unit constraints. -/
theorem tensorHom_comp_leftUnitor {X X' U U' : Z} (a : X ⟶ X') (b : U ⟶ U') {e : U ⟶ 𝟙_ Z}
    {e' : U' ⟶ 𝟙_ Z} (h : b ≫ e' = e) :
    (b ⊗ₘ a) ≫ e' ▷ X' ≫ (λ_ X').hom = (e ▷ X ≫ (λ_ X).hom) ≫ a := by
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality, ← h]
  simp

variable (F) in
/-- At the objects of the first factor, the comparison of a functor of two variables with the tensor
product of its restrictions is the right unit constraint. -/
theorem prodSectIso_app_left (X : C) : (prodSectIso F).hom.app (X, 𝟙_ D) =
    F.obj (X, 𝟙_ D) ◁ η F ≫ (ρ_ (F.obj (X, 𝟙_ D))).hom := by
  have h : Prod.mkHom (ρ_ X).hom (λ_ (𝟙_ D)).hom = (ρ_ ((X, 𝟙_ D) : C × D)).hom :=
    Prod.ext rfl unitors_equal
  change μ F (X, 𝟙_ D) (𝟙_ C, 𝟙_ D) ≫ F.map (Prod.mkHom (ρ_ X).hom (λ_ (𝟙_ D)).hom) = _
  rw [h, Functor.LaxMonoidal.right_unitality F, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

variable (F) in
/-- At the objects of the second factor, the comparison of a functor of two variables with the
tensor product of its restrictions is the left unit constraint. -/
theorem prodSectIso_app_right (Y : D) : (prodSectIso F).hom.app (𝟙_ C, Y) =
    η F ▷ F.obj (𝟙_ C, Y) ≫ (λ_ (F.obj (𝟙_ C, Y))).hom := by
  have h : Prod.mkHom (ρ_ (𝟙_ C)).hom (λ_ Y).hom = (λ_ ((𝟙_ C, Y) : C × D)).hom :=
    Prod.ext unitors_equal.symm rfl
  change μ F (𝟙_ C, 𝟙_ D) (𝟙_ C, Y) ≫ F.map (Prod.mkHom (ρ_ (𝟙_ C)).hom (λ_ Y).hom) = _
  rw [h, Functor.LaxMonoidal.left_unitality F, ← comp_whiskerRight_assoc,
    Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  rfl

/-- A morphism that is compatible with the unit constraints of two functors is compatible with their
inverses. -/
theorem comp_η_of_ε_comp {t : F.obj (𝟙_ (C × D)) ⟶ F'.obj (𝟙_ (C × D))}
    (h : (ε F ≫ F.map (𝟙 _)) ≫ t = ε F' ≫ F'.map (𝟙 _)) : t ≫ η F' = η F := by
  rw [F.map_id, F'.map_id, Category.comp_id, Category.comp_id] at h
  rw [← cancel_epi (ε F), reassoc_of% h, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

variable [BraidedCategory Z]

/-- Monoidal transformations `T ⟶ T'` and `S ⟶ S'` give a monoidal transformation of the functors
`(X, Y) ↦ T X ⊗ S Y` and `(X, Y) ↦ T' X ⊗ S' Y`. -/
theorem isMonoidal_prod_tensor {T T' : C ⥤ Z} {S S' : D ⥤ Z} [T.Monoidal] [T'.Monoidal]
    [S.Monoidal] [S'.Monoidal] {t : T ⟶ T'} {s : S ⟶ S'} (ht : NatTrans.IsMonoidal t)
    (hs : NatTrans.IsMonoidal s) :
    NatTrans.IsMonoidal (Functor.whiskerRight (NatTrans.prod t s) (tensor Z)) :=
  have : NatTrans.IsMonoidal (NatTrans.prod t s) :=
    { unit := Prod.hom_ext ht.unit hs.unit
      tensor := fun x y => Prod.hom_ext (ht.tensor x.1 y.1) (hs.tensor x.2 y.2) }
  inferInstance

variable [BraidedCategory C] [BraidedCategory D]

/-- A braided functor of two variables whose restrictions to the two factors are `T` and `S` has the
values `T X ⊗ S Y`. -/
theorem exists_iso_prod_tensor (hF : IsProdBraided F) {T : C ⥤ Z} {S : D ⥤ Z} [T.Monoidal]
    [S.Monoidal] (t : Prod.sectL C (𝟙_ D) ⋙ F ≅ T) (ht : NatTrans.IsMonoidal t.hom)
    (s : Prod.sectR (𝟙_ C) D ⋙ F ≅ S) (hs : NatTrans.IsMonoidal s.hom) :
    ∃ i : F ≅ T.prod S ⋙ tensor Z, NatTrans.IsMonoidal i.hom := by
  have := isMonoidal_prodSectIso F rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hF
  have := isMonoidal_prod_tensor ht hs
  refine ⟨(prodSectIso F).symm ≪≫ Functor.isoWhiskerRight (NatIso.prod t s) (tensor Z), ?_⟩
  change NatTrans.IsMonoidal
    ((prodSectIso F).inv ≫ Functor.whiskerRight (NatTrans.prod t.hom s.hom) (tensor Z))
  infer_instance

/-- Monoidal isomorphisms between the restrictions to the two factors of two braided functors of two
variables come from a monoidal isomorphism of the functors. -/
theorem exists_natIso_of_sections (hF : IsProdBraided F) (hF' : IsProdBraided F')
    (a : Prod.sectL C (𝟙_ D) ⋙ F ≅ Prod.sectL C (𝟙_ D) ⋙ F') (ha : NatTrans.IsMonoidal a.hom)
    (b : Prod.sectR (𝟙_ C) D ⋙ F ≅ Prod.sectR (𝟙_ C) D ⋙ F') (hb : NatTrans.IsMonoidal b.hom) :
    ∃ ψ : F ≅ F', NatTrans.IsMonoidal ψ.hom ∧ (∀ X : C, ψ.hom.app (X, 𝟙_ D) = a.hom.app X) ∧
      ∀ Y : D, ψ.hom.app (𝟙_ C, Y) = b.hom.app Y := by
  have := isMonoidal_prodSectIso F rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hF
  have := isMonoidal_prodSectIso F' rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hF'
  have := isMonoidal_prod_tensor ha hb
  refine ⟨(prodSectIso F).symm ≪≫ Functor.isoWhiskerRight (NatIso.prod a b) (tensor Z) ≪≫
    prodSectIso F', ?_, fun X => ?_, fun Y => ?_⟩
  · change NatTrans.IsMonoidal ((prodSectIso F).inv ≫
      Functor.whiskerRight (NatTrans.prod a.hom b.hom) (tensor Z) ≫ (prodSectIso F').hom)
    infer_instance
  · refine (cancel_epi ((prodSectIso F).hom.app (X, 𝟙_ D))).1 ?_
    refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
    change (a.hom.app X ⊗ₘ b.hom.app (𝟙_ D)) ≫ (prodSectIso F').hom.app (X, 𝟙_ D) = _
    rw [prodSectIso_app_left, prodSectIso_app_left]
    exact tensorHom_comp_rightUnitor _ _ (comp_η_of_ε_comp hb.unit)
  · refine (cancel_epi ((prodSectIso F).hom.app (𝟙_ C, Y))).1 ?_
    refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
    change (a.hom.app (𝟙_ C) ⊗ₘ b.hom.app Y) ≫ (prodSectIso F').hom.app (𝟙_ C, Y) = _
    rw [prodSectIso_app_right, prodSectIso_app_right]
    exact tensorHom_comp_leftUnitor _ _ (comp_η_of_ε_comp ha.unit)

omit [BraidedCategory C] [BraidedCategory D] in
/-- A monoidal functor of two variables with the values `T X ⊗ S Y` restricts to `T` and to `S`. -/
theorem exists_section_isos {T : C ⥤ Z} {S : D ⥤ Z} [T.Monoidal] [S.Monoidal]
    (i : F ≅ T.prod S ⋙ tensor Z) (hi : NatTrans.IsMonoidal i.hom) :
    (∃ t : Prod.sectL C (𝟙_ D) ⋙ F ≅ T, NatTrans.IsMonoidal t.hom) ∧
      ∃ s : Prod.sectR (𝟙_ C) D ⋙ F ≅ S, NatTrans.IsMonoidal s.hom := by
  have h₁ := isMonoidal_sectLCompProdCompTensorIso T S rfl (fun _ _ => rfl)
  have h₂ := isMonoidal_sectRCompProdCompTensorIso T S rfl (fun _ _ => rfl)
  refine ⟨⟨Functor.isoWhiskerLeft _ i ≪≫ sectLCompProdCompTensorIso T S, ?_⟩,
    ⟨Functor.isoWhiskerLeft _ i ≪≫ sectRCompProdCompTensorIso T S, ?_⟩⟩
  · rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance

/-- A functor of two variables that is monoidally isomorphic to a braided one is braided. -/
theorem isProdBraided_of_iso (i : F ≅ F') (hi : NatTrans.IsMonoidal i.hom) (h : IsProdBraided F') :
    IsProdBraided F := by
  intro x x' y y'
  rw [← cancel_mono (i.hom.app _), Category.assoc, Category.assoc, i.hom.naturality,
    reassoc_of% (hi.tensor (x, y) (x', y')), h x x' y y', BraidedCategory.braiding_naturality_assoc]
  exact congrArg (_ ≫ ·) (hi.tensor (x', y') (x, y)).symm

end ComparisonTheorems.MonoidalBimodule

end
