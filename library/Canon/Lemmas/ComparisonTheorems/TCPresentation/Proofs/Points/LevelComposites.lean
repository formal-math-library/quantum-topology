import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelDiagram

/-!
# Composites of the transformations of morphisms of level diagrams

The transformation of diagrams of a composite of two morphisms of level diagrams is isomorphic to
the composite of their transformations, and the transformation of an identity is the identity.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelTransComp`: the isomorphism of composites.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- 2-cells of two adjacent squares that are filled by triangles are compatible with the composites
of the sides. -/
theorem square_comp_of_faces {B : Type*} [Bicategory B] {x y z x' y' z' : B} {a : x ⟶ x'}
    {b : y ⟶ y'} {c : z ⟶ z'} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    {h' : x' ⟶ z'} {l : x ⟶ y'} {m : y ⟶ z'} {n : x ⟶ z'} {p₁ : a ≫ f' ≅ l} {q₁ : f ≫ b ≅ l}
    {p₂ : b ≫ g' ≅ m} {q₂ : g ≫ c ≅ m} {p₃ : a ≫ h' ≅ n} {q₃ : h ≫ c ≅ n} {e : f ≫ g ≅ h}
    {e' : f' ≫ g' ≅ h'} {r : l ≫ g' ≅ n} {s : f ≫ m ≅ n}
    (h₁ : p₁.hom ▷ g' ≫ r.hom = (α_ a f' g').hom ≫ a ◁ e'.hom ≫ p₃.hom)
    (h₂ : q₁.hom ▷ g' ≫ r.hom = (α_ f b g').hom ≫ f ◁ p₂.hom ≫ s.hom)
    (h₃ : e.hom ▷ c ≫ q₃.hom = (α_ f g c).hom ≫ f ◁ q₂.hom ≫ s.hom) :
    a ◁ e'.hom ≫ (p₃ ≪≫ q₃.symm).hom =
      ((α_ a f' g').inv ≫ (p₁ ≪≫ q₁.symm).hom ▷ g' ≫ (α_ f b g').hom ≫
        f ◁ (p₂ ≪≫ q₂.symm).hom ≫ (α_ f g c).inv) ≫ e.hom ▷ c := by
  rw [← cancel_mono q₃.hom, ← cancel_epi (α_ a f' g').hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₃,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← h₁, whiskerLeft_inv_hom_assoc, ← h₂, inv_hom_whiskerRight_assoc]

/-- A transformation with identities as 1-cells and unitors as 2-cells is the identity. -/
theorem Diagrams.eq_id_of_app {K : SSet.{u}} {B : Type*} [Bicategory B] {X : Diagrams K B}
    {σ : X ⟶ X} (h : ∀ x, σ.app x = 𝟙 (X.as.obj x))
    (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y), (σ.naturality e).hom =
      eqToHom (by rw [h]) ≫ (ρ_ (X.as.map e)).hom ≫ (λ_ (X.as.map e)).inv ≫
        eqToHom (by rw [h])) : σ = 𝟙 X := by
  obtain ⟨f, α, hα⟩ := σ
  obtain rfl : f = fun x => 𝟙 (X.as.obj x) := funext h
  refine Trans.ext rfl (heq_of_eq ?_)
  funext x y e
  exact Iso.ext ((h' e).trans (by simp; rfl))

namespace Points

variable {k : Type w} [Field k] {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
  {L M O : LevelData k m (Fin (a + 1))}

/-- The transformation of a composite of morphisms of level diagrams is the composite of their
transformations. -/
def levelTransComp {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (e : F.comp G ≅ H) :
    (levelTrans P L M).obj F ≫ (levelTrans P M O).obj G ≅ (levelTrans P L O).obj H :=
  Diagrams.isoMk (fun s => Place.arrowComp e (Category.comp_id (𝟙 (placeAt P s)))) fun E =>
    square_comp_of_faces
      (Place.arrowComp_assoc (LevelHom.idCompIso F) e e (LevelHom.idCompIso H)
        (fun _ _ _ _ _ => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)) _
        (Category.comp_id (placeHom P E)) _ _)
      (Place.arrowComp_assoc (LevelHom.compIdIso F) e (LevelHom.idCompIso G) e
        (fun _ _ _ _ _ => congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)) _ _ _
        (Category.id_comp (placeHom P E)))
      (Place.arrowComp_assoc e (LevelHom.compIdIso H) (LevelHom.compIdIso G) e
        (fun _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm) _ _ _ _)

/-- The transformation of an identity is the identity. -/
theorem levelTrans_id : (levelTrans P L L).obj (LevelHom.id L) = 𝟙 (levelDiagram P L) := by
  refine Diagrams.eq_id_of_app (fun s => Place.arrow_id (placeAt P s)) fun {x y} E => ?_
  have h := Place.arrowComp_id_right (u := placeHom P E) rfl (LevelHom.idCompIso (LevelHom.id L))
    (fun _ _ _ _ _ => Category.comp_id _) (Category.comp_id _) rfl
    (congrArg (_ ≫ ·) (Place.arrow_id (placeAt P y)))
  have h' := Place.arrowComp_id_left (u := placeHom P E) rfl (LevelHom.compIdIso (LevelHom.id L))
    (fun _ _ _ _ _ => Category.comp_id _) (Category.id_comp _) rfl
    (congrArg (· ≫ _) (Place.arrow_id (placeAt P x)))
  have h'' : Place.arrowComp (LevelHom.compIdIso (LevelHom.id L)) (Category.id_comp
      (placeHom P E)) = eqToIso (congrArg (· ≫ _) (Place.arrow_id (placeAt P x))) ≪≫ λ_ _ :=
    Iso.ext h'
  refine (congrArg₂ (· ≫ ·) h (congrArg Iso.inv h'')).trans ?_
  exact Category.assoc _ _ _

end Points

end ComparisonTheorems.TCPresentation
