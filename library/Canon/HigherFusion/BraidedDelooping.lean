import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The monoidal delooping of a braided category

The one-object bicategory of a braided monoidal category `B`, in which `X` followed by `Y` is
`X ⊗ Y`, is a monoidal bicategory: the tensor product of two 1-morphisms is again `⊗`, and a
braiding gives the interchange between tensor product and composition. As composition is written in
the order of arrows, it is the inverse of the braiding of `B` that gives back `B` as the braided
category of endomorphisms of the unit.

## Main definitions

* `HigherFusion.deloopTensor B`: the tensor product, with the braiding as interchange.
* `HigherFusion.braidedDelooping B`: the monoidal bicategory, with the inverse braiding.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory MonoidalCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

variable (B : Type u) [Category.{v} B] [MonoidalCategory B]

section Relabelling

variable {B}

/-- Unit components commute with a commuting square. -/
theorem unitTrans_natural {x x' y y' : B} {p : x ⟶ x'} {q : y ⟶ y'} {e : x ≅ y} {e' : x' ≅ y'}
    (h : p ≫ e'.hom = e.hom ≫ q) :
    p ▷ 𝟙_ B ≫ ((ρ_ x').hom ≫ e'.hom ≫ (λ_ y').inv) =
      ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ≫ 𝟙_ B ◁ q := by
  simp [reassoc_of% h]

/-- Unit components commute with identity comparisons. -/
theorem unitTrans_id {x y : B} {p : x ⟶ 𝟙_ B} {q : y ⟶ 𝟙_ B} {e : x ≅ y}
    (h : e.hom ≫ q = p) :
    ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ≫ 𝟙_ B ◁ q =
      p ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom ≫ (ρ_ (𝟙_ B)).inv := by
  rw [← h]
  monoidal

/-- Unit components commute with comparisons of composites. -/
theorem unitTrans_comp {w z x x' y y' : B} {p : w ⟶ x ⊗ x'} {q : z ⟶ y ⊗ y'} {d : w ≅ z}
    {e : x ≅ y} {e' : x' ≅ y'} (h : d.hom ≫ q = p ≫ (e.hom ⊗ₘ e'.hom)) :
    ((ρ_ w).hom ≫ d.hom ≫ (λ_ z).inv) ≫ 𝟙_ B ◁ q =
      p ▷ 𝟙_ B ≫ (α_ x x' (𝟙_ B)).hom ≫ x ◁ ((ρ_ x').hom ≫ e'.hom ≫ (λ_ y').inv) ≫
        (α_ x (𝟙_ B) y').inv ≫ ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ▷ y' ≫
        (α_ (𝟙_ B) y y').hom := by
  rw [MonoidalCategory.tensorHom_def'] at h
  calc _ = (ρ_ w).hom ≫ (d.hom ≫ q) ≫ (λ_ (y ⊗ y')).inv := by simp
    _ = _ := by rw [h]; monoidal

/-- Going forth and back through unit components. -/
theorem unitTrans_roundTrip {x y : B} (e : x ≅ y) :
    (α_ x (𝟙_ B) (𝟙_ B)).inv ≫ ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ▷ 𝟙_ B ≫
        (α_ (𝟙_ B) y (𝟙_ B)).hom ≫ 𝟙_ B ◁ ((ρ_ y).hom ≫ e.inv ≫ (λ_ x).inv) ≫
        (α_ (𝟙_ B) (𝟙_ B) x).inv =
      x ◁ (λ_ (𝟙_ B)).hom ≫ (ρ_ x).hom ≫ (λ_ x).inv ≫ (λ_ (𝟙_ B)).inv ▷ x := by
  calc _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The unit square of such a round trip. -/
theorem unitTrans_unit {x y : B} (e : x ≅ y) :
    x ◁ (λ_ (𝟙_ B)).inv ≫ ((α_ x (𝟙_ B) (𝟙_ B)).inv ≫
        ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ▷ 𝟙_ B ≫ (α_ (𝟙_ B) y (𝟙_ B)).hom ≫
        𝟙_ B ◁ ((ρ_ y).hom ≫ e.inv ≫ (λ_ x).inv) ≫ (α_ (𝟙_ B) (𝟙_ B) x).inv) =
      ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (λ_ (𝟙_ B)).inv ▷ x := by
  rw [unitTrans_roundTrip]
  monoidal

/-- The counit square of such a round trip. -/
theorem unitTrans_counit {x y : B} (e : x ≅ y) :
    y ◁ (λ_ (𝟙_ B)).hom ≫ ((ρ_ y).hom ≫ (λ_ y).inv) =
      ((α_ y (𝟙_ B) (𝟙_ B)).inv ≫ ((ρ_ y).hom ≫ e.inv ≫ (λ_ x).inv) ▷ 𝟙_ B ≫
        (α_ (𝟙_ B) x (𝟙_ B)).hom ≫ 𝟙_ B ◁ ((ρ_ x).hom ≫ e.hom ≫ (λ_ y).inv) ≫
        (α_ (𝟙_ B) (𝟙_ B) y).inv) ≫ (λ_ (𝟙_ B)).hom ▷ y := by
  have h := unitTrans_roundTrip e.symm
  rw [Iso.symm_hom, Iso.symm_inv] at h
  rw [h]
  monoidal

variable {X : Type u₁} [Bicategory.{w₁, v₁} X]
  {F G : Pseudofunctor X (MonoidalSingleObj B)}

/-- An isomorphism of two homomorphisms into a delooping on all 1-morphisms, as a transformation
with unit components. -/
def deloopTrans (e : ∀ {a b : X} (f : a ⟶ b), (F.map f : B) ≅ G.map f)
    (hn : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g),
      (F.map₂ η : (F.map f : B) ⟶ F.map g) ≫ (e g).hom = (e f).hom ≫ G.map₂ η)
    (hi : ∀ a : X, (e (𝟙 a)).hom ≫ ((G.mapId a).hom : (G.map (𝟙 a) : B) ⟶ 𝟙_ B) =
      ((F.mapId a).hom : (F.map (𝟙 a) : B) ⟶ 𝟙_ B))
    (hc : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      (e (f ≫ g)).hom ≫
          ((G.mapComp f g).hom : (G.map (f ≫ g) : B) ⟶ (G.map f : B) ⊗ (G.map g : B)) =
        ((F.mapComp f g).hom : (F.map (f ≫ g) : B) ⟶ (F.map f : B) ⊗ (F.map g : B)) ≫
          ((e f).hom ⊗ₘ (e g).hom)) :
    F ⟶ G where
  app _ := (𝟙_ B : B)
  naturality f := ρ_ (F.map f : B) ≪≫ e f ≪≫ (λ_ (G.map f : B)).symm
  naturality_naturality η := unitTrans_natural (hn η)
  naturality_id a := unitTrans_id (hi a)
  naturality_comp f g := unitTrans_comp (hc f g)

/-- Such an isomorphism, as an equivalence of homomorphisms into a delooping. -/
noncomputable def deloopEquiv (e : ∀ {a b : X} (f : a ⟶ b), (F.map f : B) ≅ G.map f)
    (hn : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g),
      (F.map₂ η : (F.map f : B) ⟶ F.map g) ≫ (e g).hom = (e f).hom ≫ G.map₂ η)
    (hi : ∀ a : X, (e (𝟙 a)).hom ≫ ((G.mapId a).hom : (G.map (𝟙 a) : B) ⟶ 𝟙_ B) =
      ((F.mapId a).hom : (F.map (𝟙 a) : B) ⟶ 𝟙_ B))
    (hc : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      (e (f ≫ g)).hom ≫
          ((G.mapComp f g).hom : (G.map (f ≫ g) : B) ⟶ (G.map f : B) ⊗ (G.map g : B)) =
        ((F.mapComp f g).hom : (F.map (f ≫ g) : B) ⟶ (F.map f : B) ⊗ (F.map g : B)) ≫
          ((e f).hom ⊗ₘ (e g).hom)) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := deloopTrans e hn hi hc)
    (g := deloopTrans (fun f => (e f).symm)
      (fun η => by simp [Iso.eq_inv_comp, ← reassoc_of% (hn η)])
      (fun a => by simp [Iso.inv_comp_eq, hi a])
      (fun f g => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, reassoc_of% (hc f g)]
        simp only [MonoidalCategory.tensorHom_comp_tensorHom, Iso.symm_hom, Iso.hom_inv_id,
          MonoidalCategory.id_tensorHom_id]
        exact (Category.comp_id _).symm))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => (λ_ (𝟙_ B)).symm) fun f => unitTrans_unit (e f))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => λ_ (𝟙_ B)) fun f => unitTrans_counit (e f))

end Relabelling

variable [BraidedCategory B]

/-- The tensor product of the delooping of a braided category: the tensor product of `B` on
1-morphisms and 2-morphisms, the comparison with composition exchanging the middle factors. -/
@[simps]
def deloopTensor :
    Pseudofunctor (MonoidalSingleObj B × MonoidalSingleObj B) (MonoidalSingleObj B) where
  obj _ := MonoidalSingleObj.star B
  map f := (f.1 : B) ⊗ f.2
  map₂ {_ _ f g} η := ((η.1 : (f.1 : B) ⟶ g.1) ⊗ₘ (η.2 : (f.2 : B) ⟶ g.2))
  map₂_id f := by
    exact id_tensorHom_id _ _
  map₂_comp {_ _ f g h} η θ := by
    change (((η.1 : (f.1 : B) ⟶ g.1) ≫ θ.1) ⊗ₘ ((η.2 : (f.2 : B) ⟶ g.2) ≫ θ.2)) = _
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  mapId _ := λ_ (𝟙_ B)
  mapComp f g :=
    { hom := tensorμ (f.1 : B) g.1 f.2 g.2
      inv := tensorδ (f.1 : B) g.1 f.2 g.2
      hom_inv_id := tensorμ_tensorδ _ _ _ _
      inv_hom_id := tensorδ_tensorμ _ _ _ _ }
  map₂_whisker_left {a b c} f {g h} η := by
    change (((f.1 : B) ◁ (η.1 : (g.1 : B) ⟶ h.1)) ⊗ₘ ((f.2 : B) ◁ (η.2 : (g.2 : B) ⟶ h.2))) =
      tensorμ (f.1 : B) g.1 f.2 g.2 ≫
        ((f.1 : B) ⊗ f.2) ◁ ((η.1 : (g.1 : B) ⟶ h.1) ⊗ₘ (η.2 : (g.2 : B) ⟶ h.2)) ≫
          tensorδ (f.1 : B) h.1 f.2 h.2
    have h := tensorμ_natural (𝟙 (f.1 : B)) (η.1 : (g.1 : B) ⟶ _) (𝟙 (f.2 : B)) (η.2 : (g.2 : B) ⟶ _)
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id] at h
    rw [← reassoc_of% h, tensorμ_tensorδ, Category.comp_id]
  map₂_whisker_right {a b c f g} η h := by
    change (((η.1 : (f.1 : B) ⟶ g.1) ▷ (h.1 : B)) ⊗ₘ ((η.2 : (f.2 : B) ⟶ g.2) ▷ (h.2 : B))) =
      tensorμ (f.1 : B) h.1 f.2 h.2 ≫
        ((η.1 : (f.1 : B) ⟶ g.1) ⊗ₘ (η.2 : (f.2 : B) ⟶ g.2)) ▷ ((h.1 : B) ⊗ h.2) ≫
          tensorδ (g.1 : B) h.1 g.2 h.2
    have e := tensorμ_natural (η.1 : (f.1 : B) ⟶ _) (𝟙 (h.1 : B)) (η.2 : (f.2 : B) ⟶ _) (𝟙 (h.2 : B))
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight] at e
    rw [← reassoc_of% e, tensorμ_tensorδ, Category.comp_id]
  map₂_associator {a b c d} f g h := by
    change ((α_ (f.1 : B) g.1 h.1).hom ⊗ₘ (α_ (f.2 : B) g.2 h.2).hom) =
      tensorμ ((f.1 : B) ⊗ g.1) h.1 (f.2 ⊗ g.2) h.2 ≫
        tensorμ (f.1 : B) g.1 f.2 g.2 ▷ ((h.1 : B) ⊗ h.2) ≫
          (α_ ((f.1 : B) ⊗ f.2) (g.1 ⊗ g.2) (h.1 ⊗ h.2)).hom ≫
            ((f.1 : B) ⊗ f.2) ◁ tensorδ (g.1 : B) h.1 g.2 h.2 ≫
              tensorδ (f.1 : B) (g.1 ⊗ h.1) f.2 (g.2 ⊗ h.2)
    rw [reassoc_of% (associator_monoidal (f.1 : B) g.1 h.1 f.2 g.2 h.2),
      ← MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_tensorδ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, tensorμ_tensorδ, Category.comp_id]
  map₂_left_unitor {a b} f := by
    change ((λ_ (f.1 : B)).hom ⊗ₘ (λ_ (f.2 : B)).hom) =
      tensorμ (𝟙_ B) f.1 (𝟙_ B) f.2 ≫ (λ_ (𝟙_ B)).hom ▷ ((f.1 : B) ⊗ f.2) ≫
        (λ_ ((f.1 : B) ⊗ f.2)).hom
    exact leftUnitor_monoidal _ _
  map₂_right_unitor {a b} f := by
    change ((ρ_ (f.1 : B)).hom ⊗ₘ (ρ_ (f.2 : B)).hom) =
      tensorμ (f.1 : B) (𝟙_ B) f.2 (𝟙_ B) ≫ ((f.1 : B) ⊗ f.2) ◁ (λ_ (𝟙_ B)).hom ≫
        (ρ_ ((f.1 : B) ⊗ f.2)).hom
    exact rightUnitor_monoidal _ _

/-- The tensor product of the delooping with the associator of `B`. -/
noncomputable def deloopTensorAssociator : Bicategory.TensorAssociator (MonoidalSingleObj B) where
  tensor := deloopTensor B
  associator := deloopEquiv (fun f => α_ (f.1.1 : B) f.1.2 f.2)
    (fun η => associator_naturality η.1.1 η.1.2 η.2)
    (fun _ => by
      change (α_ (𝟙_ B) (𝟙_ B) (𝟙_ B)).hom ≫
          ((𝟙 (𝟙_ B) ⊗ₘ (𝟙 (𝟙_ B) ⊗ₘ 𝟙 (𝟙_ B))) ≫ (𝟙 (𝟙_ B) ⊗ₘ (λ_ (𝟙_ B)).hom) ≫
            (λ_ (𝟙_ B)).hom) =
        ((λ_ (𝟙_ B)).hom ⊗ₘ 𝟙 (𝟙_ B)) ≫ (λ_ (𝟙_ B)).hom
      monoidal)
    (fun {_ _ _} f g => by
      change (α_ ((f.1.1 : B) ⊗ g.1.1) (f.1.2 ⊗ g.1.2) (f.2 ⊗ g.2)).hom ≫
          ((𝟙 ((f.1.1 : B) ⊗ g.1.1) ⊗ₘ
              (𝟙 ((f.1.2 : B) ⊗ g.1.2) ⊗ₘ 𝟙 ((f.2 : B) ⊗ g.2))) ≫
            (𝟙 ((f.1.1 : B) ⊗ g.1.1) ⊗ₘ tensorμ (f.1.2 : B) g.1.2 f.2 g.2) ≫
            tensorμ (f.1.1 : B) g.1.1 (f.1.2 ⊗ f.2) (g.1.2 ⊗ g.2)) =
        ((tensorμ (f.1.1 : B) g.1.1 f.1.2 g.1.2 ⊗ₘ 𝟙 ((f.2 : B) ⊗ g.2)) ≫
          tensorμ ((f.1.1 : B) ⊗ f.1.2) (g.1.1 ⊗ g.1.2) f.2 g.2) ≫
          ((α_ (f.1.1 : B) f.1.2 f.2).hom ⊗ₘ (α_ (g.1.1 : B) g.1.2 g.2).hom)
      simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp,
        Category.assoc]
      exact (tensor_associativity (f.1.1 : B) g.1.1 f.1.2 g.1.2 f.2 g.2).symm)

/-- The unit of the delooping, with the unitors of `B`. -/
noncomputable def deloopTensorUnit : CategoryTheory.TensorUnit (deloopTensorAssociator B) where
  unit := MonoidalSingleObj.star B
  leftUnitor := deloopEquiv (fun f => λ_ (f : B))
    (fun {_ _ f g} η => by
      change (𝟙 (𝟙_ B) ⊗ₘ (η : (f : B) ⟶ g)) ≫ (λ_ (g : B)).hom =
        (λ_ (f : B)).hom ≫ (η : (f : B) ⟶ g)
      simp)
    (fun _ => by
      change (λ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B) =
        (𝟙 (𝟙_ B) ⊗ₘ 𝟙 (𝟙_ B)) ≫ (λ_ (𝟙_ B)).hom
      monoidal)
    (fun {_ _ _} f g => by
      change (λ_ ((f : B) ⊗ g)).hom ≫ 𝟙 ((f : B) ⊗ g) =
        (((ρ_ (𝟙_ B)).inv ⊗ₘ 𝟙 ((f : B) ⊗ g)) ≫ tensorμ (𝟙_ B) (𝟙_ B) f g) ≫
          ((λ_ (f : B)).hom ⊗ₘ (λ_ (g : B)).hom)
      simp only [MonoidalCategory.tensorHom_id, show (ρ_ (𝟙_ B)).inv = (λ_ (𝟙_ B)).inv by monoidal,
        Category.comp_id,
        Category.assoc]
      exact tensor_left_unitality (f : B) g)
  rightUnitor := deloopEquiv (fun f => ρ_ (f : B))
    (fun {_ _ f g} η => by
      change ((η : (f : B) ⟶ g) ⊗ₘ 𝟙 (𝟙_ B)) ≫ (ρ_ (g : B)).hom =
        (ρ_ (f : B)).hom ≫ (η : (f : B) ⟶ g)
      rw [MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality _)
    (fun _ => by
      change (ρ_ (𝟙_ B)).hom ≫ 𝟙 (𝟙_ B) =
        (𝟙 (𝟙_ B) ⊗ₘ 𝟙 (𝟙_ B)) ≫ (λ_ (𝟙_ B)).hom
      monoidal)
    (fun {_ _ _} f g => by
      change (ρ_ ((f : B) ⊗ g)).hom ≫ 𝟙 ((f : B) ⊗ g) =
        ((𝟙 ((f : B) ⊗ g) ⊗ₘ (λ_ (𝟙_ B)).inv) ≫ tensorμ (f : B) g (𝟙_ B) (𝟙_ B)) ≫
          ((ρ_ (f : B)).hom ⊗ₘ (ρ_ (g : B)).hom)
      simp only [MonoidalCategory.id_tensorHom, Category.comp_id, Category.assoc]
      exact tensor_right_unitality (f : B) g)

/-- The unit cell of the pentagon. -/
abbrev unitPentagon : (𝟙_ B ⊗ 𝟙_ B) ⊗ 𝟙_ B ⊗ (𝟙_ B ⊗ 𝟙_ B) ≅ 𝟙_ B ⊗ 𝟙_ B :=
  ((λ_ (𝟙_ B)) ⊗ᵢ (((Iso.refl (𝟙_ B)) ⊗ᵢ (λ_ (𝟙_ B))) ≪≫ λ_ (𝟙_ B)))

/-- The pentagon of associators commutes with the unit cell. -/
theorem unitPentagon_natural (f g h k : B) :
    (((f ⊗ g) ⊗ h) ⊗ k) ◁ (unitPentagon B).hom ≫
        ((α_ (((f ⊗ g) ⊗ h) ⊗ k) (𝟙_ B) (𝟙_ B)).inv ≫ ((ρ_ (((f ⊗ g) ⊗ h) ⊗ k)).hom ≫ (α_ (f ⊗ g) h k).hom ≫ (λ_ ((f ⊗ g) ⊗ (h ⊗ k))).inv) ▷ (𝟙_ B) ≫ (α_ (𝟙_ B) ((f ⊗ g) ⊗ (h ⊗ k)) (𝟙_ B)).hom ≫ (𝟙_ B) ◁ ((ρ_ ((f ⊗ g) ⊗ (h ⊗ k))).hom ≫ (α_ f g (h ⊗ k)).hom ≫ (λ_ (f ⊗ (g ⊗ (h ⊗ k)))).inv) ≫ (α_ (𝟙_ B) (𝟙_ B) (f ⊗ (g ⊗ (h ⊗ k)))).inv) =
      ((α_ (((f ⊗ g) ⊗ h) ⊗ k) ((𝟙_ B) ⊗ (𝟙_ B)) ((𝟙_ B) ⊗ ((𝟙_ B) ⊗ (𝟙_ B)))).inv ≫ (tensorδ ((f ⊗ g) ⊗ h) (𝟙_ B) k (𝟙_ B) ≫ (((ρ_ ((f ⊗ g) ⊗ h)).hom ≫ (α_ f g h).hom ≫ (λ_ (f ⊗ (g ⊗ h))).inv) ⊗ₘ ((ρ_ k).hom ≫ (λ_ k).inv)) ≫ tensorμ (𝟙_ B) (f ⊗ (g ⊗ h)) (𝟙_ B) k) ▷ ((𝟙_ B) ⊗ ((𝟙_ B) ⊗ (𝟙_ B))) ≫ (α_ ((𝟙_ B) ⊗ (𝟙_ B)) ((f ⊗ (g ⊗ h)) ⊗ k) ((𝟙_ B) ⊗ ((𝟙_ B) ⊗ (𝟙_ B)))).hom ≫ ((𝟙_ B) ⊗ (𝟙_ B)) ◁ ((α_ ((f ⊗ (g ⊗ h)) ⊗ k) (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B))).inv ≫ ((ρ_ ((f ⊗ (g ⊗ h)) ⊗ k)).hom ≫ (α_ f (g ⊗ h) k).hom ≫ (λ_ (f ⊗ ((g ⊗ h) ⊗ k))).inv) ▷ ((𝟙_ B) ⊗ (𝟙_ B)) ≫ (α_ (𝟙_ B) (f ⊗ ((g ⊗ h) ⊗ k)) ((𝟙_ B) ⊗ (𝟙_ B))).hom ≫ (𝟙_ B) ◁ (tensorδ f (𝟙_ B) ((g ⊗ h) ⊗ k) (𝟙_ B) ≫ (((ρ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((ρ_ ((g ⊗ h) ⊗ k)).hom ≫ (α_ g h k).hom ≫ (λ_ (g ⊗ (h ⊗ k))).inv)) ≫ tensorμ (𝟙_ B) f (𝟙_ B) (g ⊗ (h ⊗ k))) ≫ (α_ (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B)) (f ⊗ (g ⊗ (h ⊗ k)))).inv) ≫ (α_ ((𝟙_ B) ⊗ (𝟙_ B)) ((𝟙_ B) ⊗ ((𝟙_ B) ⊗ (𝟙_ B))) (f ⊗ (g ⊗ (h ⊗ k)))).inv) ≫
        (unitPentagon B).hom ▷ (f ⊗ (g ⊗ (h ⊗ k))) := by
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left,
    Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  monoidal

/-- The pentagonator of the delooping. -/
noncomputable def deloopPentagonator : Bicategory.Pentagonator (deloopTensorAssociator B) where
  app _ _ _ _ := unitPentagon B
  naturality f g h k := unitPentagon_natural B f g h k

/-- The left triangle of unitors commutes with its unit cell. -/
theorem leftTriangle_natural (f g : B) :
    (((𝟙_ B) ⊗ f) ⊗ g) ◁ (Iso.refl (𝟙_ B ⊗ 𝟙_ B)).hom ≫
        ((α_ (((𝟙_ B) ⊗ f) ⊗ g) (𝟙_ B) (𝟙_ B)).inv ≫ ((ρ_ (((𝟙_ B) ⊗ f) ⊗ g)).hom ≫ (α_ (𝟙_ B) f g).hom ≫ (λ_ ((𝟙_ B) ⊗ (f ⊗ g))).inv) ▷ (𝟙_ B) ≫ (α_ (𝟙_ B) ((𝟙_ B) ⊗ (f ⊗ g)) (𝟙_ B)).hom ≫ (𝟙_ B) ◁ ((ρ_ ((𝟙_ B) ⊗ (f ⊗ g))).hom ≫ (λ_ (f ⊗ g)).hom ≫ (λ_ (f ⊗ g)).inv) ≫ (α_ (𝟙_ B) (𝟙_ B) (f ⊗ g)).inv) =
      (tensorδ ((𝟙_ B) ⊗ f) (𝟙_ B) g (𝟙_ B) ≫ (((ρ_ ((𝟙_ B) ⊗ f)).hom ≫ (λ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((ρ_ g).hom ≫ (λ_ g).inv)) ≫ tensorμ (𝟙_ B) f (𝟙_ B) g) ≫
        (Iso.refl (𝟙_ B ⊗ 𝟙_ B)).hom ▷ (f ⊗ g) := by
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left,
    Iso.refl_hom]
  monoidal

/-- The middle triangle of unitors commutes with its unit cell. -/
theorem middleTriangle_natural (f g : B) :
    ((f ⊗ (𝟙_ B)) ⊗ g) ◁ (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm.hom ≫
        ((α_ ((f ⊗ (𝟙_ B)) ⊗ g) (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B))).inv ≫ ((ρ_ ((f ⊗ (𝟙_ B)) ⊗ g)).hom ≫ (α_ f (𝟙_ B) g).hom ≫ (λ_ (f ⊗ ((𝟙_ B) ⊗ g))).inv) ▷ ((𝟙_ B) ⊗ (𝟙_ B)) ≫ (α_ (𝟙_ B) (f ⊗ ((𝟙_ B) ⊗ g)) ((𝟙_ B) ⊗ (𝟙_ B))).hom ≫ (𝟙_ B) ◁ (tensorδ f (𝟙_ B) ((𝟙_ B) ⊗ g) (𝟙_ B) ≫ (((ρ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((ρ_ ((𝟙_ B) ⊗ g)).hom ≫ (λ_ g).hom ≫ (λ_ g).inv)) ≫ tensorμ (𝟙_ B) f (𝟙_ B) g) ≫ (α_ (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B)) (f ⊗ g)).inv) =
      (tensorδ (f ⊗ (𝟙_ B)) (𝟙_ B) g (𝟙_ B) ≫ (((ρ_ (f ⊗ (𝟙_ B))).hom ≫ (ρ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((ρ_ g).hom ≫ (λ_ g).inv)) ≫ tensorμ (𝟙_ B) f (𝟙_ B) g) ≫
        (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm.hom ▷ (f ⊗ g) := by
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left,
    Iso.symm_hom]
  monoidal

/-- The right triangle of unitors commutes with its unit cell. -/
theorem rightTriangle_natural (f g : B) :
    ((f ⊗ g) ⊗ (𝟙_ B)) ◁ ((λ_ (𝟙_ B)).symm ≪≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm).hom ≫
        ((α_ ((f ⊗ g) ⊗ (𝟙_ B)) (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B))).inv ≫ ((ρ_ ((f ⊗ g) ⊗ (𝟙_ B))).hom ≫ (α_ f g (𝟙_ B)).hom ≫ (λ_ (f ⊗ (g ⊗ (𝟙_ B)))).inv) ▷ ((𝟙_ B) ⊗ (𝟙_ B)) ≫ (α_ (𝟙_ B) (f ⊗ (g ⊗ (𝟙_ B))) ((𝟙_ B) ⊗ (𝟙_ B))).hom ≫ (𝟙_ B) ◁ (tensorδ f (𝟙_ B) (g ⊗ (𝟙_ B)) (𝟙_ B) ≫ (((ρ_ f).hom ≫ (λ_ f).inv) ⊗ₘ ((ρ_ (g ⊗ (𝟙_ B))).hom ≫ (ρ_ g).hom ≫ (λ_ g).inv)) ≫ tensorμ (𝟙_ B) f (𝟙_ B) g) ≫ (α_ (𝟙_ B) ((𝟙_ B) ⊗ (𝟙_ B)) (f ⊗ g)).inv) =
      ((ρ_ ((f ⊗ g) ⊗ (𝟙_ B))).hom ≫ (ρ_ (f ⊗ g)).hom ≫ (λ_ (f ⊗ g)).inv) ≫
        ((λ_ (𝟙_ B)).symm ≪≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm).hom ▷ (f ⊗ g) := by
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left,
    Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The 2-unitors of the delooping. -/
noncomputable def deloopTwoUnitors : Bicategory.TwoUnitors (deloopTensorUnit B) where
  lambda _ _ := Iso.refl (𝟙_ B ⊗ 𝟙_ B)
  lambda_naturality f g := leftTriangle_natural B f g
  mu _ _ := (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm
  mu_naturality f g := middleTriangle_natural B f g
  rho _ _ := (λ_ (𝟙_ B)).symm ≪≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).symm
  rho_naturality f g := rightTriangle_natural B f g

section Cells

variable {B} {X X' X'' Y Y' Y'' Z Z' : MonoidalSingleObj B}

omit [BraidedCategory B] in
/-- A composite of the delooping. -/
theorem deloop_comp (f : X ⟶ X') (g : X' ⟶ X'') : CategoryStruct.comp f g = (f : B) ⊗ g := rfl

omit [BraidedCategory B] in
/-- An identity of the delooping. -/
theorem deloop_id (X : MonoidalSingleObj B) : CategoryStruct.id X = (𝟙_ B : B) := rfl

omit [BraidedCategory B] in
/-- Whiskering on the left in the delooping. -/
theorem deloop_whiskerLeft (f : X ⟶ X') {g g' : X' ⟶ X''} (η : g ⟶ g') :
    Bicategory.whiskerLeft f η = (f : B) ◁ η := rfl

omit [BraidedCategory B] in
/-- Whiskering on the right in the delooping. -/
theorem deloop_whiskerRight {f f' : X ⟶ X'} (η : f ⟶ f') (g : X' ⟶ X'') :
    Bicategory.whiskerRight η g = η ▷ (g : B) := rfl

omit [BraidedCategory B] in
/-- The associator of composition in the delooping. -/
theorem deloop_associator {W : MonoidalSingleObj B} (f : W ⟶ X) (g : X ⟶ X') (h : X' ⟶ X'') :
    Bicategory.associator f g h = α_ (f : B) g h := rfl

omit [BraidedCategory B] in
/-- The left unit of composition in the delooping. -/
theorem deloop_leftUnitor (f : X ⟶ X') : Bicategory.leftUnitor f = λ_ (f : B) := rfl

omit [BraidedCategory B] in
/-- The right unit of composition in the delooping. -/
theorem deloop_rightUnitor (f : X ⟶ X') : Bicategory.rightUnitor f = ρ_ (f : B) := rfl

/-- The tensor product of 1-morphisms. -/
theorem deloop_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    (deloopTensorAssociator B).tensorHom f g = (f : B) ⊗ g := rfl

/-- The component of the associator. -/
theorem deloop_assocApp (X Y Z : MonoidalSingleObj B) :
    (deloopTensorAssociator B).assocApp X Y Z = (𝟙_ B : B) := rfl

/-- The naturality cell of the associator. -/
theorem deloop_assocNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (deloopTensorAssociator B).assocNat f g h =
      ρ_ (((f : B) ⊗ g) ⊗ h) ≪≫ α_ (f : B) g h ≪≫ (λ_ ((f : B) ⊗ g ⊗ h)).symm := rfl

/-- The tensorator. -/
theorem deloop_tensorator (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Bicategory.tensorator (deloopTensorAssociator B).tensor f f' g g' =
      ({ hom := tensorδ (f : B) f' g g'
         inv := tensorμ (f : B) f' g g'
         hom_inv_id := tensorδ_tensorμ _ _ _ _
         inv_hom_id := tensorμ_tensorδ _ _ _ _ } :
        ((f : B) ⊗ g) ⊗ ((f' : B) ⊗ g') ≅ ((f : B) ⊗ f') ⊗ ((g : B) ⊗ g')) := rfl

/-- The tensor product of invertible 2-morphisms. -/
theorem deloop_tensorHomIso {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    ((deloopTensorAssociator B).tensorHomIso e₁ e₂).hom =
        (e₁.hom : (f : B) ⟶ f') ⊗ₘ (e₂.hom : (g : B) ⟶ g') ∧
      ((deloopTensorAssociator B).tensorHomIso e₁ e₂).inv =
        (e₁.inv : (f' : B) ⟶ f) ⊗ₘ (e₂.inv : (g' : B) ⟶ g) := ⟨rfl, rfl⟩

/-- The comparison of identities. -/
theorem deloop_tensorIdIso (X Y : MonoidalSingleObj B) :
    (deloopTensorAssociator B).tensorIdIso X Y = λ_ (𝟙_ B) := rfl

/-- The left unitor. -/
theorem deloop_lApp (X : MonoidalSingleObj B) : (deloopTensorUnit B).lApp X = (𝟙_ B : B) := rfl

/-- The right unitor. -/
theorem deloop_rApp (X : MonoidalSingleObj B) : (deloopTensorUnit B).rApp X = (𝟙_ B : B) := rfl

end Cells

/-- The unit braids trivially with itself. -/
theorem braiding_unit_unit :
    (β_ (𝟙_ B) (𝟙_ B)).hom = 𝟙 _ ∧ (β_ (𝟙_ B) (𝟙_ B)).inv = 𝟙 _ := by
  constructor <;> simp <;> monoidal

/-- The pentagonator of the delooping satisfies the associahedron axiom. -/
theorem deloopPentagonator_associahedron : (deloopPentagonator B).Associahedron := by
  intro _ _ _ _ _
  simp only [deloopPentagonator, bicategoricalComp, Bicategory.TensorAssociator.tensorIso3,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  simp only [deloop_comp, deloop_id, deloop_whiskerLeft, deloop_whiskerRight,
    deloop_associator, deloop_leftUnitor, deloop_tensorHom, deloop_assocApp,
    deloop_assocNat, deloop_tensorator, (deloop_tensorHomIso _ _).1, deloop_tensorIdIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom]
  simp only [tensorμ, tensorδ, unitPentagon, tensorIso_hom, Iso.trans_hom, Iso.refl_hom,
    BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv,
    (braiding_unit_unit B).1, (braiding_unit_unit B).2]
  monoidal

/-- The first unit axiom. -/
theorem deloopTwoUnitors_unitPrism₂ :
    (deloopTwoUnitors B).UnitPrism₂ (deloopPentagonator B) := by
  intro _ _ _
  simp only [deloopPentagonator, deloopTwoUnitors, bicategoricalComp,
    Bicategory.TwoUnitors.leftApp, Bicategory.TwoUnitors.middleApp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  simp only [deloop_comp, deloop_id, deloop_whiskerLeft, deloop_whiskerRight,
    deloop_associator, deloop_leftUnitor, deloop_tensorHom, deloop_assocApp,
    deloop_assocNat, deloop_tensorator, (deloop_tensorHomIso _ _).1, (deloop_tensorHomIso _ _).2,
    deloop_tensorIdIso, deloop_lApp, deloop_rApp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom]
  simp only [tensorμ, tensorδ, unitPentagon, tensorIso_hom, Iso.trans_hom, Iso.refl_hom,
    BraidedCategory.braiding_tensor_left_inv,
    (braiding_unit_unit B).1, (braiding_unit_unit B).2]
  monoidal

/-- The second unit axiom. -/
theorem deloopTwoUnitors_unitPrism₃ :
    (deloopTwoUnitors B).UnitPrism₃ (deloopPentagonator B) := by
  intro _ _ _
  simp only [deloopPentagonator, deloopTwoUnitors, bicategoricalComp,
    Bicategory.TwoUnitors.middleApp, Bicategory.TwoUnitors.rightApp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  simp only [deloop_comp, deloop_id, deloop_whiskerLeft, deloop_whiskerRight,
    deloop_associator, deloop_leftUnitor, deloop_tensorHom, deloop_assocApp,
    deloop_assocNat, deloop_tensorator, (deloop_tensorHomIso _ _).1, (deloop_tensorHomIso _ _).2,
    deloop_tensorIdIso, deloop_lApp, deloop_rApp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom]
  simp only [tensorμ, tensorδ, unitPentagon, tensorIso_hom, Iso.trans_hom, Iso.refl_hom,
    BraidedCategory.braiding_tensor_left_inv,
    (braiding_unit_unit B).1, (braiding_unit_unit B).2]
  monoidal

/-- The delooping of a braided monoidal category `B` with the monoidal structure given by the
braiding: the tensor product of two 1-morphisms is their tensor product in `B`, the constraints of
associativity and units are those of `B`, and the interchange is the inverse braiding. By
`HigherFusion.exists_braided_endUnit_braidedDelooping` the endomorphisms of the unit are `B` again,
as a braided monoidal category.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: X followed by Y is X ⊗ Y; (f ≫ f') ⊗ (g ≫ g') goes to (f ⊗ g) ≫ (f' ⊗ g') by the inverse of c_{g,f'}, since `≫` reverses the order of functions. -/
noncomputable def braidedDelooping : Bicategory.MonoidalBicategory (MonoidalSingleObj B) :=
  letI := reverseBraiding B
  { toTensorAssociator := deloopTensorAssociator B
    pentagonator := deloopPentagonator B
    associahedron := deloopPentagonator_associahedron B
    tensorUnit := deloopTensorUnit B
    twoUnitors := deloopTwoUnitors B
    unitPrism₂ := deloopTwoUnitors_unitPrism₂ B
    unitPrism₃ := deloopTwoUnitors_unitPrism₃ B }

end HigherFusion
