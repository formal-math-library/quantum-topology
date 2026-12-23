/-
Isomorphisms over the morphisms of planes, pasted along covers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Pasting along covers

Let a functor on objects and isotopies have coordinates at some objects, and isomorphisms that
read the functor of a morphism between them in these coordinates, coherently.  Along morphisms
from these objects to further ones, over commutative squares, the readings paste to coherent
readings of the functors of the morphisms between the further objects.

## Main results

* `DiskFunctor.pasteIso`: the pasted isomorphism;
* `DiskFunctor.pasteIso_id`, `DiskFunctor.pasteIso_comp`: its coherence.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (G : DiskFunctor.{v, u} hC P)

variable {A A' A'' : Type*} [Category A] [Category A'] [Category A'']
  {p p' p'' x x' x'' : {D : C // P D}} {c : A ⥤ G.obj p} {c' : A' ⥤ G.obj p'}
  {c'' : A'' ⥤ G.obj p''}

/-- The comparisons of the two sides of a commutative square. -/
def squareComparison {φ : p.1 ⟶ p'.1} {b : p'.1 ⟶ x'.1} {a : p.1 ⟶ x.1} {f : x.1 ⟶ x'.1}
    (w : φ ≫ b = a ≫ f) :
    (G.map p x).obj ⟨a⟩ ⋙ (G.map x x').obj ⟨f⟩ ≅ (G.map p p').obj ⟨φ⟩ ⋙ (G.map p' x').obj ⟨b⟩ :=
  (G.mapComp a f (a ≫ f) rfl).symm ≪≫ G.mapComp φ b (a ≫ f) w

/-- A reading in coordinates, pasted with a commutative square. -/
def pasteIso {φ : p.1 ⟶ p'.1} {b : p'.1 ⟶ x'.1} {a : p.1 ⟶ x.1} {f : x.1 ⟶ x'.1}
    (w : φ ≫ b = a ≫ f) {t : A ⥤ A'} (κ : c ⋙ (G.map p p').obj ⟨φ⟩ ≅ t ⋙ c') :
    (c ⋙ (G.map p x).obj ⟨a⟩) ⋙ (G.map x x').obj ⟨f⟩ ≅ t ⋙ c' ⋙ (G.map p' x').obj ⟨b⟩ :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft c (G.squareComparison w) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight κ _ ≪≫ Functor.associator _ _ _

theorem pasteIso_hom_app {φ : p.1 ⟶ p'.1} {b : p'.1 ⟶ x'.1} {a : p.1 ⟶ x.1} {f : x.1 ⟶ x'.1}
    (w : φ ≫ b = a ≫ f) {t : A ⥤ A'} (κ : c ⋙ (G.map p p').obj ⟨φ⟩ ≅ t ⋙ c') (y : A) :
    (G.pasteIso w κ).hom.app y =
      (G.mapComp a f (a ≫ f) rfl).inv.app (c.obj y) ≫
        (G.mapComp φ b (a ≫ f) w).hom.app (c.obj y) ≫
          ((G.map p' x').obj ⟨b⟩).map (κ.hom.app y) := by
  simp [pasteIso, squareComparison]

/-- The pasted reading of an identity. -/
theorem pasteIso_id {φ : p.1 ⟶ p.1} (hφ : φ = 𝟙 p.1) {a : p.1 ⟶ x.1} (w : φ ≫ a = a ≫ 𝟙 x.1)
    {t : A ⥤ A} (κ : c ⋙ (G.map p p).obj ⟨φ⟩ ≅ t ⋙ c) {z : A} {y : A} (r : t.obj y ⟶ z)
    (r' : c.obj y ⟶ c.obj z)
    (h : κ.hom.app y ≫ c.map r =
      (eqToIso (congrArg (fun m => (G.map p p).obj ⟨m⟩) hφ) ≪≫ G.mapId p).hom.app (c.obj y) ≫ r') :
    (G.pasteIso w κ).hom.app y ≫ ((G.map p x).obj ⟨a⟩).map (c.map r) =
      (G.mapId x).hom.app (((G.map p x).obj ⟨a⟩).obj (c.obj y)) ≫
        ((G.map p x).obj ⟨a⟩).map r' := by
  subst hφ
  rw [pasteIso_hom_app, Category.assoc, Category.assoc, ← Functor.map_comp, h]
  simp only [eqToIso_refl, Iso.refl_trans, Functor.map_comp]
  have e : (a ≫ 𝟙 x.1 : p.1 ⟶ x.1) = a := Category.comp_id a
  have h₁ := G.mapComp_id a (c.obj y)
  have h₂ := G.mapId_comp a (c.obj y)
  have aux : ∀ (m : p.1 ⟶ x.1) (wm : a ≫ 𝟙 x.1 = m) (wm' : 𝟙 p.1 ≫ a = m), m = a →
      (G.mapComp a (𝟙 x.1) m wm).inv.app (c.obj y) ≫ (G.mapComp (𝟙 p.1) a m wm').hom.app (c.obj y) ≫
          ((G.map p x).obj ⟨a⟩).map ((G.mapId p).hom.app (c.obj y)) =
        (G.mapId x).hom.app (((G.map p x).obj ⟨a⟩).obj (c.obj y)) := by
    rintro m wm wm' rfl
    rw [h₂, Category.comp_id]
    rw [← cancel_epi ((G.mapComp m (𝟙 x.1) m wm).hom.app (c.obj y)), Iso.hom_inv_id_app]
    exact h₁.symm
  rw [← Category.assoc ((G.mapComp (𝟙 p.1) a _ w).hom.app (c.obj y)),
    ← Category.assoc ((G.mapComp a (𝟙 x.1) _ rfl).inv.app (c.obj y)), aux _ rfl w e]

/-- The pasted readings compose. -/
theorem pasteIso_comp {φ : p.1 ⟶ p'.1} {ψ : p'.1 ⟶ p''.1} {χ : p.1 ⟶ p''.1} (hχ : φ ≫ ψ = χ)
    {a : p.1 ⟶ x.1} {a' : p'.1 ⟶ x'.1} {a'' : p''.1 ⟶ x''.1} {f : x.1 ⟶ x'.1}
    {g : x'.1 ⟶ x''.1} {h : x.1 ⟶ x''.1} (hh : f ≫ g = h) (w : φ ≫ a' = a ≫ f)
    (w' : ψ ≫ a'' = a' ≫ g) (w'' : χ ≫ a'' = a ≫ h) {t : A ⥤ A'} {t' : A' ⥤ A''} {t'' : A ⥤ A''}
    (κ : c ⋙ (G.map p p').obj ⟨φ⟩ ≅ t ⋙ c') (κ' : c' ⋙ (G.map p' p'').obj ⟨ψ⟩ ≅ t' ⋙ c'')
    (κ'' : c ⋙ (G.map p p'').obj ⟨χ⟩ ≅ t'' ⋙ c'') {y : A} {r : t''.obj y ⟶ t'.obj (t.obj y)}
    (hκ : κ''.hom.app y ≫ c''.map r = (G.mapComp φ ψ χ hχ).hom.app (c.obj y) ≫
      ((G.map p' p'').obj ⟨ψ⟩).map (κ.hom.app y) ≫ κ'.hom.app (t.obj y)) :
    (G.pasteIso w'' κ'').hom.app y ≫ ((G.map p'' x'').obj ⟨a''⟩).map (c''.map r) =
      (G.mapComp f g h hh).hom.app (((G.map p x).obj ⟨a⟩).obj (c.obj y)) ≫
        ((G.map x' x'').obj ⟨g⟩).map ((G.pasteIso w κ).hom.app y) ≫
          (G.pasteIso w' κ').hom.app (t.obj y) := by
  subst hh
  subst hχ
  simp only [pasteIso_hom_app, Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp, hκ, Functor.map_comp, Functor.map_comp]
  have e₁ := G.mapComp_assoc a f g (a ≫ f) (f ≫ g) (a ≫ f ≫ g) rfl rfl (Category.assoc a f g)
    rfl (c.obj y)
  have e₂ := G.mapComp_assoc φ a' g (a ≫ f) (a' ≫ g) (a ≫ f ≫ g) w rfl (Category.assoc a f g)
    (by rw [← Category.assoc, w, Category.assoc]) (c.obj y)
  have e₃ := G.mapComp_assoc φ ψ a'' (φ ≫ ψ) (a' ≫ g) (a ≫ f ≫ g) rfl w' w''
    (by rw [← Category.assoc, w, Category.assoc]) (c.obj y)
  have n₁ := (G.mapComp a' g (a' ≫ g) rfl).inv.naturality (κ.hom.app y)
  have n₂ := (G.mapComp ψ a'' (a' ≫ g) w').hom.naturality (κ.hom.app y)
  simp only [Functor.comp_map] at n₁ n₂
  rw [← cancel_epi ((G.mapComp a (f ≫ g) (a ≫ f ≫ g) rfl).hom.app (c.obj y)),
    Iso.hom_inv_id_app_assoc, reassoc_of% e₃]
  rw [← reassoc_of% e₁, ← Functor.map_comp_assoc _ ((G.mapComp a f (a ≫ f) rfl).hom.app _),
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% e₂]
  erw [reassoc_of% n₁, Iso.hom_inv_id_app_assoc, ← reassoc_of% n₂]

end FactorizationHomology.Bridge.DiskFunctor

end
