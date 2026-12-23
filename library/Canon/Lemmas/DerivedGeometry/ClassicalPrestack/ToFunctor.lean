import Canon.DerivedGeometry.ClassicalStack

/-!
# Morphisms from a prestack in groupoids to a functor of sets

A morphism from a prestack in groupoids `W` to the prestack of a functor of sets `F` is the same as
an element of `F` at the algebra of every point of `W`, compatible with the morphisms of `W`.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.toFunctor`, `DerivedGeometry.ClassicalPrestack.valueAt`;
* `DerivedGeometry.ClassicalPrestack.ext_of_valueAt`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u} {W V : ClassicalPrestack k}

/-- A compatible family of elements at the points of `W` as a morphism to the prestack of `F`. -/
def toFunctor (f : ∀ z, F.obj (W.p.obj z))
    (hf : ∀ {z z' : W.obj} (φ : z ⟶ z'), F.map (W.p.map φ) (f z) = f z') :
    W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory where
  obj z := (⟨W.p.obj z, f z⟩ : F.Elements)
  map φ := CategoryOfElements.homMk _ _ (W.p.map φ) (hf φ)
  map_id z := CategoryOfElements.ext F _ _ (W.p.map_id z)
  map_comp φ ψ := CategoryOfElements.ext F _ _ (W.p.map_comp φ ψ)
  w := rfl

/-- The element of a morphism to the prestack of `F` at a point. -/
def valueAt (H : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory) (z : W.obj) :
    F.obj (W.p.obj z) :=
  F.map (eqToHom (H.w_obj z)) (H.obj z).2

@[simp]
theorem valueAt_toFunctor (f : ∀ z, F.obj (W.p.obj z))
    (hf : ∀ {z z' : W.obj} (φ : z ⟶ z'), F.map (W.p.map φ) (f z) = f z') (z : W.obj) :
    valueAt (toFunctor f hf) z = f z :=
  Functor.map_id_apply F _ (f z)

/-- The element at a point of a composite is the transport of that at the image. -/
theorem valueAt_comp (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (H : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory) (z : V.obj) :
    valueAt (G.comp H) z = F.map (eqToHom (G.w_obj z)) (valueAt H (G.obj z)) := by
  refine Eq.trans ?_ (Functor.map_comp_apply F _ _ _)
  rw [eqToHom_trans]
  rfl

/-- The elements are natural in the points. -/
theorem valueAt_naturality (H : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory)
    {z z' : W.obj} (φ : z ⟶ z') : F.map (W.p.map φ) (valueAt H z) = valueAt H z' := by
  have h : (H.map φ).val = eqToHom (H.w_obj z) ≫ W.p.map φ ≫ eqToHom (H.w_obj z').symm :=
    Functor.congr_hom H.w φ
  have h' := (H.map φ).2
  rw [h] at h'
  have key : ∀ {A B A' B' : CommAlgCat.{u} k} (g : A' ⟶ B') (p : A = A') (q : B' = B)
      (r : B = B') (a : F.obj A) (b : F.obj B), F.map (eqToHom p ≫ g ≫ eqToHom q) a = b →
        F.map g (F.map (eqToHom p) a) = F.map (eqToHom r) b := by
    rintro A B _ _ g rfl q rfl a b e
    simpa using e
  exact key _ _ _ _ _ _ h'

/-- A morphism to the prestack of `F` is determined by its elements at the points. -/
theorem ext_of_valueAt {H H' : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory}
    (h : ∀ z, valueAt H z = valueAt H' z) : H = H' := by
  have key : ∀ (a b : F.Elements) (p : a.1 = b.1), F.map (eqToHom p) a.2 = b.2 → a = b := by
    rintro ⟨A, a⟩ ⟨B, b⟩ (rfl : A = B) e
    simp only [eqToHom_refl, Functor.map_id_apply] at e
    rw [e]
  have key' : ∀ {A B C : CommAlgCat.{u} k} (p : A = C) (q : B = C) (a : F.obj A) (b : F.obj B),
      F.map (eqToHom p) a = F.map (eqToHom q) b → F.map (eqToHom (p.trans q.symm)) a = b := by
    rintro A B _ rfl rfl a b e
    simpa using e
  have hobj : ∀ z, H.obj z = H'.obj z := fun z => key _ _ _
    (key' (H.w_obj z) (H'.w_obj z) _ _ (h z))
  have ext : ∀ G G' : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory,
      G.toFunctor = G'.toFunctor → G = G' := by
    rintro ⟨G, _⟩ ⟨G', _⟩ rfl
    rfl
  refine ext _ _ (CategoryTheory.Functor.ext hobj fun z z' φ => CategoryOfElements.ext F _ _ ?_)
  have e : ∀ (G : W.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory),
      (G.map φ).val = eqToHom (G.w_obj z) ≫ W.p.map φ ≫ eqToHom (G.w_obj z').symm :=
    fun G => Functor.congr_hom G.w φ
  have e' : ∀ {a b : F.Elements} (p : a = b), (eqToHom p : a ⟶ b).val = eqToHom (congrArg Sigma.fst p) := by
    rintro a b rfl
    rfl
  change (H.map φ).val = (eqToHom (hobj z) : H.obj z ⟶ H'.obj z).val ≫ (H'.map φ).val ≫
    (eqToHom (hobj z').symm : H'.obj z' ⟶ H.obj z').val
  have cancel : ∀ {A B C D C' D' : CommAlgCat.{u} k} (g : A ⟶ B) (a : C = A) (b : B = D)
      (c : C = C') (d : C' = A) (d' : B = D') (c' : D' = D),
      eqToHom a ≫ g ≫ eqToHom b = eqToHom c ≫ (eqToHom d ≫ g ≫ eqToHom d') ≫ eqToHom c' := by
    rintro A B _ _ _ _ g rfl rfl rfl d rfl c'
    simp
  refine (e H).trans (Eq.trans ?_
    (congrArg₂ (fun p q => p ≫ (H'.map φ).val ≫ q) (e' (hobj z)) (e' (hobj z').symm)).symm)
  rw [e]
  exact cancel _ _ _ _ _ _ _

end DerivedGeometry.ClassicalPrestack
