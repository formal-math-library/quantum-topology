import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.InverseImage
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily

/-!
# Families of inverse images of one module

A family of line bundles whose members are inverse images of one module, compatibly with the maps of
the family, is determined by the maps along which the inverse images are taken.

## Main results

* `AlgebraicGeometry.LineBundleTensor.ext_of_isPullbackComp`: morphisms between such line bundles.
* `AlgebraicGeometry.LineBundleTensor.exists_natTrans_of_isPullbackComp`: two functors to the points
  of a stack of line bundles with such values are isomorphic over maps of their bases.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.Scheme.Modules

variable {T X₀ X₁ X₂ : Scheme.{u}} {t₀ : X₀ ⟶ T} {t₁ : X₁ ⟶ T} {t₂ : X₂ ⟶ T} {M : T.Modules}
  {N₀ : X₀.Modules} {N₁ : X₁.Modules} {N₂ : X₂.Modules}

/-- Two maps of modules that are compatible with the maps from the inverse images of one module
compose to such a map. -/
theorem IsPullbackComp.paste {g₁ : X₁ ⟶ X₀} {g₂ : X₂ ⟶ X₁} {g₃ : X₂ ⟶ X₀} {e₁ : g₁ ≫ t₀ = t₁}
    {e₂ : g₂ ≫ t₁ = t₂} {e₃ : g₂ ≫ g₁ = g₃} {u₀ : (pullback t₀).obj M ⟶ N₀}
    {u₁ : (pullback t₁).obj M ⟶ N₁} {u₂ : (pullback t₂).obj M ⟶ N₂} {a : (pullback g₁).obj N₀ ⟶ N₁}
    {b : (pullback g₂).obj N₁ ⟶ N₂} {c : (pullback g₃).obj N₀ ⟶ N₂}
    (h₁ : IsPullbackComp g₁ t₀ e₁ u₀ a u₁) (h₂ : IsPullbackComp g₂ t₁ e₂ u₁ b u₂)
    (h₃ : IsPullbackComp g₂ g₁ e₃ a b c) (e₄ : g₃ ≫ t₀ = t₂) :
    IsPullbackComp g₃ t₀ e₄ u₀ c u₂ := by
  rw [IsPullbackComp] at h₁ h₂ h₃ ⊢
  refine (cancel_epi (pullbackCompCongrIso e₃ _).hom).1 ?_
  rw [← reassoc_of% pullbackCompCongrIso_naturality e₃ u₀, ← h₃, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂,
    ← reassoc_of% pullbackCompCongrIso_assoc g₂ g₁ t₀ e₃ e₁ e₂ e₄ M]

variable {g : X₁ ⟶ X₀} {e : g ≫ t₀ = t₁}

/-- A map of modules compatible with isomorphisms from the inverse images of one module is
unique. -/
theorem IsPullbackComp.unique {u₀ : (pullback t₀).obj M ⟶ N₀} [IsIso u₀]
    {u₁ : (pullback t₁).obj M ⟶ N₁} {a a' : (pullback g).obj N₀ ⟶ N₁}
    (h : IsPullbackComp g t₀ e u₀ a u₁) (h' : IsPullbackComp g t₀ e u₀ a' u₁) : a = a' :=
  (cancel_epi ((pullback g).map u₀)).1 (Eq.trans h h'.symm)

variable (e) in
/-- There is an isomorphism compatible with isomorphisms from the inverse images of one module. -/
theorem exists_isPullbackComp (u₀ : (pullback t₀).obj M ≅ N₀) (u₁ : (pullback t₁).obj M ≅ N₁) :
    ∃ a : (pullback g).obj N₀ ≅ N₁, IsPullbackComp g t₀ e u₀.hom a.hom u₁.hom :=
  ⟨((pullback g).mapIso u₀).symm ≪≫ pullbackCompCongrIso e M ≪≫ u₁, by
    rw [IsPullbackComp, Iso.trans_hom, ← Functor.mapIso_hom]
    exact Iso.hom_inv_id_assoc ((pullback g).mapIso u₀) _⟩

/-- The identifications of inverse images along composites are compatible with those from the
inverse images of a module on a further scheme. -/
theorem isPullbackComp_pullback {S : Scheme.{u}} {s : T ⟶ S} (M : S.Modules) {t₀' : X₀ ⟶ S}
    {t₁' : X₁ ⟶ S} (h₀ : t₀ ≫ s = t₀') (h₁ : t₁ ≫ s = t₁') (e' : g ≫ t₀' = t₁')
    {m : (pullback g).obj ((pullback t₀).obj ((pullback s).obj M)) ⟶
      (pullback t₁).obj ((pullback s).obj M)}
    (hm : m = (pullbackCompCongrIso e ((pullback s).obj M)).hom) :
    IsPullbackComp g t₀' e' (pullbackCompCongrIso h₀ M).inv m (pullbackCompCongrIso h₁ M).inv := by
  subst hm
  rw [IsPullbackComp, ← cancel_mono (pullbackCompCongrIso h₁ M).hom, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← pullbackCompCongrIso_assoc g t₀ s e h₀ e' h₁ M, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Compatibility with the maps from the inverse images of one module passes to inverse images along
a commutative square. -/
theorem IsPullbackComp.square {X₀' X₁' : Scheme.{u}} {u₀ : (pullback t₀).obj M ⟶ N₀}
    {u₁ : (pullback t₁).obj M ⟶ N₁} {a : (pullback g).obj N₀ ⟶ N₁}
    (H : IsPullbackComp g t₀ e u₀ a u₁) {p : X₁' ⟶ X₁} {q : X₀' ⟶ X₀} {g' : X₁' ⟶ X₀'}
    (h : p ≫ g = g' ≫ q) {t₀' : X₀' ⟶ T} {t₁' : X₁' ⟶ T} (h₀ : q ≫ t₀ = t₀') (h₁ : p ≫ t₁ = t₁')
    (e' : g' ≫ t₀' = t₁') :
    IsPullbackComp g' t₀' e' ((pullbackCompCongrIso h₀ M).inv ≫ (pullback q).map u₀)
      (Modules.squarePullback h a) ((pullbackCompCongrIso h₁ M).inv ≫ (pullback p).map u₁) := by
  have h₂ : (g' ≫ q) ≫ t₀ = t₁' := by rw [Category.assoc, h₀, e']
  have key : (pullback g').map (pullbackCompCongrIso h₀ M).inv ≫ (pullbackCompCongrIso rfl _).hom ≫
      (pullbackCompCongrIso h _).inv ≫ (pullback p).map (pullbackCompCongrIso e M).hom =
        (pullbackCompCongrIso e' M).hom ≫ (pullbackCompCongrIso h₁ M).inv := by
    rw [Iso.eq_comp_inv]
    simp only [Category.assoc]
    rw [pullbackCompCongrIso_assoc p g t₀ h e h₁ h₂, Iso.inv_hom_id_assoc,
      ← pullbackCompCongrIso_assoc g' q t₀ rfl h₀ e' h₂, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have nat : (pullback (g' ≫ q)).map u₀ ≫ (pullbackCompCongrIso h N₀).inv =
      (pullbackCompCongrIso h _).inv ≫ (pullback p).map ((pullback g).map u₀) := by
    rw [Iso.comp_inv_eq, Category.assoc, pullbackCompCongrIso_naturality, Iso.inv_hom_id_assoc]
  rw [IsPullbackComp] at H ⊢
  simp only [Modules.squarePullback, Functor.map_comp, Category.assoc]
  rw [reassoc_of% pullbackCompCongrIso_naturality rfl u₀, reassoc_of% nat, ← Functor.map_comp, H,
    Functor.map_comp, reassoc_of% key]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.LineBundleTensor

open CategoryTheory.Pseudofunctor (Grothendieck)
open AlgebraicGeometry.Scheme.Modules (IsPullbackComp pullback)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}} {T : Scheme.{u}} {M : T.Modules}

section

variable {D : Type (u + 1)} [Category.{u} D] {H : D ⥤ Cᵒᵖ}

/-- A morphism between inverse images of one module, compatible with the maps from them, is
determined by its map of bases. -/
theorem ext_of_isPullbackComp {a b : Grothendieck (points F H)} {χ χ' : a ⟶ b}
    (hb : χ.base = χ'.base) {t : F.obj (H.obj a.base).unop ⟶ T} {t' : F.obj (H.obj b.base).unop ⟶ T}
    {u : (pullback t).obj M ⟶ a.fiber.of.obj} [IsIso u] {v : (pullback t').obj M ⟶ b.fiber.of.obj}
    {e : baseMap χ.base ≫ t = t'} {e' : baseMap χ'.base ≫ t = t'}
    (h : IsPullbackComp (baseMap χ.base) t e u (moduleHom χ.fiber) v)
    (h' : IsPullbackComp (baseMap χ'.base) t e' u (moduleHom χ'.fiber) v) : χ = χ' := by
  obtain ⟨f, w⟩ := χ
  obtain ⟨f', w'⟩ := χ'
  obtain rfl : f = f' := hb
  exact congrArg (Grothendieck.Hom.mk f) (hom_ext_moduleHom (h.unique h'))

/-- There is a morphism between inverse images of one module over every map of the bases that is
compatible with the maps to the module. -/
theorem exists_hom_isPullbackComp {a b : Grothendieck (points F H)} (f : a.base ⟶ b.base)
    {t : F.obj (H.obj a.base).unop ⟶ T} {t' : F.obj (H.obj b.base).unop ⟶ T}
    (e : baseMap f ≫ t = t') (u : (pullback t).obj M ≅ a.fiber.of.obj)
    (v : (pullback t').obj M ≅ b.fiber.of.obj) :
    ∃ (χ : a ⟶ b) (_ : χ.base = f) (e' : baseMap χ.base ≫ t = t'),
      IsPullbackComp (baseMap χ.base) t e' u.hom (moduleHom χ.fiber) v.hom :=
  let ⟨w, hw⟩ := Scheme.Modules.exists_isPullbackComp e u v
  ⟨⟨f, ⟨ObjectProperty.isoMk _ w⟩⟩, rfl, e, hw⟩

/-- **Families of inverse images of one module**: a map between the bases of two such families that
is compatible with the maps to the module is one of families. -/
theorem exists_natTrans_of_isPullbackComp {J : Type*} [Category* J]
    (A B : J ⥤ Grothendieck (points F H)) (β : ∀ j, (A.obj j).base ⟶ (B.obj j).base)
    (hβ : ∀ {i j : J} (φ : i ⟶ j), (A.map φ).base ≫ β j = β i ≫ (B.map φ).base)
    {t : ∀ j, F.obj (H.obj (A.obj j).base).unop ⟶ T}
    {t' : ∀ j, F.obj (H.obj (B.obj j).base).unop ⟶ T} (ht : ∀ j, baseMap (β j) ≫ t j = t' j)
    (u : ∀ j, (pullback (t j)).obj M ≅ (A.obj j).fiber.of.obj)
    (v : ∀ j, (pullback (t' j)).obj M ≅ (B.obj j).fiber.of.obj)
    (hA : ∀ {i j : J} (φ : i ⟶ j), ∃ e : baseMap (A.map φ).base ≫ t i = t j,
      IsPullbackComp (baseMap (A.map φ).base) (t i) e (u i).hom (moduleHom (A.map φ).fiber)
        (u j).hom)
    (hB : ∀ {i j : J} (φ : i ⟶ j), ∃ e : baseMap (B.map φ).base ≫ t' i = t' j,
      IsPullbackComp (baseMap (B.map φ).base) (t' i) e (v i).hom (moduleHom (B.map φ).fiber)
        (v j).hom) :
    ∃ α : A ⟶ B, ∀ j, (α.app j).base = β j := by
  choose α hα e hc using fun j => exists_hom_isPullbackComp (β j) (ht j) (u j) (v j)
  refine ⟨{ app := α, naturality := fun i j φ => ?_ }, hα⟩
  obtain ⟨e₁, h₁⟩ := hA φ
  obtain ⟨e₂, h₂⟩ := hB φ
  have hb : (A.map φ ≫ α j).base = (α i ≫ B.map φ).base := by
    change (A.map φ).base ≫ (α j).base = (α i).base ≫ (B.map φ).base
    rw [hα, hα, hβ]
  exact ext_of_isPullbackComp hb
    (h₁.paste (hc j) (isPullbackComp_comp (A.map φ) (α j))
      (by rw [← baseMap_comp, Category.assoc, e₁, e]))
    ((hc i).paste h₂ (isPullbackComp_comp (α i) (B.map φ))
      (by rw [← baseMap_comp, Category.assoc, e, e₂]))

end

/-- The same for a family over the algebras that is taken along a functor. -/
theorem exists_natTrans_comp_of_isPullbackComp {k : Type u} [CommRing k]
    {H : CommAlgCat.{u} k ⥤ Cᵒᵖ} {J J' : Type*} [Category* J] [Category* J']
    (A : J ⥤ Grothendieck (points F H)) (E : J ⥤ J') (B : J' ⥤ Grothendieck (points F H))
    (β : ∀ j, (A.obj j).base ⟶ (B.obj (E.obj j)).base)
    (hβ : ∀ {i j : J} (φ : i ⟶ j), (A.map φ).base ≫ β j = β i ≫ (B.map (E.map φ)).base)
    {t : ∀ j, F.obj (H.obj (A.obj j).base).unop ⟶ T}
    {t' : ∀ j, F.obj (H.obj (B.obj j).base).unop ⟶ T} (ht : ∀ j, baseMap (β j) ≫ t j = t' (E.obj j))
    (u : ∀ j, (pullback (t j)).obj M ≅ (A.obj j).fiber.of.obj)
    (v : ∀ j, (pullback (t' j)).obj M ≅ (B.obj j).fiber.of.obj)
    (hA : ∀ {i j : J} (φ : i ⟶ j), ∃ e : baseMap (A.map φ).base ≫ t i = t j,
      IsPullbackComp (baseMap (A.map φ).base) (t i) e (u i).hom (moduleHom (A.map φ).fiber)
        (u j).hom)
    (hB : ∀ {i j : J'} (φ : i ⟶ j), ∃ e : baseMap (B.map φ).base ≫ t' i = t' j,
      IsPullbackComp (baseMap (B.map φ).base) (t' i) e (v i).hom (pointHom (B.map φ)) (v j).hom) :
    ∃ α : A ⟶ E ⋙ B, ∀ j, (α.app j).base = β j :=
  exists_natTrans_of_isPullbackComp A (E ⋙ B) β hβ (t' := fun j => t' (E.obj j)) ht u
    (fun j => v (E.obj j)) hA fun φ => hB (E.map φ)

end AlgebraicGeometry.LineBundleTensor

end
