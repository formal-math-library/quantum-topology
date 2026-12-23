/-
Natural transformations are determined by their values on a generating family and extend from it.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Natural transformations on a generating family

Let `P` be a family of objects of a preadditive category such that every object is a retract of a
finite direct sum of members of `P`.

* `CategoryTheory.RetractPres.Generates.natTrans_ext`: a natural transformation between additive
  functors is determined by its components at the members of `P`.
* `CategoryTheory.RetractPres.Generates.exists_natTrans`,
  `CategoryTheory.RetractPres.Generates.exists_natIso`: components at the members of `P` which are
  natural for all morphisms between them extend.
* `CategoryTheory.RetractPres.Generates.isMonoidal`: a natural transformation between monoidal
  functors is monoidal if this is true on the values of a monoidal functor that generate.
-/

namespace CategoryTheory.RetractPres.Generates

universe v u v' u' uM v₀ u₀

open MonoidalCategory

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {M : Type uM} {P : M → C}
  (g : RetractPres.Generates P) {D : Type u'} [Category.{v'} D] [Preadditive D] {G G' : C ⥤ D}
include g

/-- A natural transformation is determined by its components at a generating family. -/
theorem natTrans_ext [G.Additive] {σ τ : G ⟶ G'} (h : ∀ m, σ.app (P m) = τ.app (P m)) : σ = τ := by
  refine NatTrans.ext (funext fun Y => ?_)
  obtain ⟨n, d, ⟨p⟩⟩ := g Y
  have h1 (σ : G ⟶ G') : σ.app Y =
      ∑ i, G.map (p.s i) ≫ σ.app (P (d i)) ≫ G'.map (p.r i) := by
    conv_lhs => rw [← Category.id_comp (σ.app Y), ← G.map_id, ← p.sum_s_r, Functor.map_sum,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Functor.map_comp, Category.assoc, σ.naturality]
  rw [h1 σ, h1 τ]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- **Components at a generating family extend** to a natural transformation if they are natural for
the morphisms between the members of the family. -/
theorem exists_natTrans [G.Additive] [G'.Additive] (κ : ∀ m, G.obj (P m) ⟶ G'.obj (P m))
    (hκ : ∀ {m n} (f : P m ⟶ P n), G.map f ≫ κ n = κ m ≫ G'.map f) :
    ∃ σ : G ⟶ G', ∀ m, σ.app (P m) = κ m := by
  let A (Y : C) : G.obj Y ⟶ G'.obj Y :=
    ∑ i, G.map ((g.pres Y).s i) ≫ κ (g.deg Y i) ≫ G'.map ((g.pres Y).r i)
  have hA {Y Z : C} (f : Y ⟶ Z) : G.map f ≫ A Z = A Y ≫ G'.map f := by
    have h1 : G.map f = ∑ i, G.map ((g.pres Y).s i) ≫ G.map ((g.pres Y).r i ≫ f) := by
      conv_lhs => rw [← Category.id_comp f, ← (g.pres Y).sum_s_r, Preadditive.sum_comp, G.map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, G.map_comp]
    have h2 : G'.map f = ∑ j, G'.map (f ≫ (g.pres Z).s j) ≫ G'.map ((g.pres Z).r j) := by
      conv_lhs => rw [← Category.comp_id f, ← (g.pres Z).sum_s_r, Preadditive.comp_sum, G'.map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, G'.map_comp]
    rw [h1, h2]
    simp only [A, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h3 := hκ ((g.pres Y).r i ≫ f ≫ (g.pres Z).s j)
    rw [← G.map_comp_assoc ((g.pres Y).r i ≫ f), Category.assoc, reassoc_of% h3,
      ← G'.map_comp_assoc]
  refine ⟨⟨A, fun _ _ => hA⟩, fun m => ?_⟩
  have h1 (i) : G.map ((g.pres (P m)).s i) ≫ κ (g.deg (P m) i) ≫ G'.map ((g.pres (P m)).r i) =
      κ m ≫ G'.map ((g.pres (P m)).s i ≫ (g.pres (P m)).r i) := by
    rw [← Category.assoc, hκ, Category.assoc, ← G'.map_comp]
  change A (P m) = κ m
  rw [show A (P m) = _ from Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum,
    ← G'.map_sum, (g.pres (P m)).sum_s_r, G'.map_id, Category.comp_id]

/-- **Isomorphisms on a generating family extend.** -/
theorem exists_natIso [G.Additive] [G'.Additive] (κ : ∀ m, G.obj (P m) ≅ G'.obj (P m))
    (hκ : ∀ {m n} (f : P m ⟶ P n), G.map f ≫ (κ n).hom = (κ m).hom ≫ G'.map f) :
    ∃ σ : G ≅ G', ∀ m, σ.hom.app (P m) = (κ m).hom := by
  obtain ⟨σ, hσ⟩ := g.exists_natTrans (fun m => (κ m).hom) hκ
  obtain ⟨τ, hτ⟩ := g.exists_natTrans (fun m => (κ m).inv) fun f => by
    rw [Iso.comp_inv_eq, Category.assoc, hκ, Iso.inv_hom_id_assoc]
  exact ⟨⟨σ, τ, g.natTrans_ext fun m => by simp [hσ, hτ], g.natTrans_ext fun m => by simp [hσ, hτ]⟩,
    hσ⟩

/-- Morphisms from a tensor product are determined on a generating family. -/
private theorem tensor_hom_ext [MonoidalCategory D] [MonoidalPreadditive D] [G.Additive] {Y Z : C}
    {V : D} {f f' : G.obj Y ⊗ G.obj Z ⟶ V} (h : ∀ m n (s : P m ⟶ Y) (t : P n ⟶ Z),
      (G.map s ⊗ₘ G.map t) ≫ f = (G.map s ⊗ₘ G.map t) ≫ f') : f = f' := by
  have h1 (Y : C) : ∑ i, G.map ((g.pres Y).s i) ≫ G.map ((g.pres Y).r i) = 𝟙 (G.obj Y) := by
    simp only [← G.map_comp, ← G.map_sum, (g.pres Y).sum_s_r, G.map_id]
  rw [← Category.id_comp f, ← Category.id_comp f', ← id_tensorHom_id, ← h1, ← h1]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← tensorHom_comp_tensorHom, Category.assoc, h, Category.assoc]

end

section

variable {E : Type u₀} [Category.{v₀} E] [MonoidalCategory E] {C : Type u} [Category.{v} C]
  [Preadditive C] [MonoidalCategory C] {π : E ⥤ C} [π.Monoidal]
  (g : RetractPres.Generates π.obj) {D : Type u'} [Category.{v'} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] {G G' : C ⥤ D} [G.Additive] [G.Monoidal]
  [G'.Monoidal]
include g

/-- **A natural transformation between monoidal functors is monoidal** if it is monoidal on the
values of a monoidal functor which generate the category. -/
theorem isMonoidal (σ : G ⟶ G') (hσ : NatTrans.IsMonoidal (Functor.whiskerLeft π σ)) :
    NatTrans.IsMonoidal σ where
  unit := by
    have h1 := hσ.unit
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc,
      Functor.whiskerLeft_app, σ.naturality, ← Category.assoc, cancel_mono] at h1
    exact h1
  tensor Y Z := by
    refine g.tensor_hom_ext fun a b s t => ?_
    have h1 := hσ.tensor a b
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc,
      Functor.whiskerLeft_app, σ.naturality, ← Category.assoc, ← Category.assoc, cancel_mono] at h1
    rw [Functor.LaxMonoidal.μ_natural_assoc, σ.naturality, reassoc_of% h1,
      tensorHom_comp_tensorHom_assoc, σ.naturality, σ.naturality, ← tensorHom_comp_tensorHom_assoc,
      Functor.LaxMonoidal.μ_natural]
    rfl

end

end CategoryTheory.RetractPres.Generates
