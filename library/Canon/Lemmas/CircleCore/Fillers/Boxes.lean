/-
Cells with given faces in one direction and walls in the others.
-/
import Canon.Lemmas.CircleCore.Fillers.Faces
import Canon.Lemmas.CircleCore.Fillers.Indices
import Mathlib.CategoryTheory.Products.Associator

/-!
# Faces in one direction and walls in the others

Let a diagram on a product `C × E` be injectively fibrant, and let restriction to the faces `s` of
an object of `C` be a weak equivalence. Then cells can be chosen with given faces `s` and any given
walls in the directions `E`.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toFaces_walls`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C E : Type} [SmallCategory C] [SmallCategory E] {D : Type} [SmallCategory D]
  (Z : C × E ⥤ D ⥤ SSet.{u})

/-- The diagram as one on `C` of diagrams in the other directions. -/
abbrev alongFirst : C ⥤ E × D ⥤ SSet.{u} :=
  Functor.curry.obj Z ⋙ Functor.uncurry

/-- The values of this diagram. -/
def alongFirstIso (c : C) (e : E) :
    Z.obj (c, e) ≅ (Functor.curry.obj ((alongFirst Z).obj c)).obj e :=
  (Functor.currying.unitIso.app ((Functor.curry.obj Z).obj c)).app e

variable {Z}

theorem alongFirstIso_map {c c' : C} (f : c ⟶ c') (e : E) :
    Z.map (f ×ₘ 𝟙 e) ≫ (alongFirstIso Z c' e).hom =
      (alongFirstIso Z c e).hom ≫ (Functor.curry.map ((alongFirst Z).map f)).app e :=
  congrArg (fun t => t.app e)
    (Functor.currying.unitIso.hom.naturality ((Functor.curry.obj Z).map f))

theorem alongFirstIso_wall (c : C) {e e' : E} (g : e ⟶ e') :
    Z.map (𝟙 c ×ₘ g) ≫ (alongFirstIso Z c e').hom =
      (alongFirstIso Z c e).hom ≫ (Functor.curry.obj ((alongFirst Z).obj c)).map g :=
  (Functor.currying.unitIso.hom.app ((Functor.curry.obj Z).obj c)).naturality g

theorem isInjectivelyFibrant_alongFirst (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z)) :
    IsInjectivelyFibrant (Functor.uncurry.obj (alongFirst Z)) := by
  refine isInjectivelyFibrant_of_iso (isInjectivelyFibrant_comp hZ (prod.associativity C E D).symm)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {q q'} f => ?_)
  have h : f.1 ×ₘ f.2.1 = (f.1 ×ₘ 𝟙 q.2.1) ≫ (𝟙 q'.1 ×ₘ f.2.1) :=
    Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2.1).symm
  have h' := congrArg (fun t => (Z.map t).app q.2.2 ≫ (Z.obj (q'.1, q'.2.1)).map f.2.2) h
  rw [Z.map_comp] at h'
  exact (Category.comp_id _).trans (h'.trans ((Category.assoc _ _ _).trans
    (Category.id_comp _).symm))

variable {c₀ : C} {ι : Type} {c : ι → C} {s : ∀ j, c₀ ⟶ c j} {e₀ : E}

/-- **Cells with given faces and walls.** The faces `r` of an object of the product generate all
morphisms that pass through one of `s` in the first direction or are walls `W` in the others. -/
theorem rlp_toFaces_walls (h : (monomorphisms (E × D ⥤ SSet.{u})).rlp (toFaces (alongFirst Z) s))
    {κ : Type} {p : κ → C × E} (r : ∀ k, (c₀, e₀) ⟶ p k) (W : ∀ {e}, (e₀ ⟶ e) → Prop)
    (hr : ∀ {q} (f : (c₀, e₀) ⟶ q), (∃ k, ∃ t : p k ⟶ q, r k ≫ t = f) ↔
      (∃ j, ∃ t : c j ⟶ q.1, s j ≫ t = f.1) ∨ W f.2) :
    (monomorphisms (D ⥤ SSet.{u})).rlp (toFaces Z r) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hs (j : ι) : ∃ k, ∃ t : p k ⟶ (c j, e₀), r k ≫ t = s j ×ₘ 𝟙 e₀ :=
    (hr _).2 (.inl ⟨j, 𝟙 _, Category.comp_id _⟩)
  let K := {g : Σ e, e₀ ⟶ e // W g.2}
  have hw (g : K) : ∃ k, ∃ t : p k ⟶ (c₀, g.1.1), r k ≫ t = 𝟙 c₀ ×ₘ g.1.2 := (hr _).2 (.inr g.2)
  let v (j : ι) : B ⟶ (Functor.curry.obj ((alongFirst Z).obj (c j))).obj e₀ :=
    b ≫ faces.at (s j ×ₘ 𝟙 e₀) (hs j) ≫ (alongFirstIso Z _ _).hom
  let u (g : K) : B ⟶ (Functor.curry.obj ((alongFirst Z).obj c₀)).obj g.1.1 :=
    b ≫ faces.at (𝟙 c₀ ×ₘ g.1.2) (hw g) ≫ (alongFirstIso Z _ _).hom
  have hav (j : ι) : i ≫ v j = (a ≫ (alongFirstIso Z _ _).hom) ≫
      (Functor.curry.map ((alongFirst Z).map (s j))).app e₀ := by
    rw [Category.assoc, ← alongFirstIso_map, ← sq.w_assoc, ← Category.assoc (toFaces Z r),
      toFaces_at]
  have hau (g : K) : i ≫ u g = (a ≫ (alongFirstIso Z _ _).hom) ≫
      (Functor.curry.obj ((alongFirst Z).obj c₀)).map g.1.2 := by
    rw [Category.assoc, ← alongFirstIso_wall, ← sq.w_assoc, ← Category.assoc (toFaces Z r),
      toFaces_at]
  have hvu (j : ι) (g : K) : v j ≫ (Functor.curry.obj ((alongFirst Z).obj (c j))).map g.1.2 =
      u g ≫ (Functor.curry.map ((alongFirst Z).map (s j))).app g.1.1 := by
    have h' : ∃ k, ∃ t : p k ⟶ (c j, g.1.1), r k ≫ t = s j ×ₘ g.1.2 :=
      (hr _).2 (.inl ⟨j, 𝟙 _, Category.comp_id _⟩)
    simp only [v, u, Category.assoc]
    rw [← alongFirstIso_wall, ← alongFirstIso_map, ← Category.assoc (faces.at _ _),
      ← Category.assoc (faces.at _ _),
      faces.at_comp (hs j) _ (Prod.ext (Category.comp_id _) (Category.id_comp _)) h',
      faces.at_comp (hw g) _ (Prod.ext (Category.id_comp _) (Category.comp_id _)) h']
  have hv {j j' : ι} {d : C} (t : c j ⟶ d) (t' : c j' ⟶ d) (h : s j ≫ t = s j' ≫ t') :
      v j ≫ (Functor.curry.map ((alongFirst Z).map t)).app e₀ =
        v j' ≫ (Functor.curry.map ((alongFirst Z).map t')).app e₀ := by
    have h' : ∃ k, ∃ q : p k ⟶ (d, e₀), r k ≫ q = (s j ≫ t) ×ₘ 𝟙 e₀ := (hr _).2 (.inl ⟨j, t, rfl⟩)
    simp only [v, Category.assoc]
    rw [← alongFirstIso_map, ← alongFirstIso_map, ← Category.assoc (faces.at _ _),
      ← Category.assoc (faces.at _ _), faces.at_comp (r' := (s j ≫ t) ×ₘ 𝟙 e₀) (hs j) _
        (Prod.ext rfl (Category.comp_id _)) h',
      faces.at_comp (hs j') _ (Prod.ext h.symm (Category.comp_id _)) h']
  have hu {g g' : K} {e : E} (t : g.1.1 ⟶ e) (t' : g'.1.1 ⟶ e) (h : g.1.2 ≫ t = g'.1.2 ≫ t') :
      u g ≫ (Functor.curry.obj ((alongFirst Z).obj c₀)).map t =
        u g' ≫ (Functor.curry.obj ((alongFirst Z).obj c₀)).map t' := by
    have h' : ∃ k, ∃ q : p k ⟶ (c₀, e), r k ≫ q = 𝟙 c₀ ×ₘ (g.1.2 ≫ t) := by
      obtain ⟨k, q, hq⟩ := hw g
      exact ⟨k, q ≫ (𝟙 c₀ ×ₘ t), by
        rw [← Category.assoc, hq]; exact Prod.ext (Category.comp_id _) rfl⟩
    simp only [u, Category.assoc]
    rw [← alongFirstIso_wall, ← alongFirstIso_wall, ← Category.assoc (faces.at _ _),
      ← Category.assoc (faces.at _ _), faces.at_comp (r' := 𝟙 c₀ ×ₘ (g.1.2 ≫ t)) (hw g) _
        (Prod.ext (Category.comp_id _) rfl) h',
      faces.at_comp (hw g') _ (Prod.ext (Category.comp_id _) h.symm) h']
  obtain ⟨x, hx, hx', hx''⟩ := exists_filler h i (fun g : K => g.1.2) _ v u hav hau hvu hv hu
  obtain ⟨y, rfl⟩ : ∃ y, y ≫ (alongFirstIso Z c₀ e₀).hom = x :=
    ⟨x ≫ (alongFirstIso Z _ _).inv, by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  have hy (j : ι) : y ≫ Z.map (s j ×ₘ 𝟙 e₀) = b ≫ faces.at _ (hs j) := by
    rw [← cancel_mono (alongFirstIso Z _ _).hom, Category.assoc, alongFirstIso_map,
      ← Category.assoc, hx', Category.assoc]
  have hy' (g : K) : y ≫ Z.map (𝟙 c₀ ×ₘ g.1.2) = b ≫ faces.at _ (hw g) := by
    rw [← cancel_mono (alongFirstIso Z _ _).hom, Category.assoc, alongFirstIso_wall,
      ← Category.assoc, hx'', Category.assoc]
  refine ⟨⟨⟨y, ?_, faces.hom_ext fun k => ?_⟩⟩⟩
  · rw [← cancel_mono (alongFirstIso Z _ _).hom, Category.assoc, hx]
  · have h' : ∃ k', ∃ t : p k' ⟶ p k, r k' ≫ t = r k := ⟨k, 𝟙 _, Category.comp_id _⟩
    have e : faces.proj Z r k = faces.at (r k) h' := by
      rw [faces.at_eq h' (𝟙 _) (Category.comp_id _), Z.map_id, Category.comp_id]
    rw [Category.assoc, e, toFaces_at]
    obtain ⟨j, t, ht⟩ | hk := (hr _).1 h'
    · have hf : (s j ×ₘ 𝟙 e₀) ≫ (t ×ₘ (r k).2) = r k := Prod.ext ht (Category.id_comp _)
      rw [← faces.at_comp (hs j) _ hf, ← Category.assoc, ← hy, Category.assoc, ← Z.map_comp, hf]
    · have hf : (𝟙 c₀ ×ₘ (r k).2) ≫ ((r k).1 ×ₘ 𝟙 (p k).2) = r k :=
        Prod.ext (Category.id_comp _) (Category.comp_id _)
      rw [← faces.at_comp (hw ⟨⟨_, (r k).2⟩, hk⟩) _ hf, ← Category.assoc, ← hy', Category.assoc,
        ← Z.map_comp, hf]

end AdditionalLemmas.CircleCore

end
