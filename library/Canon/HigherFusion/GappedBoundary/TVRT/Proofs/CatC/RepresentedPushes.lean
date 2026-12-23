/-
Cocartesian morphisms of represented displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cocart
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Represented

/-!
# Cocartesian morphisms of represented displayed categories

Invertible 2-morphisms are cocartesian in the displayed category that a string of 1-morphisms
represents: objects move along edges by composition and along maps of finite pointed sets by images.

## Main definitions

* `FurtherProofs.CatC.Skeleton.ofMap`: morphisms over an identity, given by 2-morphisms.
* `FurtherProofs.CatC.Skeleton.pushOb`, `imageOb`: composites and images of objects.

## Main results

* `FurtherProofs.CatC.Skeleton.isCocart_pushOb`: objects move by cocartesian morphisms.
* `FurtherProofs.CatC.Skeleton.isIso_of_isCocart`: cocartesian morphisms are invertible.
-/

open CategoryTheory HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m k l : SegalGamma}

instance isIso_extend {u f₀₁ f₁₂ f₀₂ : Simplices Q 1 m} (W : Triangle f₀₁ f₁₂ f₀₂)
    (hu : (vertex 1).obj u = (vertex 0).obj f₀₁) (g : m ⟶ k) {w : Simplices Q 1 k}
    (a : (Images.push g).obj (comp u f₀₁ hu) ⟶ w) [IsIso a] : IsIso (extend W hu g a) := by
  unfold extend
  infer_instance

namespace Skeleton

variable {P : Type} [Preorder P] (x : Skeleton Q m P) (b : ∀ k, Simplices Q 0 k)
  (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

/-- Invertible morphisms are cocartesian. -/
theorem isCocart_of_isIso {i j : P} {h : i ≤ j} {r : m ⟶ k} {g : k ⟶ l}
    {u : (x.represented b sc).Ob i r} {w : (x.represented b sc).Ob j (r ≫ g)}
    (a : (Images.push g).obj (comp u.1 ((Images.push r).obj (x.edge h))
      (x.vertex_eq_zero h u.2.2)) ⟶ w.1) (ha : IsIso a) :
    (x.represented b sc).IsCocart (h := h) (g := g) (x := u) (y := w) a := fun h' l' g' z => by
  let e := asIso (extend (x.pushTriangle r h h') (x.vertex_eq_zero h u.2.2) g a)
  exact ⟨fun c c' hc => (cancel_epi ((Images.push g').mapIso e).hom).1 hc,
    fun c => ⟨((Images.push g').mapIso e).inv ≫ c, ((Images.push g').mapIso e).hom_inv_id_assoc c⟩⟩

variable {x b sc}

/-- The morphism over an identity of the preorder given by a 2-morphism. -/
def ofMap {i : P} {r : m ⟶ k} {g : k ⟶ l} {u : (x.represented b sc).Ob i r}
    {w : (x.represented b sc).Ob i (r ≫ g)} (a : (Images.push g).obj u.1 ⟶ w.1) :
    (x.represented b sc).Hom (le_refl i) g u w :=
  (Images.push g).map (unitor (p := (Images.push r).obj (x.pt i)) u.2.2
    (congrArg (Images.push r).obj (x.edge_refl i)) (x.vertex_eq_zero (le_refl i) u.2.2)) ≫ a

theorem comp_ofMap {i j : P} {h : i ≤ j} {k' : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {g' : l ⟶ k'}
    {u : (x.represented b sc).Ob i r} {w : (x.represented b sc).Ob j (r ≫ g)}
    {z : (x.represented b sc).Ob j (r ≫ g ≫ g')} (a : (x.represented b sc).Hom h g u w)
    (c : (Images.push g').obj w.1 ⟶ z.1) :
    (x.represented b sc).comp a (ofMap (r := r ≫ g) c) = (Images.push g').map a ≫ c := by
  have e := extend_comp_unitor (x.vertex_eq_zero h u.2.2) g (p := (Images.push r).obj (x.pt j))
      (x.pushTriangle r h (le_refl j)) (congrArg (Images.push r).obj (x.edge_refl j))
      (congrArg (Images.push r).obj (x.vertex_one h)) ((x.restrict r OrderHom.id).map_right h) a
      w.2.2 (x.vertex_eq_zero (r := r ≫ g) (le_refl j) w.2.2)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c)
    (((Images.push g').map_comp _ _).symm.trans (congrArg (Images.push g').map e)))

theorem ofMap_comp {i j : P} {h : i ≤ j} {k' : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {g' : l ⟶ k'}
    {u : (x.represented b sc).Ob i r} {w : (x.represented b sc).Ob i (r ≫ g)}
    {z : (x.represented b sc).Ob j (r ≫ g ≫ g')} (a : (Images.push g).obj u.1 ⟶ w.1)
    (c : (x.represented b sc).Hom h (r := r ≫ g) g' w z) :
    ((x.represented b sc).comp (ofMap a) c : (x.represented b sc).Hom h (g ≫ g') u z) =
      (Images.push g').map (((compTriangle u.1 ((Images.push r).obj (x.edge h))
        (x.vertex_eq_zero h u.2.2)).push g).map (compTriangle w.1 _
          (x.vertex_eq_zero (r := r ≫ g) h w.2.2)) a (𝟙 _)) ≫ c := by
  have e := extend_map_unitor (x.vertex_eq_zero (le_refl i) u.2.2) g
    (p := (Images.push r).obj (x.pt i)) (x.pushTriangle r (le_refl i) h)
    (congrArg (Images.push r).obj (x.edge_refl i)) u.2.2
    (congrArg (Images.push r).obj (x.vertex_zero h)) ((x.restrict r OrderHom.id).map_left h) a
    (x.vertex_eq_zero (r := r ≫ g) h w.2.2)
  exact congrArg (fun t => (Images.push g').map t ≫ c) e

theorem ofMap_bijective {i : P} {r : m ⟶ k} {g : k ⟶ l} {u : (x.represented b sc).Ob i r}
    {w : (x.represented b sc).Ob i (r ≫ g)} :
    Function.Bijective
      (ofMap : ((Images.push g).obj u.1 ⟶ w.1) → (x.represented b sc).Hom _ g u w) := by
  have h := isIso_unitor (p := (Images.push r).obj (x.pt i)) u.2.2
    (congrArg (Images.push r).obj (x.edge_refl i)) (x.vertex_eq_zero (le_refl i) u.2.2)
  let e := (Images.push g).mapIso (@asIso _ _ _ _ _ h)
  exact ⟨fun c c' hc => (cancel_epi e.hom).1 hc, fun c => ⟨e.inv ≫ c, e.hom_inv_id_assoc c⟩⟩

theorem ofMap_comp_ofMap {i : P} {k' : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {g' : l ⟶ k'}
    {u : (x.represented b sc).Ob i r} {w : (x.represented b sc).Ob i (r ≫ g)}
    {z : (x.represented b sc).Ob i (r ≫ g ≫ g')} (a : (Images.push g).obj u.1 ⟶ w.1)
    (c : (Images.push g').obj w.1 ⟶ z.1) :
    (x.represented b sc).comp (ofMap a) (ofMap (r := r ≫ g) c) =
      (ofMap ((Images.push g').map a ≫ c) : (x.represented b sc).Hom _ (g ≫ g') u z) :=
  (comp_ofMap (ofMap a) c).trans ((congrArg (· ≫ c) ((Images.push g').map_comp _ _)).trans
    (Category.assoc _ _ _))

variable (x sc)

variable (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)

/-- Objects move along maps of finite pointed sets and edges. -/
def pushOb {i j : P} (h : i ≤ j) {r : m ⟶ k} (g : k ⟶ l) (u : (x.represented b sc).Ob i r) :
    (x.represented b sc).Ob j (r ≫ g) :=
  let V := compTriangle u.1 ((Images.push r).obj (x.edge h)) (x.vertex_eq_zero h u.2.2)
  ⟨(Images.push g).obj (comp u.1 ((Images.push r).obj (x.edge h)) (x.vertex_eq_zero h u.2.2)),
    (congrArg (Images.push g).obj (V.vertex_long_zero.trans u.2.1)).trans (hb g),
    congrArg (Images.push g).obj (V.vertex_long_one.trans
      (congrArg (Images.push r).obj (x.vertex_one h)))⟩

theorem isCocart_pushOb {i j : P} (h : i ≤ j) {r : m ⟶ k} (g : k ⟶ l)
    (u : (x.represented b sc).Ob i r) :
    (x.represented b sc).IsCocart (h := h) (g := g) (x := u) (y := x.pushOb sc hb h g u)
      (𝟙 ((Images.push g).obj (comp u.1 ((Images.push r).obj (x.edge h))
        (x.vertex_eq_zero h u.2.2)))) :=
  x.isCocart_of_isIso b sc _ (IsIso.id _)

include hb in
theorem hasPushes_represented : (x.represented b sc).HasPushes := fun h _ _ u =>
  ⟨x.pushOb sc hb h (𝟙 _) u, _, Displayed.IsCocart.isPush (x.isCocart_pushOb sc hb h (𝟙 _) u)⟩

/-- The image of an object along a map of finite pointed sets. -/
def imageOb {i : P} {r : m ⟶ k} (g : k ⟶ l) (u : (x.represented b sc).Ob i r) :
    (x.represented b sc).Ob i (r ≫ g) :=
  ⟨(Images.push g).obj u.1, (congrArg (Images.push g).obj u.2.1).trans (hb g),
    congrArg (Images.push g).obj u.2.2⟩

variable {x sc}

theorem isCocart_ofMap {i : P} {r : m ⟶ k} {g : k ⟶ l} {u : (x.represented b sc).Ob i r}
    {w : (x.represented b sc).Ob i (r ≫ g)} (a : (Images.push g).obj u.1 ⟶ w.1) (ha : IsIso a) :
    (x.represented b sc).IsCocart (ofMap a : (x.represented b sc).Hom _ g u w) := by
  have h := isIso_unitor (p := (Images.push r).obj (x.pt i)) u.2.2
    (congrArg (Images.push r).obj (x.edge_refl i)) (x.vertex_eq_zero (le_refl i) u.2.2)
  have h' := @Functor.map_isIso _ _ _ _ _ _ (Images.push g) _ h
  exact fun {_} h₁ _ g' z => x.isCocart_of_isIso b sc _ (IsIso.comp_isIso' h' ha) h₁ g' z

include hb in
theorem isIso_of_isCocart {i : P} {r : m ⟶ k} {g : k ⟶ l} {u : (x.represented b sc).Ob i r}
    {w : (x.represented b sc).Ob i (r ≫ g)} (a : (Images.push g).obj u.1 ⟶ w.1)
    (ha : (x.represented b sc).IsCocart (ofMap a : (x.represented b sc).Hom _ g u w)) :
    IsIso a := by
  let v := x.imageOb sc hb g u
  obtain ⟨c, hc⟩ := (ha (le_refl i) (𝟙 l) v).2 (ofMap (𝟙 _))
  obtain ⟨c, rfl⟩ := (ofMap_bijective (r := r ≫ g) (g := 𝟙 l) (u := w) (w := v)).2 c
  have hc' := ofMap_bijective.1 ((ofMap_comp_ofMap (g' := 𝟙 l) (w := w) (z := v) a c).symm.trans hc)
  refine ⟨c, hc', (ofMap_bijective (r := r ≫ g) (g := 𝟙 l) (u := w) (w := w)).1
    ((ha (le_refl i) (𝟙 l) w).1 ?_)⟩
  refine (ofMap_comp_ofMap (g' := 𝟙 l) (w := w) (z := w) a (c ≫ a)).trans (Eq.trans ?_
    (ofMap_comp_ofMap (g' := 𝟙 l) (w := w) (z := w) a (𝟙 _)).symm)
  refine congrArg ofMap ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hc').trans ((Category.id_comp _).trans
    (Category.comp_id _).symm))

end Skeleton

end FurtherProofs.CatC

end
