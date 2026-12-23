import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition

/-!
# Componentwise actions and middle isomorphisms

Let pairs act componentwise on the values of a bifunctor, through a monoidal functor on pairs.
Moving an object of a category mapping to both factors from the first entry of a pair to the
second, by an isomorphism of its two images, acts as moving it from one argument of the
bifunctor to the other, provided this holds of the isomorphism itself.

## Main results

* `BraidedDualizability.Componentwise.pairAction_eq`: a pair acts by its two entries in turn.
* `BraidedDualizability.Componentwise.middleBalance_action`,
  `BraidedDualizability.Componentwise.middleBalance_rightAction`: the left and right actions of a
  middle balancing.
-/

namespace BraidedDualizability.Componentwise

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

section Left

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {M : Type u₄} [Category.{v₄} M] [MonoidalLeftAction C M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalLeftAction D N]
  {Z : Type u₆} [Category.{v₆} Z] [MonoidalLeftAction T Z]
  {P : C × D ⥤ T} [P.Monoidal] {F : M ⥤ N ⥤ Z}
  (L : ∀ (c : C) (d : D) (m : M) (n : N),
    P.obj (c, d) ⊙ₗ (F.obj m).obj n ≅ (F.obj (c ⊙ₗ m)).obj (d ⊙ₗ n))

/-- The first factor acting on a value of the bifunctor. -/
def fstAction (c : C) (m : M) (n : N) :
    P.obj (c, 𝟙_ D) ⊙ₗ (F.obj m).obj n ⟶ (F.obj (c ⊙ₗ m)).obj n :=
  (L c (𝟙_ D) m n).hom ≫ (F.obj (c ⊙ₗ m)).map (λₗ n).hom

/-- The second factor acting on a value of the bifunctor. -/
def sndAction (d : D) (m : M) (n : N) :
    P.obj (𝟙_ C, d) ⊙ₗ (F.obj m).obj n ⟶ (F.obj m).obj (d ⊙ₗ n) :=
  (L (𝟙_ C) d m n).hom ≫ (F.map (λₗ m).hom).app (d ⊙ₗ n)

variable
  (hmap : ∀ {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d') (m : M) (n : N),
    P.map (f ×ₘ g) ⊵ₗ (F.obj m).obj n ≫ (L c' d' m n).hom =
      (L c d m n).hom ≫ (F.map (f ⊵ₗ m)).app (d ⊙ₗ n) ≫ (F.obj (c' ⊙ₗ m)).map (g ⊵ₗ n))
  (hobj : ∀ (c : C) (d : D) {m m' : M} (u : m ⟶ m') {n n' : N} (v : n ⟶ n'),
    P.obj (c, d) ⊴ₗ ((F.map u).app n ≫ (F.obj m').map v) ≫ (L c d m' n').hom =
      (L c d m n).hom ≫ (F.map (c ⊴ₗ u)).app (d ⊙ₗ n) ≫ (F.obj (c ⊙ₗ m')).map (d ⊴ₗ v))
  (hassoc : ∀ (c c' : C) (d d' : D) (m : M) (n : N),
    δ P (c, d) (c', d') ⊵ₗ (F.obj m).obj n ≫
        (αₗ (P.obj (c, d)) (P.obj (c', d')) ((F.obj m).obj n)).hom ≫
          P.obj (c, d) ⊴ₗ (L c' d' m n).hom ≫ (L c d (c' ⊙ₗ m) (d' ⊙ₗ n)).hom =
      (L (c ⊗ c') (d ⊗ d') m n).hom ≫ (F.map (αₗ c c' m).hom).app ((d ⊗ d') ⊙ₗ n) ≫
        (F.obj (c ⊙ₗ c' ⊙ₗ m)).map (αₗ d d' n).hom)

/-- The comparison of the inclusion of the first factor. -/
theorem inclLeft_δ (c c' : C) :
    δ (Canon.inclLeft C D) c c' = (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) := by
  apply Prod.ext
  · simp
  · exact (Functor.prod'_δ_snd _ _ c c').trans rfl

/-- The comparison of the inclusion of the second factor. -/
theorem inclRight_μ (d d' : D) :
    μ (Canon.inclRight C D) d d' = ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d ⊗ d')) := by
  apply Prod.ext
  · exact (Functor.prod'_μ_fst _ _ d d').trans rfl
  · simp

omit [P.Monoidal] in
include hobj in
/-- The first factor acts naturally in the second argument. -/
@[reassoc]
theorem fstAction_map_snd (c : C) (m : M) {n n' : N} (v : n ⟶ n') :
    P.obj (c, 𝟙_ D) ⊴ₗ (F.obj m).map v ≫ fstAction L c m n' =
      fstAction L c m n ≫ (F.obj (c ⊙ₗ m)).map v := by
  have h := hobj c (𝟙_ D) (𝟙 m) v
  simp at h
  simp [fstAction, reassoc_of% h]

omit [P.Monoidal] in
include hobj in
/-- The first factor acts naturally in the first argument. -/
@[reassoc]
theorem fstAction_map_fst (c : C) {m m' : M} (u : m ⟶ m') (n : N) :
    P.obj (c, 𝟙_ D) ⊴ₗ (F.map u).app n ≫ fstAction L c m' n =
      fstAction L c m n ≫ (F.map (c ⊴ₗ u)).app n := by
  have h := hobj c (𝟙_ D) u (𝟙 n)
  simp at h
  simp [fstAction, reassoc_of% h]

include hmap hobj hassoc in
/-- A pair acts by its two entries in turn. -/
@[reassoc]
theorem pairAction_eq (c : C) (d : D) (m : M) (n : N) :
    (P.map ((ρ_ c).inv ×ₘ (λ_ d).inv) ≫ δ P (c, 𝟙_ D) (𝟙_ C, d)) ⊵ₗ (F.obj m).obj n ≫
        (αₗ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d)) _).hom ≫
          P.obj (c, 𝟙_ D) ⊴ₗ sndAction L d m n ≫ fstAction L c m (d ⊙ₗ n) =
      (L c d m n).hom := by
  have h := hassoc c (𝟙_ C) (𝟙_ D) d m n
  have hr := hobj c (𝟙_ D) (λₗ[C] m).hom (𝟙 (d ⊙ₗ n))
  simp at hr
  simp only [sndAction, fstAction, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% hr, reassoc_of% h]
  rw [reassoc_of% (hmap (ρ_ c).inv (λ_ d).inv m n)]
  simp only [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  have e₁ : (ρ_ c).inv ⊵ₗ m ≫ (αₗ c (𝟙_ C) m).hom ≫ c ⊴ₗ (λₗ[C] m).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.rightUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
  have e₂ : (λ_ d).inv ⊵ₗ n ≫ (αₗ (𝟙_ D) d n).hom ≫ (λₗ[D] (d ⊙ₗ n)).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
  simp [e₁, e₂]

include hmap hobj hassoc in
/-- Acting by the tensor product of two entries is acting by the pair. -/
@[reassoc]
theorem μ_pairAction (c : C) (d : D) (m : M) (n : N) :
    (μ P (c, 𝟙_ D) (𝟙_ C, d) ≫ P.map ((ρ_ c).hom ×ₘ (λ_ d).hom)) ⊵ₗ (F.obj m).obj n ≫
        (L c d m n).hom =
      (αₗ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d)) _).hom ≫
        P.obj (c, 𝟙_ D) ⊴ₗ sndAction L d m n ≫ fstAction L c m (d ⊙ₗ n) := by
  rw [← pairAction_eq L hmap hobj hassoc c d, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  simp [← Functor.map_comp_assoc]

include hmap hobj hassoc in
/-- The first factor acts multiplicatively. -/
@[reassoc]
theorem fstAction_tensor (c c' : C) (m : M) (n : N) :
    (P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (c', 𝟙_ D)) ⊵ₗ (F.obj m).obj n ≫
        (αₗ (P.obj (c, 𝟙_ D)) (P.obj (c', 𝟙_ D)) _).hom ≫
          P.obj (c, 𝟙_ D) ⊴ₗ fstAction L c' m n ≫ fstAction L c (c' ⊙ₗ m) n =
      fstAction L (c ⊗ c') m n ≫ (F.map (αₗ c c' m).hom).app n := by
  have h := hassoc c c' (𝟙_ D) (𝟙_ D) m n
  have hr := hobj c (𝟙_ D) (𝟙 (c' ⊙ₗ m)) (λₗ[D] n).hom
  simp at hr
  simp only [fstAction, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% hr, reassoc_of% h]
  have e : (λ_ (𝟙_ D)).inv ⊵ₗ n ≫ (αₗ (𝟙_ D) (𝟙_ D) n).hom ≫
      (λₗ[D] (𝟙_ D ⊙ₗ n)).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
  rw [reassoc_of% (hmap (𝟙 (c ⊗ c')) (λ_ (𝟙_ D)).inv m n)]
  simp only [NatTrans.naturality_assoc, NatTrans.naturality,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp, reassoc_of% e]

include hmap hobj hassoc in
/-- The second factor acts multiplicatively. -/
@[reassoc]
theorem μ_sndAction (d d' : D) (m : M) (n : N) :
    (μ P (𝟙_ C, d) (𝟙_ C, d') ≫ P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d ⊗ d'))) ⊵ₗ (F.obj m).obj n ≫
        sndAction L (d ⊗ d') m n =
      (αₗ (P.obj (𝟙_ C, d)) (P.obj (𝟙_ C, d')) _).hom ≫
        P.obj (𝟙_ C, d) ⊴ₗ sndAction L d' m n ≫ sndAction L d m (d' ⊙ₗ n) ≫
          (F.obj m).map (αₗ d d' n).inv := by
  have h := hassoc (𝟙_ C) (𝟙_ C) d d' m n
  have hr := hobj (𝟙_ C) d (λₗ[C] m).hom (𝟙 (d' ⊙ₗ n))
  simp at hr
  rw [← cancel_epi ((αₗ (P.obj (𝟙_ C, d)) (P.obj (𝟙_ C, d')) ((F.obj m).obj n)).inv),
    Iso.inv_hom_id_assoc,
    ← cancel_epi ((αₗ (P.obj (𝟙_ C, d)) (P.obj (𝟙_ C, d')) ((F.obj m).obj n)).hom),
    Iso.hom_inv_id_assoc, ← cancel_epi (δ P (𝟙_ C, d) (𝟙_ C, d') ⊵ₗ (F.obj m).obj n)]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ_assoc]
  simp only [sndAction, MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% hr,
    reassoc_of% h]
  rw [reassoc_of% (hmap (λ_ (𝟙_ C)).hom (𝟙 (d ⊗ d')) m n)]
  simp [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      MonoidalLeftAction.leftUnitor_actionHom]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

include hmap hobj hassoc in
/-- If the entries `c'` and `d'` are exchanged by `g`, acting by `e` and then `t`, and the first
factor commutes with `t` up to `w` and `t'`, then moving `c'` across acts by the same maps. -/
theorem middleCore_action {c c' : C} {d' d : D} {m : M} {n : N} {m' : M} {m'' : M}
    (g : P.obj (c', 𝟙_ D) ⟶ P.obj (𝟙_ C, d'))
    (e : c' ⊙ₗ m ⟶ m') (t : (F.obj m').obj (d ⊙ₗ n) ⟶ (F.obj m).obj (d' ⊙ₗ d ⊙ₗ n))
    (w : c ⊙ₗ m' ⟶ m'')
    (t' : (F.obj m'').obj (d ⊙ₗ n) ⟶ (F.obj (c ⊙ₗ m)).obj (d' ⊙ₗ d ⊙ₗ n))
    (hmiddle : g ⊵ₗ (F.obj m).obj (d ⊙ₗ n) ≫ sndAction L d' m (d ⊙ₗ n) =
      fstAction L c' m (d ⊙ₗ n) ≫ (F.map e).app _ ≫ t)
    (hbalance : P.obj (c, 𝟙_ D) ⊴ₗ t ≫ fstAction L c m (d' ⊙ₗ d ⊙ₗ n) =
      fstAction L c m' (d ⊙ₗ n) ≫ (F.map w).app _ ≫ t') :
    ((P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (c', 𝟙_ D)) ▷ P.obj (𝟙_ C, d) ≫
          (α_ (P.obj (c, 𝟙_ D)) (P.obj (c', 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
            P.obj (c, 𝟙_ D) ◁ (g ▷ P.obj (𝟙_ C, d) ≫ μ P (𝟙_ C, d') (𝟙_ C, d) ≫
              P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d' ⊗ d)))) ⊵ₗ (F.obj m).obj n ≫
        (αₗ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d' ⊗ d)) _).hom ≫
          P.obj (c, 𝟙_ D) ⊴ₗ sndAction L (d' ⊗ d) m n ≫ fstAction L c m ((d' ⊗ d) ⊙ₗ n) =
      (αₗ (P.obj (c ⊗ c', 𝟙_ D)) (P.obj (𝟙_ C, d)) _).hom ≫
        P.obj (c ⊗ c', 𝟙_ D) ⊴ₗ sndAction L d m n ≫ fstAction L (c ⊗ c') m (d ⊙ₗ n) ≫
          (F.map ((αₗ c c' m).hom ≫ c ⊴ₗ e ≫ w)).app _ ≫ t' ≫
            (F.obj (c ⊙ₗ m)).map (αₗ d' d n).inv := by
  have hr : ∀ {c₁ c₂ : T} (h : c₁ ⟶ c₂) (a : T) (z : Z),
      (h ▷ a) ⊵ₗ z ≫ (αₗ c₂ a z).hom = (αₗ c₁ a z).hom ≫ h ⊵ₗ (a ⊙ₗ z) := fun h a z => by simp
  have hin : (g ▷ P.obj (𝟙_ C, d) ≫ μ P (𝟙_ C, d') (𝟙_ C, d) ≫
        P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d' ⊗ d))) ⊵ₗ (F.obj m).obj n ≫
          sndAction L (d' ⊗ d) m n =
      (αₗ (P.obj (c', 𝟙_ D)) _ _).hom ≫ P.obj (c', 𝟙_ D) ⊴ₗ sndAction L d m n ≫
        fstAction L c' m (d ⊙ₗ n) ≫ (F.map e).app _ ≫ t ≫
          (F.obj m).map (αₗ d' d n).inv := by
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      μ_sndAction L hmap hobj hassoc, reassoc_of% hr,
      ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% hmiddle]
  have hn := fstAction_map_snd L hobj c m (αₗ d' d n).inv
  have he := fstAction_map_fst L hobj c e (d ⊙ₗ n)
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.comp_actionHomLeft (α_ _ _ _).hom, Category.assoc,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, hin]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [hn, reassoc_of% hbalance, reassoc_of% he, MonoidalLeftAction.associator_actionHom_assoc,
    reassoc_of% hr]
  congr 1
  have ht : (αₗ (P.obj (c, 𝟙_ D)) (P.obj (c', 𝟙_ D)) (P.obj (𝟙_ C, d) ⊙ₗ (F.obj m).obj n)).hom ≫
      P.obj (c, 𝟙_ D) ⊴ₗ P.obj (c', 𝟙_ D) ⊴ₗ sndAction L d m n =
        (P.obj (c, 𝟙_ D) ⊗ P.obj (c', 𝟙_ D)) ⊴ₗ sndAction L d m n ≫ (αₗ _ _ _).hom := by simp
  rw [reassoc_of% ht, ← MonoidalLeftAction.action_exchange_assoc]
  congr 1
  rw [fstAction_tensor_assoc L hmap hobj hassoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

variable {B : Type u₇} [Category.{v₇} B] {Φ : B ⥤ C} {Ψ : B ⥤ D}
  (θ : Φ ⋙ Canon.inclLeft C D ⋙ P ≅ Ψ ⋙ Canon.inclRight C D ⋙ P)

include hmap hobj hassoc in
/-- If the image of `b` through the middle isomorphism acts by `e` and then `t`, and the first
factor commutes with `t` up to `w` and `t'`, then moving `b` across acts by the same maps. -/
theorem middleBalance_action (c : C) (b : B) (d : D) (m : M) (n : N) {m' : M} {m'' : M}
    (e : Φ.obj b ⊙ₗ m ⟶ m') (t : (F.obj m').obj (d ⊙ₗ n) ⟶ (F.obj m).obj (Ψ.obj b ⊙ₗ d ⊙ₗ n))
    (w : c ⊙ₗ m' ⟶ m'')
    (t' : (F.obj m'').obj (d ⊙ₗ n) ⟶ (F.obj (c ⊙ₗ m)).obj (Ψ.obj b ⊙ₗ d ⊙ₗ n))
    (hmiddle : θ.hom.app b ⊵ₗ (F.obj m).obj (d ⊙ₗ n) ≫ sndAction L (Ψ.obj b) m (d ⊙ₗ n) =
      fstAction L (Φ.obj b) m (d ⊙ₗ n) ≫ (F.map e).app _ ≫ t)
    (hbalance : P.obj (c, 𝟙_ D) ⊴ₗ t ≫ fstAction L c m (Ψ.obj b ⊙ₗ d ⊙ₗ n) =
      fstAction L c m' (d ⊙ₗ n) ≫ (F.map w).app _ ≫ t') :
    (Canon.middleBalance θ c b d).hom ⊵ₗ (F.obj m).obj n ≫ (L c (Ψ.obj b ⊗ d) m n).hom =
      (L (c ⊗ Φ.obj b) d m n).hom ≫
        (F.map ((αₗ c (Φ.obj b) m).hom ≫ c ⊴ₗ e ≫ w)).app _ ≫ t' ≫
          (F.obj (c ⊙ₗ m)).map (αₗ (Ψ.obj b) d n).inv := by
  have hb : (Canon.middleBalance θ c b d).hom =
      (P.map ((ρ_ (c ⊗ Φ.obj b)).inv ×ₘ (λ_ d).inv) ≫
          δ P (c ⊗ Φ.obj b, 𝟙_ D) (𝟙_ C, d)) ≫
        ((P.map (𝟙 (c ⊗ Φ.obj b) ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (Φ.obj b, 𝟙_ D)) ▷
              P.obj (𝟙_ C, d) ≫
            (α_ (P.obj (c, 𝟙_ D)) (P.obj (Φ.obj b, 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
              P.obj (c, 𝟙_ D) ◁ (θ.hom.app b ▷ P.obj (𝟙_ C, d) ≫
                μ P (𝟙_ C, Ψ.obj b) (𝟙_ C, d) ≫
                  P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (Ψ.obj b ⊗ d)))) ≫
          μ P (c, 𝟙_ D) (𝟙_ C, Ψ.obj b ⊗ d) ≫
            P.map ((ρ_ c).hom ×ₘ (λ_ (Ψ.obj b ⊗ d)).hom) := by
    rw [← inclLeft_δ, ← inclRight_μ]
    rfl
  rw [hb, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.comp_actionHomLeft _ (_ ≫ _), Category.assoc,
    μ_pairAction L hmap hobj hassoc,
    ← pairAction_eq_assoc L hmap hobj hassoc (c ⊗ Φ.obj b) d]
  congr 1
  exact middleCore_action L hmap hobj hassoc (θ.hom.app b) e t w t' hmiddle hbalance

end Left

section Right

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {M : Type u₄} [Category.{v₄} M] [MonoidalRightAction C M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalRightAction D N]
  {Z : Type u₆} [Category.{v₆} Z] [MonoidalRightAction T Z]
  {P : C × D ⥤ T} [P.Monoidal] {F : M ⥤ N ⥤ Z}
  (R : ∀ (m : M) (n : N) (c : C) (d : D),
    (F.obj m).obj n ⊙ᵣ P.obj (c, d) ≅ (F.obj (m ⊙ᵣ c)).obj (n ⊙ᵣ d))

/-- The first factor acting from the right on a value of the bifunctor. -/
def fstRightAction (m : M) (n : N) (c : C) :
    (F.obj m).obj n ⊙ᵣ P.obj (c, 𝟙_ D) ⟶ (F.obj (m ⊙ᵣ c)).obj n :=
  (R m n c (𝟙_ D)).hom ≫ (F.obj (m ⊙ᵣ c)).map (ρᵣ n).hom

/-- The second factor acting from the right on a value of the bifunctor. -/
def sndRightAction (m : M) (n : N) (d : D) :
    (F.obj m).obj n ⊙ᵣ P.obj (𝟙_ C, d) ⟶ (F.obj m).obj (n ⊙ᵣ d) :=
  (R m n (𝟙_ C) d).hom ≫ (F.map (ρᵣ m).hom).app (n ⊙ᵣ d)

variable
  (hmap : ∀ (m : M) (n : N) {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d'),
    (F.obj m).obj n ⊴ᵣ P.map (f ×ₘ g) ≫ (R m n c' d').hom =
      (R m n c d).hom ≫ (F.map (m ⊴ᵣ f)).app (n ⊙ᵣ d) ≫ (F.obj (m ⊙ᵣ c')).map (n ⊴ᵣ g))
  (hobj : ∀ {m m' : M} (u : m ⟶ m') {n n' : N} (v : n ⟶ n') (c : C) (d : D),
    ((F.map u).app n ≫ (F.obj m').map v) ⊵ᵣ P.obj (c, d) ≫ (R m' n' c d).hom =
      (R m n c d).hom ≫ (F.map (u ⊵ᵣ c)).app (n ⊙ᵣ d) ≫ (F.obj (m' ⊙ᵣ c)).map (v ⊵ᵣ d))
  (hassoc : ∀ (m : M) (n : N) (c c' : C) (d d' : D),
    (F.obj m).obj n ⊴ᵣ δ P (c, d) (c', d') ≫
        (αᵣ ((F.obj m).obj n) (P.obj (c, d)) (P.obj (c', d'))).hom ≫
          (R m n c d).hom ⊵ᵣ P.obj (c', d') ≫ (R (m ⊙ᵣ c) (n ⊙ᵣ d) c' d').hom =
      (R m n (c ⊗ c') (d ⊗ d')).hom ≫ (F.map (αᵣ m c c').hom).app (n ⊙ᵣ (d ⊗ d')) ≫
        (F.obj ((m ⊙ᵣ c) ⊙ᵣ c')).map (αᵣ n d d').hom)

omit [P.Monoidal] in
include hobj in
/-- The second factor acts from the right naturally in the first argument. -/
@[reassoc]
theorem sndRightAction_map_fst {m m' : M} (u : m ⟶ m') (n : N) (d : D) :
    (F.map u).app n ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R m' n d =
      sndRightAction R m n d ≫ (F.map u).app (n ⊙ᵣ d) := by
  have h := hobj u (𝟙 n) (𝟙_ C) d
  simp at h
  simp [sndRightAction, reassoc_of% h]

omit [P.Monoidal] in
include hobj in
/-- The second factor acts from the right naturally in the second argument. -/
@[reassoc]
theorem sndRightAction_map_snd (m : M) {n n' : N} (v : n ⟶ n') (d : D) :
    (F.obj m).map v ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R m n' d =
      sndRightAction R m n d ≫ (F.obj m).map (v ⊵ᵣ d) := by
  have h := hobj (𝟙 m) v (𝟙_ C) d
  simp at h
  simp [sndRightAction, reassoc_of% h]

include hmap hobj hassoc in
/-- A pair acts from the right by its two entries in turn. -/
@[reassoc]
theorem pairRightAction_eq (m : M) (n : N) (c : C) (d : D) :
    (F.obj m).obj n ⊴ᵣ (P.map ((ρ_ c).inv ×ₘ (λ_ d).inv) ≫ δ P (c, 𝟙_ D) (𝟙_ C, d)) ≫
        (αᵣ _ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
          fstRightAction R m n c ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R (m ⊙ᵣ c) n d =
      (R m n c d).hom := by
  have h := hassoc m n c (𝟙_ C) (𝟙_ D) d
  have hr := hobj (𝟙 (m ⊙ᵣ c)) (ρᵣ[D] n).hom (𝟙_ C) d
  simp at hr
  simp only [sndRightAction, fstRightAction, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% hr, reassoc_of% h]
  rw [reassoc_of% (hmap m n (ρ_ c).inv (λ_ d).inv)]
  simp only [NatTrans.naturality_assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp]
  have e₁ : m ⊴ᵣ (ρ_ c).inv ≫ (αᵣ m c (𝟙_ C)).hom ≫ (ρᵣ[C] (m ⊙ᵣ c)).hom = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id]
  have e₂ : n ⊴ᵣ (λ_ d).inv ≫ (αᵣ n (𝟙_ D) d).hom ≫ (ρᵣ[D] n).hom ⊵ᵣ d = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHom_leftUnitor, ← MonoidalRightAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id]
  simp [e₁, e₂]

include hmap hobj hassoc in
/-- Acting from the right by the tensor product of two entries is acting by the pair. -/
@[reassoc]
theorem μ_pairRightAction (m : M) (n : N) (c : C) (d : D) :
    (F.obj m).obj n ⊴ᵣ (μ P (c, 𝟙_ D) (𝟙_ C, d) ≫ P.map ((ρ_ c).hom ×ₘ (λ_ d).hom)) ≫
        (R m n c d).hom =
      (αᵣ _ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
        fstRightAction R m n c ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R (m ⊙ᵣ c) n d := by
  rw [← pairRightAction_eq R hmap hobj hassoc m n c d,
    ← MonoidalRightAction.actionHomRight_comp_assoc]
  simp [← Functor.map_comp_assoc]

include hmap hobj hassoc in
/-- The first factor acts from the right multiplicatively. -/
@[reassoc]
theorem fstRightAction_tensor (m : M) (n : N) (c c' : C) :
    (F.obj m).obj n ⊴ᵣ (P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (c', 𝟙_ D)) ≫
        (αᵣ _ (P.obj (c, 𝟙_ D)) (P.obj (c', 𝟙_ D))).hom ≫
          fstRightAction R m n c ⊵ᵣ P.obj (c', 𝟙_ D) ≫ fstRightAction R (m ⊙ᵣ c) n c' =
      fstRightAction R m n (c ⊗ c') ≫ (F.map (αᵣ m c c').hom).app n := by
  have h := hassoc m n c c' (𝟙_ D) (𝟙_ D)
  have hr := hobj (𝟙 (m ⊙ᵣ c)) (ρᵣ[D] n).hom c' (𝟙_ D)
  simp at hr
  simp only [fstRightAction, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% hr, reassoc_of% h]
  have e : n ⊴ᵣ (λ_ (𝟙_ D)).inv ≫ (αᵣ n (𝟙_ D) (𝟙_ D)).hom ≫
      (ρᵣ[D] (n ⊙ᵣ 𝟙_ D)).hom = 𝟙 _ := by
    rw [unitors_inv_equal, ← MonoidalRightAction.actionHom_rightUnitor,
      ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id]
  rw [reassoc_of% (hmap m n (𝟙 (c ⊗ c')) (λ_ (𝟙_ D)).inv)]
  simp only [NatTrans.naturality_assoc, NatTrans.naturality,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, MonoidalRightAction.actionHomRight_id,
    Category.id_comp, reassoc_of% e]

include hmap hobj hassoc in
/-- The second factor acts from the right multiplicatively. -/
@[reassoc]
theorem μ_sndRightAction (m : M) (n : N) (d d' : D) :
    (F.obj m).obj n ⊴ᵣ (μ P (𝟙_ C, d) (𝟙_ C, d') ≫
          P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d ⊗ d'))) ≫ sndRightAction R m n (d ⊗ d') =
      (αᵣ _ (P.obj (𝟙_ C, d)) (P.obj (𝟙_ C, d'))).hom ≫
        sndRightAction R m n d ⊵ᵣ P.obj (𝟙_ C, d') ≫ sndRightAction R m (n ⊙ᵣ d) d' ≫
          (F.obj m).map (αᵣ n d d').inv := by
  have h := hassoc m n (𝟙_ C) (𝟙_ C) d d'
  have hr := hobj (ρᵣ[C] m).hom (𝟙 (n ⊙ᵣ d)) (𝟙_ C) d'
  simp at hr
  rw [← cancel_epi ((F.obj m).obj n ⊴ᵣ δ P (𝟙_ C, d) (𝟙_ C, d')),
    ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.δ_μ_assoc]
  simp only [sndRightAction, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    reassoc_of% hr, reassoc_of% h]
  rw [reassoc_of% (hmap m n (λ_ (𝟙_ C)).hom (𝟙 (d ⊗ d')))]
  simp [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    MonoidalRightAction.actionHom_leftUnitor]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

include hmap hobj hassoc in
/-- If the entries `c'` and `d'` are exchanged by `g`, acting from the right by `t` and then `e`,
and the second factor commutes with `t` up to `t'` and `w`, then moving `c'` across acts by the
same maps. -/
theorem middleCore_rightAction {m : M} {n : N} {c c' : C} {d' d : D} {n' : N} {n'' : N}
    (g : P.obj (c', 𝟙_ D) ⟶ P.obj (𝟙_ C, d'))
    (t : (F.obj ((m ⊙ᵣ c) ⊙ᵣ c')).obj n ⟶ (F.obj (m ⊙ᵣ c)).obj n') (e : n' ⟶ n ⊙ᵣ d')
    (t' : (F.obj ((m ⊙ᵣ c) ⊙ᵣ c')).obj (n ⊙ᵣ d) ⟶ (F.obj (m ⊙ᵣ c)).obj n'')
    (w : n'' ⟶ n' ⊙ᵣ d)
    (hmiddle : (F.obj (m ⊙ᵣ c)).obj n ⊴ᵣ g ≫ sndRightAction R (m ⊙ᵣ c) n d' =
      fstRightAction R (m ⊙ᵣ c) n c' ≫ t ≫ (F.obj (m ⊙ᵣ c)).map e)
    (hbalance : t ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R (m ⊙ᵣ c) n' d =
      sndRightAction R ((m ⊙ᵣ c) ⊙ᵣ c') n d ≫ t' ≫ (F.obj (m ⊙ᵣ c)).map w) :
    (F.obj m).obj n ⊴ᵣ
        ((P.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (c', 𝟙_ D)) ▷ P.obj (𝟙_ C, d) ≫
          (α_ (P.obj (c, 𝟙_ D)) (P.obj (c', 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
            P.obj (c, 𝟙_ D) ◁ (g ▷ P.obj (𝟙_ C, d) ≫ μ P (𝟙_ C, d') (𝟙_ C, d) ≫
              P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d' ⊗ d)))) ≫
      (αᵣ _ (P.obj (c, 𝟙_ D)) (P.obj (𝟙_ C, d' ⊗ d))).hom ≫
        fstRightAction R m n c ⊵ᵣ P.obj (𝟙_ C, d' ⊗ d) ≫
          sndRightAction R (m ⊙ᵣ c) n (d' ⊗ d) =
    (αᵣ _ (P.obj (c ⊗ c', 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
      fstRightAction R m n (c ⊗ c') ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R (m ⊙ᵣ c ⊗ c') n d ≫
        (F.map (αᵣ m c c').hom).app (n ⊙ᵣ d) ≫ t' ≫
          (F.obj (m ⊙ᵣ c)).map (w ≫ e ⊵ᵣ d ≫ (αᵣ n d' d).inv) := by
  have hr : ∀ (z : Z) {c₁ c₂ : T} (h : c₁ ⟶ c₂) (a : T),
      z ⊴ᵣ (h ▷ a) ≫ (αᵣ z c₂ a).hom = (αᵣ z c₁ a).hom ≫ (z ⊴ᵣ h) ⊵ᵣ a := fun z h a => by simp
  have hin : (F.obj (m ⊙ᵣ c)).obj n ⊴ᵣ (g ▷ P.obj (𝟙_ C, d) ≫ μ P (𝟙_ C, d') (𝟙_ C, d) ≫
        P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (d' ⊗ d))) ≫ sndRightAction R (m ⊙ᵣ c) n (d' ⊗ d) =
      (αᵣ _ _ _).hom ≫ fstRightAction R (m ⊙ᵣ c) n c' ⊵ᵣ P.obj (𝟙_ C, d) ≫
        sndRightAction R ((m ⊙ᵣ c) ⊙ᵣ c') n d ≫ t' ≫
          (F.obj (m ⊙ᵣ c)).map (w ≫ e ⊵ᵣ d ≫ (αᵣ n d' d).inv) := by
    rw [MonoidalRightAction.actionHomRight_comp, Category.assoc,
      μ_sndRightAction R hmap hobj hassoc, reassoc_of% hr,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, hmiddle]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      sndRightAction_map_snd_assoc R hobj, reassoc_of% hbalance, Functor.map_comp]
  have ht := MonoidalRightAction.actionHomLeft_tensor (fstRightAction R m n c)
    (P.obj (c', 𝟙_ D)) (P.obj (𝟙_ C, d))
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc,
    MonoidalRightAction.actionHomRight_comp _ (α_ _ _ _).hom, Category.assoc,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalRightAction.action_exchange_assoc, hin,
    reassoc_of% ht, Iso.inv_hom_id_assoc, MonoidalRightAction.actionHom_associator_assoc,
        reassoc_of% hr]
  congr 1
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc]
  rw [fstRightAction_tensor R hmap hobj hassoc]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    sndRightAction_map_fst_assoc R hobj]

variable {B : Type u₇} [Category.{v₇} B] {Φ : B ⥤ C} {Ψ : B ⥤ D}
  (θ : Φ ⋙ Canon.inclLeft C D ⋙ P ≅ Ψ ⋙ Canon.inclRight C D ⋙ P)

include hmap hobj hassoc in
/-- If the image of `b` through the middle isomorphism acts from the right by `t` and then `e`,
and the second factor commutes with `t` up to `t'` and `w`, then moving `b` across acts by the
same maps. -/
theorem middleBalance_rightAction (m : M) (n : N) (c : C) (b : B) (d : D) {n' : N} {n'' : N}
    (t : (F.obj ((m ⊙ᵣ c) ⊙ᵣ Φ.obj b)).obj n ⟶ (F.obj (m ⊙ᵣ c)).obj n')
    (e : n' ⟶ n ⊙ᵣ Ψ.obj b)
    (t' : (F.obj ((m ⊙ᵣ c) ⊙ᵣ Φ.obj b)).obj (n ⊙ᵣ d) ⟶ (F.obj (m ⊙ᵣ c)).obj n'')
    (w : n'' ⟶ n' ⊙ᵣ d)
    (hmiddle : (F.obj (m ⊙ᵣ c)).obj n ⊴ᵣ θ.hom.app b ≫ sndRightAction R (m ⊙ᵣ c) n (Ψ.obj b) =
      fstRightAction R (m ⊙ᵣ c) n (Φ.obj b) ≫ t ≫ (F.obj (m ⊙ᵣ c)).map e)
    (hbalance : t ⊵ᵣ P.obj (𝟙_ C, d) ≫ sndRightAction R (m ⊙ᵣ c) n' d =
      sndRightAction R ((m ⊙ᵣ c) ⊙ᵣ Φ.obj b) n d ≫ t' ≫ (F.obj (m ⊙ᵣ c)).map w) :
    (F.obj m).obj n ⊴ᵣ (Canon.middleBalance θ c b d).hom ≫ (R m n c (Ψ.obj b ⊗ d)).hom =
      (R m n (c ⊗ Φ.obj b) d).hom ≫ (F.map (αᵣ m c (Φ.obj b)).hom).app _ ≫ t' ≫
        (F.obj (m ⊙ᵣ c)).map (w ≫ e ⊵ᵣ d ≫ (αᵣ n (Ψ.obj b) d).inv) := by
  have hb : (Canon.middleBalance θ c b d).hom =
      (P.map ((ρ_ (c ⊗ Φ.obj b)).inv ×ₘ (λ_ d).inv) ≫
          δ P (c ⊗ Φ.obj b, 𝟙_ D) (𝟙_ C, d)) ≫
        ((P.map (𝟙 (c ⊗ Φ.obj b) ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (c, 𝟙_ D) (Φ.obj b, 𝟙_ D)) ▷
              P.obj (𝟙_ C, d) ≫
            (α_ (P.obj (c, 𝟙_ D)) (P.obj (Φ.obj b, 𝟙_ D)) (P.obj (𝟙_ C, d))).hom ≫
              P.obj (c, 𝟙_ D) ◁ (θ.hom.app b ▷ P.obj (𝟙_ C, d) ≫
                μ P (𝟙_ C, Ψ.obj b) (𝟙_ C, d) ≫
                  P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (Ψ.obj b ⊗ d)))) ≫
          μ P (c, 𝟙_ D) (𝟙_ C, Ψ.obj b ⊗ d) ≫
            P.map ((ρ_ c).hom ×ₘ (λ_ (Ψ.obj b ⊗ d)).hom) := by
    rw [← inclLeft_δ, ← inclRight_μ]
    rfl
  rw [hb, MonoidalRightAction.actionHomRight_comp, Category.assoc,
    MonoidalRightAction.actionHomRight_comp _ (_ ≫ _), Category.assoc,
    μ_pairRightAction R hmap hobj hassoc,
    ← pairRightAction_eq_assoc R hmap hobj hassoc m n (c ⊗ Φ.obj b) d]
  congr 1
  exact middleCore_rightAction R hmap hobj hassoc (θ.hom.app b) t e t' w hmiddle hbalance

end Right

end BraidedDualizability.Componentwise
