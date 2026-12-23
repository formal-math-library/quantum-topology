import Canon.HigherCat.FunctorCategory
import Canon.Lemmas.HigherCat.OrderExponential
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for functor (∞,n)-categories

* The setting: an (∞,n)-category is a complete n-fold Segal space, products are levelwise,
  isomorphisms are levelwise weak homotopy equivalences while the inclusion of an object of
  the nerve of `{0 < 1}` is not one, and the homotopy category keeps the two objects of that
  nerve apart.
* The universal property as a bijection: currying, its value on strict functors and on the
  identity, and its naturality in the (∞,n)-category `E`.
* A functor (∞,n)-category is unique: two of them are isomorphic in the homotopy category, by
  an isomorphism that carries one evaluation to the other; and every (∞,n)-category isomorphic
  to one of them is one.
* Examples: `Fun(∗, D)` is `D` with the projection as evaluation, `Fun(C, ∗)` is the point, and
  for two partially ordered sets `P` and `R` the nerve of the partially ordered set of monotone
  maps from `P` to `R`, with the evaluation, is `Fun(N(P), N(R))`.
* Values: the objects of `Fun(N(P), N(R))`, up to equivalence, are the monotone maps; there are
  three of them for `P = R = {0 < 1}`, and two objects in `Fun(∗, N{0 < 1})`.  So the nerve of
  `{0 < 1}` is not `Fun(N{0 < 1}, N{0 < 1})`, and the evaluation of `Fun(∗, N(R))` is not a
  constant functor when `R` has two elements.
-/

namespace HigherCat

namespace FunctorCategorySanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite InftyNCat

variable {n : ℕ} {C D : InftyNCat.{u} n}

/-! ### The (∞,n)-categories and their homotopy category -/

/-- An (∞,n)-category is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_obj (E : InftyNCat.{u} n) : IsCompleteNFoldSegal E.obj :=
  E.property

/-- The product of two (∞,n)-categories is the levelwise product of spaces. -/
theorem prodRight_obj_obj (C E : InftyNCat.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (C.prodRight.obj E).obj.obj k = (E.obj.obj k ⊗ C.obj.obj k) :=
  rfl

/-- An isomorphism of (∞,n)-categories is a levelwise weak homotopy equivalence. -/
theorem levelwiseWeakEquivalences_of_isIso {E E' : InftyNCat.{u} n} (f : E ⟶ E') [IsIso f] :
    levelwiseWeakEquivalences n f := fun k => by
  have : IsIso f.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map f))
  exact isWeakEquivalence_of_isIso (f.hom.app (op k))

/-- The inclusion of the object `0` into the nerve of `{0 < 1}` is not a levelwise weak
homotopy equivalence: the nerve has two objects. -/
theorem not_levelwiseWeakEquivalences_pointOrder :
    ¬ levelwiseWeakEquivalences 1 (pointOrder (0 : Fin 2)) := by
  intro h
  have hc : Nat.card (SSet.π₀ ((point.{0} 1).obj.obj (op (zeroIndex 1)))) = 2 :=
    (Nat.card_congr ((Equiv.ofBijective _ (h (zeroIndex 1)).bijective_mapπ₀).trans
      (orderCatπ₀Equiv (Fin 2)))).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 hc
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective y
  exact hxy (congrArg _ (SSet.stdSimplex.obj₀Equiv.injective
    (Subsingleton.elim (α := Fin 1) _ _)))

/-- A levelwise weak homotopy equivalence becomes an isomorphism in the homotopy category. -/
theorem isIso_Q_map {E E' : InftyNCat.{u} n} (f : E ⟶ E')
    (hf : levelwiseWeakEquivalences n f) : IsIso ((levelwiseWeakEquivalences.{u} n).Q.map f) :=
  (levelwiseWeakEquivalences.{u} n).Q_inverts f hf

/-- The homotopy category does not identify all functors: the functors from the point to the
nerve of `{0 < 1}` that pick `0` and `1` have different classes. -/
theorem Q_map_pointOrder_zero_ne_one :
    (levelwiseWeakEquivalences.{0} 1).Q.map (pointOrder (0 : Fin 2)) ≠
      (levelwiseWeakEquivalences.{0} 1).Q.map (pointOrder (1 : Fin 2)) := fun h =>
  absurd (injective_Q_map_pointOrder h) (by decide)

/-- Every class of functors to the nerve of a partially ordered set is the class of exactly
one strict functor. -/
theorem bijective_Q_map_orderCat (E : InftyNCat.{u} 1) (R : Type u) [PartialOrder R] :
    Function.Bijective fun f : E ⟶ orderCat R => (levelwiseWeakEquivalences.{u} 1).Q.map f :=
  bijective_Q_map E (orderCat R)

/-- The product with `C` on the homotopy category sends the class of `E` to the class of
`E × C`, and the class of a strict functor `f` to the class of `f × 𝟙 C`. -/
theorem hoProdRight_obj_map_Q (C : InftyNCat.{u} n) {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    C.hoProdRight.obj ((levelwiseWeakEquivalences.{u} n).Q.obj E) =
        (levelwiseWeakEquivalences.{u} n).Q.obj (C.prodRight.obj E) ∧
      C.hoProdRight.map ((levelwiseWeakEquivalences.{u} n).Q.map f) =
        (levelwiseWeakEquivalences.{u} n).Q.map (C.prodRight.map f) :=
  ⟨rfl, rfl⟩

/-! ### The universal property as a bijection -/

/-- Currying: the classes of functors `E × C ⟶ D` correspond to the classes of functors
`E ⟶ Fun(C, D)`. -/
noncomputable def curry (F : FunctorCategory C D) (E : InftyNCat.{u} n) :
    ((levelwiseWeakEquivalences.{u} n).Q.obj (C.prodRight.obj E) ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj D) ≃
      ((levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj F.obj) :=
  (Equiv.ofBijective _ (F.bijective E)).symm

/-- Uncurrying a class of functors `G` is composing `G × 𝟙 C` with the evaluation. -/
theorem curry_symm_apply (F : FunctorCategory C D) (E : InftyNCat.{u} n)
    (G : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj F.obj) :
    (curry F E).symm G = C.hoProdRight.map G ≫ F.ev :=
  rfl

/-- Uncurrying the class of a strict functor `g : E ⟶ Fun(C, D)` gives the class of
`g × 𝟙 C` followed by the evaluation. -/
theorem curry_symm_Q_map (F : FunctorCategory C D) {E : InftyNCat.{u} n} (g : E ⟶ F.obj) :
    (curry F E).symm ((levelwiseWeakEquivalences.{u} n).Q.map g) =
      (levelwiseWeakEquivalences.{u} n).Q.map (C.prodRight.map g) ≫ F.ev :=
  rfl

/-- The identity functor of `Fun(C, D)` uncurries to the evaluation. -/
theorem curry_symm_id (F : FunctorCategory C D) :
    (curry F F.obj).symm (𝟙 _) = F.ev := by
  change hoProdRightMap C (𝟙 _) ≫ F.ev = F.ev
  rw [hoProdRightMap_id, Category.id_comp]

/-- Uncurrying is natural in `E`, along every class of functors `E' ⟶ E`. -/
theorem curry_symm_comp (F : FunctorCategory C D) {E E' : InftyNCat.{u} n}
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj E' ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E)
    (G : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj F.obj) :
    (curry F E').symm (φ ≫ G) = C.hoProdRight.map φ ≫ (curry F E).symm G := by
  change hoProdRightMap C (φ ≫ G) ≫ F.ev = hoProdRightMap C φ ≫ hoProdRightMap C G ≫ F.ev
  rw [hoProdRightMap_comp, Category.assoc]

/-! ### Uniqueness -/

/-- Two functor (∞,n)-categories `Fun(C, D)` are isomorphic in the homotopy category, by an
isomorphism that carries the evaluation of the second to the evaluation of the first. -/
theorem exists_iso_comp_ev (F F' : FunctorCategory C D) :
    ∃ e : (levelwiseWeakEquivalences.{u} n).Q.obj F.obj ≅
        (levelwiseWeakEquivalences.{u} n).Q.obj F'.obj,
      C.hoProdRight.map e.hom ≫ F'.ev = F.ev := by
  obtain ⟨a, ha⟩ := (F'.bijective F.obj).2 F.ev
  obtain ⟨b, hb⟩ := (F.bijective F'.obj).2 F'.ev
  have ha' : hoProdRightMap C a ≫ F'.ev = F.ev := ha
  have hb' : hoProdRightMap C b ≫ F.ev = F'.ev := hb
  refine ⟨⟨a, b, (F.bijective F.obj).1 ?_, (F'.bijective F'.obj).1 ?_⟩, ha⟩
  · change hoProdRightMap C (a ≫ b) ≫ F.ev = hoProdRightMap C (𝟙 _) ≫ F.ev
    rw [hoProdRightMap_comp, Category.assoc, hb', ha', hoProdRightMap_id, Category.id_comp]
  · change hoProdRightMap C (b ≫ a) ≫ F'.ev = hoProdRightMap C (𝟙 _) ≫ F'.ev
    rw [hoProdRightMap_comp, Category.assoc, ha', hb', hoProdRightMap_id, Category.id_comp]

/-- Two functor (∞,n)-categories `Fun(C, D)` are isomorphic in the homotopy category. -/
theorem nonempty_iso (F F' : FunctorCategory C D) :
    Nonempty ((levelwiseWeakEquivalences.{u} n).Q.obj F.obj ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj F'.obj) :=
  let ⟨e, _⟩ := exists_iso_comp_ev F F'
  ⟨e⟩

/-- Two functor (∞,n)-categories `Fun(C, D)` have the same connected components in every
level; in the level `(0, …, 0)` these are the objects up to equivalence. -/
theorem nonempty_equiv_π₀_obj (F F' : FunctorCategory C D) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty (SSet.π₀ (F.obj.obj.obj k) ≃ SSet.π₀ (F'.obj.obj.obj k)) :=
  let ⟨e⟩ := nonempty_iso F F'
  nonempty_equiv_π₀_of_iso e k

/-- An (∞,n)-category that is isomorphic in the homotopy category to a functor (∞,n)-category
`Fun(C, D)` is one, with the evaluation carried along the isomorphism. -/
noncomputable def ofIso (F : FunctorCategory C D) (X : InftyNCat.{u} n)
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj F.obj ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj X) : FunctorCategory C D where
  obj := X
  ev := hoProdRightMap C e.inv ≫ F.ev
  bijective E := by
    refine ⟨fun G G' hG => ?_, fun H => ?_⟩
    · have hG' : hoProdRightMap C (G ≫ e.inv) ≫ F.ev = hoProdRightMap C (G' ≫ e.inv) ≫ F.ev := by
        rw [hoProdRightMap_comp, hoProdRightMap_comp, Category.assoc, Category.assoc]
        exact hG
      exact (cancel_mono e.inv).1 ((F.bijective E).1 hG')
    · obtain ⟨G, hG⟩ := (F.bijective E).2 H
      have hG' : hoProdRightMap C G ≫ F.ev = H := hG
      refine ⟨G ≫ e.hom, ?_⟩
      change hoProdRightMap C (G ≫ e.hom) ≫ hoProdRightMap C e.inv ≫ F.ev = H
      rw [← Category.assoc, ← hoProdRightMap_comp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, hG']

/-- The (∞,n)-category of the functor (∞,n)-category carried along an isomorphism is the
given one. -/
theorem ofIso_obj (F : FunctorCategory C D) (X : InftyNCat.{u} n)
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj F.obj ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj X) : (ofIso F X e).obj = X :=
  rfl

/-! ### Examples -/

/-- `Fun(∗, D)` is `D`: the (∞,n)-category `D`, with the projection `D × ∗ ⟶ D` as evaluation,
is a functor (∞,n)-category from the point to `D`. -/
noncomputable def unitLeft (D : InftyNCat.{u} n) : FunctorCategory (point n) D where
  obj := D
  ev := (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso D).hom
  bijective E := by
    have h : ∀ G : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj D,
        hoProdRightMap (point n) G ≫ (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso D).hom =
          (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).hom ≫ G :=
      hoProdRightMap_point_comp
    refine ⟨fun G G' hG => ?_, fun H =>
      ⟨(levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).inv ≫ H, ?_⟩⟩
    · have hG' : (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).hom ≫ G =
          (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).hom ≫ G' := by
        rw [← h, ← h]
        exact hG
      exact (cancel_epi _).1 hG'
    · exact (h ((levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).inv ≫ H)).trans
        (Iso.hom_inv_id_assoc ((levelwiseWeakEquivalences.{u} n).Q.mapIso (prodPointIso E)) H)

/-- The functor (∞,n)-category `Fun(∗, D)` given by `D` has `D` as its (∞,n)-category and the
class of the projection `D × ∗ ⟶ D` as its evaluation. -/
theorem unitLeft_obj_ev (D : InftyNCat.{u} n) :
    (unitLeft D).obj = D ∧
      (unitLeft D).ev = (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso D).hom :=
  ⟨rfl, rfl⟩

/-- `Fun(C, ∗)` is the point: the point, with the functor `∗ × C ⟶ ∗` as evaluation, is a
functor (∞,n)-category from `C` to the point. -/
noncomputable def ofPoint (C : InftyNCat.{u} n) : FunctorCategory C (point n) where
  obj := point n
  ev := (levelwiseWeakEquivalences.{u} n).Q.map (InftyNCat.toPoint (C.prodRight.obj (point n)))
  bijective E := ⟨fun G G' _ => eq_of_hom_point G G',
    fun _ => ⟨(levelwiseWeakEquivalences.{u} n).Q.map (InftyNCat.toPoint E),
      eq_of_hom_point _ _⟩⟩

/-- The exponential law for partially ordered sets: the nerve of the partially ordered set of
monotone maps from `P` to `R`, with the evaluation `N(P →o R) × N(P) ⟶ N(R)`, is a functor
(∞,1)-category `Fun(N(P), N(R))`. -/
noncomputable def ofOrder (P R : Type u) [PartialOrder P] [PartialOrder R] :
    FunctorCategory (orderCat P) (orderCat R) where
  obj := orderCat (P →o R)
  ev := (levelwiseWeakEquivalences.{u} 1).Q.map (orderEvalCat P R)
  bijective := bijective_hoProdRight_map_comp_orderEval P R

/-- The functor (∞,1)-category `Fun(N(P), N(R))` given by the monotone maps has the nerve of
`P →o R` as its (∞,1)-category and the class of the evaluation of monotone maps as its
evaluation. -/
theorem ofOrder_obj_ev (P R : Type u) [PartialOrder P] [PartialOrder R] :
    (ofOrder P R).obj = orderCat (P →o R) ∧
      (ofOrder P R).ev = (levelwiseWeakEquivalences.{u} 1).Q.map (orderEvalCat P R) :=
  ⟨rfl, rfl⟩

/-! ### Values -/

/-- The objects of a functor (∞,1)-category `Fun(N(P), N(R))`, up to equivalence, are as many
as the monotone maps from `P` to `R`. -/
theorem card_π₀_obj_order (P R : Type u) [PartialOrder P] [PartialOrder R]
    (F : FunctorCategory (orderCat P) (orderCat R)) :
    Nat.card (SSet.π₀ (F.obj.obj.obj (op (zeroIndex 1)))) = Nat.card (P →o R) := by
  obtain ⟨e⟩ := nonempty_equiv_π₀_obj F (ofOrder P R) (op (zeroIndex 1))
  exact Nat.card_congr (e.trans (orderCatπ₀Equiv (P →o R)))

/-- The objects of a functor (∞,1)-category `Fun(∗, N(R))`, up to equivalence, are as many as
the elements of `R`. -/
theorem card_π₀_obj_point (R : Type u) [PartialOrder R]
    (F : FunctorCategory (point 1) (orderCat R)) :
    Nat.card (SSet.π₀ (F.obj.obj.obj (op (zeroIndex 1)))) = Nat.card R := by
  obtain ⟨e⟩ := nonempty_equiv_π₀_obj F (unitLeft (orderCat R)) (op (zeroIndex 1))
  exact Nat.card_congr (e.trans (orderCatπ₀Equiv R))

/-- A functor (∞,1)-category from the point to the nerve of `{0 < 1}` has two objects up to
equivalence. -/
theorem card_π₀_obj_point_fin_two (F : FunctorCategory (point 1) (orderCat (Fin 2))) :
    Nat.card (SSet.π₀ (F.obj.obj.obj (op (zeroIndex 1)))) = 2 := by
  rw [card_π₀_obj_point, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The monotone maps from `{0 < 1}` to itself are the pairs `a ≤ b` of its elements. -/
def orderHomFinTwoEquiv : (Fin 2 →o Fin 2) ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} where
  toFun f := ⟨(f 0, f 1), f.monotone (by decide)⟩
  invFun p := orderNerve.edge p.1.1 p.1.2 p.2
  left_inv f := (orderNerve.edge_eta (P := Fin 2) f).symm
  right_inv _ := rfl

/-- There are three monotone maps from `{0 < 1}` to itself. -/
theorem card_orderHom_fin_two : Nat.card (Fin 2 →o Fin 2) = 3 := by
  rw [Nat.card_congr orderHomFinTwoEquiv, Nat.card_eq_fintype_card]
  rfl

/-- A functor (∞,1)-category from the nerve of `{0 < 1}` to itself has three objects up to
equivalence: it is the nerve of `{0 < 1 < 2}`, up to equivalence. -/
theorem card_π₀_obj_fin_two (F : FunctorCategory (orderCat (Fin 2)) (orderCat (Fin 2))) :
    Nat.card (SSet.π₀ (F.obj.obj.obj (op (zeroIndex 1)))) = 3 := by
  rw [card_π₀_obj_order, card_orderHom_fin_two]

/-- The nerve of `{0 < 1}` is not a functor (∞,1)-category from the nerve of `{0 < 1}` to
itself, whatever the evaluation. -/
theorem not_exists_obj_eq_orderCat_fin_two :
    ¬ ∃ F : FunctorCategory (orderCat (Fin 2)) (orderCat (Fin 2)), F.obj = orderCat (Fin 2) := by
  rintro ⟨F, hF⟩
  have h := card_π₀_obj_fin_two F
  rw [hF, Nat.card_congr (orderCatπ₀Equiv (Fin 2)), Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact absurd h (by decide)

/-- The evaluation of a functor (∞,1)-category `Fun(∗, N(R))` is not the class of a constant
functor, when `R` has two different elements. -/
theorem ev_ne_Q_map_toPoint_comp_pointOrder (R : Type u) [PartialOrder R] [Nontrivial R]
    (F : FunctorCategory (point 1) (orderCat R)) (d : R) :
    F.ev ≠ (levelwiseWeakEquivalences.{u} 1).Q.map
      (InftyNCat.toPoint ((point 1).prodRight.obj F.obj) ≫ pointOrder d) := by
  intro hev
  obtain ⟨d₀, d₁, hd⟩ := exists_pair_ne R
  have key : ∀ G : (levelwiseWeakEquivalences.{u} 1).Q.obj (point 1) ⟶
      (levelwiseWeakEquivalences.{u} 1).Q.obj F.obj,
      hoProdRightMap (point 1) G ≫ F.ev =
        (levelwiseWeakEquivalences.{u} 1).Q.map
          (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)) ≫ pointOrder d) := by
    intro G
    rw [hev, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc,
      eq_of_hom_point (hoProdRightMap (point 1) G ≫ _)
        ((levelwiseWeakEquivalences.{u} 1).Q.map
          (InftyNCat.toPoint ((point 1).prodRight.obj (point 1))))]
  obtain ⟨G₀, h₀⟩ := (F.bijective (point 1)).2
    ((levelwiseWeakEquivalences.{u} 1).Q.map
      (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)) ≫ pointOrder d₀))
  obtain ⟨G₁, h₁⟩ := (F.bijective (point 1)).2
    ((levelwiseWeakEquivalences.{u} 1).Q.map
      (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)) ≫ pointOrder d₁))
  have h₀' : hoProdRightMap (point 1) G₀ ≫ F.ev = _ := h₀
  have h₁' : hoProdRightMap (point 1) G₁ ≫ F.ev = _ := h₁
  have e : (levelwiseWeakEquivalences.{u} 1).Q.map
      (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)) ≫ pointOrder d₀) =
        (levelwiseWeakEquivalences.{u} 1).Q.map
          (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)) ≫ pointOrder d₁) :=
    h₀'.symm.trans ((key G₀).trans ((key G₁).symm.trans h₁'))
  rw [eq_toPoint (InftyNCat.toPoint ((point 1).prodRight.obj (point 1)))
      (prodPointIso (point 1)).hom,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
  exact hd (injective_Q_map_pointOrder ((cancel_epi _).1 e))

end FunctorCategorySanity

end HigherCat
