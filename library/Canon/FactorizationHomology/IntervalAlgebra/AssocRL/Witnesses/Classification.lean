/-
The algebras over AssocRL in sets.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Operations
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# The algebras over `AssocRL` in sets

Every algebra over `AssocRL` in sets with the cartesian product is that of a monoid with a pointed
set at each side, and the algebras of two such triples are equivalent exactly if the triples are
isomorphic.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.SetFamily`: the functors from the category of operators to
  families of sets that lie over pointed finite sets.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.exists_areNaturallyEquivalentOver_functor`: every algebra
  comes from a triple.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Triples.areNaturallyEquivalentOver_functor_iff`: equivalent
  algebras come from isomorphic triples.
-/

universe w

open CategoryTheory InfinityCat

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

open Operators Triples

/-! ### Functors to families of sets -/

/-- A functor from the category of operators to families of sets that lies over pointed finite sets:
a set for every point of every object, and maps out of the products over the fibres. -/
structure SetFamily where
  /-- The set at a point of an object. -/
  mem (X : Operators.{1}) : Fin X.card → Type
  /-- The map of a morphism out of the product over a fibre. -/
  map {X Y : Operators.{1}} (f : X ⟶ Y) (j : Fin Y.card) :
    (∀ i, f.map i = some j → mem X i) → mem Y j
  map_id (X : Operators.{1}) (j : Fin X.card) (x : ∀ i, some i = some j → mem X i) :
    map (𝟙 X) j x = x j rfl
  map_comp {X Y Z : Operators.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (x : ∀ i, (f.map i).bind g.map = some k → mem X i) : map (f ≫ g) k x =
      map g k fun j hj => map f j fun i hi => x i (Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩)

namespace SetFamily

variable (G : SetFamily)

/-- The functor. -/
def functor : Operators.{1} ⥤ TypeProd where
  obj X := ⟨X.card, G.mem X⟩
  map f := ⟨f.map, G.map f⟩
  map_id X := TypeProd.hom_ext rfl (G.map_id X)
  map_comp f g := TypeProd.hom_ext rfl (G.map_comp f g)

/-- Every functor that lies over pointed finite sets is of this form. -/
theorem exists_eq_functor {F : Operators.{1} ⥤ TypeProd}
    (h : F ⋙ TypeProd.index = Operators.forget) : ∃ G : SetFamily, F = G.functor := by
  have h₁ : ∀ X, ∃ V : Fin X.card → Type, F.obj X = ⟨X.card, V⟩ := fun X => by
    have hX : (F.obj X).card = X.card := congrArg FinPtd.card (Functor.congr_obj h X)
    generalize F.obj X = T at hX
    obtain ⟨m, V⟩ := T
    obtain rfl : m = X.card := hX
    exact ⟨V, rfl⟩
  choose V hV using h₁
  obtain ⟨obj, map, map_id, map_comp⟩ := F
  obtain rfl : obj = fun X => ⟨X.card, V X⟩ := funext hV
  have h₂ : ∀ {X Y : Operators.{1}} (f : X ⟶ Y), (map f).index = f.map := fun f =>
    (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨⟨V, fun f j x => (map f).map j fun i hi => x i ((congrFun (h₂ f) i).symm.trans hi),
    fun X j _ => TypeProd.map_eq_of_eq (map_id X) j _,
    fun f g k _ => TypeProd.map_eq_of_eq (map_comp f g) k _⟩,
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (TypeProd.hom_ext (h₂ f) fun _ _ => rfl)⟩

/-- The set of a colour. -/
def value (c : Colour) : Type :=
  G.mem (pt c) (0 : Fin 1)

/-- The morphism from `X` to the colour of `i` keeps the point `i` and no other point. -/
theorem map_leg_eq_some_iff {X : Operators.{w}} {i i' : Fin X.card} :
    (leg X i).map i' = some 0 ↔ i' = i :=
  rho_eq_some_iff.{w}

/-- An element of the set at `i` as a family over the fibre of the morphism to the colour of `i`. -/
def constEquiv (X : Operators.{1}) (i : Fin X.card) :
    G.mem X i ≃ (∀ i', (leg X i).map i' = some 0 → G.mem X i') where
  toFun a _ h := (map_leg_eq_some_iff.1 h).symm ▸ a
  invFun x := x i (map_leg_eq_some_iff.2 rfl)
  left_inv _ := rfl
  right_inv x := funext fun i' => funext fun h => by
    obtain rfl := map_leg_eq_some_iff.1 h
    rfl

variable {G} (hG : ∀ X i, Function.Bijective (G.map (leg X i) 0)) {X Y : Operators.{1}}

/-- The set at a point is that of its colour. -/
noncomputable def evalEquiv (X : Operators.{1}) (i : Fin X.card) :
    G.mem X i ≃ G.value (X.colour i) :=
  (G.constEquiv X i).trans (Equiv.ofBijective _ (hG X i))

/-- The value of the family at `j` on a morphism `f` is its value on `f` followed by the morphism to
the colour of `j`. -/
theorem evalEquiv_map (f : X ⟶ Y) (j : Fin Y.card) (x : ∀ i, f.map i = some j → G.mem X i) :
    evalEquiv hG Y j (G.map f j x) = G.map (f ≫ leg Y j) 0 fun i hi => x i (by
      obtain ⟨j', hj, hj'⟩ := Option.bind_eq_some_iff.1 hi
      exact hj.trans (congrArg some (map_leg_eq_some_iff.1 hj'))) := by
  refine (congrArg (G.map (leg Y j) 0) (funext fun j' => funext fun hj' => ?_)).trans
    (G.map_comp f (leg Y j) 0 _).symm
  obtain rfl := map_leg_eq_some_iff.1 hj'
  rfl

/-- The operations on the sets of the colours. -/
noncomputable def operations : Operations G.value where
  op {X _} f w := G.map f 0 fun i _ => (evalEquiv hG X i).symm (w i)
  op_leg X i w := by
    refine Eq.trans (congrArg (G.map (leg X i) 0) (funext fun i' => funext fun h => ?_))
      ((evalEquiv hG X i).apply_symm_apply (w i))
    obtain rfl := map_leg_eq_some_iff.1 h
    rfl
  op_comp {X Y _} f g w := (G.map_comp f g 0 _).trans (congrArg (G.map g 0)
    (funext fun j => funext fun _ => (Equiv.eq_symm_apply _).2 (evalEquiv_map hG f j _)))

/-- The maps of the family are products. -/
theorem toValue_evalEquiv_map (f : X ⟶ Y) (j : Fin Y.card)
    (x : ∀ i, f.map i = some j → G.mem X i) :
    let o := operations hG
    let _ := o.monoid
    let _ := o.rightAction
    let _ := o.leftAction
    Operations.toValue _ (evalEquiv hG Y j (G.map f j x)) =
      product (A := G.value .M) (o.unit .L) (o.unit .R) ((f.fibre j).map
        (extend (o.unit .L) (o.unit .R) X.colour f.map j fun i hi =>
          Operations.toValue _ (evalEquiv hG X i (x i hi)))) (Y.colour j) := by
  intro o _ _ _
  let e := extend (o.unit .L) (o.unit .R) X.colour f.map j fun i hi =>
    Operations.toValue _ (evalEquiv hG X i (x i hi))
  let w : ∀ i, G.value (X.colour i) := fun i => (Operations.toValue _).symm (e i).2
  have hw : ∀ i hi, (evalEquiv hG X i).symm (w i) = x i hi := fun i hi =>
    (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 (dif_pos hi))
  have he : Operations.element w = e := funext fun i =>
    Sigma.ext rfl (heq_of_eq ((Operations.toValue _).apply_symm_apply _))
  have h₁ : evalEquiv hG Y j (G.map f j x) = o.op (f ≫ leg Y j) w :=
    (evalEquiv_map hG f j x).trans (congrArg (G.map (f ≫ leg Y j) 0)
      (funext fun i => funext fun _ => (hw i _).symm))
  have h₂ : (f ≫ leg Y j).fibre 0 = f.fibre j := List.flatMap_singleton _ _
  refine (congrArg _ h₁).trans ((o.toValue_op w (f ≫ leg Y j)).trans ?_)
  rw [h₂, he]

end SetFamily

/-! ### Every algebra comes from a triple -/

/-- Bijections between the members of two families are an isomorphism. -/
def isoOfEquiv {n : ℕ} {V V' : Fin n → Type} (e : ∀ i, V i ≃ V' i) :
    (⟨n, V⟩ : TypeProd) ≅ ⟨n, V'⟩ where
  hom := ⟨some, fun j x => e j (x j rfl)⟩
  inv := ⟨some, fun j x => (e j).symm (x j rfl)⟩
  hom_inv_id := TypeProd.hom_ext rfl fun j _ => (e j).symm_apply_apply _
  inv_hom_id := TypeProd.hom_ext rfl fun j _ => (e j).apply_symm_apply _

/-- **Every algebra over `AssocRL` in sets is that of a monoid with a pointed set at each side.** -/
theorem exists_areNaturallyEquivalentOver_functor {S : assocRL.{1}.1 ⟶ nerve TypeProd}
    (hS : IsOperadMap assocRL.2 TypeProd.proj S) :
    ∃ (A P Q : Type) (_ : Monoid A) (_ : MulAction Aᵐᵒᵖ P) (_ : MulAction A Q) (p₀ : P) (q₀ : Q),
      AreNaturallyEquivalentOver TypeProd.proj S (nerveMap (functor (A := A) p₀ q₀)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Operators.{1} ⥤ TypeProd, nerveMap F = S :=
    ⟨_, nerveMap_functorOfNerveMap S⟩
  obtain ⟨G, rfl⟩ := SetFamily.exists_eq_functor (F := F) (NerveCone.nerveMap_injective hS.1)
  have hG : ∀ X i, Function.Bijective (G.map (leg X i) 0) := fun X i => by
    have h := (hS.2 (ComposableArrows.mk₁ (leg X i)) ((isInertEdgeOver_assocRL_iff _).2
      ⟨fun j => ⟨i, rho_eq_some_iff.{1}.2 rfl, fun _ => rho_eq_some_iff.{1} (j := j).1⟩,
        fun _ j h => congrArg X.colour (rho_eq_some_iff.{1} (j := j).1 h)⟩)).2
    exact (TypeProd.isCoCartesianEdge_mk₁_iff _).1 ((congrArg (IsCoCartesianEdge TypeProd.proj)
      (nerveMap_app_mk₁ G.functor (leg X i))).mp h) (0 : Fin 1)
  let o := SetFamily.operations hG
  let _ := o.monoid
  let _ := o.rightAction
  let _ := o.leftAction
  refine ⟨G.value .M, G.value .L, G.value .R, o.monoid, o.rightAction, o.leftAction, o.unit .L,
    o.unit .R, (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
      ⟨NatIso.ofComponents (fun X => isoOfEquiv fun i => (SetFamily.evalEquiv hG X i).trans
        (Operations.toValue _)) fun {X Y} f => ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
  exact TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j x =>
    SetFamily.toValue_evalEquiv_map hG f j fun i hi => x i (by
      change (f.map i).bind some = some j
      rw [hi]
      rfl)

/-! ### Equivalent algebras come from isomorphic triples -/

namespace Triples

variable {A P Q A' P' Q' : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] [Monoid A']
  [MulAction A'ᵐᵒᵖ P'] [MulAction A' Q'] {p₀ : P} {q₀ : Q} {p₀' : P'} {q₀' : Q'}

/-- The bijections between the sets of the colours that an isomorphism of triples consists of. -/
def valueEquiv (e : A ≃* A') (p : P ≃ P') (q : Q ≃ Q') : ∀ c, Value A P Q c ≃ Value A' P' Q' c
  | .zero => e.toEquiv
  | .neg => p
  | .pos => q

/-- An isomorphism of triples takes the product of a list to the product of the images. -/
theorem valueEquiv_product {e : A ≃* A'} {p : P ≃ P'} {q : Q ≃ Q'} (hp₀ : p p₀ = p₀')
    (hq₀ : q q₀ = q₀') (hp : ∀ a x, p (MulOpposite.op a • x) = MulOpposite.op (e a) • p x)
    (hq : ∀ (a : A) y, q (a • y) = e a • q y) (l : List (Element A P Q)) (c : Colour) :
    valueEquiv e p q c (product p₀ q₀ l c) =
      product p₀' q₀' (l.map fun x => ⟨x.1, valueEquiv e p q x.1 x.2⟩) c := by
  cases c
  · change e (l.map toMonoid).prod = ((l.map _).map toMonoid).prod
    rw [map_list_prod, List.map_map, List.map_map]
    congr 2
    funext ⟨c, a⟩
    cases c
    · rfl
    · exact map_one e
    · exact map_one e
  · change p (l.foldl mulRight p₀) = (l.map _).foldl mulRight p₀'
    rw [← hp₀]
    generalize p₀ = x
    induction l generalizing x with
    | nil => rfl
    | cons y l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
      congr 1
      obtain ⟨c, a⟩ := y
      cases c
      · exact hp a x
      · rfl
      · rfl
  · change q (l.foldr mulLeft q₀) = (l.map _).foldr mulLeft q₀'
    induction l with
    | nil => exact hq₀
    | cons y l ih =>
      rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih]
      obtain ⟨c, a⟩ := y
      cases c
      · exact hq a _
      · rfl
      · rfl

section ValueMap

variable {α : functor (A := A) p₀ q₀ ≅ functor (A := A') p₀' q₀'}

/-- A natural isomorphism of the algebras of two triples, on the set of a colour. -/
def valueMap (α : functor (A := A) p₀ q₀ ≅ functor (A := A') p₀' q₀') (c : Colour)
    (x : Value A P Q c) : Value A' P' Q' c :=
  (α.hom.app (pt c)).map (0 : Fin 1) fun _ _ => x

/-- A natural isomorphism of the algebras of two triples takes the product of the arguments of a
morphism to the product of their images. -/
theorem valueMap_product {X : Operators.{1}} {c : Colour} (g : X ⟶ pt c)
    (x : ∀ i, Value A P Q (X.colour i)) :
    valueMap α c (product p₀ q₀ ((g.fibre 0).map fun i => ⟨X.colour i, x i⟩) c) =
      product p₀' q₀' ((g.fibre 0).map fun i => ⟨X.colour i, valueMap α _ (x i)⟩) c := by
  have key : ∀ {c : Colour} (g : X ⟶ pt c),
      valueMap α c (product p₀ q₀ ((g.fibre 0).map fun i => ⟨X.colour i, x i⟩) c) =
        product p₀' q₀' ((g.fibre 0).map fun i =>
          ⟨X.colour i, (α.hom.app X).map i fun i' _ => x i'⟩) c := by
    intro c g
    refine Eq.trans ?_ ((TypeProd.map_eq_of_eq (α.hom.naturality g) (0 : Fin 1)
      fun i _ => x i).trans ?_)
    · refine congrArg ((α.hom.app (pt c)).map (0 : Fin 1)) (funext fun j => funext fun _ => ?_)
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      exact congrArg (product p₀ q₀ · c) (List.map_congr_left fun i hi =>
        (extend_of_eq (A := A) p₀ q₀ (fun i _ => x i) (g.mem_fibre.1 hi)).symm)
    · exact congrArg (product p₀' q₀' · c) (List.map_congr_left fun i hi =>
        extend_of_eq (A := A') p₀' q₀' _ (g.mem_fibre.1 hi))
  have h : ∀ i, valueMap α _ (x i) = (α.hom.app X).map i fun i' _ => x i' := fun i =>
    (congrArg (valueMap α _) (product_singleton p₀ q₀ ⟨X.colour i, x i⟩)).symm.trans
      ((key (leg X i)).trans (product_singleton p₀' q₀' ⟨X.colour i, _⟩))
  simp only [h]
  exact key g

/-- A natural isomorphism of the algebras of two triples that lies over the identity is bijective on
the set of each colour. -/
theorem bijective_valueMap (hα : ∀ X, (α.hom.app X).index = some) (c : Colour) :
    Function.Bijective (valueMap α c) := by
  refine (TypeProd.bijective_map_of_isIso (α.hom.app (pt c)) (0 : Fin 1)).comp
    ⟨fun x y h => congrFun (congrFun h (0 : Fin 1)) (congrFun (hα (pt c)) (0 : Fin 1)), fun x =>
      ⟨x (0 : Fin 1) (congrFun (hα (pt c)) (0 : Fin 1)), funext fun i => funext fun _ => ?_⟩⟩
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  rfl

end ValueMap

/-- **The algebras of two triples are equivalent exactly if the triples are isomorphic.** -/
theorem areNaturallyEquivalentOver_functor_iff :
    AreNaturallyEquivalentOver TypeProd.proj (nerveMap (functor (A := A) p₀ q₀))
        (nerveMap (functor (A := A') p₀' q₀')) ↔
      ∃ (e : A ≃* A') (p : P ≃ P') (q : Q ≃ Q'), p p₀ = p₀' ∧ q q₀ = q₀' ∧
        (∀ a x, p (MulOpposite.op a • x) = MulOpposite.op (e a) • p x) ∧
          ∀ (a : A) y, q (a • y) = e a • q y := by
  refine (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).trans
    ⟨fun ⟨α, hα⟩ => ?_, fun ⟨e, p, q, hp₀, hq₀, hp, hq⟩ => ?_⟩
  · have hα' : ∀ X, (α.hom.app X).index = some := fun X => (hα X).choose_spec
    let φ : A → A' := valueMap α .M
    have h : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
      have : φ (a * (b * 1)) = φ a * (φ b * 1) :=
        valueMap_product (binary isMultimorphism_pair.1) (Operations.pair a b)
      rwa [mul_one, mul_one] at this
    let e c := Equiv.ofBijective _ (bijective_valueMap hα' c)
    exact ⟨{ e .M with map_mul' := h }, e .L, e .R, valueMap_product (nullary .L) fun i => i.elim0,
      valueMap_product (nullary .R) fun i => i.elim0, fun a x =>
        valueMap_product (binary isMultimorphism_pair.2.1) (Operations.pair x a), fun a y =>
        valueMap_product (binary isMultimorphism_pair.2.2) (Operations.pair a y)⟩
  · refine ⟨NatIso.ofComponents (fun X => isoOfEquiv fun i => valueEquiv e p q (X.colour i))
      fun {X Y} f => ?_, fun _ => ⟨rfl, rfl⟩⟩
    refine TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j x =>
      (valueEquiv_product hp₀ hq₀ hp hq _ _).trans (congrArg (product p₀' q₀' · (Y.colour j)) ?_)
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' := f.mem_fibre.1 hi
    refine (congrArg (fun x : Element A P Q => (⟨x.1, valueEquiv e p q x.1 x.2⟩ : Element A' P' Q'))
      (extend_of_eq (A := A) p₀ q₀ _ hi')).trans (Eq.symm ?_)
    exact extend_of_eq (A := A') p₀' q₀' _ hi'

end Triples

end ComparisonTheorems.IntervalAlgebra.AssocRL
