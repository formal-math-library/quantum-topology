/-
Operations on three sets that are indexed by the multimorphisms of AssocRL.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Triples
import Canon.Lemmas.FactorizationHomology.AssocRL.Operad

/-!
# Algebras over the coloured operad `AssocRL` in sets

Let three sets be given, one for each colour, with an operation for every multimorphism, compatible
with composition.  Then the set of the colour `M` is a monoid that acts from the right on the set of
the colour `L` and from the left on the set of the colour `R`.  These two sets have base points, and
every operation is the product of its arguments.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operations`: the operations.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operations.monoid`,
  `ComparisonTheorems.IntervalAlgebra.AssocRL.Operations.rightAction`,
  `ComparisonTheorems.IntervalAlgebra.AssocRL.Operations.leftAction`: the monoid and its actions.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operations.toValue_op`: the operations are products.
-/

universe w

open CategoryTheory

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

namespace Operators

variable {X Y : Operators.{w}} {c c₀ c₁ : Colour} {l : List (Fin X.card)}

/-- The object with one point, of the colour `c`. -/
abbrev pt (c : Colour) : Operators.{w} :=
  of fun _ : Fin 1 => c

/-- Two morphisms to one point are equal if they have the same ordered fibre. -/
theorem hom_ext_pt {f g : X ⟶ pt c} (h : f.fibre 0 = g.fibre 0) : f = g :=
  hom_ext_fibre (funext fun j => by rwa [Subsingleton.elim (α := Fin 1) j 0])

/-- Disjoint lists that are multimorphisms are the fibres of a morphism. -/
theorem exists_fibre_eq {φ : Fin Y.card → List (Fin X.card)} (h₁ : ∀ j, (φ j).Nodup)
    (h₂ : ∀ {j j' i}, i ∈ φ j → i ∈ φ j' → j = j')
    (h₃ : ∀ j, IsMultimorphism X.colour (φ j) (Y.colour j)) : ∃ f : X ⟶ Y, f.fibre = φ := by
  classical
  refine ⟨⟨(fun i => if h : ∃ j, i ∈ φ j then some h.choose else none, φ), fun j =>
    ⟨h₁ j, fun i => ⟨fun h => ?_, fun h => ?_⟩, h₃ j⟩⟩, rfl⟩
  · have h' : ∃ j, i ∈ φ j := ⟨j, h⟩
    exact (dif_pos h').trans (congrArg some (h₂ h'.choose_spec h))
  · by_cases h' : ∃ j, i ∈ φ j
    · exact Option.some.inj ((dif_pos h').symm.trans h) ▸ h'.choose_spec
    · exact absurd ((dif_neg h').symm.trans h) (by simp)

/-- A list that is a multimorphism is the fibre of a morphism to one point. -/
theorem exists_fibre_pt_eq (hl : l.Nodup) (h : IsMultimorphism X.colour l c) :
    ∃ f : X ⟶ pt c, f.fibre 0 = l := by
  obtain ⟨f, hf⟩ := exists_fibre_eq (X := X) (Y := pt c) (φ := fun _ => l) (fun _ => hl)
    (fun _ _ => Subsingleton.elim (α := Fin 1) _ _) fun _ => h
  exact ⟨f, congrFun hf 0⟩

/-- A list of points of the colour `M` is the fibre of a morphism to each colour. -/
theorem exists_fibre_pt_eq_of_forall (c : Colour) (hl : l.Nodup) (h : ∀ i ∈ l, X.colour i = .M) :
    ∃ f : X ⟶ pt c, f.fibre 0 = l :=
  exists_fibre_pt_eq hl fun i hi => ⟨.inl (h i hi),
    fun h' => absurd ((h i hi).symm.trans h') (by decide),
    fun h' => absurd ((h i hi).symm.trans h') (by decide)⟩

/-- The morphism without inputs. -/
def nullary (c : Colour) : of.{w} ![] ⟶ pt c :=
  ⟨(fun i => i.elim0, fun _ => []), fun _ => ⟨List.nodup_nil, fun i => i.elim0, fun i => i.elim0⟩⟩

/-- The morphism with two inputs in their order. -/
def binary (h : IsMultimorphism ![c₀, c₁] [0, 1] c) : of.{w} ![c₀, c₁] ⟶ pt c :=
  ⟨(fun _ => some 0, fun _ => [0, 1]), Fin.forall_fin_one.2
    ⟨show [(0 : Fin 2), 1].Nodup by decide, Fin.forall_fin_two.2 ⟨by simp, by simp⟩, h⟩⟩

end Operators

open Operators

/-- The products of an algebra with a module of each colour. -/
theorem isMultimorphism_pair : IsMultimorphism ![.M, .M] [0, 1] .M ∧
    IsMultimorphism ![.L, .M] [0, 1] .L ∧ IsMultimorphism ![.M, .R] [0, 1] .R := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold IsMultimorphism <;> decide

/-- Operations on sets `W M`, `W L` and `W R`, one for each morphism to one colour, that are
compatible with composition. -/
structure Operations (W : Colour → Type) where
  /-- The operation of a morphism. -/
  op {X : Operators.{1}} {c : Colour} (f : X ⟶ pt c) (w : ∀ i, W (X.colour i)) : W c
  op_leg (X : Operators.{1}) (i : Fin X.card) (w : ∀ i, W (X.colour i)) : op (leg X i) w = w i
  op_comp {X Y : Operators.{1}} {c : Colour} (f : X ⟶ Y) (g : Y ⟶ pt c)
    (w : ∀ i, W (X.colour i)) : op (f ≫ g) w = op g fun j => op (f ≫ leg Y j) w

namespace Operations

variable {W : Colour → Type} (o : Operations W) {X : Operators.{1}} {c c₀ c₁ : Colour}

/-! ### Units and products -/

/-- The unit of a colour. -/
def unit (c : Colour) : W c :=
  o.op (nullary c) fun i => i.elim0

/-- A pair of elements. -/
def pair (x : W c₀) (y : W c₁) : ∀ i, W ((![c₀, c₁] : Fin 2 → Colour) i)
  | 0 => x
  | 1 => y

/-- The product of two elements. -/
def mul (h : IsMultimorphism ![c₀, c₁] [0, 1] c) (x : W c₀) (y : W c₁) : W c :=
  o.op (binary h) (pair x y)

/-- The operation of a morphism with empty fibre is the unit. -/
theorem op_nil {f : X ⟶ pt c} (hf : f.fibre 0 = []) (w : ∀ i, W (X.colour i)) :
    o.op f w = o.unit c := by
  let z : X ⟶ of ![] := ⟨(fun _ => none, fun j => j.elim0), fun j => j.elim0⟩
  rw [show f = z ≫ nullary c from hom_ext_pt hf, o.op_comp]
  exact congrArg _ (funext fun i => i.elim0)

/-- If the fibre of a morphism is the fibre of a second one followed by that of a third one, its
operation is the product of their operations. -/
theorem op_append (h : IsMultimorphism ![c₀, c₁] [0, 1] c) (f₀ : X ⟶ pt c₀) (f₁ : X ⟶ pt c₁)
    {f : X ⟶ pt c} (hf : f.fibre 0 = f₀.fibre 0 ++ f₁.fibre 0) (w : ∀ i, W (X.colour i)) :
    o.op f w = o.mul h (o.op f₀ w) (o.op f₁ w) := by
  have hd := List.disjoint_of_nodup_append (hf ▸ f.nodup_fibre 0)
  obtain ⟨g, hg⟩ := exists_fibre_eq (X := X) (Y := of ![c₀, c₁]) (φ := ![f₀.fibre 0, f₁.fibre 0])
    (Fin.forall_fin_two.2 ⟨f₀.nodup_fibre 0, f₁.nodup_fibre 0⟩) (fun {j j' i} hj hj' => by
      fin_cases j <;> fin_cases j'
      · rfl
      · exact (hd hj hj').elim
      · exact (hd hj' hj).elim
      · rfl) (Fin.forall_fin_two.2 ⟨f₀.isMultimorphism 0, f₁.isMultimorphism 0⟩)
  have hfg : f = g ≫ binary h := hom_ext_pt (hf.trans (by
    change _ = [0, 1].flatMap g.fibre
    rw [hg]
    simp))
  have hgj : ∀ j : Fin 2, (g ≫ leg (of ![c₀, c₁]) j).fibre 0 = g.fibre j := fun j =>
    List.flatMap_singleton _ _
  rw [hfg, o.op_comp]
  refine congrArg (o.op (binary h)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact congrArg (fun f : X ⟶ pt c₀ => o.op f w) (hom_ext_pt ((hgj 0).trans (congrFun hg 0)))
  · exact congrArg (fun f : X ⟶ pt c₁ => o.op f w) (hom_ext_pt ((hgj 1).trans (congrFun hg 1)))

/-- The products of three elements in the two possible ways agree. -/
theorem mul_assoc {c₂ d e : Colour} (h₁ : IsMultimorphism ![c₀, d] [0, 1] c)
    (h₂ : IsMultimorphism ![c₁, c₂] [0, 1] d) (h₃ : IsMultimorphism ![e, c₂] [0, 1] c)
    (h₄ : IsMultimorphism ![c₀, c₁] [0, 1] e) (k : IsMultimorphism ![c₀, c₁, c₂] [0, 1, 2] c)
    (k₀ : IsMultimorphism ![c₀, c₁, c₂] [0, 1] e) (k₁ : IsMultimorphism ![c₀, c₁, c₂] [1, 2] d)
    (x : W c₀) (y : W c₁) (z : W c₂) :
    o.mul h₃ (o.mul h₄ x y) z = o.mul h₁ x (o.mul h₂ y z) := by
  let X : Operators.{1} := of ![c₀, c₁, c₂]
  let w : ∀ i, W (X.colour i) := fun | (0 : Fin 3) => x | (1 : Fin 3) => y | (2 : Fin 3) => z
  have hx : o.op (leg X (0 : Fin 3)) w = x := o.op_leg X (0 : Fin 3) w
  have hy : o.op (leg X (1 : Fin 3)) w = y := o.op_leg X (1 : Fin 3) w
  have hz : o.op (leg X (2 : Fin 3)) w = z := o.op_leg X (2 : Fin 3) w
  obtain ⟨f, hf⟩ := exists_fibre_pt_eq (X := X) (show [(0 : Fin 3), 1, 2].Nodup by decide) k
  obtain ⟨f₀, hf₀⟩ := exists_fibre_pt_eq (X := X) (show [(0 : Fin 3), 1].Nodup by decide) k₀
  obtain ⟨f₁, hf₁⟩ := exists_fibre_pt_eq (X := X) (show [(1 : Fin 3), 2].Nodup by decide) k₁
  have e₀ := o.op_append h₄ (leg X (0 : Fin 3)) (leg X (1 : Fin 3)) hf₀ w
  have e₁ := o.op_append h₂ (leg X (1 : Fin 3)) (leg X (2 : Fin 3)) hf₁ w
  have e₂ := o.op_append h₃ f₀ (leg X (2 : Fin 3)) (hf.trans (by rw [hf₀]; rfl)) w
  have e₃ := o.op_append h₁ (leg X (0 : Fin 3)) f₁ (hf.trans (by rw [hf₁]; rfl)) w
  rw [← hx, ← hy, ← hz]
  exact (congrArg (o.mul h₃ · _) e₀).symm.trans (e₂.symm.trans (e₃.trans (congrArg _ e₁)))

/-- The unit of a colour on the left changes nothing. -/
theorem unit_mul (h : IsMultimorphism ![c₀, c] [0, 1] c) (x : W c) : o.mul h (o.unit c₀) x = x := by
  let i : pt c ⟶ pt c := leg (pt c) (0 : Fin 1)
  have hi : o.op i (fun _ => x) = x := o.op_leg (pt c) (0 : Fin 1) fun _ => x
  obtain ⟨f, hf⟩ := exists_fibre_pt_eq_of_forall (X := pt c) c₀ List.nodup_nil fun _ h => nomatch h
  have e := o.op_append h f i (f := i) (by rw [hf]; rfl) fun _ => x
  rw [o.op_nil hf, hi] at e
  exact e.symm

/-- The unit of a colour on the right changes nothing. -/
theorem mul_unit (h : IsMultimorphism ![c, c₁] [0, 1] c) (x : W c) : o.mul h x (o.unit c₁) = x := by
  let i : pt c ⟶ pt c := leg (pt c) (0 : Fin 1)
  have hi : o.op i (fun _ => x) = x := o.op_leg (pt c) (0 : Fin 1) fun _ => x
  obtain ⟨f, hf⟩ := exists_fibre_pt_eq_of_forall (X := pt c) c₁ List.nodup_nil fun _ h => nomatch h
  have e := o.op_append h i f (f := i) (by rw [hf]; rfl) fun _ => x
  rw [o.op_nil hf, hi] at e
  exact e.symm

/-! ### The monoid and its actions -/

/-- The set of the colour `M` is a monoid. -/
abbrev monoid : Monoid (W .M) where
  mul := o.mul isMultimorphism_pair.1
  one := o.unit .M
  mul_assoc := o.mul_assoc _ _ _ _ (by unfold IsMultimorphism; decide)
    (by unfold IsMultimorphism; decide) (by unfold IsMultimorphism; decide)
  one_mul := o.unit_mul _
  mul_one := o.mul_unit _

/-- The monoid acts from the right on the set of the colour `L`. -/
abbrev rightAction : letI := o.monoid; MulAction (W .M)ᵐᵒᵖ (W .L) :=
  letI := o.monoid
  { smul := fun a x => o.mul isMultimorphism_pair.2.1 x a.unop
    one_smul := o.mul_unit _
    mul_smul := fun a b x => Eq.symm (o.mul_assoc _ _ _ _ (by unfold IsMultimorphism; decide)
      (by unfold IsMultimorphism; decide) (by unfold IsMultimorphism; decide) x b.unop a.unop) }

/-- The monoid acts from the left on the set of the colour `R`. -/
abbrev leftAction : letI := o.monoid; MulAction (W .M) (W .R) :=
  letI := o.monoid
  { smul := o.mul isMultimorphism_pair.2.2
    one_smul := o.unit_mul _
    mul_smul := o.mul_assoc _ _ _ _ (by unfold IsMultimorphism; decide)
      (by unfold IsMultimorphism; decide) (by unfold IsMultimorphism; decide) }

/-! ### Operations are products -/

open Triples

/-- The sets of the colours as those of the triple. -/
def toValue : (c : Colour) → W c ≃ Value (W .M) (W .L) (W .R) c
  | .zero => Equiv.refl _
  | .neg => Equiv.refl _
  | .pos => Equiv.refl _

/-- An argument as an element of the triple. -/
def element (w : ∀ i, W (X.colour i)) (i : Fin X.card) : Element (W .M) (W .L) (W .R) :=
  ⟨X.colour i, toValue _ (w i)⟩

variable (w : ∀ i, W (X.colour i))

/-- The operation of a morphism whose fibre has one point returns the argument at this point. -/
theorem mk_op_singleton {f : X ⟶ pt c} {i : Fin X.card} (hf : f.fibre 0 = [i])
    (hc : X.colour i = c) :
    (⟨c, toValue c (o.op f w)⟩ : Element (W .M) (W .L) (W .R)) = element w i := by
  subst hc
  rw [hom_ext_pt (f := f) (g := leg X i) hf, o.op_leg X i w]
  rfl

/-- An operation with values in the monoid is the product of the arguments in the order of the
fibre. -/
theorem op_M (f : X ⟶ pt .M) :
    let _ := o.monoid
    o.op f w = (((f.fibre 0).map (element w)).map toMonoid).prod := by
  let _ := o.monoid
  have hM : ∀ i ∈ f.fibre 0, X.colour i = .M := fun i hi => (f.isMultimorphism 0 i hi).1.elim id id
  have hn := f.nodup_fibre 0
  generalize hl : f.fibre 0 = l at hM hn
  induction l generalizing f with
  | nil => exact o.op_nil hl w
  | cons i l ih =>
    obtain ⟨f₀, h₀⟩ := exists_fibre_pt_eq_of_forall .M (List.nodup_singleton i)
      fun j hj => hM j (List.mem_singleton.1 hj ▸ List.mem_cons_self)
    obtain ⟨f₁, h₁⟩ := exists_fibre_pt_eq_of_forall .M (List.nodup_cons.1 hn).2
      fun j hj => hM j (List.mem_cons_of_mem i hj)
    refine (o.op_append isMultimorphism_pair.1 f₀ f₁ (hl.trans (by rw [h₀, h₁]; rfl)) w).trans ?_
    rw [List.map_cons, List.map_cons, List.prod_cons,
      ← ih f₁ h₁ (fun j hj => hM j (List.mem_cons_of_mem i hj)) (List.nodup_cons.1 hn).2,
      ← o.mk_op_singleton w h₀ (hM i List.mem_cons_self)]
    rfl

/-- For one input of the colour `M` or `L`, the operation with values in the set of the colour `L`
lets the argument act on the base point from the right. -/
theorem exists_op_eq_mulRight {i : Fin X.card} (hi : X.colour i = .M ∨ X.colour i = .L) :
    let _ := o.monoid
    let _ := o.rightAction
    ∃ f : X ⟶ pt .L, f.fibre 0 = [i] ∧ o.op f w = mulRight (o.unit .L) (element w i) := by
  rcases hi with hi | hi
  · have hi' : ∀ j ∈ [i], X.colour j = .M := fun j hj => List.mem_singleton.1 hj ▸ hi
    obtain ⟨f, hf⟩ := exists_fibre_pt_eq_of_forall .L (List.nodup_singleton i) hi'
    obtain ⟨f₀, h₀⟩ := exists_fibre_pt_eq_of_forall (X := X) .L List.nodup_nil fun _ h => nomatch h
    obtain ⟨f₁, h₁⟩ := exists_fibre_pt_eq_of_forall .M (List.nodup_singleton i) hi'
    refine ⟨f, hf, ?_⟩
    rw [o.op_append isMultimorphism_pair.2.1 f₀ f₁ (by rw [hf, h₀, h₁]; rfl),
      ← o.mk_op_singleton w h₁ hi, o.op_nil h₀]
    rfl
  · obtain ⟨f, hf⟩ := exists_fibre_pt_eq (X := X) (c := .L) (List.nodup_singleton i)
      (hi ▸ .singleton X.colour i)
    refine ⟨f, hf, ?_⟩
    rw [← o.mk_op_singleton w hf hi]
    rfl

/-- An operation with values in the set of the colour `L` multiplies the base point by the
arguments, one after the other, from the right. -/
theorem op_L (f : X ⟶ pt .L) :
    let _ := o.monoid
    let _ := o.rightAction
    o.op f w = ((f.fibre 0).map (element w)).foldl mulRight (o.unit .L) := by
  let _ := o.monoid
  let _ := o.rightAction
  obtain h | ⟨i, l, h, hi, hl⟩ := (f.isMultimorphism 0).eq_nil_or_cons (f.nodup_fibre 0)
  · exact (o.op_nil h w).trans (by rw [h]; rfl)
  · obtain ⟨f₀, h₀, h₀'⟩ := o.exists_op_eq_mulRight w hi
    obtain ⟨f₁, h₁⟩ := exists_fibre_pt_eq_of_forall .M
      (List.nodup_cons.1 (h ▸ f.nodup_fibre 0)).2 hl
    refine (o.op_append isMultimorphism_pair.2.1 f₀ f₁ (by rw [h₀, h₁]; exact h) w).trans ?_
    rw [h, List.map_cons, List.foldl_cons, foldl_mulRight, ← h₀', o.op_M, h₁]
    · rfl
    · exact List.forall_mem_map.2 hl

/-- For one input of the colour `M` or `R`, the operation with values in the set of the colour `R`
lets the argument act on the base point from the left. -/
theorem exists_op_eq_mulLeft {i : Fin X.card} (hi : X.colour i = .M ∨ X.colour i = .R) :
    let _ := o.monoid
    let _ := o.leftAction
    ∃ f : X ⟶ pt .R, f.fibre 0 = [i] ∧ o.op f w = mulLeft (element w i) (o.unit .R) := by
  rcases hi with hi | hi
  · have hi' : ∀ j ∈ [i], X.colour j = .M := fun j hj => List.mem_singleton.1 hj ▸ hi
    obtain ⟨f, hf⟩ := exists_fibre_pt_eq_of_forall .R (List.nodup_singleton i) hi'
    obtain ⟨f₀, h₀⟩ := exists_fibre_pt_eq_of_forall (X := X) .R List.nodup_nil fun _ h => nomatch h
    obtain ⟨f₁, h₁⟩ := exists_fibre_pt_eq_of_forall .M (List.nodup_singleton i) hi'
    refine ⟨f, hf, ?_⟩
    rw [o.op_append isMultimorphism_pair.2.2 f₁ f₀ (by rw [hf, h₀, h₁]; rfl),
      ← o.mk_op_singleton w h₁ hi, o.op_nil h₀]
    rfl
  · obtain ⟨f, hf⟩ := exists_fibre_pt_eq (X := X) (c := .R) (List.nodup_singleton i)
      (hi ▸ .singleton X.colour i)
    refine ⟨f, hf, ?_⟩
    rw [← o.mk_op_singleton w hf hi]
    rfl

/-- An operation with values in the set of the colour `R` multiplies the base point by the
arguments, the last one first, from the left. -/
theorem op_R (f : X ⟶ pt .R) :
    let _ := o.monoid
    let _ := o.leftAction
    o.op f w = ((f.fibre 0).map (element w)).foldr mulLeft (o.unit .R) := by
  let _ := o.monoid
  let _ := o.leftAction
  obtain h | ⟨l, i, h, hi, hl⟩ := (f.isMultimorphism 0).eq_nil_or_concat (f.nodup_fibre 0)
  · exact (o.op_nil h w).trans (by rw [h]; rfl)
  · obtain ⟨f₀, h₀, h₀'⟩ := o.exists_op_eq_mulLeft w hi
    obtain ⟨f₁, h₁⟩ := exists_fibre_pt_eq_of_forall .M
      (List.nodup_append.1 (h ▸ f.nodup_fibre 0)).1 hl
    refine (o.op_append isMultimorphism_pair.2.2 f₁ f₀ (by rw [h₀, h₁]; exact h) w).trans ?_
    rw [h, List.map_append, List.foldr_append, List.map_singleton, List.foldr_cons, List.foldr_nil,
      foldr_mulLeft, ← h₀', o.op_M, h₁]
    · rfl
    · exact List.forall_mem_map.2 hl

/-- Every operation is the product of its arguments, in the order of the fibre. -/
theorem toValue_op (f : X ⟶ pt c) :
    let _ := o.monoid
    let _ := o.rightAction
    let _ := o.leftAction
    toValue c (o.op f w) =
      product (A := W .M) (o.unit .L) (o.unit .R) ((f.fibre 0).map (element w)) c := by
  cases c
  · exact o.op_M w f
  · exact o.op_L w f
  · exact o.op_R w f

end Operations

end ComparisonTheorems.IntervalAlgebra.AssocRL
