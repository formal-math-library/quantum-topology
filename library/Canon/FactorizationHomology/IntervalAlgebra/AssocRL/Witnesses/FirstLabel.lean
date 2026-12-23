/-
The monoid of first labels, with itself as a module at each side, as an algebra over AssocRL.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL
import Canon.FactorizationHomology.Models.IntervalFirstLabel
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# The monoid of first labels as an algebra over `AssocRL`

For a set `S` of labels, the set `Option S` is a monoid under the product that keeps the first
factor that is not `none`.  With two labels it is not commutative.  The monoid, with itself as a
module at each side, is an algebra over `AssocRL` with values in sets with the cartesian product.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.firstLabels S`: the functor from the category of operators
  of `AssocRL`; a multimorphism goes to the product of the factors in the order that it gives.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.isOperadMap_firstLabels`: it is an algebra over `AssocRL`.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.reverse`: reversal of the linear orders, which
  exchanges the colours `L` and `R`.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.isEmpty_iso_reverse`: the monoid of first labels and its
  opposite are not isomorphic.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat.TypeProd

/-- A pointed map whose edge is that of an identity sends every point to the one of the same
number. -/
theorem map_val_of_mk₁_eq {a b : FinPtd.{1}} (f : a ⟶ b)
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 a)) (i : Fin a.card) :
    (f i : Option (Fin b.card)).map Fin.val = some i.val := by
  obtain ⟨_, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  subst h₂
  rw [h₃]
  rfl

/-- A natural equivalence of functors to sets with the cartesian product, over pointed finite sets,
is a natural isomorphism that keeps the numbers of the members. -/
theorem exists_iso_of_areNaturallyEquivalentOver {C : Type 1} [Category.{0} C] {F G : C ⥤ TypeProd}
    (h : AreNaturallyEquivalentOver proj (nerveMap F) (nerveMap G)) :
    ∃ α : F ≅ G, ∀ X i, ((α.hom.app X).index i).map Fin.val = some i.val := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  obtain ⟨α, rfl⟩ : ∃ α : F ⟶ G, H = nerveHomotopy α := ⟨_, eq_nerveHomotopy H h₀ h₁⟩
  have := fun X => (isInvertibleTransformation_nerveHomotopy_iff α).1 hH X
  have := NatIso.isIso_of_isIso_app α
  refine ⟨asIso α, fun X => map_val_of_mk₁_eq (index.map (α.app X)) ?_⟩
  have e : nerveHomotopy (Functor.whiskerRight α index) = nerveHomotopy (𝟙 (F ⋙ index)) :=
    (nerveHomotopy_comp_nerveMap_eq_whiskerRight α index).symm.trans
      (hq.trans (nerveHomotopy_id (F ⋙ index)).symm)
  have e' := component_nerveHomotopy (Functor.whiskerRight α index) X
  rw [e, component_nerveHomotopy] at e'
  exact e'.symm

/-- A morphism between two families of `n` types that keeps the numbers of the members lies over the
identity of the pointed set. -/
theorem index_eq_some {n : ℕ} {A B : Fin n → Type} (f : (⟨n, A⟩ : TypeProd) ⟶ ⟨n, B⟩)
    (hf : ∀ i, (f.index i).map Fin.val = some i.val) : f.index = some := funext fun i => by
  obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 (hf i)
  exact hk.trans (congrArg some (Fin.ext h))

end InfinityCat.TypeProd

open InfinityCat

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

variable {S : Type}

/-! ### The first label in a list -/

/-- The first label that is not `none`, in the order of the list `l`, of labels `x i` for the
elements `i` of the fibre of `α` over `j`. -/
def firstOf {m n : ℕ} (α : Fin m → Option (Fin n)) (j : Fin n) (l : List (Fin m))
    (x : ∀ i, α i = some j → Option S) : Option S :=
  l.findSome? fun i => if h : α i = some j then x i h else none

section FirstOf

variable {m n : ℕ} {α : Fin m → Option (Fin n)} {j : Fin n} {l : List (Fin m)}
  {x : ∀ i, α i = some j → Option S}

/-- The first label in a list of one element `i` is the label of `i`. -/
theorem firstOf_singleton {i : Fin m} (h : α i = some j) (x : ∀ i, α i = some j → Option S) :
    firstOf α j [i] x = x i h := by
  rw [firstOf, List.findSome?_singleton, dif_pos h]

/-- The first label is `s` when some element of the list has the label `s` and no element before it
has a label. -/
theorem firstOf_eq_some_iff {s : S} : firstOf α j l x = some s ↔
    ∃ l₁ i l₂, l = l₁ ++ i :: l₂ ∧ (∃ h, x i h = some s) ∧ ∀ i' ∈ l₁, ∀ h, x i' h = none := by
  rw [firstOf, List.findSome?_eq_some_iff]
  simp only [dite_eq_right_iff]
  refine exists_congr fun l₁ => exists_congr fun i => exists_congr fun l₂ =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · simp [h]

/-- There is no first label when no element of the list has a label. -/
theorem firstOf_eq_none_iff : firstOf α j l x = none ↔ ∀ i ∈ l, ∀ h, x i h = none := by
  rw [firstOf, List.findSome?_eq_none_iff]
  simp only [dite_eq_right_iff]

end FirstOf

/-- The first value of `f` in a concatenation of lists is the first among the first values in the
lists. -/
theorem findSome?_flatMap {I J K : Type*} (l : List I) (φ : I → List J) (f : J → Option K) :
    (l.flatMap φ).findSome? f = l.findSome? fun i => (φ i).findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (φ a).findSome? f <;> rfl

/-- Functions that agree on the elements of a list have the same first value in it. -/
theorem findSome?_congr {I J : Type*} {l : List I} {f g : I → Option J} (h : ∀ i ∈ l, f i = g i) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-! ### The algebra -/

/-- The monoid `Option S`, whose product keeps the first factor that is not `none`, with itself as a
module at each side, as a functor from the category of operators of `AssocRL`.  Every colour goes to
the set `Option S`, and a multimorphism to the product of the factors in the linear order that it
gives. -/
def firstLabels (S : Type) : Operators.{1} ⥤ TypeProd where
  obj X := ⟨X.card, fun _ => Option S⟩
  map f := ⟨f.map, fun j => firstOf f.map j (f.fibre j)⟩
  map_id _ := TypeProd.hom_ext rfl fun j x => firstOf_singleton (α := some) (j := j) rfl x
  map_comp f g := TypeProd.hom_ext rfl fun k x => by
    refine (findSome?_flatMap (g.fibre k) f.fibre _).trans (findSome?_congr fun j hj => ?_)
    rw [dif_pos (g.mem_fibre.1 hj)]
    refine findSome?_congr fun i hi => ?_
    rw [dif_pos (f.mem_fibre.1 hi)]
    exact dif_pos (Option.bind_eq_some_iff.2 ⟨j, f.mem_fibre.1 hi, g.mem_fibre.1 hj⟩)

/-- The monoid of first labels, with itself as a module at each side, is an algebra over `AssocRL`
in sets with the cartesian product. -/
theorem isOperadMap_firstLabels (S : Type) :
    IsOperadMap assocRL.2 TypeProd.proj (nerveMap (firstLabels S)) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge TypeProd.proj) (nerveMap_app_mk₁ (firstLabels S) f)).mpr
    ((TypeProd.isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin Y.card) => ?_)
  have hf : FinPtd.IsInert (Operators.forget.map f) := he.1
  obtain ⟨i, hi, hu⟩ := hf j
  have hfib : f.fibre j = [i] := List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
    (f.nodup_fibre j) (List.nodup_singleton _)).2 fun i' => f.mem_fibre.trans
      (Iff.trans ⟨hu i', fun h => h ▸ hi⟩ List.mem_singleton.symm))
  have key : ∀ x : ∀ i, f.map i = some j → Option S, firstOf f.map j (f.fibre j) x = x i hi :=
    fun x => hfib ▸ firstOf_singleton hi x
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ⟨fun _ _ => a, key _⟩⟩
  obtain rfl := hu i' hi'
  exact (key x).symm.trans (hxy.trans (key y))

/-! ### The opposite monoid -/

/-- The reverse of a multimorphism is one for the colours with `L` and `R` exchanged. -/
theorem IsMultimorphism.reverse {I : Type*} {σ : I → Colour} {l : List I} {c : Colour}
    (h : IsMultimorphism σ l c) : IsMultimorphism (fun i => -σ i) l.reverse (-c) := fun i hi => by
  obtain ⟨h₁, h₂, h₃⟩ := h i (List.mem_reverse.1 hi)
  refine ⟨h₁.imp (congrArg Neg.neg) (congrArg Neg.neg), fun h => ?_, fun h => ?_⟩
  · rw [List.head?_reverse]
    exact h₃ (neg_eq_iff_eq_neg.1 h)
  · rw [List.getLast?_reverse]
    exact h₂ (neg_eq_iff_eq_neg.1 h)

/-- Reversal of the linear orders, which exchanges the colours `L` and `R`. -/
def Operators.reverse : Operators.{w} ⥤ Operators.{w} where
  obj X := .of fun i => -X.colour i
  map f := ⟨(f.map, fun j => (f.fibre j).reverse), fun j =>
    ⟨List.nodup_reverse.2 (f.nodup_fibre j), fun _ => List.mem_reverse.trans f.mem_fibre,
      (f.isMultimorphism j).reverse⟩⟩
  map_comp f g := Operators.Hom.ext rfl (funext fun k => by
    change ((g.fibre k).flatMap f.fibre).reverse =
      (g.fibre k).reverse.flatMap fun j => (f.fibre j).reverse
    rw [List.reverse_flatMap]
    rfl)

/-- The monoid of first labels, with two labels, is not isomorphic to the opposite monoid: in a
product of two factors, the second is ignored for some value of the first, and the first is never
ignored.  Here the functor `P` with values in the category of operators has in its image a
multimorphism with two inputs. -/
theorem isEmpty_iso_reverse {C : Type 1} [Category.{0} C] (P : C ⥤ Operators.{1}) {X Y : C}
    (f : X ⟶ Y) {i₀ i₁ : Fin (P.obj X).card} (hne : i₁ ≠ i₀) {j : Fin (P.obj Y).card}
    (hf : Operators.Hom.fibre (P.map f) j = [i₀, i₁])
    (α : P ⋙ Operators.reverse ⋙ firstLabels Bool ≅ P ⋙ firstLabels Bool) :
    ¬ ∀ X i, ((α.hom.app X).index i).map Fin.val = some i.val := by
  intro hα
  have hX := TypeProd.index_eq_some (α.hom.app X) (hα X)
  have hY := TypeProd.index_eq_some (α.hom.app Y) (hα Y)
  obtain ⟨c, hc⟩ := TypeProd.exists_map_eq_of_index_eq_some (α.hom.app X) hX
  obtain ⟨d, hd⟩ := TypeProd.exists_map_eq_of_index_eq_some (α.hom.app Y) hY
  obtain ⟨a, ha⟩ : ∃ a, c i₀ a = some true := by
    obtain ⟨x, hx⟩ := (TypeProd.bijective_map_of_isIso (α.hom.app X) i₀).2 (some true)
    exact ⟨_, (hc i₀ x).symm.trans hx⟩
  have hd' : Function.Injective (d j) := fun y z h => congrFun (congrFun
    ((TypeProd.bijective_map_of_isIso (α.hom.app Y) j).1 ((hd j fun _ _ => y).trans
      (h.trans (hd j fun _ _ => z).symm))) j) (congrFun hY j)
  have h₀ : Operators.Hom.map (P.map f) i₀ = some j :=
    (Operators.Hom.mem_fibre (P.map f)).1 (hf ▸ List.mem_cons_self)
  have h₁ : Operators.Hom.map (P.map f) i₁ = some j :=
    (Operators.Hom.mem_fibre (P.map f)).1 (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have key : ∀ b, d j (some b) = some true := fun b => by
    let x : ∀ i : Fin (P.obj X).card, Operators.Hom.map (P.map f) i = some j → Option Bool :=
      fun i _ => if i = i₀ then a else some b
    have e₁ : firstOf (Operators.Hom.map (P.map f)) j
        (Operators.Hom.fibre (P.map f) j).reverse x = some b := by
      rw [hf]
      exact firstOf_eq_some_iff.2 ⟨[], i₁, [i₀], rfl, ⟨h₁, if_neg hne⟩, fun i hi => nomatch hi⟩
    have e₂ : firstOf (Operators.Hom.map (P.map f)) j (Operators.Hom.fibre (P.map f) j)
        (fun i hi => c i (x i hi)) = some true := by
      rw [hf]
      exact firstOf_eq_some_iff.2 ⟨[], i₀, [i₁], rfl,
        ⟨h₀, (congrArg (c i₀) (if_pos rfl)).trans ha⟩, fun i hi => nomatch hi⟩
    have hx : ∀ i, ((P ⋙ Operators.reverse ⋙ firstLabels Bool).map f ≫
        α.hom.app Y).index i = some j → Operators.Hom.map (P.map f) i = some j := fun i hi => by
      obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.1 hi
      rw [hY] at h
      exact hj'.trans h
    rw [← e₁, ← e₂]
    exact (hd j _).symm.trans ((TypeProd.map_eq_of_eq (α.hom.naturality f) j fun i hi =>
      x i (hx i hi)).trans (congrArg (firstOf (Operators.Hom.map (P.map f)) j
        (Operators.Hom.fibre (P.map f) j)) (funext fun i => funext fun hi => hc i _)))
  exact nomatch hd' ((key true).trans (key false).symm)

end ComparisonTheorems.IntervalAlgebra.AssocRL
