/-
A disc feeding another one.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Between

/-!
# A disc feeding another one

The outgoing intervals of a disc between two sequences may enter the slots of a second disc.
Beside further intervals this composite is the tensor product of the identity with itself, so
equations between such composites hold beside any intervals once they hold for none.

* `joinHom`: the composite.
* `appendHom_joinBeside`, `joinBeside_eq`: the composite beside further intervals.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {α γ δ : List (L × L)}

/-- Discs beside equal sequences agree. -/
theorem discHom_ofEq (g : Disc L) {α β : List (L × L)} (h : α = β) :
    (discHom g β : (openObject (β ++ g.source) : Open K d L) ⟶ _) =
      permHom (IntervalPerm.ofEq (congrArg (· ++ g.source) h.symm)) ≫ discHom g α ≫
        permHom (IntervalPerm.ofEq (congrArg (· ++ g.target) h)) := by
  subst h
  rw [show IntervalPerm.ofEq (congrArg (· ++ g.source) (Eq.refl α).symm) = IntervalPerm.refl _ from
    IntervalPerm.ext_pos fun _ => rfl, show IntervalPerm.ofEq
      (congrArg (· ++ g.target) (Eq.refl α)) = IntervalPerm.refl _ from
      IntervalPerm.ext_pos fun _ => rfl, permHom_refl, permHom_refl,
    Category.id_comp, Category.comp_id]

/-- The outgoing intervals of `g`, between `P` and `R`, entering `h`. -/
def joinHom (g h : Disc L) (P R : List (L × L)) (hh : (P ++ g.target) ++ R = h.source) :
    (openObject ((P ++ g.source) ++ R) : Open K d L) ⟶ openObject h.target :=
  betweenHom g P R ≫ permHom (IntervalPerm.ofEq hh) ≫ discCell h

/-- The same beside the intervals `α`. -/
def joinBeside (g h : Disc L) (α P R : List (L × L)) (hh : (P ++ g.target) ++ R = h.source) :
    (openObject (((α ++ P) ++ g.source) ++ R) : Open K d L) ⟶ openObject (α ++ h.target) :=
  betweenHom g (α ++ P) R ≫
    permHom (IntervalPerm.ofEq (by rw [← hh]; simp only [List.append_assoc])) ≫ discHom h α

/-- Tensoring on the left commutes with composition, the second morphism of degree zero. -/
theorem tensorHom_id_comp {X Y Z W : Open K d L} (f : Y ⟶ Z) (g : Z ⟶ W) :
    tensorHom (𝟙 X) f ≫ tensorHom (𝟙 X) g = tensorHom (𝟙 X) (f ≫ g) := by
  let := ChainDGCategory.decomposition (R := K) Z W
  refine DirectSum.Decomposition.inductionOn (homDeg Z W) ?_ (@fun p m => ?_)
    (fun u v hu hv => ?_) g
  · simp
  · rw [tensorHom_comp _ _ (id_mem X) m.2, zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp]
  · simp only [Preadditive.comp_add, map_add, hu, hv]

/-- A disc beside intervals in front. -/
theorem tensorHom_betweenHom (g : Disc L) (α P R : List (L × L)) :
    tensorHom (𝟙 (openObject α : Open K d L)) (betweenHom g P R) ≫
        appendHom α ((P ++ g.target) ++ R) =
      (appendHom α ((P ++ g.source) ++ R) ≫
        permHom (IntervalPerm.ofEq
          (show α ++ ((P ++ g.source) ++ R) = ((α ++ P) ++ g.source) ++ R by
          simp only [List.append_assoc]))) ≫ betweenHom g (α ++ P) R ≫
        permHom (IntervalPerm.ofEq
          (show ((α ++ P) ++ g.target) ++ R = α ++ ((P ++ g.target) ++ R) by
          simp only [List.append_assoc])) := by
  rw [betweenHom, ← tensorHom_id_comp, ← tensorHom_id_comp, Category.assoc, Category.assoc,
    ← permHom_refl (K := K) (d := d) α, tensorHom_permHom_appendHom, permHom_refl]
  conv_lhs =>
    rw [← Category.assoc (tensorHom (𝟙 (openObject α)) (discHom g (P ++ R))), tensorHom_discHom]
  simp only [Category.assoc]
  conv_lhs => rw [← Category.assoc, ← permHom_refl (K := K) (d := d) α,
    tensorHom_permHom_appendHom]
  rw [betweenHom, discHom_ofEq g
    (show α ++ (P ++ R) = (α ++ P) ++ R from (List.append_assoc α P R).symm)]
  simp only [Category.assoc, permHom_comp, permHom_comp_assoc]
  congr 1
  congr 2
  · refine IntervalPerm.ext_pos fun i => ?_
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind
  · refine congrArg (permHom (K := K) (d := d)) (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind

/-- **A join beside intervals is a tensor product.** -/
theorem appendHom_joinBeside (g h : Disc L) (α P R : List (L × L))
    (hh : (P ++ g.target) ++ R = h.source) :
    (appendHom α ((P ++ g.source) ++ R) ≫
        permHom (IntervalPerm.ofEq
          (show α ++ ((P ++ g.source) ++ R) = ((α ++ P) ++ g.source) ++ R by
          simp only [List.append_assoc]))) ≫ joinBeside g h α P R hh =
      tensorHom (𝟙 (openObject α : Open K d L)) (joinHom g h P R hh) ≫ appendHom α h.target := by
  rw [joinHom, ← tensorHom_id_comp, ← tensorHom_id_comp]
  simp only [Category.assoc]
  rw [← appendHom_discHom, ← permHom_refl (K := K) (d := d) α]
  conv_rhs => rw [← Category.assoc (tensorHom (permHom (IntervalPerm.refl α))
    (permHom (IntervalPerm.ofEq hh))), tensorHom_permHom_appendHom]
  rw [permHom_refl]
  conv_rhs => rw [← Category.assoc, ← Category.assoc, tensorHom_betweenHom]
  simp only [joinBeside, Category.assoc, permHom_comp_assoc]
  congr 5
  exact IntervalPerm.ext_pos fun i => by
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl]
    grind

/-- A join beside intervals through its value beside none. -/
theorem joinBeside_eq (g h : Disc L) (α P R : List (L × L))
    (hh : (P ++ g.target) ++ R = h.source) :
    (joinBeside g h α P R hh : (openObject (((α ++ P) ++ g.source) ++ R) : Open K d L) ⟶ _) =
      permHom (IntervalPerm.ofEq (show ((α ++ P) ++ g.source) ++ R = α ++ ((P ++ g.source) ++ R) by
          simp only [List.append_assoc])) ≫
        appendInv α ((P ++ g.source) ++ R) ≫
          tensorHom (𝟙 (openObject α : Open K d L)) (joinHom g h P R hh) ≫
            appendHom α h.target := by
  rw [← appendHom_joinBeside]
  simp only [← Category.assoc]
  rw [Category.assoc (permHom _) (appendInv _ _) (appendHom α _), appendInv_appendHom,
    Category.comp_id, permHom_comp,
    show ∀ (p : ((α ++ P) ++ g.source) ++ R = α ++ ((P ++ g.source) ++ R))
        (q : α ++ ((P ++ g.source) ++ R) = ((α ++ P) ++ g.source) ++ R),
      (IntervalPerm.ofEq p).trans (IntervalPerm.ofEq q) = IntervalPerm.refl _ from
        fun _ _ => IntervalPerm.ext_pos fun _ => rfl, permHom_refl, Category.id_comp]

end ChainFactorization.TheoryCalabiYau
