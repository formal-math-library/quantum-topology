/-
Numbers of colourings of the morphisms of the presented symmetric category.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Homs
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Suspensions
import Canon.Lemmas.Tangle.Symmetric.Counts
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Crossings
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Cups
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Invariance
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Sides
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Stacks
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Upright

/-!
# Colourings of morphisms

A morphism of the presented ribbon category is a framed tangle in the cube of dimension three.  With
more depths it has numbers of colourings, which do not tell a crossing from the opposite one.  So
the morphisms of the presented symmetric category have numbers of colourings.

## Main definitions

* `FieldTheoryResults.FramedCurves.counts n S`
-/

open Set CategoryTheory MonoidalCategory TangleB
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable (n : ℕ) {S : Type} [MulAction ℤˣ S]

section Ribbon

variable {u v w z : RibbonCat}

/-- The numbers of colourings of a morphism of the presented ribbon category, as a framed tangle
with `n` more depths. -/
def ribbonCount (f : v ⟶ w) (x y : List S) : ℕ :=
  numColourings (suspends n (exists_toHom_eq f).choose) x y

theorem ribbonCount_toHom (M : FramedCurves 1 v w) (x y : List S) :
    ribbonCount n M.toHom x y = numColourings (suspends n M) x y :=
  numColourings_eq_of_isIsotopic
    (isIsotopic_suspends (toHom_eq_toHom_iff.1 (exists_toHom_eq M.toHom).choose_spec) n) x y

theorem length_eq_of_ribbonCount_ne_zero {f : v ⟶ w} {x y : List S}
    (h : ribbonCount n f x y ≠ 0) : x.length = List.length v ∧ y.length = List.length w :=
  length_eq_of_numColourings_ne_zero h

theorem ribbonCount_comp [Finite S] (f : u ⟶ v) (g : v ⟶ w) (x z : List S) :
    ribbonCount n (f ≫ g) x z = ∑ᶠ y, ribbonCount n f x y * ribbonCount n g y z := by
  obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := exists_isStack_toHom f g
  have := finite_colouring (suspends n L) (S := S)
  simp only [← hL, ribbonCount_toHom]
  exact numColourings_of_isStack (isStack_suspends h n) x z

theorem ribbonCount_tensorHom (f : u ⟶ v) (g : w ⟶ z) {x x' y y' : List S}
    (hx : x.length = List.length u) (hy : y.length = List.length v) :
    ribbonCount n (f ⊗ₘ g) (x ++ x') (y ++ y') = ribbonCount n f x y * ribbonCount n g x' y' := by
  obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := exists_isBeside_toHom f g
  simp only [← hL, ribbonCount_toHom]
  exact numColourings_of_isBeside (isBeside_suspends h n) hx hy

theorem ribbonCount_id {x : List S} (hx : x.length = List.length v) (y : List S)
    [Decidable (x = y)] : ribbonCount n (𝟙 v) x y = if x = y then 1 else 0 := by
  obtain ⟨M, hM, h⟩ := exists_isUpright_toHom (rfl : v = v)
  rw [eqToHom_refl] at hM
  rw [← hM, ribbonCount_toHom, numColourings_of_isUpright (isUpright_suspends h n)]
  simp only [hx, and_true]

open Classical in
theorem ribbonCount_X (s t : Bool) (a b : S) (y : List S) :
    ribbonCount n (RibbonCat.X s t).hom [a, b] y = if y = [b, a] then 1 else 0 := by
  obtain ⟨M, hM, h⟩ := exists_isCrossing_toHom s t
  exact (congrArg (fun f => ribbonCount n f [a, b] y) hM.symm).trans
    ((ribbonCount_toHom n M _ _).trans
      (numColourings_of_isCrossing (isCrossing_suspends h n) a b y))

theorem toHom_cup (s : Bool) : toHom (v := RibbonCat.ofList []) (w := RibbonCat.ofList [s, !s])
    (cup 1 s) = RibbonCat.cup s :=
  toHom_eq_iff.2 ((FT.classFunctor_map_cup s).symm ▸ hasClass_cup s)

open Classical in
theorem ribbonCount_cup (s : Bool) (a b : S) : ribbonCount n (RibbonCat.cup s) [] [a, b] =
    if b = (bif s then (1 : ℤˣ) else -1) • a then 1 else 0 := by
  obtain ⟨h1, h2⟩ := suspends_cup s n
  exact (congrArg (fun f => ribbonCount n f [] [a, b]) (toHom_cup s).symm).trans
    ((ribbonCount_toHom n (cup 1 s) _ _).trans (numColourings_of_cupFrame h1 h2 a b))

/-- The numbers of colourings are equal if they are so for colours of the two factors. -/
theorem ribbonCount_eq_of_append {f g : u ⊗ w ⟶ v ⊗ z} (h : ∀ x x' y y' : List S,
    x.length = List.length u → y.length = List.length v →
      ribbonCount n f (x ++ x') (y ++ y') = ribbonCount n g (x ++ x') (y ++ y')) (x y : List S) :
    ribbonCount n f x y = ribbonCount n g x y := by
  have hl : ∀ v w : RibbonCat, List.length (v ⊗ w : RibbonCat) = List.length v + List.length w :=
    fun _ _ => List.length_append
  by_cases hxy : x.length = List.length (u ⊗ w : RibbonCat) ∧
      y.length = List.length (v ⊗ z : RibbonCat)
  · have h1 := hl u w
    have h2 := hl v z
    have h3 := h (x.take (List.length u)) (x.drop (List.length u)) (y.take (List.length v))
      (y.drop (List.length v)) (by simp [hxy, h1]) (by simp [hxy, h2])
    rwa [List.take_append_drop, List.take_append_drop] at h3
  · rw [of_not_not fun h => hxy (length_eq_of_ribbonCount_ne_zero n h),
      of_not_not fun h => hxy (length_eq_of_ribbonCount_ne_zero n h)]

/-- The opposite crossing exchanges the colours too. -/
theorem ribbonCount_flip [Finite S] (s t : Bool) (x y : List S) :
    ribbonCount n (RibbonCat.X s t).hom x y = ribbonCount n (RibbonCat.X t s).inv x y := by
  classical
  by_cases hxy : x.length = 2 ∧ y.length = 2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hxy.1
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 hxy.2
    have h1 := ribbonCount_comp n (RibbonCat.X t s).inv (RibbonCat.X t s).hom [a, b] [d, c]
    rw [finsum_eq_single _ [c, d] fun y hy => ?_, ribbonCount_X, if_pos rfl, mul_one,
      (RibbonCat.X t s).inv_hom_id, ribbonCount_id n (x := [a, b]) rfl] at h1
    · rw [← h1, ribbonCount_X]
      refine if_congr ?_ rfl rfl
      simp [and_comm, eq_comm]
    · by_contra h2
      obtain ⟨a', b', rfl⟩ := List.length_eq_two.1
        (length_eq_of_ribbonCount_ne_zero n (right_ne_zero_of_mul h2)).1
      have h3 := right_ne_zero_of_mul h2
      rw [ribbonCount_X] at h3
      have h4 := (ite_ne_right_iff.1 h3).1
      simp only [List.cons.injEq, and_true] at h4
      exact hy (by rw [h4.1, h4.2])
  · rw [of_not_not fun h => hxy (length_eq_of_ribbonCount_ne_zero n h),
      of_not_not fun h => hxy (length_eq_of_ribbonCount_ne_zero n h)]

/-- Colourings do not tell a crossing from the opposite one. -/
theorem ribbonCount_congr [Finite S] {f g : v ⟶ w}
    (h : MonoidalQuotient.Closure SymCat.Flip f g) (x y : List S) :
    ribbonCount n f x y = ribbonCount n g x y := by
  induction h generalizing x y with
  | of h =>
    obtain ⟨s, t⟩ := h
    exact ribbonCount_flip n s t x y
  | whiskerLeft X h ih =>
    refine ribbonCount_eq_of_append n (fun x x' y y' hx hy => ?_) x y
    rw [← id_tensorHom, ← id_tensorHom, ribbonCount_tensorHom n _ _ hx hy,
      ribbonCount_tensorHom n _ _ hx hy, ih]
  | whiskerRight Z h ih =>
    refine ribbonCount_eq_of_append n (fun x x' y y' hx hy => ?_) x y
    rw [← tensorHom_id, ← tensorHom_id, ribbonCount_tensorHom n _ _ hx hy,
      ribbonCount_tensorHom n _ _ hx hy, ih]
  | comp_left f h ih => simp only [ribbonCount_comp, ih]
  | comp_right g h ih => simp only [ribbonCount_comp, ih]

end Ribbon

section Symmetric

variable [Finite S] {u v w z : SymCat}

/-- The numbers of colourings of a morphism of the presented symmetric category, as a framed tangle
with `n` more depths than dimension three. -/
def symCount (f : v ⟶ w) (x y : List S) : ℕ :=
  Quot.lift (fun f : v.as ⟶ w.as => ribbonCount n f x y) (fun _ _ h => ribbonCount_congr n h x y) f

theorem length_eq_of_symCount_ne_zero {f : v ⟶ w} {x y : List S} (h : symCount n f x y ≠ 0) :
    x.length = List.length v ∧ y.length = List.length w := by
  induction f using MonoidalQuotient.hom_induction with
  | h f => exact length_eq_of_ribbonCount_ne_zero n h

theorem symCount_comp (f : u ⟶ v) (g : v ⟶ w) (x z : List S) :
    symCount n (f ≫ g) x z = ∑ᶠ y, symCount n f x y * symCount n g y z := by
  induction f using MonoidalQuotient.hom_induction with
  | h f =>
    induction g using MonoidalQuotient.hom_induction with
    | h g => exact ribbonCount_comp n f g x z

theorem symCount_tensorHom (f : u ⟶ v) (g : w ⟶ z) {x x' y y' : List S}
    (hx : x.length = List.length u) (hy : y.length = List.length v) :
    symCount n (f ⊗ₘ g) (x ++ x') (y ++ y') = symCount n f x y * symCount n g x' y' := by
  induction f using MonoidalQuotient.hom_induction with
  | h f =>
    induction g using MonoidalQuotient.hom_induction with
    | h g =>
      exact (congrArg (fun h => symCount n h (x ++ x') (y ++ y'))
        (MonoidalQuotient.functor_map_tensorHom SymCat.Flip f g).symm).trans
          (ribbonCount_tensorHom n f g hx hy)

theorem symCount_id {x : List S} (hx : x.length = List.length v) (y : List S)
    [Decidable (x = y)] : symCount n (𝟙 v) x y = if x = y then 1 else 0 :=
  ribbonCount_id n hx y

theorem length_obj : ∀ u : List Bool, List.length (SymCat.strands.obj u) = u.length
  | [] => rfl
  | _ :: u => congrArg (· + 1) (length_obj u)

/-- The rules for the numbers of colourings of the morphisms between words. -/
def counts : SymCat.Counts S where
  count f := symCount n f
  length_eq {u v} f x y h := by
    rw [← length_obj u, ← length_obj v]
    exact length_eq_of_symCount_ne_zero n h
  count_id {u} x hx y _ := symCount_id n (hx.trans (length_obj u).symm) y
  count_comp f g := symCount_comp n f g
  count_whiskerLeft s {u v} f a b x y _ := by
    classical
    have h := symCount_tensorHom n (𝟙 (SymCat.pt s)) f (x := [a]) (x' := x) (y := [b]) (y' := y)
      rfl rfl
    rw [id_tensorHom] at h
    refine h.trans ?_
    rw [symCount_id n (x := [a]) rfl]
    by_cases hab : a = b <;> simp [hab]
  count_exch s t {u} a b x hx y _ := by
    classical
    let f := SymmetricStrands.exch (SymCat.pt s) (SymCat.pt t) (SymCat.strands.obj u)
    have h1 : f = (SymCat.proj.map (RibbonCat.X s t).hom ⊗ₘ 𝟙 (SymCat.strands.obj u) :) := by
      rw [tensorHom_id, ← SymCat.braiding_pt_pt]
      exact (Category.id_comp _).trans (Category.comp_id _)
    have h2 : y.length ≠ u.length + 2 → symCount n f (a :: b :: x) y = 0 := fun h => of_not_not
      fun h' => h ((length_eq_of_symCount_ne_zero n h').2.trans (length_obj (t :: s :: u)))
    match y with
    | [] => exact (h2 (by simp)).trans (if_neg (by simp)).symm
    | [_] => exact (h2 (by simp)).trans (if_neg (by simp)).symm
    | c :: d :: y =>
      refine (congrArg (fun f => symCount n f (a :: b :: x) (c :: d :: y)) h1).trans
        ((symCount_tensorHom n _ _ (x := [a, b]) (y := [c, d]) rfl rfl).trans ?_)
      have h3 : symCount n (SymCat.proj.map (RibbonCat.X s t).hom) [a, b] [c, d] =
          if [c, d] = [b, a] then 1 else 0 := ribbonCount_X n s t a b [c, d]
      rw [h3, symCount_id n (hx.trans (length_obj u).symm)]
      by_cases hc : c = b <;> by_cases hd : d = a <;> by_cases hy : x = y <;>
        simp [hc, hd, hy, eq_comm]
  count_front {s t} h {u} x hx a b y _ := by
    classical
    have h1 : ∀ c : 𝟙_ SymCat ⟶ SymCat.pt s ⊗ SymCat.pt t,
        SymmetricStrands.front c (SymCat.strands.obj u) =
          (c ⊗ₘ 𝟙 (SymCat.strands.obj u) :) := fun c => by
      rw [tensorHom_id]
      exact (Category.id_comp _).trans (Category.comp_id _)
    have h2 : symCount n (SymCat.strands.cup h) [] [a, b] =
        if b = (bif s then (1 : ℤˣ) else -1) • a then 1 else 0 := by
      cases s <;> cases t
      · exact absurd rfl h
      · exact ribbonCount_cup n false a b
      · exact ribbonCount_cup n true a b
      · exact absurd rfl h
    refine (congrArg (fun f => symCount n f x (a :: b :: y)) (h1 (SymCat.strands.cup h))).trans
      ((symCount_tensorHom n _ _ (x := []) (y := [a, b]) rfl rfl).trans ((congrArg₂ (· * ·) h2
        (symCount_id n (hx.trans (length_obj u).symm) y)).trans ?_))
    by_cases hc : b = (bif s then (1 : ℤˣ) else -1) • a <;> by_cases hy : x = y <;>
      simp [hc, hy, eq_comm]

end Symmetric

end FieldTheoryResults.FramedCurves
