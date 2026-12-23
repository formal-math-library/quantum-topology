/-
The handle, handled spiders and the closed surfaces in the bordism category.
-/
import Canon.Lemmas.Bordism.Spider

/-!
# Handles in the bordism category

In the monoidal category of closed oriented one-manifolds and classes of oriented surfaces, the
*handle* `BordismB.handle : S¹ ⟶ S¹` is the reversed pair of pants followed by the pair of pants:
the class of a torus with one incoming and one outgoing circle.  This file proves that the handle
slides through the pair of pants and through its reverse, and introduces the classes of the
connected surfaces with empty incoming end:

* `BordismB.hspider h k : ∅ ⟶ (S¹)^{⊗(k+1)}`, the class of a surface of genus `h` with `k + 1`
  outgoing circles, the disc followed by `h` handles and by the iterated reversed pair of pants;
* `BordismB.closedSurface h : ∅ ⟶ ∅`, the class of a closed surface of genus `h`, the disc
  followed by `h` handles and by the reversed disc.

## Main results

* `BordismB.whiskerLeft_handle_comp_mk_pants`, `BordismB.mk_copants_comp_handle_whiskerRight`:
  the handle slides through the pair of pants and through the reversed pair of pants.
* `BordismB.hspider_comp_hom_of_isGeometric`: a handled spider does not change when its legs are
  relabelled by an orientation-preserving diffeomorphism.
* `BordismB.hspider_succ_comp_cap`, `BordismB.hspider_zero_comp_cap`: closing the first leg by a
  reversed disc gives the handled spider with one leg less, or a closed surface.
* `BordismB.hspider_succ_comp_pants`: a pair of pants on the first two legs of a handled spider
  gives one more handle and one leg less.
* `BordismB.whiskerLeft_hspider_comp_pants`: a pair of pants on a circle and the first leg of a
  handled spider gives the handles followed by the iterated reversed pair of pants.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The handle: the class `S¹ → S¹` of a torus with one incoming and one outgoing circle, the
reversed pair of pants followed by the pair of pants. -/
def handle : circle ⟶ circle :=
  (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)

/-- The composite of `h` handles: the class `S¹ → S¹` of a surface of genus `h` with one
incoming and one outgoing circle. -/
def handlePow : ℕ → (circle ⟶ circle)
  | 0 => 𝟙 circle
  | h + 1 => handlePow h ≫ handle

/-- The composite of no handles is the identity of the circle. -/
@[simp]
theorem handlePow_zero : handlePow 0 = 𝟙 circle :=
  rfl

/-- The composite of `h + 1` handles is the composite of `h` handles followed by a handle. -/
theorem handlePow_succ (h : ℕ) : handlePow (h + 1) = handlePow h ≫ handle :=
  rfl

/-! ### Sliding the handle -/

/-- **The handle slides through the pair of pants**: a handle on the second incoming circle of
the pair of pants is a handle on its outgoing circle. -/
theorem whiskerLeft_handle_comp_mk_pants :
    (circle ◁ handle) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk pants ≫ handle := by
  have hassoc : (α_ circle circle circle).inv ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
    rw [mk_pants_whiskerRight_comp_mk_pants, Iso.inv_hom_id_assoc]
  calc (circle ◁ handle) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle)
      = (circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫
          (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
            (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
        rw [handle, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫
          (α_ circle circle circle).inv ≫
            ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle)) ≫
              (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
        rw [← hassoc]
        simp only [Category.assoc]
    _ = Hom.mk pants ≫ handle := by
        rw [← mk_pants_comp_mk_copants, Category.assoc, handle]

/-- **The handle slides through the reversed pair of pants**: a handle on the first outgoing
circle of the reversed pair of pants is a handle on its incoming circle. -/
theorem mk_copants_comp_handle_whiskerRight :
    (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (handle ▷ circle) =
      handle ≫ Hom.mk copants := by
  have hco : (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
      ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle) =
      (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫
          (α_ circle circle circle).inv := by
    rw [← Category.assoc, mk_copants_comp_whiskerLeft_mk_copants]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (handle ▷ circle)
      = ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
          ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle)) ≫
            ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) := by
        rw [handle, comp_whiskerRight, Category.assoc]
    _ = (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
          ((circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫
            (α_ circle circle circle).inv ≫
              ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle)) := by
        rw [hco]
        simp only [Category.assoc]
    _ = handle ≫ Hom.mk copants := by
        rw [← mk_pants_comp_mk_copants, ← Category.assoc, handle]

/-- The iterated handle slides through the pair of pants. -/
theorem whiskerLeft_handlePow_comp_mk_pants (h : ℕ) :
    (circle ◁ handlePow h) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      Hom.mk pants ≫ handlePow h := by
  induction h with
  | zero => rw [handlePow_zero, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  | succ h ih =>
    rw [handlePow_succ, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_handle_comp_mk_pants, ← Category.assoc, ih, Category.assoc]

/-- A handle on the first of the two circles made by the reversed pair of pants, after a class
`A → S¹ ⊔ X`, is a handle on the first circle before the reversed pair of pants. -/
theorem comp_mk_copants_comp_handle {A X : ClosedOrientedManifold 1} (s : A ⟶ circle ⊗ X) :
    (s ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom) ≫
        (handle ▷ (circle ⊗ X)) =
      (s ≫ (handle ▷ X)) ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
        (α_ circle circle X).hom := by
  have e : ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom ≫
      (handle ▷ (circle ⊗ X)) =
      (handle ▷ X) ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
        (α_ circle circle X).hom := by
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
      mk_copants_comp_handle_whiskerRight, comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [e]

/-- If a class `c : A → S¹ ⊔ X` turns a handle on its first outgoing circle into a morphism `u`
before it, then so does `c` followed by the reversed pair of pants on the first circle. -/
theorem comp_mk_copants_comp_handle_of_eq {A X : ClosedOrientedManifold 1} (c : A ⟶ circle ⊗ X)
    (u : A ⟶ A) (h : c ≫ (handle ▷ X) = u ≫ c) :
    (c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom) ≫
        (handle ▷ (circle ⊗ X)) =
      u ≫ c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom := by
  rw [comp_mk_copants_comp_handle, h, Category.assoc]

/-- The handle slides through the iterated reversed pair of pants: a handle on the first leg is
a handle on the incoming circle. -/
theorem coprodIter_comp_handle_whiskerRight : ∀ k : ℕ,
    coprodIter k ≫ (handle ▷ BraidRep.tensorPow circle k) = handle ≫ coprodIter k
  | 0 => (rightUnitor_inv_naturality handle).symm
  | k + 1 =>
    comp_mk_copants_comp_handle_of_eq (X := BraidRep.tensorPow circle k) (coprodIter k) handle
      (coprodIter_comp_handle_whiskerRight k)

/-! ### Handled spiders and closed surfaces -/

/-- The handled spider with `h` handles and `k + 1` legs: the class `∅ → (S¹)^{⊗(k+1)}` of a
connected surface of genus `h` with `k + 1` outgoing circles, the disc followed by `h` handles
and by the iterated reversed pair of pants. -/
def hspider (h k : ℕ) : 𝟙_ (ClosedOrientedManifold 1) ⟶ BraidRep.tensorPow circle (k + 1) :=
  ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) ≫ coprodIter k

/-- The class `∅ → ∅` of a closed connected surface of genus `h`: the disc followed by `h`
handles and by the reversed disc. -/
def closedSurface (h : ℕ) :
    𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1) :=
  ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) ≫
    (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))

/-- The handled spider without handles is the spider. -/
theorem hspider_zero (k : ℕ) : hspider 0 k = spider k := by
  rw [hspider, handlePow_zero, Category.comp_id, spider]

/-- The handled spider with one more leg is the handled spider followed by the reversed pair of
pants on its first leg. -/
theorem hspider_succ (h k : ℕ) : hspider h (k + 1) = hspider h k ≫
    (Hom.mk copants ▷ BraidRep.tensorPow circle k) ≫
      (α_ circle circle (BraidRep.tensorPow circle k)).hom := by
  unfold hspider
  rw [coprodIter]
  exact (Category.assoc _ _ _).symm

/-- The iterated reversed pair of pants is fixed by every automorphism of its outgoing circles
in the subgroup generated by the exchanges of two adjacent circles. -/
theorem coprodIter_comp_hom_of_mem_closure (n : ℕ) {g : Aut (BraidRep.tensorPow circle (n + 1))}
    (hg : g ∈ Subgroup.closure (Set.range (BraidRep.gen circle n))) :
    coprodIter n ≫ g.hom = coprodIter n := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact coprodIter_comp_gen n i
  | one => exact Category.comp_id _
  | mul x y _ _ ihx ihy =>
    change coprodIter n ≫ y.hom ≫ x.hom = coprodIter n
    rw [← Category.assoc, ihy, ihx]
  | inv x _ ih =>
    exact (Iso.comp_inv_eq (show BraidRep.tensorPow circle (n + 1) ≅
      BraidRep.tensorPow circle (n + 1) from x)).2 ih.symm

/-- The iterated reversed pair of pants is unchanged by relabelling its outgoing circles along
an orientation-preserving diffeomorphism of their union. -/
theorem coprodIter_comp_hom_of_isGeometric (n : ℕ)
    {π : BraidRep.tensorPow circle (n + 1) ≅ BraidRep.tensorPow circle (n + 1)}
    (hπ : IsGeometric π) : coprodIter n ≫ π.hom = coprodIter n := by
  obtain ⟨d, hd, rfl⟩ := hπ
  exact coprodIter_comp_hom_of_mem_closure n (isoOfDiffeo_mem_closure n d hd)

/-- A handled spider is unchanged by relabelling its legs along an orientation-preserving
diffeomorphism of the union of its outgoing circles. -/
theorem hspider_comp_hom_of_isGeometric (h n : ℕ)
    {π : BraidRep.tensorPow circle (n + 1) ≅ BraidRep.tensorPow circle (n + 1)}
    (hπ : IsGeometric π) : hspider h n ≫ π.hom = hspider h n := by
  rw [hspider, Category.assoc, coprodIter_comp_hom_of_isGeometric n hπ]

/-- The handled spider followed by the reversed pair of pants on its first leg is the handled
spider with one more leg, up to the associativity isomorphism. -/
theorem hspider_comp_copants (h k : ℕ) :
    hspider h k ≫ (Hom.mk copants ▷ BraidRep.tensorPow circle k) =
      hspider h (k + 1) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv :=
  (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans (hspider_succ h k).symm)

/-- The one-legged handled spider with its leg capped off is the closed surface, up to the
unitor of the empty manifold. -/
theorem hspider_zero_comp_cap (h : ℕ) :
    hspider h 0 ≫ (Hom.mk cap ▷ BraidRep.tensorPow circle 0) =
      closedSurface h ≫ (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv := by
  have e : (ρ_ circle).inv ≫ ((Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷
      𝟙_ (ClosedOrientedManifold 1)) =
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫
        (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv :=
    (rightUnitor_inv_naturality _).symm
  show (((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) ≫
      (ρ_ circle).inv) ≫ ((Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷
        𝟙_ (ClosedOrientedManifold 1)) = _
  rw [Category.assoc, e, closedSurface]
  simp only [Category.assoc]

/-- Capping off the first leg of the handled spider with `k + 2` legs gives the handled spider
with `k + 1` legs, up to the left unitor. -/
theorem hspider_succ_comp_cap (h k : ℕ) :
    hspider h (k + 1) ≫ (Hom.mk cap ▷ BraidRep.tensorPow circle (k + 1)) =
      hspider h k ≫ (λ_ (BraidRep.tensorPow circle (k + 1))).inv := by
  rw [hspider_succ]
  exact comp_mk_copants_comp_mk_cap (X := BraidRep.tensorPow circle k) (hspider h k)

/-- A handle on the first outgoing circle of a class `a ≫ c`, where the handle slides through
`c`, is a handle after `a`. -/
theorem comp_comp_handle_whiskerRight_of_eq {A X : ClosedOrientedManifold 1} (a : A ⟶ circle)
    (c : circle ⟶ circle ⊗ X) (hc : c ≫ (handle ▷ X) = handle ≫ c) :
    (a ≫ c) ≫ (handle ▷ X) = (a ≫ handle) ≫ c := by
  rw [Category.assoc, hc, Category.assoc]

/-- A handle on the first leg of a handled spider is one more handle of the spider. -/
theorem hspider_comp_handle (h k : ℕ) :
    hspider h k ≫ (handle ▷ BraidRep.tensorPow circle k) = hspider (h + 1) k := by
  have key := comp_comp_handle_whiskerRight_of_eq (X := BraidRep.tensorPow circle k)
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) (coprodIter k)
    (coprodIter_comp_handle_whiskerRight k)
  rw [Category.assoc] at key
  exact key

/-- Merging the first two legs of the handled spider with `k + 2` legs gives the handled spider
with `k + 1` legs and one more handle. -/
theorem hspider_succ_comp_pants (h k : ℕ) :
    hspider h (k + 1) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
      (Hom.mk pants ▷ BraidRep.tensorPow circle k) = hspider (h + 1) k := by
  rw [hspider_succ, ← hspider_comp_handle]
  exact comp_mk_copants_comp_mk_pants (X := BraidRep.tensorPow circle k) (hspider h k)

/-- Feeding a class `a ≫ c : ∅ → S¹ ⊔ X` into the second leg of the pair of pants, where the
pair of pants slides through `c` and `a` on the second leg of the pair of pants is the disc there
followed by `u`, gives `u` followed by `c`. -/
theorem whiskerLeft_comp_comp_pants_of_eq {X : ClosedOrientedManifold 1}
    (a : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) (c : circle ⟶ circle ⊗ X) (u : circle ⟶ circle)
    (hc : (circle ◁ c) ≫ (α_ circle circle X).inv ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ X) = Hom.mk pants ≫ c)
    (ha : (circle ◁ a) ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ u) :
    (ρ_ circle).inv ≫ (circle ◁ (a ≫ c)) ≫ (α_ circle circle X).inv ≫
        ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ X) = u ≫ c := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hc, ← Category.assoc (circle ◁ a), ha]
  simp only [Category.assoc]
  exact rightUnitor_inv_comp_whiskerLeft_mk_disc_comp_mk_pants (u ≫ c)

/-- Feeding the handled spider with `h` handles and `k + 1` legs into the second leg of the pair
of pants gives the `h` handles followed by the iterated reversed pair of pants. -/
theorem whiskerLeft_hspider_comp_pants (h k : ℕ) :
    (ρ_ circle).inv ≫ (circle ◁ hspider h k) ≫
        (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
          (Hom.mk pants ▷ BraidRep.tensorPow circle k) = handlePow h ≫ coprodIter k :=
  whiskerLeft_comp_comp_pants_of_eq (X := BraidRep.tensorPow circle k)
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) (coprodIter k)
    (handlePow h) (whiskerLeft_coprodIter_comp_pants k) (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_handlePow_comp_mk_pants])

end BordismB
