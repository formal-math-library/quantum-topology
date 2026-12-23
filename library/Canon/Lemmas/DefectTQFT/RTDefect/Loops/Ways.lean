/-
Braids of a row that is visited by a strand.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Visits
import Canon.Lemmas.DefectTQFT.RTDefect.SphereKernel

/-!
# Ways of a strand around a row

A strand `A` from the left can go around the objects of a row along a word in the free group of the
loops around them.  A braid of the row carries such ways as Artin's representation says.  If the
strand is joined to one of the objects, the braid carries the object to another place, and the
strand follows it.

## Main definitions

* `DefectTQFT.RTDefect.goAlong A l x`: the strand `A` goes along the way `x`.

## Main results

* `DefectTQFT.RTDefect.goAlong_braidMor`: braids carry ways.
* `DefectTQFT.RTDefect.visit_braidMor`: braids carry strands that visit one of the objects.
-/

open CategoryTheory MonoidalCategory Anyon Published3.closedBraidLongitude
open Braid (BraidGroup artinRepresentation)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A A' : C} {n : ℕ}

/-- The strand `A` comes from the left behind a row to the place `p`, goes once around the object
there and returns. -/
def loopAround (A : C) (l : List C) (p : ℕ) : A ⊗ chargeTensor l ≅ A ⊗ chargeTensor l where
  hom := visit (fun X => (roundOne A X).hom) l p
  inv := visit (fun X => (roundOne A X).inv) l p
  hom_inv_id := by simp [← visit_comp, visit_id]
  inv_hom_id := by simp [← visit_comp, visit_id]

/-- The ways of a strand, followed back, as a homomorphism. -/
private def wayHom (A : C) (n : ℕ) (l : List C) : FreeGroup (Fin n) →* Aut (A ⊗ chargeTensor l) :=
  FreeGroup.lift fun j => show Aut _ from (loopAround A l j).symm

/-- The strand `A` goes along the way `x` around the objects of a row. -/
def goAlong (A : C) (l : List C) (x : FreeGroup (Fin n)) :
    A ⊗ chargeTensor l ≅ A ⊗ chargeTensor l :=
  wayHom A n l x⁻¹

variable {l : List C}

theorem goAlong_one : goAlong A l (1 : FreeGroup (Fin n)) = Iso.refl _ := by
  rw [goAlong, inv_one]
  exact map_one (wayHom A n l)

theorem goAlong_mul (x y : FreeGroup (Fin n)) :
    goAlong A l (x * y) = goAlong A l x ≪≫ goAlong A l y := by
  rw [goAlong, mul_inv_rev]
  exact map_mul (wayHom A n l) y⁻¹ x⁻¹

theorem goAlong_inv (x : FreeGroup (Fin n)) : goAlong A l x⁻¹ = (goAlong A l x).symm :=
  map_inv (wayHom A n l) x⁻¹

theorem goAlong_of (j : Fin n) : goAlong A l (FreeGroup.of j) = loopAround A l j :=
  (map_inv (wayHom A n l) (FreeGroup.of j)).trans (congrArg Iso.symm
    (show wayHom A n l (FreeGroup.of j) = (loopAround A l j).symm from FreeGroup.lift_apply_of))

/-- The braid `β` carries the strands that visit a row. -/
private def Carries (β : BraidGroup n) : Prop :=
  ∀ (V W : Fin n → C) (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (A A' : C)
    (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) (p : Fin n),
    visit f (List.ofFn V) p ≫ A' ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (strand β p)).hom ≫
        visit f (List.ofFn W) (BraidGroup.toPerm n β p) ≫
          (goAlong A' (List.ofFn W) (strand β p)).inv

private theorem Carries.hom {β : BraidGroup n} (hβ : Carries (C := C) β) (V W : Fin n → C)
    (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (A : C) (x : FreeGroup (Fin n)) :
    (goAlong A (List.ofFn V) x).hom ≫ A ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (artinRepresentation n β x)).hom := by
  have hinv {x : FreeGroup (Fin n)} (hx : (goAlong A (List.ofFn V) x).hom ≫ A ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (artinRepresentation n β x)).hom) :
      (goAlong A (List.ofFn V) x⁻¹).hom ≫ A ◁ braidMor β V W h =
        A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (artinRepresentation n β x⁻¹)).hom := by
    rw [map_inv, goAlong_inv, goAlong_inv, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq,
      ← Category.assoc, Iso.eq_comp_inv, hx]
  induction x using FreeGroup.induction_on with
  | C1 => rw [map_one, goAlong_one, goAlong_one]; simp
  | of p =>
    rw [artinRepresentation_of_strand, goAlong_mul, goAlong_mul, goAlong_inv, goAlong_of,
      goAlong_of, Iso.trans_hom, Iso.trans_hom, Category.assoc]
    exact hβ V W h A A _ p
  | inv_of p hp => exact hinv hp
  | mul x y hx hy =>
    rw [map_mul, goAlong_mul, goAlong_mul, Iso.trans_hom, Iso.trans_hom, Category.assoc, hy,
      reassoc_of% hx]

private theorem Carries.inv {β : BraidGroup n} (hβ : Carries (C := C) β) (V W : Fin n → C)
    (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (A : C) (x : FreeGroup (Fin n)) :
    (goAlong A (List.ofFn V) x).inv ≫ A ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (artinRepresentation n β x)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (hβ.hom V W h A x).symm

private theorem carries (β : BraidGroup n) : Carries (C := C) β := by
  induction β using BraidGroup.induction_σ with
  | one =>
    intro V W h A A' f p
    obtain rfl : W = V := funext fun i => by simpa using h i
    rw [braidMor_one, strand_one, goAlong_one, goAlong_one]
    simp
  | gen i =>
    intro V W h A A' f p
    obtain ⟨e, he⟩ := braidMor_σ i V W h
    have hp : (BraidGroup.toPerm n (BraidGroup.σ i) p).val = Equiv.swap i.val (i + 1) p := by
      rw [show BraidGroup.toPerm n (BraidGroup.σ i) = BraidGroup.adjSwap n i from
        BraidGroup.lift_σ _ _ _ i]
      simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    have hi : i.val + 1 < (List.ofFn V).length := by simp; omega
    have key {l : List C} (e : swapAt i.val (List.ofFn V) = l) : visit f (List.ofFn V) p ≫
        A' ◁ ((crossAt i.val (List.ofFn V)).hom ≫ eqToHom (congrArg chargeTensor e)) =
          A ◁ ((crossAt i.val (List.ofFn V)).hom ≫ eqToHom (congrArg chargeTensor e)) ≫
            (goAlong A l (if p.val = i.val then FreeGroup.of p else 1)).hom ≫
              visit f l (Equiv.swap i.val (i + 1) p) ≫
                (goAlong A' l (if p.val = i.val then FreeGroup.of p else 1)).inv := by
      subst e
      rw [eqToHom_refl, Category.comp_id]
      split_ifs with hpi
      · rw [goAlong_of, goAlong_of, hpi, Equiv.swap_apply_left]
        exact visit_crossAt_self f i _ hi
      · rw [goAlong_one, goAlong_one, visit_crossAt f i _ hi p hpi]
        simp
    rw [he, strand_eq (isStrandLongitude_σ i p), hp]
    exact key e
  | mul a b ha hb =>
    intro V W h A A' f p
    have hU : ∀ i, W (BraidGroup.toPerm n a (BraidGroup.toPerm n b i)) = V i := by simpa using h
    have h₁ := hb V (fun j => W (BraidGroup.toPerm n a j)) hU A A' f p
    have h₂ := ha (fun j => W (BraidGroup.toPerm n a j)) W (fun _ => rfl) A A' f
      (BraidGroup.toPerm n b p)
    rw [braidMor_mul a b V (fun j => W (BraidGroup.toPerm n a j)) W hU fun i => rfl,
      MonoidalCategory.whiskerLeft_comp, reassoc_of% h₁, ha.inv, reassoc_of% h₂,
      reassoc_of% ha.hom, strand_mul, goAlong_mul, goAlong_mul, map_mul]
    simp
  | inv a ha =>
    intro V W h A A' f p
    obtain ⟨q, rfl⟩ := (BraidGroup.toPerm n a).surjective p
    have h' : ∀ i, V (BraidGroup.toPerm n a i) = W i := fun i => by
      simpa using (h (BraidGroup.toPerm n a i)).symm
    have hx : artinRepresentation n a (artinRepresentation n a⁻¹ (strand a q)) = strand a q := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have h₁ := ha W V h' A A' f q
    have h₂ (A : C) := ha.hom W V h' A (artinRepresentation n a⁻¹ (strand a q))
    have hK (A : C) : A ◁ braidMor a⁻¹ V W h ≫ A ◁ braidMor a W V h' = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, braidMor_inv_comp, whiskerLeft_id]
    have hK' (A : C) : A ◁ braidMor a W V h' ≫ A ◁ braidMor a⁻¹ V W h = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, braidMor_comp_inv, whiskerLeft_id]
    have : IsIso (A' ◁ braidMor a W V h') := ⟨_, hK' A', hK A'⟩
    rw [hx] at h₂
    have hq : BraidGroup.toPerm n a⁻¹ (BraidGroup.toPerm n a q) = q := by
      rw [map_inv]
      exact (BraidGroup.toPerm n a).symm_apply_apply q
    rw [strand_inv, hq, goAlong_inv, goAlong_inv, Iso.symm_hom, Iso.symm_inv,
      ← cancel_mono (A' ◁ braidMor a W V h')]
    simp only [Category.assoc]
    rw [hK, h₂, reassoc_of% h₁, Iso.inv_hom_id, ← reassoc_of% h₂ A, Iso.inv_hom_id_assoc,
      reassoc_of% hK A]

/-- **Braids carry strands that visit a row**: afterwards they go along the way of the strand that
they visit, and back. -/
theorem visit_braidMor (β : BraidGroup n) (V W : Fin n → C)
    (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) (p : Fin n) :
    visit f (List.ofFn V) p ≫ A' ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (strand β p)).hom ≫
        visit f (List.ofFn W) (BraidGroup.toPerm n β p) ≫
          (goAlong A' (List.ofFn W) (strand β p)).inv :=
  carries β V W h A A' f p

/-- Braids carry ways. -/
theorem goAlong_braidMor (β : BraidGroup n) (V W : Fin n → C)
    (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (A : C) (x : FreeGroup (Fin n)) :
    (goAlong A (List.ofFn V) x).hom ≫ A ◁ braidMor β V W h =
      A ◁ braidMor β V W h ≫ (goAlong A (List.ofFn W) (artinRepresentation n β x)).hom :=
  (carries β).hom V W h A x

end DefectTQFT.RTDefect
