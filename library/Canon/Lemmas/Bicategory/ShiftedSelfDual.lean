/-
Self-dual shifts of local idempotents in a graded linear bicategory with a reflection.
-/
import Canon.Lemmas.Bicategory.ShiftedKrullSchmidt
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.CategoryTheory.PositiveEvaluation
import Canon.Lemmas.KTheory.KrullSchmidtTranslate

/-!
# Self-dual shifts of local idempotents

Let the 2-morphisms of a graded linear bicategory satisfy the finiteness conditions for the
Krull–Schmidt property, and let `dual` be a contravariant symmetry of degree zero of the
2-endomorphisms. If a semilinear map of the Grothendieck group for `T ↦ T⁻¹` that fixes a set of
generators sends the class of the image of `e` with the shift `t` to that of `dual e` with the
shift `-t`, then every local idempotent has a self-dual shift, and the class of this shift is
fixed.

* `CategoryTheory.Bicategory.Shifted.isLocalRing_end_idemObj`: local idempotents cut out objects
  with local endomorphisms.
* `CategoryTheory.Bicategory.Shifted.exists_iso_biproduct_isLocalRing_end`: Krull–Schmidt.
* `CategoryTheory.Bicategory.Shifted.exists_isSelfDual`: the self-dual shift.
-/

namespace CategoryTheory.Bicategory.Shifted

open Bicategory Idempotents KTheory Limits GradedPieces SplitGrothendieck

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  (k : Type*) [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- The image of an idempotent of degree zero with local corner in degree zero has local
endomorphisms, with every shift. -/
theorem isLocalRing_end_idemObj {a b : B} {D : ∀ f g : a ⟶ b, ℤ → Submodule k (f ⟶ g)}
    (hD : ∀ (f g : a ⟶ b) (n : ℤ) (x : f ⟶ g), x ∈ D f g n ↔ x ∈ Grading.deg f g n)
    {f : a ⟶ b} {e : f ⟶ f} (hloc : IsLocalIdem k D e) (t : ℤ)
    (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) :
    IsLocalRing (End (idemObj f t e he hd)) := by
  obtain ⟨-, -, hne, hl⟩ := hloc
  let P := idemObj f t e he hd
  have val : ∀ φ ψ : P ⟶ P, ((φ ≫ ψ).f PUnit.unit PUnit.unit).1 =
      (φ.f PUnit.unit PUnit.unit).1 ≫ (ψ.f PUnit.unit PUnit.unit).1 := fun φ ψ =>
    congrArg Subtype.val (Fintype.sum_unique (ι := PUnit) _)
  have ext' : ∀ φ ψ : P ⟶ P,
      (φ.f PUnit.unit PUnit.unit).1 = (ψ.f PUnit.unit PUnit.unit).1 → φ = ψ := fun φ ψ h =>
    Karoubi.hom_ext _ _ (funext fun _ => funext fun _ => Subtype.ext h)
  have val1 : ((𝟙 P : P ⟶ P).f PUnit.unit PUnit.unit).1 = e := rfl
  have corner : ∀ φ : P ⟶ P, e ≫ (φ.f PUnit.unit PUnit.unit).1 ≫ e =
      (φ.f PUnit.unit PUnit.unit).1 := fun φ => by
    conv_rhs => rw [← Category.id_comp φ, ← Category.comp_id φ, val, val, val1]
    rfl
  have inv : ∀ φ : P ⟶ P,
      (∃ y ∈ D f f 0, e ≫ y ≫ e = y ∧ (φ.f PUnit.unit PUnit.unit).1 ≫ y = e ∧
        y ≫ (φ.f PUnit.unit PUnit.unit).1 = e) → IsUnit (show End P from φ) := by
    rintro φ ⟨y, hy, hye, h1, h2⟩
    let y' : (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk f t :=
      ⟨y, Grading.mem_of_eq (sub_self t).symm ((hD _ _ _ _).1 hy)⟩
    let ψ : P ⟶ P :=
      ⟨fun _ _ => y', by
        funext _ _
        show ∑ z : PUnit, _ ≫ ∑ w : PUnit, y' ≫ _ = y'
        rw [Fintype.sum_unique, Fintype.sum_unique]
        exact Subtype.ext hye⟩
    refine isUnit_iff_exists.2 ⟨ψ, ext' _ _ ?_, ext' _ _ ?_⟩
    · exact (val ψ φ).trans h2
    · exact (val φ ψ).trans h1
  have : Nontrivial (End P) := ⟨⟨1, 0, fun h10 => hne
    (congrArg (fun φ : P ⟶ P => (φ.f PUnit.unit PUnit.unit).1) h10)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun φ => ?_
  have hmem : ((show P ⟶ P from φ).f PUnit.unit PUnit.unit).1 ∈ D f f 0 :=
    (hD _ _ _ _).2 (Grading.mem_of_eq (sub_self t) ((show P ⟶ P from φ).f _ _).2)
  have hsub : (((show P ⟶ P from (1 - φ : End P)).f PUnit.unit PUnit.unit).1 : f ⟶ f) =
      @HSub.hSub (f ⟶ f) (f ⟶ f) (f ⟶ f) _ e ((show P ⟶ P from φ).f PUnit.unit PUnit.unit).1 := by
    let ev : (P ⟶ P) →+ (f ⟶ f) :=
      { toFun := fun ψ => (ψ.f PUnit.unit PUnit.unit).1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sub ev (𝟙 P) φ
  rcases hl _ hmem (corner φ) with h | ⟨y, hy, h0, h1, h2⟩
  · exact Or.inl (inv φ h)
  · exact Or.inr (inv (1 - φ : End P) ⟨y, hy, h0, by rw [hsub]; exact h1, by rw [hsub]; exact h2⟩)

variable (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
  (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
  (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
    ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
      x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
        0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
          z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})

include hdeg hbdd hfin in
/-- Every object of the completed categories of shifted 1-morphisms is a finite direct sum of
objects with local endomorphisms. -/
theorem exists_iso_biproduct_isLocalRing_end {a b : Shifted B} (P : Karoubi (Mat_ (a ⟶ b))) :
    ∃ (n : ℕ) (S : Fin n → Karoubi (Mat_ (a ⟶ b))),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (P ≅ ⨁ S) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := Shifted.homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
  exact exists_iso_biproduct_isLocalRing_end_of_nil k
    (Shifted.exists_nil_submodule_end k hdeg hbdd fun f g n => by
      obtain ⟨S, hS⟩ := hfin f g n
      exact Grading.exists_finset_sub_mem_divisible hdeg S hS) P

include hdeg hbdd hfin in
/-- Every local idempotent has a self-dual shift, and the class of this shift is fixed. -/
theorem exists_isSelfDual {a b : B} {D : ∀ f g : a ⟶ b, ℤ → Submodule k (f ⟶ g)}
    (hD : ∀ (f g : a ⟶ b) (n : ℤ) (x : f ⟶ g), x ∈ D f g n ↔ x ∈ Grading.deg f g n)
    {f : a ⟶ b} (dual : (f ⟶ f) →+ (f ⟶ f))
    (hcomp : ∀ x y : f ⟶ f, dual (x ≫ y) = dual y ≫ dual x)
    (hinvol : ∀ x : f ⟶ f, dual (dual x) = x)
    (hmem : ∀ (n : ℤ), ∀ x ∈ D f f n, dual x ∈ D f f n)
    (r : ((SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)) →+
        ((SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)))
    (hr : ∀ (n : ℤ) x, r ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) • r x)
    (hr' : ∀ (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0)
      (he' : dual e ≫ dual e = dual e) (hd' : dual e ∈ Grading.deg f f 0),
      r (classOfShiftedIdem f t e he hd) = classOfShiftedIdem f (-t) (dual e) he' hd')
    {S : Set ((SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b))}
    (hS : Submodule.span (LaurentPolynomial ℤ) S = ⊤) (hfix : ∀ x ∈ S, r x = x)
    {e : f ⟶ f} (hloc : IsLocalIdem k D e) (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) :
    ∃ s : ℤ, IsSelfDual k D dual e s ∧
      r (classOfShiftedIdem f s e he hd) = classOfShiftedIdem f s e he hd := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := Shifted.homLinear hdeg
  have he' : dual e ≫ dual e = dual e := by rw [← hcomp, he]
  have hd' : dual e ∈ Grading.deg f f 0 := (hD _ _ _ _).1 (hmem 0 e ((hD _ _ _ _).2 hd))
  have hloc' : IsLocalIdem k D (dual e) := by
    obtain ⟨h1, -, hne, hl⟩ := hloc
    refine ⟨hmem 0 e h1, he', fun h0 => hne (by rw [← hinvol e, h0, map_zero]), fun x hx hxe => ?_⟩
    have hxe' : e ≫ dual x ≫ e = dual x := by
      conv_rhs => rw [← hxe, hcomp, hcomp, hinvol, Category.assoc]
    rcases hl _ (hmem 0 x hx) hxe' with ⟨y, hy, ha, hb, hc⟩ | ⟨y, hy, ha, hb, hc⟩
    · refine Or.inl ⟨dual y, hmem 0 y hy, ?_, ?_, ?_⟩
      · conv_rhs => rw [← ha, hcomp, hcomp, Category.assoc]
      · refine Eq.trans ?_ (congrArg dual hc)
        rw [hcomp, hinvol]
      · refine Eq.trans ?_ (congrArg dual hb)
        rw [hcomp, hinvol]
    · refine Or.inr ⟨dual y, hmem 0 y hy, ?_, ?_, ?_⟩
      · conv_rhs => rw [← ha, hcomp, hcomp, Category.assoc]
      · refine Eq.trans ?_ (congrArg dual hc)
        rw [hcomp, map_sub, hinvol]
      · refine Eq.trans ?_ (congrArg dual hb)
        rw [hcomp, map_sub, hinvol]
  have hdec : ∀ P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)),
      ∃ (n : ℕ) (S : Fin n → Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
        (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (P ≅ ⨁ S) :=
    exists_iso_biproduct_isLocalRing_end k hdeg hbdd hfin
  have hP := isLocalRing_end_idemObj k hD hloc 0 he hd
  have hP' := isLocalRing_end_idemObj k hD hloc' 0 he' hd'
  obtain ⟨y, hy⟩ := LaurentPolynomial.exists_sub_eq_smul_of_semilinear r hr hS hfix
    (classOfShiftedIdem f 0 e he hd)
  rw [hr' 0 e he hd he' hd', neg_zero] at hy
  let F : ℤ → Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) ⥤
      Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) := fun s =>
    karCompLeft (Shifted.karIdShift (Shifted.mk a) s) (Shifted.mk b)
  have : ∀ s, (F s).Additive := fun s => karCompLeft_additive _ _
  let : Module (LaurentPolynomial ℤ)
      (SplitK0 (Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)))) :=
    Linear.homModule (R := LaurentPolynomial ℤ)
      (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B))
      (SplitGrothendieck.mk (Shifted.mk b))
  have hF : ∀ (s : ℤ) (X : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) • SplitK0.of X =
        SplitK0.of ((F s).obj X) := fun s X => by
    show (laurentToCenter B (LaurentPolynomial.T s)).app
      (SplitGrothendieck.mk (Shifted.mk a)) ≫ SplitK0.of X = _
    rw [laurentToCenter_T]
    exact of_comp_of _ _
  obtain ⟨j, ⟨φ⟩⟩ := SplitK0.exists_iso_obj_two_mul F hF
    Shifted.nonempty_karComp_karIdShift_zero_iso Shifted.nonempty_karComp_karIdShift_add_iso
    hdec hP hP' hy
  have hcl : SplitK0.of (idemObj f 0 (dual e) he' hd') = SplitK0.of (idemObj f (2 * j) e he hd) := by
    rw [SplitK0.of_iso φ, ← hF]
    exact (T_smul_classOfShiftedIdem f 0 (2 * j) e he hd).trans (by rw [zero_add]; rfl)
  obtain ⟨ψ⟩ := SplitK0.nonempty_iso_of_of_eq hdec hP'
    (isLocalRing_end_idemObj k hD hloc (2 * j) he hd) hcl
  refine ⟨j, ⟨(ψ.inv.f PUnit.unit PUnit.unit).1,
    (hD _ _ _ _).2 (Grading.mem_of_eq (sub_zero _) (ψ.inv.f _ _).2),
    (ψ.hom.f PUnit.unit PUnit.unit).1,
    (hD _ _ _ _).2 (Grading.mem_of_eq (zero_sub _) (ψ.hom.f _ _).2), ?_, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val (Fintype.sum_unique (ι := PUnit) _)).symm.trans
      (congrArg (fun φ => (Karoubi.Hom.f φ PUnit.unit PUnit.unit).1) ψ.inv_hom_id)
  · exact (congrArg Subtype.val (Fintype.sum_unique (ι := PUnit) _)).symm.trans
      (congrArg (fun φ => (Karoubi.Hom.f φ PUnit.unit PUnit.unit).1) ψ.hom_inv_id)
  · calc r (classOfShiftedIdem f j e he hd)
        = classOfShiftedIdem f (-j) (dual e) he' hd' := hr' j e he hd he' hd'
      _ = (LaurentPolynomial.T (-j) : LaurentPolynomial ℤ) •
          classOfShiftedIdem f 0 (dual e) he' hd' := by
        rw [T_smul_classOfShiftedIdem, zero_add]
      _ = (LaurentPolynomial.T (-j) : LaurentPolynomial ℤ) •
          classOfShiftedIdem f (2 * j) e he hd := congrArg _ hcl
      _ = classOfShiftedIdem f j e he hd := by
        rw [T_smul_classOfShiftedIdem, show 2 * j + -j = j by ring]

end CategoryTheory.Bicategory.Shifted
