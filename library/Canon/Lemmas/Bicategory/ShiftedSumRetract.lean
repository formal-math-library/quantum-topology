/-
Shifted 1-morphisms of a graded bicategory that are retracts of finite direct sums of the
members of a family.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.CategoryTheory.SumRetract

/-!
# Retracts of sums of shifted 1-morphisms

Let `B` be a graded bicategory. The category of shifted 1-morphisms from `a` to `b`, completed
by formal finite direct sums and images of idempotents, is
`Karoubi (Mat_ (Shifted.mk a ⟶ Shifted.mk b))`. A decomposition of the identity of a
1-morphism `f` of `B` as a finite sum of composites `p j ≫ q j` through 1-morphisms `g j`, with
`p j` and `q j` homogeneous of opposite degrees, exhibits every shift of `f` as a retract of a
direct sum of shifts of the `g j`. This file records that fact in the language of
`CategoryTheory.IsSumRetract`, which needs no biproducts.

* `CategoryTheory.Bicategory.isSumRetract_karOfIdem_id`: every object of the completed
  category is a retract of a finite sum of 1-morphisms.
* `CategoryTheory.Bicategory.Shifted.idemObj`: the image of a homogeneous idempotent of degree
  zero on a shifted 1-morphism.
* `CategoryTheory.Bicategory.Shifted.isSumRetract_shiftObj_of_sum_comp`: a decomposition of the
  identity of `f` through the `g j`, whiskered by 1-morphisms on both sides.
* `CategoryTheory.Bicategory.Grading.IsSumOfShifts`: a 1-morphism that is a finite sum of
  shifts of the image of an idempotent; it is stable under horizontal composition
  (`Grading.IsSumOfShifts.hcomp`).
-/

namespace CategoryTheory.Bicategory

open Bicategory Idempotents

universe w v u

section Single

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}

/-- Every object of the category of 1-morphisms completed by formal finite direct sums and
images of idempotents is a retract of a finite direct sum of 1-morphisms. -/
theorem isSumRetract_karOfIdem_id (P : Karoubi (Mat_ (a ⟶ b))) :
    IsSumRetract (fun f : a ⟶ b => karOfIdem f (𝟙 f) (Category.id_comp _)) P := by
  have hpp : ∀ x z, ∑ y, P.p x y ≫ P.p y z = P.p x z := fun x z =>
    congrFun (congrFun P.idem x) z
  refine ⟨P.X.ι, inferInstance, P.X.X, fun x => ⟨fun y _ => P.p y x, ?_⟩,
    fun x => ⟨fun _ z => P.p x z, ?_⟩, ?_⟩
  · ext y z
    change ∑ y', P.p y y' ≫ ∑ _ : PUnit, P.p y' x ≫ 𝟙 _ = P.p y x
    simp only [Fintype.sum_unique, Category.comp_id]
    exact hpp y x
  · ext y z
    change ∑ _ : PUnit, 𝟙 _ ≫ ∑ y', P.p x y' ≫ P.p y' z = P.p x z
    simp only [Fintype.sum_unique, Category.id_comp]
    exact hpp x z
  · refine Karoubi.hom_ext _ _ ?_
    rw [Karoubi.sum_hom]
    ext y z
    change (∑ x, fun y z => ∑ _ : PUnit, P.p y x ≫ P.p x z) y z = P.p y z
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Fintype.sum_unique]
    exact hpp y z

/-- Let `e` be an idempotent of a 1-morphism `f` that is a finite sum of composites
`p j ≫ e' j ≫ q j` through idempotents `e' j` of 1-morphisms `g j`. If the images of the
`e' j` are retracts of finite sums of members of a family, then so is the image of `e`. -/
theorem isSumRetract_karOfIdem {ι : Type*} {X : ι → Karoubi (Mat_ (a ⟶ b))} {κ : Type}
    [Fintype κ] {f : a ⟶ b} {e : f ⟶ f} (he : e ≫ e = e) (g : κ → (a ⟶ b))
    (e' : ∀ j, g j ⟶ g j) (he' : ∀ j, e' j ≫ e' j = e' j) (p : ∀ j, f ⟶ g j)
    (q : ∀ j, g j ⟶ f) (h : ∑ j, p j ≫ e' j ≫ q j = e)
    (hX : ∀ j, IsSumRetract X (karOfIdem (g j) (e' j) (he' j))) :
    IsSumRetract X (karOfIdem f e he) := by
  refine IsSumRetract.of_sum (fun j => karOfIdem (g j) (e' j) (he' j))
    (fun j => ⟨matOfMap (e ≫ p j ≫ e' j), ?_⟩) (fun j => ⟨matOfMap (e' j ≫ q j ≫ e), ?_⟩) ?_ hX
  · change matOfMap e ≫ matOfMap (e ≫ p j ≫ e' j) ≫ matOfMap (e' j) = matOfMap (e ≫ p j ≫ e' j)
    rw [matOfMap_comp, matOfMap_comp]
    simp only [Category.assoc, he' j, reassoc_of% he]
  · change matOfMap (e' j) ≫ matOfMap (e' j ≫ q j ≫ e) ≫ matOfMap e = matOfMap (e' j ≫ q j ≫ e)
    rw [matOfMap_comp, matOfMap_comp]
    simp only [Category.assoc, he, reassoc_of% (he' j)]
  · refine Karoubi.hom_ext _ _ ?_
    rw [Karoubi.sum_hom]
    change ∑ j, matOfMap (e ≫ p j ≫ e' j) ≫ matOfMap (e' j ≫ q j ≫ e) = matOfMap e
    have h1 : ∀ j, matOfMap (e ≫ p j ≫ e' j) ≫ matOfMap (e' j ≫ q j ≫ e) =
        matOfMap (e ≫ (p j ≫ e' j ≫ q j) ≫ e) := fun j => by
      rw [matOfMap_comp]
      simp only [Category.assoc, reassoc_of% (he' j)]
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    ext x y
    change (∑ j, fun (_ _ : PUnit) => e ≫ (p j ≫ e' j ≫ q j) ≫ e) x y = e
    rw [Finset.sum_apply, Finset.sum_apply, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h,
      he, he]

end Single

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

open Grading

namespace Shifted

/-- The image of an idempotent `e` of degree zero of the 1-morphism `f`, with the grading shift
`t`, as an object of the category of shifted 1-morphisms from `a` to `b` completed by formal
finite direct sums and images of idempotents. -/
noncomputable abbrev idemObj (f : a ⟶ b) (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e) (hd : e ∈ deg f f 0) :
    Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) :=
  karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk f t)
    ⟨e, mem_of_eq (sub_self t).symm hd⟩ (Subtype.ext he)

/-- The shifted 1-morphism `f{t}` as an object of the category of shifted 1-morphisms from `a`
to `b` completed by formal finite direct sums and images of idempotents. -/
noncomputable abbrev shiftObj (f : a ⟶ b) (t : ℤ) :
    Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) :=
  idemObj f t (𝟙 f) (Category.id_comp _) (id_mem f)

/-- Every object of the completed category of shifted 1-morphisms is a retract of a finite
direct sum of shifted 1-morphisms. -/
theorem isSumRetract_shiftObj (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))) :
    IsSumRetract (fun x : (a ⟶ b) × ℤ => shiftObj x.1 x.2) P :=
  isSumRetract_karOfIdem_id P

variable {ι : Type*} {X : ι → Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))}

/-- Let the identity of `f` be a finite sum of composites `p j ≫ e' j ≫ q j` through idempotents
`e' j` of degree zero of 1-morphisms `g j`, with `p j` homogeneous of degree `d j` and `q j` of
degree `-d j`. If the images of the `e' j` with the shifts `t - d j` are retracts of finite
sums of members of a family, then so is `f{t}`. -/
theorem isSumRetract_shiftObj_of_sum_comp_idem {κ : Type} [Fintype κ] {f : a ⟶ b} (t : ℤ)
    (g : κ → (a ⟶ b)) (d : κ → ℤ) (e' : ∀ j, g j ⟶ g j) (he' : ∀ j, e' j ≫ e' j = e' j)
    (hd' : ∀ j, e' j ∈ deg (g j) (g j) 0) (p : ∀ j, f ⟶ g j) (q : ∀ j, g j ⟶ f)
    (hp : ∀ j, p j ∈ deg f (g j) (d j)) (hq : ∀ j, q j ∈ deg (g j) f (-d j))
    (h : ∑ j, p j ≫ e' j ≫ q j = 𝟙 f)
    (hX : ∀ j, IsSumRetract X (idemObj (g j) (t - d j) (e' j) (he' j) (hd' j))) :
    IsSumRetract X (shiftObj f t) := by
  refine isSumRetract_karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) _
    (fun j => Shifted.Hom.mk (g j) (t - d j)) _ _
    (fun j => ⟨p j, mem_of_eq (by ring) (hp j)⟩) (fun j => ⟨q j, mem_of_eq (by ring) (hq j)⟩)
    (Subtype.ext ?_) hX
  refine (AddSubgroup.val_finsetSum _ _ _).trans ?_
  exact h

/-- Let the identity of `f` be a finite sum of composites `p j ≫ q j` through 1-morphisms
`g j`, with `p j` homogeneous of degree `d j` and `q j` of degree `-d j`, and let `x` and `y` be
1-morphisms composable with `f` on the two sides. If the `(x ≫ g j ≫ y){t - d j}` are retracts
of finite sums of members of a family, then so is `(x ≫ f ≫ y){t}`. -/
theorem isSumRetract_shiftObj_of_sum_comp {a' b' : B}
    {X : ι → Karoubi (Mat_ ((Shifted.mk a' : Shifted B) ⟶ Shifted.mk b'))} {κ : Type}
    [Fintype κ] (x : a' ⟶ a) (y : b ⟶ b') {f : a ⟶ b} (t : ℤ) (g : κ → (a ⟶ b)) (d : κ → ℤ)
    (p : ∀ j, f ⟶ g j) (q : ∀ j, g j ⟶ f) (hp : ∀ j, p j ∈ deg f (g j) (d j))
    (hq : ∀ j, q j ∈ deg (g j) f (-d j)) (h : ∑ j, p j ≫ q j = 𝟙 f)
    (hX : ∀ j, IsSumRetract X (shiftObj (x ≫ g j ≫ y) (t - d j))) :
    IsSumRetract X (shiftObj (x ≫ f ≫ y) t) := by
  refine isSumRetract_shiftObj_of_sum_comp_idem t (fun j => x ≫ g j ≫ y) d (fun _ => 𝟙 _)
    (fun _ => Category.id_comp _) (fun _ => id_mem _) (fun j => x ◁ p j ▷ y)
    (fun j => x ◁ q j ▷ y) (fun j => whiskerLeft_mem x (whiskerRight_mem y (hp j)))
    (fun j => whiskerLeft_mem x (whiskerRight_mem y (hq j))) ?_ hX
  simp only [Category.id_comp, ← whiskerLeft_comp, ← comp_whiskerRight]
  rw [← whiskerLeft_sum, ← sum_whiskerRight, h, id_whiskerRight, whiskerLeft_id]

/-- Let 2-morphisms `σ : f ⟶ g` and `ψ : g ⟶ f` of degree zero, `p j : f ⟶ u` of degrees `-r j`
and `q j : u ⟶ f` of degrees `r j` satisfy `σ ≫ ψ + ∑ j, p j ≫ q j = 𝟙 f` and `ψ ≫ σ = 𝟙 g`, so
that `f` is the sum of `g` and of shifts of `u`, and let `x` and `y` be 1-morphisms composable
with them on the two sides. If all the shifts of `x ≫ u ≫ y` are retracts of finite sums of
members of a family, then all the shifts of `x ≫ f ≫ y` are such retracts if and only if all
the shifts of `x ≫ g ≫ y` are. -/
theorem isSumRetract_shiftObj_iff_of_retracts {a' b' : B}
    {X : ι → Karoubi (Mat_ ((Shifted.mk a' : Shifted B) ⟶ Shifted.mk b'))} {κ : Type}
    [Fintype κ] (x : a' ⟶ a) (y : b ⟶ b') {f g u : a ⟶ b} (r : κ → ℤ) (σ : f ⟶ g) (ψ : g ⟶ f)
    (p : κ → (f ⟶ u)) (q : κ → (u ⟶ f)) (hσ : σ ∈ deg f g 0) (hψ : ψ ∈ deg g f 0)
    (hp : ∀ j, p j ∈ deg f u (-r j)) (hq : ∀ j, q j ∈ deg u f (r j))
    (h1 : σ ≫ ψ + ∑ j, p j ≫ q j = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (hu : ∀ t, IsSumRetract X (shiftObj (x ≫ u ≫ y) t)) :
    (∀ t, IsSumRetract X (shiftObj (x ≫ f ≫ y) t)) ↔
      ∀ t, IsSumRetract X (shiftObj (x ≫ g ≫ y) t) := by
  constructor
  · intro hf t
    exact isSumRetract_shiftObj_of_sum_comp x y t (fun _ : PUnit => f) (fun _ => 0)
      (fun _ => ψ) (fun _ => σ) (fun _ => hψ) (fun _ => mem_of_eq neg_zero.symm hσ)
      (by simpa using h2) fun _ => hf _
  · intro hg t
    refine isSumRetract_shiftObj_of_sum_comp x y t (fun o : Option κ => o.elim g fun _ => u)
      (fun o => o.elim 0 fun j => -r j)
      (fun o => match o with
        | none => σ
        | some j => p j)
      (fun o => match o with
        | none => ψ
        | some j => q j) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact hσ
      · exact hp j
    · rintro (_ | j)
      · exact mem_of_eq neg_zero.symm hψ
      · exact mem_of_eq (neg_neg _).symm (hq j)
    · rw [Fintype.sum_option]
      exact h1
    · rintro (_ | j)
      · exact hg _
      · exact hu _

end Shifted

namespace Grading

/-- `IsSumOfShifts f e`: the 1-morphism `f` is a finite direct sum of shifts of the image of
its 2-endomorphism `e`, in the form that the identity of `f` is a finite sum of composites
`p j ≫ e ≫ q j` in which `p j` and `q j` are homogeneous 2-endomorphisms of `f` of opposite
degrees. -/
def IsSumOfShifts (f : a ⟶ b) (e : f ⟶ f) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℤ) (p q : κ → (f ⟶ f)),
    (∀ j, p j ∈ deg f f (d j)) ∧ (∀ j, q j ∈ deg f f (-d j)) ∧ ∑ j, p j ≫ e ≫ q j = 𝟙 f

namespace IsSumOfShifts

/-- Every 1-morphism is the image of its identity. -/
theorem id (f : a ⟶ b) : IsSumOfShifts f (𝟙 f) :=
  ⟨PUnit, inferInstance, fun _ => 0, fun _ => 𝟙 f, fun _ => 𝟙 f, fun _ => id_mem f,
    fun _ => mem_of_eq neg_zero.symm (id_mem f), by simp⟩

/-- If 2-endomorphisms `proj j` and `incl j` of `f`, homogeneous of opposite degrees, satisfy
`incl j ≫ proj j' = e` for `j = j'` and `0` otherwise, and the sum of the `proj j ≫ incl j` is
the identity, then `f` is a finite direct sum of shifts of the image of `e`. -/
theorem of_orthogonal {κ : Type} [Fintype κ] [DecidableEq κ] {f : a ⟶ b} {e : f ⟶ f}
    (d : κ → ℤ) (proj incl : κ → (f ⟶ f)) (hp : ∀ j, proj j ∈ deg f f (d j))
    (hi : ∀ j, incl j ∈ deg f f (-d j))
    (h₁ : ∀ j j', incl j ≫ proj j' = if j = j' then e else 0)
    (h₂ : ∑ j, proj j ≫ incl j = 𝟙 f) : IsSumOfShifts f e := by
  refine ⟨κ, inferInstance, d, proj, incl, hp, hi, ?_⟩
  have h3 : ∀ j, proj j ≫ e ≫ incl j = ∑ j', (proj j ≫ incl j) ≫ proj j' ≫ incl j' := by
    intro j
    have h4 : ∀ j', (proj j ≫ incl j) ≫ proj j' ≫ incl j' =
        if j = j' then proj j ≫ e ≫ incl j else 0 := by
      intro j'
      rw [Category.assoc, ← Category.assoc (incl j), h₁ j j']
      split_ifs with hjj
      · subst hjj
        rfl
      · simp
    rw [Finset.sum_congr rfl fun j' _ => h4 j', Finset.sum_ite_eq, if_pos (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl fun j _ => h3 j]
  simp only [← Preadditive.comp_sum, h₂, Category.comp_id]

/-- The property is carried along an equality of 1-morphisms. -/
theorem of_eq {f f' : a ⟶ b} (hff : f' = f) {e : f ⟶ f} {e' : f' ⟶ f'}
    (he : e' = eqToHom hff ≫ e ≫ eqToHom hff.symm) (h : IsSumOfShifts f e) :
    IsSumOfShifts f' e' := by
  subst hff
  obtain rfl : e' = e := by simpa using he
  exact h

/-- If `f` is a finite direct sum of shifts of the image of `e` and `g` of the image of `e'`,
then `f ≫ g` is a finite direct sum of shifts of the image of the horizontal composite of `e`
and `e'`. -/
theorem hcomp {c : B} {f : a ⟶ b} {g : b ⟶ c} {e : f ⟶ f} {e' : g ⟶ g}
    (hf : IsSumOfShifts f e) (hg : IsSumOfShifts g e') :
    IsSumOfShifts (f ≫ g) (e ▷ g ≫ f ◁ e') := by
  obtain ⟨κ, _, d, p, q, hp, hq, h⟩ := hf
  obtain ⟨κ', _, d', p', q', hp', hq', h'⟩ := hg
  refine ⟨κ × κ', inferInstance, fun j => d j.1 + d' j.2, fun j => hcomp₂B (p j.1) (p' j.2),
    fun j => hcomp₂B (q j.1) (q' j.2),
    fun j => comp_mem (whiskerRight_mem g (hp j.1)) (whiskerLeft_mem f (hp' j.2)),
    fun j => mem_of_eq (by ring)
      (comp_mem (whiskerRight_mem g (hq j.1)) (whiskerLeft_mem f (hq' j.2))), ?_⟩
  have h1 : ∀ j : κ × κ', hcomp₂B (p j.1) (p' j.2) ≫ (e ▷ g ≫ f ◁ e') ≫
      hcomp₂B (q j.1) (q' j.2) =
      hcomp₂B (p j.1 ≫ e ≫ q j.1) (p' j.2 ≫ e' ≫ q' j.2) := fun j => by
    rw [hcomp₂_comp, hcomp₂_comp]
    rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j, Fintype.sum_prod_type]
  simp only [← hcomp₂_sum_right, ← hcomp₂_sum_left, h, h', hcomp₂_idB]

/-- If `f` is a finite direct sum of shifts of the image of an idempotent `e` of degree zero,
then every shift of `f` is a retract of a finite direct sum of shifts of the image of `e`. -/
theorem isSumRetract {f : a ⟶ b} {e : f ⟶ f} (h : IsSumOfShifts f e) (he : e ≫ e = e)
    (hd : e ∈ deg f f 0) (t : ℤ) :
    IsSumRetract (fun s : ℤ => Shifted.idemObj f s e he hd) (Shifted.shiftObj f t) := by
  obtain ⟨κ, _, d, p, q, hp, hq, h⟩ := h
  exact Shifted.isSumRetract_shiftObj_of_sum_comp_idem t (fun _ => f) d (fun _ => e)
    (fun _ => he) (fun _ => hd) p q hp hq h fun j => IsSumRetract.of_mem _ (t - d j)

end IsSumOfShifts

end Grading

end Graded

end CategoryTheory.Bicategory
