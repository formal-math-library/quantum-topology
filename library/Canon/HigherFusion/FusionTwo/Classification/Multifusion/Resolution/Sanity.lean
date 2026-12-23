import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Resolution
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Lifting
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid

/-!
# Tests for the standard resolution

* Every object is the value of a word, every 1-morphism between the values of two words is that of
  a 1-morphism between the words, and the functor of values is bijective on 2-morphisms.
* The resolution is free: the unit is no tensor product of other objects, an identity is no
  composite of other 1-morphisms, a tensor product of words with one letter is no such word, and
  neither a composite of generating 1-morphisms nor a tensor product of one with a letter is a
  generating 1-morphism.
* The resolution is cofibrant: strict functors out of it lift along each strict functor that is
  surjective on objects and on 1-morphisms and fully faithful on 2-morphisms.
* Strict functors out of the resolution are weak functors: each extends to one strict functor
  between the resolutions that preserves generators.
* The Gray category with one object, one 1-morphism and the scalars as 2-morphisms has the natural
  numbers as the words of its resolution.
-/

namespace HigherFusion.ResolutionSanity

open CategoryTheory Bicategory LinearGrayCat Quiver

universe w u

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι)
  {D' : LinearGrayCat.{w, u} k ι} {i j l : ι}

theorem exists_obj_eq (a : D.hom i j) :
    ∃ x : D.resolution.left.hom i j, Functor.obj D.counit i j x = a :=
  ⟨of a, rfl⟩

theorem exists_map_obj_eq (x y : D.resolution.left.hom i j)
    (p : Functor.obj D.counit i j x ⟶ Functor.obj D.counit i j y) :
    ∃ f : x ⟶ y, ((Functor.fn D.counit i j).map x y).obj f = p :=
  ⟨gen p, rfl⟩

theorem bijective_map {x y : D.resolution.left.hom i j} (f g : x ⟶ y) :
    Function.Bijective (((Functor.fn D.counit i j).map x y).map (X := f) (Y := g)) :=
  Function.bijective_id

variable {D}

theorem eq_unit_of_tensor_eq_unit {x y : D.resolution.left.hom i i}
    (h : D.resolution.left.tensor x y = D.resolution.left.unit i) :
    x = D.resolution.left.unit i := by
  have h' : (x : D.Word i i).letters.length + (y : D.Word i i).letters.length = 0 :=
    (Quiver.Path.length_comp _ _).symm.trans
      (congrArg (fun w : D.Word i i => w.letters.length) h)
  exact Word.ext (Quiver.Path.eq_nil_of_length_zero _ (Nat.add_eq_zero_iff.1 h').1)

theorem eq_of_comp_eq_id {x y : D.resolution.left.hom i j} {f : x ⟶ y} {g : y ⟶ x}
    (h : f ≫ g = 𝟙 x) : x = y := by
  have h' := congrArg (fun t : Word.Hom x x => t.2.1) h
  have hf := f.2.2
  rw [(List.append_eq_nil_iff.1 h').1] at hf
  exact hf.1

theorem eq_id_of_comp_eq_id {x : D.resolution.left.hom i j} {f g : x ⟶ x} (h : f ≫ g = 𝟙 x) :
    f = 𝟙 x :=
  Word.Hom.ext (List.append_eq_nil_iff.1 (congrArg (fun t : Word.Hom x x => t.2.1) h)).1

theorem tensor_of_ne (a : D.hom i j) (b : D.hom j l) :
    D.resolution.left.tensor (of a) (of b) ≠ of (D.tensor a b) := fun h =>
  absurd (show 2 = 1 from congrArg (fun w : D.Word i l => w.letters.length) h) (by decide)

theorem gen_comp_gen_ne {a b c : D.hom i j} (f : a ⟶ b) (g : b ⟶ c) :
    (gen f : of a ⟶ of b) ≫ (gen g : of b ⟶ of c) ≠ gen (f ≫ g) := fun h =>
  absurd (show 2 = 1 from congrArg (fun t : Word.Hom (of a) (of c) => t.2.1.length) h) (by decide)

theorem left_map_gen_ne (c : D.hom i j) {a b : D.hom j l} (f : a ⟶ b) :
    ((D.resolution.left.left (of c)).map _ _).obj (gen f : of a ⟶ of b) ≠
      gen (x := D.resolution.left.tensor (of c) (of a))
        (y := D.resolution.left.tensor (of c) (of b))
        (((D.left c).map a b).obj f) := fun h =>
  let before (s : D.Step i l) : ℕ := s.2.2.1.letters.length
  absurd (show [1] = [0] from congrArg (fun t : Word.Hom ((of c : D.Word i j).append (of a))
    ((of c : D.Word i j).append (of b)) => t.2.1.map before) h) (by decide)

theorem right_map_gen_ne (c : D.hom j l) {a b : D.hom i j} (f : a ⟶ b) :
    ((D.resolution.left.right (of c)).map _ _).obj (gen f : of a ⟶ of b) ≠
      gen (x := D.resolution.left.tensor (of a) (of c))
        (y := D.resolution.left.tensor (of b) (of c))
        (((D.right c).map a b).obj f) := fun h =>
  let after (s : D.Step i l) : ℕ := s.2.2.2.1.letters.length
  absurd (show [1] = [0] from congrArg (fun t : Word.Hom ((of a : D.Word i j).append (of c))
    ((of b : D.Word i j).append (of c)) => t.2.1.map after) h) (by decide)

theorem exists_lift {P : LinearGrayCat.{w, u} k ι} (p : P ⟶ D')
    (h₀ : ∀ i j, Function.Surjective (Functor.obj p i j))
    (h₁ : ∀ i j x y, Function.Surjective ((Functor.fn p i j).map x y).obj)
    (h₂ : ∀ i j x y, ((Functor.fn p i j).map x y).Full ∧ ((Functor.fn p i j).map x y).Faithful)
    (F : D.resolution.left ⟶ D') : ∃ G : D.resolution.left ⟶ P, G ≫ p = F :=
  have := fun i j x y => (h₂ i j x y).1
  have := fun i j x y => (h₂ i j x y).2
  LinearGrayCat.exists_lift p h₀ h₁ F

theorem existsUnique_preservesGenerators (F : D.resolution.left ⟶ D') :
    ∃! G : D.resolution.left ⟶ D'.resolution.left, PreservesGenerators G ∧ G ≫ D'.counit = F :=
  ⟨_, ⟨(weakFunctorEquiv.symm F).2, weakFunctorEquiv.apply_symm_apply F⟩, fun G ⟨hG, h⟩ =>
    congrArg Subtype.val (weakFunctorEquiv.eq_symm_apply (y := ⟨G, hG⟩).2 h)⟩

/-- The Gray category with one object, one 1-morphism and the scalars as 2-morphisms. -/
abbrev line : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit PUnit (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    fun _ _ _ => (mul_one 1).symm

theorem path_ext {i j : line.Ob} {p q : Path i j} (h : p.length = q.length) : p = q := by
  induction p with
  | nil => exact (Path.eq_nil_of_length_zero q h.symm).symm
  | @cons l j p a ih =>
    cases q with
    | nil => cases h
    | @cons l' _ q b =>
      obtain rfl : l = l' := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg₂ Path.cons (ih (Nat.succ_injective h))
        (rfl : (⟨a.pt⟩ : ScalarTwoCat ℚ PUnit PUnit) = ⟨b.pt⟩)

theorem bijective_length :
    Function.Bijective fun x : line.resolution.left.hom 0 0 =>
      (x : line.Word 0 0).letters.length := by
  refine ⟨fun x y h => Word.ext (path_ext h), fun n => ?_⟩
  induction n with
  | zero => exact ⟨line.resolution.left.unit 0, rfl⟩
  | succ n ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨line.resolution.left.tensor x (of (line.unit 0)), rfl⟩

end HigherFusion.ResolutionSanity
