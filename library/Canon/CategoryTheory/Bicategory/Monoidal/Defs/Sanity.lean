import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.Lemmas.Bicategory.MonoidBicat
import Canon.Lemmas.Bicategory.OrderedMonoidGray
import Canon.Lemmas.Bicategory.Examples
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the core of a bicategory and for its adjunctible part

The core (`UnderlyingTwoGroupoid`) is tested by what it keeps (every equivalence, every invertible
2-morphism between equivalences), by what its morphisms are (every 1-morphism has an inverse in
the core, every 2-morphism is invertible), on a category seen as a bicategory (the core is the
maximal subgroupoid), on the monotone maps of `ℕ` (an adjunction is not an equivalence) and on
the integers as 2-morphisms (the 2-morphisms of the core are the units).

The adjunctible part `B^adj` (`MaxAdjointSubbicategory`) is tested by its defining property
(every 1-morphism has both adjoints in `B^adj`), by its maximality, by the equivalences, which
lie in it, and on the monotone maps of `ℕ`, where doubling has both adjoints and is not in
`B^adj`.

Classes of 1-morphisms and their subbicategories are tested on `B^(1)`, the class of the
1-morphisms with both adjoints: doubling is in it and a constant map is not. A class holds the
identities and need not hold the inverse of an equivalence that it holds; its subbicategory keeps
the 2-morphisms that are not invertible and need not have every 1-morphism isomorphic to one that it
has. For a category seen as a bicategory they are Mathlib's multiplicative properties of morphisms
and its wide subcategories.
-/

namespace CategoryTheory.Bicategory.DefsSanity

open CategoryTheory Bicategory OrderedMonoidGray

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction between the underlying 1-morphisms of two 1-morphisms of a subbicategory that
keeps all 2-morphisms is an adjunction in the subbicategory. -/
def wideAdjunction {P : OneCellPredicate B} {a b : PredicateSubbicategory P} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f.1 ⊣ g.1) : f ⊣ g :=
  ⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩

/-- An adjunction in a subbicategory that keeps all 2-morphisms is an adjunction of the
underlying 1-morphisms. -/
def adjunctionOfWide {P : OneCellPredicate B} {a b : PredicateSubbicategory P} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) : f.1 ⊣ g.1 :=
  ⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩

/-- Every 1-morphism of the core is an equivalence in the core: it has an inverse there, up to
2-morphisms of the core. -/
theorem exists_inverse_of_underlyingTwoGroupoid {a b : UnderlyingTwoGroupoid B} (f : a ⟶ b) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := f.of.2
  refine ⟨⟨⟨g, f.of.1, ⟨ε.symm⟩, ⟨η.symm⟩⟩⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact Core.isoMk (PredicateSubbicategory.isoMk η)
  · exact Core.isoMk (PredicateSubbicategory.isoMk ε)

/-- Every 2-morphism of the core is invertible. -/
theorem isIso_of_underlyingTwoGroupoid {a b : UnderlyingTwoGroupoid B} {f g : a ⟶ b}
    (η : f ⟶ g) : IsIso η :=
  inferInstance

/-- Every equivalence of `B` is a 1-morphism of the core. -/
theorem exists_underlyingTwoGroupoid_of_equivalence {a b : UnderlyingTwoGroupoid B}
    (e : a.as.as ≌ b.as.as) : ∃ f : a ⟶ b, f.of.1 = e.hom :=
  ⟨⟨⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩, rfl⟩

/-- Every invertible 2-morphism of `B` between 1-morphisms of the core is a 2-morphism of the
core. -/
theorem exists_twoCell_underlyingTwoGroupoid_of_iso {a b : UnderlyingTwoGroupoid B}
    {f g : a ⟶ b} (e : f.of.1 ≅ g.of.1) : ∃ η : f ⟶ g, η.iso.hom = e.hom :=
  ⟨⟨PredicateSubbicategory.isoMk e⟩, rfl⟩

/-- Every 1-morphism of `B^adj` has a left adjoint and a right adjoint in `B^adj`. -/
theorem exists_adjoints_of_maxAdjointSubbicategory {a b : MaxAdjointSubbicategory B}
    (f : a ⟶ b) : ∃ l r : b ⟶ a, Nonempty (l ⊣ f) ∧ Nonempty (f ⊣ r) := by
  obtain ⟨f, s, t, rfl, h⟩ := f
  refine ⟨⟨t 0, fun n => t n, fun n => s (n - 1), rfl, fun n => ⟨?_, ?_⟩⟩,
    ⟨t (0 + 1), fun n => t (n + 1), fun n => s n, rfl, fun n => ⟨(h n).2, (h (n + 1)).1⟩⟩,
    ⟨wideAdjunction (h 0).1.some⟩, ⟨wideAdjunction (h 0).2.some⟩⟩
  · have h1 := (h (n - 1)).2
    rwa [sub_add_cancel] at h1
  · show Nonempty (t n ⊣ s (n + 1 - 1))
    rw [add_sub_cancel_right]
    exact (h n).1

/-- `B^adj` is the largest subbicategory in which every 1-morphism has both adjoints: if every
1-morphism of the subbicategory on a class `P` of 1-morphisms of `B` has a left and a right
adjoint in that subbicategory, then the 1-morphisms in `P` are 1-morphisms of `B^adj`. -/
theorem exists_maxAdjointSubbicategory_of_adjoints (P : OneCellPredicate B)
    (hP : ∀ {a b : PredicateSubbicategory P} (f : a ⟶ b),
      ∃ l r : b ⟶ a, Nonempty (l ⊣ f) ∧ Nonempty (f ⊣ r))
    {a b : MaxAdjointSubbicategory B} (f : a.as ⟶ b.as) (hf : P.mem f) :
    ∃ f' : a ⟶ b, f'.1 = f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have hP' : ∀ (x y : PredicateSubbicategory P) (g : x ⟶ y),
      ∃ l r : y ⟶ x, Nonempty (l ⊣ g) ∧ Nonempty (g ⊣ r) := fun _ _ g => hP g
  choose L R hL hR using hP'
  let x : PredicateSubbicategory P := ⟨a⟩
  let y : PredicateSubbicategory P := ⟨b⟩
  let u : ℕ → (x ⟶ y) := fun k => Nat.rec ⟨f, hf⟩ (fun _ g => R y x (R x y g)) k
  let d : ℕ → (x ⟶ y) := fun k => Nat.rec ⟨f, hf⟩ (fun _ g => L y x (L x y g)) k
  let s : ℤ → (a ⟶ b) := fun n =>
    match n with
    | Int.ofNat k => (u k).1
    | Int.negSucc k => (d (k + 1)).1
  let t : ℤ → (b ⟶ a) := fun n =>
    match n with
    | Int.ofNat 0 => (L x y (d 0)).1
    | Int.ofNat (k + 1) => (R x y (u k)).1
    | Int.negSucc k => (L x y (d (k + 1))).1
  refine ⟨⟨f, s, t, rfl, fun n => ?_⟩, rfl⟩
  rcases n with (_ | k) | (_ | k)
  · exact ⟨⟨adjunctionOfWide (hL x y (d 0)).some⟩, ⟨adjunctionOfWide (hR x y (u 0)).some⟩⟩
  · exact ⟨⟨adjunctionOfWide (hR y x (R x y (u k))).some⟩,
      ⟨adjunctionOfWide (hR x y (u (k + 1))).some⟩⟩
  · exact ⟨⟨adjunctionOfWide (hL x y (d 1)).some⟩,
      ⟨adjunctionOfWide (hL y x (L x y (d 0))).some⟩⟩
  · exact ⟨⟨adjunctionOfWide (hL x y (d (k + 2))).some⟩,
      ⟨adjunctionOfWide (hL y x (L x y (d (k + 1)))).some⟩⟩

/-- Every equivalence of `B` is a 1-morphism of `B^adj`, with its inverse as left and as right
adjoint. -/
theorem exists_maxAdjointSubbicategory_of_equivalence {a b : MaxAdjointSubbicategory B}
    (e : a.as ≌ b.as) : ∃ f : a ⟶ b, f.1 = e.hom := by
  let e' := Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  exact ⟨⟨e.hom, fun _ => e.hom, fun _ => e.inv, rfl, fun _ =>
    ⟨⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩,
      ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩⟩, rfl⟩

end General

section Models

/-- The core of a category, seen as a bicategory with identity 2-morphisms only, has the
isomorphisms of the category as its 1-morphisms: it is the maximal subgroupoid. -/
theorem exists_underlyingTwoGroupoid_locallyDiscrete_iff {C : Type u} [Category.{v} C]
    {a b : UnderlyingTwoGroupoid (LocallyDiscrete C)} (f : a.as.as ⟶ b.as.as) :
    (∃ f' : a ⟶ b, f'.of.1 = f) ↔ IsIso f.as := by
  constructor
  · rintro ⟨f', rfl⟩
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := f'.of.2
    exact ⟨g.as, (Discrete.eq_of_hom η.hom).symm, Discrete.eq_of_hom ε.hom⟩
  · intro h
    exact ⟨⟨⟨f, ⟨inv f.as⟩, ⟨LocallyDiscrete.isoOfEq (IsIso.hom_inv_id f.as).symm⟩,
      ⟨LocallyDiscrete.isoOfEq (IsIso.inv_hom_id f.as)⟩⟩⟩, rfl⟩

variable {R : Type u} {M : Type v} [CommRing R] [Nontrivial R] [Monoid M] [Preorder M]
  [MulLeftMono M] [MulRightMono M]

/-- In `MonoidBicat R M`, for a nontrivial ring `R`, an adjunction between `x` and `y` with `x` on
the left forces `y * x ≤ 1`: the counit is not zero. -/
theorem mul_le_one_of_adjunction {x y : M}
    (adj : MonoidBicat.mor R x ⊣ MonoidBicat.mor R y) : y * x ≤ 1 := by
  rcases adj.counit.2 with h | h
  · exfalso
    have h1 : (adj.unit.1 : R) * (1 * 1 * adj.counit.1) = 1 * 1 :=
      congrArg Subtype.val adj.left_triangle
    rw [h, mul_zero, mul_zero, mul_one] at h1
    exact zero_ne_one h1
  · exact h

/-- In `MonoidBicat R M`, for a nontrivial ring `R`, isomorphic 1-morphisms are comparable: an
invertible 2-morphism is not zero. -/
theorem le_of_iso {a b : MonoidBicat R M} {x y : a ⟶ b} (e : x ≅ y) : x.val ≤ y.val := by
  rcases e.hom.2 with h | h
  · exfalso
    have h1 : (e.hom.1 : R) * e.inv.1 = 1 := congrArg Subtype.val e.hom_inv_id
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  · exact h

/-- In the bicategory of the monotone maps of `ℕ` under composition, halving is left adjoint to
doubling, and neither of them is a 1-morphism of the core: an adjunction is not an
equivalence. -/
theorem underlyingTwoGroupoid_ne_double_and_ne_half :
    Nonempty (MonoidBicat.mor ℤ half ⊣ MonoidBicat.mor ℤ double) ∧
      ∀ (a b : UnderlyingTwoGroupoid (MonoidBicat ℤ (ℕ →o ℕ))) (f : a ⟶ b),
        f.of.1.val ≠ double ∧ f.of.1.val ≠ half := by
  refine ⟨⟨MonoidBicat.adjunction ℤ (fun n => ?_) (fun n => ?_)⟩, fun a b f => ⟨?_, ?_⟩⟩
  · change n ≤ 2 * n / 2
    omega
  · change 2 * (n / 2) ≤ n
    omega
  · obtain ⟨⟨⟨f⟩, g, ⟨η⟩, -⟩⟩ := f
    rintro (rfl : f = double)
    have h1 := le_of_iso η 1
    have h2 := le_of_iso η.symm 1
    change 1 ≤ 2 * g.val 1 at h1
    change 2 * g.val 1 ≤ 1 at h2
    omega
  · obtain ⟨⟨⟨f⟩, g, -, ⟨ε⟩⟩⟩ := f
    rintro (rfl : f = half)
    have h1 := le_of_iso ε 0
    have h2 := le_of_iso ε.symm 1
    change g.val (0 / 2) ≤ 0 at h1
    change 1 ≤ g.val (1 / 2) at h2
    have h3 : g.val (1 / 2) = g.val (0 / 2) := rfl
    omega

/-- In the one-object bicategory of the ring `ℤ`, whose 2-morphisms are the integers, `-1` is a
2-morphism of the core and `2` is not: the 2-morphisms of the core are the units. -/
theorem exists_twoCell_underlyingTwoGroupoid_ringBicat
    (a : UnderlyingTwoGroupoid (RingBicat ℤ)) :
    (∃ η : 𝟙 a ⟶ 𝟙 a, η.iso.hom = (-1 : ℤ)) ∧ ¬ ∃ η : 𝟙 a ⟶ 𝟙 a, η.iso.hom = (2 : ℤ) := by
  refine ⟨⟨⟨⟨(-1 : ℤ), (-1 : ℤ), ?_, ?_⟩⟩, rfl⟩, ?_⟩
  · exact (by decide : (-1 : ℤ) * -1 = 1)
  · exact (by decide : (-1 : ℤ) * -1 = 1)
  · rintro ⟨η, h⟩
    have key : ∀ x y : ℤ, x = 2 → x * y = 1 → False := fun x y hx hxy => by
      subst hx
      omega
    exact key η.iso.hom η.iso.inv h η.iso.hom_inv_id

/-- `B^adj` is smaller than the subbicategory `B^(1)` of the 1-morphisms with both adjoints: in
the bicategory of the monotone maps of `ℕ` under composition, doubling has a left adjoint
(halving) and a right adjoint (halving rounded up) and is not a 1-morphism of `B^adj`, since no
left adjoint of a left adjoint of doubling has a left adjoint. -/
theorem maxAdjointSubbicategory_ne_double :
    (∃ l r : ℕ →o ℕ, Nonempty (MonoidBicat.mor ℤ l ⊣ MonoidBicat.mor ℤ double) ∧
        Nonempty (MonoidBicat.mor ℤ double ⊣ MonoidBicat.mor ℤ r)) ∧
      ∀ (a b : MaxAdjointSubbicategory (MonoidBicat ℤ (ℕ →o ℕ))) (f : a ⟶ b),
        f.1.val ≠ double := by
  refine ⟨⟨half, ⟨fun n => (n + 1) / 2, fun _ _ h => Nat.div_le_div_right (by omega)⟩,
    ⟨MonoidBicat.adjunction ℤ (fun n => ?_) (fun n => ?_)⟩,
    ⟨MonoidBicat.adjunction ℤ (fun n => ?_) (fun n => ?_)⟩⟩, ?_⟩
  · change n ≤ 2 * n / 2
    omega
  · change 2 * (n / 2) ≤ n
    omega
  · change n ≤ 2 * ((n + 1) / 2)
    omega
  · change (2 * n + 1) / 2 ≤ n
    omega
  · rintro a b ⟨f, s, t, rfl, h⟩ (hf : (s 0).val = double)
    have h0 := (h 0).1.some
    have a2 : (s 0).val * (t 0).val ≤ 1 := mul_le_one_of_adjunction h0
    rw [hf] at a2
    have b1 : 1 ≤ (s (-1)).val * (t 0).val := MonoidBicat.le_of_adjunction (h (-1)).2.some
    have c2 : (s (-1)).val * (t (-1)).val ≤ 1 := mul_le_one_of_adjunction (h (-1)).1.some
    replace a2 := a2 1
    replace b1 := b1 1
    replace c2 := c2 0
    have mono := (s (-1)).val.monotone (Nat.zero_le ((t (-1)).val 0))
    change 2 * (t 0).val 1 ≤ 1 at a2
    change 1 ≤ (s (-1)).val ((t 0).val 1) at b1
    change (s (-1)).val ((t (-1)).val 0) ≤ 0 at c2
    have a3 : (t 0).val 1 = 0 := by omega
    rw [a3] at b1
    omega

end Models

section Subbicategories

variable (B : Type u) [Bicategory.{w, v} B]

/-- The class of the 1-morphisms with a left adjoint and a right adjoint, whose subbicategory is
`B^(1)`: identities are self-adjoint and adjoints compose in the opposite order. -/
def bothAdjointsClass : OneCellPredicate B where
  mem {a b} f := ∃ l r : b ⟶ a, Nonempty (l ⊣ f) ∧ Nonempty (f ⊣ r)
  id_mem a := ⟨𝟙 a, 𝟙 a, ⟨Adjunction.id a⟩, ⟨Adjunction.id a⟩⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨l, r, ⟨hl⟩, ⟨hr⟩⟩ ⟨l', r', ⟨hl'⟩, ⟨hr'⟩⟩
    exact ⟨l' ≫ l, r' ≫ r, ⟨hl'.comp hl⟩, ⟨hr.comp hr'⟩⟩

/-- `B^adj` lies in `B^(1)`. -/
theorem mem_bothAdjointsClass_of_maxAdjointSubbicategory {a b : MaxAdjointSubbicategory B}
    (f : a ⟶ b) : (bothAdjointsClass B).mem f.1 :=
  have ⟨_, t, h0, h⟩ := f.2
  ⟨t 0, t (0 + 1), h0 ▸ (h 0).1, h0 ▸ (h 0).2⟩

/-- A class of 1-morphisms holds all identities: no empty class on a bicategory with an object. -/
theorem not_forall_not_mem (P : OneCellPredicate B) [hB : Nonempty B] :
    ¬ ∀ {a b : B} (f : a ⟶ b), ¬ P.mem f :=
  fun h => hB.elim fun a => h (𝟙 a) (P.id_mem a)

/-- A subbicategory on a class of 1-morphisms is wide: it has every object of `B`, whatever
1-morphisms the class leaves out. -/
theorem surjective_predicateSubbicategory_as (P : OneCellPredicate B) :
    Function.Surjective (PredicateSubbicategory.as : PredicateSubbicategory P → B) :=
  fun b => ⟨⟨b⟩, rfl⟩

end Subbicategories

/-- **`B^(1)` for the monotone maps of `ℕ`**: doubling is one of its 1-morphisms, and the constant
map `1`, which has no left adjoint, is none. -/
theorem bothAdjoints_double_and_not_constant :
    (∃ f : (⟨MonoidBicat.star ℤ (ℕ →o ℕ)⟩ :
          PredicateSubbicategory (bothAdjointsClass (MonoidBicat ℤ (ℕ →o ℕ)))) ⟶
        ⟨MonoidBicat.star ℤ (ℕ →o ℕ)⟩, f.1.val = double) ∧
      ∀ (a b : PredicateSubbicategory (bothAdjointsClass (MonoidBicat ℤ (ℕ →o ℕ)))) (f : a ⟶ b),
        f.1.val ≠ (⟨fun _ => 1, fun _ _ _ => le_rfl⟩ : ℕ →o ℕ) := by
  refine ⟨⟨⟨MonoidBicat.mor ℤ double, MonoidBicat.mor ℤ half,
    MonoidBicat.mor ℤ ⟨fun n => (n + 1) / 2, fun _ _ h => Nat.div_le_div_right (by omega)⟩,
    ?_⟩, rfl⟩, ?_⟩
  · refine ⟨underlyingTwoGroupoid_ne_double_and_ne_half.1,
      ⟨MonoidBicat.adjunction ℤ (fun n => ?_) (fun n => ?_)⟩⟩
    · change n ≤ 2 * ((n + 1) / 2)
      omega
    · change (2 * n + 1) / 2 ≤ n
      omega
  · rintro a b ⟨⟨f⟩, ⟨l⟩, r, ⟨hl⟩, -⟩ (rfl : f = _)
    have := mul_le_one_of_adjunction (x := l) hl 0
    change 1 ≤ 0 at this
    exact Nat.not_succ_le_zero 0 this

/-- **A class need not be closed under inverses**: in the group `ℤ`, seen as a bicategory with one
object, the nonnegative numbers form a class that holds `1` and not `-1`, though both are
equivalences. -/
theorem exists_oneCellPredicate_not_symm :
    ∃ (P : OneCellPredicate (LocallyDiscrete (SingleObj (Multiplicative ℤ))))
      (e : (⟨SingleObj.star _⟩ : LocallyDiscrete (SingleObj (Multiplicative ℤ))) ≌
        ⟨SingleObj.star _⟩), P.mem e.hom ∧ ¬ P.mem e.inv := by
  refine ⟨⟨fun {a b} f => 0 ≤ Multiplicative.toAdd (show Multiplicative ℤ from f.as),
      fun _ => le_refl (0 : ℤ), fun {_ _ _ f g} hf hg => ?_⟩,
    Equivalence.mkOfAdjointifyCounit (f := ⟨Multiplicative.ofAdd (1 : ℤ)⟩)
      (g := ⟨Multiplicative.ofAdd (-1 : ℤ)⟩)
      (LocallyDiscrete.isoOfEq rfl) (LocallyDiscrete.isoOfEq rfl), ?_, ?_⟩
  · exact add_nonneg hg hf
  · exact zero_le_one
  · exact not_le.2 (neg_one_lt_zero (R := ℤ))

/-- **All 2-morphisms are kept**: in the subbicategory of all 1-morphisms of the one-object
bicategory of `ℤ`, some 2-morphism of an identity is not invertible. -/
theorem exists_not_isIso_twoCell :
    ∃ (P : OneCellPredicate (RingBicat ℤ)) (a : PredicateSubbicategory P) (η : 𝟙 a ⟶ 𝟙 a),
      ¬ IsIso η := by
  refine ⟨⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩, ⟨RingBicat.star ℤ⟩,
    ((2 : ℤ) :), fun h => ?_⟩
  have key : ∀ x y : ℤ, x = 2 → x * y = 1 → False := fun x y hx hxy => by
    subst hx
    omega
  exact key _ _ rfl h.out.choose_spec.1

/-- **A subbicategory on a class is not full on its objects**: on the class of the identity alone
in the group `ℤ`, seen as a bicategory with one object, each hom of the subbicategory has only one
element, though the ambient bicategory has infinitely many 1-morphisms there. -/
theorem subsingleton_hom_of_identity_class :
    ∀ P : OneCellPredicate (LocallyDiscrete (SingleObj (Multiplicative ℤ))),
      (∀ {a b : LocallyDiscrete (SingleObj (Multiplicative ℤ))} (f : a ⟶ b),
        P.mem f ↔ Multiplicative.toAdd (show Multiplicative ℤ from f.as) = 0) →
      ∀ a b : PredicateSubbicategory P, Subsingleton (a ⟶ b) := fun _ hP _ _ =>
  ⟨fun f g => Subtype.ext (Discrete.ext
    (Multiplicative.toAdd.injective (((hP f.1).1 f.2).trans ((hP g.1).1 g.2).symm)))⟩

/-- **A class need not be closed under isomorphisms**: the functors that are injective on objects
form one, although a functor isomorphic to one of them need not be injective on objects. -/
theorem exists_injective_class :
    ∃ P : OneCellPredicate Cat.{0, 0}, ∀ {C D : Cat.{0, 0}} (F : C ⟶ D),
      P.mem F ↔ Function.Injective F.toFunctor.obj :=
  ⟨⟨fun F => Function.Injective F.toFunctor.obj, fun _ => Function.injective_id,
    fun hf hg => hg.comp hf⟩, fun _ => Iff.rfl⟩

/-- **A subbicategory need not be replete**: for the class of the functors that are injective on
objects, the category with two isomorphic objects has two endomorphisms in the subbicategory, though
all its four endofunctors are isomorphic. -/
theorem card_hom_of_injective_class (P : OneCellPredicate Cat.{0, 0})
    (hP : ∀ {C D : Cat.{0, 0}} (F : C ⟶ D), P.mem F ↔ Function.Injective F.toFunctor.obj)
    (a : PredicateSubbicategory P) (ha : a.as = Cat.of (Codiscrete Bool)) :
    Nat.card (a ⟶ a) = 2 := by
  obtain ⟨a⟩ := a
  subst ha
  let e : (Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool)) ≃ (Bool → Bool) :=
    ((Cat.Hom.equivFunctor _ _).trans Codiscrete.equivFunctorToCodiscrete.symm).trans
      (codiscreteEquiv.arrowCongr (Equiv.refl _))
  have h : ∀ F, P.mem F ↔ Function.Injective (e F) := fun F => (hP F).trans
    ⟨fun h x y hxy => congrArg Codiscrete.as (@h ⟨x⟩ ⟨y⟩ (Codiscrete.ext hxy)),
      fun h x y hxy => Codiscrete.ext (h (congrArg Codiscrete.as hxy))⟩
  exact (Nat.card_congr (e.subtypeEquiv h)).trans (Nat.card_eq_fintype_card.trans (by decide))

section WideSubcategories

variable {C : Type u} [Category.{v} C]

/-- The class of the 1-morphisms of a category, seen as a bicategory with identity 2-morphisms
only, that have a multiplicative property of morphisms. -/
def ofMorphismProperty (P : MorphismProperty C) [P.IsMultiplicative] :
    OneCellPredicate (LocallyDiscrete C) :=
  ⟨fun f => P f.as, fun a => P.id_mem a.as, P.comp_mem _ _⟩

/-- **Classes of 1-morphisms of a category** are Mathlib's multiplicative properties of
morphisms: every class is the one of such a property, and determines it. -/
theorem exists_eq_ofMorphismProperty (P : OneCellPredicate (LocallyDiscrete C)) :
    ∃ (Q : MorphismProperty C) (_ : Q.IsMultiplicative), P = ofMorphismProperty Q ∧
      ∀ (a b : C) (f : a ⟶ b), Q f ↔ P.mem f.toLoc :=
  ⟨fun _ _ f => P.mem f.toLoc,
    { id_mem := fun a => P.id_mem ⟨a⟩, comp_mem := fun _ _ => P.comp_mem }, rfl,
    fun _ _ _ => Iff.rfl⟩

/-- **The subbicategory on such a class is Mathlib's wide subcategory**: both have the same objects,
morphisms, identities and composites, and a 2-morphism exists only between equal 1-morphisms. -/
theorem exists_equiv_wideSubcategory (P : MorphismProperty C) [P.IsMultiplicative] :
    ∃ (o : PredicateSubbicategory (ofMorphismProperty P) ≃ WideSubcategory P)
      (e : ∀ a b, (a ⟶ b) ≃ (o a ⟶ o b)), (∀ a, e a a (𝟙 a) = 𝟙 (o a)) ∧
        ∀ a b : PredicateSubbicategory (ofMorphismProperty P),
          (∀ f g : a ⟶ b, Nonempty (f ⟶ g) ↔ f = g) ∧
            ∀ (c) (f : a ⟶ b) (g : b ⟶ c), e a c (f ≫ g) = e a b f ≫ e b c g := by
  refine ⟨⟨fun a => ⟨a.as.as⟩, fun a => ⟨⟨a.obj⟩⟩, fun _ => rfl, fun _ => rfl⟩,
    fun a b => ⟨fun f => ⟨f.1.as, f.2⟩, fun f => ⟨f.hom.toLoc, f.property⟩, fun _ => rfl,
      fun _ => rfl⟩, fun _ => rfl, fun a b => ⟨fun f g => ⟨fun ⟨η⟩ => ?_, ?_⟩, fun _ _ _ => rfl⟩⟩
  · exact Subtype.ext (LocallyDiscrete.eq_of_hom η)
  · rintro rfl
    exact ⟨𝟙 f⟩

end WideSubcategories

end CategoryTheory.Bicategory.DefsSanity
