import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroMonoidModel
import Canon.Lemmas.Supplements.WeakEquivalence.Completion
import Canon.Lemmas.Supplements.WeakEquivalence.TwoRetract
import Canon.Lemmas.FurtherNotions.FusionTwo.FullSubcategory
import Canon.Lemmas.ShortProofs.FusionTwo.ScalarFunctors
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential
import Canon.Lemmas.ShortProofs.WeakEquivalence.Completion
import Canon.Lemmas.ShortProofs.WeakEquivalence.TwoComponents
import Canon.Lemmas.ShortProofs.WeakEquivalence.TwoVectorGray
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for duals and weak equivalences

* Between finite semisimple 2-categories, which have direct sums and split separable monads, the
  weak equivalences are the equivalences: every object of the target is equivalent to a value.
* The weak equivalences are the functors that become equivalences after completion under direct sums
  and condensations, and the inclusion in the completion is one.
* Biequivalence of objects is an equivalence relation that functors preserve, and a morphism in one
  direction is not enough.  A functor that reaches every object is a weak equivalence exactly when
  it is one as a functor that fixes the objects.
* A functor between graded lines is a weak equivalence exactly when it is bijective on objects and
  on degrees.
* The inclusion of `Vec` in the 2-category of `Vec` and `Vec × Vec` is a weak equivalence, and so is
  that of `Vec × Vec`.  A sum over two components is reached by two values together and by neither
  alone.
* Objects with zero identity need not be met, and forgetting scalars is no weak equivalence, not
  being faithful.
* Units are self-dual; lines over a group of objects have duals and over `0, 1` under multiplication
  do not.
-/

namespace HigherFusion.WeakEquivalenceSanity

open CategoryTheory Bicategory Limits

universe w u

variable {k : Type w} [Field k] {ι ι' : Type}

/-! ### Completion -/

/-- Weak equivalences contain the identities and are closed under composition. -/
theorem isWeakEquivalence_id_and_comp {D E F : LinearGrayCat.{w, u} k (Fin 1)} :
    (LinearGrayCat.Functor.id D).IsWeakEquivalence ∧
      ∀ (Φ : LinearGrayCat.Functor D E) (Ψ : LinearGrayCat.Functor E F), Φ.IsWeakEquivalence →
        Ψ.IsWeakEquivalence → (Φ.comp Ψ).IsWeakEquivalence :=
  ⟨LinearGrayCat.Functor.isWeakEquivalence_id D,
    fun _ _ => LinearGrayCat.Functor.IsWeakEquivalence.comp⟩

/-- Between linear Gray categories whose 2-categories of morphisms are finite semisimple, hence
complete, the weak equivalences are the equivalences: the functors that reach every object up to
biequivalence and are equivalences on the 2-categories of morphisms. -/
theorem isWeakEquivalence_iff_isEquivalence {D : LinearGrayCat.{w, u} k ι}
    {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} [∀ j, Nonempty {i // E.Biequivalent (f i) j}]
    (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k)
    (hE : ∀ i j, IsFiniteSemisimpleTwoCategory (E.hom i j).Obj k)
    (Φ : LinearGrayCat.Functor D E f) :
    Φ.IsWeakEquivalence ↔ ∀ i j, (Φ.fn i j).IsEquivalence := by
  refine ⟨fun h i j => ⟨h.isEquivalence i j, fun y => ?_⟩,
    fun h => ⟨fun i j => (h i j).1, fun i j y => ?_⟩⟩
  · exact ShortProofs.WeakEquivalence.exists_equivalence_of_generates (Φ.fn i j)
      (h.isEquivalence i j) (hD i j) (hE _ _).isFiniteSemisimple
      (fun f => (hE _ _).hasAdjoints f) (h.generates i j y)
  · obtain ⟨x, ⟨e⟩⟩ := (h i j).2 y
    exact ⟨1, fun _ => x, fun _ => e.inv, fun _ => e.hom, fun _ => e.counit.inv,
      fun _ => e.counit.hom, (Fin.sum_univ_one _).trans e.counit.inv_hom_id⟩

/-- **Weak equivalences are the functors that become equivalences after completion** under direct
sums and condensations, for linear Gray categories that are finite semisimple up to completion. -/
theorem isWeakEquivalence_iff_isEquivalence_karoubi {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {D E : LinearGrayCat.{u, u} k ι} (hD : Supplements.IsPresemisimple D)
    (hE : Supplements.IsPresemisimple E) (Φ : LinearGrayCat.Functor D E) :
    Φ.IsWeakEquivalence ↔ ∀ i j, LinearTwoFun.IsEquivalence
      (LinearGrayCat.Functor.fn (Supplements.karoubi.map (X := D) (Y := E) Φ) i j) :=
  (Supplements.isWeakEquivalence_iff_karoubi hD hE Φ).trans
    ⟨fun h i j => ⟨h.1 i j, h.2 i j⟩, fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩⟩

/-- The completion is complete, and the inclusion in it is a weak equivalence. -/
theorem isWeakEquivalence_karoubiInclusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D : LinearGrayCat.{u, u} k ι} (hD : Supplements.IsPresemisimple D) :
    LinearGrayCat.Functor.IsWeakEquivalence (Supplements.karoubiInclusion.app D) ∧
      ∀ i j, IsFiniteSemisimpleTwoCategory ((Supplements.karoubi.obj D).hom i j).Obj k :=
  ⟨hD.isWeakEquivalence_karoubiInclusion, hD.isFiniteSemisimpleTwoCategory_karoubi⟩

/-- Where direct sums exist, the condensates of sums of a family are the 2-retracts of the direct
sums of its objects. -/
theorem isCondensate_iff_retract_directSum {B : LinearTwoCat.{w, u} k} [HasFiniteDirectSums B.Obj]
    {α : Type*} {p : α → B} {y : B} :
    B.IsCondensate p y ↔ ∃ (n : ℕ) (a : Fin n → α) (S : FamilyDirectSum fun t => (p (a t) : B.Obj))
      (f : (y : B.Obj) ⟶ S.pt) (g : S.pt ⟶ y) (s : 𝟙 (y : B.Obj) ⟶ f ≫ g)
      (r : f ≫ g ⟶ 𝟙 (y : B.Obj)), s ≫ r = 𝟙 (𝟙 (y : B.Obj)) :=
  Supplements.isCondensate_iff_exists_directSum

/-- In the domain of locally semisimple categories, weak equivalences are the functors that are
fully faithful and surjective up to completion on 1-morphisms and on objects. -/
theorem isWeakEquivalence_iff_completion {ι : Type} {D E : LinearGrayCat.{w, u} k ι}
    (hD : ∀ (i j : ι) (x y : D.hom i j), IsSemisimpleCategory (x ⟶ y))
    (Φ : LinearGrayCat.Functor D E) :
    Φ.IsWeakEquivalence ↔
      (∀ (i j : ι) (x y : D.hom i j), ((Φ.fn i j).map x y).Full ∧ ((Φ.fn i j).map x y).Faithful ∧
        ∀ g, IsSumRetract ((Φ.fn i j).map x y).obj g) ∧
      ∀ i j, (E.hom i j).Generates (Φ.obj i j) :=
  ShortProofs.WeakEquivalence.isWeakEquivalence_iff_sumRetract hD Φ

/-- The condensation monad of an object reached by a condensation of a value lies in the
source. -/
theorem exists_condensationMonad {ι : Type} {D E : LinearGrayCat.{w, u} k ι}
    {Φ : LinearGrayCat.Functor D E} (hΦ : Φ.IsWeakEquivalence)
    {i j : ι} {x : D.hom i j} {y : E.hom i j} (f : y ⟶ Φ.obj i j x) (g : Φ.obj i j x ⟶ y)
    (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y) (h : s ≫ r = 𝟙 (𝟙 y)) :
    ∃ (e : x ⟶ x) (μ : e ≫ e ⟶ e) (δ : e ⟶ e ≫ e),
      δ ≫ μ = 𝟙 e ∧ Nonempty (((Φ.fn i j).map x x).obj e ≅ g ≫ f) :=
  ShortProofs.WeakEquivalence.exists_lift_condensationMonad hΦ f g s r h

/-! ### Functors that move objects -/

/-- A strict 2-functor preserves equivalences. -/
theorem equivalent_map {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F) {a b : B}
    (h : Equivalent B a b) : Equivalent C (F a) (F b) := by
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨(Φ.map a b).obj f, (Φ.map b a).obj g,
    ⟨eqToIso (Φ.map_id a).symm ≪≫ (Φ.map a a).mapIso η ≪≫ eqToIso (Φ.map_comp f g)⟩,
    ⟨eqToIso (Φ.map_comp g f).symm ≪≫ (Φ.map b b).mapIso ε ≪≫ eqToIso (Φ.map_id b)⟩⟩

/-- Biequivalence of objects is an equivalence relation. -/
theorem equivalence_biequivalent (D : LinearGrayCat.{w, u} k ι) : Equivalence D.Biequivalent := by
  refine ⟨.refl, fun ⟨x, y, h, h'⟩ => ⟨y, x, h', h⟩, fun {i j l} h h' => ?_⟩
  have key {i j l : ι} {x : D.hom i j} {y : D.hom j i} {x' : D.hom j l} {y' : D.hom l j}
      (h : Equivalent (D.hom i i) (D.tensor x y) (D.unit i))
      (h' : Equivalent (D.hom j j) (D.tensor x' y') (D.unit j)) :
      Equivalent (D.hom i i) (D.tensor (D.tensor x x') (D.tensor y' y)) (D.unit i) := by
    have h'' : Equivalent (D.hom i i) (D.tensor x (D.tensor (D.tensor x' y') y))
        (D.tensor x (D.tensor (D.unit j) y)) :=
      equivalent_map (D.left x) (equivalent_map (D.right y) h')
    rw [D.unit_tensor, D.tensor_assoc x', ← D.tensor_assoc x] at h''
    obtain ⟨p, hp⟩ := h''
    obtain ⟨q, hq⟩ := h
    exact ⟨p ≫ q, hp.comp hq⟩
  obtain ⟨x, y, h₁, h₂⟩ := h
  obtain ⟨x', y', h₁', h₂'⟩ := h'
  exact ⟨D.tensor x x', D.tensor y' y, key h₁ h₁', key h₂' h₂⟩

/-- A strict functor preserves biequivalences. -/
theorem biequivalent_map {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
    (Φ : LinearGrayCat.Functor D E f) {i j : ι} (h : D.Biequivalent i j) :
    E.Biequivalent (f i) (f j) := by
  obtain ⟨x, y, h₁, h₂⟩ := h
  refine ⟨Φ.obj i j x, Φ.obj j i y, ?_, ?_⟩
  · rw [← Φ.obj_tensor, ← Φ.obj_unit]
    exact equivalent_map (Φ.fn i i) h₁
  · rw [← Φ.obj_tensor, ← Φ.obj_unit]
    exact equivalent_map (Φ.fn j j) h₂

/-- Weak equivalences that move objects compose: the composite reaches every object, too. -/
theorem isWeakEquivalence_comp {ι'' : Type} {D : LinearGrayCat.{w, u} k ι}
    {E : LinearGrayCat.{w, u} k ι'} {F : LinearGrayCat.{w, u} k ι''} {f : ι → ι'} {g : ι' → ι''}
    [hf : ∀ j, Nonempty {i // E.Biequivalent (f i) j}]
    [hg : ∀ l, Nonempty {j // F.Biequivalent (g j) l}] (Φ : LinearGrayCat.Functor D E f)
    (Ψ : LinearGrayCat.Functor E F g) (hΦ : Φ.IsWeakEquivalence) (hΨ : Ψ.IsWeakEquivalence) :
    ∃ _ : ∀ l, Nonempty {i // F.Biequivalent (g (f i)) l}, (Φ.comp Ψ).IsWeakEquivalence := by
  have h (l) : Nonempty {i // F.Biequivalent (g (f i)) l} := by
    obtain ⟨j, hj⟩ := hg l
    obtain ⟨i, hi⟩ := hf j
    exact ⟨i, (equivalence_biequivalent F).trans (biequivalent_map Ψ hi) hj⟩
  exact ⟨h, hΦ.comp hΨ⟩

/-- A functor as one that fixes the objects, to the part of the target on the objects that it
meets. -/
def fixing {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
    (Φ : LinearGrayCat.Functor D E f) : LinearGrayCat.Functor D (E.reindex f) where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left := Φ.fn_left
  fn_right := Φ.fn_right
  fn_interchange := Φ.fn_interchange

/-- A functor that reaches every object is a weak equivalence exactly when it is one as a functor
that fixes the objects. -/
theorem isWeakEquivalence_fixing_iff {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'}
    {f : ι → ι'} [∀ j, Nonempty {i // E.Biequivalent (f i) j}] (Φ : LinearGrayCat.Functor D E f) :
    (fixing Φ).IsWeakEquivalence ↔ Φ.IsWeakEquivalence :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The part of a linear Gray category on chosen objects, with its inclusion. -/
def chosen (f : ι' → ι) (D : LinearGrayCat.{w, u} k ι) :
    LinearGrayCat.Functor (D.reindex f) D f where
  obj _ _ := id
  fn _ _ := LinearTwoFun.id _
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

/-- The inclusion of the part on some objects is a weak equivalence if every object is biequivalent
to one of them. -/
theorem isWeakEquivalence_chosen (f : ι' → ι) (D : LinearGrayCat.{w, u} k ι)
    [∀ i, Nonempty {a // D.Biequivalent (f a) i}] : (chosen f D).IsWeakEquivalence :=
  ⟨fun _ _ x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence, fun i j =>
    (D.hom (f i) (f j)).generates_id⟩

/-- A weak equivalence need not be surjective on objects: of two copies of one object, one is
enough. -/
theorem isWeakEquivalence_chosen_copy (D : LinearGrayCat.{w, u} k (Fin 1)) :
    ∃ _ : ∀ j, Nonempty {_i : Fin 1 // (D.reindex fun _ : Bool => 0).Biequivalent false j},
      (chosen (fun _ : Fin 1 => false) (D.reindex fun _ : Bool => 0)).IsWeakEquivalence :=
  have h : ∀ j, Nonempty {_i : Fin 1 // (D.reindex fun _ : Bool => 0).Biequivalent false j} :=
    fun _ => ⟨0, show D.Biequivalent 0 0 from .refl 0⟩
  ⟨h, isWeakEquivalence_chosen _ _⟩

open ShortProofs.WeakEquivalence in
/-- Non-example: a functor that is an equivalence on the 2-categories of morphisms is no weak
equivalence if an object of the target, though it receives a morphism from a value, has none
back. -/
theorem exists_not_isWeakEquivalence_one_way :
    ∃ (D : LinearGrayCat.{0, 0} ℚ (Fin 1)) (E : LinearGrayCat.{0, 0} ℚ Bool)
      (Φ : LinearGrayCat.Functor D E fun _ => false), (∀ i j, (Φ.fn i j).IsEquivalence) ∧
        (∀ j, Nonempty (E.hom false j)) ∧
          ¬ ∃ _ : ∀ j, Nonempty {_i : Fin 1 // E.Biequivalent false j}, Φ.IsWeakEquivalence := by
  refine ⟨_, arrowGray (Star.twoCat ℚ), chosen _ _, fun i j => LinearTwoFun.isEquivalence_id _,
    fun j => ?_, fun ⟨h, _⟩ => ?_⟩
  · cases j <;> exact ⟨(⟨⟩ : ShortProofs.WeakEquivalence.Star ℚ)⟩
  · obtain ⟨_, _, y, -⟩ := h true
    exact y.elim.elim

/-! ### Graded lines -/

/-- A condensate of sums of objects that it does not map to has zero identity. -/
theorem isZero_id_of_isCondensate {B : LinearTwoCat.{w, u} k} {α : Sort*} {p : α → B} {y : B}
    (h : B.IsCondensate p y) (hy : ∀ a, IsEmpty (y ⟶ p a)) : IsZero (𝟙 y) := by
  obtain ⟨n, a, f, g, s, r, hs⟩ := h
  have : IsEmpty (Fin n) := ⟨fun i => (hy (a i)).false (f i)⟩
  rw [Fintype.sum_empty] at hs
  exact (IsZero.iff_id_eq_zero _).2 hs.symm

open ScalarTwoCat ShortProofs.FusionTwo.ScalarFunctors in
/-- A functor between lines that are graded by monoids of objects and of degrees is a weak
equivalence exactly when it is bijective on objects and on degrees. -/
theorem isWeakEquivalence_ofMaps_iff {K M N A B : Type} [Field K] [Monoid M] [Monoid N]
    [AddCommMonoid A] [AddCommMonoid B] {c : A → A → Kˣ} {c' : B → B → Kˣ}
    (hl : ∀ a a' b, c (a + a') b = c a b * c a' b) (hr : ∀ a b b', c a (b + b') = c a b * c a b')
    (hl' : ∀ a a' b, c' (a + a') b = c' a b * c' a' b)
    (hr' : ∀ a b b', c' a (b + b') = c' a b * c' a b') (t : M →* N) (φ : A →+ B)
    (h : ∀ a b, c' (φ a) (φ b) = c a b) :
    (ofMaps t φ h : LinearGrayCat.Functor (gray K M A c hl hr)
      (gray K N B c' hl' hr')).IsWeakEquivalence ↔ Function.Bijective t ∧ Function.Bijective φ := by
  constructor
  · intro H
    have H₁ (x y : ScalarTwoCat K M A) := H.isEquivalence 0 0 x y
    refine ⟨⟨fun m m' e => ?_, fun n => ?_⟩, fun a a' e => ?_, fun b => ?_⟩
    · have := (H₁ ⟨m⟩ ⟨m'⟩).essSurj
      obtain ⟨f, -⟩ := this.mem_essImage (⟨0, congrArg ScalarTwoCat.mk e⟩ :
        Arrow (⟨t m⟩ : ScalarTwoCat K N B) ⟨t m'⟩)
      exact congrArg ScalarTwoCat.pt f.eq
    · by_contra hn
      refine not_isZero (𝟙 (⟨n⟩ : ScalarTwoCat K N B)) (isZero_id_of_isCondensate
        (H.generates 0 0 (⟨n⟩ : ScalarTwoCat K N B)) fun x => ⟨fun f => hn ⟨x.pt, ?_⟩⟩)
      exact (congrArg ScalarTwoCat.pt f.eq).symm
    · let o : ScalarTwoCat K N B := ⟨t 1⟩
      obtain ⟨θ, hθ⟩ := (H₁ ⟨1⟩ ⟨1⟩).full.map_surjective (X := ⟨a, rfl⟩) (Y := ⟨a', rfl⟩)
        (⟨1, fun ne => absurd (ScalarTwoCat.Arrow.ext e) ne⟩ :
          Cell (⟨φ a, rfl⟩ : ScalarTwoCat.Arrow o o) ⟨φ a', rfl⟩)
      by_contra hne
      exact zero_ne_one ((θ.eq_zero fun h => hne (congrArg Arrow.val h)).symm.trans
        (congrArg Cell.val hθ))
    · obtain ⟨f, ⟨e⟩⟩ := (H₁ ⟨1⟩ ⟨1⟩).essSurj.mem_essImage ⟨b, rfl⟩
      refine ⟨f.val, ?_⟩
      by_contra hne
      have h1 : e.hom.val * e.inv.val = 1 := congrArg Cell.val e.hom_inv_id
      rw [e.hom.eq_zero fun h => hne (congrArg Arrow.val h), zero_mul] at h1
      exact zero_ne_one h1
  · rintro ⟨ht, hφ⟩
    refine ⟨fun _ _ x y => ?_, fun i j y => ?_⟩
    · exact
        { faithful := ⟨fun h => cell_ext (congrArg Cell.val h :)⟩
          full := ⟨fun {f g} η => ⟨⟨η.val, fun ne => η.eq_zero fun e =>
            ne (Arrow.ext (hφ.1 (congrArg Arrow.val e)))⟩, cell_ext rfl⟩⟩
          essSurj := ⟨fun f => by
            obtain ⟨a, ha⟩ := hφ.2 f.val
            exact ⟨⟨a, congrArg ScalarTwoCat.mk (ht.1 (congrArg ScalarTwoCat.pt f.eq))⟩,
              ⟨isoOfUnit _ _ 1 (Arrow.ext ha)⟩⟩⟩ }
    · obtain ⟨m, hm⟩ := ht.2 y.pt
      let z : twoCat K N B := ⟨t m⟩
      obtain rfl : z = y := congrArg ScalarTwoCat.mk hm
      change (twoCat K N B).IsCondensate _ z
      exact ⟨1, fun _ => ⟨m⟩, fun _ => 𝟙 z, fun _ => 𝟙 z, fun _ => (λ_ (𝟙 z)).inv,
        fun _ => (λ_ (𝟙 z)).hom, (Fin.sum_univ_one _).trans (λ_ (𝟙 z)).inv_hom_id⟩

/-! ### Direct sums and retracts -/

section TwoVec

open FinSemisimpleLinCat ShortProofs.WeakEquivalence ShortProofs.WeakEquivalence.TwoVec

attribute [local instance] prodPreadditive prodLinear

/-- `Vec × Vec` is no zero object. -/
theorem not_isZero_pair : ¬ IsZero (𝟙 pair) := by
  have : HasZeroObject Vec.carrier := hasZeroObject_of_hasFiniteBiproducts _
  intro h
  have h' : IsZero (𝟙 Pair : Pair ⟶ Pair) := h
  refine not_isZero_vecPoint ℂ ((IsZero.iff_id_eq_zero _).2 ?_)
  exact congrArg (fun η : (𝟙 Pair : Pair ⟶ Pair) ⟶ 𝟙 Pair =>
    (η.app ((vecPoint ℂ, vecPoint ℂ) : Vec.carrier × Vec.carrier)).1)
    ((IsZero.iff_id_eq_zero _).1 h')

/-- `Vec` is no zero object. -/
theorem not_isZero_line : ¬ IsZero (𝟙 line) := by
  intro h
  have h' : IsZero (𝟙 Vec : Vec ⟶ Vec) := h
  refine not_isZero_vecPoint ℂ ((IsZero.iff_id_eq_zero _).2 ?_)
  exact congrArg (fun η : (𝟙 Vec : Vec ⟶ Vec) ⟶ 𝟙 Vec => η.app (vecPoint ℂ))
    ((IsZero.iff_id_eq_zero _).1 h')

/-- The walking direct sum: `Vec` generates a 2-category with `Vec × Vec`, and the inclusion is a
weak equivalence although the object `Vec × Vec`, not zero, is equivalent to no value. -/
theorem exists_isWeakEquivalence_directSum :
    ∃ (D E : LinearGrayCat.{0, 1} ℂ Bool) (Φ : LinearGrayCat.Functor D E),
      Φ.IsWeakEquivalence ∧ ∃ y : E.hom false true, ¬ IsZero (𝟙 y) ∧
        ∀ (x : D.hom false true) (f : y ⟶ Φ.obj false true x) (g : Φ.obj false true x ⟶ y),
          Nonempty (f ≫ g ≅ 𝟙 y) → Nonempty (g ≫ f ≅ 𝟙 (Φ.obj false true x)) → False :=
  ⟨_, _, arrowMap inclusion, isWeakEquivalence_inclusion, pair, not_isZero_pair,
    fun _ f g => not_equivalent f g⟩

/-- `Vec × Vec` alone. -/
noncomputable abbrev alonePair : Unit → Cats := fun _ => Pair

/-- The inclusion of `Vec × Vec` into the 2-category on `Vec` and `Vec × Vec`. -/
noncomputable def pairInclusion :
    LinearTwoFun (twoCat alonePair) (twoCat both) (fun _ => pair) where
  map _ _ := 𝟭 _
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := by simp; rfl
  map_whiskerRight _ _ := by simp; rfl

/-- `Vec` is a retract of `Vec × Vec`. -/
theorem exists_retraction :
    ∃ (f : line ⟶ pair) (g : pair ⟶ line) (s : 𝟙 line ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 line),
      s ≫ r = 𝟙 (𝟙 line) :=
  let φ : (inl Vec Vec ≫ fst Vec Vec) ≅ 𝟙 Vec := Hom.isoMk (Iso.refl _)
  ⟨inl Vec Vec, fst Vec Vec, φ.inv, φ.hom, φ.inv_hom_id⟩

/-- The walking retract: the inclusion of `Vec × Vec` is a weak equivalence although `Vec`, not
zero, is equivalent to no value. -/
theorem exists_isWeakEquivalence_retract :
    (arrowMap pairInclusion).IsWeakEquivalence ∧ ¬ IsZero (𝟙 line) ∧
      ∀ (f : line ⟶ pair) (g : pair ⟶ line),
        Nonempty (f ≫ g ≅ 𝟙 line) → Nonempty (g ≫ f ≅ 𝟙 pair) → False := by
  refine ⟨(isWeakEquivalence_arrowMap pairInclusion).2
    ⟨fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence, ?_⟩, not_isZero_line,
    fun f g h h' => not_equivalent g f h' h⟩
  rintro ⟨⟨_ | _⟩⟩
  · obtain ⟨f, g, s, r, h⟩ := exists_retraction
    exact ⟨1, fun _ => ⟨⟨()⟩⟩, fun _ => f, fun _ => g, fun _ => s, fun _ => r,
      (Fin.sum_univ_one _).trans h⟩
  · exact ⟨1, fun _ => ⟨⟨()⟩⟩, fun _ => 𝟙 pair, fun _ => 𝟙 pair, fun _ => (λ_ _).inv,
      fun _ => (λ_ _).hom, (Fin.sum_univ_one _).trans (Iso.inv_hom_id _)⟩

end TwoVec

open ShortProofs.WeakEquivalence FurtherNotions.FusionTwo in
/-- Two values may be needed together: there is a weak equivalence with an object in the target, not
zero, that is a retract of no composite through a single value. -/
theorem exists_isWeakEquivalence_two_values :
    ∃ (D E : LinearGrayCat.{0, 0} ℚ Bool) (Φ : LinearGrayCat.Functor D E),
      Φ.IsWeakEquivalence ∧ ∃ y : E.hom false true, 𝟙 (𝟙 y) ≠ 0 ∧
        ∀ (x : D.hom false true) (f : y ⟶ Φ.obj false true x) (g : Φ.obj false true x ⟶ y)
          (s : 𝟙 y ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 y), s ≫ r ≠ 𝟙 (𝟙 y) :=
  ⟨_, _, arrowMap (inclusion TwoComponents.point),
    (isWeakEquivalence_inclusion_iff _).2 TwoComponents.generates_point, TwoComponents.whole,
    TwoComponents.id_ne_zero, fun x => TwoComponents.comp_ne_id x.index⟩

/-! ### Zero objects and scalars -/

section Zero

attribute [local instance] LocallyDiscrete.preadditiveHom LocallyDiscrete.linearHom

variable (M : Type) [Monoid M]

open ZeroMonoidModel

/-- A zero object is a condensate of the empty sum, so a weak equivalence need not meet it: an
injective monoid map gives a weak equivalence of zero Gray monoids, which may leave objects
without any 1-morphism to a value. -/
theorem exists_isWeakEquivalence_unreachable :
    ∃ (D E : LinearGrayCat.{0, 0} ℚ (Fin 1)) (Φ : LinearGrayCat.Functor D E)
      (y : E.hom 0 0), Φ.IsWeakEquivalence ∧ ∀ x, IsEmpty (y ⟶ Φ.obj 0 0 x) := by
  let t : PUnit.{1} →* Multiplicative (ZMod 2) := 1
  refine ⟨_, _, zeroMap t, ⟨⟨Multiplicative.ofAdd 1⟩⟩, ⟨fun _ _ x y => ?_, fun _ _ y =>
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      (zero_hom₂_subsingleton (𝟙 y) (𝟙 y)).elim _ _⟩⟩, fun x => ⟨fun f => ?_⟩⟩
  · exact
      { faithful := ⟨fun {p q} _ _ _ => (zero_hom₂_subsingleton p q).elim _ _⟩
        full := ⟨fun {p q} η => ⟨eqToHom (Discrete.ext (Subsingleton.elim _ _)),
          (zero_hom₂_subsingleton _ _).elim _ _⟩⟩
        essSurj := ⟨fun g => ⟨⟨eqToHom (Discrete.ext (Subsingleton.elim _ _))⟩,
          ⟨eqToIso (Discrete.ext (Subsingleton.elim _ _))⟩⟩⟩ }
  · exact absurd (Discrete.eq_of_hom f.as : Multiplicative.ofAdd (1 : ZMod 2) = 1) (by decide)

/-- Non-example: forgetting all scalars reaches every object, is full and reaches every
1-morphism, but it is not faithful on 2-morphisms, so it is no weak equivalence. -/
theorem not_isWeakEquivalence_forgetScalars :
    ¬ (forgetScalars PUnit.{1}).IsWeakEquivalence := by
  intro h
  let x : ScalarTwoCat ℚ PUnit.{1} PUnit.{1} := ⟨PUnit.unit⟩
  have e : (𝟙 (𝟙 x) : 𝟙 x ⟶ 𝟙 x) = 0 :=
    (h.isEquivalence 0 0 x x).faithful.map_injective ((zero_hom₂_subsingleton _ _).elim _ _)
  exact one_ne_zero (congrArg ScalarTwoCat.Cell.val e : (1 : ℚ) = 0)

end Zero

/-! ### Detection -/

/-- Generating families detect: a 1-morphism is zero as soon as all its composites into them
are. -/
theorem detectedBy_of_generates {B : LinearTwoCat.{w, u} k} {α : Sort*} {p : α → B}
    (h : B.Generates p) : B.DetectedBy p := by
  intro y' y g H
  obtain ⟨n, a, f, f', s, r, hs⟩ := h y
  have hz : ∀ i, (ρ_ g).inv ≫ g ◁ (s i ≫ r i) ≫ (ρ_ g).hom = 0 := fun i => by
    have h₁ : IsZero (g ≫ f i ≫ f' i) :=
      (LinearTwoCat.isZero_comp_right (f' i) (H (a i) (f i))).of_iso (α_ _ _ _).symm
    rw [Bicategory.whiskerLeft_comp, h₁.eq_of_tgt (g ◁ s i) 0]
    simp
  refine (IsZero.iff_id_eq_zero _).2 ?_
  let L := AddMonoidHom.mk' (fun t : 𝟙 y ⟶ 𝟙 y => g ◁ t)
    (LocallyLinear.whiskerLeft_add (k := k) _)
  calc 𝟙 g = (ρ_ g).inv ≫ L (∑ i, s i ≫ r i) ≫ (ρ_ g).hom := by rw [hs]; simp [L]
    _ = ∑ i, (ρ_ g).inv ≫ g ◁ (s i ≫ r i) ≫ (ρ_ g).hom := by
      rw [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]; rfl
    _ = 0 := Finset.sum_eq_zero fun i _ => hz i

/-- One object does not detect two copies of the lines. -/
theorem not_detectedBy_one :
    ¬ (ScalarTwoCat.twoCat ℚ (Multiplicative (ZMod 2)) PUnit.{1}).DetectedBy
      (fun _ : PUnit.{1} => (⟨1⟩ : ScalarTwoCat ℚ (Multiplicative (ZMod 2)) PUnit.{1})) := by
  intro h
  let y : ScalarTwoCat ℚ (Multiplicative (ZMod 2)) PUnit.{1} := ⟨Multiplicative.ofAdd 1⟩
  refine ScalarTwoCat.not_isZero (𝟙 y) (h (𝟙 y) fun _ f => ?_)
  exact absurd (congrArg ScalarTwoCat.pt f.eq : Multiplicative.ofAdd (1 : ZMod 2) = 1) (by decide)

/-! ### Duals -/

/-- A 2-functor carries an identification of objects to one. -/
theorem map_eqToHom {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {a b : B}
    (h : a = b) : (F.map a b).obj (eqToHom h) = eqToHom (congrArg f h) := by
  subst h
  exact F.map_id a

/-- The unit is its own dual. -/
theorem isDualPair_unit {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    D.IsDualPair (D.unit i) (D.unit i) := by
  refine ⟨eqToHom (D.unit_tensor _), eqToHom (D.unit_tensor _).symm, ⟨eqToIso ?_⟩, ⟨eqToIso ?_⟩⟩ <;>
    simp [map_eqToHom]

variable (M : Type) [Monoid M]

/-- Lines over the objects `M` with trivial interchange. -/
noncomputable abbrev trivialLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ M PUnit.{1} (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    fun _ _ _ => (mul_one 1).symm

/-- A 1-morphism of lines between equal objects. -/
def arrow {M : Type} {a b : ScalarTwoCat ℚ M PUnit.{1}} (h : a.pt = b.pt) :
    ScalarTwoCat.Arrow a b :=
  ⟨PUnit.unit, by cases a; cases b; cases h; rfl⟩

/-- Parallel 1-morphisms of lines are equal. -/
theorem arrow_eq {M : Type} {a b : ScalarTwoCat ℚ M PUnit.{1}} (f g : a ⟶ b) : f = g :=
  ScalarTwoCat.Arrow.ext rfl

/-- Lines over a group of objects have duals. -/
theorem hasDuals_group (G : Type) [Group G] : (trivialLines G).HasDuals := by
  intro i j x
  refine ⟨⟨⟨x.pt⁻¹⟩, arrow (inv_mul_cancel x.pt), arrow (mul_inv_cancel x.pt).symm, ?_, ?_⟩,
    ⟨⟨x.pt⁻¹⟩, arrow (mul_inv_cancel x.pt), arrow (inv_mul_cancel x.pt).symm, ?_, ?_⟩⟩ <;>
    exact ⟨ScalarTwoCat.isoOfUnit _ _ 1 (arrow_eq _ _)⟩

/-- Lines over `0, 1` under multiplication do not have duals: `0` has none. -/
theorem not_hasDuals_zeroOne : ¬ (trivialLines (ZMod 2)).HasDuals := by
  intro h
  obtain ⟨⟨y, ev, -⟩, -⟩ := h (i := 0) (j := 0) (⟨0⟩ : ScalarTwoCat ℚ (ZMod 2) PUnit.{1})
  have e : y.pt * 0 = 1 := congrArg ScalarTwoCat.pt ev.eq
  rw [mul_zero] at e
  exact zero_ne_one e

/-- The delooping of super vector spaces has duals. -/
theorem hasDuals_delooping (k : Type 1) [Field k] :
    (Delooping.grayCat k (TensorCat.SuperVec k).1).HasDuals :=
  Delooping.hasDuals k _

end HigherFusion.WeakEquivalenceSanity
