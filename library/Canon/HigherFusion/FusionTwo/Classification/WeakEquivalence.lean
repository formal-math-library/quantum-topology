import Canon.HigherFusion.FusionTwo.Classification.Unit
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.TwoCore

/-!
# Duals and weak equivalences in linear Gray categories

Objects of a linear Gray category have duals when every 1-morphism of the tricategory has a left
and a right inverse up to adjunction, with zigzags isomorphic to identities.  A strict functor that
reaches every object is a weak equivalence when its 2-functors on morphisms become equivalences
after completion by direct sums and splittings of 2-idempotents.

## Main definitions

* `HigherFusion.LinearTwoCat.DetectedBy B p`: nonzero 1-morphisms are seen by a family of objects.
* `HigherFusion.LinearTwoCat.Generates B p`: every object is a condensate of sums of a family.
* `HigherFusion.LinearGrayCat.IsDualPair D x y`: `y` is a right dual of `x`.
* `HigherFusion.LinearGrayCat.HasDuals D`: every object has a left and a right dual.
* `HigherFusion.LinearGrayCat.Functor.IsWeakEquivalence Φ`: weak equivalences.
-/

universe w u

open CategoryTheory Bicategory Limits

namespace HigherFusion

variable {k : Type w} [Field k]

namespace LinearTwoCat

/-- A linear 2-category is *detected* by a family `p` of objects when a 1-morphism is zero as
soon as all its composites into objects of the family are zero.  If the categories of 1-morphisms
are semisimple and all 1-morphisms have adjoints, this says that the family generates the
2-category under direct sums and condensations. -/
def DetectedBy (B : LinearTwoCat.{w, u} k) {α : Sort*} (p : α → B) : Prop :=
  ∀ ⦃y' y : B⦄ (h : y' ⟶ y), (∀ (a : α) (f : y ⟶ p a), IsZero (h ≫ f)) → IsZero h

/-- An object `y` is a *condensate of sums* of a family `p` of objects when its identity is a
retract of a finite sum of composites through objects of the family: it is then a condensate of a
finite direct sum of them in the completion. -/
def IsCondensate (B : LinearTwoCat.{w, u} k) {α : Sort*} (p : α → B) (y : B) : Prop :=
  ∃ (n : ℕ) (a : Fin n → α) (f : ∀ i, y ⟶ p (a i)) (g : ∀ i, p (a i) ⟶ y)
    (s : ∀ i, 𝟙 y ⟶ f i ≫ g i) (r : ∀ i, f i ≫ g i ⟶ 𝟙 y), ∑ i, s i ≫ r i = 𝟙 (𝟙 y)

/-- A family `p` of objects *generates* a linear 2-category under direct sums and condensations
when every object is a condensate of sums of it. -/
def Generates (B : LinearTwoCat.{w, u} k) {α : Sort*} (p : α → B) : Prop :=
  ∀ y : B, B.IsCondensate p y

/-- A strict 2-functor preserves condensates of sums. -/
theorem IsCondensate.map {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {α : Sort*} {p : α → B} {y : B} (hy : B.IsCondensate p y) :
    C.IsCondensate (fun t => F (p t)) (F y) := by
  obtain ⟨n, a, f, g, s, r, h⟩ := hy
  have := (Φ.linear y y).1
  refine ⟨n, a, fun t => (Φ.map _ _).obj (f t), fun t => (Φ.map _ _).obj (g t),
    fun t => eqToHom (Φ.map_id y).symm ≫ (Φ.map y y).map (s t) ≫ eqToHom (Φ.map_comp _ _),
    fun t => eqToHom (Φ.map_comp _ _).symm ≫ (Φ.map y y).map (r t) ≫ eqToHom (Φ.map_id y), ?_⟩
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← CategoryTheory.Functor.map_comp_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.Functor.map_sum, h,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- All the objects generate. -/
theorem generates_id (B : LinearTwoCat.{w, u} k) : B.Generates (id : B → B) := fun y =>
  ⟨1, fun _ => y, fun _ => 𝟙 y, fun _ => 𝟙 y, fun _ => (λ_ (𝟙 y)).inv, fun _ => (λ_ (𝟙 y)).hom,
    (Fin.sum_univ_one _).trans (λ_ (𝟙 y)).inv_hom_id⟩

/-- A family generates when it generates each object of a generating family. -/
theorem Generates.trans {B : LinearTwoCat.{w, u} k} {α β : Sort*} {p : α → B} {q : β → B}
    (hp : B.Generates p)
    (hq : ∀ a, B.IsCondensate q (p a)) : B.Generates q := by
  intro y
  obtain ⟨n, a, f, g, s, r, h⟩ := hp y
  choose m b f' g' s' r' h' using fun i => hq (a i)
  refine ⟨_, fun x => b _ (finSigmaFinEquiv.symm x).2,
    fun x => f _ ≫ f' _ (finSigmaFinEquiv.symm x).2,
    fun x => g' _ (finSigmaFinEquiv.symm x).2 ≫ g _,
    fun x => s _ ≫ f _ ◁ ((λ_ _).inv ≫ s' _ (finSigmaFinEquiv.symm x).2 ▷ g _ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv,
    fun x => (α_ _ _ _).hom ≫ f _ ◁ ((α_ _ _ _).inv ≫ r' _ (finSigmaFinEquiv.symm x).2 ▷ g _ ≫
      (λ_ _).hom) ≫ r _, ?_⟩
  rw [Equiv.sum_comp finSigmaFinEquiv.symm (fun z : Σ i, Fin (m i) => (s z.1 ≫ f z.1 ◁
      ((λ_ _).inv ≫ s' z.1 z.2 ▷ g z.1 ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      ((α_ _ _ _).hom ≫ f z.1 ◁ ((α_ _ _ _).inv ≫ r' z.1 z.2 ▷ g z.1 ≫ (λ_ _).hom) ≫ r z.1)),
    Fintype.sum_sigma, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc]
  let L := AddMonoidHom.mk' (fun t : g i ⟶ g i => f i ◁ t)
    (LocallyLinear.whiskerLeft_add (k := k) _)
  let R := AddMonoidHom.mk' (fun t : 𝟙 (p (a i)) ⟶ 𝟙 (p (a i)) => t ▷ g i)
    fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  change s i ≫ (∑ j, L ((λ_ _).inv ≫ R (s' i j ≫ r' i j) ≫ (λ_ _).hom)) ≫ r i = _
  rw [← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← map_sum, h' i]
  simp [L, R]

/-- Whiskering a zero 1-morphism gives a zero 1-morphism. -/
theorem isZero_comp_left {B : LinearTwoCat.{w, u} k} {a b c : B} (f : a ⟶ b) {g : b ⟶ c}
    (h : IsZero g) : IsZero (f ≫ g) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← Bicategory.whiskerLeft_id, h.eq_of_src (𝟙 g) 0]
  simpa using LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ g)

/-- Whiskering a zero 1-morphism gives a zero 1-morphism. -/
theorem isZero_comp_right {B : LinearTwoCat.{w, u} k} {a b c : B} {f : a ⟶ b} (g : b ⟶ c)
    (h : IsZero f) : IsZero (f ≫ g) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← Bicategory.id_whiskerRight, h.eq_of_src (𝟙 f) 0]
  simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ f) g

end LinearTwoCat

namespace LinearGrayCat

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

/-- `y : hom j i` is a *right dual* of `x : hom i j`, and `x` a left dual of `y`: there are
1-morphisms `y ⊗ x ⟶ 1` and `1 ⟶ x ⊗ y` whose two zigzags are isomorphic to identities. -/
def IsDualPair {i j : ι} (x : D.hom i j) (y : D.hom j i) : Prop :=
  ∃ (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y),
    Nonempty (eqToHom (D.unit_tensor x).symm ≫ ((D.right x).map _ _).obj coev ≫
        eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≫
          eqToHom (D.tensor_unit x) ≅ 𝟙 x) ∧
      Nonempty (eqToHom (D.tensor_unit y).symm ≫ ((D.left y).map _ _).obj coev ≫
        eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≫
          eqToHom (D.unit_tensor y) ≅ 𝟙 y)

/-- Every object of every 2-category of morphisms has a left and a right dual. -/
def HasDuals : Prop :=
  ∀ {i j : ι} (x : D.hom i j), (∃ y, D.IsDualPair x y) ∧ ∃ y, D.IsDualPair y x

/-- The objects `i` and `j` are *biequivalent* when there are `x` from `i` to `j` and `y` from `j`
to `i` whose composites in both orders are equivalent to the units. -/
def Biequivalent (i j : ι) : Prop :=
  ∃ (x : D.hom i j) (y : D.hom j i), Equivalent (D.hom i i) (D.tensor x y) (D.unit i) ∧
    Equivalent (D.hom j j) (D.tensor y x) (D.unit j)

variable {D}

/-- Every object is biequivalent to itself. -/
theorem Biequivalent.refl (i : ι) : D.Biequivalent i i :=
  have h : Equivalent (D.hom i i) (D.tensor (D.unit i) (D.unit i)) (D.unit i) := by
    rw [D.unit_tensor]
    exact ⟨𝟙 _, .id _⟩
  ⟨D.unit i, D.unit i, h, h⟩

instance (i : ι) : Nonempty {j // D.Biequivalent j i} := ⟨⟨i, .refl i⟩⟩

namespace Functor

variable {ι' ι'' : Type} {E : LinearGrayCat.{w, u} k ι'} {F : LinearGrayCat.{w, u} k ι''}
  {f : ι → ι'} {g : ι' → ι''}

/-- Let `Φ` be a strict functor of linear Gray categories whose map `f` of objects reaches every
object of `E` up to biequivalence.  As a functor of categories enriched in linear 2-categories, `Φ`
is a *weak equivalence* when its 2-functors `D.hom i j ⟶ E.hom (f i) (f j)` become equivalences once
both sides are completed by direct sums and by splittings of 2-idempotents: they are equivalences on
every category `x ⟶ y` of 1-morphisms, and every object of `E.hom (f i) (f j)` is a condensate of a
finite sum of values, that is, a 2-retract of their direct sum in the completion.

An object of `E.hom (f i) (f j)` need not be equivalent to a value: `Vec` reaches `Vec × Vec` as a
direct sum, and `Vec × Vec` reaches `Vec` as a retract.  When the 2-categories of morphisms are
complete already, as those of multifusion 2-categories are, it must be, and the weak equivalences
are the equivalences.  With one object these are the weak equivalences of linear monoidal
2-categories.

See more: lurie-htt p.875
See more: dhjnppry-classification-fusion-2 p.20
Convention: for functors that reach every object up to biequivalence, so that (2) holds, as on a fixed set of objects; `S` is linear 2-categories with the maps that `2LocKar → 2Kar` inverts: weaker than equivalences unless complete, stricter if some `x ⟶ y` lacks sums or splittings; strict functors, any field. -/
structure IsWeakEquivalence [∀ j, Nonempty {i // E.Biequivalent (f i) j}] (Φ : Functor D E f) :
    Prop where
  /-- The functors on the categories of 1-morphisms are equivalences. -/
  isEquivalence (i j : ι) (x y : D.hom i j) : ((Φ.fn i j).map x y).IsEquivalence
  /-- The values generate the 2-categories of morphisms of the target. -/
  generates (i j : ι) : (E.hom (f i) (f j)).Generates (Φ.obj i j)

/-- An identity functor is a weak equivalence. -/
theorem isWeakEquivalence_id (D : LinearGrayCat.{w, u} k ι) :
    IsWeakEquivalence (Functor.id D) where
  isEquivalence _ _ x y := inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence
  generates i j := (D.hom i j).generates_id

/-- Weak equivalences compose. -/
theorem IsWeakEquivalence.comp [∀ j, Nonempty {i // E.Biequivalent (f i) j}]
    [∀ l, Nonempty {j // F.Biequivalent (g j) l}] [∀ l, Nonempty {i // F.Biequivalent (g (f i)) l}]
    {Φ : Functor D E f} {Ψ : Functor E F g} (hΦ : IsWeakEquivalence Φ) (hΨ : IsWeakEquivalence Ψ) :
    IsWeakEquivalence (Φ.comp Ψ) where
  isEquivalence i j x y := by
    have := hΦ.isEquivalence i j x y
    have := hΨ.isEquivalence (f i) (f j) (Φ.obj i j x) (Φ.obj i j y)
    exact inferInstanceAs ((Φ.fn i j).map x y ⋙ (Ψ.fn _ _).map _ _).IsEquivalence
  generates i j := (hΨ.generates (f i) (f j)).trans fun z => (hΦ.generates i j z).map (Ψ.fn _ _)

end Functor

end LinearGrayCat

end HigherFusion
