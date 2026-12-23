import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Family
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Operations on multiplicative families

Multiplication with a free target index removes all transports from calculations. With it we pull
families back along homomorphisms, compose isomorphisms of families, and show that over a group
commutativity and equality of isomorphisms are tested on generators.

* `CategoryTheory.MulFamily.mulTo`: multiplication into any index equal to the sum.
* `CategoryTheory.MulFamily.comap`: pullback along a homomorphism.
* `CategoryTheory.MulFamily.isComm_of_closure`: commutativity is tested on generators.
* `CategoryTheory.MulFamily.Equiv.ext_of_closure`: isomorphisms agree when they do on generators.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace CategoryTheory.MulFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section AddMonoid

variable {A : Type w} [AddMonoid A] (F G H : MulFamily A C)

/-- Multiplication into an index equal to the sum. -/
def mulTo (a b : A) {s : A} (h : a + b = s) : F.obj a ⊗ F.obj b ≅ F.obj s :=
  F.mulIso a b ≪≫ eqToIso (congrArg F.obj h)

theorem mulTo_rfl (a b : A) : F.mulTo a b rfl = F.mulIso a b := by
  ext; simp [mulTo]

/-- Associativity with free indices. -/
theorem mulTo_assoc (a b c : A) {p q s : A} (hp : a + b = p) (hq : b + c = q) (hs : p + c = s)
    (hs' : a + q = s) : (F.mulTo a b hp).hom ▷ F.obj c ≫ (F.mulTo p c hs).hom =
      (α_ _ _ _).hom ≫ F.obj a ◁ (F.mulTo b c hq).hom ≫ (F.mulTo a q hs').hom := by
  subst hp hq hs
  simp only [mulTo, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  have h := F.assoc a b c
  rw [← cancel_mono (eqToHom (congrArg F.obj (add_assoc a b c)))]
  simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h

/-- Multiplication by the unit on the left, with a free index. -/
theorem unit_mulTo (a : A) (h : 0 + a = a) :
    F.unitIso.hom ▷ F.obj a ≫ (F.mulTo 0 a h).hom = (λ_ (F.obj a)).hom :=
  (F.left_unit a).symm

/-- Multiplication by the unit on the right, with a free index. -/
theorem mulTo_unit (a : A) (h : a + 0 = a) :
    F.obj a ◁ F.unitIso.hom ≫ (F.mulTo a 0 h).hom = (ρ_ (F.obj a)).hom :=
  (F.right_unit a).symm

variable {F G H}

namespace Equiv

/-- Multiplicativity with a free index. -/
theorem mulTo (e : F.Equiv G) (a b : A) {s : A} (h : a + b = s) :
    (F.mulTo a b h).hom ≫ (e.app s).hom =
      ((e.app a).hom ⊗ₘ (e.app b).hom) ≫ (G.mulTo a b h).hom := by
  subst h
  simpa [MulFamily.mulTo] using e.mul a b

/-- An isomorphism of families commutes with equalities of indices. -/
theorem app_cast (e : F.Equiv G) {x y : A} (h : x = y) :
    eqToHom (congrArg F.obj h) ≫ (e.app y).hom = (e.app x).hom ≫ eqToHom (congrArg G.obj h) := by
  subst h; simp

/-- The identity isomorphism of a family. -/
@[simps]
protected def refl (F : MulFamily A C) : F.Equiv F where
  app _ := Iso.refl _
  unit := by simp
  mul := by simp

/-- The inverse of an isomorphism of families. -/
@[simps]
protected def symm (e : F.Equiv G) : G.Equiv F where
  app a := (e.app a).symm
  unit := by simp [← e.unit]
  mul a b := by
    rw [← cancel_mono (e.app (a + b)).hom]
    simp [e.mul]

/-- The composite of isomorphisms of families. -/
@[simps]
protected def trans (e : F.Equiv G) (f : G.Equiv H) : F.Equiv H where
  app a := e.app a ≪≫ f.app a
  unit := by simp [← f.unit, ← e.unit]
  mul a b := by
    rw [Iso.trans_hom, reassoc_of% e.mul, f.mul]
    simp

end Equiv

/-- Pullback of a family along a homomorphism. -/
@[simps obj]
def comap {B : Type w'} [AddMonoid B] (φ : B →+ A) (F : MulFamily A C) : MulFamily B C where
  obj b := F.obj (φ b)
  unitIso := F.unitIso ≪≫ eqToIso (congrArg F.obj φ.map_zero.symm)
  mulIso a b := F.mulTo (φ a) (φ b) (φ.map_add a b).symm
  assoc a b c := by
    have h := F.mulTo_assoc (φ a) (φ b) (φ c) (φ.map_add a b).symm (φ.map_add b c).symm
      (s := φ (a + (b + c))) (by rw [← map_add, add_assoc]) (map_add φ a _).symm
    refine Eq.trans ?_ h
    simp [mulTo]
  left_unit a := by
    rw [← F.unit_mulTo (φ a) (zero_add _)]
    simp only [Iso.trans_hom, eqToIso.hom, comp_whiskerRight, Category.assoc, mulTo]
    rw [F.eqToHom_whiskerRight_mulIso_assoc φ.map_zero.symm]
    simp
  right_unit a := by
    rw [← F.mulTo_unit (φ a) (add_zero _)]
    simp only [Iso.trans_hom, eqToIso.hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mulTo]
    rw [F.whiskerLeft_eqToHom_mulIso_assoc (φ a) φ.map_zero.symm]
    simp

theorem comap_mulTo {B : Type w'} [AddMonoid B] (φ : B →+ A) (F : MulFamily A C) (a b : B)
    {s : B} (h : a + b = s) :
    ((F.comap φ).mulTo a b h).hom = (F.mulTo (φ a) (φ b) (by rw [← map_add, h])).hom := by
  subst h
  simp only [mulTo, comap, Iso.trans_hom, eqToIso.hom, Category.assoc]
  congr 1
  exact Category.comp_id _

/-- Isomorphic families have isomorphic pullbacks. -/
def Equiv.comap {B : Type w'} [AddMonoid B] (φ : B →+ A) (e : F.Equiv G) :
    (F.comap φ).Equiv (G.comap φ) where
  app b := e.app (φ b)
  unit := by
    simp only [MulFamily.comap, Iso.trans_hom, eqToIso.hom, Category.assoc, ← e.unit]
    congr 1
    exact e.app_cast φ.map_zero.symm
  mul a b := e.mulTo (φ a) (φ b) (φ.map_add a b).symm

end AddMonoid

section AddGroup

variable {A : Type w} [AddGroup A] (F : MulFamily A C)

/-- Over a group, tensoring with a member on the right is faithful. -/
theorem whiskerRight_injective (a : A) {X Y : C} {f g : X ⟶ Y}
    (h : f ▷ F.obj a = g ▷ F.obj a) : f = g := by
  let i : F.obj a ⊗ F.obj (-a) ≅ 𝟙_ C := F.mulTo a (-a) (add_neg_cancel a) ≪≫ F.unitIso.symm
  have key : ∀ {k : X ⟶ Y}, k = (ρ_ X).inv ≫ X ◁ i.inv ≫ (α_ _ _ _).inv ≫
      (k ▷ F.obj a) ▷ F.obj (-a) ≫ (α_ _ _ _).hom ≫ Y ◁ i.hom ≫ (ρ_ Y).hom := fun {k} => by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
    simp
  exact (key (k := f)).trans (by rw [h]; exact (key (k := g)).symm)

/-- Over a group, tensoring with a member on the left is faithful. -/
theorem whiskerLeft_injective (a : A) {X Y : C} {f g : X ⟶ Y}
    (h : F.obj a ◁ f = F.obj a ◁ g) : f = g := by
  let i : F.obj (-a) ⊗ F.obj a ≅ 𝟙_ C := F.mulTo (-a) a (neg_add_cancel a) ≪≫ F.unitIso.symm
  have key : ∀ {k : X ⟶ Y}, k = (λ_ X).inv ≫ i.inv ▷ X ≫ (α_ _ _ _).hom ≫
      F.obj (-a) ◁ F.obj a ◁ k ≫ (α_ _ _ _).inv ≫ i.hom ▷ Y ≫ (λ_ Y).hom := fun {k} => by
    rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
    simp
  exact (key (k := f)).trans (by rw [h]; exact (key (k := g)).symm)

variable {F} {G : MulFamily A C}

/-- Isomorphisms of families over a group agree as soon as they agree on generators. -/
theorem Equiv.ext_of_closure {e f : F.Equiv G} (S : Set A) (hS : AddSubgroup.closure S = ⊤)
    (h : ∀ a ∈ S, e.app a = f.app a) : e = f := by
  have key : ∀ a, a ∈ AddSubgroup.closure S → (e.app a).hom = (f.app a).hom := fun a ha => by
    induction ha using AddSubgroup.closure_induction with
    | mem x hx => rw [h x hx]
    | zero => rw [← cancel_epi F.unitIso.hom, e.unit, f.unit]
    | add x y _ _ hx hy => rw [← cancel_epi (F.mulIso x y).hom, e.mul, f.mul, hx, hy]
    | neg x _ hx =>
      have h₀ : (e.app 0).hom = (f.app 0).hom := by
        rw [← cancel_epi F.unitIso.hom, e.unit, f.unit]
      have := e.mulTo x (-x) (add_neg_cancel x)
      rw [h₀, f.mulTo x (-x) (add_neg_cancel x), cancel_mono, hx, tensorHom_def,
        tensorHom_def, cancel_epi] at this
      exact (G.whiskerLeft_injective x this).symm
  ext a
  exact key a (hS ▸ AddSubgroup.mem_top a)

end AddGroup

section Comm

variable [BraidedCategory C]

/-- Commutativity with a free index. -/
theorem IsComm.mulTo {A : Type w} [AddCommMonoid A] {F : MulFamily A C} (hF : F.IsComm) (a b : A)
    {s : A} (h : a + b = s) (h' : b + a = s) :
    (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulTo b a h').hom = (F.mulTo a b h).hom := by
  subst h
  simpa [MulFamily.mulTo] using hF a b

/-- A pullback of a commutative family is commutative. -/
theorem IsComm.comap {A : Type w} [AddCommMonoid A] {B : Type w'} [AddCommMonoid B]
    {F : MulFamily A C} (hF : F.IsComm) (φ : B →+ A) : (F.comap φ).IsComm := fun a b => by
  have := hF.mulTo (φ a) (φ b) (s := φ (a + b)) (φ.map_add a b).symm
    (by rw [← map_add, add_comm])
  refine Eq.trans ?_ this
  simp only [MulFamily.comap, MulFamily.mulTo, Iso.trans_hom, eqToIso.hom, Category.assoc]
  congr 2
  exact eqToHom_trans _ _

variable {A : Type w} [AddCommGroup A] {F : MulFamily A C}

/-- The indices commuting with `a` are closed under sums, and differences of such commute. -/
theorem commutes_add_iff (a b c : A)
    (hb : (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulTo b a (add_comm b a)).hom = (F.mulIso a b).hom) :
    (β_ (F.obj a) (F.obj (b + c))).hom ≫ (F.mulTo (b + c) a (add_comm _ a)).hom =
        (F.mulIso a (b + c)).hom ↔
      (β_ (F.obj a) (F.obj c)).hom ≫ (F.mulTo c a (add_comm c a)).hom = (F.mulIso a c).hom := by
  simp only [← mulTo_rfl] at hb ⊢
  rw [← cancel_epi (F.obj a ◁ (F.mulTo b c rfl).hom), BraidedCategory.braiding_naturality_right_assoc,
    F.mulTo_assoc b c a rfl (add_comm c a) (add_comm (b + c) a) (add_left_comm b a c),
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (α_ (F.obj a) (F.obj b) (F.obj c)).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← F.mulTo_assoc a b c rfl rfl (add_assoc a b c) rfl, ← hb]
  simp only [comp_whiskerRight, Category.assoc, cancel_epi]
  rw [F.mulTo_assoc b a c (add_comm b a) rfl (add_assoc a b c)
      (add_left_comm b a c), cancel_epi, ← MonoidalCategory.whiskerLeft_comp_assoc, cancel_mono]
  exact ⟨fun h => F.whiskerLeft_injective b h, fun h => by rw [h]⟩

/-- The member at zero commutes with every member. -/
theorem commutes_zero (a : A) :
    (β_ (F.obj a) (F.obj 0)).hom ≫ (F.mulTo 0 a (add_comm 0 a)).hom = (F.mulIso a 0).hom := by
  rw [← cancel_epi (F.obj a ◁ F.unitIso.hom), BraidedCategory.braiding_naturality_right_assoc,
    braiding_tensorUnit_right]
  simp only [← mulTo_rfl, Category.assoc]
  have h₁ := F.unit_mulTo a (zero_add a)
  have h₂ := F.mulTo_unit a (add_zero a)
  simp only [mulTo, Iso.trans_hom, eqToIso.hom] at h₁ h₂ ⊢
  rw [← cancel_mono (eqToHom (congrArg F.obj (add_zero a)))]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rw [h₁, h₂]
  simp

end Comm

section Symmetric

/-- A family over a group is commutative as soon as generators commute. -/
theorem isComm_of_closure [SymmetricCategory C] {A : Type w} [AddCommGroup A] (F : MulFamily A C)
    (S : Set A) (hS : AddSubgroup.closure S = ⊤)
    (h : ∀ a ∈ S, ∀ b ∈ S,
      (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulTo b a (add_comm b a)).hom = (F.mulIso a b).hom) :
    F.IsComm := by
  let P : A → A → Prop := fun a b =>
    (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulTo b a (add_comm b a)).hom = (F.mulIso a b).hom
  have symm : ∀ a b, P a b → P b a := fun a b hab => by
    change _ = _
    rw [← cancel_epi (β_ (F.obj a) (F.obj b)).hom, SymmetricCategory.symmetry_assoc]
    have key : ∀ s (e : a + b = s) (e' : b + a = s),
        (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulTo b a e').hom = (F.mulTo a b e).hom := by
      intro s e e'; subst e; rw [mulTo_rfl]; exact hab
    rw [← F.mulTo_rfl b a, key _ (add_comm a b) rfl]
  have right : ∀ a, (∀ b ∈ S, P a b) → ∀ b, P a b := fun a ha b => by
    have hb : b ∈ AddSubgroup.closure S := hS ▸ AddSubgroup.mem_top b
    induction hb using AddSubgroup.closure_induction with
    | mem x hx => exact ha x hx
    | zero => exact commutes_zero a
    | add x y _ _ hx hy => exact (commutes_add_iff a x y hx).2 hy
    | neg x _ hx =>
      refine (commutes_add_iff a x (-x) hx).1 ?_
      exact Eq.ndrec (motive := P a) (commutes_zero a) (add_neg_cancel x).symm
  intro a b
  have hab := right a (fun s hs => symm s a (right s (h s hs) a)) b
  refine Eq.trans ?_ hab
  simp [mulTo]

end Symmetric

end CategoryTheory.MulFamily
