import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.IntPowers
import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Operations
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Families over the integers

A multiplicative family over the integers is its member in degree one: that member may be any
invertible object, an isomorphism of such members extends uniquely to the families, and the family
is commutative exactly when the member braids trivially with itself.

* `CategoryTheory.MulFamily.exists_int`: every invertible object is the degree one member of a
  family.
* `CategoryTheory.MulFamily.isComm_int`: commutativity from a trivial self-braiding.
* `CategoryTheory.MulFamily.exists_equiv_int`: isomorphisms extend from degree one.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring with an object that has a two-sided inverse is an equivalence. -/
theorem tensorRight_isEquivalence_of_inverse {L L' : C} (e : L' ⊗ L ≅ 𝟙_ C)
    (e' : L ⊗ L' ≅ 𝟙_ C) : (tensorRight L).IsEquivalence :=
  (Equivalence.mk (tensorRight L) (tensorRight L')
    (NatIso.ofComponents (fun X => (α_ _ _ _ ≪≫ whiskerLeftIso X e' ≪≫ ρ_ X).symm)
      (fun f => by
        dsimp
        simp only [Category.assoc, whiskerLeftIso_hom, Iso.symm_hom]
        rw [reassoc_of% rightUnitor_inv_naturality, ← whisker_exchange_assoc,
          associator_inv_naturality_left]))
    (NatIso.ofComponents (fun X => α_ _ _ _ ≪≫ whiskerLeftIso X e ≪≫ ρ_ X)
      (fun f => by
        dsimp
        simp only [Category.assoc, whiskerLeftIso_hom]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality]))).isEquivalence_functor

namespace MulFamily

/-- The members of a family over the integers are invertible. -/
theorem tensorRight_obj_isEquivalence (F : MulFamily ℤ C) (a : ℤ) :
    (tensorRight (F.obj a)).IsEquivalence :=
  tensorRight_isEquivalence_of_inverse (F.mulTo (-a) a (neg_add_cancel a) ≪≫ F.unitIso.symm)
    (F.mulTo a (-a) (add_neg_cancel a) ≪≫ F.unitIso.symm)

/-- Every invertible object is the member in degree one of a family over the integers. -/
theorem exists_int {L L' : C} (e : L' ⊗ L ≅ 𝟙_ C) (e' : L ⊗ L' ≅ 𝟙_ C) :
    ∃ F : MulFamily ℤ C, Nonempty (F.obj 1 ≅ L) := by
  have := tensorRight_isEquivalence_of_inverse e e'
  exact ⟨(InvertibleTower.ofInverse L' e).mulFamily, ⟨(InvertibleTower.ofInverse L' e).oneIso.symm⟩⟩

/-- An isomorphism of the members in degree one of two families over the integers extends to an
isomorphism of families, in exactly one way. -/
theorem exists_equiv_int (F G : MulFamily ℤ C) (i : F.obj 1 ≅ G.obj 1) :
    ∃! e : F.Equiv G, e.app 1 = i := by
  have := F.tensorRight_obj_isEquivalence 1
  let step : ∀ n : ℤ, (F.obj n ≅ G.obj n) ≃ (F.obj (n + 1) ≅ G.obj (n + 1)) := fun n =>
    (Functor.FullyFaithful.ofFullyFaithful (tensorRight (F.obj 1))).isoEquiv.trans
      { toFun := fun j => (F.mulIso n 1).symm ≪≫ j ≪≫ whiskerLeftIso (G.obj n) i ≪≫ G.mulIso n 1
        invFun := fun j => F.mulIso n 1 ≪≫ j ≪≫ (G.mulIso n 1).symm ≪≫
          whiskerLeftIso (G.obj n) i.symm
        left_inv := fun j => by ext; simp
        right_inv := fun j => by ext; simp }
  let app : ∀ n, F.obj n ≅ G.obj n :=
    intRecEquiv (P := fun n => F.obj n ≅ G.obj n) (F.unitIso.symm ≪≫ G.unitIso) step
  have happ : ∀ n, app (n + 1) = step n (app n) := intRecEquiv_succ _ _
  have hstep : ∀ (n : ℤ) (j : F.obj n ≅ G.obj n), (step n j).hom =
      (F.mulIso n 1).inv ≫ j.hom ▷ F.obj 1 ≫ G.obj n ◁ i.hom ≫ (G.mulIso n 1).hom :=
    fun _ _ => rfl
  have h₀ : F.unitIso.hom ≫ (app 0).hom = G.unitIso.hom := by simp [app]
  have cast : ∀ {x y : ℤ} (h : x = y),
      eqToHom (congrArg F.obj h) ≫ (app y).hom = (app x).hom ≫ eqToHom (congrArg G.obj h) := by
    intro x y h; subst h; simp
  have h₁ : app 1 = i := by
    have hs : (app (0 + 1)).hom = eqToHom (congrArg F.obj (zero_add 1)) ≫ i.hom ≫
        eqToHom (congrArg G.obj (zero_add 1).symm) := by
      rw [← cancel_epi (F.unitIso.hom ▷ F.obj 1 ≫ (F.mulIso 0 1).hom), happ]
      have hF := F.left_unit 1
      have hG := G.left_unit 1
      simp only [hstep, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, h₀]
      rw [← reassoc_of% hF, ← whisker_exchange_assoc, ← reassoc_of% leftUnitor_naturality i.hom,
        hG]
      simp
    ext
    rw [← cancel_epi (eqToHom (congrArg F.obj (zero_add 1))), cast (zero_add 1), hs]
    simp
  have hmul : ∀ a, (F.mulIso a 1).hom ≫ (app (a + 1)).hom =
      ((app a).hom ⊗ₘ (app 1).hom) ≫ (G.mulIso a 1).hom := fun a => by
    rw [happ, h₁]
    simp [hstep, tensorHom_def]
  let P : ℤ → Prop := fun b => ∀ a, (F.mulIso a b).hom ≫ (app (a + b)).hom =
      ((app a).hom ⊗ₘ (app b).hom) ≫ (G.mulIso a b).hom
  have hP : ∀ b, P b ↔ P (b + 1) := fun b => by
    have key : ∀ a, ((F.mulIso a b).hom ≫ (app (a + b)).hom) ▷ F.obj 1 ≫
          G.obj (a + b) ◁ (app 1).hom ≫ (G.mulTo (a + b) 1 (add_assoc a b 1)).hom =
        (α_ _ _ _).hom ≫ F.obj a ◁ (F.mulIso b 1).hom ≫ (F.mulIso a (b + 1)).hom ≫
          (app (a + (b + 1))).hom := fun a => by
      have hA := F.mulTo_assoc a b 1 (s := a + (b + 1)) rfl rfl (add_assoc a b 1) rfl
      simp only [mulTo_rfl] at hA
      rw [← reassoc_of% hA, comp_whiskerRight, Category.assoc]
      simp only [mulTo, Iso.trans_hom, eqToIso.hom, Category.assoc]
      rw [cast (add_assoc a b 1), reassoc_of% hmul (a + b), tensorHom_def_assoc]
    have key' : ∀ a, (((app a).hom ⊗ₘ (app b).hom) ≫ (G.mulIso a b).hom) ▷ F.obj 1 ≫
          G.obj (a + b) ◁ (app 1).hom ≫ (G.mulTo (a + b) 1 (add_assoc a b 1)).hom =
        (α_ _ _ _).hom ≫ F.obj a ◁ (F.mulIso b 1).hom ≫
          ((app a).hom ⊗ₘ (app (b + 1)).hom) ≫ (G.mulIso a (b + 1)).hom := fun a => by
      have hB := G.mulTo_assoc a b 1 (s := a + (b + 1)) rfl rfl (add_assoc a b 1) rfl
      rw [mulTo_rfl G a b, mulTo_rfl G b 1, mulTo_rfl G a (b + 1)] at hB
      rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, hB,
        ← tensorHom_def_assoc, associator_naturality_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, ← hmul b, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
      simp
    constructor
    · intro h a
      rw [← cancel_epi (F.obj a ◁ (F.mulIso b 1).hom), ← cancel_epi (α_ _ _ _).hom, ← key, ← key',
        h a]
    · intro h a
      refine F.whiskerRight_injective 1
        ((cancel_mono (G.obj (a + b) ◁ (app 1).hom ≫
          (G.mulTo (a + b) 1 (add_assoc a b 1)).hom)).1 ?_)
      rw [key, key', h a]
  have all : ∀ b, P b := fun b => by
    induction b using Int.induction_on with
    | zero =>
      intro a
      rw [← cancel_epi (F.obj a ◁ F.unitIso.hom)]
      have hF := F.right_unit a
      have hG := G.right_unit a
      rw [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₀,
        whisker_exchange_assoc, ← cancel_mono (eqToHom (congrArg G.obj (add_zero a)))]
      simp only [Category.assoc]
      rw [← hG, ← cast (add_zero a), ← reassoc_of% hF, rightUnitor_naturality]
    | succ n ih => exact (hP _).1 ih
    | pred n ih =>
      exact (hP _).2 (Eq.ndrec (motive := P) ih (sub_add_cancel (-(n : ℤ)) 1).symm)
  refine ⟨⟨app, h₀, fun a b => all b a⟩, h₁, fun e he => ?_⟩
  refine Equiv.ext_of_closure {1} (by ext x; simp) ?_
  rintro a rfl
  exact he.trans h₁.symm

/-- A family over the integers whose member in degree one braids trivially with itself is
commutative. -/
theorem isComm_int [SymmetricCategory C] (F : MulFamily ℤ C)
    (h : (β_ (F.obj 1) (F.obj 1)).hom = 𝟙 _) : F.IsComm := by
  refine F.isComm_of_closure {1} (by ext x; simp) ?_
  rintro a rfl b rfl
  simp [mulTo, h]

/-- A trivial self-braiding transports along isomorphisms. -/
theorem braiding_self_eq_id_of_iso [BraidedCategory C] {X Y : C} (i : X ≅ Y)
    (h : (β_ Y Y).hom = 𝟙 _) : (β_ X X).hom = 𝟙 _ := by
  rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, h]
  simp

/-- An invertible object with trivial self-braiding has coherently commuting integer powers. -/
theorem exists_isComm_int [SymmetricCategory C] {L L' : C} (e : L' ⊗ L ≅ 𝟙_ C)
    (h : (β_ L L).hom = 𝟙 _) : ∃ F : MulFamily ℤ C, F.IsComm ∧ Nonempty (F.obj 1 ≅ L) := by
  obtain ⟨F, ⟨i⟩⟩ := exists_int e (β_ L L' ≪≫ e)
  exact ⟨F, F.isComm_int (braiding_self_eq_id_of_iso i h), ⟨i⟩⟩

end MulFamily

end CategoryTheory
