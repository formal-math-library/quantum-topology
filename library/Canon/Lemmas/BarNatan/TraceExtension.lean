/-
Traces extended from a family of objects to the direct sums of these objects.
-/
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.Data.Fintype.BigOperators

/-!
# Traces and direct sums

Let `S` be a family of objects of a preadditive category `C` such that every object of `C` is a
direct sum of objects of the family, or a direct summand of such a sum
(`CategoryTheory.Preadditive.IsSummandOfSum`).  Then a trace on `C` is the same as a trace on the
objects of the family.

## Main results

* `CategoryTheory.Preadditive.Trace.exists_extension`: a trace on the objects of the family extends
  to `C`.
* `CategoryTheory.Preadditive.Trace.toFun_eq_of_forall`: the extension is unique.
-/

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {A : Type*} [AddCommGroup A] {ι : Type*}

/-- The identity of `X` is a finite sum of composites through objects of the family `S`: the object
`X` is a direct summand of a finite direct sum of objects of the family. -/
def IsSummandOfSum (S : ι → C) (X : C) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ι) (p : ∀ j, X ⟶ S (a j)) (i : ∀ j, S (a j) ⟶ X),
    ∑ j, p j ≫ i j = 𝟙 X

variable {S : ι → C}

/-- The objects of the family are summands. -/
theorem isSummandOfSum_self (a : ι) : IsSummandOfSum S (S a) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩

/-- An object whose identity is the sum of two composites through summands is a summand. -/
theorem IsSummandOfSum.of_add {X Y Z : C} (hY : IsSummandOfSum S Y) (hZ : IsSummandOfSum S Z)
    {p : X ⟶ Y} {i : Y ⟶ X} {p' : X ⟶ Z} {i' : Z ⟶ X} (h : p ≫ i + p' ≫ i' = 𝟙 X) :
    IsSummandOfSum S X := by
  obtain ⟨J, _, a, q, r, hq⟩ := hY
  obtain ⟨J', _, a', q', r', hq'⟩ := hZ
  refine ⟨J ⊕ J', inferInstance, Sum.elim a a',
    fun j => match j with | .inl j => p ≫ q j | .inr j => p' ≫ q' j,
    fun j => match j with | .inl j => r j ≫ i | .inr j => r' j ≫ i', ?_⟩
  have h1 : ∀ {W : C} {K : Type} [Fintype K] {b : K → ι} (s : X ⟶ W) (t : W ⟶ X)
      (u : ∀ j, W ⟶ S (b j)) (v : ∀ j, S (b j) ⟶ W), ∑ j, u j ≫ v j = 𝟙 W →
      ∑ j, (s ≫ u j) ≫ v j ≫ t = s ≫ t := fun s t u v huv => by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm,
      ← Preadditive.sum_comp, huv, Category.id_comp]
  rw [Fintype.sum_sum_type, ← h, ← h1 p i q r hq, ← h1 p' i' q' r' hq']
  rfl

/-- A trace on the objects of a family `S`, given by additive maps `t a` on the endomorphisms of the
objects `S a` with `t a (f ≫ g) = t b (g ≫ f)`, extends to a trace on every category all of whose
objects are summands of direct sums of objects of the family. -/
theorem Trace.exists_extension (hS : ∀ X, IsSummandOfSum S X) (t : ∀ a, (S a ⟶ S a) →+ A)
    (ht : ∀ a b (f : S a ⟶ S b) (g : S b ⟶ S a), t a (f ≫ g) = t b (g ≫ f)) :
    ∃ τ : Trace C A, ∀ a f, τ.toFun (S a) f = t a f := by
  choose J hJ a p i h using hS
  have key : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), ∑ j, t (a X j) (i X j ≫ (f ≫ g) ≫ p X j) =
      ∑ j, ∑ l, t (a X j) ((i X j ≫ f ≫ p Y l) ≫ i Y l ≫ g ≫ p X j) := fun {X Y} f g =>
    Finset.sum_congr rfl fun j _ => by
      rw [← map_sum]
      congr 1
      have h1 : f ≫ g = ∑ l, (f ≫ p Y l) ≫ i Y l ≫ g := by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, Finset.sum_congr rfl fun l _ => (Category.assoc _ _ _).symm,
          ← Preadditive.sum_comp, h, Category.id_comp]
      rw [h1, Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [Category.assoc]
  let τ : Trace C A :=
    { toFun := fun X => AddMonoidHom.mk' (fun f => ∑ j, t (a X j) (i X j ≫ f ≫ p X j)) fun f g => by
        simp only [Preadditive.add_comp, Preadditive.comp_add, map_add, Finset.sum_add_distrib]
      comp_comm := fun {X Y} f g => by
        refine (key f g).trans (Eq.trans ?_ (key g f).symm)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ht _ _ _ _ }
  refine ⟨τ, fun b f => ?_⟩
  change ∑ j, t (a (S b) j) (i (S b) j ≫ f ≫ p (S b) j) = t b f
  rw [Finset.sum_congr rfl fun j _ => ht _ _ _ _, ← map_sum]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, h, Category.comp_id]

/-- Two traces that agree on the endomorphisms of the objects of a family `S` agree on every object
that is a summand of a direct sum of objects of the family. -/
theorem Trace.toFun_eq_of_forall {τ τ' : Trace C A}
    (h : ∀ a f, τ.toFun (S a) f = τ'.toFun (S a) f) {X : C} (hX : IsSummandOfSum S X) (f : X ⟶ X) :
    τ.toFun X f = τ'.toFun X f := by
  obtain ⟨J, _, a, p, i, hp⟩ := hX
  have key : ∀ τ : Trace C A, τ.toFun X f = ∑ j, τ.toFun (S (a j)) (i j ≫ f ≫ p j) := fun τ => by
    have h1 : f = ∑ j, (f ≫ p j) ≫ i j := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, hp, Category.comp_id]
    refine (congrArg (τ.toFun X) h1).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun j _ => τ.comp_comm _ _
  rw [key, key]
  exact Finset.sum_congr rfl fun j _ => h _ _

end CategoryTheory.Preadditive
