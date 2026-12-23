import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Order.Filter.Basic

/-!
# Factorisations through small objects of maps into a pushforward

Let a square of functors `P ⋙ F ≅ F' ⋙ G` be given, where `P` and `G` have left adjoints, and
let `S` be a class of objects upstairs. A map `F a ⟶ G c` is given by a triple of an object `b`
in `S`, a map `a ⟶ P b` and a map `F' b ⟶ c`. If the exchange map at `a` is invertible and the
left adjoint of `a` is, as seen by `S` and by `c` after `F'`, a pro-object of `S`, then every
map is given by such a triple, uniquely up to the evident relation.

For `P`, `G` the pushforwards along the base change of a proper map, `S` the coherent objects
and the truncations of a pullback, this is the computation of `g'_* f'^! c` on a coherent
object `a`: it agrees with the maps out of `a` into `f^! g_* c`.

## Main results

* `ProperPushforward.Factorisation.exists_value_eq`: every map comes from a triple.
* `ProperPushforward.Factorisation.eqvGen_of_value_eq`: two triples with the same map are
  related.
-/

namespace ProperPushforward

open CategoryTheory Filter

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : B ⥤ A} {F' : B ⥤ C} {F : A ⥤ D} {G : C ⥤ D}

/-- A factorisation through an object of `S` of a map `F a ⟶ G c`. -/
structure Factorisation (S : ObjectProperty B) (P : B ⥤ A) (F' : B ⥤ C) (a : A) (c : C) where
  /-- The middle object. -/
  obj : B
  /-- The middle object lies in the given class. -/
  prop : S obj
  /-- The map into the middle object. -/
  left : a ⟶ P.obj obj
  /-- The map out of the middle object. -/
  right : F'.obj obj ⟶ c

namespace Factorisation

variable {S : ObjectProperty B} {a : A} {c : C}

/-- The map that a factorisation gives. -/
def value (α : P ⋙ F ≅ F' ⋙ G) (e : Factorisation S P F' a c) : F.obj a ⟶ G.obj c :=
  F.map e.left ≫ α.hom.app e.obj ≫ G.map e.right

/-- A map of middle objects that carries one factorisation to the other. -/
def Step (e e' : Factorisation S P F' a c) : Prop :=
  ∃ h : e.obj ⟶ e'.obj, e.left ≫ P.map h = e'.left ∧ e.right = F'.map h ≫ e'.right

/-- Related factorisations give the same map. -/
theorem value_eq_of_step (α : P ⋙ F ≅ F' ⋙ G) {e e' : Factorisation S P F' a c}
    (hee' : Step e e') : e.value α = e'.value α := by
  obtain ⟨h, hl, hr⟩ := hee'
  have hn := α.hom.naturality h
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [value, value, hr, ← hl, G.map_comp, F.map_comp, Category.assoc, reassoc_of% hn]

/-- Factorisations related by a chain of steps give the same map. -/
theorem value_eq_of_eqvGen (α : P ⋙ F ≅ F' ⋙ G) {e e' : Factorisation S P F' a c}
    (hee' : Relation.EqvGen Step e e') : e.value α = e'.value α := by
  induction hee' with
  | rel _ _ h => exact value_eq_of_step α h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {L : A ⥤ B} {K : D ⥤ C}

/-- The exchange map from the left adjoint after `F` to `F'` after the left adjoint. -/
def exchange (α : P ⋙ F ≅ F' ⋙ G) (adjP : L ⊣ P) (adjG : K ⊣ G) (a : A) :
    K.obj (F.obj a) ⟶ F'.obj (L.obj a) :=
  (adjG.homEquiv _ _).symm (F.map (adjP.unit.app a) ≫ α.hom.app (L.obj a))

variable {ι : Type*} {l : Filter ι} {M : ι → B} (t : ∀ i, L.obj a ⟶ M i)

/-- The factorisation through a member of the approximating family. -/
def ofApprox (adjP : L ⊣ P) (i : ι) (hi : S (M i)) (u : F'.obj (M i) ⟶ c) :
    Factorisation S P F' a c :=
  ⟨M i, hi, adjP.homEquiv _ _ (t i), u⟩

/-- The map of a factorisation through the family, in terms of the exchange map. -/
theorem value_ofApprox (α : P ⋙ F ≅ F' ⋙ G) (adjP : L ⊣ P) (adjG : K ⊣ G) (i : ι)
    (hi : S (M i)) (u : F'.obj (M i) ⟶ c) :
    (ofApprox t adjP i hi u).value α =
      adjG.homEquiv _ _ (exchange α adjP adjG a ≫ F'.map (t i) ≫ u) := by
  have hn := α.hom.naturality (t i)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [Adjunction.homEquiv_naturality_right, exchange, Equiv.apply_symm_apply, value, ofApprox,
    Adjunction.homEquiv_unit, F.map_comp, Category.assoc, reassoc_of% hn, Category.assoc,
    G.map_comp]

variable [l.NeBot] (α : P ⋙ F ≅ F' ⋙ G) (adjP : L ⊣ P) (adjG : K ⊣ G)
  [hex : IsIso (exchange α adjP adjG a)]
  (hM : ∀ i, S (M i))
  (hc : ∀ᶠ i in l, Function.Bijective fun u : F'.obj (M i) ⟶ c => F'.map (t i) ≫ u)

include hM hc hex

/-- Every map `F a ⟶ G c` comes from a factorisation. -/
theorem exists_value_eq (w : F.obj a ⟶ G.obj c) :
    ∃ e : Factorisation S P F' a c, e.value α = w := by
  obtain ⟨i, hi⟩ := hc.exists
  obtain ⟨u, hu⟩ := hi.2 (inv (exchange α adjP adjG a) ≫ (adjG.homEquiv _ _).symm w)
  refine ⟨ofApprox t adjP i (hM i) u, ?_⟩
  simp only at hu
  rw [value_ofApprox t α adjP adjG, hu, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

variable (hb : ∀ b : B, S b → ∀ᶠ i in l,
  Function.Surjective fun h : M i ⟶ b => t i ≫ h)

include hb

/-- Two factorisations that give the same map are related by steps. -/
theorem eqvGen_of_value_eq {e e' : Factorisation S P F' a c} (hee' : e.value α = e'.value α) :
    Relation.EqvGen Step e e' := by
  obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := (((hb _ e.prop).and (hb _ e'.prop)).and hc).exists
  have move : ∀ (f : Factorisation S P F' a c) (h : M i ⟶ f.obj),
      t i ≫ h = (adjP.homEquiv _ _).symm f.left →
        Step (ofApprox t adjP i (hM i) (F'.map h ≫ f.right)) f := fun f h hh =>
    ⟨h, by
      change adjP.homEquiv _ _ (t i) ≫ P.map h = _
      rw [← Adjunction.homEquiv_naturality_right, hh, Equiv.apply_symm_apply],
      rfl⟩
  obtain ⟨h, hh⟩ := hi ((adjP.homEquiv _ _).symm e.left)
  obtain ⟨h', hh'⟩ := hi' ((adjP.homEquiv _ _).symm e'.left)
  have s := move e h hh
  have s' := move e' h' hh'
  have key : F'.map h ≫ e.right = F'.map h' ≫ e'.right := by
    refine hu.1 ?_
    rw [← cancel_epi (exchange α adjP adjG a)]
    refine (adjG.homEquiv _ _).injective ?_
    rw [← value_ofApprox t α adjP adjG i (hM i), ← value_ofApprox t α adjP adjG i (hM i),
      value_eq_of_step α s, value_eq_of_step α s', hee']
  exact (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ s)).trans _ _ _
    (key ▸ Relation.EqvGen.rel _ _ s')

end Factorisation

end ProperPushforward
