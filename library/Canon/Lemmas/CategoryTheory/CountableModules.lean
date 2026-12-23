/-
The abelian category of countable modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Function.Basic

/-!
# The abelian category of countable modules

The modules over a ring `k` whose underlying set is countable form a full subcategory of the
category of all `k`-modules that is closed under subobjects, quotients and finite products, so
it is an abelian category.  It does not have all coproducts, so it is not locally presentable.
Over a finite field `k` each of its objects is a direct sum of copies of `k`, a simple object,
but the space of finitely supported sequences is not a finite direct sum of simple objects.

## Main definitions and statements

* `ModuleCat.countableModules k`: the property of being countable, and the instances that make
  its full subcategory an abelian category.
* `ModuleCat.countableModules.not_isLocallyPresentable`: this category is not locally
  presentable.
* `ModuleCat.countableModules.not_exists_iso_biproduct_simple`: over a finite field, some
  object is not a finite direct sum of simple objects.
* `ModuleCat.countableModules.exists_cofan_simple`: over a finite field, every object is the
  apex of a colimit cofan of simple objects.
-/

open CategoryTheory Limits

namespace ModuleCat

/-- The property of a `k`-module of having countably many elements. -/
def countableModules (k : Type) [Ring k] : ObjectProperty (ModuleCat.{0} k) :=
  fun M => Countable M

namespace countableModules

section Ring

variable (k : Type) [Ring k]

/-- The property of being countable is closed under subobjects. -/
instance : (countableModules k).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have : Countable Y := hY
    exact ((ModuleCat.mono_iff_injective f).1 inferInstance).countable

/-- The property of being countable is closed under quotients. -/
instance : (countableModules k).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have : Countable X := hX
    exact ((ModuleCat.epi_iff_surjective f).1 inferInstance).countable

/-- The zero module is countable. -/
instance : (countableModules k).ContainsZero :=
  ⟨ModuleCat.of k PUnit, ModuleCat.isZero_of_subsingleton _,
    (inferInstance : Countable PUnit)⟩

/-- The property of being countable is closed under finite products. -/
instance : (countableModules k).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨p⟩ => by
    have hc : ∀ j, Countable (p.diag.obj j) := p.prop_diag_obj
    have : Finite (Discrete J) := Finite.of_equiv J discreteEquiv.symm
    let g : X → ∀ j : Discrete J, p.diag.obj j := fun x j => (p.π.app j).hom x
    have hg : Function.Injective g := fun x y hxy => by
      have h : ModuleCat.ofHom (LinearMap.toSpanSingleton k X x) =
          ModuleCat.ofHom (LinearMap.toSpanSingleton k X y) := by
        refine p.isLimit.hom_ext fun j => ?_
        ext
        simpa using congrFun hxy j
      have h1 := congrArg (fun f : ModuleCat.of k k ⟶ X => f.hom (1 : k)) h
      simpa using h1
    exact hg.countable⟩

end Ring

section Countable

variable (k : Type) [Field k] [Countable k]

/-- The module `k`, as an object of the category of countable modules. -/
abbrev line : (countableModules k).FullSubcategory :=
  ⟨ModuleCat.of k k, (inferInstance : Countable k)⟩

/-- The morphism from the line to a countable module that sends `1` to a given element. -/
abbrev lineHom {X : (countableModules k).FullSubcategory} (x : X.obj) : line k ⟶ X :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k X.obj x))

variable {k} in
/-- The morphism `lineHom k x` sends `1` to `x`. -/
theorem lineHom_hom_apply_one {X : (countableModules k).FullSubcategory} (x : X.obj) :
    (lineHom k x).hom.hom (1 : k) = x := by
  simp

variable {k} in
/-- A morphism out of the line is determined by its value at `1`. -/
theorem line_hom_ext {X : (countableModules k).FullSubcategory} {f g : line k ⟶ X}
    (h : f.hom.hom (1 : k) = g.hom.hom (1 : k)) : f = g := by
  apply ObjectProperty.hom_ext
  ext
  exact h

/-- An uncountable family of copies of the line has no coproduct among the countable modules:
the images of `1` under the coprojections would be pairwise distinct. -/
theorem not_hasCoproduct_line (ι : Type) [Uncountable ι] :
    ¬ HasCoproduct (fun _ : ι => line k) := by
  intro h
  classical
  let δ : ι → ((∐ fun _ : ι => line k) ⟶ line k) := fun i =>
    Sigma.desc fun j => if j = i then 𝟙 (line k) else 0
  let x : ι → (∐ fun _ : ι => line k).obj := fun i =>
    (Sigma.ι (fun _ : ι => line k) i).hom.hom (1 : k)
  have hδ : ∀ i j, (δ i).hom.hom (x j) = if j = i then (1 : k) else 0 := fun i j => by
    have h1 : Sigma.ι (fun _ : ι => line k) j ≫ δ i = if j = i then 𝟙 (line k) else 0 :=
      Sigma.ι_desc _ _
    have h2 := congrArg (fun f : line k ⟶ line k => f.hom.hom (1 : k)) h1
    simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp,
      LinearMap.comp_apply] at h2
    rw [show (δ i).hom.hom (x j) = _ from h2]
    split_ifs <;> rfl
  have hx : Function.Injective x := fun i j hij => by
    by_contra hne
    have h1 := hδ i i
    have h2 := hδ i j
    rw [if_pos rfl] at h1
    rw [if_neg (Ne.symm hne), ← hij, h1] at h2
    exact one_ne_zero h2
  have : Countable (∐ fun _ : ι => line k).obj := (∐ fun _ : ι => line k).property
  exact not_countable hx.countable

/-- The subsets of the natural numbers are uncountable. -/
theorem uncountable_set_nat : Uncountable (Set ℕ) :=
  ⟨fun h => by
    obtain ⟨f, hf⟩ := h.exists_injective_nat
    exact Function.cantor_injective f hf⟩

/-- The category of countable modules over a countable field is not locally presentable: it
lacks the coproduct of an uncountable family of copies of the field. -/
theorem not_isLocallyPresentable :
    ¬ IsLocallyPresentable.{0} (countableModules k).FullSubcategory := by
  intro h
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (countableModules k).FullSubcategory
  have := uncountable_set_nat
  exact not_hasCoproduct_line k (Set ℕ) inferInstance

/-- The line is a simple object of the category of countable modules. -/
theorem simple_line : Simple (line k) := by
  have hS : Simple (ModuleCat.of k k) := simple_of_finrank_eq_one (Module.finrank_self k)
  have := (countableModules k).preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨fun {Y} f hf => ?_⟩
  have hm : Mono f.hom := (inferInstance : Mono ((countableModules k).ι.map f))
  rw [← ObjectProperty.isIso_hom_iff, hS.mono_isIso_iff_nonzero f.hom]
  constructor
  · intro h h0
    exact h (by rw [h0]; rfl)
  · intro h h0
    exact h (ObjectProperty.hom_ext _ h0)

/-- Every simple object of the category of countable modules is isomorphic to the line. -/
theorem nonempty_line_iso_of_simple {S : (countableModules k).FullSubcategory} (hS : Simple S) :
    Nonempty (line k ≅ S) := by
  have hx : ∃ x : S.obj, x ≠ 0 := by
    by_contra h
    have h0 : ∀ x : S.obj, x = 0 := fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    refine Simple.not_isZero S ((IsZero.iff_id_eq_zero S).2 ?_)
    apply ObjectProperty.hom_ext
    ext x
    exact (h0 _).trans (h0 _).symm
  obtain ⟨x, hx⟩ := hx
  have hmono : Mono (lineHom k x) := by
    have : Mono ((countableModules k).ι.map (lineHom k x)) :=
      (ModuleCat.mono_iff_injective _).2
        (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton k hx))
    exact Functor.mono_of_mono_map (countableModules k).ι this
  have hne : lineHom k x ≠ 0 := fun h0 => hx (by
    have h1 := congrArg (fun f : line k ⟶ S => f.hom.hom (1 : k)) h0
    simpa using h1)
  have := isIso_of_mono_of_nonzero hne
  exact ⟨asIso (lineHom k x)⟩

/-- Every countable module over a countable field is the apex of a colimit cofan of simple
objects of the category of countable modules: a basis makes it a direct sum of lines. -/
theorem exists_cofan_simple (X : (countableModules k).FullSubcategory) :
    ∃ (ι : Type) (S : ι → (countableModules k).FullSubcategory) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  obtain ⟨ι, ⟨b⟩⟩ : ∃ ι : Type, Nonempty (Module.Basis ι k X.obj) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace k X.obj⟩⟩
  refine ⟨ι, fun _ => line k, Cofan.mk X (fun i => lineHom k (b i)), fun _ => simple_line k,
    ⟨?_⟩, ⟨Iso.refl _⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => ObjectProperty.homMk
    (ModuleCat.ofHom (b.constr k fun i => (s.inj i).hom.hom (1 : k)))) ?_ ?_
  · intro s i
    apply line_hom_ext
    simp
  · intro s m hm
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    refine b.ext fun i => ?_
    have h1 := congrArg (fun f : line k ⟶ s.pt => f.hom.hom (1 : k)) (hm i)
    simpa using h1

end Countable

section Finite

variable (k : Type) [Field k] [Finite k]

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- Over a finite field, the countable module of finitely supported sequences is not a finite
direct sum of simple objects of the category of countable modules: there are infinitely many
morphisms from the line to it, and finitely many from the line to a finite direct sum of
lines. -/
theorem not_exists_iso_biproduct_simple :
    ∃ X : (countableModules k).FullSubcategory,
      ¬ ∃ (n : ℕ) (S : Fin n → (countableModules k).FullSubcategory),
        (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  refine ⟨⟨ModuleCat.of k (ℕ →₀ k), (inferInstance : Countable (ℕ →₀ k))⟩, ?_⟩
  rintro ⟨n, S, hS, ⟨e⟩⟩
  have hfin : ∀ i, Finite (line k ⟶ S i) := fun i => by
    obtain ⟨g⟩ := nonempty_line_iso_of_simple k (hS i)
    refine Finite.of_injective (fun f : line k ⟶ S i => (f ≫ g.inv).hom.hom (1 : k))
      fun f f' h => ?_
    exact (cancel_mono g.inv).1 (line_hom_ext h)
  have hfin' : Finite (line k ⟶ ⨁ S) :=
    Finite.of_injective (fun (f : line k ⟶ ⨁ S) (i : Fin n) => f ≫ biproduct.π S i)
      fun f f' h => biproduct.hom_ext _ _ fun i => congrFun h i
  have hfin'' : Finite (line k ⟶
      (⟨ModuleCat.of k (ℕ →₀ k), (inferInstance : Countable (ℕ →₀ k))⟩ :
        (countableModules k).FullSubcategory)) :=
    Finite.of_injective (fun f => f ≫ e.hom) fun f f' h => (cancel_mono e.hom).1 h
  have hnat : Finite ℕ := Finite.of_injective (fun m : ℕ => lineHom k
    (X := (⟨ModuleCat.of k (ℕ →₀ k), (inferInstance : Countable (ℕ →₀ k))⟩ :
        (countableModules k).FullSubcategory)) (Finsupp.single m (1 : k))) fun m m' h => by
    have h1 := congrArg (fun f => f.hom.hom (1 : k)) h
    have h2 : Finsupp.single m (1 : k) = Finsupp.single m' (1 : k) :=
      (lineHom_hom_apply_one _).symm.trans (h1.trans (lineHom_hom_apply_one _))
    exact (Finsupp.single_left_inj one_ne_zero).1 h2
  exact not_finite ℕ

end Finite

end countableModules

end ModuleCat
