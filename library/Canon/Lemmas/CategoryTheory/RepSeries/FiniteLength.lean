/-
Finite-dimensional representations are built from simple ones by finitely many extensions.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.Plane

/-!
# Induction on the dimension of a representation

A monomorphism of finite-dimensional representations that is not an isomorphism lowers the
dimension (`finrank_lt_of_mono_of_not_isIso`), and so does such an epimorphism
(`finrank_lt_of_epi_of_not_isIso`). Hence a finite-dimensional representation that is neither
zero nor simple is an extension of two representations of smaller dimension, and a class of
representations that contains the zero representations, the simple objects of a second class and
all extensions of its members contains the second class, when the latter is closed under
subobjects and quotients (`le_of_forall_simple`).

This file supplies the induction for the tests of commutators
of tensor subcategories.
-/

open CategoryTheory Limits

namespace CategoryTheory.RepSeries

variable {k : Type} [Field k] {G : Type} [Group G]

/-- An epimorphism of finite-dimensional vector spaces is surjective. -/
theorem surjective_of_epi_fg {Y X : FGModuleCat.{0} k} (f : Y ⟶ X) [Epi f] :
    Function.Surjective f.hom.hom := by
  have : Epi ((forget₂ (FGModuleCat k) (ModuleCat k)).map f) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- A monomorphism of finite-dimensional representations that is not an isomorphism has a
source of smaller dimension. -/
theorem finrank_lt_of_mono_of_not_isIso {Y X : Action (FGModuleCat.{0} k) G} (f : Y ⟶ X) [Mono f]
    (hf : ¬ IsIso f) : Module.finrank k Y.V.obj < Module.finrank k X.V.obj := by
  have : Mono f.hom := (Action.forget (FGModuleCat k) G).map_mono f
  have hinj : Function.Injective f.hom.hom.hom := injective_of_mono_fg f.hom
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun hd => hf ?_
  have : IsIso f.hom := isIso_of_bijective_fg f.hom
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩
  exact Action.isIso_of_hom_isIso f

/-- An epimorphism of finite-dimensional representations that is not an isomorphism has a
target of smaller dimension. -/
theorem finrank_lt_of_epi_of_not_isIso {X Z : Action (FGModuleCat.{0} k) G} (p : X ⟶ Z) [Epi p]
    (hp : ¬ IsIso p) : Module.finrank k Z.V.obj < Module.finrank k X.V.obj := by
  have : Epi p.hom := (Action.forget (FGModuleCat k) G).map_epi p
  have hsurj : Function.Surjective p.hom.hom.hom := surjective_of_epi_fg p.hom
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hsurj) fun hd => hp ?_
  have : IsIso p.hom := isIso_of_bijective_fg p.hom
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).2 hsurj, hsurj⟩
  exact Action.isIso_of_hom_isIso p

/-- A class `Q` of finite-dimensional representations that contains the zero representations
and is closed under extensions contains a class `P` that is closed under subobjects and
quotients as soon as it contains the simple objects of `P`: every finite-dimensional
representation is built from simple ones by finitely many extensions. -/
theorem le_of_forall_simple {P Q : ObjectProperty (Action (FGModuleCat.{0} k) G)}
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderExtensions]
    (h : ∀ X : Action (FGModuleCat.{0} k) G, Simple X → P X → Q X) : P ≤ Q := by
  intro X
  induction hn : Module.finrank k X.V.obj using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    intro hPX
    by_cases hs : Simple X
    · exact h X hs hPX
    by_cases hz : IsZero X
    · exact Q.prop_of_isZero hz
    obtain ⟨Y, f, hmono, hf0, hfiso⟩ : ∃ (Y : Action (FGModuleCat.{0} k) G) (f : Y ⟶ X),
        Mono f ∧ f ≠ 0 ∧ ¬ IsIso f := by
      by_contra hcon
      push Not at hcon
      refine hs ⟨fun {Y} f _ => ⟨fun _ h0 => hz ?_, fun h0 => hcon Y f inferInstance h0⟩⟩
      subst h0
      exact (IsZero.iff_id_eq_zero X).2 (by rw [← IsIso.inv_hom_id (0 : Y ⟶ X), comp_zero])
    have hπ : ¬ IsIso (cokernel.π f) := fun _ =>
      hf0 (by rw [← cancel_mono (cokernel.π f), cokernel.condition, zero_comp])
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_cokernel f }
    exact Q.prop_X₂_of_shortExact hS
      (ih _ (hn ▸ finrank_lt_of_mono_of_not_isIso f hfiso) Y rfl (P.prop_of_mono f hPX))
      (ih _ (hn ▸ finrank_lt_of_epi_of_not_isIso (cokernel.π f) hπ) (cokernel f) rfl
        (P.prop_of_epi (cokernel.π f) hPX))

end CategoryTheory.RepSeries
