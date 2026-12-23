/-
Principal bundles over a simply connected base.
-/
import Canon.Lemmas.FiniteGauge.Classification
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Principal bundles over a simply connected base

Over a simply connected, locally path-connected space all principal `Γ`-bundles are isomorphic,
and each has as many automorphisms as `Γ` has elements.
-/

universe u v

/-- A simply connected space is semilocally simply connected. -/
theorem SemilocallySimplyConnected.of_simplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] : SemilocallySimplyConnected X := fun _ =>
  ⟨Set.univ, Filter.univ_mem, fun _ _ γ γ' _ _ => SimplyConnectedSpace.paths_homotopic γ γ'⟩

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Over a simply connected base every holonomy is trivial. -/
theorem holonomy_eq_one_of_simplyConnectedSpace (P : PrincipalBundleB Γ X) {x : X}
    (e : P.proj ⁻¹' {x}) : P.holonomy e = 1 :=
  MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]

variable [LocallyPathConnectedSpace X]

/-- Over a simply connected, locally path-connected base there is a principal bundle. -/
theorem nonempty_of_simplyConnectedSpace (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] : Nonempty (PrincipalBundleB Γ X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨P, -, -⟩ := exists_holonomy_eq (Γ := Γ) (.of_simplyConnectedSpace X)
    (1 : FundamentalGroup X x →* Γ)
  exact ⟨P⟩

/-- Over a simply connected, locally path-connected base any two principal bundles are
isomorphic. -/
theorem isIsomorphic_of_simplyConnectedSpace (P Q : PrincipalBundleB Γ X) : IsIsomorphic P Q := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := P.nonempty_fiber x
  obtain ⟨e'⟩ := Q.nonempty_fiber x
  rw [isIsomorphic_iff_conj P Q e e']
  exact ⟨1, fun γ => by
    rw [holonomy_eq_one_of_simplyConnectedSpace, holonomy_eq_one_of_simplyConnectedSpace]
    simp⟩

/-- Over a simply connected, locally path-connected base a principal `Γ`-bundle has as many
automorphisms as `Γ` has elements. -/
theorem card_aut_of_simplyConnectedSpace (P : PrincipalBundleB Γ X) :
    Nat.card (Aut P) = Nat.card Γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := P.nonempty_fiber x
  have htop : Subgroup.centralizer (Set.range (1 : FundamentalGroup X x →* Γ)) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨γ, rfl⟩
    simp
  rw [card_aut P e, holonomy_eq_one_of_simplyConnectedSpace, htop]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- Over a simply connected, locally path-connected base a sum over the isomorphism classes of
principal bundles has a single term. -/
theorem finsum_isoClass_of_simplyConnectedSpace {A : Type*} [AddCommMonoid A]
    (F : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → A) (P : PrincipalBundleB Γ X) :
    ∑ᶠ c, F c = F (Quotient.mk _ P) := by
  have : Unique (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :=
    { default := Quotient.mk _ P
      uniq := fun c => by
        induction c using Quotient.inductionOn with | h Q =>
        exact Quotient.sound (isIsomorphic_of_simplyConnectedSpace Q P) }
  rw [finsum_unique]
  exact congrArg F (Subsingleton.elim _ _)

end PrincipalBundleB

end FiniteGauge
