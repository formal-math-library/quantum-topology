/-
The isomorphism classes of equivalent groupoids and of bundles over homeomorphic spaces.
-/
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.SimplyConnected

/-!
# Equivalent groupoids have the same isomorphism classes

* `CategoryTheory.exists_isoClass_equiv_of_homEquiv`: for two groupoids related by a map of
  objects that is bijective on morphisms and reaches every object up to a morphism, the map
  induces a bijection between the isomorphism classes.
* `FiniteGauge.PrincipalBundleB.nonempty_isoClass_equiv_of_homeomorph`: the isomorphism classes
  of principal bundles over homeomorphic spaces correspond.
* `FiniteGauge.PrincipalBundleB.nonempty_isoClass_circle_equiv`: the isomorphism classes of
  principal bundles over the circle correspond to the conjugacy classes of the group.
* `FiniteGauge.PrincipalBundleB.nonempty_aut_mulEquiv_of_simplyConnectedSpace`: over a simply
  connected base the automorphism group of a principal bundle is the group.
-/

universe u v

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D]

/-- **Isomorphism classes of equivalent groupoids.** Let `F` send the objects of the groupoid
`C` to objects of the groupoid `D`, in such a way that the morphisms `P ⟶ Q` correspond to the
morphisms `F P ⟶ F Q`, and that every object of `D` receives a morphism from some `F P`.  Then
`F` induces a bijection from the isomorphism classes of `C` to those of `D`. -/
theorem exists_isoClass_equiv_of_homEquiv [IsGroupoid C] [IsGroupoid D] (F : C → D)
    (hF : ∀ P Q : C, Nonempty ((P ⟶ Q) ≃ (F P ⟶ F Q)))
    (hsurj : ∀ R : D, ∃ P : C, Nonempty (F P ⟶ R)) :
    ∃ e : Quotient (isIsomorphicSetoid C) ≃ Quotient (isIsomorphicSetoid D),
      ∀ P : C, e (Quotient.mk _ P) = Quotient.mk _ (F P) := by
  have hwd : ∀ P Q : C, IsIsomorphic P Q → IsIsomorphic (F P) (F Q) := fun P Q h => by
    obtain ⟨e⟩ := hF P Q
    exact isIsomorphic_iff_nonempty_hom.mpr ((isIsomorphic_iff_nonempty_hom.mp h).map e)
  refine ⟨Equiv.ofBijective (Quotient.map F hwd) ⟨?_, ?_⟩, fun P => rfl⟩
  · intro c c' h
    induction c using Quotient.inductionOn with | h P =>
    induction c' using Quotient.inductionOn with | h Q =>
    obtain ⟨e⟩ := hF P Q
    have h1 : IsIsomorphic (F P) (F Q) := Quotient.exact h
    exact Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr
      ((isIsomorphic_iff_nonempty_hom.mp h1).map e.symm))
  · intro d
    induction d using Quotient.inductionOn with | h S =>
    obtain ⟨P, hP⟩ := hsurj S
    exact ⟨Quotient.mk _ P, Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr hP)⟩

end CategoryTheory

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isomorphism classes of principal bundles over homeomorphic spaces correspond. -/
theorem nonempty_isoClass_equiv_of_homeomorph (φ : X ≃ₜ Y) :
    Nonempty (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) ≃
      Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y))) :=
  (exists_isoClass_equiv_of_homEquiv (mapHomeomorph φ)
    (fun P Q => ⟨mapHomeomorphHomEquiv φ P Q⟩) (exists_hom_mapHomeomorph φ)).nonempty

/-- The isomorphism classes of principal `Γ`-bundles over the circle correspond to the
conjugacy classes of `Γ`: a bundle is sent to the class of its holonomy around the circle. -/
theorem nonempty_isoClass_circle_equiv (Γ : Type v) [Group Γ] :
    Nonempty (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle)) ≃ ConjClasses Γ) := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hX : SemilocallySimplyConnected Circle :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle
  let _ := MonoidHom.conjMulAction (FundamentalGroup Circle 1) Γ
  let e : (FundamentalGroup Circle 1 →* Γ) ≃ Γ :=
    (Circle.fundamentalGroupEquiv 1).monoidHomCongrLeftEquiv.trans (zpowersHom Γ).symm
  have he : ∀ (g : Γ) (β : FundamentalGroup Circle 1 →* Γ),
      e (g • β) = g * e β * g⁻¹ :=
    fun g β => MonoidHom.conjMulAction_smul_apply g β _
  refine ⟨(isoClassEquivConjClass hX (1 : Circle)).trans (Quotient.congr e fun β β' => ?_)⟩
  change β ∈ MulAction.orbit Γ β' ↔ IsConj (e β) (e β')
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (he g β').symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, e.injective ((he g β').trans hg)⟩

/-- Over a simply connected, locally path-connected base the automorphism group of a principal
`Γ`-bundle is `Γ`. -/
theorem nonempty_aut_mulEquiv_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : PrincipalBundleB Γ X) : Nonempty (Aut P ≃* Γ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := P.nonempty_fiber x
  have htop : Subgroup.centralizer (Set.range (P.holonomy e)) = ⊤ := by
    rw [holonomy_eq_one_of_simplyConnectedSpace, Subgroup.eq_top_iff']
    intro g
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨γ, rfl⟩
    simp
  exact ⟨(P.autEquivCentralizer e).trans
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)⟩

end PrincipalBundleB

end FiniteGauge
