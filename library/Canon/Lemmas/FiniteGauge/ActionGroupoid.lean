/-
The groupoid of principal bundles over a connected space as an action groupoid.
-/
import Canon.FiniteGauge.HomGroupoid
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FiniteGauge.Sections
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.CategoryTheory.Equivalence

/-!
# Principal bundles over a connected space and the action groupoid of homomorphisms

Over a path-connected, locally path-connected and semilocally simply connected space `X` with a
base point `x`, the groupoid of principal `Γ`-bundles is equivalent to the action groupoid
`Hom(π₁(X, x), Γ) // Γ` of the conjugation action of `Γ` on the homomorphisms from the
fundamental group: a bundle goes to its holonomy at a chosen point of the fibre over `x`, and a
morphism `φ : P ⟶ Q` to the element `g` of `Γ` with `φ e_P = e_Q · g`, which conjugates the
holonomy of `P` into that of `Q`.

## Main results

* `FiniteGauge.PrincipalBundleB.homElement`: the element `g` with `φ e = e' · g`.
* `FiniteGauge.PrincipalBundleB.holonomyFunctor`: the holonomy functor to the action groupoid.
* `FiniteGauge.PrincipalBundleB.nonempty_equivalence_homGroupoid`: the equivalence.
* `FiniteGauge.PrincipalBundleB.nonempty_equivalence_homGroupoid_of_chartedSpace`: the
  equivalence for a connected space modelled on a real normed space.
-/

universe u v

namespace FiniteGauge

open CategoryTheory MulOpposite

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- For a morphism `φ` of principal bundles and points `e`, `e'` of the two bundles over the
same point of the base, the element `g` of the group with `φ e = e' · g`. -/
noncomputable def homElement {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) : Γ :=
  unop (Q.isQuotientCoveringMap.fiberEquivGroup e'
    ⟨φ.toFun e, (φ.proj_toFun e).trans e.2⟩)

/-- The defining property of `homElement`: `φ e = e' · g`. -/
theorem op_homElement_smul {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    op (homElement φ e e') • (e' : Q.TotalSpace) = φ.toFun e :=
  Q.isQuotientCoveringMap.fiberEquivGroup_smul_self e'

/-- The element `homElement φ e e'` is the only `g` with `φ e = e' · g`. -/
theorem homElement_eq_iff {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) (g : Γ) :
    homElement φ e e' = g ↔ φ.toFun e = op g • (e' : Q.TotalSpace) := by
  rw [← op_homElement_smul φ e e']
  constructor
  · rintro rfl
    rfl
  · intro h
    have := Q.isQuotientCoveringMap.isCancelSMul
    exact op_injective (IsCancelSMul.right_cancel _ _ _ h)

/-- The element of the identity morphism, from a point to itself, is `1`. -/
theorem homElement_id (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    homElement (𝟙 P) e e = 1 := by
  rw [homElement_eq_iff, op_one, one_smul]
  rfl

/-- The element of a composite of morphisms is the product of the elements, in the order of the
action groupoid: the element of `φ ≫ ψ` is that of `ψ` times that of `φ`. -/
theorem homElement_comp {P Q R : PrincipalBundleB Γ X} (φ : P ⟶ Q) (ψ : Q ⟶ R) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) (e'' : R.proj ⁻¹' {x}) :
    homElement (φ ≫ ψ) e e'' = homElement ψ e' e'' * homElement φ e e' := by
  rw [homElement_eq_iff, op_mul, mul_smul, op_homElement_smul ψ e' e'', ← ψ.map_smul',
    op_homElement_smul φ e e']
  rfl

section Equivalence

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A morphism `φ : P ⟶ Q` with `φ e = e' · g` conjugates the holonomy at `e` into the holonomy
at `e'`: `hol_Q(e') = g * hol_P(e) * g⁻¹`. -/
theorem holonomy_eq_homElement_conj {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) (γ : FundamentalGroup X x) :
    Q.holonomy e' γ = homElement φ e e' * P.holonomy e γ * (homElement φ e e')⁻¹ :=
  (exists_hom_apply_eq_smul_iff P Q e e' (homElement φ e e')).mp
    ⟨φ, (op_homElement_smul φ e e').symm⟩ γ

/-- The functor from the principal `Γ`-bundles over a path-connected, locally path-connected
space to the action groupoid of the conjugation action of `Γ` on the homomorphisms from the
fundamental group at `x`: a bundle goes to its holonomy at a chosen point over `x`, and a
morphism `φ : P ⟶ Q` to the element `g` with `φ e_P = e_Q · g`. -/
noncomputable def holonomyFunctor (Γ : Type v) [Group Γ] {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    PrincipalBundleB Γ X ⥤ HomGroupoid (FundamentalGroup X x) Γ where
  obj P := HomGroupoid.of (P.holonomy (P.nonempty_fiber x).some)
  map {P Q} φ := ⟨homElement φ (P.nonempty_fiber x).some (Q.nonempty_fiber x).some,
    MonoidHom.ext fun γ => (holonomy_eq_homElement_conj φ _ _ γ).symm⟩
  map_id P := Subtype.ext (homElement_id P _)
  map_comp φ ψ := Subtype.ext (homElement_comp φ ψ _ _ _)

/-- The functor `holonomyFunctor` is faithful: a morphism of bundles over a path-connected base
is determined by its value at one point. -/
theorem holonomyFunctor_faithful (x : X) : (holonomyFunctor Γ x).Faithful where
  map_injective {P Q} φ ψ h := by
    have h1 : homElement φ (P.nonempty_fiber x).some (Q.nonempty_fiber x).some =
        homElement ψ (P.nonempty_fiber x).some (Q.nonempty_fiber x).some :=
      congrArg Subtype.val h
    refine hom_ext_of_apply_eq φ ψ ((P.nonempty_fiber x).some : P.TotalSpace) ?_
    rw [← op_homElement_smul φ _ (Q.nonempty_fiber x).some, h1, op_homElement_smul]

/-- The functor `holonomyFunctor` is full: every element conjugating the holonomy of `P` into
that of `Q` comes from a morphism of bundles. -/
theorem holonomyFunctor_full (x : X) : (holonomyFunctor Γ x).Full where
  map_surjective {P Q} f := by
    obtain ⟨g, hg⟩ := f
    have hg' : ∀ γ, Q.holonomy (Q.nonempty_fiber x).some γ =
        g * P.holonomy (P.nonempty_fiber x).some γ * g⁻¹ := fun γ =>
      (DFunLike.congr_fun (F := FundamentalGroup X x →* Γ) hg γ).symm
    obtain ⟨φ, hφ⟩ := (exists_hom_apply_eq_smul_iff P Q _ _ g).mpr hg'
    exact ⟨φ, Subtype.ext ((homElement_eq_iff φ _ _ g).mpr hφ)⟩

/-- The functor `holonomyFunctor` is essentially surjective over a semilocally simply connected
base: every homomorphism is the holonomy of a bundle. -/
theorem holonomyFunctor_essSurj (hX : SemilocallySimplyConnected X) (x : X) :
    (holonomyFunctor Γ x).EssSurj where
  mem_essImage Y := by
    obtain ⟨P, e, he⟩ := exists_holonomy_eq hX (HomGroupoid.toMonoidHom Y)
    obtain ⟨g, hg⟩ := P.holonomy_conj (P.nonempty_fiber x).some e
    let f : (holonomyFunctor Γ x).obj P ⟶ Y :=
      ⟨g, MonoidHom.ext fun γ => by
        change g * P.holonomy (P.nonempty_fiber x).some γ * g⁻¹ = (HomGroupoid.toMonoidHom Y) γ
        rw [← hg γ, he]⟩
    exact ⟨P, ⟨(Groupoid.isoEquivHom
      (C := ActionCategory Γ (ConjHom (FundamentalGroup X x) Γ)) _ _).symm f⟩⟩

/-- **The groupoid of principal bundles as an action groupoid.** Over a path-connected, locally
path-connected and semilocally simply connected space with base point `x`, the category of
principal `Γ`-bundles is equivalent to the action groupoid of `Γ` acting by conjugation on the
homomorphisms from the fundamental group at `x` to `Γ`. -/
theorem nonempty_equivalence_homGroupoid (hX : SemilocallySimplyConnected X) (x : X) :
    Nonempty (PrincipalBundleB Γ X ≌ HomGroupoid (FundamentalGroup X x) Γ) := by
  have := holonomyFunctor_faithful (Γ := Γ) x
  have := holonomyFunctor_full (Γ := Γ) x
  have := holonomyFunctor_essSurj (Γ := Γ) hX x
  have : (holonomyFunctor Γ x).IsEquivalence := {}
  exact ⟨(holonomyFunctor Γ x).asEquivalence⟩

end Equivalence

/-- **The groupoid of principal bundles over a connected manifold as an action groupoid.** Over
a connected space modelled on a real normed space, with base point `x`, the category of
principal `Γ`-bundles is equivalent to the action groupoid of `Γ` acting by conjugation on the
homomorphisms from the fundamental group at `x` to `Γ`. -/
theorem nonempty_equivalence_homGroupoid_of_chartedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]
    (x : M) : Nonempty (PrincipalBundleB Γ M ≌ HomGroupoid (FundamentalGroup M x) Γ) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact nonempty_equivalence_homGroupoid (ChartedSpace.semilocallySimplyConnected E M) x

end PrincipalBundleB

end FiniteGauge
