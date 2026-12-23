import Canon.GradedModule.Shift
import Canon.KTheory.Shift
import Canon.Lemmas.GradedModule.Shift

/-!
# The Grothendieck group of finitely generated graded projective modules

For a ring `A` with a `ℤ`-grading `𝒜`, the group `KTheory.GradedK0 𝒜` is the split Grothendieck
group of the category of finitely generated graded projective `A`-modules. It is a module
over the Laurent polynomials `ℤ[T;T⁻¹]`, where `T` acts by shifting the grading up by one.

## Main definitions

* `KTheory.GradedK0 𝒜`: the group.
* `KTheory.GradedK0.of M hM`: the class of a finitely generated graded projective module.
* the `Module (LaurentPolynomial ℤ) (GradedK0 𝒜)` instance.
-/

universe u w

open CategoryTheory

namespace KTheory

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]

/-- The Grothendieck group `K₀` of a graded ring: the split Grothendieck group of the category
of finitely generated graded projective left modules and degree-preserving linear maps, a module
over `ℤ[q, q⁻¹]` in which `q` raises the grading by one (`KTheory.SplitK0.laurentAction`). The
group of right modules is the group of the opposite grading, `GradedModuleCatB.opGrading`.

Convention: modules are left modules and q raises degrees by one, as in Khovanov–Lauda (pp. 25–26); with right modules it is GradedK0 (opGrading 𝒜). Relations: [P] = [P′] + [P″] for P ≅ P′ ⊕ P″, for projectives those of short exact sequences.

See more: khovanov-lauda-i p.26
See more: khovanov-lauda-i p.25 -/
abbrev GradedK0 (𝒜 : ℤ → σ) [GradedRing 𝒜] : AddCommGrpCat.{u + 1} :=
  SplitK0 (GradedModuleCatB.isFGProjective 𝒜).FullSubcategory

variable {𝒜 : ℤ → σ} [GradedRing 𝒜]

instance GradedK0.instAddCommGroup : AddCommGroup (GradedK0 𝒜) :=
  SplitK0.instAddCommGroup _

noncomputable instance GradedK0.instModule : Module (LaurentPolynomial ℤ) (GradedK0 𝒜) :=
  SplitK0.instModule _

/-- The class `[M]` in the Grothendieck group of the graded ring of a graded module `M` that is
finitely generated and projective.

See more: khovanov-lauda-i p.26 -/
def GradedK0.of (M : GradedModuleCatB 𝒜) (hM : GradedModuleCatB.isFGProjective 𝒜 M) :
    GradedK0 𝒜 :=
  SplitK0.of (ObjectProperty.FullSubcategory.mk M hM)

end KTheory
