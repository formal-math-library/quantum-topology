import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Canon.AlgebraicGeometry.Stack.Artin.AffineChart
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Sheaf theories as families of ∞-categories, and sheaves on stacks

The triangulated categories `Shv(S)` of a sheaf theory are the homotopy categories of stable
∞-categories. A sheaf on an algebraic stack is a compatible family of sheaves on the affine schemes
over it, where the compatibility is one of objects of these ∞-categories.

## Main definitions

* `ComplementaryLemmas.familyLimit`: the limit of a family of ∞-categories on the affine schemes.
* `ComplementaryLemmas.SheafFamily P`: the ∞-categories of sheaves on the affine schemes, with
  `!`-pullback.
* `ComplementaryLemmas.stackSheaves P 𝒳`: the ∞-category of sheaves on an algebraic stack.
-/

universe w v u

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat SatakeTheory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k]

section Family

variable {X : SSet.{u + 1}} (q : X ⟶ nerve (AffineOver k)ᵒᵖ)

/-- The member over `S` of a contravariant family of ∞-categories on the affine schemes over `k`,
given as a coCartesian fibration. -/
abbrev familyMember (S : AffineOver k) : SSet.{u + 1} :=
  fibre q (nerveEquiv.symm (op S))

variable {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ AffineOver k)

/-- The limit of a contravariant family of ∞-categories on the affine schemes over `k` along a
diagram of affine schemes: the families of objects that are compatible with pullback. -/
abbrev familyLimit : SSet.{u + 1} :=
  coCartesianSections q (fst (nerve Jᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ nerveMap F.op)

/-- The value of a compatible family at an affine scheme of the diagram. -/
def familyLimit.eval (j : J) : familyLimit q F ⟶ familyMember q (F.obj j) :=
  Subcomplex.lift (coCartesianSectionsEval q _ (nerveEquiv.symm (op j)))
    (range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q _ _).trans
      ((lift_fst_assoc _ _ _).trans ((const_comp _ _).trans
        (congrArg const (nerveMap_app_mk₀ F.op (op j)))))))

/-- The restriction of a compatible family to another diagram. -/
def familyLimit.restrict {J' : Type (u + 1)} [Category.{u} J'] (G : J' ⥤ J) :
    familyLimit q F ⟶ familyLimit q (G ⋙ F) :=
  coCartesianSectionsRestrict _ _ (nerveMap G.op) ≫
    Subcomplex.homOfLE (le_of_eq (congrArg _ (by rw [whiskerRight_fst_assoc]; rfl)))

end Family

/-- The ∞-categories `Shv(S)` of sheaves on the affine schemes `S` over `k`, for a sheaf theory `P`:
stable ∞-categories with small colimits, whose homotopy categories are the triangulated categories
`Shv(S)` of `P`, with the `!`-pullback `f^! : Shv(S) → Shv(T)` along `f : T → S`, which commutes
with colimits and has a left adjoint `f_!`. They have descent along coverings by smooth maps: if the
smooth maps to `S` in a sieve on `S` cover `S`, then a sheaf on `S` is a compatible family of
sheaves on the members of the sieve.
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
class SheafFamily (P : MicrolocalSheafTheory.{w, v, u} k) where
  /-- The sheaves on all affine schemes, with the maps between them over maps of schemes. -/
  total : SSet.{u + 1}
  /-- The affine scheme on which a sheaf lives. -/
  proj : total ⟶ nerve (AffineOver k)ᵒᵖ
  /-- The `Shv(S)` form a family, with pullback along maps of affine schemes. -/
  isCoCartesianFibration : IsCoCartesianFibration proj
  /-- `Shv(S)` is stable. -/
  isStable (S : AffineOver k) : IsStableCategory (familyMember proj S)
  /-- `Shv(S)` has small colimits. -/
  hasSmallColimits (S : AffineOver k) : HasSmallColimits.{u} (familyMember proj S)
  /-- The homotopy category of `Shv(S)` is the category `Shv(S)` of `P`. -/
  homotopyCategory (S : AffineOver k) : StableHomotopy (isStable S) ≌ P.Shv S.obj
  /-- It is so as a triangulated category. -/
  isTriangulated (S : AffineOver k) : ∃ _ : (homotopyCategory S).functor.CommShift ℤ,
    (homotopyCategory S).functor.IsTriangulated
  /-- Pullback commutes with colimits and has a left adjoint. -/
  pullback {S T : AffineOver k} (f : T ⟶ S) : ∃ F : familyMember proj S ⟶ familyMember proj T,
    IsAssociatedFunctor proj (nerve.edgeMk f.op) F ∧ PreservesSmallColimits.{u} F ∧
      ∃ G, IsLeftAdjoint G F
  /-- Descent along coverings by smooth maps. -/
  descent {S : AffineOver k} (R : Sieve S) (_ : ∀ s : S.obj.left, ∃ (T : AffineOver k) (f : T ⟶ S),
      R f ∧ Smooth f.hom.left ∧ s ∈ Set.range f.hom.left) :
    IsEquivalence (familyLimit.restrict proj (Over.forget S)
      (ObjectProperty.ι fun f : Over S => R f.hom))

variable (P : MicrolocalSheafTheory.{w, v, u} k) [E : SheafFamily P]
  (𝒳 : ArtinStack (Spec (.of k)))

/-- The limit of the `Shv(S)` along a diagram of affine schemes `S` is a stable ∞-category. -/
theorem isStableCategory_familyLimit {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ AffineOver k) :
    IsStableCategory (familyLimit E.proj F) := by
  have hst (s : (nerve (AffineOver k)ᵒᵖ) _⦋0⦌) :
      IsStableCategory (fibre E.proj s : SSet.{u + 1}) := by
    obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
    exact E.isStable S.unop
  refine isStableCategory_coCartesianSections E.isCoCartesianFibration rfl hst
    (fun s => exists_isFinalCone_of_isStableCategory (hst s))
    (fun s => by
      have := (hst s).quasicategory
      exact hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable (hst s)) _)
    fun {s t} f => ?_
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨F, hF, hr, -⟩ := E.pullback f.unop
  have := (E.isStable S.unop).quasicategory
  have := (E.isStable T.unop).quasicategory
  exact ⟨F, hF, (preservesSmallColimits_iff F).1 hr _ fun _ => inferInstance,
    fun _ hx => isZeroVertex_app_of_preservesSmallColimits hr (E.isStable _).exists_zero hx⟩

/-- The ∞-category `Shv(Y) = lim_S Shv(S)` of sheaves on an algebraic stack `Y`, a limit over the
affine schemes `S → Y`. -/
abbrev stackSheaves : SSet.{u + 1} :=
  familyLimit E.proj (AffineChart.toAffine 𝒳)

/-- The sheaves on a stack form a stable ∞-category. -/
theorem isStableCategory_stackSheaves : IsStableCategory (stackSheaves P 𝒳) :=
  isStableCategory_familyLimit P _

/-- The `!`-pullback `Shv(Z) → Shv(Y)` along a map `Y → Z` of algebraic stacks. -/
def stackSheaves.pullback {𝒳 𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴) :
    stackSheaves P 𝒴 ⟶ stackSheaves P 𝒳 :=
  familyLimit.restrict E.proj (AffineChart.toAffine 𝒴) (AffineChart.functor φ)

end ComplementaryLemmas
