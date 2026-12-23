import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.CobordismProgram.CobordismCategory.CollaredLifts
import Canon.CobordismProgram.CobordismCategory.FrameReplacement
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.ThetaClassifyingSpace
import Canon.Topology.Homotopy.SerreFibration

/-!
# The classifying space of the cobordism category

The classifying space of the cobordism category with a tangential structure has two forms: one comes
from smooth families of cobordisms over extended simplices, the other from the spaces of embedded
cobordisms. They are weakly equivalent.
-/

open CategoryTheory CobordismProgram
open scoped ContinuousMap

namespace ComparisonTheorems.CobordismCategory

/-- **The classifying space of the cobordism category.** Let `d ≥ 1` and let `θ : B → BO(d)` be a
continuous map. The library forms the classifying space `thetaClassifyingSpace θ` from smooth
families of cobordisms over extended simplices, with bundle maps to `θ^*γ_d`. It is weakly
equivalent to the classifying space `B C_θ'` of the topological category of Galatius, Madsen,
Tillmann and Weiss, for every Serre fibration `θ' : B' → BO(d)` that replaces `θ`, which means that
there is a homotopy equivalence `B → B'` over `BO(d)`. In particular this holds for the frame
replacement of `θ`, which is such a fibration, and for `θ` itself if it is a Serre fibration.

A morphism of `C_θ'` is a cobordism in a slab `[a₀, a₁] × ℝ^∞` with a lift of its Gauss map through
`θ'`. The lift restricts to the given lifts on the collars, or it is only asked to agree with them
in the walls: the theorem holds for the category with all lifts and for its subcategory, whose
morphisms have the subspace topology. Weakly equivalent means that a finite zigzag of weak
equivalences of simplicial sets joins the first space to the singular simplicial set of the second.

Catalogue: qt-thm-w-std-bridge-2-36-cobordism-classifying-space-are-weakly-equivalent-

First proved or stated (we believe): Galatius, Madsen, Tillmann, Weiss (2009), The homotopy type of the cobordism category.
See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.19
See more: gmtw-homotopy-type-cobordism p.22 -/
theorem thetaClassifyingSpace_areWeaklyEquivalent {d : ℕ} (hd : 1 ≤ d) {B : Type}
    [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d)) :
    (frameReplacement θ).IsSerreFibration ∧
    (∃ e : B ≃ₕ FrameReplacement θ, (frameReplacement θ).comp e.toFun = θ) ∧
    ∀ {B' : Type} [TopologicalSpace B'] (θ' : C(B', TopCat.infiniteGrassmannian d)) (e : B ≃ₕ B'),
      θ'.IsSerreFibration → θ'.comp e.toFun = θ →
        AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
          ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj
            (TopologicalCategory.classifyingSpace ((arrowTopology θ').induced
              (wideSubcategoryInclusion (collaredLifts θ')).mapArrow.obj)))) ∧
        AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
          ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj
            (TopologicalCategory.classifyingSpace (arrowTopology θ')))) :=
  sorry

end ComparisonTheorems.CobordismCategory
