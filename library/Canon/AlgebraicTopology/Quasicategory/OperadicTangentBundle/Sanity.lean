import Canon.AlgebraicTopology.Quasicategory.OperadicTangentBundle
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.Invariance
import Canon.Lemmas.ComplementaryLemmas.PointwiseColours

namespace ComplementaryLemmas.OperadicTangentBundleSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  InfinityCat SSet Opposite

/-- For a symmetric monoidal ∞-category `C` (the case `O^⊗ = N(Fin_*)`) the operadic tangent bundle
is an ∞-operad.
Catalogue: ht-con-operadic-tangent-bundle-of-a-presentable-operad. -/
theorem isInfinityOperad_operadicTangentBundle (C : SymmetricMonoidalInfinityCategory.{u + 1}) :
    IsInfinityOperad ((OperadicTangentBundle C.proj (𝟙 _)).ι ≫
      (pointwiseFunctorOperad C.proj (pointedFiniteSpaces.{u} : SSet.{u + 1})).hom ≫ 𝟙 _) :=
  Published2.isInfinityOperad_fullSuboperad (PointwiseColours.isInfinityOperad C _) _

/-- A colour of the pointwise structure is an excisive vertex if and only if the functor that it is
carries pushout squares to pullback squares. -/
theorem isExcisiveVertex_iff {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
    (c : (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) : SSet.{u}) _⦋0⦌) :
    IsExcisiveVertex C.proj K c.1 ↔
      IsNExcisive 1 (homOfVertex ((PointwiseColours.functor C K).app _ c)) := by
  have h (s : NFin.{u} _⦋0⦌) (hs : NFin.pt 1 = s) (G : K ⟶ C.total)
      (F' : K ⟶ (underlying C.proj : SSet.{u})) (hF' : F' ≫ (underlying C.proj).ι = G) :
      (∃ F : K ⟶ (fibre C.proj s : SSet.{u}), F ≫ (fibre C.proj s).ι = G ∧ IsNExcisive 1 F) ↔
        IsNExcisive 1 F' := by
    subst hs
    refine ⟨fun ⟨F, hF, h⟩ => ?_, fun h => ⟨_, hF', h⟩⟩
    rwa [← (cancel_mono _).1 (hF.trans hF'.symm)]
  exact h _ ((vertex_mem_fibre_iff _ _ _).1 c.2).symm _ _ (PointwiseColours.homOfVertex_functor c)

/-- For a symmetric monoidal ∞-category `C` the colours of the operadic tangent bundle are the
functors from pointed finite spaces to `C` that carry pushout squares to pullback squares.
Catalogue: ht-con-operadic-tangent-bundle-of-a-presentable-operad. -/
theorem mem_operadicTangentBundle_iff (C : SymmetricMonoidalInfinityCategory.{u + 1})
    (c : (underlying ((pointwiseFunctorOperad C.proj (pointedFiniteSpaces.{u} : SSet.{u + 1})).hom ≫
      𝟙 _) : SSet.{u + 1}) _⦋0⦌) : c.1 ∈ (OperadicTangentBundle C.proj (𝟙 _)).obj (op ⦋0⦌) ↔
        IsNExcisive 1
          (homOfVertex ((PointwiseColours.functor C pointedFiniteSpaces.{u}).app _ c)) := by
  have := (PointwiseColours.isInfinityOperad C pointedFiniteSpaces.{u}).1
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  refine (PointwiseColours.mem_fullSuboperad_iff (fun {c d} g hg hd => ?_) c).trans
    (isExcisiveVertex_iff c)
  exact (isExcisiveVertex_iff c).2 ((isNExcisive_homOfVertex_iff 1
    (g.map (PointwiseColours.functor C _)) (hg.map _)).2 ((isExcisiveVertex_iff d).1 hd))

end ComplementaryLemmas.OperadicTangentBundleSanity
