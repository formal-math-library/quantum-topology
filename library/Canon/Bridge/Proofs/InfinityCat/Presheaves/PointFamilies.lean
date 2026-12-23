import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Fibre
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# Families of points as colimit cocones

A weak equivalence to a Kan complex is cofinal.  So in the spaces a family of arrows out of the
point is a colimit cocone as soon as it is a weak equivalence onto the mapping space: the space is
the colimit of the constant diagram on its points, and this diagram may be restricted along it.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.isCofinal_of_isWeakEquivalence`
* `InfinityCat.isColimitCylinder_of_isWeakEquivalence_points`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

/-- A weak equivalence to a Kan complex is cofinal. -/
theorem isCofinal_of_isWeakEquivalence {A B : SSet.{u}} [KanComplex B] {f : A ⟶ B}
    (hf : Canon.IsWeakEquivalence f) : SSet.IsCofinal f := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration f
  have hqZ : IsRightFibration_o (toPt_o Z) := by
    rw [← stdSimplex.isTerminalObj₀.hom_ext (q ≫ toPt_o B) (toPt_o Z)]
    exact hq.comp (isRightFibration_toPt_of_kanComplex B)
  have : KanComplex Z := kanComplex_of_isRightFibration hqZ
  have hw : Canon.IsWeakEquivalence q :=
    (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne hi))).1 (hiq ▸ hf)
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre
      (isWeakEquivalence_vertexFibre_of_weakEquivalence hq hw))
  exact isCofinal_of_factorisation hi ht htq hiq

/-- In a quasicategory, if one weak equivalence to a mapping space is the adjoint of a colimit
cocone then so is every weak equivalence to it. -/
theorem isColimitCylinder_family_of_isWeakEquivalence {S L M : SSet.{u}} [Quasicategory S]
    {a z : S _⦋0⦌} {ν : L ⟶ SSet.mapSpace S a z} (hν : Canon.IsWeakEquivalence ν)
    (hc : IsColimitCylinder (MapSpace.family ν) z) {θ : M ⟶ SSet.mapSpace S a z}
    (hθ : Canon.IsWeakEquivalence θ) : IsColimitCylinder (MapSpace.family θ) z := by
  have : KanComplex (SSet.mapSpace S a z) := kanComplex_homSpace_of_quasicategory _ _
  have hk : ι₁ ≫ mapSpaceEval S a z = SSet.const z := MapSpace.ι₁_eval
  exact ((isCofinal_of_isWeakEquivalence hθ).isColimitCylinder_precomp_iff hk).2
    (((isCofinal_of_isWeakEquivalence hν).isColimitCylinder_precomp_iff hk).1 hc)

/-- In the spaces a family of arrows out of the point which is a weak equivalence onto the
mapping space is a colimit cocone. -/
theorem isColimitCylinder_of_isWeakEquivalence_points {M : SSet.{u + 1}}
    (k : M ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (z : kanComplexNerve.{u} _⦋0⦌)
    (θ : M ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point z)
    (hk : MapSpace.family θ = k) (hθ : HigherCat.IsWeakEquivalence θ) :
    IsColimitCylinder k z := by
  subst hk
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨P, rfl⟩ : ∃ P, z = CoherentNerve.vertexOf P := ⟨_, KanNerveConstColimit.eq_vertexOf z⟩
  let Z := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  have : ∀ c, Unique (Z.obj.obj c) := fun _ => SSet.stdSimplex.objEquiv.unique
  obtain ⟨ν, hν, hc⟩ : ∃ ν : CoherentNerve.liftedHom Z P ⟶ SSet.mapSpace kanComplexNerve.{u}
      kanComplexNerve.point (CoherentNerve.vertexOf P), Canon.IsWeakEquivalence ν ∧
        IsColimitCocone (MapSpace.family ν) (CoherentNerve.vertexOf P) := by
    rw [KanNerveConstColimit.eq_vertexOf kanComplexNerve.point.{u}]
    exact KanExtensions.exists_isColimitCocone_points
      (KanExtensions.detectsByPoints_fullSubcategory Z) P
  exact isColimitCylinder_family_of_isWeakEquivalence hν
    (isColimitCocone_iff_isColimitCylinder.1 hc)
    ((HigherCat.Bridge.isWeakEquivalence_iff θ).2 hθ)

end InfinityCat
