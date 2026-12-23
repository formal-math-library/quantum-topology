import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.FurtherNotions.StableExample.ExactTruncation

/-!
# Left adjoints of exact functors

An exact functor of stable infinity-categories that has a left adjoint on homotopy categories has
one.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

namespace ComplementaryLemmas

/-- **An exact functor of stable infinity-categories that has a left adjoint on homotopy categories
has one.** -/
theorem exists_adjunction_of_isRightAdjoint {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj) (G : D ⟶ C)
    (hG : InfinityCat.IsRightExact G.hom)
    [(Truncated.mapHomotopyCategory ((truncation 2).map G.hom)).IsRightAdjoint] :
    ∃ F : C ⟶ D, Nonempty (InfinityCat.Adjunction F G) := by
  let R := Truncated.mapHomotopyCategory ((truncation 2).map G.hom)
  let adj := CategoryTheory.Adjunction.ofIsRightAdjoint R
  suffices h : ∀ c, ∃ v : (underObjects G.hom c) _⦋0⦌, IsStronglyInitial v by
    obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G h
    exact ⟨F, hF.nonempty_adjunction⟩
  intro c
  obtain ⟨d, hd⟩ : ∃ d : D.obj _⦋0⦌,
      R.leftAdjoint.obj (HomotopyCategory.mk c) = HomotopyCategory.mk d := ⟨_, rfl⟩
  let η : HomotopyCategory.mk (V := (truncation 2).obj C.obj) c ⟶
      HomotopyCategory.mk (G.hom.app _ d) := adj.unit.app _ ≫ R.map (eqToHom hd)
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq η
  have hR {x : D.obj _⦋0⦌} (f : Edge d x) :
      HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk (f.map G.hom).toTruncated =
        adj.homEquiv _ _ (eqToHom hd ≫ HomotopyCategory.homMk f.toTruncated) := by
    rw [adj.homEquiv_unit, R.map_comp, hε]
    exact Category.assoc _ _ _
  refine ⟨underObjects.ofEdge ε, isStronglyInitial_underObjects_of_homMk hD hC G.hom
    (fun z hz => FurtherNotions.StableExample.isZeroVertex_app_of_isRightExact hC hG hz)
    (fun w hw => isPushoutSquare_comp_of_preserves (hG _) hw) ε (fun x δ => ?_) (fun f hf => ?_)
    (underObjects.base_ofEdge ε) ?_⟩
  · obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (eqToHom hd.symm ≫
      (adj.homEquiv _ (HomotopyCategory.mk x)).symm (HomotopyCategory.homMk δ.toTruncated))
    refine ⟨f, (hR f).trans ?_⟩
    rw [hf, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (adj.homEquiv _ _).apply_symm_apply _
  · have h : adj.homEquiv _ _ (eqToHom hd ≫ HomotopyCategory.homMk f.toTruncated) =
        adj.homEquiv _ _ (eqToHom hd) := by
      rw [← hR, hf, hε, adj.homEquiv_unit]
      rfl
    rw [show HomotopyCategory.homMk f.toTruncated = 𝟙 _ from
      (cancel_epi (eqToHom hd)).1 (((adj.homEquiv _ _).injective h).trans
        (Category.comp_id _).symm)]
    infer_instance
  · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
      Category.id_comp]

end ComplementaryLemmas
