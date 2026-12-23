import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Resolutions
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.PrLLimits.SectionBaseChange
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.InfinityCat.PrL

/-!
# Pullbacks of presentable quasicategories along cocontinuous isofibrations

For cocontinuous `F : A ⟶ X` and `G : B ⟶ X` between presentable quasicategories, `G` an
isofibration, the objects `F a ⟶ x ⟵ G b` form a presentable quasicategory with compact
generators having sequential resolutions, and so do those of them with both arrows invertible.
These are equivalent to the strict pullback, which is therefore presentable (Lurie, *Higher topos
theory*, Proposition 5.5.3.13).

## Main results

* `InfinityCat.isPresentable_invertibleCospans`
* `InfinityCat.isPresentable_of_isPullback_isofibration`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open InfinityCat.arrowsFrom

namespace InfinityCat

variable {A B X : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory X]
  {F : A ⟶ X} {G : B ⟶ X}

/-- The pairs of arrows out of values of two functors with a common target, both invertible, as
a pullback of the invertible parts, form a presentable quasicategory. -/
theorem isPresentable_invertibleCospans (hA : IsPresentable.{w} A) (hB : IsPresentable.{w} B)
    (hX : IsPresentable.{w} X) (hF : SSet.PreservesSmallColimits.{w} F)
    (hG : SSet.PreservesSmallColimits.{w} G) :
    ∃ (N : SSet.{u}) (_ : Quasicategory N) (a : N ⟶ (invertiblePart F : SSet.{u}))
      (b : N ⟶ (invertiblePart G : SSet.{u})),
      IsPullback a b ((invertiblePart F).ι ≫ π F) ((invertiblePart G).ι ≫ π G) ∧
        IsPresentable.{w} N := by
  have : Quasicategory (arrowsFrom F) := quasicategory_arrowsFrom
  have : Quasicategory (arrowsFrom G) := quasicategory_arrowsFrom
  obtain ⟨hcF, hbF, hpF⟩ := cocontinuous hA.1 hX.1 hF
  obtain ⟨hcG, hbG, hpG⟩ := cocontinuous hB.1 hX.1 hG
  have hπG := isIsofibration_π G
  let M := pullback (π F) (π G)
  let α : M ⟶ arrowsFrom F := pullback.fst _ _
  let β : M ⟶ arrowsFrom G := pullback.snd _ _
  have sq : IsPullback α β (π F) (π G) := IsPullback.of_hasPullback _ _
  have : Quasicategory M := (hπG.of_isPullback sq.flip).1
  have hM := isPresentable_of_isPullback hπG sq (arrowsFrom.isPresentable hA hX hF)
    (arrowsFrom.isPresentable hB hX hG) (hasSmallFillers_of_locallySmall hX.2.1) hpF hpG
    (exists_isInitialOver_π' hA.1 hF) (exists_isInitialOver_π' hB.1 hG)
  obtain ⟨-, hα, hβ⟩ := cocontinuous_of_isPullback hπG sq hcF hcG hpF hpG
  obtain ⟨κA, SA, -, hSA, hSAc, hdetA⟩ := IsPresentable.exists_detecting hA.sset
  obtain ⟨κB, SB, -, hSB, hSBc, hdetB⟩ := IsPresentable.exists_detecting hB.sset
  obtain ⟨κ, S, hκ, hκAB, hS, hSc, hαS, hβS, hres⟩ :=
    exists_sequentialResolutions hM (arrowsFrom.isPresentable hA hX hF)
      (arrowsFrom.isPresentable hB hX hG) hα hβ (max κA κB)
  -- the first arrow invertible
  let P₁ : Set (M _⦋0⦌) := α.app (op ⦋0⦌) ⁻¹' invertibleVertices F
  have hQF := isClosedUnderSmallColimits_invertibleVertices hA.1 hX.1 hF
  have hQG := isClosedUnderSmallColimits_invertibleVertices hB.1 hX.1 hG
  have hP₁ : IsClosedUnderSmallColimits.{w} M P₁ := hQF.preimage hα
  have hres₁ := hasSequentialResolutions_fullSubcomplex_preimage
    (hasColimitsOfShape_of_isCocomplete hcF small_natNerve) hα hQF hκ hres hαS
    fun g hg q hq f => exists_factor_invertibleVertices hκ hA.1 hX.1 hA.2.1 hF
      (fun s hs => isCardinalCompact_of_le ((le_max_left _ _).trans hκAB) (hSAc s hs)) hdetA
      (hαS g hg) hq f
  let M₁ : SSet.{u} := (fullSubcomplex M P₁ : SSet.{u})
  -- the second arrow invertible
  let Φ : M₁ ⟶ arrowsFrom G := (fullSubcomplex M P₁).ι ≫ β
  have : Small.{w} (Subtype.val ⁻¹' S : Set (M₁ _⦋0⦌)) :=
    small_of_injective (f := fun s : (Subtype.val ⁻¹' S : Set _) => (⟨_, s.2⟩ : S))
      fun s t h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have hN := isPresentable_fullSubcomplex_preimage (A := M₁)
    (fun K hK p => let ⟨c, hc, _⟩ := hP₁.exists_isColimitCocone hM.1 K hK p; ⟨c, hc⟩)
    (hasColimitsOfShape_of_isCocomplete hcG small_natNerve)
    (exists_small_homSpace_fullSubcomplex hM.2.1)
    (Φ := Φ) (PresentableObj.preservesSmallColimits_comp (hP₁.preservesSmallColimits_ι hM.1) hβ)
    hQG hκ (G := Subtype.val ⁻¹' S) (fun s hs => hP₁.isCardinalCompact hM.1 s (hSc _ hs)) hres₁
    (fun s hs => hβS _ hs)
    fun g hg q hq f => exists_factor_invertibleVertices hκ hB.1 hX.1 hB.2.1 hG
      (fun s hs => isCardinalCompact_of_le ((le_max_right _ _).trans hκAB) (hSBc s hs)) hdetB
      (hβS _ hg) hq f
  let P₂ : Set (M₁ _⦋0⦌) := Φ.app (op ⦋0⦌) ⁻¹' invertibleVertices G
  let N : SSet.{u} := (fullSubcomplex M₁ P₂ : SSet.{u})
  let i : N ⟶ M := (fullSubcomplex M₁ P₂).ι ≫ (fullSubcomplex M P₁).ι
  let a : N ⟶ (invertiblePart F : SSet.{u}) := Subcomplex.lift (i ≫ α)
    (range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff (P := P₁) _).1 y.1.2)
  let b : N ⟶ (invertiblePart G : SSet.{u}) := Subcomplex.lift (i ≫ β)
    (range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff (P := P₂) _).1 y.2)
  refine ⟨N, inferInstance, a, b, IsPullback.mk' ?_ (fun Z c d h₁ h₂ => ?_) fun Z c d h => ?_, hN⟩
  · simp only [a, b, Subcomplex.lift_ι_assoc, Category.assoc, sq.w]
  · rw [← cancel_mono i]
    refine sq.hom_ext ?_ ?_
    · simpa [a] using congrArg (· ≫ (invertiblePart F).ι) h₁
    · simpa [b] using congrArg (· ≫ (invertiblePart G).ι) h₂
  · let m : Z ⟶ M := sq.lift (c ≫ (invertiblePart F).ι) (d ≫ (invertiblePart G).ι)
      (by simpa only [Category.assoc] using h)
    let m₁ : Z ⟶ M₁ := Subcomplex.lift m (range_le_fullSubcomplex _ fun z => by
      refine Set.mem_preimage.2 ?_
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sq.lift_fst]
      exact (vertex_mem_fullSubcomplex_iff _).1 (c.app _ z).2)
    refine ⟨Subcomplex.lift m₁ (range_le_fullSubcomplex _ fun z => Set.mem_preimage.2 ?_), ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        show m₁ ≫ Φ = m ≫ β from Subcomplex.lift_ι_assoc _ _ β, sq.lift_snd]
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ z).2
    · rw [← cancel_mono (invertiblePart F).ι]
      simp [a, i, m₁, m]
    · rw [← cancel_mono (invertiblePart G).ι]
      simp [b, i, m₁, m]

/-- **A strict pullback of presentable quasicategories along a cocontinuous isofibration and a
cocontinuous functor is presentable.** -/
theorem isPresentable_of_isPullback_isofibration {P : SSet.{u}} [Quasicategory P] {a : P ⟶ A}
    {b : P ⟶ B} (sq : IsPullback a b F G) (hGi : IsIsofibration G) (hA : IsPresentable.{w} A)
    (hB : IsPresentable.{w} B) (hX : IsPresentable.{w} X)
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G) :
    IsPresentable.{w} P := by
  obtain ⟨N, _, nA, nB, hN, hpres⟩ := isPresentable_invertibleCospans hA hB hX hF hG
  let πA := (invertiblePart F).ι ≫ π F
  let r₁ : pullback πA G ⟶ _ := pullback.fst _ _
  have hN' : IsPullback r₁ (pullback.snd _ _) πA G := IsPullback.of_hasPullback _ _
  have hr₁ : IsIsofibration r₁ := by
    have : Quasicategory (invertiblePart F : SSet.{u}) := isIsofibration_invertiblePart_π.1
    exact hGi.of_isPullback hN'.flip
  have : Quasicategory (pullback πA G : SSet.{u}) := hr₁.1
  let j₁ : P ⟶ pullback πA G := hN'.lift (a ≫ idArrowPart F) b
    (by rw [Category.assoc, idArrowPart_π, sq.w])
  have sq₁ : IsPullback j₁ a r₁ (idArrowPart F) := IsPullback.of_right
    (show IsPullback (j₁ ≫ pullback.snd _ _) a G (idArrowPart F ≫ πA) by
      rw [hN'.lift_snd, idArrowPart_π]; exact sq.flip)
    (hN'.lift_fst _ _ _) hN'.flip
  let j₂ : pullback πA G ⟶ N := hN.lift r₁ (pullback.snd _ _ ≫ idArrowPart G)
    (by rw [Category.assoc, idArrowPart_π, hN'.w])
  have sq₂ : IsPullback j₂ (pullback.snd _ _) nB (idArrowPart G) := IsPullback.of_right
    (show IsPullback (j₂ ≫ nA) (pullback.snd _ _) πA (idArrowPart G ≫ (invertiblePart G).ι ≫ π G) by
      rw [hN.lift_fst, idArrowPart_π]; exact hN')
    (hN.lift_snd _ _ _) hN
  have hrB : IsIsofibration nB := by
    have : Quasicategory (invertiblePart G : SSet.{u}) := isIsofibration_invertiblePart_π.1
    exact isIsofibration_invertiblePart_π.of_isPullback hN
  have h₁ := isEquivalence_of_isPullback_section hr₁ trivialFibrations_invertiblePart_base
    idArrowPart_base sq₁
  have h₂ := isEquivalence_of_isPullback_section hrB trivialFibrations_invertiblePart_base
    idArrowPart_base sq₂
  exact (h₁.comp h₂).isPresentable_iff.2 hpres

end InfinityCat
