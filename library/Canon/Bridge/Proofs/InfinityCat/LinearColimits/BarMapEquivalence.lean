import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.LinearTransform.Inverse
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Relative tensor products and equivalent modules

A linear functor whose underlying functor is an equivalence has an inverse over `A`, and the
transformations over `A` to the identities give transformations of the maps of bar constructions.
So balanced functors on the two bar constructions correspond, and a relative tensor product of
`M` and `N` is one of `M` and any module equivalent to `N` (Lurie, *Higher algebra*,
Lemma 4.8.4.3).

## Main results

* `InfinityCat.areNaturallyEquivalent_barMap_comp`: mutually inverse maps of bar constructions.
* `InfinityCat.IsStableRelativeTensor.exists_of_linearEquivalence`: change of the second factor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N N' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {l' : N' ⟶ A}

/-- An invertible transformation over `A` from a composite to the identity gives one of the maps
of bar constructions. -/
theorem areNaturallyEquivalent_barMap_comp [InnerFibration l] {F : N ⟶ N'} {G : N' ⟶ N}
    (hF : F ≫ l' = l) (hG : G ≫ l = l') {H : N ⊗ Δ[1] ⟶ N} (h₀ : ι₀ ≫ H = F ≫ G)
    (h₁ : ι₁ ≫ H = 𝟙 N) (hH : H ≫ l = fst N Δ[1] ≫ l) (hi : IsInvertibleTransformation H) :
    AreNaturallyEquivalent (barMap r F hF ≫ barMap r G hG) (𝟙 (pullback r l)) := by
  let W : pullback r l ⊗ Δ[1] ⟶ pullback r l :=
    pullback.lift (fst _ _ ≫ pullback.fst r l) ((pullback.snd r l ▷ Δ[1]) ≫ H)
      (by rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition])
  refine ⟨W, ?_, ?_, fun k => ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_fst_assoc, Category.assoc, barMap_fst, barMap_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, h₀, Category.assoc, barMap_snd,
        barMap_snd_assoc]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, h₁, Category.comp_id,
        Category.id_comp]
  · refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback r l).flip _
      (s := (pullback.fst r l).app _ k) ?_ ?_
    · refine isInvertibleEdge_of_edge_eq ?_ (hi ((pullback.snd r l).app _ k))
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        pullback.lift_snd, lift_whiskerRight_assoc, const_comp]
    · rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst,
        lift_fst_assoc, const_comp]
      exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => M.map ψ.op _)
        (SimplexCategory.eq_const_to_zero _).symm

variable (hR : IsCoCartesianFibration (r ≫ p))
  (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
  (hl : IsLeftTensored p l) (hl' : IsLeftTensored p l')

include hR hr hl hl'

/-- Restriction of balanced functors along the map of bar constructions of a linear functor. -/
theorem exists_balancedFunctors_barMap {L : N ⟶ N'} (hL : IsLinearFunctor p l l' L)
    (hLc : SSet.PreservesSmallColimits.{w} hL.underlying) (E : SSet.{u}) :
    ∃ R : (balancedFunctors.{w} p r l' E : SSet.{u}) ⟶ balancedFunctors.{w} p r l E,
      R ≫ (balancedFunctors.{w} p r l E).ι =
        (balancedFunctors.{w} p r l' E).ι ≫ (MonoidalClosed.pre (barMap r L hL.1)).app E := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _⟩
  have hx : IsBalancedCocontinuous.{w} p r l' ((homVertexEquiv _ E).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2
  change IsBalancedCocontinuous.{w} p r l _
  convert hx.comp_barMap hR hr hl hl' hL hLc
  rw [Equiv.symm_apply_eq]
  exact congrArg (((MonoidalClosed.pre (barMap r L hL.1)).app E).app _)
    ((homVertexEquiv (pullback r l') E).apply_symm_apply x.1).symm

/-- **Change of the second factor.**  A relative tensor product of `M` and `N` gives, by a linear
functor `N ⟶ N'` that is an equivalence of underlying infinity-categories, one of `M` and `N'`
whose restriction is the given one up to natural equivalence. -/
theorem IsStableRelativeTensor.exists_of_linearEquivalence {T : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsStableRelativeTensor.{w} p r l P) {L : N ⟶ N'} (hL : IsLinearFunctor p l l' L)
    (hLe : IsEquivalence hL.underlying) :
    ∃ P' : pullback r l' ⟶ T, IsStableRelativeTensor.{w} p r l' P' ∧
      AreNaturallyEquivalent (barMap r L hL.1 ≫ P') P := by
  obtain ⟨G, hG, H, K, hGe, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hL.exists_linear_inverse hl hl' hLe
  obtain ⟨hT, hs, hR'⟩ := (isStableRelativeTensor_iff hP.2.2.1).1 hP
  obtain ⟨hTq, -⟩ := id hT
  have := hl.isIsofibration.2.2.1
  have := hl'.isIsofibration.2.2.1
  have hLc : SSet.PreservesSmallColimits.{w} hL.underlying := by
    obtain ⟨hX, hY, -⟩ := id hLe
    exact hLe.preservesSmallColimits
  have hGc : SSet.PreservesSmallColimits.{w} hG.underlying := by
    obtain ⟨hX, hY, -⟩ := id hGe
    exact hGe.preservesSmallColimits
  have hLG := areNaturallyEquivalent_barMap_comp (r := r) hL.1 hG.1 H₀ H₁ hH hHi
  have hGL := areNaturallyEquivalent_barMap_comp (r := r) hG.1 hL.1 K₀ K₁ hK hKi
  have hb : IsBalancedCocontinuous.{w} p r l' (barMap r G hG.1 ≫ P) :=
    hP.2.2.1.comp_barMap hR hr hl' hl hG hGc
  refine ⟨_, (isStableRelativeTensor_iff hb).2 ⟨hT, hs, fun E hE hEp hEs => ?_⟩, ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_balancedFunctors_barMap.{w} hR hr hl' hl hG hGc E
    obtain ⟨Q', hQ'⟩ := exists_balancedFunctors_barMap.{w} hR hr hl hl' hL hLc E
    have key : ∀ {X : SSet.{u}} (a : X ⟶ X), AreNaturallyEquivalent a (𝟙 X) →
        AreNaturallyEquivalent ((MonoidalClosed.pre a).app E) (𝟙 ((ihom X).obj E)) :=
      fun a ha => by
        obtain ⟨W, W₀, W₁, hW⟩ := ha
        have h := CatTransfer.areNaturallyEquivalent_pre (E := E) W hW
        rw [W₀, W₁, MonoidalClosed.pre_id] at h
        exact h
    have hQe : IsEquivalence Q := by
      refine ⟨inferInstance, inferInstance, Q', areNaturallyEquivalent_of_comp_ι ?_,
        areNaturallyEquivalent_of_comp_ι ?_⟩
      · change AreNaturallyEquivalent (𝟙 _ ≫ (balancedFunctors.{w} p r l E).ι)
          ((Q ≫ Q') ≫ (balancedFunctors.{w} p r l E).ι)
        rw [Category.assoc, hQ', reassoc_of% hQ, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
          Category.id_comp]
        simpa using (key _ hLG).symm.comp_left
          (balancedFunctors.{w} p r l E).ι
      · change AreNaturallyEquivalent ((Q' ≫ Q) ≫ (balancedFunctors.{w} p r l' E).ι)
          (𝟙 _ ≫ (balancedFunctors.{w} p r l' E).ι)
        rw [Category.assoc, hQ, reassoc_of% hQ', ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
          Category.id_comp]
        simpa using (key _ hGL).comp_left (balancedFunctors.{w} p r l' E).ι
    rw [show balancedRestriction hb E = balancedRestriction hP.2.2.1 E ≫ Q from
      (cancel_mono (balancedFunctors.{w} p r l' E).ι).1 (by
        rw [balancedRestriction_ι, Category.assoc, hQ, reassoc_of% balancedRestriction_ι,
          MonoidalClosed.pre_map, NatTrans.comp_app])]
    exact (hR' E hE hEp hEs).comp_isEquivalence hQe
  · rw [← Category.assoc]
    simpa using hLG.comp_right P

end InfinityCat
