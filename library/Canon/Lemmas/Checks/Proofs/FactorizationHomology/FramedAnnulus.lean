import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Standard
import Canon.Lemmas.FactorizationHomology.DiskRestriction
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationMaps
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.AnnulusMaps
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.ArrowTheory

/-!
# The ends of framed annuli

By the excision theorem, two homeomorphisms of a framed surface with the product of a curve and the
line give equivalent algebras if, on annuli, their real coordinates tend to infinity at the same
end. This condition cannot be dropped. The example is the plane without the origin, and the functor
that takes a framed surface to a map of spaces: configurations of embedded framed planes go to
configurations of points, a plane to two of its points.

## Main results

* `Checks.FramedAnnulus.not_forall_areNaturallyEquivalentOver`
-/

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open FactorizationHomology.ParticleKind
open FactorizationHomology.Surface (annulus)
open FactorizationHomology.Surface.annulus (coordinate)

noncomputable section

namespace Checks.FramedAnnulus

/-- Non-empty open intervals, bounded or not, are disc-like. -/
theorem isDiscLike_of_isOpen {U : Set ℝ} (h : IsOpen U) (hU : U.OrdConnected) (hne : U.Nonempty) :
    IntervalOp.IsDiscLike Set.univ U :=
  IntervalOp.IsBasic.isDiscLike ⟨Set.subset_univ _, hne, hU, ⟨U, h, (Set.inter_univ U).symm⟩,
    fun hc => noncompact_univ ℝ ((IsClopen.eq_univ ⟨hc.isClosed, h⟩ hne) ▸ hc)⟩

/-- The algebras of the two coordinates on the annulus are not equivalent. -/
theorem not_areNaturallyEquivalentOver {F : (Mfld2Op.{0} true).1 ⟶ SpaceArrows}
    (hF : strongMaps.family F = (β_ _ _).hom ≫ (halves true).toSpaces) {p p' : C(annulus, ℝ)}
    (hp : ∀ x, p x = Real.log ‖coordinate x‖) (hp' : ∀ x, p' x = -Real.log ‖coordinate x‖) :
    ¬ AreNaturallyEquivalentOver SpaceArrows.proj
      ((Mfld2Op.preimage annulus Set.univ p fun _ => Set.mem_univ _).1.1 ≫ F)
      ((Mfld2Op.preimage annulus Set.univ p' fun _ => Set.mem_univ _).1.1 ≫ F) := fun H => by
  obtain ⟨η, θ, hθ, hm, hd⟩ := exists_components (halves true) hF H
  let V : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U} :=
    ⟨Set.univ, isDiscLike_of_isOpen isOpen_univ Set.ordConnected_univ Set.univ_nonempty⟩
  let U : Fin 2 → {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U} :=
    ![⟨Set.Iio 0, isDiscLike_of_isOpen isOpen_Iio Set.ordConnected_Iio Set.nonempty_Iio⟩,
      ⟨Set.Ioi 0, isDiscLike_of_isOpen isOpen_Ioi Set.ordConnected_Ioi Set.nonempty_Ioi⟩]
  have hU : Disjoint (U 0).1 (U 1).1 := Set.disjoint_left.2 fun x (hx : x < 0) hx' =>
    lt_asymm hx hx'
  have hV (i : Fin 2) : (U i).1 ⊆ V.1 := Set.subset_univ _
  obtain ⟨χ, hχ, hχ'⟩ := exists_inverse_atMember (hθ (.single V.2))
  obtain ⟨χ₁, hχ₁, -⟩ := exists_inverse_atMember (hθ (.single (U 0).2))
  have h {A B : SSet.{0}} {f g : A ⟶ B} (h : AreNaturallyEquivalent f g) :
      AnnulusReversal.Homotopic f g :=
    let ⟨H, h₀, h₁, _⟩ := h
    ⟨H, h₀, h₁⟩
  have h₀ (x : annulus) : 0 < ‖coordinate x‖ :=
    norm_pos_iff.2 (Surface.annulus.range_coordinate.subset ⟨x, rfl⟩)
  refine Surface.annulus.false_of_homotopic (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun _ => union_app hV hU) (fun _ => union_app hV hU)
    (h (areNaturallyEquivalent_union hV hU hm)) (atMember_app_eq_empty hm) (h hχ) (h hχ') (h hχ₁)
    (h (areNaturallyEquivalent_decay _ (hd _)))
  · exact Set.mem_univ (p x)
  · exact Set.mem_univ (p' x)
  · change p x < 0 ↔ _
    rw [hp, Real.log_neg_iff (h₀ x)]
  · change 0 < p x ↔ _
    rw [hp, Real.log_pos_iff (h₀ x).le]
  · change p' x < 0 ↔ _
    rw [hp', neg_lt_zero, Real.log_pos_iff (h₀ x).le]
  · change 0 < p' x ↔ _
    rw [hp', neg_pos, Real.log_neg_iff (h₀ x)]

/-- **The condition on the ends of framed surfaces cannot be dropped.** In the excision theorem,
two homeomorphisms of a framed surface with the product of a curve and the line do not always give
equivalent algebras. -/
theorem not_forall_areNaturallyEquivalentOver : ¬ ∀ (V : SSet.{1}) (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q], (∀ K : SSet.{1}, (∀ m, Small.{0} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) →
    ∀ A : (Disk2Op.{0} true false : SSet.{1}) ⟶ V, IsDiskAlgebra true false q A →
    ∀ F, IsSurfaceFactorizationHomologyFunctor.{0, 0} true false q A F →
    ∀ (M : Surface.{0} true) (Y : Type) [TopologicalSpace Y], IsManifoldWithCorners 1 Y →
    ∀ h h' : M ≃ₜ Y × ℝ, AreNaturallyEquivalentOver q
      ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ F)
      ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ F) := fun H => by
  obtain ⟨F, hF, hF', h₀, h₁⟩ := (halves true).exists_toArrows
  obtain ⟨h, hh⟩ := Surface.annulus.exists_homeomorph
  have hv {P : ((Mfld2Op.{0} true).1 ⟶ SpacesTimes.{0}) → Prop} (hP : ∀ K, P (toSpaces K)) (v) :
      P (F ≫ strongMaps.eval _ _ v) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    revert i
    rw [Fin.forall_fin_two, h₀, h₁]
    exact ⟨hP _, hP _⟩
  have hM := SpaceArrows.isSymMonFunctor_of_eval hF' (hv isSymMonFunctor_toSpaces)
  have hK := SpaceArrows.isLeftKanExtendedFromDisk2_of_eval hF'
    (hv isLeftKanExtendedFromDisk2_toSpaces)
  let e := (Homeomorph.punitProd Circle).symm
  exact not_areNaturallyEquivalentOver hF hh (fun x => congrArg Neg.neg (hh x))
    (H _ _ (fun _ => SpaceArrows.isCompatibleWithColimitsOfShape_proj) _
      (isDiskAlgebra_ι_comp false inferInstance hM) F ⟨hM, hK, .refl _ _⟩ annulus _
      (isManifoldWithCorners_one_discrete_prod_circle PUnit)
      (h.trans (e.prodCongr (.refl ℝ))) (h.trans (e.prodCongr (.neg ℝ))))

end Checks.FramedAnnulus
