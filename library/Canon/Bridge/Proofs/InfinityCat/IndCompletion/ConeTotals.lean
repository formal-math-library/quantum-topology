import Canon.Lemmas.InfinityCat.Filtered.ConstantEnd
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConeMap

/-!
# Totals of left fibrations over a cone

A left fibration over the cone on `K` deforms onto its fibre at the tip, along a lift of the
deformation of the cone.  When `K` is weakly contractible it is hence weakly equivalent to its base
change along the cylinder `K ⊗ Δ[1]`, and so its part over the base is the whole as soon as the
part of that base change over the start is.

See more: Lurie, *Higher topos theory*, Proposition 3.3.4.5.

## Main results

* `SSet.cone.isWeakEquivalence_tip`: the fibre at the tip is the whole.
* `SSet.cone.isWeakEquivalence_base`: the criterion for the part over the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.cone

variable {K E : SSet.{u}} {p : E ⟶ cone K}

/-- The fibre at the tip of a left fibration over a cone is weakly equivalent to the whole. -/
theorem isWeakEquivalence_tip (hp : leftFibrations p) :
    HigherCat.IsWeakEquivalence
      (pullback.fst p (const (tip K) : (Δ[0] : SSet.{u}) ⟶ cone K)) := by
  let c : (Δ[0] : SSet.{u}) ⟶ cone K := const (tip K)
  let i := pullback.fst p c
  have hi : i ≫ p = const (tip K) := by
    rw [show i ≫ p = pullback.snd p c ≫ c from pullback.condition, comp_const]
  have : Mono c := mono_of_mono_fac (show c ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hpush : (i ▷ Δ[1]) ≫ p ▷ Δ[1] ≫ push K = fst _ _ ≫ i ≫ p := by
    rw [← comp_whiskerRight_assoc, hi, comp_const]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (eq_tip_of_mem (tipPart_unionProd_le K m (Or.inr ⟨fun _ ↦ rfl, trivial⟩))).trans rfl
  obtain ⟨L, hL, hLi, hL₀⟩ := hp.exists_homotopy_lift i (p ▷ Δ[1] ≫ push K) (fst _ _ ≫ i) (𝟙 E)
    (by rw [hpush, Category.assoc])
    (by rw [ι₀_comp_assoc, ι₀_push, Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  let r : E ⟶ pullback p c := pullback.lift (ι₁ ≫ L) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hL, ι₁_comp_assoc, ι₁_push, comp_const, comp_const])
  refine HigherCat.isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · rw [show i ≫ r = 𝟙 _ from pullback.hom_ext (by
      rw [Category.assoc, pullback.lift_fst, ← ι₁_comp_assoc, hLi, ι₁_fst_assoc, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)]
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk L hL₀
      (pullback.lift_fst _ _ _).symm (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm

/-- Over a weakly contractible `K` the base change of a left fibration on the cone to the cylinder
is weakly equivalent to the whole. -/
theorem isWeakEquivalence_body (hp : leftFibrations p)
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k : K _⦋0⦌) :
    HigherCat.IsWeakEquivalence (pullback.fst p (body K)) := by
  let c : (Δ[0] : SSet.{u}) ⟶ cone K := const (tip K)
  let F := pullback p c
  let t : ∀ X : SSet.{u}, X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from
  have hFK : IsPullback (fst F K) (snd F K) (t F) (t K) :=
    IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct F K)
      stdSimplex.isTerminalObj₀
  have hc : t K ≫ c = ι₁ ≫ body K := by
    rw [comp_const]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ((eq_tip_of_mem (x := (ι₁ ≫ body K).app m x) fun _ ↦ rfl).trans rfl).symm
  have h₁ : IsPullback (fst F K ≫ pullback.fst p c) (snd F K) p (ι₁ ≫ body K) := by
    have h₀ : IsPullback (pullback.fst p c) (t F) p c := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (t F) (pullback.snd p c)]
      exact IsPullback.of_hasPullback p c
    have := hFK.paste_horiz h₀
    rwa [hc] at this
  let z := pullback.snd p (body K)
  let e : F ⊗ K ⟶ pullback p (body K) := pullback.lift (fst F K ≫ pullback.fst p c)
    (snd F K ≫ ι₁) (h₁.w.trans (Category.assoc _ _ _).symm)
  have hz : leftFibrations z := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback p (body K)) hp
  have he : IsPullback e (snd F K) z ι₁ :=
    IsPullback.of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p (body K))
  obtain ⟨r, her, H, hH₀, hH₁⟩ := Eventual.exists_retraction_end hz he
  have hew : HigherCat.IsWeakEquivalence e :=
    HigherCat.isWeakEquivalence_of_homotopyInverse e r (by rw [her])
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk H hH₀ hH₁
        (by ext n ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim))).symm
  refine hew.of_comp_left ?_
  rw [pullback.lift_fst]
  exact (Eventual.isWeakEquivalence_fst_of_contractible F hK k).comp (isWeakEquivalence_tip hp)

/-- The part over the base is weakly equivalent to the whole when, after base change to the
cylinder on a weakly contractible `K`, the part over the start is. -/
theorem isWeakEquivalence_base (hp : leftFibrations p)
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k : K _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (body K)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst p (base K)) := by
  let sq := (IsPullback.of_hasPullback (pullback.snd p (body K)) (ι₀ : K ⟶ _)).paste_horiz
    (IsPullback.of_hasPullback p (body K))
  rw [show pullback.fst p (base K) = sq.isoPullback.inv ≫
    pullback.fst (pullback.snd p (body K)) ι₀ ≫ pullback.fst p (body K) from
      sq.isoPullback_inv_fst.symm]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_body hp hK k))

end SSet.cone
