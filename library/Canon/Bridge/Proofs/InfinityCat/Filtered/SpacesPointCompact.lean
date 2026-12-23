import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesTotals
import Canon.Lemmas.InfinityCat.CompactObjects.PathModel
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# The point is a compact space

In the quasicategory of spaces the points over the stages of a small filtered colimit are, up to
weak equivalence, all the points over the colimit cocone.  Read over the product of the shape with
a point, this says that the point is a compact object.

See more: Lurie, *Higher topos theory*, Example 5.3.4.15.

## Main results

* `InfinityCat.isCardinalCompact_point`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

/-- The point is `κ`-compact in the spaces for every infinite `κ`. -/
theorem isCardinalCompact_point {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    SSet.IsCardinalCompact.{u} κ kanComplexNerve.point.{u} := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  intro K hKs p c hK hc
  suffices key : ∀ (g : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (r : K ⟶ kanComplexNerve.{u})
      (d : (coconeSpace r) _⦋0⦌), coconeCylinder d = g → SSet.IsColimitCocone d →
      SSet.IsWeakEquivalence (pullback.fst (comma.toProd
        (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) (coconeHomotopy d))
        ((Δ[0] : SSet.{u + 1}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) from
    key _ p c rfl hc
  intro h r d hd hd'
  obtain rfl : ι₀ ≫ h = r := by rw [← hd, ι₀_coconeCylinder]
  have hK₀ : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K :=
    ⟨hK.1, fun A q h ↦ hK.2 A q (h.trans_le (Cardinal.lift_le.2 hκ))⟩
  refine (isWeakEquivalence_legArrows_iff _ h d hd).2 ?_
  have key := isWeakEquivalence_pullback_fst_comma_of_isColimitCocone hKs hK₀ h (coconeApex d)
    (by have e := isColimitCocone_of_sset hd'; rwa [hd] at e)
  -- the cocone over the product with a point is the base change along an isomorphism
  let σ : ((Δ[0] : SSet.{u + 1}) ⊗ K) ⊗ Δ[1] ⟶ K ⊗ Δ[1] := snd _ _ ▷ Δ[1]
  have : IsIso (snd (Δ[0] : SSet.{u + 1}) K) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  obtain ⟨r, hr⟩ := exists_isPullback_comma_snd kanComplexNerve.point.{u} h σ
    (q' := legMap h) rfl
  have : IsIso r := hr.isIso_fst_of_isIso
  have sq := (IsPullback.of_hasPullback (legProj kanComplexNerve.point.{u} h) ι₀).paste_horiz hr
  have e₀ : (ι₀ : (Δ[0] : SSet.{u + 1}) ⊗ K ⟶ _) ≫ σ = snd _ _ ≫ ι₀ := ι₀_comp _
  rw [e₀] at sq
  let z := comma.toProd (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) h ≫
    snd _ _
  let l := pullback.lift (pullback.fst (legProj kanComplexNerve.point.{u} h) ι₀ ≫ r)
    (pullback.snd (legProj kanComplexNerve.point.{u} h) ι₀ ≫ snd _ _)
    (by rw [sq.w, Category.assoc] : _ ≫ z = _ ≫ (ι₀ : K ⟶ K ⊗ Δ[1]))
  have sq₂ : IsPullback l (pullback.snd (legProj kanComplexNerve.point.{u} h) ι₀)
      (pullback.snd z ι₀) (snd (Δ[0] : SSet.{u + 1}) K) :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact sq) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback z ι₀)
  have : IsIso l := sq₂.isIso_fst_of_isIso
  have hw := (HigherCat.isWeakEquivalence_of_isIso l).comp key
  rw [pullback.lift_fst] at hw
  exact (HigherCat.isWeakEquivalence_of_isIso r).of_comp_right hw

end InfinityCat
