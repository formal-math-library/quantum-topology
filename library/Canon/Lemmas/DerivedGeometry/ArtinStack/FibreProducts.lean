import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange

/-!
# Fibre products along equivalences

Equivalences of the three corners of a fibre product with a left fibration induce an equivalence of
the fibre products, and an equivalence of left fibrations induces equivalences of their slices.

## Main results

* `InfinityCat.isEquivalence_of_isPullback`: fibre products.
* `InfinityCat.exists_isEquivalence_slices`: slices.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry
open CategoryTheory.Limits (pullback)

namespace InfinityCat

/-- An invertible edge leads from every vertex of the target of an equivalence to an image. -/
theorem IsEquivalence.exists_invertible_edge_app {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : IsEquivalence F) (y : Y _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : Edge y (F.app _ x)), IsInvertibleEdge j := by
  have := hF.2.1
  obtain ⟨x, i, hi⟩ := hF.exists_invertible_edge_to y
  obtain ⟨I⟩ := hi.nonempty_invStruct
  exact ⟨x, I.inv, i, i, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩

section FibreProducts

variable {P Q T Y P' Q' T' Y' : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ T} {h : Q ⟶ Y} {τ : T ⟶ Y}
  {a' : P' ⟶ Q'} {b' : P' ⟶ T'} {h' : Q' ⟶ Y'} {τ' : T' ⟶ Y'}

/-- **Fibre products along equivalences.**  Equivalences of the three corners of a fibre product
with a left fibration induce one of the fibre products. -/
theorem isEquivalence_of_isPullback (sq : IsPullback a b h τ) (sq' : IsPullback a' b' h' τ')
    (hτ : leftFibrations τ) (hτ' : leftFibrations τ') {F : Y ⟶ Y'} (hF : IsEquivalence F)
    {f : Q ⟶ Q'} (hf : IsEquivalence f) (wf : f ≫ h' = h ≫ F) {g : T ⟶ T'} (hg : IsEquivalence g)
    (wg : g ≫ τ' = τ ≫ F) {Φ : P ⟶ P'} (h₁ : Φ ≫ a' = a ≫ f) (h₂ : Φ ≫ b' = b ≫ g) :
    IsEquivalence Φ := by
  obtain ⟨_, _, F', -, hF'⟩ := id hF
  obtain ⟨_, _, f', -, hf'⟩ := id hf
  have := hτ.innerFibration
  have := hτ'.innerFibration
  -- the base change of `τ'` to `Y` is equivalent to `τ`
  let u₁ := pullback.snd τ' F
  let u₂ := pullback.fst τ' F
  have sqU : IsPullback u₂ u₁ τ' F := IsPullback.of_hasPullback τ' F
  have hu₁ : leftFibrations u₁ :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqU hτ'
  have := hu₁.innerFibration
  have hu₂ : IsEquivalence u₂ := ((leftFibrations.isCoCartesianFibration hτ')
    |>.exists_isEquivalence_lift_of_isPullback sqU hF hF'.symm).1
  let g₁ : T ⟶ pullback τ' F := sqU.lift g τ wg
  have hg₁ : IsEquivalenceOver τ u₁ g₁ :=
    (hu₂.of_comp_right (by rwa [sqU.lift_fst] : IsEquivalence (g₁ ≫ u₂))).isEquivalenceOver
      (leftFibrations.isCoCartesianFibration hτ) (leftFibrations.isCoCartesianFibration hu₁)
      (sqU.lift_snd _ _ _)
  -- so its base change to `Q` is equivalent to `P`
  let v₁ := pullback.snd u₁ h
  let v₂ := pullback.fst u₁ h
  have sqV : IsPullback v₂ v₁ u₁ h := IsPullback.of_hasPullback u₁ h
  let e : P ⟶ pullback u₁ h :=
    sqV.lift (b ≫ g₁) a (by rw [Category.assoc, sqU.lift_snd, sq.w])
  have he : IsEquivalence e :=
    hg₁.isEquivalence_baseChange sq.flip sqV (sqV.lift_fst _ _ _) (sqV.lift_snd _ _ _)
  -- and it is the base change of `P'` along `f`
  let ψ : pullback u₁ h ⟶ P' := sq'.lift (v₁ ≫ f) (v₂ ≫ u₂) (by
    rw [Category.assoc, Category.assoc, wf, sqU.w, sqV.w_assoc])
  have sqψ : IsPullback ψ v₁ a' f := by
    refine IsPullback.of_right ?_ (sq'.lift_fst _ _ _) sq'.flip
    rw [sq'.lift_snd, wf]
    exact sqV.paste_horiz sqU
  have hψ : IsEquivalence ψ := ((leftFibrations.isCoCartesianFibration
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq'.flip hτ'))
    |>.exists_isEquivalence_lift_of_isPullback sqψ hf hf'.symm).1
  convert he.comp hψ using 1
  refine sq'.hom_ext ?_ ?_
  · rw [h₁, Category.assoc, sq'.lift_fst, sqV.lift_snd_assoc]
  · rw [h₂, Category.assoc, sq'.lift_snd, sqV.lift_fst_assoc, Category.assoc, sqU.lift_fst]

end FibreProducts

section Slices

variable {B Y Y' : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {q' : Y' ⟶ B}

/-- **Slices along an equivalence.**  An equivalence of left fibrations that carries `y` to a vertex
joined to `y'` by an invertible edge induces an equivalence of the slices under them. -/
theorem exists_isEquivalence_slices (hq : leftFibrations q) (hq' : leftFibrations q') {F : Y ⟶ Y'}
    (hF : F ≫ q' = q) {y : Y _⦋0⦌} {y' : Y' _⦋0⦌} (j : Edge y' (F.app _ y))
    (hj : IsInvertibleEdge j) :
    ∃ f : altSlice (SSet.const y : Δ[0] ⟶ Y) ⟶ altSlice (SSet.const y' : Δ[0] ⟶ Y'),
      f ≫ altSlice.forget (SSet.const y' : Δ[0] ⟶ Y') =
        altSlice.forget (SSet.const y : Δ[0] ⟶ Y) ≫ F ∧ IsEquivalence f := by
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory Y' := quasicategory_of_leftFibrations hq'
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  let τ' := altSlice.forget (SSet.const y' : Δ[0] ⟶ Y')
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hτ' : leftFibrations τ' := altSlice.leftFibrations_forget _
  have hy := HomInitial.isStronglyInitial_identity y
  obtain ⟨x, e, hx, he⟩ := SSet.leftFibrations.exists_edge_lift hτ' (sliceIdentity y')
    (j.ofEq (SSet.yonedaEquiv_const y').symm rfl)
  have hxi : IsStronglyInitial x := (HomInitial.isStronglyInitial_identity y').of_invertible_forget
    e (isInvertibleEdge_of_edge_eq (f := j) he.symm hj)
  obtain ⟨f, hf, hfx⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ' (τ ≫ F) hy x
    (hx.trans (congrArg (F.app _) (SSet.yonedaEquiv_const y).symm))
  refine ⟨f, hf, leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp τ q hτ hq)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp τ' q' hτ' hq') f ?_ hy (hfx ▸ hxi)⟩
  rw [← Category.assoc, hf, Category.assoc, hF]

end Slices

end InfinityCat
