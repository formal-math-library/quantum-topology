/-
The selection over the circle read by transferred monodromies.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleEndomorphisms
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyDescent
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# The selection read by monodromies

Let the monodromies of one family of composites be, conjugated by one comparison `ζ₀`, the
absorptions of the monodromies of a middle object. They multiply with the monodromies. Transferred
to bimodule functors, two different arrows over the circle from a constant family to the
restriction of the composite are a non-zero transformation fixed by the transferred absorption.

* `FusionFieldTheory.Boundary.absorption_comp_absorption`: the absorptions multiply.
* `FusionFieldTheory.Boundary.exists_two_fixed_transfer_iff`: the transfer of fixed morphisms.
* `FusionFieldTheory.Boundary.exists_descent_transfer`: **the data of a selection by loops.**
* `FusionFieldTheory.Boundary.hasTwoCells_iff_fixed_at`: selection at a named value.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (arr pt arrFunctor zeroFunctor HomTransfer)
open FusionFieldTheory.Extension (labelEdge labelArrow HasTwoCells)
open TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w w₁ v₁ u₁

section Transfer

variable {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 2)} (hX : IsCompleteNFoldSegal X) {c b : X.Obj}
  {u₀ : (X.homSpace c b).Obj} {u₀' : (X.homSpace b c).Obj} {κ z : (X.homSpace c c).Obj}
  (ζ₀ : arr hX z ≅ arr hX u₀ ≫ arr hX u₀')

/-- **The absorptions multiply** as the monodromies. -/
theorem absorption_comp_absorption {G : Type*} [Mul G]
    {ν : G → (hoCat.mk z ⟶ hoCat.mk z)} (hν : ∀ g h, ν g ≫ ν h = ν (g * h))
    {D : G → (arr hX u₀ ≫ arr hX u₀' ⟶ arr hX u₀ ≫ arr hX u₀')}
    (hD : ∀ g, D g = ζ₀.inv ≫ (arrFunctor hX c c).map (ν g) ≫ ζ₀.hom) (g g' : G) :
    D g ≫ D g' = D (g * g') := by
  rw [hD, hD, hD, ← hν, Functor.map_comp]
  simp

/-- **Fixed morphisms are transferred.** Two different morphisms fixed by the monodromy are a
non-zero morphism fixed by a preimage of the conjugate of the monodromy. -/
theorem exists_two_fixed_transfer_iff {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    (Φ : C ⥤ (Dualizable.pt hX c ⟶ Dualizable.pt hX c)) [Φ.Full] [Φ.Faithful] {F H : C}
    (i : Φ.obj F ≅ arr hX κ) (j : Φ.obj H ≅ arr hX u₀ ≫ arr hX u₀')
    {ν : hoCat.mk z ⟶ hoCat.mk z} {D : arr hX u₀ ≫ arr hX u₀' ⟶ arr hX u₀ ≫ arr hX u₀'}
    (hD : D = ζ₀.inv ≫ (arrFunctor hX c c).map ν ≫ ζ₀.hom) {A : H ⟶ H}
    (hA : Φ.map A = j.hom ≫ D ≫ j.inv) :
    (∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z, θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ') ↔
      ∃ σ : F ⟶ H, σ ≠ 0 ∧ σ ≫ A = σ := by
  refine Iff.trans ?_ (Powers.exists_two_fixed_iff Φ i j
    (show Φ.map A ≫ j.hom = j.hom ≫ D by simp [hA]))
  let E : (hoCat.mk κ ⟶ hoCat.mk z) ≃ (arr hX κ ⟶ arr hX u₀ ≫ arr hX u₀') :=
    (Functor.FullyFaithful.ofFullyFaithful (arrFunctor hX c c)).homEquiv.trans
      ((Iso.refl _).homCongr ζ₀)
  have hE : ∀ θ, E θ ≫ D = E (θ ≫ ν) := fun θ ↦ by
    change (𝟙 (arr hX κ) ≫ (arrFunctor hX c c).map θ ≫ ζ₀.hom) ≫ D =
      𝟙 (arr hX κ) ≫ (arrFunctor hX c c).map (θ ≫ ν) ≫ ζ₀.hom
    simp [hD]
  constructor
  · rintro ⟨θ, θ', hne, e, e'⟩
    exact ⟨E θ, E θ', fun h ↦ hne (E.injective h), by rw [hE, e], by rw [hE, e']⟩
  · rintro ⟨σ, σ', hne, e, e'⟩
    refine ⟨E.symm σ, E.symm σ', fun h ↦ hne (E.symm.injective h), ?_, ?_⟩ <;>
      apply E.injective <;> simp [← hE, e, e']

variable {T : Type u₁} [Bicategory.{w₁, v₁} T]
  [∀ a a' : T, Limits.HasZeroMorphisms (a ⟶ a')] {q : Fin 2 → T} {x : Fin 2 → X.Obj}
  (Φ : HomTransfer q fun i ↦ pt hX (x i)) {u : q 0 ⟶ q 1} {u' : q 1 ⟶ q 0}

/-- **The data of a selection by loops.** Absorptions of middle monodromies at images of `u` and
`u'` which are monodromies conjugated multiply as the group; and for
any endomorphism `A` of `u ≫ u'` carried to such an absorption, two different morphisms fixed by
the monodromy are a non-zero transformation fixed by `A`. -/
theorem exists_descent_transfer {u₀ : (X.homSpace (x 0) (x 1)).Obj}
    {u₀' : (X.homSpace (x 1) (x 0)).Obj} (eu : Φ.obj u ≅ arr hX u₀)
    (eu' : Φ.obj u' ≅ arr hX u₀') {G : Type*} [Mul G] {z : (X.homSpace (x 0) (x 0)).Obj}
    (ζ₀ : arr hX z ≅ arr hX u₀ ≫ arr hX u₀') {ν : G → (hoCat.mk z ⟶ hoCat.mk z)}
    (hν : ∀ g h, ν g ≫ ν h = ν (g * h)) {t : G → (X.homSpace (x 1) (x 1)).Obj}
    (φ : ∀ g, arr hX u₀ ≫ arr hX (t g) ≅ arr hX u₀)
    (ψ : ∀ g, arr hX u₀' ≅ arr hX (t g) ≫ arr hX u₀')
    (hD : ∀ g, absorption (φ g) (ψ g) =
      ζ₀.inv ≫ (arrFunctor hX (x 0) (x 0)).map (ν g) ≫ ζ₀.hom) :
    (∀ g g', (arr hX u₀ ◁ (ψ g).hom ≫ (α_ _ _ _).inv ≫ (φ g).hom ▷ arr hX u₀') ≫
        (arr hX u₀ ◁ (ψ g').hom ≫ (α_ _ _ _).inv ≫ (φ g').hom ▷ arr hX u₀') =
      arr hX u₀ ◁ (ψ (g * g')).hom ≫ (α_ _ _ _).inv ≫ (φ (g * g')).hom ▷ arr hX u₀') ∧
    ∀ (g : G) (A : u ≫ u' ⟶ u ≫ u'),
      (Φ.equiv 0 0).functor.map A =
          ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
            eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ arr hX u₀ ◁ eu'.hom) ≫
            (arr hX u₀ ◁ (ψ g).hom ≫ (α_ _ _ _).inv ≫ (φ g).hom ▷ arr hX u₀') ≫
              arr hX u₀ ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
                (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom →
        ∀ (F : q 0 ⟶ q 0) (κ : (X.homSpace (x 0) (x 0)).Obj), (Φ.obj F ≅ arr hX κ) →
          ((∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z, θ ≠ θ' ∧ θ ≫ ν g = θ ∧ θ' ≫ ν g = θ') ↔
            ∃ σ : F ⟶ u ≫ u', σ ≠ 0 ∧ σ ≫ A = σ) := by
  refine ⟨absorption_comp_absorption hX ζ₀ hν (D := fun g ↦ absorption (φ g) (ψ g)) hD,
    fun g A hA F κ i ↦ ?_⟩
  refine exists_two_fixed_transfer_iff hX ζ₀ (Φ.equiv 0 0).functor i
    ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').symm ≪≫ Bicategory.whiskerRightIso eu _ ≪≫
      Bicategory.whiskerLeftIso (arr hX u₀) eu') (hD g) ?_
  simpa only [absorption, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Category.assoc] using hA

end Transfer

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (D.obj oneLabel).Obj}
  {v : ((D.obj oneLabel).homSpace x y).Obj}
  {hP : IsSymmetricMonoidalComplete
    ((powerTarget circle).obj D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hPA : IsSymmetricMonoidalComplete (arrows ((powerTarget circle).obj D))}
  {a b : LabelBicat hP oneLabel} {f : a ⟶ b}
  (hf : f.edge = labelEdge ((powerTarget circle).obj D) (Powers.constOneHom v))

include hf in
/-- **Selection at a named value.** From a constant endomorphism to a family with value `z` there
are two different arrows over the circle exactly when two different morphisms into `z` are fixed
by the monodromy there. -/
theorem hasTwoCells_iff_fixed_at (hD : IsSymmetricMonoidalComplete D)
    [SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]
    {hW : IsCompleteNFoldSegal (((D.obj oneLabel).homSpace x y).homSpace v v)}
    (hdisc : ∀ c d,
      IsHomotopyDiscrete ((((D.obj oneLabel).homSpace x y).homSpace v v).homSpace c d).core)
    (hfix : ∀ P Q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (p r : f ⟶ f) (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
    (m : (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace v v)).Obj)
    (hp : cellArrowOf hP p = labelArrow ((powerTarget circle).obj D)
      (appendObj ⦋0⦌ _ (Powers.familyTwoHom (constObj circle κ))))
    (hr : cellArrowOf hP r = labelArrow ((powerTarget circle).obj D)
      (appendObj ⦋0⦌ _ (Powers.familyTwoHom m)))
    {z : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj}
    (hz : objMap (evalPower _ circleBase) m = z) {ν : hoCat.mk z ⟶ hoCat.mk z}
    (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow
      (circleLoop (W := (((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice)
        ((powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace v v)).objZero m))).map
          (constMap (((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice)) :
    HasTwoCells hPA (identityArrow_arrowSource ((powerTarget circle).obj D))
        (identityArrow_arrowTarget ((powerTarget circle).obj D)) p r ↔
      ∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z, θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ' := by
  subst hz
  exact Powers.hasTwoCells_const_iff hf hD hdisc hfix p r κ m hp hr hν

end FusionFieldTheory.Boundary
