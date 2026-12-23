/-
The 2-unitors beneath a braiding on a Gray monoid are those of the Gray monoid.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.GrayIdentities

/-!
# The 2-unitors beneath a braiding on a Gray monoid

A braided monoidal bicategory has 2-unitors `λ`, `μ`, `ρ` of its own, of which only `μ` is
prescribed. On a Gray monoid `μ` consists of identities, and then the unit laws leave no choice for
`λ` and `ρ`: they consist of identities, too.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.InducedSymmetry

open UnbiasedPoint BicategoricalCoherence

section Coherence

variable {M : Type u} [Bicategory.{w, v} M] {a b c d : M}

/-- A 2-cell that agrees with an identity up to transport is an identity. -/
theorem isId_of_sameCell {f g f' g' : a ⟶ b} {η : f ⟶ g} {θ : f' ⟶ g'} (e : SameCell η θ)
    (hη : ∃ p, η = eqToHom p) : ∃ p, θ = eqToHom p := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  simpa using hη

/-- A 2-cell that agrees with an identity, perhaps between other objects, is an identity. -/
theorem isId_of_heq (ha : a = c) (hb : b = d) {f g : a ⟶ b} {f' g' : c ⟶ d} (hf : f ≍ f')
    (hg : g ≍ g') {η : f ⟶ g} {θ : f' ⟶ g'} (e : η ≍ θ) (hη : IsId₂ η) : IsId₂ θ := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq e
  exact hη

/-- An isomorphism is an identity if its inverse is. -/
theorem isId_of_inv {f g : a ⟶ b} {e : f ≅ g} (h : IsId₂ e.inv) : IsId₂ e.hom :=
  have : IsId₂ e.symm.hom := h
  inferInstanceAs (IsId₂ e.symm.inv)

/-- A 2-cell is an identity if its composite with an identity is one. -/
theorem isId_of_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [hη : IsId₂ η]
    (h : IsId₂ (η ≫ θ)) : IsId₂ θ := by
  obtain ⟨rfl, rfl⟩ := hη.out
  obtain ⟨p, hp⟩ := h.out
  exact ⟨p, by simpa using hp⟩

variable [Bicategory.Strict M]

instance (f : a ⟶ b) : IsId₂ (BicategoricalCoherence.refl f).iso.hom :=
  inferInstanceAs (IsId₂ (𝟙 f))

instance (f : a ⟶ b) (g h : b ⟶ c) [BicategoricalCoherence g h]
    [IsId₂ (iso (f := g) (g := h)).hom] :
    IsId₂ (BicategoricalCoherence.whiskerLeft f g h).iso.hom :=
  inferInstanceAs (IsId₂ (f ◁ (iso (f := g) (g := h)).hom))

instance (f g : a ⟶ b) (h : b ⟶ c) [BicategoricalCoherence f g]
    [IsId₂ (iso (f := f) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.whiskerRight f g h).iso.hom :=
  inferInstanceAs (IsId₂ ((iso (f := f) (g := g)).hom ▷ h))

instance (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence (𝟙 b) g]
    [IsId₂ (iso (f := 𝟙 b) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.tensorRight f g).iso.hom :=
  inferInstanceAs (IsId₂ ((ρ_ f).inv ≫ f ◁ (iso (f := 𝟙 b) (g := g)).hom))

instance (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence g (𝟙 b)]
    [IsId₂ (iso (f := g) (g := 𝟙 b)).hom] :
    IsId₂ (BicategoricalCoherence.tensorRight' f g).iso.hom :=
  inferInstanceAs (IsId₂ (f ◁ (iso (f := g) (g := 𝟙 b)).hom ≫ (ρ_ f).hom))

instance (f g : a ⟶ b) [BicategoricalCoherence f g] [IsId₂ (iso (f := f) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.left f g).iso.hom :=
  inferInstanceAs (IsId₂ ((λ_ f).hom ≫ (iso (f := f) (g := g)).hom))

instance (f g : a ⟶ b) [BicategoricalCoherence f g] [IsId₂ (iso (f := f) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.left' f g).iso.hom :=
  inferInstanceAs (IsId₂ ((iso (f := f) (g := g)).hom ≫ (λ_ g).inv))

instance (f g : a ⟶ b) [BicategoricalCoherence f g] [IsId₂ (iso (f := f) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.right f g).iso.hom :=
  inferInstanceAs (IsId₂ ((ρ_ f).hom ≫ (iso (f := f) (g := g)).hom))

instance (f g : a ⟶ b) [BicategoricalCoherence f g] [IsId₂ (iso (f := f) (g := g)).hom] :
    IsId₂ (BicategoricalCoherence.right' f g).iso.hom :=
  inferInstanceAs (IsId₂ ((iso (f := f) (g := g)).hom ≫ (ρ_ g).inv))

instance (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d) [BicategoricalCoherence (f ≫ g ≫ h) i]
    [IsId₂ (iso (f := f ≫ g ≫ h) (g := i)).hom] :
    IsId₂ (BicategoricalCoherence.assoc f g h i).iso.hom :=
  inferInstanceAs (IsId₂ ((α_ f g h).hom ≫ (iso (f := f ≫ g ≫ h) (g := i)).hom))

instance (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d) [BicategoricalCoherence i (f ≫ g ≫ h)]
    [IsId₂ (iso (f := i) (g := f ≫ g ≫ h)).hom] :
    IsId₂ (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  inferInstanceAs (IsId₂ ((iso (f := i) (g := f ≫ g ≫ h)).hom ≫ (α_ f g h).inv))

instance {f g h i : a ⟶ b} [BicategoricalCoherence g h] [IsId₂ (iso (f := g) (g := h)).hom]
    (η : f ⟶ g) (θ : h ⟶ i) [IsId₂ η] [IsId₂ θ] : IsId₂ (η ⊗≫ θ) :=
  inferInstanceAs (IsId₂ (η ≫ (iso (f := g) (g := h)).hom ≫ θ))

/-- Whiskering with an identity reflects identities. -/
theorem isId_of_whiskerLeft {f : a ⟶ b} [hf : IsId₁ f] {g h : b ⟶ c} {η : g ⟶ h}
    (hη : IsId₂ (f ◁ η)) : IsId₂ η := by
  obtain ⟨rfl, rfl⟩ := hf.out
  exact ⟨isId_of_sameCell (SameCell.id_whiskerLeft η) hη.out⟩

/-- Whiskering with an identity reflects identities. -/
theorem isId_of_whiskerRight {f g : a ⟶ b} {η : f ⟶ g} {h : b ⟶ c} [hh : IsId₁ h]
    (hη : IsId₂ (η ▷ h)) : IsId₂ η := by
  obtain ⟨rfl, rfl⟩ := hh.out
  exact ⟨isId_of_sameCell (SameCell.whiskerRight_id η) hη.out⟩

end Coherence

variable {N : SymMonBicat.{w, v, u}} [Bicategory.Strict N.carrier] [hN : IsGray N]

instance (A B C D : N.carrier) : IsId₂ (N.monoidal.pentagonator.app A B C D).hom := by
  obtain ⟨e, he⟩ := hN.out.pentagonator A B C D
  exact ⟨e, congrArg Iso.hom he⟩

/-- In a Gray monoid the tensor product with the unit reflects identities. -/
theorem isId_of_unit_tensor {a b : N.carrier} {f g : a ⟶ b} {η : f ⟶ g}
    {x y : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} {θ : x ⟶ y} [hθ : IsId₂ θ]
    (hx : x = 𝟙 _) (h : IsId₂ (N.monoidal.toTensorAssociator.cell θ η)) : IsId₂ η := by
  have hG : GrayTensorLaws N.monoidal.toTensorAssociator N.monoidal.tensorUnit :=
    { hN.out with isCubical := hN.out.isCubical }
  subst hx
  obtain ⟨rfl, rfl⟩ := hθ.out
  exact isId_of_heq (hG.tensorObj_unit_left _) (hG.tensorObj_unit_left _) (hG.tensorHom_unit_left _)
    (hG.tensorHom_unit_left _) (hG.map₂_unit_left η) h

/-- In a Gray monoid the tensor product with the unit reflects identities. -/
theorem isId_of_tensor_unit {a b : N.carrier} {f g : a ⟶ b} {η : f ⟶ g}
    {x y : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} {θ : x ⟶ y} [hθ : IsId₂ θ]
    (hx : x = 𝟙 _) (h : IsId₂ (N.monoidal.toTensorAssociator.cell η θ)) : IsId₂ η := by
  have hG : GrayTensorLaws N.monoidal.toTensorAssociator N.monoidal.tensorUnit :=
    { hN.out with isCubical := hN.out.isCubical }
  subst hx
  obtain ⟨rfl, rfl⟩ := hθ.out
  exact isId_of_heq (hG.tensorObj_unit_right _) (hG.tensorObj_unit_right _)
    (hG.tensorHom_unit_right _) (hG.tensorHom_unit_right _) (hG.map₂_unit_right η) h

/-- On a Gray monoid 2-unitors with the prescribed middle part that satisfy the unit laws are
those of the Gray monoid. -/
theorem twoUnitors_eq (ν : TwoUnitors N.monoidal.tensorUnit)
    [hν : Supplements.MonoidalUnitLaws N.monoidal.twoUnitors ν N.monoidal.pentagonator] :
    ν = N.monoidal.twoUnitors := by
  have hm (A B : N.carrier) : IsId₂ (ν.middleApp A B).hom := by
    obtain ⟨e, he⟩ := hN.out.middleApp A B
    rw [hν.out.1]
    exact ⟨e, congrArg Iso.hom he⟩
  have hl (A B : N.carrier) : ν.leftApp A B = N.monoidal.twoUnitors.leftApp A B := by
    have h := hν.out.2.1 N.monoidal.tensorUnit.unit A B
    simp only [bicategoricalComp] at h
    have h₁ : IsId₂ (ν.leftApp A B).hom := isId_of_unit_tensor (Bicategory.Strict.id_comp _)
      (isId_of_comp _ _ (isId_of_inv (isId_of_whiskerLeft (IsId₂.of_comp _ _
        ((congrArg IsId₂ h).mpr inferInstance)))))
    obtain ⟨e, he⟩ := hN.out.leftApp A B
    have h₂ : IsId₂ (N.monoidal.twoUnitors.leftApp A B).hom := ⟨e, congrArg Iso.hom he⟩
    exact Iso.ext (IsId₂.eq _ _)
  have hr (A B : N.carrier) : ν.rightApp A B = N.monoidal.twoUnitors.rightApp A B := by
    have h := hν.out.2.2 A B N.monoidal.tensorUnit.unit
    simp only [bicategoricalComp] at h
    have h₁ : IsId₂ (ν.rightApp A B).hom := isId_of_tensor_unit (Bicategory.Strict.id_comp _)
      (isId_of_comp _ _ (isId_of_whiskerRight (IsId₂.of_comp _ _ (isId_of_comp _ _
        (isId_of_comp _ _ (isId_of_comp _ _ (isId_of_comp _ _
          ((congrArg IsId₂ h).mp inferInstance))))))))
    obtain ⟨e, he⟩ := hN.out.rightApp A B
    have h₂ : IsId₂ (N.monoidal.twoUnitors.rightApp A B).hom := ⟨e, congrArg Iso.hom he⟩
    exact Iso.ext (IsId₂.eq _ _)
  have hm' := hν.out.1
  generalize N.monoidal.twoUnitors = ν' at hl hr hm'
  obtain ⟨l, _, m, _, r, _⟩ := ν
  obtain ⟨l', _, m', _, r', _⟩ := ν'
  obtain rfl : l = l' := funext fun A => funext fun B => congrArg Iso.symm (hl A B)
  obtain rfl : m = m' := funext fun A => funext fun B => congrArg Iso.symm (congrFun₂ hm' A B)
  obtain rfl : r = r' := funext fun A => funext fun B => congrArg Iso.symm (hr A B)
  rfl

end ComplementaryLemmas.InducedSymmetry
