import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.Bicategory.SkeletalZTwo

/-!
# The skeletal 2-category on `ℤ/2`: semistrictness, and a twisted syllepsis

The symmetric monoidal 2-category `SkeletalZTwo.symmetricMonoidal` of
`Canon.Lemmas.Bicategory.SkeletalZTwo` is a Gray monoid and is Crans semistrict.

The same 2-category carries a second symmetric monoidal structure with the same tensor product,
braiding components, braiding cells and hexagonators, `symmetricMonoidalTwist`: the unit and the
counit of the adjoint equivalence of the braiding are the non-identity 2-cells, and so is the
syllepsis cell `β ⇒ β•`.  Its full twist `β ∘ β ⇒ 1`, the composite of the two, is an identity.
The label of the syllepsis cell is always the label of the counit (`syllepsisTwist_forced`), so on
this 2-category the full twist of a symmetric monoidal structure with these hexagonators is
always an identity.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SkeletalZTwo

/-- The tensor of Example 2.30 is cubical. -/
theorem tensor_isCubical : tensor.IsCubical :=
  ⟨fun x => ⟨(tensor.mapId x).hom.eq, Iso.ext (cell_ext (by
      rw [eqToIso.hom, lbl_eqToHom']; rfl))⟩,
    fun f g₁ g₂ => ⟨(tensor.mapComp _ _).hom.eq, Iso.ext (cell_ext (by
      rw [eqToIso.hom, lbl_eqToHom']; exact mul_zero (val g₁)))⟩,
    fun f₁ f₂ _ => ⟨(tensor.mapComp _ _).hom.eq, Iso.ext (cell_ext (by
      rw [eqToIso.hom, lbl_eqToHom']; exact zero_mul (val f₂)))⟩⟩

/-- Example 2.30 is a Gray monoid: strictly associative and unital, with identity associator,
unitors, pentagonator and 2-unitors, and a cubical tensor. -/
theorem isGrayMonoid : IsGrayMonoid tensorAssociator pentagonator twoUnitors where
  tensorObj_assoc A B C := by cases A; cases B; cases C; rfl
  tensorObj_unit_left A := by cases A; rfl
  tensorObj_unit_right A := by cases A; rfl
  assocApp A B C := by cases A; cases B; cases C; rfl
  assocInvApp A B C := by cases A; cases B; cases C; rfl
  assocNat f g h := iso_eq_eqToIso _ rfl
  assocInvNat f g h := iso_eq_eqToIso _ rfl
  assocUnit A B C := hom_eq_eqToHom _ rfl
  assocCounit A B C := hom_eq_eqToHom _ (by cases A; cases B; cases C; decide)
  lApp A := by cases A; rfl
  rApp A := by cases A; rfl
  lInvApp A := by cases A; rfl
  rInvApp A := by cases A; rfl
  lNat f := iso_eq_eqToIso _ rfl
  rNat f := iso_eq_eqToIso _ rfl
  lUnit A := hom_eq_eqToHom _ rfl
  lCounit A := hom_eq_eqToHom _ (by cases A; decide)
  rUnit A := hom_eq_eqToHom _ rfl
  rCounit A := hom_eq_eqToHom _ (by cases A; decide)
  pentagonator A B C D := iso_eq_eqToIso _ rfl
  leftApp A B := iso_eq_eqToIso _ rfl
  middleApp A B := iso_eq_eqToIso _ rfl
  rightApp A B := iso_eq_eqToIso _ rfl
  isCubical := tensor_isCubical

/-- Example 2.30 is a Crans semistrict symmetric monoidal 2-category. -/
theorem isCransSemistrict : IsCransSemistrict symmetricMonoidal where
  isGrayMonoid := isGrayMonoid
  bApp_unit_left x := by cases x; exact ⟨rfl, rfl⟩
  bApp_unit_right x := by cases x; exact ⟨rfl, rfl⟩
  hexR_unit₁ x y := iso_eq_eqToIso _ rfl
  hexR_unit₂ x y := iso_eq_eqToIso _ rfl
  hexR_unit₃ x y := iso_eq_eqToIso _ rfl
  hexS_unit₁ x y := iso_eq_eqToIso _ rfl
  hexS_unit₂ x y := iso_eq_eqToIso _ rfl
  hexS_unit₃ x y := iso_eq_eqToIso _ rfl

section Trans

variable {B : Type*} [Bicategory B]

/-- Two strong transformations into `Pt` with the same components and naturality labels are
isomorphic by the modification all of whose components are labelled `κ`. -/
def zModIsoLbl (κ : ZMod 2) {F G : B ⥤ᵖ Pt} (η θ : F ⟶ G)
    (happ : ∀ a, val (η.app a) = val (θ.app a))
    (hnat : ∀ {a b : B} (f : a ⟶ b), (η.naturality f).hom.lbl = (θ.naturality f).hom.lbl) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoLbl κ (happ a)) (fun f => cell_ext (by
    simp only [val_comp, lbl_comp', lbl_whiskerLeft, lbl_isoLbl_hom, hnat f, lbl_whiskerRight]
    exact add_comm _ _))

/-- The adjoint equivalence `zEquiv` between pseudofunctors into `Pt`, with its unit labelled
`κ` in place of `0`; its counit is then labelled `κ` as well. -/
def zEquivLbl (κ : ZMod 2) (F G : B ⥤ᵖ Pt) (c : ∀ {a b : B}, (a ⟶ b) → ZMod 2)
    (he : ∀ {a b : B} (f : a ⟶ b), val (F.map f) = val (G.map f))
    (hnn : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).lbl + c g = c f + (G.map₂ η).lbl)
    (hid : ∀ a : B, c (𝟙 a) + (G.mapId a).hom.lbl = (F.mapId a).hom.lbl)
    (hcomp : ∀ {a b d : B} (f : a ⟶ b) (g : b ⟶ d),
      c (f ≫ g) + (G.mapComp f g).hom.lbl = (F.mapComp f g).hom.lbl + c g + c f) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := zTrans F G c he hnn hid hcomp)
    (g := zTrans G F c (fun f => (he f).symm) (fun η => z2_swap (hnn η))
      (fun a => z2_swap₂ (hid a)) (fun f g => z2_swap₃ (hcomp f g)))
    (zModIsoLbl κ _ _ (fun _ => rfl) (fun f => by
      show (0 : ZMod 2) = 0 + (c f + (0 + (c f + 0)))
      rw [zero_add, zero_add, add_zero, add_self]))
    (zModIsoLbl κ _ _ (fun _ => rfl) (fun f => by
      show (0 : ZMod 2) + (c f + (0 + (c f + 0))) = 0
      rw [zero_add, zero_add, add_zero, add_self]))

end Trans

/-- The braiding of Example 2.30 with the unit and the counit of its adjoint equivalence labelled
`κ`: the components are identities and the naturality cell `β_{f,g}` is labelled `f g`, as in
`braiding`. -/
def braidingLbl (κ : ZMod 2) : Braiding tensorAssociator :=
  zEquivLbl κ _ _ (fun f => val f.1 * val f.2)
    (fun f => add_comm (val f.1) (val f.2))
    (fun {a b} {f g} η => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩; rcases η with ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩
      dsimp only at e₁ e₂; subst e₁ e₂
      revert f₁ f₂ l₁ l₂
      show ∀ (_ _ _ _ : ZMod 2), _
      decide)
    (fun a => rfl)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩; rcases d with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
      revert f₁ f₂ g₁ g₂
      show ∀ (_ _ _ _ : ZMod 2), _
      decide)

/-- The counit of the adjoint equivalence `braidingLbl κ` is labelled `κ`. -/
theorem lbl_bCounitIso_braidingLbl (κ : ZMod 2) (A B : Pt) :
    ((braidingLbl κ).bCounitIso A B).hom.lbl = κ := by
  cases A; cases B; revert κ; decide

/-- The naturality cell of `braidingLbl κ` at `(f, g)` is labelled `f g`. -/
theorem lbl_bNat_braidingLbl (κ : ZMod 2) (f g : Pt.pt ⟶ Pt.pt) :
    ((braidingLbl κ).bNat f g).hom.lbl = val f * val g := rfl

/-- The hexagonators with identity components on the braiding `braidingLbl κ`. -/
def hexagonatorsTwist (κ : ZMod 2) : Hexagonators (braidingLbl κ) where
  hexR A B C := isoOfEq (by cases A; cases B; cases C; rfl)
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide +revert
  hexS A B C := isoOfEq (by cases A; cases B; cases C; rfl)
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide +revert

/-- A syllepsis on the braiding `braidingLbl κ` with components labelled `l`. -/
def syllepsisTwist (κ l : ZMod 2) : Syllepsis (braidingLbl κ) where
  app A B := isoLbl l (by cases A; cases B; rfl)
  naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'
    apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide +revert

/-- Over identity hexagonators the axiom (SM6.i) forces the label of the syllepsis cell to be
the label of the counit of the braiding: the full twist `β ∘ β ⇒ 1`, whose label is their sum,
is an identity. -/
theorem syllepsisTwist_forced (κ l : ZMod 2)
    (h : (syllepsisTwist κ l).CompatR (hexagonatorsTwist κ)) : l = κ := by
  have a := congrArg Cell.lbl (h Pt.pt Pt.pt Pt.pt)
  clear h
  revert a
  revert κ l
  decide

/-- The symmetric monoidal structure of Example 2.30 with a twisted syllepsis: the unit and the
counit of the adjoint equivalence of the braiding are labelled `1`, and so is the syllepsis cell
`β ⇒ β•`; everything else is as in `symmetricMonoidal`. -/
def symmetricMonoidalTwist : SymmetricMonoidalBicategory tensorAssociator pentagonator
    pentagonator_associahedron tensorUnit twoUnitors where
  braiding := braidingLbl 1
  hexagonators := hexagonatorsTwist 1
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  breenPolytope A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  syllepsis := syllepsisTwist 1 1
  compatR A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  compatS A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  symmetric A B := by
    cases A; cases B; exact cell_ext (by decide)

/-- The twisted structure is Crans semistrict: its tensor, unit, braiding components and
hexagonators are those of Example 2.30. -/
theorem isCransSemistrict_twist : IsCransSemistrict symmetricMonoidalTwist where
  isGrayMonoid := isGrayMonoid
  bApp_unit_left x := by cases x; exact ⟨rfl, rfl⟩
  bApp_unit_right x := by cases x; exact ⟨rfl, rfl⟩
  hexR_unit₁ x y := iso_eq_eqToIso _ rfl
  hexR_unit₂ x y := iso_eq_eqToIso _ rfl
  hexR_unit₃ x y := iso_eq_eqToIso _ rfl
  hexS_unit₁ x y := iso_eq_eqToIso _ rfl
  hexS_unit₂ x y := iso_eq_eqToIso _ rfl
  hexS_unit₃ x y := iso_eq_eqToIso _ rfl

/-- In the twisted structure the hexagonator `R` is an identity. -/
theorem hexR_eq_twist (A B C : Pt) :
    ∃ e, symmetricMonoidalTwist.hexagonators.hexR A B C = eqToIso e :=
  iso_eq_eqToIso _ rfl

/-- In the twisted structure the hexagonator `S` is an identity. -/
theorem hexS_eq_twist (A B C : Pt) :
    ∃ e, symmetricMonoidalTwist.hexagonators.hexS A B C = eqToIso e :=
  iso_eq_eqToIso _ rfl

/-- In the twisted structure the full twist `β_{B,A} ∘ β_{A,B} ⇒ 1` is an identity: the labels
of the syllepsis cell and of the counit cancel. -/
theorem fullTwist_eq_twist (A B : Pt) :
    ∃ e, symmetricMonoidalTwist.syllepsis.fullTwistIso A B = eqToIso e :=
  iso_eq_eqToIso _ (by cases A; cases B; decide)

/-- In the twisted structure the syllepsis cell `β ⇒ β•` is not an identity: its label is
`1`. -/
theorem syllepsis_ne_twist :
    ¬ ∃ e, symmetricMonoidalTwist.syllepsis.app Pt.pt Pt.pt = eqToIso e := by
  rintro ⟨e, h⟩
  have := congrArg (fun i => Cell.lbl i.hom) h
  simp only [eqToIso.hom, lbl_eqToHom'] at this
  exact absurd this (by decide)

/-- In the twisted structure `β_{1,g}` is an identity. -/
theorem bNat_id_left_twist (A : Pt) {B B' : Pt} (g : B ⟶ B') :
    ∃ e, symmetricMonoidalTwist.braiding.bNat (𝟙 A) g = eqToIso e :=
  iso_eq_eqToIso _ (zero_mul (val g))

/-- In the twisted structure `β_{f,1}` is an identity. -/
theorem bNat_id_right_twist {A A' : Pt} (f : A ⟶ A') (B : Pt) :
    ∃ e, symmetricMonoidalTwist.braiding.bNat f (𝟙 B) = eqToIso e :=
  iso_eq_eqToIso _ (mul_zero (val f))

/-- In the twisted structure the composition cell of the tensor at `(g, g')` then
`(β_{a,b}, f')` is an identity. -/
theorem mapComp_bApp_fst_twist {a b X X' Y' Z' : Pt} (g : X ⟶ tensorAssociator.tensorObj a b)
    (g' : X' ⟶ Y') (f' : Y' ⟶ Z') :
    ∃ e, tensorAssociator.tensor.mapComp (g ×ₘ g')
      (symmetricMonoidalTwist.braiding.bApp a b ×ₘ f') = eqToIso e :=
  iso_eq_eqToIso _ (mul_zero (val g'))

/-- In the twisted structure the composition cell of the tensor at `(g, β_{a,b})` then
`(f, f')` is an identity. -/
theorem mapComp_bApp_snd_twist {a b X Y Z Z' : Pt} (g : X ⟶ Y) (f : Y ⟶ Z)
    (f' : tensorAssociator.tensorObj b a ⟶ Z') :
    ∃ e, tensorAssociator.tensor.mapComp (g ×ₘ symmetricMonoidalTwist.braiding.bApp a b)
      (f ×ₘ f') = eqToIso e :=
  iso_eq_eqToIso _ (zero_mul (val f))

end CategoryTheory.Bicategory.SkeletalZTwo
