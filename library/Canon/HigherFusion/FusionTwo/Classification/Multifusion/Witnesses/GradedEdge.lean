import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.HigherFusion.FusionTwo.GradedForget
import Canon.Lemmas.HigherFusion.FusionTwo.StrictIdentified
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Duals
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.FiniteSemisimple

/-!
# Identified graded 2-vector spaces

For a finite group `G`, the 2-vector spaces graded by `G` are identified with the forgetful
functor from its representations in one way for each element `h`, the square being the action of
`h` on representations.  A central element acts on the central functor from representations, and
this is a compatible monoidal equivalence between the identifications that it shifts.

## Main definitions

* `HigherFusion.GradedString.vertex L h`: the identification with the action of `h`.
* `HigherFusion.GradedString.shift L z hz h`: the equivalence given by a central element `z`.
-/

open CategoryTheory Bicategory ShortProofs ShortProofs.GradedPaths

noncomputable section

namespace HigherFusion.GradedString

variable (L : Type) {G : Type} [Group G] [Field L]

/-- A central element acts on representations compatibly with passing an object. -/
theorem halfBraiding_comp_map {z : G} (hz : ∀ g, z * g = g * z) (e : Action (UnitEnd L G) G)
    (x : (gray L G).hom 0 0) :
    ((repCentral L G).halfBraiding e x).hom ≫ ((gray L G).actLeft x).map (e.ρ z) =
      ((gray L G).actRight x).map (e.ρ z) ≫ ((repCentral L G).halfBraiding e x).hom := by
  refine (degreePass_comp_map (repValue e) (e.ρ z) _).trans
    (Eq.trans (congrArg (degreePass · _) (funext fun g => ?_))
      (map_comp_degreePass (e.ρ z) (repValue e) _).symm)
  have h : ∀ a b : G, e.ρ (a * b) = e.ρ b ≫ e.ρ a := fun a b => map_mul e.ρ a b
  exact (h _ _).symm.trans ((congrArg e.ρ (hz _)).trans (h _ _))

/-- The action of a central element of `G`, as an automorphism of the central functor. -/
def centralHom (z : G) (hz : ∀ g, z * g = g * z) : graded L G ⟶ graded L G where
  functor := 𝟙 _
  compat :=
    { iso := fun _ => Functor.rightUnitor _ ≪≫ actIso L z
      isMonoidal := fun i =>
        @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (CentralCat.id_isMonoidal (graded L G) i) (isMonoidal_actIso L z)
      halfBraiding := fun e {i j} x => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        change ((repCentral L G).halfBraiding e x).hom ≫ eqToHom _ ≫
            ((gray L G).actLeft x).map (𝟙 _ ≫ e.ρ z) =
          eqToHom _ ≫ ((gray L G).actRight x).map (𝟙 _ ≫ e.ρ z) ≫
            ((repCentral L G).halfBraiding e x).hom
        simp only [Category.id_comp]
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
          ((halfBraiding_comp_map L hz e x).trans (Category.id_comp _).symm) }

variable [IsAlgClosed L] [Finite G]

/-- 2-vector spaces graded by a finite group are a multifusion 2-category. -/
theorem isMultifusion_gray (L G : Type) [Field L] [IsAlgClosed L] [Group G] [Finite G] :
    (gray L G).IsMultifusion where
  isFiniteSemisimpleTwoCategory := GradedPaths.isFiniteSemisimpleTwoCategory L G
  hasDuals := GradedPaths.hasDuals L G

/-- 2-vector spaces graded by `G`, identified with the forgetful functor of its representations,
through the action of `h`. -/
def identification (h : G) : Identification.{0, 0} (forget L G) (graded L G) where
  isMultifusion := isMultifusion_gray L G
  isEquivalence_lift := isEquivalence_lift_repCentral
  centre := 𝟭 _
  centreBraided := (inferInstance : (𝟭 (UnitEnd L G)).Braided)
  centre_linear := ⟨inferInstanceAs (𝟭 (UnitEnd L G)).Additive,
    inferInstanceAs ((𝟭 (UnitEnd L G)).Linear L),
    inferInstanceAs (𝟭 (UnitEnd L G)).Full,
    inferInstanceAs (𝟭 (UnitEnd L G)).Faithful⟩
  essImage_centre := by
    ext z
    exact ⟨fun _ y _ => braiding_comp_braiding z y, fun _ => ⟨z, ⟨Iso.refl z⟩⟩⟩
  square := actIso L h ≪≫ (Functor.rightUnitor (forget L G)).symm
  square_isMonoidal := (inferInstance :
    NatTrans.IsMonoidal ((actIso L h).hom ≫ (Functor.rightUnitor (forget L G)).inv))

theorem square_app (h : G) (e : Action (UnitEnd L G) G) :
    (identification L h).square.hom.app e = e.ρ h :=
  Category.comp_id _

/-- 2-vector spaces graded by `G`, identified through the action of `h`. -/
abbrev vertex (h : G) : IdentifiedMultifusion.{0, 0} (k := L) (forget L G) :=
  .mk (graded L G) (identification L h)

/-- Identifications that differ by a central element are equivalent, by the identity. -/
def shift (z : G) (hz : ∀ g, z * g = g * z) (h : G) :
    StrictIdentified.Hom (vertex L (h * z)) (vertex L h) where
  toHom := centralHom L z hz
  isEquivalence := LinearTwoFun.isEquivalence_id _
  centreIso := Functor.rightUnitor (𝟭 (UnitEnd L G))
  isMonoidal := (StrictIdentified.Hom.id (vertex L h)).isMonoidal
  square e := by
    refine (Category.comp_id _).trans ((square_app L (h * z) e).trans ?_)
    refine (map_mul e.ρ h z).trans (congrArg₂ (· ≫ ·) ?_ (square_app L h e).symm)
    exact (Category.id_comp _).symm

end HigherFusion.GradedString
