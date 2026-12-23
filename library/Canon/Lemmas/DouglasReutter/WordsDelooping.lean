import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided
import Canon.Lemmas.Bicategory.GradedWords.Twist
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear

/-!
# The twist of the 1-endomorphisms of the 2-category of words

The 1-endomorphisms of the object of the 2-category of words of graded finite sets are the
words; the twists of the words for a bicharacter `c` are a natural automorphism of the identity
functor of their category.  When the value of `c` at some `(g, g)` is not the inverse of one
of its diagonal values, no linear equivalence from this category to its monoidal opposite
takes the inverses of the twists to the right-over twists of the pivotal structure.

## Main definitions and results

* `DouglasReutter.twistIso c`: the twist, as a natural isomorphism.
* `DouglasReutter.not_exists_functor_twist_inv`: the inverse of the twist is no twist.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal GradedWords MonoidalOpposite

universe v u

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

/-- The twist of the category of the 1-endomorphisms of the object of the 2-category of words:
the natural automorphism of the identity functor with the diagonal matrices of the values
`c (deg x) (deg x)`. -/
def twistIso :
    𝟭 (EndMonoidal (semistrict c).tensorUnit) ≅ 𝟭 (EndMonoidal (semistrict c).tensorUnit) :=
  NatIso.ofComponents (fun X => twist c X) fun α => twist_hom_naturality c α

/-- The components of the twist. -/
theorem twistIso_hom_app (X : EndMonoidal (semistrict c).tensorUnit) :
    (twistIso c).hom.app X = (twist c X).hom :=
  rfl

/-- The components of the inverse of the twist. -/
theorem twistIso_inv_app (X : EndMonoidal (semistrict c).tensorUnit) :
    (twistIso c).inv.app X = (twist c X).inv :=
  rfl

/-- If no inverse `(c g' g')⁻¹` of a diagonal value of the bicharacter is its value `c g g`,
then no linear equivalence from the category of words to its monoidal opposite takes the
inverse of the twist of every word to the right-over twist of its image. -/
theorem not_exists_functor_twist_inv {g : G} (hg : ∀ g' : G, (c g' g')⁻¹ ≠ c g g) :
    ¬∃ F : EndMonoidal (semistrict c).tensorUnit ⥤ (EndMonoidal (semistrict c).tensorUnit)ᴹᵒᵖ,
      F.IsEquivalence ∧
      (∀ {X Y : EndMonoidal (semistrict c).tensorUnit} (r : k) (α : X ⟶ Y),
        ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop) ∧
      ∀ X : EndMonoidal (semistrict c).tensorUnit,
        ∃ τ : leftMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
              (pivotal c).dualObj_dualObj (F.obj X).unmop ⟶
            rightMate (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
              (F.obj X).unmop,
          IsRightOverTwist (semistrict c) (pivotal c).dualObj (pivotal c).coev (pivotal c).ev
              (pivotal c).dualObj_dualObj (planarMonoidal c) (pivotal c).cuspC (pivotal c).cuspD
              (F.obj X).unmop τ ∧
            HEq τ (F.map (twist c X).inv).unmop := by
  rintro ⟨F, hF, hlin, hτ⟩
  have hE : F.EssSurj := hF.essSurj
  have hFa : F.Faithful := hF.faithful
  let L : EndMonoidal (semistrict c).tensorUnit := (line g : Word G k)
  let X := F.objPreimage (mop L)
  let e : (F.obj X).unmop ≅ (line g : Word G k) := (F.objObjPreimageIso (mop L)).unmop
  obtain ⟨x, hx, -⟩ := exists_mem_Ix_of_iso_line e
  obtain ⟨τ, hτ₁, hτ₂⟩ := hτ X
  -- the right-over twist of the image is a multiple of the identity
  have h1 : Hom.toFun (F.map (twist c X).inv).unmop =
      Hom.toFun (twist c ((F.obj X).unmop : Word G k)).hom := by
    rw [← toFun_eq_twist_of_isRightOverTwist c _ hτ₁]
    exact (toFun_eq_of_heq (hom_eq_of_letters_eq (letters_leftMate_fold c _))
      (hom_eq_of_letters_eq (letters_rightMate_fold c _)) τ _ hτ₂).symm
  have h2 : (F.map (twist c X).inv).unmop = (F.map (c g g • 𝟙 X)).unmop := by
    rw [hlin, F.map_id]
    refine (hom_ext h1).trans ?_
    rw [twist_hom_eq_smul c _ fun y hy => deg_eq_of_iso_line e hy]
    rfl
  have h3 : (twist c X).inv = c g g • 𝟙 X := F.map_injective (Quiver.Hom.unmop_inj h2)
  -- the word has a multi-index
  have h4 : (Ix (Word.letters X)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h5 : (𝟙 X : X ⟶ X) = (0 : k) • 𝟙 X := by
      rw [zero_smul]
      exact id_eq_zero_of_Ix_eq_empty _ h0
    have h6 : (F.map (𝟙 X)).unmop = (0 : k) • (F.map (𝟙 X)).unmop := by
      rw [← hlin, ← h5]
    rw [zero_smul, F.map_id] at h6
    have h7 := congrFun (congrFun (congrArg Hom.toFun h6) x) x
    exact one_ne_zero (α := k) ((if_pos ⟨rfl, hx⟩).symm.trans h7)
  obtain ⟨y, hy⟩ := h4
  have h8 := congrFun (congrFun (congrArg Hom.toFun h3) y) y
  rw [twist_inv_toFun_self c _ hy, smul_toFun, id_toFun, if_pos ⟨rfl, hy⟩, mul_one] at h8
  exact hg _ h8

end DouglasReutter
