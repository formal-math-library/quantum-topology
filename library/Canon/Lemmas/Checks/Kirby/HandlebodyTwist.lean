/-
The curls of bundles of strands are a twist of the braided category of 4-dimensional 2-handlebodies.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.FurtherNotions.KirbyValue.RibbonStructure

/-!
# The twist of the category of 2-handlebodies

A Kirby tangle slides through the curl of the band of its strands.  Closed off by identity diagrams
these curls are a twist of the braided category of 2-handlebodies.  The ribbon morphism of the
object `1`, which curls one strand of the pair, is another morphism.

## Main results

* `Checks.HandlebodyTwist.isTwist_twist`: the positive curls of bands are a twist.
* `Checks.HandlebodyTwist.twist_one`: the twist of the object `1` is the curl of both strands of its
  pair as one band.
* `Checks.HandlebodyTwist.unitHandle_comp_twist`: the twist fixes the unit.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Checks.HandlebodyTwist

open Kirby Kirby.HandlebodyCat

open KirbyDiagram KirbyTangleCat

/-- The curl of a bundle passes every Kirby tangle. -/
theorem comp_bundleTwist (b : Bool) {A B : KirbyTangleCat} (f : A ⟶ B) :
    f ≫ bundleTwist b B = bundleTwist b A ≫ f := by
  cases b
  · exact FurtherNotions.KirbyValue.twist.inv.naturality f
  · exact FurtherNotions.KirbyValue.twist.hom.naturality f

/-- The curl of the strands of `s + t` pairs is the full twist of the two bundles followed by
their curls. -/
theorem bundleTwist_pairs (s t : ℕ) :
    bundleTwist true ⟨2 * (s + t)⟩ = braidClass s t ≫ braidClass t s ≫
      pairsTensor (bundleTwist true ⟨2 * s⟩) (bundleTwist true ⟨2 * t⟩) := by
  have h : ∀ {P Q : KirbyTangleCat} (h : P = Q),
      bundleTwist true P = eqToHom h ≫ bundleTwist true Q ≫ eqToHom h.symm := by
    intro P Q h
    subst h
    simp
  have e := FurtherNotions.KirbyValue.bundleTwist_tensor_true (KirbyTangleCat.mk (2 * s)) ⟨2 * t⟩
  rw [h (tensorObj_pairs s t), e]
  simp [braidClass, pairsTensor]

/-- The curl of the band of all strands, closed off by identity diagrams. -/
def bandTwist (b : Bool) (X : HandlebodyCat) : X ⟶ X :=
  ofDiagram (g := X.genus) (h := X.genus) (bundleKink b (2 * X.genus))

/-- One identity diagram is enough to close off the curl of a band. -/
theorem tangle_bandTwist (b : Bool) (X : HandlebodyCat) :
    tangle (bandTwist b X) = idClass X.genus ≫ bundleTwist b ⟨2 * X.genus⟩ := by
  change idClass X.genus ≫ bundleTwist b ⟨2 * X.genus⟩ ≫ idClass X.genus = _
  rw [← comp_bundleTwist, ← Category.assoc, idClass_comp_idClass]

/-- The braiding is the crossing of the bundles, closed off by the identity diagram. -/
theorem tangle_braiding (X Y : HandlebodyCat) :
    tangle (β_ X Y).hom = idClass (X.genus + Y.genus) ≫ braidClass X.genus Y.genus :=
  rfl

/-- The two curls of a band cancel. -/
theorem bandTwist_comp (b : Bool) (X : HandlebodyCat) :
    bandTwist b X ≫ bandTwist (!b) X = 𝟙 X := by
  apply hom_ext
  rw [tangle_comp, tangle_bandTwist, tangle_bandTwist, Category.assoc, ← Category.assoc
    (bundleTwist b _), ← comp_bundleTwist, Category.assoc, bundleTwist_comp, Category.comp_id,
    idClass_comp_idClass, tangle_id]

/-- The positive curls of the bands of strands. -/
def twist : 𝟭 HandlebodyCat ≅ 𝟭 HandlebodyCat :=
  NatIso.ofComponents
    (fun X => ⟨bandTwist true X, bandTwist false X, bandTwist_comp true X, bandTwist_comp false X⟩)
    fun {X Y} f => by
      have h := comp_bundleTwist true (tangle f)
      apply hom_ext
      change tangle f ≫ tangle (bandTwist true Y) = tangle (bandTwist true X) ≫ tangle f
      rw [tangle_bandTwist, tangle_bandTwist, ← Category.assoc, tangle_comp_idClass, h,
        Category.assoc, ← h, ← Category.assoc (idClass _), idClass_comp_tangle, h]

/-- The positive curls of bands are a twist of the braided category of 2-handlebodies. -/
theorem isTwist_twist : TensorCat.IsTwist twist := by
  intro X Y
  apply hom_ext
  let h := fun s t => (idClass_comp_braidClass s t).symm
  change tangle (bandTwist true (X ⊗ Y)) = tangle (β_ X Y).hom ≫ tangle (β_ Y X).hom ≫
    pairsTensor (tangle (bandTwist true X)) (tangle (bandTwist true Y))
  rw [tangle_bandTwist, tangle_braiding, tangle_braiding, tangle_bandTwist, tangle_bandTwist,
    ← pairsTensor_comp, pairsTensor_idClass]
  change idClass (X.genus + Y.genus) ≫ bundleTwist true ⟨2 * (X.genus + Y.genus)⟩ = _
  rw [bundleTwist_pairs]
  simp only [Category.assoc]
  rw [reassoc_of% (h Y.genus X.genus), reassoc_of% (idClass_comp_idClass (Y.genus + X.genus)),
    reassoc_of% (h X.genus Y.genus), reassoc_of% (idClass_comp_idClass (X.genus + Y.genus))]

/-- The twist of the object `1` curls both strands of its pair as one band. -/
theorem twist_one : twist.hom.app one = ofDiagram (g := 1) (h := 1) (bundleKink true 2) :=
  rfl

/-- The twist fixes the unit. -/
theorem unitHandle_comp_twist : unitHandle ≫ twist.hom.app one = unitHandle := by
  have h := twist.hom.naturality unitHandle
  have e := isTwist_twist.app_unit
  change unitHandle ≫ twist.hom.app one = twist.hom.app (𝟙_ HandlebodyCat) ≫ unitHandle at h
  rw [h, e]
  exact Category.id_comp unitHandle

end Checks.HandlebodyTwist
