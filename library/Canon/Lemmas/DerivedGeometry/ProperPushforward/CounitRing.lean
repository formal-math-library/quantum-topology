import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass

/-!
# Rings of the counit of a pushforward

The counit of a pushforward of sheaves, read off at an arrow of dg points, is semilinear over a map
of homology rings. If the arrow is onto on homology in degree zero, so is this map of rings, in
every degree.

## Main result

* `DerivedGeometry.Prestack.surjective_counitHomologyIn_ring`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open SemifreePair in
/-- The map of algebras on homology is onto when it is so in degree zero: it does not depend on the
degree. -/
theorem surjective_singleHomologyIn_map_ring_iff (n : ℤ)
    {x y : ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory} (f : x ⟶ y) :
    Function.Surjective ((singleHomologyIn k n).map f).ring.hom ↔
      Function.Surjective ((singleHomologyIn k 0).map f).ring.hom := by
  let W : MorphismProperty ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory :=
    fun _ _ f => ((singleHomologyIn k n).map f).ring = ((singleHomologyIn k 0).map f).ring
  have : W.IsMultiplicative :=
    { id_mem x := (congrArg RingModule.Hom.ring ((singleHomologyIn k n).map_id x)).trans
        (congrArg RingModule.Hom.ring ((singleHomologyIn k 0).map_id x)).symm
      comp_mem f g hf hg :=
        (congrArg RingModule.Hom.ring ((singleHomologyIn k n).map_comp f g)).trans
          ((congrArg₂ (· ≫ ·) hf hg).trans
            (congrArg RingModule.Hom.ring ((singleHomologyIn k 0).map_comp f g)).symm) }
  have hW : W = ⊤ := HomotopyCategory.morphismProperty_eq_top fun e => rfl
  have h : ((singleHomologyIn k n).map f).ring = ((singleHomologyIn k 0).map f).ring :=
    hW.symm.le f trivial
  exact iff_of_eq (congrArg (fun g => Function.Surjective (CommAlgCat.Hom.hom g)) h)

namespace Prestack

/-- The map of rings on homology of sheaves is onto when it is so in degree zero. -/
theorem surjective_sheafHomologyIn_map_ring_iff (n : ℤ) {Y : Prestack k} {x y} (f : x ⟶ y) :
    Function.Surjective ((sheafHomologyIn n Y).map f).ring.hom ↔
      Function.Surjective ((sheafHomologyIn 0 Y).map f).ring.hom :=
  surjective_singleHomologyIn_map_ring_iff n _

/-- Along an arrow onto on homology rings the transformation is so in every degree. -/
theorem surjective_counitHomologyIn_ring {W Z : Prestack k} (π : W ⟶ Z)
    {G : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
    (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⟶ 𝟭 _) (n : ℤ)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge z ((dgPointsMap π).app _ x))
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory)
    (h : Function.Surjective ((sheafHomologyIn 0 Z).map (Prod.mkHom
      (HomotopyCategory.homMk c.toTruncated) (𝟙 (G.obj M)))).ring.hom) :
    Function.Surjective ((counitHomologyIn π G ε n
      (HomotopyCategory.homMk c.toTruncated)).app M).ring.hom := by
  let px := HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints W : SSet.{u + 1})) x
  have h₁ : Function.Surjective ((sheafHomologyIn n Z).map (Prod.mkHom
      (HomotopyCategory.homMk c.toTruncated) (𝟙 (G.obj M)))).ring.hom :=
    (surjective_sheafHomologyIn_map_ring_iff n _).2 h
  have h₂ {A B : RingModule k} (e : A = B) : Function.Surjective (eqToHom e).ring.hom := by
    subst e
    exact Function.surjective_id
  have h₃ : Function.Surjective ((sheafHomologyIn n W).map
      (Prod.mkHom (𝟙 px) (ε.app M))).ring.hom := by
    refine (surjective_sheafHomologyIn_map_ring_iff n _).2 ?_
    have hf := (eqToHom_comp_iff _ _ _).1
      (homologyAt_map_ring (algebra_eq_pointAlgebra W x) (ε.app M))
    rw [eqToHom_trans] at hf
    have : IsIso ((homologyAt W x).map (ε.app M)).ring :=
      (congrArg (fun φ => IsIso φ) hf).mpr inferInstance
    exact (ConcreteCategory.bijective_of_isIso ((homologyAt W x).map (ε.app M)).ring).2
  exact h₃.comp ((h₂ (Functor.congr_obj (prod_sheafHomology_pullback π n) (px, G.obj M))).comp h₁)

end Prestack

end DerivedGeometry
