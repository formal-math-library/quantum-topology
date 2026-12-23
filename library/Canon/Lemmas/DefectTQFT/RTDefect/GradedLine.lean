/-
A line whose twist has order three.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLines
import Canon.Lemmas.FurtherTheory.RTDefect.GradedWall
import Canon.Lemmas.FurtherNotions.RTDefect.InclusionTwist
import Canon.Lemmas.FurtherNotions.RTDefect.LineMultimodule

/-!
# A line with a twist

The sum of the lines graded by `ℤ/3` labels a line with a transparent wall as its frame.  Neither
its twist nor the square of this twist is trivial.

* `DefectTQFT.RTDefect.gradedLine`: this line.
* `DefectTQFT.RTDefect.twist_strand_gradedLine_ne`: its twist.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect
open DefectTQFT.RTDefect.GradedAlgebra

noncomputable section

universe v

attribute [local instance] homDecEq

namespace DefectTQFT.RTDefect

/-- The product of the only region. -/
abbrev gradedRegion := regionProduct (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
  (θ := fun _ => gradedTwist) gradedRegions (loopRegions fun _ : Fin 2 => PUnit.unit)

/-- The sum of the graded lines in it. -/
abbrev gradedSum : gradedRegion.carrier :=
  (regionFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
    gradedRegions _ (mem_loopRegions _ 0)).obj all

/-- The square of its twist is not trivial. -/
theorem twist_gradedSum_ne :
    gradedRegion.twist.hom.app gradedSum ≫ gradedRegion.twist.hom.app gradedSum ≠ 𝟙 _ := by
  intro h
  let E {n : ℕ} (f : Fin n → PUnit.{2}) := gradedRegions f
  let S : Finset PUnit.{2} := loopRegions fun _ : Fin 2 => PUnit.unit
  have hr : PUnit.unit ∈ S := mem_loopRegions (fun _ : Fin 2 => PUnit.unit) 0
  let F := regionFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) E S hr
  have ht : gradedRegion.twist.hom.app gradedSum = F.map (gradedTwist.hom.app all) :=
    twist_factorFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
      (θ := fun _ => gradedTwist) E S.toList.get _ _ all
  have hb := bijective_regionFunctor_map (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) (E := E)
    (Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun _ _ => rfl⟩) hr all all
  have h : F.map (gradedTwist.hom.app all ≫ gradedTwist.hom.app all) = F.map (𝟙 all) :=
    (F.map_comp _ _).trans (((congrArg₂ (· ≫ ·) ht ht).symm.trans h).trans (F.map_id all).symm)
  exact absurd (hb.1 h) (by decide)

/-- The line of this sum with one transparent wall. -/
def gradedLine : LineLabel (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
    (fun _ _ => gradedProduct) gradedRegions :=
  unitLine _ _ PUnit.unit 1 (isRibbon_regionProduct (k := ZMod 7)
    (gradedRegions (loopRegions fun _ : Fin 2 => PUnit.unit).toList.get)
      fun _ => VecG.isRibbon_twist _) (gradedRegion.twist.app gradedSum) (pow_one _)

section General

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The rotation of a line by all of its walls is the twist of its strand. -/
theorem mapIso_rotation_size {I : Finset ι} (x : LineLabel P E) (hI : loopRegions x.region ⊆ I)
    (h : ∀ i, ((fun i => (x.wall i, x.sign i)) ((finRotate x.size ^ x.size) i)) =
      (x.wall i, x.sign i)) :
    (FurtherNotions.RTDefect.regionInclusion E hI).mapIso (x.multimodule.rotation x.size le_rfl h) =
      (regionProduct E I).twist.app (StrandLabel.obj (.inl ⟨x, hI⟩)) :=
  (congrArg (FurtherNotions.RTDefect.regionInclusion E hI).mapIso
    (x.multimodule.rotation_full le_rfl h)).trans
      (CategoryTheory.Iso.ext (FurtherNotions.RTDefect.regionInclusion_map_twist E hI _))

/-- If the square of the twist of an object is not trivial, neither is that of its strands, and one
full turn changes them, too. -/
theorem twist_strand_ne {S : Finset ι} {M : (regionProduct E S).carrier}
    (h : (regionProduct E S).twist.hom.app M ≫ (regionProduct E S).twist.hom.app M ≠ 𝟙 _) :
    let t := (regionProduct E S).twist.hom.app
      ((FurtherNotions.RTDefect.regionInclusion E (subset_refl S)).obj M)
    t ≠ 𝟙 _ ∧ t ≫ t ≠ 𝟙 _ := by
  let F := FurtherNotions.RTDefect.regionInclusion E (subset_refl S)
  intro t
  have ht : F.map _ = t := FurtherNotions.RTDefect.regionInclusion_map_twist E subset_rfl M
  have h₂ : t ≫ t ≠ 𝟙 _ := fun h' => h (F.map_injective ((F.map_comp _ _).trans
    ((congrArg (fun t => t ≫ t) ht).trans (h'.trans (F.map_id _).symm))))
  exact ⟨fun h' => h₂ ((congrArg (fun t => t ≫ t) h').trans (Category.id_comp _)), h₂⟩

end General

/-- Neither the twist of the strand of this line nor its square is trivial. -/
theorem twist_strand_gradedLine_ne :
    let t := gradedRegion.twist.hom.app (StrandLabel.obj (C := fun _ : PUnit.{2} => Graded)
      (.inl ⟨gradedLine, subset_rfl⟩))
    t ≠ 𝟙 _ ∧ t ≫ t ≠ 𝟙 _ :=
  twist_strand_ne (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
    (E := gradedRegions) twist_gradedSum_ne

end DefectTQFT.RTDefect

end
