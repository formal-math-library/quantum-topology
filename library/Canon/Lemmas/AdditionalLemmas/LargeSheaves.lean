import Canon.Lemmas.DerivedGeometry.LinearSheaves.Nonzero
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnionSheaves

/-!
# Sheaves on very many points

A sheaf on a disjoint union of points is a family of complexes, and so are its maps.  If there are
more points than a universe has sets, then there are more maps than that, and the sheaves do not
form a presentable infinity-category.

## Main results

* `AdditionalLemmas.LargeSheaves.not_isPresentable_qcoh`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack FurtherNotions
open InfinityCat.SegalFibration (mapHo)

namespace AdditionalLemmas.LargeSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k]

/-- Over a nonzero ring some sheaf on the point has a map to itself that is not the identity. -/
theorem exists_hom_ne_id : ∃ (F : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) (f : hoObj F ⟶ hoObj F),
    f ≠ 𝟙 _ := by
  by_contra! h
  have hst := LinearSheaves.isStableCategory_qcoh (point k)
  obtain ⟨z, hz⟩ := hst.exists_zero
  have := hst.quasicategory
  replace hz : IsZero (hoObj z) := isZero_hoObj hz
  have i (F : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) : hoObj F ≅ hoObj z :=
    ⟨hz.from_ _, hz.to_ _, h F _, hz.eq_of_src _ _⟩
  let j := i (freeSheaf (point k) 1) ≪≫ (i (freeSheaf (point k) 0)).symm
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq j.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ j.isIso_hom)
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  refine not_homologyVanishes_freeSheaf (point k) 0 y (fun e he h => ?_)
    (homologyVanishes_of_invertibleEdge (point k) e
      (CoreKan.isInvertibleEdge_of_invStruct I) y
      (homologyVanishes_freeSheaf_of_lt (point k) 1 y Int.zero_lt_one))
  obtain rfl := eq_zero_of_mem_groundDeg k one_ne_zero he
  exact zero_ne_one (α := k) ((map_zero _).symm.trans h)

/-- **The sheaves on a large disjoint union of points** over a nonzero ring are not presentable. -/
theorem not_isPresentable_qcoh {ι : Type (u + 1)} (hι : ¬ Small.{u} ι)
    [Quasicategory (QCoh (disjointUnion fun _ : ι => point k) : SSet.{u + 1})] :
    ¬ InfinityCat.IsPresentable.{u}
      (QCoh (disjointUnion fun _ : ι => point k) : SSet.{u + 1}) := by
  classical
  intro hP
  obtain ⟨F, f, hf⟩ := exists_hom_ne_id (k := k)
  let U (_ : ι) : Prestack k := point k
  obtain ⟨x, hx⟩ := exists_restrict_eq (U := U) fun _ => F
  let e (i) : (mapHo (underlyingPullback (unionInclusion U i))).obj (hoObj x) ≅ hoObj F :=
    eqToIso (congrArg hoObj (hx i))
  choose a ha using fun i => exists_hom_restrict (U := U) (x := x) (y := x) fun j =>
    if i = j then (e j).hom ≫ f ≫ (e j).inv else 𝟙 _
  have : Small.{u} (hoObj x ⟶ hoObj x) :=
    (hasSmallFillers_of_locallySmall hP.2.1).small_hom x x
  refine hι (small_of_injective (f := a) fun i j hij => ?_)
  by_contra hne
  have h := (ha i i).symm.trans ((congrArg _ hij).trans (ha j i))
  rw [if_pos rfl, if_neg (Ne.symm hne)] at h
  exact hf ((cancel_mono (e i).inv).1 (((Iso.eq_inv_comp (e i)).2 h).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)))

end AdditionalLemmas.LargeSheaves
