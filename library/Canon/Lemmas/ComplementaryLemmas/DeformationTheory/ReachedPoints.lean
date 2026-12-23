import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.CospanLoops
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.FullInclusionEdges
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.FurtherNotions.AffineLine.Line

/-!
# The points that are reached from a point over the initial algebra

The points of a prestack that are reached from a point over the initial algebra form a prestack
whose space over every algebra is connected.

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.reached Y o`: the points that are reached from `o`.
* `ComplementaryLemmas.DeformationTheory.connected_reached`
* `ComplementaryLemmas.DeformationTheory.lineZero`: zero in the affine line over `ℚ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat Limits DerivedGeometry
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {S X : SSet.{u}} {i : S ⟶ X}

/-- A full inclusion preserves and reflects loops. -/
theorem subsingleton_loops_iff_of_isFullInclusion [Quasicategory S] [Quasicategory X]
    (hi : IsFullInclusion i) (x : S _⦋0⦌) :
    Subsingleton (HigherCat.hoVertex (i.app _ x) ⟶ HigherCat.hoVertex (i.app _ x)) ↔
      Subsingleton (HigherCat.hoVertex x ⟶ HigherCat.hoVertex x) := by
  refine ⟨fun h => ⟨fun α β => ?_⟩, fun h => ⟨fun α β => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := S) α
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq (E := S) β
    exact hi.homMk_eq_of_map (h.elim _ _)
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := X) α
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq (E := X) β
    obtain ⟨e, rfl⟩ := hi.exists_edge_map_eq e
    obtain ⟨f, rfl⟩ := hi.exists_edge_map_eq f
    exact (HigherCat.hoMap_edgeHom i e).symm.trans
      ((congrArg _ (h.elim _ _)).trans (HigherCat.hoMap_edgeHom i f))

/-- The map of fibres of a full inclusion over the base is a full inclusion. -/
theorem isFullInclusion_overFibreMap {B : SSet.{u}} {V W : Over B} {f : V ⟶ W}
    (hf : IsFullInclusion f.left) (b : B _⦋0⦌) : IsFullInclusion (overFibreMap f b) := by
  have := hf.mono
  refine ⟨⟨fun g h e => pullback.hom_ext ((cancel_mono f.left).1 ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩, fun {T} g hg => ?_⟩
  · have h' := congrArg (· ≫ pullback.fst _ _) e
    rwa [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc,
      ← Category.assoc] at h'
  · obtain ⟨l, hl⟩ := hf.exists_lift (g ≫ pullback.fst _ _) fun t => by
      obtain ⟨s, hs⟩ := hg t
      refine ⟨(pullback.fst _ _ : pullback V.hom _ ⟶ _).app _ s, ?_⟩
      rw [NatTrans.comp_app_apply, ← hs, fst_app_overFibreMap]
    refine ⟨pullback.lift l (stdSimplex.isTerminalObj₀.from _) ?_, pullback.hom_ext ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    · rw [← Over.w f, reassoc_of% hl, pullback.condition, comp_const, comp_const, comp_const]
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hl]

end

section

variable {k : Type u} [CommRing k] (Y : Prestack k) (o : Y.points _⦋0⦌)

/-- The points of `Y` that are reached from `o` form a prestack. -/
def reached : Prestack k :=
  Prestack.subprestack Y (P := {v | Nonempty (Edge o v)}) fun _ _ e ⟨f⟩ =>
    have := animatedAlgebras.quasicategory k
    have := Y.property.innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    ⟨(TwoCells.exists_homMk_eq (HigherCat.edgeHom f ≫ HigherCat.edgeHom e)).choose⟩

/-- The inclusion of the points that are reached from `o`. -/
def reachedMap : reached Y o ⟶ Y :=
  Prestack.subprestackMap Y _

/-- It is a full inclusion. -/
theorem isFullInclusion_reachedMap : IsFullInclusion (reachedMap Y o).hom.left :=
  isFullInclusion_infinityCat_fullSubcomplex _

variable {Y o}

/-- If `o` lies over an initial algebra, the points that are reached from it form a connected space
over every algebra. -/
theorem connected_reached (ho : IsStronglyInitial (Y.proj.app _ o))
    (a : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((pullback (reached Y o).proj (SSet.const (X := Δ[0]) a)) _⦋0⦌) ∧
      Subsingleton (π₀ (pullback (reached Y o).proj (SSet.const (X := Δ[0]) a))) := by
  have := animatedAlgebras.quasicategory k
  let o' : (reached Y o).points _⦋0⦌ := ⟨o, (vertex_mem_fullSubcomplex_iff _).2 ⟨Edge.id o⟩⟩
  have ho' : IsStronglyInitial ((reached Y o).proj.app _ o') := ho
  obtain ⟨U⟩ := nonempty_unique_hom_of_isStronglyInitial (y := a) ho'
  obtain ⟨z₀, hz₀⟩ := exists_fibre_point (W := (reached Y o).obj) o' rfl
  have key : ∀ z : (pullback (reached Y o).proj (SSet.const (X := Δ[0]) a)) _⦋0⦌,
      Transports (W := (reached Y o).obj) U.default z₀ z := fun z => by
    let v : (reached Y o).points _⦋0⦌ := (pullback.fst _ _ : _ ⟶ (reached Y o).points).app _ z
    obtain ⟨e⟩ : Nonempty (Edge o v.1) := (vertex_mem_fullSubcomplex_iff _).1 v.2
    obtain ⟨f, -⟩ := (isFullInclusion_reachedMap Y o).exists_edge_map_eq (x := o') (y := v) e
    have h := Transports.of_edge (W := (reached Y o).obj) (x := z₀) (y := z)
      ((f.map (reached Y o).proj).ofEq rfl (hom_app_fst z)) (f.ofEq hz₀.symm rfl) rfl
    rwa [U.uniq (edgeClass _)] at h
  refine ⟨⟨(Transports.exists_right (reached Y o).property U.default z₀).choose⟩, ⟨fun c d => ?_⟩⟩
  obtain ⟨z, rfl⟩ := π₀.mk_surjective c
  obtain ⟨z', rfl⟩ := π₀.mk_surjective d
  exact (key z).π₀_mk_eq (reached Y o).property (key z')

end

/-- Zero, as a point of the affine line over `ℚ`. -/
abbrev lineZero : (FurtherNotions.affineLine ℚ).points _⦋0⦌ :=
  FurtherNotions.linePoint (K := CommAlgCat.of ℚ ℚ) 0

end ComplementaryLemmas.DeformationTheory

end
