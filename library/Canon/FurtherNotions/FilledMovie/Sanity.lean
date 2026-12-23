/-
Tests for the chain maps of movies inside larger diagrams.
-/
import Canon.BarNatan.TangleIsotopy.Sanity
import Canon.BarNatan.TangleMovieMap.Sanity
import Canon.FurtherNotions.FilledMovie

/-!
# Tests for the chain maps of movies inside larger diagrams

* The chain map `D(Ψ, I, …, I)` is that of the movie, placed into the larger diagram.
* The movie without steps has the identity, a movie played after another has the composite, and the
  chain map is homogeneous of the degree of the cobordism.
* A sphere in the free hole has the chain map `0`, and a torus has twice the identity.
-/

namespace BarNatan.FilledMovieSanity

open CategoryTheory
open MovieSanity (island islandEmpty noPieces sphere torus)

variable {s s' : List Bool} (E : TangleContext s s')
  (so : ∀ Z : OrientedTangleDiagram s', LinearOrder (Fin Z.numCrossings → Bool))

/-- If a movie of the composite diagrams has the entries that `E` induces, then it has this chain
map. -/
theorem map_eq_fillMap {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {M : TangleMovie (E.fill X) (E.fill Y)} (h : M.entry = E.fillEntry m.entry) :
    M.map so = E.fillMap so m := by
  rw [TangleMovie.map, TangleContext.fillMap]
  congr 1

/-- **The movie in the larger diagram.**  Every movie can be placed into the free hole of `E`, and
there it has the chain map `D(Ψ, I, …, I)`. -/
theorem exists_isPlaced_fillMap {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    ∃ M, E.IsPlaced m M ∧ M.map so = E.fillMap so m :=
  (E.exists_isPlaced m).imp fun _ h => ⟨h.1, map_eq_fillMap E so h.2⟩

/-- **If nothing happens in the free hole, then nothing happens outside**: `D(I, I, …, I) = I`. -/
theorem fillMap_nil (X : OrientedTangleDiagram s) : E.fillMap so (TangleMovie.nil X) = 𝟙 _ :=
  (map_eq_fillMap E so (TangleIsotopySanity.fillEntry_id E X).symm).symm.trans
    (TangleMovieMapSanity.map_nil so (E.fill X))

attribute [local instance] tangleMovieQuiver in
/-- The entries of a movie played after another are the products of their entries. -/
theorem entry_comp {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (m' : TangleMovie Y Z)
    (a : X.State) (c : Z.State) :
    TangleMovie.entry (m.comp m') a c = ∑ b, m.entry a b ≫ m'.entry b c := by
  induction m' with
  | nil => exact (sum_comp_cubeDelta _ (Finset.mem_univ c) fun b => m.entry a b).symm
  | cons m' σ ih =>
    refine (Finset.sum_congr rfl fun b _ => congrArg (· ≫ σ.entry b c) (ih b)).trans ?_
    simp only [Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)
    exact (Preadditive.comp_sum _ _ _).symm

attribute [local instance] tangleMovieQuiver in
/-- **One after the other**: `D(Ψ, I, …, I)`, followed by `D(Ψ', I, …, I)`, is `D(ΨΨ', I, …, I)`. -/
theorem fillMap_comp {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y)
    (m' : TangleMovie Y Z) :
    E.fillMap so (m.comp m' : TangleMovie X Z) = E.fillMap so m ≫ E.fillMap so m' := by
  obtain ⟨M, -, h⟩ := E.exists_isPlaced m
  obtain ⟨M', -, h'⟩ := E.exists_isPlaced m'
  rw [← map_eq_fillMap E so h, ← map_eq_fillMap E so h', ← TangleMovieMapSanity.map_comp]
  refine (map_eq_fillMap E so (funext₂ fun a c => ?_)).symm
  rw [entry_comp, h, h', TangleIsotopySanity.fillEntry_comp]
  exact congrFun₂ (congrArg E.fillEntry (funext₂ fun b b' => (entry_comp m m' b b').symm)) a c

/-- **The degree.**  Every matrix entry of `D(Ψ, I, …, I)` between two smoothings is homogeneous, of
the degree of the cobordism plus the difference of the numbers `n₊ - n₋` of the composite diagrams,
by which the brackets are shifted. -/
theorem fillMap_f_mem_homogeneous {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (i : ℤ)
    (p : (((toKob s'.length).obj
      (khovanovBracket (E.fill X) Fin.instLinearOrder (so (E.fill X)))).obj.X i).ι)
    (p' : (((toKob s'.length).obj
      (khovanovBracket (E.fill Y) Fin.instLinearOrder (so (E.fill Y)))).obj.X i).ι) :
    ((E.fillMap so m).hom.f i) p p' ∈ Cob3l.homogeneous _ _ (m.degree +
      ((E.fill X).numPositive - (E.fill X).numNegative) -
        ((E.fill Y).numPositive - (E.fill Y).numNegative)) := by
  obtain ⟨M, hM, h⟩ := exists_isPlaced_fillMap E so m
  rw [← h, ← hM.degree_eq]
  exact TangleMovieMapSanity.map_f_mem_homogeneous so M i p p'

/-- **A sphere in the free hole** has the chain map `0`, because of the relation for spheres. -/
theorem fillMap_sphere (E : TangleContext [] s') (b : Bool) :
    E.fillMap so (sphere b).toTangle = 0 := by
  have h0 : (sphere b).toTangle.entry = fun _ _ => 0 := by
    refine (TangleMovieEntrySanity.entry_twice island noPieces _ _ _ _ _ _ (.birth b)
      (.death b)).trans (Eq.trans
        (congrArg (fun f => island.tangleActEntry f noPieces _ _ _ _ _ _) ?_)
        (funext₂ fun a c => island.tangleActEntry_zero noPieces _ _ _ _ _ _ a c))
    refine funext₂ fun a a'' => Finset.sum_eq_zero fun a' _ => ?_
    obtain rfl : a = fun c => c.elim0 := funext fun c => c.elim0
    obtain rfl : a' = fun c => c.elim0 := funext fun c => c.elim0
    obtain rfl : a'' = fun c => c.elim0 := funext fun c => c.elim0
    exact (Cob3l.homMk_comp _ _).trans
      (Cob3l.homMk_eq_zero_of_sphere _ (by cases b <;> decide +kernel))
  obtain ⟨M, -, h⟩ := E.exists_isPlaced (sphere b).toTangle
  rw [← map_eq_fillMap E so h]
  refine TangleMovieMapSanity.map_eq_zero so (h.trans ?_)
  rw [h0]
  exact funext₂ (E.arcs.tangleActEntry_zero E.piece (E.region _) (E.seam _) (E.isRegionGluing _)
    (E.region _) (E.seam _) (E.isRegionGluing _))

/-- **A torus in the free hole** has twice the identity, because of the relation for tori. -/
theorem fillMap_torus (E : TangleContext [] s') (b : Bool) :
    E.fillMap so (torus b).toTangle = (2 : ℤ) • 𝟙 _ := by
  have h : ∀ x x', E.fillEntry (torus b).toTangle.entry x x' = (2 : ℤ) •
      cubeDelta (fun u => Cob3l.of ((E.fill islandEmpty.frame).smoothing u)) x x' := by
    intro x x'
    rw [funext₂ (TangleMovieMapSanity.entry_torus b)]
    exact (E.arcs.tangleActEntry_zsmul 2 _ E.piece _ _ _ _ _ _ x x').trans (congrArg _
      (E.arcs.tangleActEntry_cubeDelta E.piece _ _ (E.isRegionGluing _) x x'))
  refine (bracketMap_zsmul_of_ends _ _ 2 h (isChainMap_cubeDelta_self _) _).trans ?_
  rw [bracketMap_cubeDelta]

end BarNatan.FilledMovieSanity
