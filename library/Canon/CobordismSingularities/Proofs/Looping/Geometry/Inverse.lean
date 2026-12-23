import Canon.CobordismSingularities.Proofs.Looping.Geometry.Map
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Spread
import Canon.CobordismSingularities.Proofs.Looping.Geometry.StraightenTuple

/-!
# The fold of the first direction is a levelwise weak equivalence

At each index the parts in the gaps put back at the centres of standard gaps are an inverse up
to homotopy of the fold of the first direction.  Putting back and folding moves each part to the
shift with the squashed centre as constant, so is homotopic to the identity along straight paths;
folding and putting back is the end of straightening.

## Main results

* `CobordismSingularities.Looping.foldSets_liftSet`, `foldTuple_liftTuple`: putting back, then
  folding, on families of sets and on tuples.
* `CobordismSingularities.Looping.image_straighten_one`, `straightTuple_one`: folding, then
  putting back.
* `CobordismSingularities.Looping.isWeakEquivalence_loopMap_app`: the fold is a weak equivalence
  at every index.
-/

open HigherBord HigherCat Bundle CategoryTheory Simplicial Opposite CobordismLow
open CobordismSingularities.Reduction

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l j : ℕ} {K : Fin (d + 1) → ℕ} {X : Type} {F : Type} {E : X → Type}

/-- Folding after putting the time `c` in is the shift with constant `squash c`. -/
theorem foldGraph_liftGraph (p : ℕ) (c : ℝ) (z : GraphInf F E d l) :
    foldGraph p (liftGraph c z) = enumTriple (p + ·) (fun _ => 1) (squash c) z := by
  rw [enumTriple_one]
  simp [foldGraph, foldInfPoint, liftGraph, enumShift_add_eq_insertInf]

/-- The squashed centre of the gap of an index. -/
def centreConst {k j : ℕ} (γ : Fin (k * j)) : ℝ :=
  squash (gapCentre (finProdFinEquiv.symm γ).1)

/-- The folded parts of the union of the families at the centres are their shifts. -/
theorem foldSets_liftSet (p : ℕ) (I : ∀ i : Fin d, IntSimplex (K i.succ) l)
    (G : Fin (K 0 * j) → Set (GraphInf F E d l)) (γ : Fin (K 0 * j)) :
    foldSets p (consIntervals (stdIntervals (K 0) l) I) (liftSet G) γ =
      enumTriple (p + ·) (fun _ => 1) (centreConst γ) '' G γ := by
  have hγ : finProdFinEquiv ((finProdFinEquiv.symm γ).1, (finProdFinEquiv.symm γ).2) = γ :=
    finProdFinEquiv.apply_symm_apply γ
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hg⟩, rfl⟩
    obtain ⟨a, z₀, hz₀, rfl⟩ := Set.mem_iUnion.1 hz
    obtain rfl : a = (finProdFinEquiv.symm γ).1 :=
      Gap.unique (gap_stdIntervals a z₀.1.1.2.2) hg
    rw [hγ] at hz₀
    exact ⟨z₀, hz₀, (foldGraph_liftGraph p _ z₀).symm⟩
  · rintro ⟨z₀, hz₀, rfl⟩
    refine ⟨liftGraph _ z₀, ⟨Set.mem_iUnion.2 ⟨_, z₀, ?_, rfl⟩, gap_stdIntervals _ _⟩,
      foldGraph_liftGraph p _ z₀⟩
    rw [hγ]
    exact hz₀

/-- The end of straightening a family that avoids the first intervals is the union of the folded
parts at the centres. -/
theorem image_straighten_one (p : ℕ) {I : ∀ i : Fin (d + 1), IntSimplex (K i) l}
    {G : Fin j → Set (GraphInf F E (d + 1) l)} (hG : ∀ β, Avoids I (G β)) (β : Fin j) :
    straighten p (fun _ => 1) (I 0) '' G β = liftSet (foldSets p I G) β := by
  ext w
  simp only [liftSet, foldSets, Set.mem_iUnion, Set.mem_image, Equiv.symm_apply_apply,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := (hG β).exists_gap hz
    exact ⟨a, _, ⟨z, ⟨hz, ha⟩, rfl⟩, (straighten_eq_liftGraph_foldGraph ha).symm⟩
  · rintro ⟨a, _, ⟨z, ⟨hz, ha⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, straighten_eq_liftGraph_foldGraph ha⟩

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Putting back at the centres and folding shifts each entry. -/
theorem foldTuple_liftTuple (p : ℕ) (hnd : n ≤ d)
    (q : StableStrTuple F E n d (K 0 * j) (fun i => K i.succ) l) :
    foldTuple p hnd (liftTuple q) =
      spreadTuple (strictMono_add_left p) (fun _ => 1) centreConst q := by
  exact Subtype.ext (Prod.ext rfl (funext fun γ => foldSets_liftSet p q.1.1 q.1.2 γ))

/-- Straightening ends at folding and putting back at the centres. -/
theorem straightTuple_one (p : ℕ) (hnd : n ≤ d) (t : StableStrTuple F E n (d + 1) j K l) :
    straightTuple hnd p (fun _ => 1) t = liftTuple (foldTuple p hnd t) := by
  refine Subtype.ext (Prod.ext ?_ (funext fun β =>
    image_straighten_one p (avoids_tuple t hnd) β))
  show consIntervals (blendIntervals _ (t.1.1 0)) _ = consIntervals _ _
  rw [blendIntervals_one]
  rfl

variable (F E)

/-- Putting the parts back at the centres, at an index. -/
def liftMap (n : ℕ) (x : Local.Index (d + 1)) :
    (deloopIndex d ⋙ Functor.uncurry.obj (PBordStrGamma F E n d)).obj x ⟶
      (Functor.uncurry.obj (PBordStrGamma F E n (d + 1))).obj x where
  app L := TypeCat.ofHom fun q : StableStrTuple F E n d ((x.2.unop 0).len * (show ℕ from x.1))
      (fun i => (x.2.unop i.succ).len) L.unop.len =>
    liftTuple (K := fun i => (x.2.unop i).len) q
  naturality L L' e := by
    ext q : 3
    exact (liftTuple_spatial (K := fun i => (x.2.unop i).len) e.unop.toOrderHom q).symm

/-- **The fold of the first direction is a levelwise weak equivalence**: for bordisms of
dimension at most the number of the other directions, with any structure and the new coordinate
at any place. -/
theorem isWeakEquivalence_loopMap_app (p : ℕ) (hnd : n ≤ d) (x : Local.Index (d + 1)) :
    IsWeakEquivalence ((loopMap F E p hnd).app x) := by
  refine isWeakEquivalence_of_timed _ (liftMap F E n x)
    (fun L w t => straightTuple (K := fun i => (x.2.unop i).len) hnd p w t)
    (fun f w t => straightTuple_spatial hnd p f.unop.toOrderHom w t)
    (fun L t => straightTuple_zero hnd p t)
    (fun L t => straightTuple_one p hnd t)
    (fun L w q => spreadTuple (strictMono_add_left p) w (centreConst (k := (x.2.unop 0).len)) q)
    (fun f w q => spreadTuple_spatial (strictMono_add_left p) f.unop.toOrderHom w _ q)
    (fun L q => spreadTuple_zero (strictMono_add_left p) _ q)
    fun L q => (foldTuple_liftTuple (K := fun i => (x.2.unop i).len) p hnd q).symm

end CobordismSingularities.Looping
