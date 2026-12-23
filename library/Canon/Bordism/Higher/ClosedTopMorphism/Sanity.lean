import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.Lemmas.Bordism.Higher.ClosedTopExamples
import Canon.Lemmas.Bordism.Higher.MorphismExamples
import Canon.Lemmas.FurtherTheory.ClosedMorphismEnds
import Canon.Lemmas.FurtherTheory.ExtendedMorphism
import Mathlib.Topology.Separation.Connected

/-!
# Tests of closed manifolds as morphisms of bordisms

Every embedded bordism with two intervals in the first direction and one in each of the others
underlies a 1-morphism, and in dimension zero the structure by a point adds no datum to it.  A
1-morphism is closed exactly when its source and its target, the faces at its first and last
intervals, are empty.  It is then compact over compact sets of the other directions, so with one
direction it is compact; with more directions only the empty morphisms are.  The space of a
1-morphism is homeomorphic to its manifold in some `ℝ^r × ℝ^(m + 1)`.

With one direction the circle and the point at the level `1/2` between the intervals `[0, 1/4]` and
`[3/4, 1]` are closed; the cup, the cap and the segment `(0, 1)`, the identity of a point, are not.
The space of the point has one point and that of the segment is an open interval.

In the framed `(m + 1)`-category of bordisms the circle times an open `m`-cube is a closed
1-morphism, and the open `(m + 1)`-cube, the identity of a point, is not closed.  With two
directions every closed manifold that is a 1-morphism in the sense of the once-extended categories
is closed.
-/

namespace HigherBord.ClosedTopMorphismSanity

open CategoryTheory Opposite Simplicial Bundle HigherCat
open MorphismExamples

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A morphism without points is closed. -/
theorem isClosedMorphism_of_support_eq_empty (p : PBordStrGamma.Morphism n F E m)
    (h : GraphInf.support F E (p.1.2 0) = ∅) : PBordStrGamma.IsClosedMorphism p :=
  fun y hy => absurd (h ▸ hy) (Set.notMem_empty y)

/-- The point between the two intervals is a closed manifold. -/
theorem isClosedMorphism_gapPoint : PBordStrGamma.IsClosedMorphism gapPoint := by
  intro y hy
  rw [support_gapPoint] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [intervals_gapPoint, intervals_b, intervals_a]
  change 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4
  rw [show x.2.1 0 = 1 / 2 from hx]
  norm_num

/-- The space of the point has one point. -/
theorem nonempty_unique_gapPoint : Nonempty (Unique (PBordStrGamma.morphismSpace gapPoint)) := by
  let q : GraphInf.support _ _ (gapPoint.1.2 0) :=
    ⟨Total.toInf ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 (0 + 1) 0), by
      rw [support_gapPoint]; exact Set.mem_image_of_mem _ rfl⟩
  refine ⟨⟨⟨q⟩, fun z => Subtype.ext ?_⟩⟩
  have hz : z.1 ∈ Total.toInf '' {x : Total 0 (0 + 1) 0 | x.2.1 0 = 1 / 2} :=
    support_gapPoint ▸ z.2
  obtain ⟨x, hx, hxz⟩ := hz
  refine hxz.symm.trans (congrArg Total.toInf ?_)
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact hx

/-- Some closed morphism of dimension zero has a point. -/
theorem exists_isClosedMorphism_nonempty :
    ∃ p : PBordStrGamma.Morphism 0 (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))),
      PBordStrGamma.IsClosedMorphism p ∧ Nonempty (PBordStrGamma.morphismSpace p) :=
  ⟨gapPoint, isClosedMorphism_gapPoint, nonempty_unique_gapPoint.elim fun h => ⟨h.default⟩⟩

/-- The segment, the identity of a point, is no closed manifold. -/
theorem not_isClosedMorphism_segment : ¬ PBordStrGamma.IsClosedMorphism segment := by
  intro h
  have := (h (0, fun _ => 1 / 8, ExtSimplex.vertex 0)
    ((mem_support_segment _).2 ⟨rfl, by norm_num, by norm_num⟩)).1
  rw [show segment.1.1 = intervals from rfl, intervals_b] at this
  norm_num at this

/-- The space of the segment is connected. -/
theorem preconnectedSpace_segment : PreconnectedSpace (PBordStrGamma.morphismSpace segment) := by
  have h : GraphInf.support _ _ (segment.1.2 0) =
      (fun c : ℝ => ((0, fun _ => c, ExtSimplex.vertex 0) : TotalInf (0 + 1) 0)) '' Set.Ioo 0 1 := by
    ext y
    rw [mem_support_segment]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨y.2.1 0, h2, Prod.ext h1.symm (Prod.ext (funext fun i => ?_)
        (Subsingleton.elim _ _))⟩
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    · rintro ⟨c, hc, rfl⟩
      exact ⟨rfl, hc⟩
  have hc : _root_.IsPreconnected (GraphInf.support _ _ (segment.1.2 0)) :=
    h ▸ isPreconnected_Ioo.image _ (Continuous.continuousOn (by fun_prop))
  exact Subtype.preconnectedSpace hc

/-- The space of the segment has more than one point. -/
theorem nontrivial_segment : Nontrivial (PBordStrGamma.morphismSpace segment) :=
  ⟨⟨(0, fun _ => 1 / 4, ExtSimplex.vertex 0),
      (mem_support_segment _).2 ⟨rfl, by norm_num, by norm_num⟩⟩,
    ⟨(0, fun _ => 3 / 4, ExtSimplex.vertex 0),
      (mem_support_segment _).2 ⟨rfl, by norm_num, by norm_num⟩⟩,
    fun h => by
      have h' : (1 / 4 : ℝ) = 3 / 4 := congrFun (congrArg (fun z => z.1.2.1) h) 0
      norm_num at h'⟩

/-- Every embedded bordism with two intervals in the first direction and one in each of the others
underlies a morphism, structured by the tautological bundle of the planes of its surrounding
space. -/
theorem exists_morphism_of_simplex {r : ℕ}
    (σ : PBordSimplex r n (m + 1) (Fin.cons 1 fun _ => 0) 0) :
    ∃ p : PBordStrGamma.Morphism n (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)))) m,
      GraphInf.support _ _ (p.1.2 0) = Total.toInf '' σ.M ∧
        ∀ i s, (p.1.1 i).b 0 s = (σ.I i).b 0 s ∧
          (p.1.1 i).a (Fin.last _) s = (σ.I i).a (Fin.last _) s :=
  FurtherTheory.exists_morphism_of_simplex σ

/-- In dimension zero, structured by a point, a morphism is no more than its intervals and its
embedded manifold. -/
theorem morphism_eq_of_support
    {p q : PBordStrGamma.Morphism 0 (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))}
    (hI : p.1.1 = q.1.1)
    (hM : GraphInf.support _ _ (p.1.2 0) = GraphInf.support _ _ (q.1.2 0)) : p = q :=
  FurtherTheory.morphism_eq_of_support hI hM

/-- A morphism with empty manifold is determined by its interval family, whatever the space of
structures is. -/
theorem nonempty_embedding_isEmpty_morphismSpace (X : Type) [TopologicalSpace X] :
    Nonempty ({p : PBordStrGamma.Morphism 0 (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 0))) // IsEmpty (PBordStrGamma.morphismSpace p)} ↪
        IntSimplex 1 0) := by
  refine ⟨⟨fun p => p.1.1.1 0, fun p q hpq => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩⟩
  · funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact hpq
  · funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have hp : GraphInf.support _ _ (p.1.1.2 0) = ∅ := Set.isEmpty_coe_sort.1 p.2
    have hq : GraphInf.support _ _ (q.1.1.2 0) = ∅ := Set.isEmpty_coe_sort.1 q.2
    rw [GraphInf.support, Set.image_eq_empty] at hp hq
    exact hp.trans hq.symm

/-- The closed morphisms are those whose faces at the first and at the last interval of the first
direction, the source and the target, are empty. -/
theorem isClosedMorphism_iff_faces (p : PBordStrGamma.Morphism n F E m) :
    PBordStrGamma.IsClosedMorphism p ↔
      FurtherTheory.endGraph p (FurtherTheory.firstEnd m) = ∅ ∧
        FurtherTheory.endGraph p (FurtherTheory.lastEnd m) = ∅ :=
  FurtherTheory.isClosedMorphism_iff_faces p

/-- A closed morphism is compact over every compact set of the other directions that lies in their
boxes; in particular its part over a point of them is compact. -/
theorem isCompact_of_isClosedMorphism (p : PBordStrGamma.Morphism n F E m)
    (h : PBordStrGamma.IsClosedMorphism p) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hKbox : ∀ t ∈ K, ∀ i, (p.1.1 i.succ).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (p.1.1 i.succ).b 0 (ExtSimplex.vertex 0)) :
    IsCompact {y : PBordStrGamma.morphismSpace p | (fun i => y.1.2.1 i.succ) ∈ K} :=
  FurtherTheory.isCompact_of_isClosedMorphism p h hK hKbox

/-- With one direction a closed morphism has a compact space. -/
theorem compactSpace_of_isClosedMorphism (p : PBordStrGamma.Morphism n F E)
    (h : PBordStrGamma.IsClosedMorphism p) : CompactSpace (PBordStrGamma.morphismSpace p) :=
  FurtherTheory.compactSpace_of_isClosedMorphism p h

/-- With a further direction the space of a morphism is compact only if it is empty: a closed
1-morphism is then no closed manifold of dimension `n` but one of lower dimension times a cube. -/
theorem isEmpty_of_compactSpace (p : PBordStrGamma.Morphism n F E (m + 1))
    [CompactSpace (PBordStrGamma.morphismSpace p)] : IsEmpty (PBordStrGamma.morphismSpace p) :=
  FurtherTheory.isEmpty_of_compactSpace p

/-- The space of a morphism is the manifold of a structured bordism in some `ℝ^r × ℝ^(m + 1)`. -/
theorem nonempty_homeomorph_morphismSpace (p : PBordStrGamma.Morphism n F E m) :
    ∃ (r : ℕ) (σ : StrSimplex F E r n (m + 1)
        (fun i => (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m) i).len) 0),
      σ.I = p.1.1 ∧ σ.graphInf = p.1.2 0 ∧
        Nonempty (σ.M ≃ₜ PBordStrGamma.morphismSpace p) :=
  FurtherTheory.nonempty_homeomorph_morphismSpace p

/-- In each direction but the first the manifold of a morphism lies over a single interval. -/
theorem mem_interval_of_mem_support (p : PBordStrGamma.Morphism n F E m)
    {y : TotalInf (m + 1) 0} (hy : y ∈ GraphInf.support F E (p.1.2 0)) (i : Fin m) :
    (p.1.1 i.succ).a 0 (ExtSimplex.vertex 0) < y.2.1 i.succ ∧
      y.2.1 i.succ < (p.1.1 i.succ).b 0 (ExtSimplex.vertex 0) :=
  FurtherTheory.mem_interval_of_mem_support p hy i

/-- The circle is a closed manifold. -/
theorem isClosedMorphism_circle : PBordStrGamma.IsClosedMorphism TopLevel.circle :=
  fun _ hy => TopLevel.circle_between hy

/-- The cup, whose target is two points, is no closed manifold. -/
theorem not_isClosedMorphism_cup : ¬ PBordStrGamma.IsClosedMorphism TopLevel.cup := fun h =>
  let ⟨y, hy, hy'⟩ := TopLevel.cup_ends.2
  hy' (h y hy).2

/-- The cap, whose source is two points, is no closed manifold. -/
theorem not_isClosedMorphism_cap : ¬ PBordStrGamma.IsClosedMorphism TopLevel.cap := fun h =>
  let ⟨y, hy, hy'⟩ := TopLevel.cap_ends.2
  hy' (h y hy).1

/-- The space of the segment is the open interval. -/
theorem nonempty_homeomorph_segment :
    Nonempty (PBordStrGamma.morphismSpace segment ≃ₜ Set.Ioo (0 : ℝ) 1) :=
  ⟨{ toFun := fun z => ⟨z.1.2.1 0, ((mem_support_segment _).1 z.2).2⟩
     invFun := fun t => ⟨(0, fun _ => (t : ℝ), ExtSimplex.vertex 0),
       (mem_support_segment _).2 ⟨rfl, t.2⟩⟩
     left_inv := fun z => Subtype.ext (Prod.ext ((mem_support_segment _).1 z.2).1.symm
       (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]) (Subsingleton.elim _ _)))
     right_inv := fun _ => rfl
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       exact (continuous_apply _).comp ((continuous_fst.comp continuous_snd).comp
         continuous_subtype_val)
     continuous_invFun := by fun_prop }⟩

/-- In the framed `(m + 1)`-category of bordisms the circle, times an open cube, is a closed
1-morphism. -/
theorem exists_isClosedMorphism_framed (m : ℕ) :
    ∃ p : PBordStrGamma.Morphism (m + 1) (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) m,
      PBordStrGamma.IsClosedMorphism p ∧
        Nonempty (PBordStrGamma.morphismSpace p ≃ₜ Circle × (Fin m → Set.Ioo (0 : ℝ) 1)) :=
  let ⟨p, hp, ⟨e⟩⟩ := FurtherTheory.exists_prodCube TopLevel.circle m
  let ⟨e'⟩ := FurtherTheory.nonempty_homeomorph_circle
  ⟨p, hp.2 isClosedMorphism_circle, ⟨e.trans (e'.prodCongr (Homeomorph.refl _))⟩⟩

/-- In the framed `(m + 1)`-category of bordisms the open cube, the identity of a point, is a
1-morphism that is not closed. -/
theorem exists_not_isClosedMorphism_framed (m : ℕ) :
    ∃ p : PBordStrGamma.Morphism (m + 1) (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) m,
      ¬ PBordStrGamma.IsClosedMorphism p ∧
        Nonempty (PBordStrGamma.morphismSpace p ≃ₜ
          Set.Ioo (0 : ℝ) 1 × (Fin m → Set.Ioo (0 : ℝ) 1)) :=
  let ⟨p, hp, ⟨e⟩⟩ := FurtherTheory.exists_prodCube segment m
  let ⟨e'⟩ := nonempty_homeomorph_segment
  ⟨p, fun h => not_isClosedMorphism_segment (hp.1 h), ⟨e.trans (e'.prodCongr (Homeomorph.refl _))⟩⟩

/-- With two directions a 1-morphism that is a closed manifold in the sense of the once-extended
bordism categories, which write the level `(1, 0)` in another way, is closed. -/
theorem isClosedMorphism_of_isClosedOneMorphism {k : ℕ} (p : PBordStrGamma.Morphism (1 + k) F E 1)
    (q : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌) (hpq : p ≍ q)
    (M : Unoriented.BordismB.ClosedManifold k) (h : PBordStrGamma.IsClosedOneMorphism q M) :
    PBordStrGamma.IsClosedMorphism p := by
  suffices key : ∀ (K : Fin (1 + 1) → SimplexCategory)
      (_ : NUpleSimplicialSpace.loopIndex 1 (zeroIndex 1) = K)
      (q : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj (op K))) _⦋0⦌), p ≍ q →
      (∀ y ∈ GraphInf.support F E (q.1.2 0), (q.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
        y.2.1 0 < (q.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) →
      PBordStrGamma.IsClosedMorphism p from
    key _ (funext fun i => by fin_cases i <;> rfl) q hpq h.2
  rintro _ rfl _ ⟨⟩ h
  exact h

end HigherBord.ClosedTopMorphismSanity
