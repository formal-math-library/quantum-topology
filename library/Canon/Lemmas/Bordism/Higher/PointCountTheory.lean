import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.Tangle.Higher.PointCount
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The field theory that counts points

With no direction, the `Γ`-object of structured bordisms of dimension zero is the space of finite
sets of structured points under disjoint union.  Along a family over the extended simplex the
number of points does not change, and the number of points of a disjoint union is the sum of the
numbers.  So an element `c` of a commutative monoid `M` gives a symmetric monoidal functor to
`M`, regarded as a symmetric monoidal higher category with only identity morphisms, that sends
`k` points to `k • c`.  It takes the value `c` at the point, so it is not constant unless `c` is
zero.

## Main definitions and results

* `HigherBord.PBordStrGamma.countTrans F E c`: the map of `Γ`-objects.
* `HigherBord.PBordStrGamma.countTrans_framed_point`: its value at the framed point is `c`.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat.NUpleSimplicialSpace

namespace HigherBord

open HigherCat

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r d m m' l l' : ℕ} {k k' : Fin 0 → ℕ} {M : Type} [AddCommMonoid M]

/-- The points of a set of structured points over the first vertex of the simplex of
parameters. -/
def GraphInf.vertexPoints (G : Set (GraphInf F E d l)) : Set (TotalInf d l) :=
  GraphInf.support F E G ∩ {y | y.2.2 = ExtSimplex.vertex 0}

/-- The points over the first vertex of a simplex of structured points are the images of the
points of its manifold over that vertex. -/
theorem StrSimplex.vertexPoints_graphInf {k : Fin d → ℕ} (σ : StrSimplex F E r 0 d k l) :
    GraphInf.vertexPoints σ.graphInf =
      Total.toInf '' {x | x ∈ σ.M ∧ x.2.2 = ExtSimplex.vertex 0} := by
  rw [GraphInf.vertexPoints, GraphInf.support, σ.image_graphInf]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxs⟩

/-- A simplex of structured points has finitely many points over the first vertex. -/
theorem StrSimplex.finite_vertexPoints {k : Fin d → ℕ} (σ : StrSimplex F E r 0 d k l) :
    (GraphInf.vertexPoints σ.graphInf).Finite := by
  rw [σ.vertexPoints_graphInf]
  exact (σ.toPBordSimplex.finite_setOf_mem _).image _

/-- The number of points over the first vertex of a simplex of structured points is the number
of points of its manifold over that vertex. -/
theorem StrSimplex.ncard_vertexPoints {k : Fin d → ℕ} (σ : StrSimplex F E r 0 d k l) :
    (GraphInf.vertexPoints σ.graphInf).ncard =
      {x | x ∈ σ.M ∧ x.2.2 = ExtSimplex.vertex 0}.ncard := by
  rw [σ.vertexPoints_graphInf, Set.ncard_image_of_injective _ Total.toInf_injective]

/-- Restricting the parameters of a simplex of structured points does not change the number of
points. -/
theorem StrSimplex.ncard_vertexPoints_spatial {k : Fin d → ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) (σ : StrSimplex F E r 0 d k l) :
    (GraphInf.vertexPoints (σ.spatial f).graphInf).ncard =
      (GraphInf.vertexPoints σ.graphInf).ncard := by
  rw [StrSimplex.ncard_vertexPoints, StrSimplex.ncard_vertexPoints,
    σ.toPBordSimplex.ncard_setOf_mem_eq (ExtSimplex.vertex 0)
      (ExtSimplex.map f (ExtSimplex.vertex 0))]
  refine Set.ncard_congr (fun x _ => Total.map f x) (fun x hx => ⟨hx.1, ?_⟩)
    (fun a b ha hb hab => ?_) (fun y hy => ?_)
  · exact congrArg (ExtSimplex.map f) hx.2
  · exact Prod.ext (congrArg (fun z : Total r d l => z.1) hab)
      (Prod.ext (congrArg (fun z : Total r d l => z.2.1) hab) (ha.2.trans hb.2.symm))
  · have hy' : Total.map f (y.1, y.2.1, ExtSimplex.vertex 0) = y :=
      Prod.ext rfl (Prod.ext rfl hy.2.symm)
    refine ⟨(y.1, y.2.1, ExtSimplex.vertex 0), ⟨?_, rfl⟩, hy'⟩
    have : Total.map f (y.1, y.2.1, ExtSimplex.vertex 0) ∈ σ.M := hy'.symm ▸ hy.1
    exact this

namespace StableStrTuple

/-- An entry of a tuple of structured points has finitely many points over the first vertex. -/
theorem finite_vertexPoints {k : Fin d → ℕ} (p : StableStrTuple F E 0 d m k l) (β : Fin m) :
    (GraphInf.vertexPoints (p.1.2 β)).Finite := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  exact hG ▸ σ.finite_vertexPoints

/-- The spatial structure maps keep the numbers of points of the entries. -/
theorem ncard_vertexPoints_spatial {k : Fin d → ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E 0 d m k l) (β : Fin m) :
    (GraphInf.vertexPoints ((p.spatial f).1.2 β)).ncard =
      (GraphInf.vertexPoints (p.1.2 β)).ncard := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  have h : (p.spatial f).1.2 β = (σ.spatial f).graphInf := by
    rw [σ.graphInf_spatial f, hG]
    rfl
  rw [h, ← hG]
  exact σ.ncard_vertexPoints_spatial f

/-- With no box direction the simplicial structure maps keep the numbers of points of the
entries. -/
theorem ncard_vertexPoints_reindex (g : ∀ i : Fin 0, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E 0 0 m k l) (β : Fin m) :
    (GraphInf.vertexPoints ((p.reindex g).1.2 β)).ncard =
      (GraphInf.vertexPoints (p.1.2 β)).ncard := by
  have h : (p.reindex g).1.2 β = p.1.2 β :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
  rw [h]

/-- The number of points of a union over a fibre of a pointed map is the sum of the numbers of
points of the entries in the fibre. -/
theorem ncard_vertexPoints_gamma {k : Fin d → ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple F E 0 d m k l) (j : Fin m') :
    (GraphInf.vertexPoints ((p.gamma f).1.2 j)).ncard =
      ∑ β : Fin m, if f β.succ = j.succ then (GraphInf.vertexPoints (p.1.2 β)).ncard else 0 := by
  classical
  let s : Fin m → Set (TotalInf d l) := fun β =>
    if f β.succ = j.succ then GraphInf.vertexPoints (p.1.2 β) else ∅
  have hs : GraphInf.vertexPoints ((p.gamma f).1.2 j) = ⋃ β, s β := by
    ext y
    simp only [s, GraphInf.vertexPoints, GraphInf.support, Set.mem_inter_iff, Set.mem_image,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨β, hβ, hzβ⟩ : ∃ β : Fin m, f β.succ = j.succ ∧ z ∈ p.1.2 β := by
        simpa [StableStrTuple.gamma] using hz
      refine ⟨β, ?_⟩
      rw [if_pos hβ]
      exact ⟨⟨z, hzβ, rfl⟩, hy⟩
    · rintro ⟨β, hy⟩
      by_cases hβ : f β.succ = j.succ
      · rw [if_pos hβ] at hy
        obtain ⟨⟨z, hz, rfl⟩, hy⟩ := hy
        refine ⟨⟨z, ?_, rfl⟩, hy⟩
        simpa [StableStrTuple.gamma] using ⟨β, hβ, hz⟩
      · rw [if_neg hβ] at hy
        exact absurd hy (Set.notMem_empty y)
  have hfin : ∀ β, (s β).Finite := fun β => by
    simp only [s]
    split_ifs
    · exact p.finite_vertexPoints β
    · exact Set.finite_empty
  have hdisj : Pairwise (Function.onFun Disjoint s) := fun β β' hne => by
    simp only [Function.onFun, s]
    split_ifs
    · exact (p.2.2 hne).mono Set.inter_subset_left Set.inter_subset_left
    all_goals simp
  rw [hs, Set.ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun β _ => by by_cases hβ : f β.succ = j.succ <;> simp [s, hβ]

end StableStrTuple

variable (F E)

/-- The map of `Γ`-objects from the structured bordisms of dimension zero with no direction to a
commutative monoid `M` given by an element `c`: an entry of a tuple with `k` points over a
parameter goes to `k • c`. -/
noncomputable def PBordStrGamma.countTrans (c : M) :
    PBordStrGamma F E 0 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableStrTuple F E 0 0 m (fun i => (K.unop i).len)
            L.unop.len => fun β => (GraphInf.vertexPoints (p.1.2 β)).ncard • c
          naturality := fun L L' f => by
            ext p
            funext β
            exact congrArg (· • c) (p.ncard_vertexPoints_spatial f.unop.toOrderHom β) }
      naturality := fun K K' g => by
        ext L p
        funext β
        exact congrArg (· • c)
          (p.ncard_vertexPoints_reindex (fun i => (g.unop i).toOrderHom) β) }
  naturality m m' f := by
    ext K L p
    funext j
    refine (congrArg (· • c) (p.ncard_vertexPoints_gamma f.hom.toFun j)).trans ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun β _ => by
      split_ifs
      · rfl
      · exact zero_smul _ _

/-- The framed point has one point: the map that counts points takes the value `c` there. -/
theorem PBordStrGamma.countTrans_framed_point (c : M) :
    gammaConst.toElement (objMap ((PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) c).app (1 : ℕ))
        (PBordFrGamma.point 0)) = c := by
  change (GraphInf.vertexPoints ((PBordFrGamma.point 0).1.2 0)).ncard • c = c
  have h : GraphInf.vertexPoints ((PBordFrGamma.point 0).1.2 0) =
      {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨h1, -⟩ := (PBordFrGamma.mem_point_graph 0 z).1 hz
      exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
    · rintro rfl
      exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)),
        ⟨PUnit.unit, WithLp.toLp 2 0⟩),
        (PBordFrGamma.mem_point_graph 0 _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩, rfl⟩, rfl⟩
  rw [h, Set.ncard_singleton, one_smul]

end HigherBord
