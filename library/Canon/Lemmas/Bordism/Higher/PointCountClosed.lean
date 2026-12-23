import Canon.Lemmas.Bordism.Higher.NonemptyClosed
import Canon.Lemmas.Tangle.Higher.PointCount
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting the points of manifolds of dimension zero

Without structure and with no direction, the `Γ`-object of embedded bordisms of dimension zero is
the space of finite subsets of `ℝ^∞` under disjoint union.  Every element `c` of a commutative
monoid `M` gives a map of `Γ`-objects from it to `M`, regarded as a symmetric monoidal higher
category with only identity morphisms: a set of `k` points goes to `k • c`.  Unlike the map of an
idempotent element, this one tells all the numbers of points apart when `c` has infinite order.

## Main definitions and results

* `HigherBord.TotalInf.vertexSlice G`: the points over the first vertex.
* `HigherBord.PBordGamma.countTrans c`: the map of `Γ`-objects.
-/

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat

variable {d m m' l l' r : ℕ} {k k' : Fin 0 → ℕ} {M : Type} [AddCommMonoid M]

/-- The points of a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e` over the first vertex. -/
def TotalInf.vertexSlice (G : Set (TotalInf d l)) : Set (TotalInf d l) :=
  G ∩ {y | y.2.2 = ExtSimplex.vertex 0}

/-- The points over the first vertex of the stabilised manifold of a simplex are the images of
those of its manifold. -/
theorem PBordSimplex.vertexSlice_image {k : Fin d → ℕ} (σ : PBordSimplex r 0 d k l) :
    TotalInf.vertexSlice (Total.toInf '' σ.M) =
      Total.toInf '' {x | x ∈ σ.M ∧ x.2.2 = ExtSimplex.vertex 0} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxs⟩

namespace StablePBordTuple

/-- An entry of a tuple of manifolds of dimension zero has finitely many points over the first
vertex. -/
theorem finite_vertexSlice {k : Fin d → ℕ} (p : StablePBordTuple 0 d m k l) (β : Fin m) :
    (TotalInf.vertexSlice (p.1.2 β)).Finite := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hM⟩ := hr β
  rw [← hM, σ.vertexSlice_image]
  exact (σ.finite_setOf_mem _).image _

/-- The spatial structure maps keep the numbers of points of the entries. -/
theorem ncard_vertexSlice_spatial {k : Fin d → ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : StablePBordTuple 0 d m k l) (β : Fin m) :
    (TotalInf.vertexSlice ((p.spatial f).1.2 β)).ncard =
      (TotalInf.vertexSlice (p.1.2 β)).ncard := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hM⟩ := hr β
  change (TotalInf.vertexSlice (TotalInf.map f ⁻¹' p.1.2 β)).ncard = _
  rw [← hM, ← Total.toInf_image_preimage_map f σ.M,
    show Total.map f ⁻¹' σ.M = (σ.spatial f).M from rfl, (σ.spatial f).vertexSlice_image,
    σ.vertexSlice_image, Set.ncard_image_of_injective _ Total.toInf_injective,
    Set.ncard_image_of_injective _ Total.toInf_injective,
    σ.ncard_setOf_mem_eq (ExtSimplex.vertex 0) (ExtSimplex.map f (ExtSimplex.vertex 0))]
  refine Set.ncard_congr (fun x _ => Total.map f x) (fun x hx => ⟨hx.1, ?_⟩)
    (fun a b ha hb hab => ?_) (fun y hy => ?_)
  · exact congrArg (ExtSimplex.map f) hx.2
  · exact Prod.ext (congrArg (fun z : Total r d l => z.1) hab)
      (Prod.ext (congrArg (fun z : Total r d l => z.2.1) hab) (ha.2.trans hb.2.symm))
  · have hy' : Total.map f (y.1, y.2.1, ExtSimplex.vertex 0) = y :=
      Prod.ext rfl (Prod.ext rfl hy.2.symm)
    refine ⟨(y.1, y.2.1, ExtSimplex.vertex 0), ⟨?_, rfl⟩, hy'⟩
    change Total.map f (y.1, y.2.1, ExtSimplex.vertex 0) ∈ σ.M
    exact hy'.symm ▸ hy.1

/-- With no box direction the simplicial structure maps keep the entries. -/
theorem ncard_vertexSlice_reindex (g : ∀ i : Fin 0, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StablePBordTuple 0 0 m k l) (β : Fin m) :
    (TotalInf.vertexSlice ((p.reindex g).1.2 β)).ncard =
      (TotalInf.vertexSlice (p.1.2 β)).ncard := by
  have h : (p.reindex g).1.2 β = p.1.2 β :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
  rw [h]

/-- The number of points of a union over a fibre of a pointed map is the sum of the numbers of
points of the entries in the fibre. -/
theorem ncard_vertexSlice_gamma {k : Fin d → ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple 0 d m k l) (j : Fin m') :
    (TotalInf.vertexSlice ((p.gamma f).1.2 j)).ncard =
      ∑ β : Fin m, if f β.succ = j.succ then (TotalInf.vertexSlice (p.1.2 β)).ncard else 0 := by
  classical
  let s : Fin m → Set (TotalInf d l) := fun β =>
    if f β.succ = j.succ then TotalInf.vertexSlice (p.1.2 β) else ∅
  have hs : TotalInf.vertexSlice ((p.gamma f).1.2 j) = ⋃ β, s β := by
    ext y
    simp only [s, Set.mem_iUnion]
    constructor
    · rintro ⟨hy, hv⟩
      obtain ⟨β, hy⟩ := Set.mem_iUnion.1 hy
      obtain ⟨hβ, hy⟩ := Set.mem_iUnion.1 hy
      exact ⟨β, by rw [if_pos hβ]; exact ⟨hy, hv⟩⟩
    · rintro ⟨β, hy⟩
      by_cases hβ : f β.succ = j.succ
      · rw [if_pos hβ] at hy
        exact ⟨Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨hβ, hy.1⟩⟩, hy.2⟩
      · rw [if_neg hβ] at hy
        exact absurd hy (Set.notMem_empty y)
  have hfin : ∀ β, (s β).Finite := fun β => by
    simp only [s]
    split_ifs
    · exact p.finite_vertexSlice β
    · exact Set.finite_empty
  have hdisj : Pairwise (Function.onFun Disjoint s) := fun β β' hne => by
    simp only [Function.onFun, s]
    split_ifs
    · exact (p.2.2 hne).mono Set.inter_subset_left Set.inter_subset_left
    all_goals simp
  rw [hs, Set.ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun β _ => by by_cases hβ : f β.succ = j.succ <;> simp [s, hβ]

end StablePBordTuple

/-- The map of `Γ`-objects from the manifolds of dimension zero to a commutative monoid `M` given
by an element `c`: an entry with `k` points over a parameter goes to `k • c`. -/
noncomputable def PBordGamma.countTrans (c : M) :
    PBordGamma 0 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StablePBordTuple 0 0 m (fun i => (K.unop i).len)
            L.unop.len => fun β => (TotalInf.vertexSlice (p.1.2 β)).ncard • c
          naturality := fun L L' f => by
            ext p
            funext β
            exact congrArg (· • c) (p.ncard_vertexSlice_spatial f.unop.toOrderHom β) }
      naturality := fun K K' g => by
        ext L p
        funext β
        exact congrArg (· • c)
          (p.ncard_vertexSlice_reindex (fun i => (g.unop i).toOrderHom) β) }
  naturality m m' f := by
    ext K L p
    funext j
    refine (congrArg (· • c) (p.ncard_vertexSlice_gamma f.hom.toFun j)).trans ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun β _ => by
      split_ifs
      · rfl
      · exact zero_smul _ _

end HigherBord
