import Canon.Lemmas.Bordism.Higher.FramedPointCount
import Canon.Lemmas.HigherCat.GammaMonoid
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The field theory that counts framed points with signs

The signed number of points of a framed one-dimensional bordism is additive under disjoint union.
So, entry by entry, it is a symmetric monoidal functor from the framed one-bordisms to the group
of integers, regarded as a symmetric monoidal category with only identity morphisms.

## Main definitions and results

* `CobordismSingularities.SignedCount.entry`: one entry of a tuple, as a tuple with one entry.
* `CobordismSingularities.SignedCount.signedCount_entry_gamma`: the count is additive under
  disjoint union.
* `CobordismSingularities.SignedCount.signedCountGamma`: the map of `Γ`-objects.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherCat HigherBord

noncomputable section

namespace CobordismSingularities.SignedCount

open PBordFrGamma (LineTuple middle middle_mem signedCount signedCount_spatial_eq
  signedCount_reindex)

variable {r l : ℕ} {k k' : Fin 1 → ℕ}

/-- A framed one-bordism has finitely many points over a height inside an interval and a
parameter. -/
theorem finite_heightSlice (σ : StrSimplex (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) r 1 1 k l)
    {t : ℝ} {s : ExtSimplex l} {j : Fin (k 0 + 1)}
    (ht : (σ.I 0).a j s < t ∧ t < (σ.I 0).b j s) :
    {x | x ∈ σ.M ∧ x.2.1 0 = t ∧ x.2.2 = s}.Finite := by
  have hc : IsCompact {x | x ∈ σ.M ∧ x.2.1 0 = t ∧ x.2.2 = s} := by
    have h := σ.proper {((fun _ : Fin 1 => t), s)} (by
      rintro _ rfl i
      rw [Fin.fin_one_eq_zero i]
      exact ⟨((σ.I 0).a_mono 0 j (Fin.zero_le j) s).trans_lt ht.1,
        ht.2.trans_le ((σ.I 0).b_mono j _ (Fin.le_last j) s)⟩) isCompact_singleton
    convert h using 1
    ext x
    refine ⟨fun ⟨hx, hxt, hxs⟩ => ⟨hx, Prod.ext (funext fun i => ?_) hxs⟩,
      fun ⟨hx, hxs⟩ => ⟨hx, congrFun (congrArg Prod.fst hxs) 0, congrArg Prod.snd hxs⟩⟩
    rw [Fin.fin_one_eq_zero i]
    exact hxt
  refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  rintro x ⟨hx, hxt, hxs⟩
  obtain ⟨V, B, ψ, q, hV, hxV, -, -, -, -, hq, huniq⟩ := σ.exists_section hx
    (heightChart r l) ((1 : ℝ), 0) (fun h => one_ne_zero (congrArg Prod.fst h))
    (fun e he => congrArg Prod.snd he)
    (σ.exists_bijective_heightChart hx (by rw [hxs, hxt]; exact ht.1.le)
      (by rw [hxs, hxt]; exact ht.2.le))
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hV.preimage Total.continuous_toAmbient).mem_nhds hxV), self_mem_nhdsWithin]
    with y hyV hyx hy
  obtain ⟨p, hp⟩ := huniq x hx hxV
  obtain ⟨p', hp'⟩ := huniq y hy.1 hyV
  have hpc : heightChart r l y.toAmbient = heightChart r l x.toAmbient := by
    refine Prod.ext (hy.2.1.trans hxt.symm :) ?_
    show Ambient.simplexChart r 1 l y.toAmbient = Ambient.simplexChart r 1 l x.toAmbient
    exact funext fun i => congrArg (fun u : ExtSimplex l => u.1 (Fin.castSucc i))
      (hy.2.2.trans hxs.symm)
  have hpp : p' = p := Subtype.ext (by
    rw [← (hq p').2.2.2.1, ← (hq p').2.1, hp', hpc, ← hp, (hq p).2.1, (hq p).2.2.2.1])
  exact hyx (hp'.symm.trans (hpp ▸ hp))

variable {m m' : ℕ}

/-- A tuple of disjoint framed one-bordisms. -/
abbrev LineTuples (m : ℕ) (k : Fin 1 → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 m
    k l

/-- One entry of a tuple, as a tuple with one entry. -/
def entry (p : LineTuples m k l) (β : Fin m) : LineTuple k l :=
  ⟨(p.1.1, fun _ => p.1.2 β), ⟨p.2.1.choose, fun _ => p.2.1.choose_spec β⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩

/-- The number of points of a sign at the middle of an entry is finite. -/
theorem finite_signedPoints_entry (p : LineTuples m k 0) (β : Fin m) (b : Bool) :
    (GraphInf.signedPoints (p.1.2 β) (middle (entry p β) (ExtSimplex.vertex 0))
      (ExtSimplex.vertex 0) b).Finite := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hfin := finite_heightSlice σ (j := 0)
    (t := middle (entry p β) (ExtSimplex.vertex 0)) (s := ExtSimplex.vertex 0)
    (by rw [hI]; exact middle_mem (entry p β) _)
  refine (hfin.image Total.toInf).subset ?_
  rw [← hG]
  rintro y ⟨hyt, hys, z, ⟨q, rfl⟩, rfl, -⟩
  exact ⟨q.1.1, ⟨q.2.1, hyt, hys⟩, rfl⟩

/-- The points of a sign of a union over a fibre of a pointed map are counted by the sum over
the fibre. -/
theorem ncard_signedPoints_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : LineTuples m k 0)
    (j : Fin m') (b : Bool) :
    (GraphInf.signedPoints ((p.gamma f).1.2 j) (middle (entry (p.gamma f) j) (ExtSimplex.vertex 0))
        (ExtSimplex.vertex 0) b).ncard =
      ∑ β : Fin m, if f β.succ = j.succ then
        (GraphInf.signedPoints (p.1.2 β) (middle (entry p β) (ExtSimplex.vertex 0))
          (ExtSimplex.vertex 0) b).ncard else 0 := by
  classical
  let s : Fin m → Set (TotalInf 1 0) := fun β => if f β.succ = j.succ then
    GraphInf.signedPoints (p.1.2 β) (middle (entry p β) (ExtSimplex.vertex 0))
      (ExtSimplex.vertex 0) b else ∅
  have hs : GraphInf.signedPoints ((p.gamma f).1.2 j)
      (middle (entry (p.gamma f) j) (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0) b = ⋃ β, s β := by
    ext y
    simp only [s, mem_iUnion]
    constructor
    · rintro ⟨hyt, hys, z, hz, hzy, hsign⟩
      obtain ⟨β, hβ, hzβ⟩ : ∃ β : Fin m, f β.succ = j.succ ∧ z ∈ p.1.2 β := by
        simpa [StableStrTuple.gamma] using hz
      exact ⟨β, by rw [if_pos hβ]; exact ⟨hyt, hys, z, hzβ, hzy, hsign⟩⟩
    · rintro ⟨β, hy⟩
      by_cases hβ : f β.succ = j.succ
      · rw [if_pos hβ] at hy
        obtain ⟨hyt, hys, z, hzβ, hzy, hsign⟩ := hy
        exact ⟨hyt, hys, z, by simpa [StableStrTuple.gamma] using ⟨β, hβ, hzβ⟩, hzy, hsign⟩
      · rw [if_neg hβ] at hy
        exact absurd hy (notMem_empty y)
  have hfin : ∀ β, (s β).Finite := fun β => by
    simp only [s]
    split_ifs
    · exact finite_signedPoints_entry p β b
    · exact finite_empty
  have hdisj : Pairwise (Function.onFun Disjoint s) := fun β β' hne => by
    simp only [Function.onFun, s]
    split_ifs
    · refine (p.2.2 hne).mono ?_ ?_ <;>
      · rintro y ⟨-, -, z, hz, hzy, -⟩
        exact ⟨z, hz, hzy⟩
    all_goals simp
  rw [hs, ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun β _ => by by_cases hβ : f β.succ = j.succ <;> simp [s, hβ]

/-- The signed count of a union over a fibre of a pointed map is the sum over the fibre. -/
theorem signedCount_entry_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : LineTuples m k 0)
    (j : Fin m') :
    signedCount (entry (p.gamma f) j) = gammaPush f (fun β => signedCount (entry p β)) j := by
  show ((GraphInf.signedPoints ((p.gamma f).1.2 j) _ _ true).ncard : ℤ) -
      (GraphInf.signedPoints ((p.gamma f).1.2 j) _ _ false).ncard =
    ∑ β : Fin m, if f β.succ = j.succ then
      ((GraphInf.signedPoints (p.1.2 β) _ _ true).ncard : ℤ) -
        (GraphInf.signedPoints (p.1.2 β) _ _ false).ncard else 0
  rw [ncard_signedPoints_gamma, ncard_signedPoints_gamma, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => by split_ifs <;> simp

/-- The signed counts of the entries, as a symmetric monoidal functor from the framed
one-bordisms to the group of integers. -/
def signedCountGamma : PBordFrGamma 1 1 ⟶ (gammaConst 1).obj (AddCommMonCat.of ℤ) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : LineTuples m (fun i => (K.unop i).len) L.unop.len =>
            fun β => signedCount ((entry p β).spatial fun _ => 0)
          naturality := fun L L' f => by
            ext p
            funext β
            exact (congrArg signedCount ((entry p β).spatial_comp _ _).symm).trans
              (signedCount_spatial_eq _ _ _) }
      naturality := fun K K' g => by
        ext L p
        funext β
        exact (congrArg signedCount
          ((entry p β).spatial_reindex _ fun i => (g.unop i).toOrderHom)).trans
          (signedCount_reindex (fun i => (g.unop i).toOrderHom) _) }
  naturality m m' f := by
    ext K L p
    funext j
    refine Eq.trans ?_ (signedCount_entry_gamma f.hom.toFun
      (StableStrTuple.spatial (fun _ => 0) p) j)
    exact (congrArg (fun q => signedCount (entry q j))
      (StableStrTuple.gamma_spatial f.hom.toFun _ p)).symm

/-- At an object the map takes the signed count. -/
theorem signedCountGamma_app_vertex
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ))) :
    (((signedCountGamma.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x :
      Fin 1 → ℤ) = fun _ => signedCount (k := fun _ => 0) x := by
  funext β
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine congrArg signedCount ?_
  have h : (fun _ : Fin 1 => (0 : Fin 1)) = id := Subsingleton.elim _ _
  exact (congrArg (StableStrTuple.spatial · (entry (k := fun _ => 0) x 0)) h).trans
    ((StableStrTuple.spatial_id _).trans (Subtype.ext (Prod.ext rfl (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl))))

end CobordismSingularities.SignedCount
