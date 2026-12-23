import Canon.Bordism.Higher.Framed
import Canon.Lemmas.CircleCore.Geometry.Lines

/-!
# The space of clusters

A cluster is a tuple of framed bordisms that avoid the lines along which they are cut, and also the
two lines of the bounding circle, all on the same sides. Clusters form a multiple simplicial space,
which maps to the framed bordisms, and their lines move to those of the bounding circle.

## Main definitions

* `AdditionalLemmas.CircleCore.Cluster`: the clusters.
* `AdditionalLemmas.CircleCore.clusters`, `AdditionalLemmas.CircleCore.clustersMap`: their space.
* `AdditionalLemmas.CircleCore.clustersContraction`: the motion of the lines.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat Set

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The two lines of the bounding circle. -/
def outerLines (l : ℕ) : IntSimplex 1 l :=
  IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Clusters**: tuples of framed bordisms that avoid their lines and those of the bounding
circle, on the same sides. -/
@[ext]
structure Cluster (m : ℕ) (k : Fin 3 → ℕ) (l : ℕ) where
  /-- The bordisms. -/
  bordism : StableStrTuple (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l
  /-- The lines before the bordisms have `side = 0`, those after them `side = 1`. -/
  side : Fin (k 0 + 1) →o Fin 2
  avoids (β) : Avoids (bordism.1.1 0) side (bordism.1.2 β)
  avoids_outer (β) : Avoids ((outerLines l).reindex side) side (bordism.1.2 β)

namespace Cluster

variable {m : ℕ} {k k' : Fin 3 → ℕ} {l l' : ℕ} (T : Cluster m k l)

/-- Clusters pull back along maps of parameters. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) : Cluster m k l' where
  bordism := T.bordism.spatial f
  side := T.side
  avoids β := (T.avoids β).spatial f
  avoids_outer β := (T.avoids_outer β).spatial f

/-- Clusters with selected cuts. -/
def reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : Cluster m k' l where
  bordism := T.bordism.reindex g
  side := T.side.comp (g 0)
  avoids β := ((T.avoids β).reindex (g 0)).mono inter_subset_left
  avoids_outer β := ((T.avoids_outer β).reindex (g 0)).mono inter_subset_left

/-- **The lines of a cluster on their way** to those of the bounding circle: at the vertices with
`c = 0` they have not moved, at those with `c = 1` they have arrived. -/
def move (c : Fin (l + 1) → ℝ) : Cluster m k l where
  bordism := ⟨(withLines T.bordism.1.1
      (IntSimplex.conv c (T.bordism.1.1 0) ((outerLines l).reindex T.side)), T.bordism.1.2), by
    obtain ⟨⟨r, h⟩, hd⟩ := T.bordism.2
    refine ⟨⟨r, fun β => ?_⟩, hd⟩
    obtain ⟨σ, hI, hG⟩ := h β
    have h₀ := T.avoids β
    have h₁ := (T.avoids β).conv (T.avoids_outer β) c
    rw [← hG, ← hI] at h₀ h₁
    obtain ⟨τ, hτ, hτ'⟩ := exists_withLines σ h₀ h₁
    exact ⟨τ, hτ.trans (by rw [hI]), hτ'.trans hG⟩⟩
  side := T.side
  avoids β := (T.avoids β).conv (T.avoids_outer β) c
  avoids_outer := T.avoids_outer

theorem move_spatial (c : Fin (l + 1) → ℝ) (f : Fin (l' + 1) → Fin (l + 1)) :
    (T.move c).spatial f = (T.spatial f).move (c ∘ f) :=
  Cluster.ext (Subtype.ext (Prod.ext (funext (Fin.cases
    ((IntSimplex.conv_spatial f c _ _).trans rfl) fun _ => rfl)) rfl)) rfl

theorem move_reindex (c : Fin (l + 1) → ℝ) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (T.move c).reindex g = (T.reindex g).move c :=
  Cluster.ext (Subtype.ext (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) (funext fun β => by
    refine Set.ext fun z => and_congr_right fun hz => ?_
    change (∀ i : Fin 3, _ ∧ _) ↔ ∀ i : Fin 3, _ ∧ _
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ (n := 2)]
    exact and_congr_left fun _ => (((T.move c).avoids β).lt_and_lt_iff hz _ _).trans
      ((T.avoids β).lt_and_lt_iff hz _ _).symm))) rfl

variable {T} in
/-- Where the lines have not moved. -/
theorem move_eq_self {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) : T.move c = T :=
  Cluster.ext (Subtype.ext (Prod.ext (funext (Fin.cases (IntSimplex.conv_eq_left hc _ _)
    fun _ => rfl)) rfl)) rfl

variable {T} in
/-- Where the lines have arrived, they do not matter any more. -/
theorem move_congr {T' : Cluster m k l} {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1)
    (hs : T.side = T'.side) (hI : ∀ i : Fin 2, T.bordism.1.1 i.succ = T'.bordism.1.1 i.succ)
    (hG : T.bordism.1.2 = T'.bordism.1.2) : T.move c = T'.move c :=
  Cluster.ext (Subtype.ext (Prod.ext (funext (Fin.cases ((IntSimplex.conv_eq_right hc _ _).trans
    ((congrArg ((outerLines l).reindex ·) hs).trans (IntSimplex.conv_eq_right hc _ _).symm)) hI))
      hG)) hs

end Cluster

variable (m : ℕ)

/-- The multiple simplicial space of clusters. -/
def clusters : NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj L := Cluster m (fun i => (K.unop i).len) L.unop.len
      map f := TypeCat.ofHom (Cluster.spatial · f.unop.toOrderHom)
      map_id L := by
        ext T : 3
        exact Cluster.ext (StableStrTuple.spatial_id _) rfl
      map_comp f g := by
        ext T : 3
        exact Cluster.ext (StableStrTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom
          T.bordism) rfl }
  map g := { app L := TypeCat.ofHom (Cluster.reindex · fun i => (g.unop i).toOrderHom) }
  map_id K := by
    ext L T : 4
    exact Cluster.ext (StableStrTuple.reindex_id _) rfl
  map_comp g h := by
    ext L T : 4
    exact Cluster.ext (StableStrTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) T.bordism).symm rfl

/-- Clusters as framed bordisms. -/
def clustersMap : clusters m ⟶ (PBordFrGamma 3 3).obj m where
  app K := { app L := TypeCat.ofHom Cluster.bordism }

/-- The lines of clusters move to those of the bounding circle. -/
def clustersContraction : clusters m ⋙ tensorRight Δ[1] ⟶ clusters m where
  app K :=
    { app L := TypeCat.ofHom fun p => Cluster.move p.1
        fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)
      naturality L L' f := by
        ext p : 3
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
        exact (Cluster.move_spatial p.1
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
          f.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L p : 4
    exact (Cluster.move_reindex p.1 _ fun i => (g.unop i).toOrderHom).symm

theorem ι₀_clustersContraction (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (clustersContraction m).app K = 𝟙 _ := by
  ext L T
  exact Cluster.move_eq_self (T := T) (c := fun j => (((SSet.stdSimplex.objEquiv
    (SSet.ι₀.app L T).2).toOrderHom j : ℕ) : ℝ)) fun j => Nat.cast_zero

end AdditionalLemmas.CircleCore

end
