import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.MonoidalFun
import Mathlib.Topology.Connected.Basic

/-!
# The noncompact part of the two-dimensional bordism category

A 2-morphism `Σ : B → B'` of the fully extended two-dimensional bordisms belongs to the
noncompact part when each connected component of `Σ` meets its source `B`.  In the model of
Calaque and Scheimbauer the direction `0` composes 1-morphisms and the direction `1` composes
2-morphisms, and the source of a 2-morphism is its part over the lower interval of the direction
`1`.  A simplex of a level cuts a family of surfaces into cells, one for every parameter and
every pair of cuts in each direction; it belongs to the noncompact part when every connected
component of every such cell reaches the lower cut of the direction `1`.

The condition is put on bordisms with any `(X, E)`-structure; the framed bordisms and the
oriented ones are special cases.

## Main definitions

* `CobordismProgram.IsNoncompactTuple p`: the condition on a simplex of the tuples of bordisms.
* `CobordismProgram.PBordStrNcGamma F E`: the noncompact part of the `Γ`-object of bordisms
  with an `(X, E)`-structure, with `PBordStrNcGamma.inclusion F E`.
* `CobordismProgram.PBordFrNcGamma`: the noncompact part of the 2-framed bordisms, with its
  point `PBordFrNcGamma.point` and evaluation `PBordFrNcGamma.evalPoint C` there.
-/

open CategoryTheory Opposite Bundle HigherCat HigherBord

namespace CobordismProgram

noncomputable section

section Tuples

variable {l l' m m' : ℕ} {k k' : Fin 2 → ℕ}
variable {X : Type} {F : Type} {E : X → Type}

/-- The part over the parameter `s` and inside the open box spanned by the intervals with the
indices `lo` to `hi` of the manifold under a subset `G` of the graph space: a subset of
`ℝ^∞ × ℝ^2`. -/
def cellFibre (I : ∀ i, IntSimplex (k i) l) (G : Set (GraphInf F E 2 l)) (s : ExtSimplex l)
    (lo hi : ∀ i, Fin (k i + 1)) : Set ((ℕ → ℝ) × (Fin 2 → ℝ)) :=
  {p | (p.1, p.2, s) ∈ GraphInf.support F E G ∧
    ∀ i, (I i).a (lo i) s < p.2 i ∧ p.2 i < (I i).b (hi i) s}

/-- Every connected component of every cell of the family under `G` reaches the lower cut of
the direction `1`: for every parameter `s` and indices `lo ≤ hi` in both directions, each point
of the cell is in the connected component of a point whose coordinate in the direction `1` is
at most the right end of the lower interval. -/
def ReachesSource (I : ∀ i, IntSimplex (k i) l) (G : Set (GraphInf F E 2 l)) : Prop :=
  ∀ (s : ExtSimplex l) (lo hi : ∀ i, Fin (k i + 1)), (∀ i, lo i ≤ hi i) →
    ∀ p ∈ cellFibre I G s lo hi, ∃ q ∈ connectedComponentIn (cellFibre I G s lo hi) p,
      q.2 1 ≤ (I 1).b (lo 1) s

/-- The cells of the preimage of a family along a map of extended simplices are cells of the
family. -/
theorem cellFibre_spatial (f : Fin (l' + 1) → Fin (l + 1)) (I : ∀ i, IntSimplex (k i) l)
    (G : Set (GraphInf F E 2 l)) (s : ExtSimplex l') (lo hi : ∀ i, Fin (k i + 1)) :
    cellFibre (fun i => (I i).spatial f) (GraphInf.map f ⁻¹' G) s lo hi =
      cellFibre I G (ExtSimplex.map f s) lo hi := by
  ext p
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨z, hz, h⟩
    exact ⟨GraphInf.map f z, hz, (congrArg (TotalInf.map f) h :)⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨((((p.1, p.2, s) : TotalInf 2 l'), z.1.2), z.2), ?_, rfl⟩
    have : GraphInf.map f ((((p.1, p.2, s) : TotalInf 2 l'), z.1.2), z.2) = z :=
      Prod.ext (Prod.ext h.symm rfl) rfl
    exact (congrArg (· ∈ G) this).mpr hz

/-- The cells of the part of a family over selected intervals are cells of the family. -/
theorem cellFibre_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (I : ∀ i, IntSimplex (k i) l) (G : Set (GraphInf F E 2 l)) (s : ExtSimplex l)
    (lo hi : ∀ i, Fin (k' i + 1)) :
    cellFibre (fun i => (I i).reindex (g i))
        (G ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)}) s lo hi =
      cellFibre I G s (fun i => g i (lo i)) (fun i => g i (hi i)) := by
  ext p
  refine ⟨fun ⟨⟨z, hz, h⟩, hp⟩ => ⟨⟨z, hz.1, h⟩, hp⟩, fun ⟨⟨z, hz, h⟩, hp⟩ => ?_⟩
  refine ⟨⟨z, ⟨hz, ?_⟩, h⟩, hp⟩
  have h' : z.1.1.2 = (p.2, s) := congrArg Prod.snd h
  show z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)
  rw [h']
  intro i
  exact ⟨lt_of_le_of_lt ((I i).a_mono _ _ ((g i).monotone (Fin.zero_le _)) s) (hp i).1,
    lt_of_lt_of_le (hp i).2 ((I i).b_mono _ _ ((g i).monotone (Fin.le_last _)) s)⟩

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- An `l`-simplex of the level `k` of the tuples of disjoint two-dimensional bordisms with an
`(X, E)`-structure belongs to the noncompact part when, in each of its entries, every connected
component of every cell reaches the source of that cell. -/
def IsNoncompactTuple (p : StableStrTuple F E 2 2 m k l) : Prop :=
  ∀ β, ReachesSource p.1.1 (p.1.2 β)

/-- The spatial structure maps keep the noncompact part. -/
theorem IsNoncompactTuple.spatial {p : StableStrTuple F E 2 2 m k l} (hp : IsNoncompactTuple p)
    (f : Fin (l' + 1) → Fin (l + 1)) : IsNoncompactTuple (p.spatial f) := by
  intro β s lo hi hle x hx
  change x ∈ cellFibre (fun i => (p.1.1 i).spatial f) (GraphInf.map f ⁻¹' p.1.2 β) s lo hi at hx
  change ∃ q ∈ connectedComponentIn
    (cellFibre (fun i => (p.1.1 i).spatial f) (GraphInf.map f ⁻¹' p.1.2 β) s lo hi) x, _
  rw [cellFibre_spatial] at hx ⊢
  exact hp β _ lo hi hle x hx

/-- The simplicial structure maps keep the noncompact part. -/
theorem IsNoncompactTuple.reindex {p : StableStrTuple F E 2 2 m k l} (hp : IsNoncompactTuple p)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : IsNoncompactTuple (p.reindex g) := by
  intro β s lo hi hle x hx
  change x ∈ cellFibre (fun i => (p.1.1 i).reindex (g i))
    (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}) s lo hi at hx
  change ∃ q ∈ connectedComponentIn (cellFibre (fun i => (p.1.1 i).reindex (g i))
    (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}) s lo hi) x, _
  rw [cellFibre_reindex] at hx ⊢
  exact hp β s _ _ (fun i => (g i).monotone (hle i)) x hx

/-- The maps of pointed sets keep the noncompact part: a component of an entry lies in a
component of the union. -/
theorem IsNoncompactTuple.gamma {p : StableStrTuple F E 2 2 m k l} (hp : IsNoncompactTuple p)
    (f : Fin (m + 1) → Fin (m' + 1)) : IsNoncompactTuple (p.gamma f) := by
  intro j s lo hi hle x hx
  obtain ⟨⟨z, hz, hzx⟩, hbox⟩ := hx
  obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨hβ, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨q, hq, hq'⟩ := hp β s lo hi hle x ⟨⟨z, hz, hzx⟩, hbox⟩
  refine ⟨q, connectedComponentIn_mono x ?_ hq, hq'⟩
  exact fun y ⟨⟨w, hw, hwy⟩, hy⟩ =>
    ⟨⟨w, Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨hβ, hw⟩⟩, hwy⟩, hy⟩

/-- A simplex of a level with a single interval in the direction `1` belongs to the noncompact
part: an object or a 1-morphism. -/
theorem isNoncompactTuple_of_eq_zero (hk : k 1 = 0) (p : StableStrTuple F E 2 2 m k l) :
    IsNoncompactTuple p := by
  intro β s lo hi _ x hx
  refine ⟨x, mem_connectedComponentIn hx, ?_⟩
  have : hi 1 = lo 1 := Fin.ext (by omega)
  exact this ▸ (hx.2 1).2.le

variable (F E) in
/-- An `l`-simplex of the level `k` of the `m`-tuples of disjoint bordisms in the noncompact
part. -/
def StableNcTuple (m : ℕ) (k : Fin 2 → ℕ) (l : ℕ) : Type :=
  {p : StableStrTuple F E 2 2 m k l // IsNoncompactTuple p}

end Tuples

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The bisimplicial space of the `m`-tuples of disjoint bordisms in the noncompact part. -/
def PBordStrNcTuples (m : ℕ) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableNcTuple F E m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom fun p => ⟨p.1.spatial f.unop.toOrderHom, p.2.spatial _⟩
      map_id := fun L => by
        ext p : 3
        exact Subtype.ext (StableStrTuple.spatial_id p.1)
      map_comp := fun f g => by
        ext p : 3
        exact Subtype.ext
          (StableStrTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p.1) }
  map g :=
    { app := fun L => TypeCat.ofHom fun p =>
        ⟨p.1.reindex fun i => (g.unop i).toOrderHom, p.2.reindex _⟩
      naturality := fun L L' f => by
        ext p : 3
        exact Subtype.ext (StableStrTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p.1).symm }
  map_id K := by
    ext L p : 4
    exact Subtype.ext (StableStrTuple.reindex_id p.1)
  map_comp g h := by
    ext L p : 4
    exact Subtype.ext (StableStrTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p.1).symm

/-- The noncompact part of the `Γ`-object of two-dimensional fully extended bordisms with an
`(X, E)`-structure: all objects and all 1-morphisms, and those 2-morphisms from `B` to `B'` in
which every connected component meets `B`.  A simplex of a level belongs to it when, in each
entry, for every parameter and every pair of cuts in each of the two directions, every connected
component of the surface over the open box between these cuts has a point in the lower interval
of the direction `1`, where the source of this 2-morphism lies.  The structure maps are the
restrictions of those of `PBordStrGamma F E 2 2`.

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: the source's oriented definition for any (X, E)-structure; the direction 0 composes 1-morphisms, the direction 1 composes 2-morphisms with the source at the lower cut; the condition is asked of every cell between two cuts in either direction, all of them being 2-morphisms of the part. -/
def PBordStrNcGamma : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordStrNcTuples F E m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => ⟨p.1.gamma f.hom.toFun, p.2.gamma _⟩
          naturality := fun L L' e => by
            ext p : 3
            exact Subtype.ext
              (StableStrTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p.1) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext
          (StableStrTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p.1) }
  map_id m := by
    ext K L p : 6
    exact Subtype.ext (StableStrTuple.gamma_id p.1)
  map_comp f g := by
    ext K L p : 6
    exact Subtype.ext
      (StableStrTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p.1)

/-- The inclusion of the noncompact part into the bordisms with an `(X, E)`-structure. -/
def PBordStrNcGamma.inclusion : PBordStrNcGamma F E ⟶ PBordStrGamma F E 2 2 where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom Subtype.val
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

section Framed

/-- The noncompact part of the `Γ`-object of 2-framed bordisms: the noncompact part for the
structure of a point with the trivial bundle with fibre `ℝ^2`, as for `PBordFrGamma`.  It has all
objects and 1-morphisms of the 2-framed bordisms and the 2-morphisms `Σ : B → B'` in which every
connected component meets `B`.

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: the framed form of the source's oriented Definition 4.2.10; the 2-morphisms' source is the cut at the lower interval of the direction 1. -/
def PBordFrNcGamma : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))

/-- The inclusion of the noncompact part into the 2-framed bordisms. -/
def PBordFrNcGamma.inclusion : PBordFrNcGamma ⟶ PBordFrGamma 2 2 :=
  PBordStrNcGamma.inclusion _ _

/-- The standard framed point as an object of the noncompact part of the 2-framed bordisms:
the point `PBordFrGamma.point 2`, which, being an object, lies in it.

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: the standard framing is the identity of ℝ^2 on the open unit square, as for `PBordFrGamma.point`. -/
def PBordFrNcGamma.point :
    NUpleSimplicialSpace.Obj (PBordFrNcGamma.obj (1 : ℕ)) :=
  ⟨PBordFrGamma.point 2, isNoncompactTuple_of_eq_zero rfl (PBordFrGamma.point 2)⟩

/-- Evaluation at the standard framed point of the symmetric monoidal functors from the
noncompact part of the 2-framed bordisms to `C`, as a map from the space of these functors to
the space of objects of `C`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: the evaluation Z ↦ Z(∗) of p.43 on 2-framed theories, with the noncompact part as domain in place of all framed bordisms: the framed form of the evaluation in Theorem 4.2.11, not the oriented one, whose value carries Calabi–Yau data; framed, (2) of that theorem is a property of the value, so the object alone is the value; on spaces of objects (levels (0, 0)); C is a small Γ-object. -/
def PBordFrNcGamma.evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (symmMonoidalFun PBordFrNcGamma C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C PBordFrNcGamma.point

end Framed

end

end CobordismProgram
