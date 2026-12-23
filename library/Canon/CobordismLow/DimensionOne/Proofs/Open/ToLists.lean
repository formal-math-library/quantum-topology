import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.CobordismLow.DimensionOne.Proofs.Open.Constancy

/-!
# From the open bordisms to the lists

An open framed bordism goes to the family of the lists of its crossings with the centres, and a
simplex of open bordisms to the families at its vertices with the renamings given by the sections
of crossings.  This is strictly natural, so a map of diagrams from the open bordisms to the nerves
of the groupoids of families.

## Main definitions

* `CobordismLow.DimensionOne.crossingFamily`: the family of lists of crossings over a parameter.
* `CobordismLow.DimensionOne.crossingHom`: the renaming between two parameters.
* `CobordismLow.DimensionOne.crossingArrows`: the composable arrows of a simplex.
* `CobordismLow.DimensionOne.toListBord`: the map of diagrams.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

section Family

variable {σ : BordismFamily 1 m k a.len} (hσ : HasNoCompactPiece σ) (φ : Framing σ.total)
  (s t u : Canon.TopologicalSimplex a.len)

/-- The family of lists of the crossings over a parameter, in the order of the framing. -/
noncomputable def crossingFamily : Lists.Family m (k 0) :=
  (hσ.isPrecedence (φ := φ) (s := s)).family

/-- The crossings of the family are the named crossings. -/
theorem mem_points_crossingFamily {p : Lists.Pt (k 0)} :
    p ∈ (crossingFamily hσ φ s).points ↔ IsCrossing σ φ s p :=
  (hσ.isPrecedence (φ := φ) (s := s)).mem_points_family.trans (mem_crossingPts σ φ s)

/-- The lists of the family are the sorted classes of crossings of one label. -/
theorem mem_lists_crossingFamily {β : Fin m} {l : List (Lists.Pt (k 0))} :
    l ∈ (crossingFamily hσ φ s).lists β ↔
      Lists.IsClass (crossingPts σ φ s) (Before σ φ s) l ∧ ∀ p ∈ l, crossingLab σ s p = some β :=
  (hσ.isPrecedence (φ := φ) (s := s)).mem_lists_family

/-- Transport carries lists to lists. -/
theorem map_transportPt_mem_lists {β : Fin m} {l : List (Lists.Pt (k 0))}
    (hl : l ∈ (crossingFamily hσ φ s).lists β) :
    l.map (transportPt σ φ s t) ∈ (crossingFamily hσ φ t).lists β := by
  rw [mem_lists_crossingFamily] at hl ⊢
  obtain ⟨⟨hne, hP, hpw, hclosed⟩, hβ⟩ := hl
  have hP' : ∀ {p}, p ∈ l → IsCrossing σ φ s p := fun {p} hp => (mem_crossingPts σ φ s).1 (hP p hp)
  refine ⟨⟨by simpa using hne, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ hmap
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmap
    exact (mem_crossingPts σ φ t).2 (hP' hp).transportPt
  · rw [List.pairwise_map]
    exact hpw.imp_of_mem fun {p q} hp hq hpq =>
      (before_transportPt_iff hσ t (hP' hp) (hP' hq)).2 hpq
  · rintro _ hmap q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmap
    have hqc : IsCrossing σ φ t q := hq.elim (fun e => e.2.1) fun e => e.1
    have hq' := hqc.transportPt (t := s)
    have e : transportPt σ φ s t (transportPt σ φ t s q) = q := by
      rw [hqc.transportPt_trans, transportPt_self]
    refine List.mem_map.2 ⟨transportPt σ φ t s q, hclosed p hp _ ?_, e⟩
    rw [← before_transportPt_iff hσ t (hP' hp) hq', ← before_transportPt_iff hσ t hq' (hP' hp), e]
    exact hq
  · rintro _ hmap
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmap
    rw [(hP' hp).crossingLab_transportPt]
    exact hβ p hp

/-- The renaming of the crossings over one parameter to those over another along the sections. -/
noncomputable def crossingHom : crossingFamily hσ φ s ⟶ crossingFamily hσ φ t where
  toFun := transportPt σ φ s t
  mark_eq := transportPt_mark
  outside p hp := dif_neg fun h => hp ((mem_points_crossingFamily hσ φ s).2 h)
  image_lists β := by
    refine Set.Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨l, hl, rfl⟩
      exact Finset.mem_coe.2 (map_transportPt_mem_lists hσ φ s t (Finset.mem_coe.1 hl))
    · refine ⟨c.map (transportPt σ φ t s),
        Finset.mem_coe.2 (map_transportPt_mem_lists hσ φ t s (Finset.mem_coe.1 hc)), ?_⟩
      rw [List.map_map]
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id c)
      have hpc := (mem_points_crossingFamily hσ φ t).1
        (Lists.Family.mem_points (Finset.mem_coe.1 hc) hp)
      simp [hpc.transportPt_trans, transportPt_self]
  injOn p hp q hq e := by
    have := congrArg (transportPt σ φ t s) e
    rwa [((mem_points_crossingFamily hσ φ s).1 hp).transportPt_trans,
      ((mem_points_crossingFamily hσ φ s).1 hq).transportPt_trans, transportPt_self,
      transportPt_self] at this

/-- The renaming from a parameter to itself is the identity. -/
theorem crossingHom_self : crossingHom hσ φ s s = 𝟙 (crossingFamily hσ φ s) :=
  Lists.Family.hom_ext fun p _ => transportPt_self p

/-- The renamings compose. -/
theorem crossingHom_comp :
    crossingHom hσ φ s t ≫ crossingHom hσ φ t u = crossingHom hσ φ s u :=
  Lists.Family.hom_ext fun _ hp => (Lists.Family.toFun_comp _ _ hp).trans
    (((mem_points_crossingFamily hσ φ s).1 hp).transportPt_trans u)

/-- The composable arrows of families at the vertices of the simplex. -/
noncomputable def crossingArrows : ComposableArrows (Lists.Family m (k 0)) a.len where
  obj i := crossingFamily hσ φ (stdSimplex.vertex i)
  map {i j} _ := crossingHom hσ φ (stdSimplex.vertex i) (stdSimplex.vertex j)
  map_id _ := crossingHom_self hσ φ _
  map_comp _ _ := (crossingHom_comp hσ φ _ _ _).symm

end Family

/-- The affine map of simplices sends vertices to vertices. -/
theorem map_vertex (f : a ⟶ b) (i : Fin (a.len + 1)) :
    Canon.TopologicalSimplex.map f (stdSimplex.vertex i) =
      stdSimplex.vertex (f.toOrderHom i) :=
  stdSimplex.map_vertex _ i

/-- The arrows of a reindexed family are the arrows at the images of the vertices, pulled along
the maps of labels and of levels. -/
theorem crossingArrows_reindex {σ : StructuredFamily (framingStructure 1) m k b}
    (hσ : HasNoCompactPiece σ.1) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    crossingArrows (σ := (σ.reindex φ g f).1) (hσ.reindex φ g f) (σ.reindex φ g f).2 =
      (crossingArrows hσ σ.2).whiskerLeft f.toOrderHom.monotone.functor ⋙
        Lists.pullFunctor φ (g 0) := by
  have hobj : ∀ i, crossingFamily (σ := σ.1.reindex φ g f) (hσ.reindex φ g f)
      (Framing.pull (σ.1.isOpenPullback_reindex φ g f) σ.2) (stdSimplex.vertex i) =
      (crossingFamily hσ σ.2 (stdSimplex.vertex (f.toOrderHom i))).pull φ (g 0) := fun i => by
    rw [← map_vertex f i]
    exact family_reindex hσ
  refine CategoryTheory.Functor.ext hobj fun i j h => Lists.Family.hom_ext fun q hq => ?_
  refine Eq.trans ?_ (Lists.Family.toFun_eqToHom_comp _ _ _ _).symm
  have hqc : IsCrossing (σ.1.reindex φ g f)
      (Framing.pull (σ.1.isOpenPullback_reindex φ g f) σ.2) (stdSimplex.vertex i) q :=
    (mem_points_crossingFamily (hσ.reindex φ g f) _ _).1 hq
  refine Eq.trans ?_ (Lists.toFun_pullFunctor_map _ (hobj i ▸ hq)).symm
  change transportPt (σ.1.reindex φ g f) (Framing.pull (σ.1.isOpenPullback_reindex φ g f) σ.2)
      (stdSimplex.vertex i) (stdSimplex.vertex j) q =
    Lists.Family.pullFun (g 0) (transportPt σ.1 σ.2 (stdSimplex.vertex (f.toOrderHom i))
      (stdSimplex.vertex (f.toOrderHom j))) q
  refine Prod.ext (transportPt_mark q) ?_
  have := oldCrossing_transportPt σ.1 σ.2 φ g f (stdSimplex.vertex i) (stdSimplex.vertex j) hqc
  rw [map_vertex, map_vertex] at this
  exact (congrArg Prod.snd this :)

/-- The lists of crossings: a map of diagrams from the open bordisms to the nerves of the
groupoids of families. -/
noncomputable def toListBord : openBord ⟶ Lists.listsDiagram where
  app d :=
    { app := fun L => ↾fun σ => crossingArrows (σ := σ.1.1) σ.2 σ.1.2
      naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun σ => by
        refine (crossingArrows_reindex (σ := σ.1) σ.2 some (fun _ => OrderHom.id) f.unop).trans ?_
        rw [Lists.pullFunctor_id]
        rfl }
  naturality {d d'} u := by
    ext L σ
    have e₁ := crossingArrows_reindex (σ := σ.1) (k' := fun i => (d.2.unop i).len) σ.2
      (Lists.labelMap u.1)
      (fun i => (OrderHom.id : Fin ((d.2.unop i).len + 1) →o _)) (𝟙 _)
    have e₂ := crossingArrows_reindex (σ := σ.1.reindex (k' := fun i => (d.2.unop i).len)
      (Lists.labelMap u.1)
      (fun i => (OrderHom.id : Fin ((d.2.unop i).len + 1) →o _)) (𝟙 _))
      (σ.2.reindex _ _ _) some (k' := fun i => (d'.2.unop i).len)
      (fun i => (u.2.unop i).toOrderHom) (𝟙 _)
    refine e₂.trans ?_
    rw [e₁]
    have e₃ := Lists.pullFunctor_comp (Lists.labelMap u.1) some
      (OrderHom.id : Fin ((d.2.unop 0).len + 1) →o _) (u.2.unop 0).toOrderHom
    rw [show (fun β => (Lists.labelMap u.1 β).bind some) = Lists.labelMap u.1 from
      funext fun β => by cases Lists.labelMap u.1 β <;> rfl] at e₃
    exact congrArg (fun G => crossingArrows (σ := σ.1.1) σ.2 σ.1.2 ⋙ G) e₃.symm

end CobordismLow.DimensionOne
