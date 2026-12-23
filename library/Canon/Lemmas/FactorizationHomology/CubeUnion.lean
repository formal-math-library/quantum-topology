import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.RectilinearFamilies

/-!
# Disjoint union is the tensor product of the families of unions of cubes

For unions of `k i` cubes and a map of pointed sets `α`, the morphism to the family of the
unions of the cubes over the points of the target, which renames the cubes, is strictly
coCartesian.  So the structure map of the families of unions of cubes has a coCartesian lift of
every edge.

## Main definitions and results

* `FactorizationHomology.Emb1.glueCubes`: embeddings of unions of cubes with disjoint images, as
  one embedding of the union of all cubes.
* `FactorizationHomology.RectFam.unionHom`: the morphism to the unions.
* `FactorizationHomology.RectFam.isCoCartesianEdge_unionHom`.
* `FactorizationHomology.exists_isCoCartesianEdge_cubeFamilies`: the coCartesian lifts.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology InfinityCat
open scoped Classical

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace Emb1

section Glue

variable {I : Type*} {k : I → ℕ} {N : ℕ} (e : (Σ i, Fin (k i)) ≃ Fin N) {Q : Piece n}
  (g : ∀ i, Emb1 (Sum.inl (k i) : Piece n) Q)
  (hg : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).map) (Set.range (g i').map))

/-- The renaming of the cubes of one union as cubes of the union of all. -/
def inclCubes (i : I) : Emb1 (Sum.inl (k i) : Piece n) (Sum.inl N) :=
  ⟨((⟨fun p => (e ⟨i, p.1⟩, p.2),
      ((continuous_of_discreteTopology (f := fun c : Fin (k i) => e ⟨i, c⟩)).comp
        continuous_fst).prodMk continuous_snd⟩ :
        C(Fin (k i) × Cube n, Fin N × Cube n)), 1),
    (isRectPair_iff.2 ⟨fun p q h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (eq_of_heq (Sigma.mk.inj (e.injective h1)).2) h2,
      fun c => ⟨e ⟨i, c⟩, RectMap.one, fun y =>
        ⟨Prod.ext rfl (RectMap.apply_one y).symm, fun _ => (RectMap.twist_one _).symm⟩⟩⟩ :
      IsRectPair _ _).isEmb1⟩

theorem isRect_inclCubes (i : I) : (inclCubes (n := n) e i).IsRect :=
  isRectPair_iff.2 ⟨(inclCubes (n := n) e i).injective_map, fun c => ⟨e ⟨i, c⟩, RectMap.one,
    fun y => ⟨Prod.ext rfl (RectMap.apply_one y).symm, fun _ => (RectMap.twist_one _).symm⟩⟩⟩

theorem inclCubes_map_apply (i : I) (c : Fin (k i)) (y : Cube n) :
    (inclCubes e i).map (c, y) = (e ⟨i, c⟩, y) := rfl

/-- The map of points of the glued embedding. -/
def glueMap : C(Fin N × Cube n, Q.pts) :=
  ⟨fun p => (g (e.symm p.1).1).map ((e.symm p.1).2, p.2),
    continuous_prod_of_discrete_left.2 fun c =>
      (g (e.symm c).1).map.continuous.comp
        ((continuous_const (y := (e.symm c).2)).prodMk continuous_id)⟩

/-- The paths of the glued embedding. -/
def gluePath : C((Fin N × Cube n) × unitInterval, GLn n) :=
  ⟨fun p => (g (e.symm p.1.1).1).path (((e.symm p.1.1).2, p.1.2), p.2), by
    have h : Continuous fun q : Fin N × (Cube n × unitInterval) =>
        (g (e.symm q.1).1).path (((e.symm q.1).2, q.2.1), q.2.2) :=
      continuous_prod_of_discrete_left.2 fun c => (g (e.symm c).1).path.continuous.comp
        (((continuous_const (y := (e.symm c).2)).prodMk continuous_fst).prodMk continuous_snd)
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

include hg in
theorem injective_glueMap : Function.Injective (glueMap e g) := by
  have key : ∀ (z z' : Σ i, Fin (k i)) (y y' : Cube n),
      (g z.1).map (z.2, y) = (g z'.1).map (z'.2, y') → z = z' ∧ y = y' := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ y y' h
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hg i i' hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((g i).injective_map h)
    exact ⟨congrArg (Sigma.mk i) h1, h2⟩
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  obtain ⟨h1, h2⟩ := key (e.symm c) (e.symm c') y y' h
  exact Prod.ext (e.symm.injective h1) h2

include hg in
theorem isEmb1_glue : IsEmb1 (Sum.inl N) Q (glueMap e g) (gluePath e g) := by
  refine isEmb1_inl_iff.2 ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (glueMap e g).continuous (injective_glueMap e g hg)
    (isOpenMap_prod_of_discrete_left.2 fun c => ?_), fun p => ?_, fun c => ?_⟩
  · exact (g (e.symm c).1).isOpenEmbedding_map.isOpenMap.comp
      (isOpenMap_prod_of_discrete_left.1 IsOpenMap.id (e.symm c).2)
  · exact (isEmb1_inl_iff.1 (g (e.symm p.1).1).2).2.1 _
  · exact (isEmb1_inl_iff.1 (g (e.symm c).1).2).2.2 (e.symm c).2

/-- Embeddings of unions of cubes with disjoint images as one embedding of the union of all
their cubes. -/
def glueCubes : Emb1 (Sum.inl N : Piece n) Q :=
  ⟨(glueMap e g, gluePath e g), isEmb1_glue e g hg⟩

theorem range_glueCubes :
    Set.range (glueCubes e g hg).map = ⋃ i, Set.range (g i).map := by
  ext x
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨c, y⟩, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨i, ⟨a, y⟩, rfl⟩
    refine ⟨(e ⟨i, a⟩, y), ?_⟩
    change (g (e.symm (e ⟨i, a⟩)).1).map ((e.symm (e ⟨i, a⟩)).2, y) = _
    rw [Equiv.symm_apply_apply]

theorem glueCubes_comp_inclCubes (i : I) : (glueCubes e g hg).comp (inclCubes e i) = g i := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun q => ?_)
  · change (g (e.symm (e ⟨i, p.1⟩)).1).map ((e.symm (e ⟨i, p.1⟩)).2, p.2) = _
    rw [Equiv.symm_apply_apply]
  · obtain ⟨p, t⟩ := q
    rw [Emb1.comp_path_apply]
    change (g (e.symm (e ⟨i, p.1⟩)).1).path (((e.symm (e ⟨i, p.1⟩)).2, p.2), t) * 1 = _
    rw [Equiv.symm_apply_apply, mul_one]

theorem eq_glueCubes (ε : Emb1 (Sum.inl N : Piece n) Q)
    (h : ∀ i, ε.comp (inclCubes e i) = g i) : ε = glueCubes e g hg := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun q => ?_)
  · obtain ⟨c, y⟩ := p
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
    refine (DFunLike.congr_fun (congrArg Emb1.map (h i)) (a, y)).trans ?_
    exact (DFunLike.congr_fun (congrArg Emb1.map (glueCubes_comp_inclCubes e g hg i)) (a, y)).symm
  · obtain ⟨⟨c, y⟩, t⟩ := q
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
    have h1 := DFunLike.congr_fun (congrArg Emb1.path (h i)) ((a, y), t)
    rw [Emb1.comp_path_apply] at h1
    change ε.path ((e ⟨i, a⟩, y), t) * 1 = _ at h1
    rw [mul_one] at h1
    rw [h1]
    change _ = (g (e.symm (e ⟨i, a⟩)).1).path (((e.symm (e ⟨i, a⟩)).2, y), t)
    rw [Equiv.symm_apply_apply]

theorem isRect_glueCubes {l : ℕ} (g : ∀ i, Emb1 (Sum.inl (k i) : Piece n) (Sum.inl l))
    (hg : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).map) (Set.range (g i').map))
    (hr : ∀ i, (g i).IsRect) : (glueCubes e g hg).IsRect :=
  isRectPair_iff.2 ⟨injective_glueMap e g hg, fun c => by
    obtain ⟨-, h⟩ := isRectPair_iff.1 (hr (e.symm c).1)
    exact h (e.symm c).2⟩

theorem continuous_glueCubes {T : Type*} [TopologicalSpace T]
    (g : T → ∀ i, Emb1 (Sum.inl (k i) : Piece n) Q)
    (hg : ∀ t i i', i ≠ i' → Disjoint (Set.range (g t i).map) (Set.range (g t i').map))
    (hc : ∀ i, Continuous fun t => g t i) :
    Continuous fun t => glueCubes e (g t) (hg t) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q : (T × Cube n) × Fin N =>
        (g q.1.1 (e.symm q.2).1).map ((e.symm q.2).2, q.1.2) :=
      continuous_prod_of_discrete_right.2 fun c => continuous_eval.comp
        ((((Emb1.continuous_map _ _).comp (hc (e.symm c).1)).comp continuous_fst).prodMk
          ((continuous_const (y := (e.symm c).2)).prodMk continuous_snd))
    exact h.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q : (T × (Cube n × unitInterval)) × Fin N =>
        (g q.1.1 (e.symm q.2).1).path (((e.symm q.2).2, q.1.2.1), q.1.2.2) :=
      continuous_prod_of_discrete_right.2 fun c => continuous_eval.comp
        ((((Emb1.continuous_path _ _).comp (hc (e.symm c).1)).comp continuous_fst).prodMk
          (((continuous_const (y := (e.symm c).2)).prodMk
            (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))
    exact h.comp ((continuous_fst.prodMk ((continuous_snd.comp (continuous_fst.comp
      continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))

end Glue

end Emb1

namespace RectFam

/-- A simplex of morphisms lies over `β` exactly when each of its morphisms has index map
`β`. -/
theorem over_index_iff {a b : RectFam.{w} n}
    (β : (index.{w} n).obj a ⟶ (index.{w} n).obj b) {d : SimplexCategoryᵒᵖ}
    (x : (SimplicialCategory.sHom a b).obj d) :
    CoherentNerve.Over (index.{w} n) β x ↔
      ∀ t, FrFam.Hom.index (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x t).1 = β := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (index.{w} n).map ((SimplicialCategory.homEquiv' a b).symm
        ((SimplicialCategory.sHom a b).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      FrFam.Hom.index (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)).1 := fun i => by
    rw [homEquiv'_symm_eq]
    rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t =>
        FrFam.Hom.index (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x t).1 :=
      ((FrFam.isLocallyConstant_hom_index a.1 b.1).comp_continuous
        continuous_subtype_val).comp_continuous
          (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x).continuous
    rw [hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default), ← hv 0]
    exact h 0
  · intro h i
    rw [hv i]
    exact h _

/-- The morphisms of the composite of two simplices of morphisms are the composites. -/
theorem toSSetObjEquiv_sComp {a b c : RectFam.{w} n} {d : SimplexCategoryᵒᵖ}
    (x : (SimplicialCategory.sHom a b).obj d) (y : (SimplicialCategory.sHom b c).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (a ⟶ c)) d (CoherentNerve.sComp x y) t =
      TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x t ≫
        TopCat.toSSetObjEquiv (TopCat.of (b ⟶ c)) d y t := by
  have hc : SimplicialCategory.sHomComp a b c =
      Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)) ≫
        TopCat.toSSet.map (eComp TopCat a b c) := rfl
  set w' := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (a ⟶ b))
      (TopCat.of (b ⟶ c)))).app d w' = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (a ⟶ b))
      (TopCat.of (b ⟶ c)))).app d w' = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)))
  change TopCat.toSSetObjEquiv (TopCat.of (a ⟶ c)) d
    ((SimplicialCategory.sHomComp a b c).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat a b c) (TopCat.toSSetObjEquiv _ d w' t) = _
  rw [← h1, ← h2]
  rfl

/-- The morphisms of a constant simplex are constant. -/
theorem toSSetObjEquiv_constSimplex {a b : RectFam.{w} n} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

/-- The family of unions of `k i` cubes, as a family of pieces. -/
abbrev cubesFam {m : ℕ} (k : Fin m → ℕ) : FrFam.{w} n :=
  FrFam.of fun i => Sum.inl (k i)

/-- The family of unions of `k i` cubes. -/
def cubes {m : ℕ} (k : Fin m → ℕ) : RectFam.{w} n :=
  ⟨cubesFam k, fun i => IsRectPair.id (k i)⟩

/-- The slots of a morphism depend continuously on it. -/
theorem continuous_slot {a b : RectFam.{w} n} (i : Fin a.1.card) :
    Continuous fun f : a ⟶ b => f.1.1 i := by
  have h1 : Continuous fun f : a ⟶ b => f.1 := continuous_subtype_val
  have h2 : Continuous fun f : a.1 ⟶ b.1 => f.1 := continuous_subtype_val
  exact (continuous_apply i).comp (h2.comp h1)

/-- Every family of unions of cubes is one of the `cubes k`. -/
theorem exists_eq_cubes (a : RectFam.{w} n) :
    ∃ (m : ℕ) (k : Fin m → ℕ), a = cubes k := by
  have h : ∀ i, ∃ k : ℕ, a.1.piece i = Sum.inl k := (isRectilinear_id_iff a.1).1 a.2
  obtain ⟨⟨⟨m⟩, P⟩, hP⟩ := a
  choose k hk using h
  exact ⟨m, k, Subtype.ext (congrArg (Sigma.mk (⟨m⟩ : ULift ℕ)) (funext hk))⟩

variable {m l : ℕ} {k : Fin m → ℕ} {α : Fin m → Option (Fin l)} {N : Fin l → ℕ}
  (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j))

/-- The slots of the morphism to the unions of cubes. -/
def unionSlot (i : Fin m) :
    FrFam.Slot (Sum.inl (k i) : Piece n) (cubesFam.{w} (n := n) N) :=
  FrFam.Slot.ofOption (α i) fun j => if h : α i = some j then
    some (Emb1.inclCubes (e j) ⟨i, h⟩) else none

theorem unionSlot_of_some {i : Fin m} {j : Fin l} (h : α i = some j) :
    unionSlot.{w} (n := n) e i = Sum.inr ⟨j, Emb1.inclCubes (e j) ⟨i, h⟩⟩ := by
  unfold unionSlot
  conv_lhs => arg 1; rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (dif_pos h)

theorem index_unionSlot (i : Fin m) : (unionSlot.{w} (n := n) e i).index = α i :=
  FrFam.Slot.index_ofOption _ _ fun j h => by rw [dif_pos h]; exact Option.some_ne_none _

theorem isDisjoint_unionSlot :
    FrFam.Slot.IsDisjoint (X := (cubesFam.{w} (n := n) k)) (Y := (cubesFam.{w} (n := n) N))
      (unionSlot e) := by
  intro i i' j ε ε' hne h h'
  obtain ⟨hj, hε⟩ := FrFam.Slot.ofOption_eq_inr h
  obtain ⟨hj', hε'⟩ := FrFam.Slot.ofOption_eq_inr h'
  replace hε := (dif_pos hj).symm.trans hε
  replace hε' := (dif_pos hj').symm.trans hε'
  obtain rfl := Option.some_injective _ hε
  obtain rfl := Option.some_injective _ hε'
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
  have h1 := (e j).injective (congrArg Prod.fst hp)
  exact hne (congrArg (fun s : Σ i : {i // α i = some j}, Fin (k i) => (s.1 : Fin m)) h1).symm

/-- The morphism from a family of unions of cubes to the family of their unions along `α`. -/
def unionHom : cubes.{w} (n := n) k ⟶ cubes N :=
  ⟨⟨unionSlot e, isDisjoint_unionSlot e⟩, fun i => by
    change (unionSlot e i).IsRect
    rcases h : α i with _ | j
    · have h0 := index_unionSlot.{w} (n := n) e i
      rw [h] at h0
      rcases hs : unionSlot.{w} (n := n) e i with u | s
      · exact trivial
      · rw [hs] at h0
        exact (Option.some_ne_none _ h0).elim
    · rw [unionSlot_of_some e h]
      exact Emb1.isRect_inclCubes _ _⟩

theorem index_unionHom : FrFam.Hom.index (unionHom.{w} (n := n) e).1 = α :=
  funext (index_unionSlot e)

/-- The morphism to the unions is strictly coCartesian. -/
theorem isStrictlyCoCartesian_unionHom :
    CoherentNerve.IsStrictlyCoCartesian (index.{w} n) (unionHom.{w} (n := n) e) := by
  intro Z β d x hx
  let X := TopCat.toSSetObjEquiv (TopCat.of (cubes.{w} (n := n) k ⟶ Z)) d x
  have hidx : ∀ t i, FrFam.Hom.index (X t).1 i = (α i).bind β := fun t i => by
    refine (congrFun ((over_index_iff _ x).1 hx t) i).trans ?_
    change (FrFam.Hom.index (unionHom.{w} (n := n) e).1 i).bind β = _
    rw [index_unionHom]
    rfl
  have hex : ∀ (j : Fin l) (q : Fin Z.1.card), β j = some q → ∀ (i : {i // α i = some j}) t,
      ∃ ε : Emb1 (Sum.inl (k i) : Piece n) (Z.1.piece q), (X t).1.1 i.1 = Sum.inr ⟨q, ε⟩ := by
    intro j q hq i t
    have h := hidx t i.1
    rw [show α i.1 = some j from i.2] at h
    change ((X t).1.1 i.1).index = β j at h
    rw [hq] at h
    rcases hs : (X t).1.1 i.1 with u | ⟨q', ε⟩
    · rw [hs] at h
      exact (Option.some_ne_none _ h.symm).elim
    · rw [hs] at h
      obtain rfl : q' = q := Option.some_injective _ h
      exact ⟨ε, rfl⟩
  choose g hgX using hex
  have hgdis : ∀ j q hq t (i i' : {i // α i = some j}), i ≠ i' →
      Disjoint (Set.range (g j q hq i t).map) (Set.range (g j q hq i' t).map) :=
    fun j q hq t i i' hne => (X t).1.2 i.1 i'.1 q _ _ (fun h => hne (Subtype.ext h))
      (hgX j q hq i t) (hgX j q hq i' t)
  have hgc : ∀ j q hq i, Continuous (g j q hq i) := fun j q hq i => by
    refine ((IsEmbedding.inr (X := PUnit.{1})).comp (IsEmbedding.sigmaMk (i := q)
      (σ := fun q' => Emb1 (Sum.inl (k i.1) : Piece n) (Z.1.piece q')))).continuous_iff.2 ?_
    exact ((continuous_slot (a := cubes.{w} (n := n) k) (b := Z) i.1).comp
      X.continuous).congr fun t => hgX j q hq i t
  let slot : ∀ (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (j : Fin l),
      FrFam.Slot (Sum.inl (N j) : Piece n) Z.1 := fun t j =>
    FrFam.Slot.ofOption (β j) fun q => if hq : β j = some q then
      some (Emb1.glueCubes (e j) (fun i => g j q hq i t) (hgdis j q hq t)) else none
  have hslot : ∀ t j q (hq : β j = some q), slot t j =
      Sum.inr ⟨q, Emb1.glueCubes (e j) (fun i => g j q hq i t) (hgdis j q hq t)⟩ :=
    fun t j q hq => by
      change FrFam.Slot.ofOption (β j) _ = _
      conv_lhs => arg 1; rw [hq]
      exact FrFam.Slot.ofOption_some_of_eq_some (dif_pos hq)
  have hnone : ∀ t j, β j = none → slot t j = Sum.inl PUnit.unit := fun t j hq =>
    congrArg (fun o => FrFam.Slot.ofOption o fun q => if hq : β j = some q then
      some (Emb1.glueCubes (e j) (fun i => g j q hq i t) (hgdis j q hq t)) else none) hq
  have hdis : ∀ t, FrFam.Slot.IsDisjoint (X := (cubesFam.{w} (n := n) N)) (Y := Z.1) (slot t) := by
    intro t j j' q ε ε' hne h h'
    obtain ⟨hq, hε⟩ := FrFam.Slot.ofOption_eq_inr h
    obtain ⟨hq', hε'⟩ := FrFam.Slot.ofOption_eq_inr h'
    replace hε := (dif_pos hq).symm.trans hε
    replace hε' := (dif_pos hq').symm.trans hε'
    obtain rfl := Option.some_injective _ hε
    obtain rfl := Option.some_injective _ hε'
    rw [Emb1.range_glueCubes, Emb1.range_glueCubes]
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro i' i
    refine (X t).1.2 _ _ q _ _ (fun hii => hne ?_) (hgX j q hq i t) (hgX j' q hq' i' t)
    exact Option.some_injective _ (i.2.symm.trans ((congrArg α hii).trans i'.2))
  have hrect : ∀ t, FrFam.Hom.IsRectilinear (X := (cubesFam.{w} (n := n) N)) (Y := Z.1)
      ⟨slot t, hdis t⟩ := by
    intro t j
    change (slot t j).IsRect
    rcases hq : β j with _ | q
    · rw [hnone t j hq]
      exact trivial
    · rw [hslot t j q hq]
      obtain ⟨r, hr⟩ := (isRectilinear_id_iff Z.1).1 Z.2 q
      have key : ∀ (Q : Piece n) (γ : ∀ i : {i // α i = some j}, Emb1 (Sum.inl (k i)) Q)
          (hγ : ∀ i i', i ≠ i' → Disjoint (Set.range (γ i).map) (Set.range (γ i').map)),
          Q = Sum.inl r → (∀ i, (γ i).IsRect) → (Emb1.glueCubes (e j) γ hγ).IsRect := by
        rintro _ γ hγ rfl h
        exact Emb1.isRect_glueCubes (e j) γ hγ h
      refine key _ (fun i => g j q hq i t) (hgdis j q hq t) hr fun i => ?_
      have h := (X t).2 i.1
      rw [hgX j q hq i t] at h
      exact h
  have hcont : Continuous fun t =>
      (⟨⟨slot t, hdis t⟩, hrect t⟩ : cubes.{w} (n := n) N ⟶ Z) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    rcases hq : β j with _ | q
    · exact (continuous_const (y := (Sum.inl PUnit.unit : FrFam.Slot (Sum.inl (N j) : Piece n)
        Z.1))).congr fun t => (hnone t j hq).symm
    · exact ((continuous_inr (X := PUnit.{1})).comp
        ((continuous_sigmaMk (σ := fun q' => Emb1 (Sum.inl (N j) : Piece n) (Z.1.piece q'))
          (i := q)).comp (Emb1.continuous_glueCubes (e j) (fun t i => g j q hq i t)
          (hgdis j q hq) (hgc j q hq)))).congr fun t => (hslot t j q hq).symm
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (cubes.{w} (n := n) N ⟶ Z)) d).symm ⟨_, hcont⟩,
    ⟨?_, ?_⟩, ?_⟩
  · refine (over_index_iff β _).2 fun t => funext fun j => ?_
    rw [Equiv.apply_symm_apply]
    exact FrFam.Slot.index_ofOption _ _ fun q hq h =>
      Option.some_ne_none _ ((dif_pos hq).symm.trans h)
  · refine (TopCat.toSSetObjEquiv (TopCat.of (cubes.{w} (n := n) k ⟶ Z)) d).injective
      (ContinuousMap.ext fun t => Subtype.ext (Subtype.ext (funext fun i => ?_)))
    rw [toSSetObjEquiv_sComp, toSSetObjEquiv_constSimplex, Equiv.apply_symm_apply]
    change FrFam.Slot.comp (slot t) (unionSlot e i) = (X t).1.1 i
    rcases hα : α i with _ | j
    · have h0 := index_unionSlot.{w} (n := n) e i
      have h1 := hidx t i
      rw [hα] at h0 h1
      change ((X t).1.1 i).index = none at h1
      rcases hs : unionSlot.{w} (n := n) e i with u | s
      · rcases hX : (X t).1.1 i with u' | s'
        · rfl
        · rw [hX] at h1
          exact (Option.some_ne_none _ h1).elim
      · rw [hs] at h0
        exact (Option.some_ne_none _ h0).elim
    · rw [unionSlot_of_some e hα]
      rcases hq : β j with _ | q
      · have h1 := hidx t i
        rw [hα] at h1
        change ((X t).1.1 i).index = β j at h1
        rw [hq] at h1
        refine (FrFam.Slot.comp_inr_inl (Y := cubesFam.{w} (n := n) N) (slot t) j _
          (hnone t j hq)).trans ?_
        · rcases hX : (X t).1.1 i with u' | s'
          · rfl
          · rw [hX] at h1
            exact (Option.some_ne_none _ h1).elim
      · refine (FrFam.Slot.comp_inr_inr (Y := cubesFam.{w} (n := n) N) (slot t) j _
          (hslot t j q hq)).trans ?_
        exact (congrArg (fun ε => (Sum.inr ⟨q, ε⟩ : FrFam.Slot (Sum.inl (k i) : Piece n) Z.1))
          (Emb1.glueCubes_comp_inclCubes (e j) _ _
          ⟨i, hα⟩)).trans (hgX j q hq ⟨i, hα⟩ t).symm
  · rintro y ⟨hy1, hy2⟩
    refine (TopCat.toSSetObjEquiv (TopCat.of (cubes.{w} (n := n) N ⟶ Z)) d).injective
      (ContinuousMap.ext fun t => Subtype.ext (Subtype.ext (funext fun j => ?_)))
    rw [Equiv.apply_symm_apply]
    let Y := TopCat.toSSetObjEquiv (TopCat.of (cubes.{w} (n := n) N ⟶ Z)) d y t
    change Y.1.1 j = slot t j
    have hj : (Y.1.1 j).index = β j := congrFun ((over_index_iff β y).1 hy1 t) j
    rcases hY : Y.1.1 j with u | ⟨q, ε⟩
    · rw [hY] at hj
      change none = β j at hj
      exact (hnone t j hj.symm).symm
    · rw [hY] at hj
      have hq : β j = some q := hj.symm
      rw [hslot t j q hq]
      refine congrArg Sum.inr (congrArg (Sigma.mk q) (Emb1.eq_glueCubes _ _ _ ε fun i => ?_))
      have h2 : (unionHom.{w} (n := n) e) ≫ Y = X t := by
        change _ = TopCat.toSSetObjEquiv _ d x t
        rw [← hy2]
        exact ((toSSetObjEquiv_sComp _ _ t).trans
          (congrArg (fun f => f ≫ Y) (toSSetObjEquiv_constSimplex _ d t))).symm
      have h3 : FrFam.Slot.comp Y.1.1 (unionSlot e i.1) = (X t).1.1 i.1 :=
        congrArg (fun f : cubes.{w} (n := n) k ⟶ Z => f.1.1 i.1) h2
      rw [unionSlot_of_some e i.2, hgX j q hq i t] at h3
      have h4 := (FrFam.Slot.comp_inr_inr (Y := cubesFam.{w} (n := n) N) Y.1.1 j
        (Emb1.inclCubes (e j) i) hY).symm.trans h3
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h4)).2

/-- The edge of the morphism to the unions lies in the families of unions of cubes. -/
theorem unionHom_mem_cubeFamilies :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (unionHom.{w} (n := n) e).1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
  edge_mem_cubeFamilies _ (fun i => ⟨k i, rfl⟩) (fun j => ⟨N j, rfl⟩) (unionHom e).2

/-- Disjoint union is the tensor product: the edge to the unions of cubes is coCartesian. -/
theorem isCoCartesianEdge_unionHom :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, unionHom_mem_cubeFamilies e⟩ :=
  isCoCartesianEdge_of_isStrictlyCoCartesian _ (isStrictlyCoCartesian_unionHom e) _

end RectFam

/-- For every map of pointed sets out of the index of a family of unions of cubes there is a
coCartesian edge to a family of unions of cubes, each member of which has as many cubes as the
members sent to it have together. -/
theorem exists_isCoCartesianEdge_cubeFamilies {m l : ℕ} (k : Fin m → ℕ)
    (α : Fin m → Option (Fin l)) :
    ∃ (N : Fin l → ℕ)
      (f : FrFam.of.{w} (fun i => (Sum.inl (k i) : Piece n)) ⟶ FrFam.of fun j => Sum.inl (N j))
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      (∀ j, N j = ∑ i with α i = some j, k i) ∧ FrFam.Hom.index f = α ∧
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hf⟩ := by
  have e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (∑ i with α i = some j, k i) :=
    fun j => Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Finset.sum_subtype_eq_sum_filter (f := k) (p := fun i => α i = some j) ▸
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
  exact ⟨_, (RectFam.unionHom e).1, RectFam.unionHom_mem_cubeFamilies e, fun _ => rfl,
    RectFam.index_unionHom e, RectFam.isCoCartesianEdge_unionHom e⟩

end FactorizationHomology
