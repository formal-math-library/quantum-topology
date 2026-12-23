import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Composition

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval
open CategoryTheory.NFoldSimplicialObject

namespace CompositionSanity

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The nerve of `[2]`. -/
abbrev simplexSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 3
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The discrete nerve of `[2]` as a 1-fold simplicial space. -/
abbrev nerve2 : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ simplexSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The object `b ∈ {0, 1, 2}` of the nerve. -/
def vtx (b : Fin 3) : nerve2.obj fun _ => op ⦋0⦌ :=
  (OrderHom.const (Fin 1) b : Fin 1 →o Fin 3)

/-- The only index of the remaining (zero) coordinates. -/
abbrev k0 : Fin 0 → SimplexCategoryᵒᵖ := fun i => i.elim0

/-- A point of `X_0` as a monotone map `[0] → [2]`. -/
def vertFn (v : (level nerve2 0).obj k0) : Fin 1 →o Fin 3 := v

/-- A point of `X_1` as a monotone map `[1] → [2]`. -/
def edgeFn (f : (level nerve2 1).obj k0) : Fin 2 →o Fin 3 := f

/-- A point of `X_2` as a monotone map `[2] → [2]`. -/
def simpFn (s : (level nerve2 2).obj k0) : Fin 3 →o Fin 3 := s

/-- The identity 2-simplex `0 → 1 → 2`. -/
def top : (level nerve2 2).obj k0 := (OrderHom.id : Fin 3 →o Fin 3)

/-- The degenerate 2-simplex `0 ≤ 2 ≤ 2`. -/
def s022 : (level nerve2 2).obj k0 :=
  (⟨![0, 2, 2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]⟩ :
    Fin 3 →o Fin 3)

/-- Points of `X_0` are determined by their value. -/
theorem vertFn_ext {u v : (level nerve2 0).obj k0} (h : vertFn u 0 = vertFn v 0) : u = v := by
  have h' : ∀ i : Fin 1, vertFn u i = vertFn v i := fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact h
  exact (OrderHom.ext _ _ (funext h') : vertFn u = vertFn v)

/-- Points of `X_2` are determined by their three values. -/
theorem simpFn_ext {s t : (level nerve2 2).obj k0} (h : ∀ i, simpFn s i = simpFn t i) : s = t :=
  (OrderHom.ext _ _ (funext h) : simpFn s = simpFn t)

/-- Every path in `X_0` is constant. -/
theorem path_const (γ : C(I, (level nerve2 0).obj k0)) (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact eq_of_joined_discrete (Y := Fin 1 →o Fin 3) _ _
    ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The vertices of the 2-simplex of a triangle from `a` through `b` to `c` are
`a`, `b`, `c`. -/
theorem tri_vertices {a b c : Fin 3} (p : triangleSpace nerve2 (vtx a) (vtx b) (vtx c) k0) :
    simpFn p.1.2.1 0 = a ∧ simpFn p.1.2.1 1 = b ∧ simpFn p.1.2.1 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun v => vertFn v 0)
      (p.2.2.1.symm.trans ((path_const p.1.1 1).trans p.2.1))
  · exact congrArg (fun v => vertFn v 0)
      (p.2.2.2.2.1.symm.trans ((path_const p.1.2.2.1 1).trans p.2.2.2.1))
  · exact congrArg (fun v => vertFn v 0)
      (p.2.2.2.2.2.1.symm.trans ((path_const p.1.2.2.2 1).symm.trans p.2.2.2.2.2.2))

/-- The triangle `0 → 1 → 2` with constant paths. -/
def triTop : triangleSpace nerve2 (vtx 0) (vtx 1) (vtx 2) k0 :=
  ⟨(ContinuousMap.const _ (degen _ (vtx 0) k0), top, ContinuousMap.const _ (degen _ (vtx 1) k0),
    ContinuousMap.const _ (degen _ (vtx 2) k0)),
    rfl, vertFn_ext rfl, rfl, vertFn_ext rfl, vertFn_ext rfl, rfl⟩

/-- `twoVertex`: the vertices `0, 1, 2` of every 2-simplex of the nerve of `[2]` come in order
(a reading with the vertices reversed, or with faces in place of vertices, fails). -/
theorem twoVertex_ordered (s : (level nerve2 2).obj k0) :
    vertFn ((twoVertex nerve2 0 k0).hom.hom s) 0 ≤ vertFn ((twoVertex nerve2 1 k0).hom.hom s) 0 ∧
      vertFn ((twoVertex nerve2 1 k0).hom.hom s) 0 ≤
        vertFn ((twoVertex nerve2 2 k0).hom.hom s) 0 :=
  ⟨(simpFn s).monotone (show (0 : Fin 3) ≤ 1 by decide),
    (simpFn s).monotone (show (1 : Fin 3) ≤ 2 by decide)⟩

/-- `twoEdge`: the long edge `d₁` of a 2-simplex joins its first and last vertices: on the
simplex `0 ≤ 2 ≤ 2` it is the nondegenerate edge `0 → 2`, while `d₀` is degenerate there
(a reading of the long edge as `d₀` or `d₂` fails). -/
theorem twoEdge_long_vs_back :
    ∃ s : (level nerve2 2).obj k0,
      edgeFn ((twoEdge nerve2 (δ 1) k0).hom.hom s) 0 ≠
          edgeFn ((twoEdge nerve2 (δ 1) k0).hom.hom s) 1 ∧
        edgeFn ((twoEdge nerve2 (δ 0) k0).hom.hom s) 0 =
          edgeFn ((twoEdge nerve2 (δ 0) k0).hom.hom s) 1 := by
  exact ⟨s022, by decide, by decide⟩

/-- `triangleSpace`: from `0` through `1` to `2` there is exactly one triangle, the identity
2-simplex with constant paths. -/
theorem triangleSpace_unique (p : triangleSpace nerve2 (vtx 0) (vtx 1) (vtx 2) k0) :
    p = triTop := by
  obtain ⟨h0, h1, h2⟩ := tri_vertices p
  have hs : p.1.2.1 = top := simpFn_ext fun i => by
    fin_cases i
    exacts [h0, h1, h2]
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext hs
    (Prod.ext (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_))))
  · exact (path_const p.1.1 t).trans p.2.1
  · exact (path_const p.1.2.2.1 t).trans p.2.2.2.1
  · exact (path_const p.1.2.2.2 t).trans ((path_const p.1.2.2.2 1).symm.trans p.2.2.2.2.2.2)

/-- Non-example (`triangleTop`): there is no triangle from `0` through `2` to `1`: the middle
vertex of a 2-simplex of the nerve lies below its last vertex. -/
theorem isEmpty_triangleTop_wrong_order :
    IsEmpty ((triangleTop nerve2 (vtx 0) (vtx 2) (vtx 1)).obj k0) := by
  refine ⟨fun p => ?_⟩
  change triangleSpace nerve2 (vtx 0) (vtx 2) (vtx 1) k0 at p
  obtain ⟨-, h1, h2⟩ := tri_vertices p
  have hm := (simpFn p.1.2.1).monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [h1, h2] at hm
  exact absurd hm (by decide)

/-- `triangleObject`: the triangles from `0` through `1` to `2` form a one-point space. -/
theorem triangleObject_singleton :
    Nonempty ((triangleObject nerve2 (vtx 0) (vtx 1) (vtx 2)).obj k0) ∧
      ∀ p q : (triangleObject nerve2 (vtx 0) (vtx 1) (vtx 2)).obj k0, p = q :=
  ⟨⟨triTop⟩, fun p q => (triangleSpace_unique p).trans (triangleSpace_unique q).symm⟩

/-- `triangleFrontTop`: every triangle from `0` through `1` to `2` goes to the edge `0 → 1`. -/
theorem triangleFrontTop_edge (p : triangleSpace nerve2 (vtx 0) (vtx 1) (vtx 2) k0) :
    edgeFn (((triangleFrontTop nerve2 _ _ _).app k0).hom p).1.2.1 0 = 0 ∧
      edgeFn (((triangleFrontTop nerve2 _ _ _).app k0).hom p).1.2.1 1 = 1 :=
  ⟨(tri_vertices p).1, (tri_vertices p).2.1⟩

/-- `triangleBackTop`: every triangle from `0` through `1` to `2` goes to the edge `1 → 2`. -/
theorem triangleBackTop_edge (p : triangleSpace nerve2 (vtx 0) (vtx 1) (vtx 2) k0) :
    edgeFn (((triangleBackTop nerve2 _ _ _).app k0).hom p).1.2.1 0 = 1 ∧
      edgeFn (((triangleBackTop nerve2 _ _ _).app k0).hom p).1.2.1 1 = 2 :=
  ⟨(tri_vertices p).2.1, (tri_vertices p).2.2⟩

/-- `triangleLongTop`: every triangle from `0` through `1` to `2` goes to the composite edge
`0 → 2` (not to `0 → 1` or `1 → 2`). -/
theorem triangleLongTop_edge (p : triangleSpace nerve2 (vtx 0) (vtx 1) (vtx 2) k0) :
    edgeFn (((triangleLongTop nerve2 _ _ _).app k0).hom p).1.2.1 0 = 0 ∧
      edgeFn (((triangleLongTop nerve2 _ _ _).app k0).hom p).1.2.1 1 = 2 :=
  ⟨(tri_vertices p).1, (tri_vertices p).2.2⟩

/-- `compositeLeg`: in the nerve of `[2]` the composite leg sends every triangle from `0`
through `1` to `2` to the edge `0 → 2`. -/
theorem compositeLeg_edge (p : (triangleObject nerve2 (vtx 0) (vtx 1) (vtx 2)).obj k0) :
    edgeFn (((compositeLeg nerve2 _ _ _).app k0).hom.hom p).1.2.1 0 = 0 ∧
      edgeFn (((compositeLeg nerve2 _ _ _).app k0).hom.hom p).1.2.1 1 = 2 :=
  triangleLongTop_edge p

/-- `segalLeg`: its two projections are the front and back faces; in the nerve of `[2]` the
second projection sends every triangle from `0` through `1` to `2` to the edge `1 → 2`. -/
theorem segalLeg_snd_edge (p : (triangleObject nerve2 (vtx 0) (vtx 1) (vtx 2)).obj k0) :
    edgeFn (((segalLeg nerve2 _ _ _ ≫ Limits.prod.snd).app k0).hom.hom p).1.2.1 0 = 1 ∧
      edgeFn (((segalLeg nerve2 _ _ _ ≫ Limits.prod.snd).app k0).hom.hom p).1.2.1 1 = 2 := by
  have h : segalLeg nerve2 (vtx 0) (vtx 1) (vtx 2) ≫ Limits.prod.snd =
      Functor.whiskerRight (triangleBackTop nerve2 _ _ _) TopCat.toDeltaGenerated :=
    Limits.prod.lift_snd _ _
  rw [h]
  exact triangleBackTop_edge p

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- A map from a one-point space to a space with at most one point is a weak
equivalence. -/
theorem weq_of_points {A B : DeltaGenerated.{0}} (f : A ⟶ B) (a : A) (hA : ∀ u v : A, u = v)
    (hB : ∀ u v : B, u = v) : DeltaGenerated.weakHomotopyEquivalences f :=
  weq_of_bijective f (fun u v _ => hB u v) ⟨fun u v _ => hA u v, fun _ => ⟨a, hB _ _⟩⟩

/-- At a level where both factors have at most one point, so has their product. -/
theorem prod_obj_eq {A B : NFoldSimplicialObject 0 DeltaGenerated.{0}}
    (k : Fin 0 → SimplexCategoryᵒᵖ) (hA : ∀ u v : A.obj k, u = v) (hB : ∀ u v : B.obj k, u = v)
    (a b : (Limits.prod A B).obj k) : a = b := by
  have h : pointMap a ≫ Limits.prodComparison ((evaluation _ _).obj k) A B =
      pointMap b ≫ Limits.prodComparison ((evaluation _ _).obj k) A B :=
    Limits.prod.hom_ext (ObjectProperty.hom_ext _ (TopCat.ext fun _ => hA _ _))
      (ObjectProperty.hom_ext _ (TopCat.ext fun _ => hB _ _))
  exact congrArg (fun f => f.hom.hom PUnit.unit) ((cancel_mono _).1 h)

/-- `Hom(a, b)` of the nerve of `[2]` has at most one point. -/
theorem nerve2_hom_eq {a b : Fin 3} (p q : homSpace nerve2 (vtx a) (vtx b) k0) : p = q := by
  have e₀ : ∀ r : homSpace nerve2 (vtx a) (vtx b) k0, edgeFn r.1.2.1 0 = a := fun r =>
    congrArg (fun v => vertFn v 0) (r.2.2.1.symm.trans ((path_const r.1.1 1).trans r.2.1))
  have e₁ : ∀ r : homSpace nerve2 (vtx a) (vtx b) k0, edgeFn r.1.2.1 1 = b := fun r =>
    congrArg (fun v => vertFn v 0)
      (r.2.2.2.1.symm.trans ((path_const r.1.2.2 1).symm.trans r.2.2.2.2))
  have he : p.1.2.1 = q.1.2.1 := (OrderHom.ext _ _ (funext fun i => by
    fin_cases i
    exacts [(e₀ p).trans (e₀ q).symm, (e₁ p).trans (e₁ q).symm]) :
      edgeFn p.1.2.1 = edgeFn q.1.2.1)
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext he
    (ContinuousMap.ext fun t => ?_)))
  · exact (path_const p.1.1 t).trans (p.2.1.trans (q.2.1.symm.trans (path_const q.1.1 t).symm))
  · exact (path_const p.1.2.2 t).trans ((path_const p.1.2.2 1).symm.trans (p.2.2.2.2.trans
      (q.2.2.2.2.symm.trans ((path_const q.1.2.2 1).trans (path_const q.1.2.2 t).symm))))

/-- The index `k` of the remaining (zero) coordinates is `k0`. -/
theorem eq_k0 (k : Fin 0 → SimplexCategoryᵒᵖ) : k = k0 := funext fun i => i.elim0

/-- In the nerve of `[2]` the Segal leg at `(0, 1, 2)` is a levelwise weak homotopy equivalence
(here a map between one-point spaces). -/
theorem segalLeg_mem_nerve2 :
    levelwiseWeakEquivalences 0 (segalLeg nerve2 (vtx 0) (vtx 1) (vtx 2)) := fun k => by
  obtain rfl := eq_k0 k
  exact weq_of_points _ triTop triangleObject_singleton.2
    (prod_obj_eq k0 (fun u v => nerve2_hom_eq u v) (fun u v => nerve2_hom_eq u v))

/-- In the nerve of `[2]` the long-edge leg at `(0, 1, 2)` is a levelwise weak homotopy
equivalence. -/
theorem compositeLeg_mem_nerve2 :
    levelwiseWeakEquivalences 0 (compositeLeg nerve2 (vtx 0) (vtx 1) (vtx 2)) := fun k => by
  obtain rfl := eq_k0 k
  exact weq_of_points _ triTop triangleObject_singleton.2 (fun u v => nerve2_hom_eq u v)

/-- `compositionFunctor` at a concrete input: in the nerve of `[2]`, composition
`Hom(0, 1) × Hom(1, 2) → Hom(0, 2)` is an isomorphism of `Ho` (every space here is one point; the
edge 0 → 2 is compositeLeg_edge). -/
theorem isIso_compositionFunctor_nerve2 :
    IsIso (compositionFunctor nerve2 (vtx 0) (vtx 1) (vtx 2) segalLeg_mem_nerve2) := by
  have : IsIso ((levelwiseWeakEquivalences 0).Q.map
      (compositeLeg nerve2 (vtx 0) (vtx 1) (vtx 2))) :=
    Localization.inverts _ (levelwiseWeakEquivalences 0) _ compositeLeg_mem_nerve2
  rw [compositionFunctor]
  infer_instance

/-- `compositionFunctor` is the only morphism of `Ho` which after the Segal leg is the long edge:
composition is determined by the 2-simplices. -/
theorem compositionFunctor_unique {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (x y z : X.obj fun _ => op ⦋0⦌) (hX : levelwiseWeakEquivalences m (segalLeg X x y z))
    (c : (levelwiseWeakEquivalences m).Q.obj (Limits.prod (homObject X x y) (homObject X y z)) ⟶
      (levelwiseWeakEquivalences m).Q.obj (homObject X x z))
    (hc : (levelwiseWeakEquivalences m).Q.map (segalLeg X x y z) ≫ c =
      (levelwiseWeakEquivalences m).Q.map (compositeLeg X x y z)) :
    c = compositionFunctor X x y z hX := by
  have : IsIso ((levelwiseWeakEquivalences m).Q.map (segalLeg X x y z)) :=
    Localization.inverts _ (levelwiseWeakEquivalences m) _ hX
  rw [← cancel_epi ((levelwiseWeakEquivalences m).Q.map (segalLeg X x y z)), hc,
    segalLeg_comp_compositionFunctor]

end CompositionSanity
