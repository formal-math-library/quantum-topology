import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Families
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Descent
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LiftedStrings

/-!
# The space of morphisms as a family of manifolds

The space of morphisms of the cobordism category is a quotient of the spaces of embeddings.  So the
morphisms in `ℝ^(N+1)` form, with their tangent planes, a family of submanifolds between their
walls, which for an identity is the cylinder over its object.

## Main definitions

* `ComparisonTheorems.CobordismCategory.arrowMember N f`: the manifold of a morphism, continued beyond the
  walls.

## Main results

* `ComparisonTheorems.CobordismCategory.isFinalFamily_toArrow`
* `ComparisonTheorems.CobordismCategory.isFamilyOn_arrowMember`
* `ComparisonTheorems.CobordismCategory.exists_eventually_abs_lt_arrow`: coordinates are locally bounded.
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open FurtherTheorems.TangentialFibration Manifold CategoryTheory ComparisonTheorems.StringFamilies
open TopCat hiding carrier
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d))

/-- The types of parameters of objects: a dimension and a closed manifold. -/
structure ObjectIndex (d : ℕ) : Type 1 where
  /-- The dimension of the space around the object. -/
  dim : ℕ
  /-- The manifold. -/
  Carrier : Type
  /-- Its topology. -/
  [topology : TopologicalSpace Carrier]
  /-- Its charts. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) Carrier]
  /-- It is smooth. -/
  [manifold : IsManifold (𝓡 (d - 1)) ∞ Carrier]
  /-- It is compact. -/
  [compact : CompactSpace Carrier]

instance (i : ObjectIndex d) : TopologicalSpace i.Carrier := i.topology
instance (i : ObjectIndex d) : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) i.Carrier := i.charted
instance (i : ObjectIndex d) : IsManifold (𝓡 (d - 1)) ∞ i.Carrier := i.manifold
instance (i : ObjectIndex d) : CompactSpace i.Carrier := i.compact

/-- The types of parameters of cobordisms: a number of coordinates, a width and a manifold. -/
structure CobordismIndex (d : ℕ) : Type 1 where
  /-- The number of coordinates beside the time. -/
  dim : ℕ
  /-- The width of the collars. -/
  width : {ε : ℝ // 0 < ε}
  /-- The manifold. -/
  Carrier : Type
  /-- Its topology. -/
  [topology : TopologicalSpace Carrier]
  /-- Its charts. -/
  [charted : ChartedSpace (BoundaryModel d) Carrier]
  /-- It is smooth. -/
  [manifold : IsManifold (boundaryModel d) ∞ Carrier]
  /-- It is compact. -/
  [compact : CompactSpace Carrier]

instance (i : CobordismIndex d) : TopologicalSpace i.Carrier := i.topology
instance (i : CobordismIndex d) : ChartedSpace (BoundaryModel d) i.Carrier := i.charted
instance (i : CobordismIndex d) : IsManifold (boundaryModel d) ∞ i.Carrier := i.manifold
instance (i : CobordismIndex d) : CompactSpace i.Carrier := i.compact

/-- The parameters of morphisms of a given type. -/
def ArrowParam : ObjectIndex d ⊕ CobordismIndex d → Type
  | .inl i => ObjectParam θ i.dim i.Carrier
  | .inr i => CobordismParam θ i.dim i.width i.Carrier

instance : ∀ i, TopologicalSpace (ArrowParam θ i)
  | .inl i => inferInstanceAs (TopologicalSpace (ObjectParam θ i.dim i.Carrier))
  | .inr i => inferInstanceAs (TopologicalSpace (CobordismParam θ i.dim i.width i.Carrier))

/-- The morphism with given parameters. -/
def toArrow : ∀ i, ArrowParam θ i → Arrow (Obj θ)
  | .inl _, q => Arrow.mk (𝟙 (ObjectParam.object q))
  | .inr _, q => Arrow.mk (Hom.cobordism (CobordismParam.cobordism q) :
      CobordismParam.source q ⟶ CobordismParam.target q)

attribute [local instance] arrowTopology

/-- The space of morphisms is a quotient of the parameters. -/
theorem isFinalFamily_toArrow : IsFinalFamily (toArrow θ) := by
  have h : ∀ U : Set (Arrow (Obj θ)), IsOpen U ↔ ∀ i, IsOpen (toArrow θ i ⁻¹' U) := fun U ↦ by
    rw [isOpen_arrow_iff, Sum.forall]
    refine and_congr ⟨fun h i ↦ h i.dim i.Carrier, fun h N M _ _ _ _ ↦ h ⟨N, M⟩⟩
      ⟨fun h i ↦ h i.dim i.width i.width.2 i.Carrier, fun h N ε hε M _ _ _ _ ↦ h ⟨N, ⟨ε, hε⟩, M⟩⟩
  refine ⟨fun i ↦ continuous_def.2 fun U hU ↦ (h U).1 hU i, ?_, fun U ↦ (h U).2⟩
  rintro ⟨x, y, f⟩
  change Hom x y at f
  cases f with
  | id =>
    obtain ⟨N, M, _, _, _, _, q, rfl⟩ := exists_objectParam x
    exact ⟨.inl ⟨N, M⟩, q, rfl⟩
  | cobordism f =>
    obtain ⟨N, ε, hε, M, _, _, _, _, q, h⟩ := exists_cobordismParam f
    exact ⟨.inr ⟨N, ⟨ε, hε⟩, M⟩, q, h⟩

/-- The part of a graph lies in `ℝ^(N+1)`. -/
def IsInStage {Z : Type} (N : ℕ) (Gr : Set ((ℕ →₀ ℝ) × Z)) : Prop :=
  ∀ z ∈ Gr, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))

/-- The morphisms in `ℝ^(N+1)` form a closed set. -/
theorem isClosed_isInStage (N : ℕ) :
    IsClosed {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} := by
  refine (isFinalFamily_toArrow θ).isClosed ?_
  have key : ∀ {M Q : Type} [TopologicalSpace Q] {k : ℕ}
      {e : Q → M → EuclideanSpace ℝ (Fin (k + 1))} {l : Q → M → B} {G : Q → Set ((ℕ →₀ ℝ) × B)}
      (_ : ∀ q, (range fun m ↦ (finiteCoordinates (k + 1) (e q m), l q m)) = G q)
      (_ : ∀ m, Continuous fun q ↦ e q m), IsClosed {q | IsInStage N (G q)} := by
    intro M Q _ k e l G hG he
    have h : {q | IsInStage N (G q)} = ⋂ m, ⋂ j, ⋂ _ : N + 1 ≤ j,
        {q | finiteCoordinates (k + 1) (e q m) j = 0} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq, ← hG]
      exact forall_mem_range.trans (forall_congr' fun m ↦ mem_range_finiteCoordinates_iff)
    rw [h]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ?_ continuous_const
    simp only [finiteCoordinates_apply]
    split
    · exact (PiLp.continuous_apply 2 _ _).comp (he m)
    · exact continuous_const
  rintro (i | i)
  · exact key (fun q : ObjectParam θ i.dim i.Carrier ↦ q.range_eq) fun m ↦
      (continuous_eval_emb continuous_objectParam.snd.fst).comp (Continuous.prodMk_left m)
  · exact key (fun q : CobordismParam θ i.dim i.width i.Carrier ↦ q.range_eq) fun m ↦
      (continuous_eval_emb continuous_cobordismParam.snd.fst).comp (Continuous.prodMk_left m)

variable {θ}

/-- The coordinates of the points of a morphism are bounded, locally uniformly in the morphism. -/
theorem exists_eventually_abs_lt_arrow (f₀ : Arrow (Obj θ)) (j : ℕ) :
    ∃ C, ∀ᶠ f in @nhds _ (arrowTopology θ) f₀, ∀ z ∈ Hom.graph f.hom, |z.1 j| < C := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  let K : ObjectIndex d ⊕ CobordismIndex d → Type := Sum.elim (·.Carrier) (·.Carrier)
  let _ : ∀ i, TopologicalSpace (K i) := fun
    | .inl i => i.topology
    | .inr i => i.topology
  have _ : ∀ i, CompactSpace (K i) := fun
    | .inl i => i.compact
    | .inr i => i.compact
  let w : ∀ i, ArrowParam θ i × K i → ℝ := fun
    | .inl i => fun p ↦ |finiteCoordinates (i.dim + 1) ((ObjectParam.embedding p.1).1 p.2) j|
    | .inr i => fun p ↦ |finiteCoordinates (i.dim + 1) ((CobordismParam.embedding p.1).1 p.2) j|
  have hc : ∀ k, Continuous fun e : EuclideanSpace ℝ (Fin k) ↦ |finiteCoordinates k e j| := fun k ↦
    ((continuous_apply j).comp (continuous_coe_finiteCoordinates k)).abs
  obtain ⟨C, hC⟩ := (isFinalFamily_toArrow θ).exists_eventually_lt (w := w) (fun
    | .inl i => (hc _).comp (continuous_eval_emb (M := i.Carrier) continuous_objectParam.snd.fst)
    | .inr i =>
      (hc _).comp (continuous_eval_emb (M := i.Carrier) continuous_cobordismParam.snd.fst))
    (S := fun f ↦ (fun z ↦ |z.1 j|) '' Hom.graph f.hom) (fun
    | .inl _ => fun q ↦ (congrArg _ (ObjectParam.range_eq q).symm).trans (range_comp _ _).symm
    | .inr _ => fun q ↦ (congrArg _ (CobordismParam.range_eq q).symm).trans (range_comp _ _).symm)
    f₀
  exact ⟨C, hC.mono fun f hf z hz ↦ hf _ ⟨z, hz, rfl⟩⟩

/-- Clamping to an interval fixes its points. -/
theorem clampTime_of_mem_Icc {a b c : ℝ} (h : c ∈ Icc a b) : clampTime a b c = c := by
  rw [clampTime, min_eq_right h.2, max_eq_right h.1]

/-- The long manifold of a morphism: the product with the ends beyond the walls. -/
def arrowMember (N : ℕ) (f : Arrow (Obj θ)) :
    Member (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)) := fun e ↦
  graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ (Hom.graph f.hom))
    (timeMap (clampTime f.left.time f.right.time) e)

variable (θ) in
/-- The points between the walls of a cobordism, or near the time of an object, form an open set. -/
theorem isOpen_near (N : ℕ) : IsOpen {q : EuclideanSpace ℝ (Fin (N + 1)) ×
    {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} |
      q.1 0 ∈ Ioo q.2.1.left.time q.2.1.right.time ∨
        q.2.1.left.time = q.2.1.right.time ∧ |q.1 0 - q.2.1.left.time| < 1} := by
  have h₀ : Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) ×
      {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} ↦ q.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have h : Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) ×
      {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} ↦ q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h₁ := continuous_time_left.comp h
  have h₂ := continuous_time_right.comp h
  exact ((isOpen_lt h₁ h₀).inter (isOpen_lt h₀ h₂)).union
    ((isOpen_identities.preimage h).inter (isOpen_lt (h₀.sub h₁).abs continuous_const))

variable (θ) in
/-- **All morphisms in `ℝ^(N+1)` form a family** between their walls. -/
theorem isFamilyOn_arrowMember (N : ℕ) :
    IsFamilyOn (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)) d
      {q : EuclideanSpace ℝ (Fin (N + 1)) × {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} |
        q.1 0 ∈ Ioo q.2.1.left.time q.2.1.right.time ∨
          q.2.1.left.time = q.2.1.right.time ∧ |q.1 0 - q.2.1.left.time| < 1}
      fun f ↦ arrowMember N f.1 := by
  refine ((isFinalFamily_toArrow θ).restrict (.inl (isClosed_isInStage θ N))).isFamilyOn
    (isOpen_near θ N) ?_
  have hmap : ∀ i, Continuous fun p : EuclideanSpace ℝ (Fin (N + 1)) ×
      ↥(toArrow θ i ⁻¹' {f | IsInStage N (Hom.graph f.hom)}) ↦
        (p.1, (⟨toArrow θ i p.2.1, p.2.2⟩ : {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)})) :=
    fun i ↦ continuous_fst.prodMk ((((isFinalFamily_toArrow θ).continuous i).comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  rintro (i | i)
  · refine (isFamilyOn_objectParam (N := N) (ψ := fun q : ↥(toArrow θ (.inl i) ⁻¹'
      {f | IsInStage N (Hom.graph f.hom)}) ↦ q.1) continuous_subtype_val fun q ↦ q.2).congr
      ((isOpen_near θ N).preimage (hmap _)) (fun q hq ↦ hq.elim
        (fun h ↦ absurd (h.1.trans h.2) (lt_irrefl _)) fun h ↦ h.2) fun q _ ↦ ?_
    have h : ∀ t c : ℝ, clampTime t t c = t := fun t c ↦ by
      simp [clampTime]
    exact congrArg (fun t ↦ graphMember _ (N + 1) (planeGraph θ (ObjectParam.object q.2.1).graph)
      (q.1 + EuclideanSpace.single 0 (t - q.1 0))) (h _ _)
  · refine (isFamilyOn_cobordismParam (N := N) (ψ := fun q : ↥(toArrow θ (.inr i) ⁻¹'
      {f | IsInStage N (Hom.graph f.hom)}) ↦ q.1) continuous_subtype_val (fun q ↦ q.2)
        fun q m hm ↦ ?_).congr ((isOpen_near θ N).preimage (hmap _)) (fun q hq ↦ hq.resolve_right
        fun h ↦ (CobordismParam.cobordism q.2.1).time_lt.ne h.1) fun q hq ↦ ?_
    · refine ((boundaryModel d).isInteriorPoint_iff_not_isBoundaryPoint m).2 fun hb ↦ ?_
      rcases (mem_boundary_iff q.1 m).1 hb with h | h
      · exact hm.1.ne' h
      · exact hm.2.ne h
    · have hq' := hq.resolve_right fun h ↦ (CobordismParam.cobordism q.2.1).time_lt.ne h.1
      refine congrArg (graphMember _ (N + 1) (planeGraph θ
        (CobordismParam.cobordism q.2.1).graph)) ?_
      have h : clampTime (CobordismParam.source q.2.1).time (CobordismParam.target q.2.1).time
          (q.1 0) = q.1 0 := by
        exact clampTime_of_mem_Icc ⟨hq'.1.le, hq'.2.le⟩
      refine (congrArg (fun t ↦ q.1 + EuclideanSpace.single 0 (t - q.1 0)) h).trans ?_
      simp

end ComparisonTheorems.CobordismCategory
