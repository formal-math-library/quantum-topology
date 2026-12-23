import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.CobordismProgram.CobordismCategory.Witnesses.CurveLimits
import Canon.CobordismProgram.CobordismCategory.Witnesses.StrictSpaces
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Composition
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Cylinder
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.DiscreteEmbeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Ends
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Points
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Spikes

/-!
# Tests for the topology of the cobordism category

* The identities are a summand of the space of morphisms.
* The times of the walls and the graph of a morphism vary continuously: it is an open condition on
  the graph to meet an open set, and to lie in it.
* Source and target are continuous. The cobordisms that are diffeomorphic to a manifold are a
  summand.
* Composition is continuous, for parameters in a compactly generated space. So a string of
  composable morphisms in the nerve of `C_θ` varies continuously when the single morphisms do.
* The cobordisms of a compact family have collars of one width.
* For `d = 0` the space of the cobordisms with one point is the space of two times, a point of
  `ℝ^{N+1}` between them and a point of `B`.
* For `d = 1` the space of the objects with one point is the space of a point of `ℝ^{N+1}` and a
  point of `B` over the line of the times. So a point whose label changes is a path of objects.
* A smooth family of curves is a continuous family of morphisms. Curves that tend to a line with
  only finitely many derivatives do not tend to it as morphisms.
* The objects have the topology of `GMTW.ObjectSpace`. For `θ = id` and for oriented manifolds the
  cobordisms have that of `GMTW.MorphismSpace`, and for all `θ` its members are cobordisms,
  continuously.
-/

namespace ComparisonTheorems.CobordismCategory.TopologySanity

noncomputable section

open CategoryTheory CobordismProgram.Topological Filter Manifold Set TopologicalSpace Topology
open scoped ContDiff

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-! ### Identities -/

variable (θ) in
/-- The set of the identities. -/
def identities : Set (Arrow (Obj θ)) := range fun x ↦ Arrow.mk (𝟙 x)

/-- A cobordism is not an identity. -/
theorem mk_cobordism_notMem {x y : Obj θ} (f : Cobordism x y) :
    Arrow.mk (Hom.cobordism f : x ⟶ y) ∉ identities θ := by
  rintro ⟨z, hz⟩
  have h₁ : z = x := congrArg Arrow.left hz
  have h₂ : z = y := congrArg Arrow.right hz
  exact f.time_lt.ne (h₁ ▸ h₂ ▸ rfl)

/-- **The identities are a summand** of the space of morphisms. -/
theorem isClopen_identities : @IsClopen _ (arrowTopology θ) (identities θ) := by
  let _ := arrowTopology θ
  refine ⟨⟨isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩⟩,
    isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩⟩
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun q hq ↦ hq ⟨_, rfl⟩
  · convert isOpen_univ
    exact eq_univ_of_forall fun q ↦ mk_cobordism_notMem _
  · convert isOpen_univ
    exact eq_univ_of_forall fun q ↦ ⟨_, rfl⟩
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun q ↦ mk_cobordism_notMem _

/-! ### Times and graphs vary continuously -/

/-- **The times of the two walls vary continuously.** -/
theorem continuous_times :
    Continuous[arrowTopology θ, _] fun f : Arrow (Obj θ) ↦ (f.left.time, f.right.time) := by
  let _ := arrowTopology θ
  exact continuous_time_left.prodMk continuous_time_right

/-- The identity of the object of a parameter varies continuously. -/
theorem continuous_mk_id {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M]
    [CompactSpace M] :
    Continuous[_, arrowTopology θ] fun q : ObjectParam θ N M ↦ Arrow.mk (𝟙 q.object) := by
  let _ := arrowTopology θ
  exact continuous_def.2 fun V hV ↦ (isOpen_arrow_iff.1 hV).1 N M

/-- The cobordism of a parameter varies continuously. -/
theorem continuous_mk_cobordism {N : ℕ} {ε : ℝ} (hε : 0 < ε) {M : Type} [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] [CompactSpace M] :
    Continuous[_, arrowTopology θ] fun q : CobordismParam θ N ε M ↦
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) := by
  let _ := arrowTopology θ
  exact continuous_def.2 fun V hV ↦ (isOpen_arrow_iff.1 hV).2 N ε hε M

/-- The labelled points of an object vary continuously. -/
theorem continuous_eval_objectParam {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] :
    Continuous fun p : ObjectParam θ N M × M ↦ (p.1.embedding.1 p.2, p.1.lift p.2) :=
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (d - 1))) M
  (continuous_eval_emb continuous_objectParam.snd.fst).prodMk
    (continuous_objectParam.snd.snd.fst'.eval continuous_snd)

/-- The labelled points of a cobordism vary continuously. -/
theorem continuous_eval_cobordismParam {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] :
    Continuous fun p : CobordismParam θ N ε M × M ↦ (p.1.embedding.1 p.2, p.1.lift p.2) :=
  have := (boundaryModel d).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (BoundaryModel d) M
  (continuous_eval_emb continuous_cobordismParam.snd.fst).prodMk
    (continuous_cobordismParam.snd.snd.fst'.eval continuous_snd)

/-- For a compact family of values it is an open condition to lie in an open set. -/
theorem isOpen_setOf_forall_mem {Q M Z : Type*} [TopologicalSpace Q] [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace Z] {F : Q × M → Z} (hF : Continuous F) {O : Set Z}
    (hO : IsOpen O) : IsOpen {q | ∀ m, F (q, m) ∈ O} := by
  convert (isClosedMap_fst_of_compactSpace _ (hO.preimage hF).isClosed_compl).isOpen_compl
  ext q
  simp

/-- **It is an open condition on a morphism to meet an open set** of labelled points, open in each
`ℝ^{n+1} × B`. -/
theorem isOpen_meets {O : Set ((ℕ →₀ ℝ) × B)}
    (hO : ∀ n, IsOpen {q : EuclideanSpace ℝ (Fin (n + 1)) × B |
      (TopCat.finiteCoordinates (n + 1) q.1, q.2) ∈ O}) :
    IsOpen[arrowTopology θ] {f : Arrow (Obj θ) | (Hom.graph f.hom ∩ O).Nonempty} := by
  refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩
  · convert isOpen_iUnion fun m ↦ (hO N).preimage
      (continuous_eval_objectParam.comp (Continuous.prodMk_left m)) using 1
    ext q
    change (q.object.graph ∩ O).Nonempty ↔ _
    rw [← q.range_eq]
    simp [Set.Nonempty]
  · convert isOpen_iUnion fun m ↦ (hO N).preimage
      (continuous_eval_cobordismParam.comp (Continuous.prodMk_left m)) using 1
    ext q
    change (q.cobordism.graph ∩ O).Nonempty ↔ _
    rw [← q.range_eq]
    simp [Set.Nonempty]

/-- **It is an open condition on a morphism to lie in an open set** of labelled points, open in each
`ℝ^{n+1} × B`. -/
theorem isOpen_subset {O : Set ((ℕ →₀ ℝ) × B)}
    (hO : ∀ n, IsOpen {q : EuclideanSpace ℝ (Fin (n + 1)) × B |
      (TopCat.finiteCoordinates (n + 1) q.1, q.2) ∈ O}) :
    IsOpen[arrowTopology θ] {f : Arrow (Obj θ) | Hom.graph f.hom ⊆ O} := by
  refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩
  · convert isOpen_setOf_forall_mem (M := M) continuous_eval_objectParam (hO N) using 1
    ext q
    change q.object.graph ⊆ O ↔ _
    rw [← q.range_eq]
    exact range_subset_iff
  · convert isOpen_setOf_forall_mem (M := M) continuous_eval_cobordismParam (hO N) using 1
    ext q
    change q.cobordism.graph ⊆ O ↔ _
    rw [← q.range_eq]
    exact range_subset_iff

/-- The first `N + 1` coordinates of a point of `ℝ^∞`. -/
def firstCoordinates (N : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ Finsupp.lapply i.1

/-- A point of `ℝ^{N+1}` is given by its first `N + 1` coordinates. -/
theorem firstCoordinates_finiteCoordinates {N : ℕ} (p : EuclideanSpace ℝ (Fin (N + 1))) :
    firstCoordinates N (TopCat.finiteCoordinates (N + 1) p) = p := by
  ext i
  simp [firstCoordinates, TopCat.finiteCoordinates_apply, i.is_le.not_gt]

/-- It is an open condition on a morphism to have a point whose first coordinates and whose label
lie in an open set. -/
theorem isOpen_meets_preimage (N : ℕ) {O : Set (EuclideanSpace ℝ (Fin (N + 1)) × B)}
    (hO : IsOpen O) : IsOpen[arrowTopology θ] {f : Arrow (Obj θ) |
      (Hom.graph f.hom ∩ Prod.map (firstCoordinates N) id ⁻¹' O).Nonempty} :=
  isOpen_meets fun n ↦ hO.preimage (((firstCoordinates N ∘ₗ
    TopCat.finiteCoordinates (n + 1)).continuous_of_finiteDimensional).prodMap continuous_id)

/-! ### Source, target and the manifold -/

/-- **Source and target are continuous**, where an object has the topology of its identity. -/
theorem continuous_ends :
    Continuous[arrowTopology θ, arrowTopology θ] (fun f : Arrow (Obj θ) ↦ Arrow.mk (𝟙 f.left)) ∧
      Continuous[arrowTopology θ, arrowTopology θ] fun f : Arrow (Obj θ) ↦ Arrow.mk (𝟙 f.right) :=
  ⟨continuous_source, continuous_target⟩

variable (θ) in
/-- The cobordisms that are diffeomorphic to the compact manifold `M` with boundary. -/
def cobordismsOf (M : Type) [TopologicalSpace M] [ChartedSpace (BoundaryModel d) M] :
    Set (Arrow (Obj θ)) :=
  {f | ∃ (N : ℕ) (ε : ℝ) (M' : Type) (_ : TopologicalSpace M')
    (_ : ChartedSpace (BoundaryModel d) M') (_ : IsManifold (boundaryModel d) ∞ M')
    (_ : CompactSpace M') (q : CobordismParam θ N ε M'),
    Nonempty (M' ≃ₘ⟮boundaryModel d, boundaryModel d⟯ M) ∧
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) = f}

/-- **The cobordisms that are diffeomorphic to a manifold are a summand** of the space of morphisms.
So a path of cobordisms does not change the diffeomorphism type. -/
theorem isClopen_cobordismsOf (M : Type) [TopologicalSpace M] [ChartedSpace (BoundaryModel d) M] :
    @IsClopen _ (arrowTopology θ) (cobordismsOf θ M) := by
  let _ := arrowTopology θ
  have h₀ (x : Obj θ) : Arrow.mk (𝟙 x) ∉ cobordismsOf θ M := by
    rintro ⟨_, _, _, _, _, _, _, q, -, h⟩
    exact q.cobordism.time_lt.ne (congrArg Obj.time
      ((congrArg Arrow.left h).trans (congrArg Arrow.right h).symm))
  have key {N : ℕ} {ε : ℝ} {M' : Type} [TopologicalSpace M'] [ChartedSpace (BoundaryModel d) M']
      [IsManifold (boundaryModel d) ∞ M'] [CompactSpace M'] (q : CobordismParam θ N ε M') :
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) ∈ cobordismsOf θ M ↔
        Nonempty (M' ≃ₘ⟮boundaryModel d, boundaryModel d⟯ M) := by
    refine ⟨?_, fun h ↦ ⟨N, ε, M', _, _, ‹_›, ‹_›, q, h, rfl⟩⟩
    rintro ⟨N', ε', M'', _, _, _, _, q', ⟨Ψ⟩, h⟩
    have hg : q.cobordism.graph = q'.cobordism.graph :=
      congrArg (fun f : Arrow (Obj θ) ↦ Hom.graph f.hom) h.symm
    have hr := congrArg (image Prod.fst) (q.range_eq.trans (hg.trans q'.range_eq.symm))
    rw [← range_comp, ← range_comp] at hr
    obtain ⟨Φ, -⟩ := exists_diffeomorph_of_range_eq q.embedding q'.embedding hr
    exact ⟨Φ.trans Ψ⟩
  refine ⟨⟨isOpen_arrow_iff.2 ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ ?_⟩⟩,
    isOpen_arrow_iff.2 ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ ?_⟩⟩ <;>
  simp only [mem_compl_iff, h₀, key, isOpen_const]

/-! ### Composition -/

section Composition

variable {P : Type*} [TopologicalSpace P] [CompactlyCoherentSpace P]

/-- **Composition is continuous**, for parameters in a compactly generated space. -/
theorem continuous_comp {x y z : P → Obj θ} {f : ∀ s, x s ⟶ y s} {g : ∀ s, y s ⟶ z s}
    (hf : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s))
    (hg : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (g s)) :
    Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s ≫ g s) :=
  CobordismCategory.continuous_comp hf hg

/-- **The strings of `k + 1` composable morphisms in the nerve of `C_θ` vary continuously when the
morphisms do**, for parameters in a compactly generated space. -/
theorem continuous_strings_iff {k : ℕ}
    {σ : P → TopologicalCategory.Strings (arrowTopology θ) (k + 1)} : Continuous σ ↔
      ∀ i : Fin (k + 1), Continuous[_, arrowTopology θ] fun s ↦
        (σ s).composite (Fin.castSucc_le_succ i) := by
  let _ := arrowTopology θ
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
  refine ⟨fun h i ↦ h _ _ _, fun h i j hij ↦ ?_⟩
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 hij
    exact (continuous_source.comp (h 0)).congr fun s ↦
      congrArg Arrow.mk (CategoryTheory.Functor.map_id (σ s) 0).symm
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact (continuous_target.comp (h j)).congr fun s ↦
        congrArg Arrow.mk (CategoryTheory.Functor.map_id (σ s) _).symm
    · exact (continuous_comp (ih (Fin.le_castSucc_iff.2 hlt)) (h j)).congr fun s ↦
        congrArg Arrow.mk ((σ s).map_comp _ _).symm

end Composition

/-! ### Collars -/

/-- **The cobordisms of a compact family have collars of one width.** -/
theorem exists_collars {P : Type} [TopologicalSpace P] [CompactSpace P] {φ : P → Arrow (Obj θ)}
    (hφ : Continuous[_, arrowTopology θ] φ) : ∃ ε > 0, ∀ s, (φ s).left.time < (φ s).right.time →
      HasCollars (φ s).left.time (φ s).right.time ε (Prod.fst '' Hom.graph (φ s).hom) :=
  exists_forall_hasCollars hφ

/-! ### One labelled point -/

omit [TopologicalSpace B] in
/-- A single labelled point meets a set of first coordinates and labels if it lies in it. -/
theorem nonempty_iff {N : ℕ} {G : Set ((ℕ →₀ ℝ) × B)} {p : EuclideanSpace ℝ (Fin (N + 1)) × B}
    (h : G = {(TopCat.finiteCoordinates (N + 1) p.1, p.2)})
    (O : Set (EuclideanSpace ℝ (Fin (N + 1)) × B)) :
    (G ∩ Prod.map (firstCoordinates N) id ⁻¹' O).Nonempty ↔ p ∈ O := by
  rw [h]
  simp [firstCoordinates_finiteCoordinates]

/-- The manifold with one point. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 0)

/-- The embedding of the manifold with one point that has a given value. -/
def pointEmb {N : ℕ} (p : EuclideanSpace ℝ (Fin (N + 1))) :
    Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 0) Point :=
  DimensionZero.embOfInjective (fun _ ↦ p) fun _ _ _ ↦ Subsingleton.elim _ _

/-- The embedding of one point depends continuously on its value. -/
theorem continuous_pointEmb {N : ℕ} : Continuous (pointEmb (N := N)) :=
  DimensionZero.continuous_emb_iff.2 fun _ ↦ continuous_id

section OneCobordism

variable {θ : C(B, TopCat.infiniteGrassmannian 0)} {N : ℕ}

instance : ChartedSpace (BoundaryModel 0) Point := inferInstanceAs (ChartedSpace Point Point)

instance : IsManifold (boundaryModel 0) ∞ Point := inferInstanceAs (IsManifold (𝓡 0) ∞ Point)

/-- Two times, a point of `ℝ^{N+1}` strictly between them, and a point of `B`. -/
def LabelledPoint (B : Type) [TopologicalSpace B] (N : ℕ) : Type :=
  {q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (N + 1)) × B // q.2.1 0 ∈ Ioo q.1.1 q.1.2}

instance : TopologicalSpace (LabelledPoint B N) :=
  inferInstanceAs (TopologicalSpace
    {q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (N + 1)) × B // q.2.1 0 ∈ Ioo q.1.1 q.1.2})

/-- For `d = 0` a labelled point between two times is a cobordism. -/
theorem exists_pointCobordism (q : LabelledPoint B N) :
    ∃ f : Cobordism (emptyObj θ q.1.1.1) (emptyObj θ q.1.1.2),
      f.graph = {(TopCat.finiteCoordinates (N + 1) q.1.2.1, q.1.2.2)} :=
  exists_cobordism_iff.2 ⟨q.2.1.trans q.2.2, finite_singleton _, injOn_singleton _ _, by
    rintro _ rfl
    exact (finiteCoordinates_succ_zero q.1.2.1).symm ▸ q.2⟩

variable (θ) in
/-- The cobordism that consists of one point. -/
def pointArrow (q : LabelledPoint B N) : Arrow (Obj θ) :=
  Arrow.mk (Hom.cobordism (exists_pointCobordism q).choose :
    emptyObj θ q.1.1.1 ⟶ emptyObj θ q.1.1.2)

/-- The graph of this cobordism is the labelled point. -/
theorem graph_pointArrow (q : LabelledPoint B N) : Hom.graph (pointArrow θ q).hom =
    {(TopCat.finiteCoordinates (N + 1) q.1.2.1, q.1.2.2)} :=
  (exists_pointCobordism q).choose_spec

/-- This cobordism depends continuously on the labelled point and the two times. -/
theorem continuous_pointArrow : Continuous[_, arrowTopology θ] (pointArrow θ (N := N)) := by
  let _ := arrowTopology θ
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  obtain ⟨ε, hε, h₁, h₂⟩ : ∃ ε > 0, q₀.1.1.1 + ε < q₀.1.2.1 0 ∧ q₀.1.2.1 0 < q₀.1.1.2 - ε := by
    have h := q₀.2
    refine ⟨min (q₀.1.2.1 0 - q₀.1.1.1) (q₀.1.1.2 - q₀.1.2.1 0) / 2, ?_, ?_, ?_⟩
    · exact half_pos (lt_min (sub_pos.2 h.1) (sub_pos.2 h.2))
    · linarith [min_le_left (q₀.1.2.1 0 - q₀.1.1.1) (q₀.1.1.2 - q₀.1.2.1 0), h.1]
    · linarith [min_le_right (q₀.1.2.1 0 - q₀.1.1.1) (q₀.1.1.2 - q₀.1.2.1 0), h.2]
  let U : Set (LabelledPoint B N) := {q | q.1.1.1 + ε < q.1.2.1 0 ∧ q.1.2.1 0 < q.1.1.2 - ε}
  have hc : Continuous fun q : LabelledPoint B N ↦ q.1 := continuous_subtype_val
  have hp : Continuous fun q : LabelledPoint B N ↦ q.1.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp hc.snd.fst
  have hU : IsOpen U := (isOpen_lt (hc.fst.fst.add continuous_const) hp).inter
    (isOpen_lt hp (hc.fst.snd.sub continuous_const))
  let g (q : U) : CobordismParam θ N ε Point :=
    ⟨emptyObj θ q.1.1.1.1, emptyObj θ q.1.1.1.2, (exists_pointCobordism q.1).choose,
      pointEmb q.1.1.2.1, ContinuousMap.const _ q.1.1.2.2, by
        rw [(exists_pointCobordism q.1).choose_spec]
        exact range_const (ι := Point)
          (c := (TopCat.finiteCoordinates (N + 1) q.1.1.2.1, q.1.1.2.2)), by
        rw [(exists_pointCobordism q.1).choose_spec, image_singleton]
        have hq : q.1.1.1.1 + ε < q.1.1.2.1 0 ∧ q.1.1.2.1 0 < q.1.1.1.2 - ε := q.2
        have ha : (emptyObj θ q.1.1.1.1).time = q.1.1.1.1 := rfl
        have hb : (emptyObj θ q.1.1.1.2).time = q.1.1.1.2 := rfl
        refine fun v ↦ ⟨fun t ht ↦ iff_of_false ?_ ?_, fun t ht ↦ iff_of_false ?_ ?_⟩ <;>
          intro h <;> have h' := DFunLike.congr_fun h 0 <;>
          rw [atTime_zero, finiteCoordinates_succ_zero] at h' <;>
          linarith [hq.1, hq.2, ht.1, ht.2]⟩
  have hg : Continuous g := continuous_induced_rng.2 (by
    have hc' := hc.comp (continuous_subtype_val (p := (· ∈ U)))
    exact hc'.fst.prodMk ((continuous_pointEmb.comp hc'.snd.fst).prodMk
      (ContinuousMap.continuous_const'.comp hc'.snd.snd)))
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q₀, h₁, h₂⟩)).1
    ((continuous_mk_cobordism hε).comp hg).continuousAt

/-- **The space of the cobordisms with one point**, for `d = 0`: it is the space of two times, a
point of `ℝ^{N+1}` between them and a point of `B`. -/
theorem isEmbedding_pointArrow :
    @IsEmbedding _ _ _ (arrowTopology θ) (pointArrow θ (N := N)) := by
  let _ := arrowTopology θ
  refine ⟨⟨le_antisymm continuous_pointArrow.le_induced ?_⟩, fun q q' h ↦ ?_⟩
  · refine continuous_iff_le_induced.1 (?_ : Continuous[induced (pointArrow θ) _, _] Subtype.val)
    refine @Continuous.prodMk _ _ _ _ _ (_) _ _ ?_ (continuous_def.2 fun O hO ↦
      ⟨_, isOpen_meets_preimage N hO, ext fun q ↦ nonempty_iff (graph_pointArrow q) O⟩)
    exact @Continuous.prodMk _ _ _ _ _ (_) _ _
      (@Continuous.comp _ _ _ (_) _ _ (pointArrow θ) _ continuous_time_left continuous_induced_dom)
      (@Continuous.comp _ _ _ (_) _ _ (pointArrow θ) _ continuous_time_right continuous_induced_dom)
  · refine Subtype.ext (Prod.ext (Prod.ext (congrArg (fun f : Arrow (Obj θ) ↦ f.left.time) h)
      (congrArg (fun f : Arrow (Obj θ) ↦ f.right.time) h)) ?_)
    exact ((nonempty_iff (graph_pointArrow q') {q.1.2}).1
      (h ▸ (nonempty_iff (graph_pointArrow q) {q.1.2}).2 rfl)).symm

end OneCobordism

section OneObject

variable {θ : C(B, TopCat.infiniteGrassmannian 1)} {N : ℕ}

variable (θ N) in
/-- A point of `ℝ^{N+1}` and a point of `B` over the line of the times. -/
def LabelledObject : Type :=
  {q : EuclideanSpace ℝ (Fin (N + 1)) × B // (θ q.2).1 = Submodule.span ℝ {Finsupp.single 0 1}}

instance : TopologicalSpace (LabelledObject θ N) :=
  inferInstanceAs (TopologicalSpace {q : EuclideanSpace ℝ (Fin (N + 1)) × B //
    (θ q.2).1 = Submodule.span ℝ {Finsupp.single 0 1}})

/-- For `d = 1` a labelled point over the line of the times is an object. -/
theorem exists_pointObj (q : LabelledObject θ N) : ∃ x : Obj θ, x.time = q.1.1 0 ∧
    x.graph = {(TopCat.finiteCoordinates (N + 1) q.1.1, q.1.2)} :=
  exists_obj_iff.2 ⟨finite_singleton _, injOn_singleton _ _, by
    rintro _ rfl
    exact ⟨finiteCoordinates_succ_zero q.1.1, q.2⟩⟩

/-- The identity of the object that consists of one point. -/
def pointIdentity (q : LabelledObject θ N) : Arrow (Obj θ) :=
  Arrow.mk (𝟙 (exists_pointObj q).choose)

/-- The graph of this identity is the labelled point. -/
theorem graph_pointIdentity (q : LabelledObject θ N) :
    Hom.graph (pointIdentity q).hom = {(TopCat.finiteCoordinates (N + 1) q.1.1, q.1.2)} :=
  (exists_pointObj q).choose_spec.2

/-- This identity depends continuously on the labelled point. -/
theorem continuous_pointIdentity :
    Continuous[_, arrowTopology θ] (pointIdentity (θ := θ) (N := N)) := by
  let _ := arrowTopology θ
  let g (q : LabelledObject θ N) : ObjectParam θ N Point :=
    ⟨(exists_pointObj q).choose, pointEmb q.1.1, ContinuousMap.const _ q.1.2, by
      rw [(exists_pointObj q).choose_spec.2]
      exact range_const (ι := Point) (c := (TopCat.finiteCoordinates (N + 1) q.1.1, q.1.2))⟩
  have hc : Continuous fun q : LabelledObject θ N ↦ q.1 := continuous_subtype_val
  have hg : Continuous g := continuous_induced_rng.2 ((((PiLp.continuous_apply 2 _ 0).comp
    hc.fst).congr fun q ↦ (exists_pointObj q).choose_spec.1.symm).prodMk
      ((continuous_pointEmb.comp hc.fst).prodMk (ContinuousMap.continuous_const'.comp hc.snd)))
  exact (continuous_mk_id (θ := θ)).comp hg

/-- **The space of the objects with one point**, for `d = 1`: it is the space of a point of
`ℝ^{N+1}` and a point of `B` over the line of the times. -/
theorem isEmbedding_pointIdentity :
    @IsEmbedding _ _ _ (arrowTopology θ) (pointIdentity (θ := θ) (N := N)) := by
  let _ := arrowTopology θ
  refine ⟨⟨le_antisymm continuous_pointIdentity.le_induced ?_⟩, fun q q' h ↦ ?_⟩
  · refine continuous_iff_le_induced.1 (?_ : Continuous[induced pointIdentity _, _] Subtype.val)
    exact continuous_def.2 fun O hO ↦
      ⟨_, isOpen_meets_preimage N hO, ext fun q ↦ nonempty_iff (graph_pointIdentity q) O⟩
  · exact Subtype.ext ((nonempty_iff (graph_pointIdentity q') {q.1}).1
      (h ▸ (nonempty_iff (graph_pointIdentity q) {q.1}).2 rfl)).symm

end OneObject

/-- **A point with a moving label is a path of objects.** -/
theorem continuous_slice_labelledPoint (g : C(ℝ, ℝ)) :
    Continuous[_, arrowTopology _] fun t ↦ Arrow.mk (𝟙 ((labelledPoint g).slice t)) := by
  let φ (t : ℝ) : ObjectParam (d := 1) .fst 0 Point :=
    ⟨(labelledPoint g).slice t, pointEmb (WithLp.toLp 2 fun _ ↦ t), .const _ (timeLine, g t), by
      rw [graph_slice_labelledPoint]
      refine range_eq_singleton_iff.2 fun _ ↦ Prod.ext ?_ rfl
      refine (finiteCoordinates_succ _).trans ?_
      rw [Subsingleton.elim (forgetTime 0 _) 0, map_zero, map_zero, add_zero]
      rfl⟩
  have hφ : Continuous φ := continuous_induced_rng.2 <| continuous_id.prodMk <|
    (continuous_pointEmb.comp (by fun_prop)).prodMk
      (ContinuousMap.continuous_const'.comp (by fun_prop))
  let _ := arrowTopology (d := 1) (.fst : C(TopCat.infiniteGrassmannian 1 × ℝ, _))
  exact continuous_mk_id.comp hφ

/-! ### Curves -/

/-- **A smooth family of curves is a continuous family of morphisms**, if they are straight near the
walls, all at the same distance. -/
theorem continuous_arrow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u : P → Profile}
    (hu : ContDiff ℝ ∞ fun q : P × ℝ ↦ (u q.1).toFun q.2) {ε : ℝ} (hε : ε ∈ Ioc 0 1)
    (h : ∀ s, ∀ t ∉ Icc ε (1 - ε), (u s).toFun t = 0) :
    Continuous[_, arrowTopology (lineThrough 2)] fun s ↦ (u s).arrow := by
  let c : ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := inferInstance
  let _ : ChartedSpace (BoundaryModel 1) (Icc (0 : ℝ) 1) := c
  have hc : IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1) := inferInstance
  have : IsManifold (boundaryModel 1) ∞ (Icc (0 : ℝ) 1) := hc
  let q (s : P) : CobordismParam (lineThrough 2) 1 ε (Icc (0 : ℝ) 1) :=
    ⟨_, _, (u s).curve, (u s).embedding, (u s).lift, (u s).range_embedding,
      (u s).hasCollars hε.2 (h s)⟩
  have hq : Continuous q := continuous_induced_rng.2 <|
    (continuous_const (y := ((0 : ℝ), (1 : ℝ)))).prodMk <|
      (Profile.continuous_embedding hu continuous_id fun _ _ ↦ rfl).prodMk
        (Profile.continuous_lift hu continuous_id fun _ _ ↦ rfl)
  let _ := arrowTopology (lineThrough 2)
  exact (continuous_mk_cobordism hε.1).comp hq

/-- **The topology is `C^∞`.** For every `k > 0` there are curves that tend to a straight line with
all derivatives of order less than `k`, but not in the space of morphisms. -/
theorem not_tendsto_arrow_spike {k : ℕ} (hk : k ≠ 0) :
    (∀ i < k, TendstoUniformly (fun n ↦ iteratedDeriv i (spike k n).toFun) 0 atTop) ∧
      ¬ Tendsto (fun n ↦ (spike k n).arrow) atTop
        (@nhds _ (arrowTopology (lineThrough 2)) flat.arrow) := by
  refine ⟨fun i hi ↦ tendstoUniformly_iteratedDeriv_spike hi, fun h ↦ ?_⟩
  let _ := arrowTopology (lineThrough 2)
  have hk' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  let U : Set (Arrow (Obj (lineThrough 2))) := {f | ∀ n, ¬ (f.left.time = 0 ∧ f.right.time = 1 ∧
    Prod.fst '' Hom.graph f.hom = Prod.fst '' (spike k n).graph)}
  have hU : IsOpen U := by
    refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩
    · convert isOpen_univ
      exact eq_univ_of_forall fun q n hn ↦ zero_ne_one (hn.1.symm.trans hn.2.1)
    · convert (isClosed_iUnion_curveParam (N := N) (ε := ε) (M := M) (u := spike k) hk hk'
        (fun n i hi ↦ ?_) (fun n ↦ ?_) ?_).isOpen_compl
      · ext q
        simp [U, curveParam, Hom.graph]
      · rw [iteratedDeriv_spike, if_neg hi.ne, Nat.cast_zero]
      · rw [iteratedDeriv_spike, if_pos rfl]
      · simpa using tendstoUniformly_iteratedDeriv_spike (Nat.pos_of_ne_zero hk)
  have h₀ : flat.arrow ∈ U := fun n ⟨_, _, hn⟩ ↦ by
    have h₁ : (spike k n).toFun =ᶠ[𝓝 (1 / 2)] 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with t ht
      exact Finsupp.single_injective 0
        (flat.mem_image_graph_iff.1 (hn.ge ((spike k n).mem_image_graph_iff.2 ⟨ht, rfl⟩))).2
    have h₃ := (iteratedDeriv_spike k n k).symm.trans (h₁.iteratedDeriv_eq k)
    rw [if_pos rfl] at h₃
    exact hk' (h₃.trans (by simp))
  obtain ⟨n, hn⟩ := (h.eventually (hU.mem_nhds h₀)).exists
  exact hn n ⟨rfl, rfl, rfl⟩

/-! ### The spaces of `GMTW.nerve` -/

section Nerve

/-- **The space of objects is that of `GMTW.nerve`.** -/
theorem exists_isOpenEmbedding_objectSpace : ∃ F : GMTW.ObjectSpace θ → Arrow (Obj θ),
    @IsOpenEmbedding _ _ _ (arrowTopology θ) F ∧
      ∀ o, ∃ x, F o = Arrow.mk (𝟙 x) ∧ o.1 = (x.time, x.graph) :=
  ⟨_, isOpenEmbedding_objectArrow, fun o ↦
    ⟨_, rfl, (congrArg Subtype.val ((objectEquiv θ).apply_symm_apply o)).symm⟩⟩

variable {n : ℕ} {θ : C(B, TopCat.infiniteGrassmannian (n + 1))}

/-- **The morphisms of `GMTW.nerve` that are no identities are cobordisms, continuously.** -/
theorem exists_continuous_morphismSpace : ∃ F : GMTW.MorphismSpace θ → Arrow (Obj θ),
    Continuous[_, arrowTopology θ] F ∧
      ∀ f, f.1 = (((F f).left.time, (F f).right.time), Hom.graph (F f).hom) :=
  ⟨_, continuous_morphismArrow, fun _ ↦ morphismArrow_eq_iff.1 rfl⟩

/-- **If the fibres of `θ` are totally disconnected, the space of morphisms is that of
`GMTW.nerve`**, the identities being a summand. So it is without structures, for `θ = id`, and for
oriented manifolds, where `θ` is a double covering. -/
theorem exists_isHomeomorph (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) :
    ∃ F : GMTW.ObjectSpace θ ⊕ GMTW.MorphismSpace θ → Arrow (Obj θ),
      @IsHomeomorph _ _ _ (arrowTopology θ) F ∧
      (∀ o, ∃ x, F (.inl o) = Arrow.mk (𝟙 x) ∧ o.1 = (x.time, x.graph)) ∧
      ∀ f, f.1 = (((F (.inr f)).left.time, (F (.inr f)).right.time), Hom.graph (F (.inr f)).hom) :=
  ⟨_, isHomeomorph_sumElim hθ, fun o ↦
    ⟨_, rfl, (congrArg Subtype.val ((objectEquiv θ).apply_symm_apply o)).symm⟩,
    fun _ ↦ morphismArrow_eq_iff.1 rfl⟩

end Nerve

end

end ComparisonTheorems.CobordismCategory.TopologySanity
