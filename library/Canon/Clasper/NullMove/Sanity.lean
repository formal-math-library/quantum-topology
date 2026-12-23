/-
Tests of null claspers and of null moves.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.NullExample
import Canon.Lemmas.FurtherTheory.NullMove.ChartLoop
import Canon.Lemmas.FurtherTheory.NullMove.Colours
import Canon.Lemmas.FurtherTheory.NullMove.HomologySphere
import Canon.Lemmas.FurtherTheory.NullMove.OffKnot
import Canon.Lemmas.FurtherTheory.NullMove.Trefoil
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold3.LinkingClassSymm
import Canon.Manifold.Orientation.Sanity

/-!
# Tests of null claspers and of null moves

* In the 3-sphere a null clasper is one whose leaves have linking number zero with the knot; the
  flat Y-clasper is null for a distant circle, and it is not null for a circle through the hole
  of one of its leaves.
* In every oriented 3-manifold a flat Y-clasper and a flat tree clasper with two nodes and four
  leaves, in a chart which misses the knot, are null; a clasper without nodes is not.
* Surgery on a flat Y-clasper in a chart which misses the knot gives the pair back.
* Surgery on no clasper gives the knot back, up to isotopy, and also its image under every
  orientation-preserving diffeomorphism onto an oriented 3-manifold; it never gives a knot of
  `ℝ³` from one of the 3-sphere.
* There is no simultaneous surgery on two copies of one clasper.
* In a closed oriented 3-manifold simultaneous surgery on disjoint null claspers has a result, one
  up to orientation-preserving diffeomorphism and isotopy of the knot.  It is surgery on one clasper
  after another, and for one clasper the new manifold is the result of surgery on this clasper.
* Surgery on connected null claspers turns integral homology spheres into integral homology spheres.
* A move which changes the pair: surgery on a null Y-clasper of the 3-sphere with a result which is
  not simply connected.
* Surgery on a null Y-clasper does not change to which metabelian groups the group of a knot of the
  3-sphere has a homomorphism with non-commutative image; so it never turns the unknot into the
  trefoil.
-/

noncomputable section

namespace Clasper

namespace NullMoveSanity

open scoped Manifold ContDiff
open Metric

/-- Example. The flat Y-clasper beside a distant circle is a null clasper for it. -/
theorem isNullClasper_farY : farY.IsNullClasper farKnot.toSphere := by
  refine ⟨(GraphClasper.isAllowable_iff_of_isConnected ?_).2 ⟨rfl, Nat.one_pos⟩, Nat.one_pos,
    fun ends twist χ hA l L h0 h1 =>
      (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber _).2
        (sphereLinkingNumber_eq_zero_of_farKnot h0 fun t => ?_)⟩
  · rw [farY, nullY, GraphClasper.carrier_map]
    exact isConnected_flatY_carrier.image _ contMDiff_modelToSphere.continuous.continuousOn
  · have hmem := FurtherTheory.NullMove.core_mem_stdAnnulus t
    have : L 1 t ∈ farY.leaf l := by
      rw [hA.2.2.1 l, h1]
      exact Set.mem_image_of_mem _ hmem
    obtain ⟨p, ⟨q, hq, rfl⟩, hp⟩ := this
    exact ⟨_, by simpa [slotRot, stdFlip] using hq.1.1, hp.symm⟩

/-- Non-example. The flat Y-clasper is not null for a circle through the hole of one of its
leaves. -/
theorem not_isNullClasper_threadY : ¬ threadY.IsNullClasper threadKnot.toSphere := by
  rintro ⟨-, -, h⟩
  refine sphereLinkingNumber_threadLink_ne_zero
    ((Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber _).1
      (h flatYEnds (fun _ => false) _ (isAtlas_nullY _ _) (0 : Fin 3) threadLink.toSphere
        (fun t => rfl) fun t => ?_))
  show Knot.stereoInv (leafCoreZero t) =
    Knot.stereoInv (modelToEuclidean (slotRot 0 (stdFlip false (0, _))))
  congr 1
  rw [stdFlip_false, modelToEuclidean_eq]
  ext i
  fin_cases i <;>
    simp [leafCoreZero, slotRot, slotDir_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- Property (the case of the 3-sphere). A clasper of the 3-sphere is null exactly when it is
allowable with a node and its leaves have linking number zero with the knot. -/
theorem isNullClasper_sphere_iff {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : GraphClasper (Manifold.sphereOrientation 3) K.carrier) :
    G.IsNullClasper K ↔ G.IsAllowable ∧ 0 < G.numNodes ∧
      ∀ ends twist χ,
        IsAtlas (Manifold.sphereOrientation 3) K.carrier G.leaf G.diskLeaf G.node G.edge ends twist
          χ →
        ∀ (l : Fin G.numLeaves) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
          (∀ t, L 0 t = K 0 t) →
          (∀ t : ℝ, L 1 t =
            χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) →
          L.sphereLinkingNumber 0 1 = 0 := by
  refine and_congr_right' (and_congr_right' ?_)
  exact ⟨fun h ends twist χ hA l L h0 h1 =>
      (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber _).1 (h ends twist χ hA l L h0 h1),
    fun h ends twist χ hA l L h0 h1 =>
      (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber _).2 (h ends twist χ hA l L h0 h1)⟩

section Chart

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {j : ℝ × ℂ → M} (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hinj : Function.Injective j)
  (hor : stdOr.Preserves o j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)

omit [T2Space M] in
/-- Example. In every oriented 3-manifold the flat Y-clasper in a chart which misses the knot is
null. -/
theorem isNullClasper_map_flatY (hK : ∀ x, j x ∉ K.carrier) :
    ((flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)).map o K.carrier j hj hinj hor
      hint (fun x => iff_of_false (hK x) id)).IsNullClasper K := by
  refine ⟨(GraphClasper.isAllowable_iff_of_isConnected ?_).2 ⟨rfl, Nat.one_pos⟩, Nat.one_pos,
    fun ends twist χ hA l L h0 h1 =>
      FurtherTheory.NullMove.linkingHomology_eq_one_of_range hj.continuous hinj hK L h0
        fun t => ?_⟩
  · erw [GraphClasper.carrier_map]
    exact isConnected_flatY_carrier.image _ hj.continuous.continuousOn
  · have h := Set.mem_image_of_mem (χ (Sum.inl l)) (FurtherTheory.NullMove.core_mem_stdAnnulus t)
    rw [← h1, ← hA.2.2.1 l] at h
    obtain ⟨q, -, hq⟩ := h
    exact ⟨q, hq⟩

omit [T2Space M] in
/-- Example (not only Y-claspers). The flat tree clasper with two nodes and four leaves in a chart
which misses the knot is null. -/
theorem isNullClasper_map_hTree (hK : ∀ x, j x ∉ K.carrier) :
    (hTree.map o K.carrier j hj hinj hor hint (fun x => iff_of_false (hK x) id)).IsNullClasper K ∧
      hTree.numNodes = 2 ∧ hTree.numLeaves = 4 := by
  refine ⟨⟨(GraphClasper.isAllowable_iff_of_isConnected ?_).2 ⟨rfl, Nat.zero_lt_two⟩,
    Nat.zero_lt_two, fun ends twist χ hA l L h0 h1 =>
      FurtherTheory.NullMove.linkingHomology_eq_one_of_range hj.continuous hinj hK L h0
        fun t => ?_⟩, rfl, rfl⟩
  · erw [GraphClasper.carrier_map]
    exact isConnected_hTree_carrier.image _ hj.continuous.continuousOn
  · have h := Set.mem_image_of_mem (χ (Sum.inl l)) (FurtherTheory.NullMove.core_mem_stdAnnulus t)
    rw [← h1, ← hA.2.2.1 l] at h
    obtain ⟨q, -, hq⟩ := h
    exact ⟨q, hq⟩

omit [T2Space M] in
/-- Non-example. A clasper without nodes, the kind left out by the source, is not null. -/
theorem not_isNullClasper_of_numNodes_eq_zero {G : GraphClasper o K.carrier}
    (h : G.numNodes = 0) : ¬ G.IsNullClasper K := fun hG => absurd hG.2.1 (by omega)

/-- Example. Surgery on the flat Y-clasper in a chart which misses the knot gives the pair
back: its three leaves bound discs. -/
theorem isNullSurgeryResult_map_flatY (hK : ∀ x, j x ∉ K.carrier) :
    IsNullSurgeryResult K
      (fun _ : Fin 1 => (flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)).map o
        K.carrier j hj hinj hor hint (fun x => iff_of_false (hK x) id))
      Finset.univ o K := by
  obtain ⟨f, C, hC, hfC, hf⟩ := exists_isTubeExchange_slotTube
  have hN := (isSurgeryTube_flatY_slotTube (γ := (∅ : Set (ℝ × ℂ))) (hl := fun _ _ _ => id)
    (hn := fun _ _ => id)).map (o' := o) (γ' := K.carrier) (hj := hj) (hinj := hinj) (hor := hor)
    (hint := hint) (hγ := fun x => iff_of_false (hK x) id)
  have hcl := (isSurgeryTube_flatY_slotTube (γ := (∅ : Set (ℝ × ℂ))) (hl := fun _ _ _ => id)
    (hn := fun _ _ => id)).isCompact_tubeCores.isClosed
  have hF : IsTubeExchange o (fun x => j ∘ slotTube x) (fun x => j ∘ slotNu x)
      (Function.extend j (j ∘ f) id) := hf.map hcl hC hfC hj hinj hor
  have hout : ∀ t, K 0 t ∉ Set.range j := fun t ⟨x, hx⟩ =>
    hK x (Set.mem_iUnion.2 ⟨0, t, hx.symm⟩)
  let e : (Σ _ : (Finset.univ : Finset (Fin 1)), Fin 3 × Bool) ≃ Fin 3 × Bool :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨⟨0, Finset.mem_univ _⟩, x⟩
      left_inv := fun x => by obtain ⟨⟨i, hi⟩, x⟩ := x; obtain rfl := Subsingleton.elim i 0; rfl
      right_inv := fun _ => rfl }
  refine ⟨_, fun _ x => j ∘ slotTube x, Function.extend j (j ∘ f) id, _, K,
    fun i _ => ⟨hN, fun t ht => ?_⟩, ?_, IsFramedSurgery.reindex e ⟨hN.isFramedTubes, hF⟩,
    fun t => ?_, Knot.Link.IsotopicB.refl _⟩
  · obtain ⟨x, -, hx⟩ := ht
    exact hout t ⟨x, hx⟩
  · intro a _ b _ hab
    exact (hab (Subsingleton.elim a b)).elim
  · rw [Function.extend_apply' _ _ _ (hout t)]
    rfl

end Chart

variable {m : ℕ} {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Value. Surgery on no clasper gives every knot isotopic to the given one. -/
theorem isNullSurgeryResult_empty
    (G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier) (h : K.IsotopicB K') :
    IsNullSurgeryResult K G ∅ (Manifold.sphereOrientation 3) K' := by
  have : IsEmpty (Σ i : (∅ : Finset (Fin m)), Fin (G i).numEdges × Bool) :=
    ⟨fun x => (Finset.notMem_empty _ x.1.2).elim⟩
  refine ⟨fun _ => ∅, fun _ _ q => K 0 q.1, id, fun _ q => K 0 q.1, K, fun i hi => by simp at hi,
    by simp, ⟨⟨inferInstance, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩, contMDiffOn_id, Set.injOn_id _,
      fun p _ => Manifold.Orientation.preservesAt_id_self _ p, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_,
      fun x => isEmptyElim x⟩, fun t => rfl, h⟩
  simp [GraphClasper.tubeCores]

/-- Property. Surgery on no clasper gives the image of the pair under every
orientation-preserving diffeomorphism onto an oriented 3-manifold. -/
theorem isNullSurgeryResult_empty_diffeo {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1}
    (G : Fin m → GraphClasper o K.carrier) {h : M → M'}
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hb : Function.Bijective h)
    (ho : ∀ p, o.PreservesAt o' h p) (hK : ∀ t, K' 0 t = h (K 0 t)) :
    IsNullSurgeryResult K G ∅ o' K' := by
  have : IsEmpty (Σ i : (∅ : Finset (Fin m)), Fin (G i).numEdges × Bool) :=
    ⟨fun x => (Finset.notMem_empty _ x.1.2).elim⟩
  refine ⟨fun _ => ∅, fun _ _ q => K 0 q.1, h, fun _ q => K' 0 q.1, K', fun i hi => by simp at hi,
    by simp, ⟨⟨inferInstance, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩, hs.contMDiffOn, hb.1.injOn, fun p _ => ho p,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, ?_, fun x => isEmptyElim x⟩, hK, Knot.Link.IsotopicB.refl _⟩
  simp [GraphClasper.tubeCores, hb.2.range_eq]

/-- Non-example (the manifold matters). Surgery on no clasper does not turn a pair in the
3-sphere into one in `ℝ³`, which is not compact. -/
theorem not_isNullSurgeryResult_empty_euclidean
    (G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier)
    (o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (K₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsNullSurgeryResult K G ∅ o' K₂ := by
  rintro ⟨U, κ, f, ν, K₁, -, -, ⟨-, hsm, -, -, -, -, -, -, hcov, -⟩, -⟩
  have : IsEmpty (Σ i : (∅ : Finset (Fin m)), Fin (G i).numEdges × Bool) :=
    ⟨fun x => (Finset.notMem_empty _ x.1.2).elim⟩
  simp [GraphClasper.tubeCores] at hsm hcov
  have : CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
    ⟨hcov ▸ isCompact_range (contMDiffOn_univ.1 hsm).continuous⟩
  have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))
  exact not_compactSpace_iff.2 ‹NoncompactSpace _› ‹CompactSpace _›

/-- Property. The result is only fixed up to isotopy. -/
theorem isNullSurgeryResult_trans {G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier}
    {I : Finset (Fin m)} {K'' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) K') (h' : K'.IsotopicB K'') :
    IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) K'' := by
  obtain ⟨U, κ, f, ν, K₁, h1, h2, h3, h4, h5⟩ := h
  exact ⟨U, κ, f, ν, K₁, h1, h2, h3, h4, h5.trans h'⟩

/-- Non-example. Two copies of one clasper have no disjoint neighbourhoods, so there is no
surgery on both of them; surgery on none of them exists. -/
theorem not_isNullSurgeryResult_twice (K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsNullSurgeryResult farKnot.toSphere (fun _ : Fin 2 => farY) Finset.univ
        (Manifold.sphereOrientation 3) K₂ ∧
      IsNullSurgeryResult farKnot.toSphere (fun _ : Fin 2 => farY) ∅
        (Manifold.sphereOrientation 3) farKnot.toSphere := by
  refine ⟨?_, isNullSurgeryResult_empty _ (Knot.Link.IsotopicB.refl _)⟩
  rintro ⟨U, κ, f, ν, K₁, hU, hd, -⟩
  obtain ⟨p, hp⟩ := farY.node_nonempty (0 : Fin 1)
  have hmem : ∀ i, p ∈ U i := fun i => by
    obtain ⟨ends, twist, χ, hA, hN, -⟩ := (hU i (Finset.mem_univ i)).1
    rw [hA.2.2.2.2.1 (0 : Fin 1)] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hN]
    exact Set.mem_iUnion.2 ⟨_, Set.mem_image_of_mem _
      (show q ∈ nodeDomain from Or.inl ⟨by simp [hq.1], lt_of_le_of_lt hq.2.1 (by norm_num)⟩)⟩
  exact Set.disjoint_left.1 (hd (Finset.mem_coe.2 (Finset.mem_univ (0 : Fin 2)))
    (Finset.mem_coe.2 (Finset.mem_univ 1)) (by decide)) (hmem 0) (hmem 1)

/-! ### The result of simultaneous surgery -/

section Result

open StatementNotions.NullType

/-- Property (uniqueness). The results of simultaneous surgery are one pair up to
orientation-preserving diffeomorphism of the manifold and isotopy of the knot. -/
theorem isNullSurgeryResult_iff {M M₁ M₂ : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁] [TopologicalSpace M₂]
    [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂]
    {o : Manifold.Orientation (𝓡 3) M} {o₁ : Manifold.Orientation (𝓡 3) M₁}
    {o₂ : Manifold.Orientation (𝓡 3) M₂} {K : Knot.Link (𝓡 3) M 1} {K₁ : Knot.Link (𝓡 3) M₁ 1}
    {K₂ : Knot.Link (𝓡 3) M₂ 1} {G : Fin m → GraphClasper o K.carrier} {I : Finset (Fin m)}
    (h : IsNullSurgeryResult K G I o₁ K₁) :
    IsNullSurgeryResult K G I o₂ K₂ ↔
      ∃ g : M₁ ≃ₘ⟮𝓡 3, 𝓡 3⟯ M₂, o₁.Preserves o₂ g ∧ (K₁.mapDiffeo g).IsotopicB K₂ :=
  FurtherTheory.NullMove.isNullSurgeryResult_iff h

variable {Y N : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) Y.carrier 1}
  {L' : Knot.Link (𝓡 3) N.carrier 1} {G : Fin m → GraphClasper Y.orientation L.carrier}
  {I : Finset (Fin m)} {C : GraphClasper Y.orientation L.carrier}

/-- Property (existence). In a closed oriented 3-manifold simultaneous surgery on disjoint null
claspers has a result. -/
theorem exists_isNullSurgeryResult (hG : ∀ i ∈ I, (G i).IsNullClasper L)
    (hd : (I : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (L' : Knot.Link (𝓡 3) N.carrier 1),
      IsNullSurgeryResult L G I N.orientation L' :=
  FurtherTheory.NullMove.exists_isNullSurgeryResult Y G I hd fun i hi =>
    FurtherTheory.NullMove.disjoint_carrier (hG i hi).1.1

/-- Property (one clasper after another). Surgery on the claspers with `i ∈ I` carries a further
null clasper `G j` to a clasper `C` of the same shape for the new knot, and surgery on `C` is
simultaneous surgery on all of them. -/
theorem exists_isNullSurgeryResult_insert_iff {j : Fin m} (hj : j ∉ I)
    (hG : ∀ i ∈ insert j I, (G i).IsNullClasper L)
    (hd : (↑(insert j I) : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (L₁ : Knot.Link (𝓡 3) N.carrier 1)
      (C : GraphClasper N.orientation L₁.carrier),
      IsNullSurgeryResult L G I N.orientation L₁ ∧
        (Nonempty (C.carrier ≃ₜ (G j).carrier) ∧ C.numLeaves = (G j).numLeaves ∧
          C.numDiskLeaves = (G j).numDiskLeaves ∧ C.numNodes = (G j).numNodes) ∧
        ∀ (P : BordismB.ClosedOrientedManifold 3) (L₂ : Knot.Link (𝓡 3) P.carrier 1),
          IsNullSurgeryResult L G (insert j I) P.orientation L₂ ↔
            IsNullSurgeryResult L₁ (fun _ : Fin 1 => C) Finset.univ P.orientation L₂ :=
  FurtherTheory.NullMove.exists_isNullSurgeryResult_insert_iff Y G hj hd fun i hi =>
    FurtherTheory.NullMove.disjoint_carrier (hG i hi).1.1

/-- Property (one clasper). The manifolds which surgery on one null clasper gives are the results of
surgery on this clasper. -/
theorem isSurgeryResult_iff_exists_isNullSurgeryResult (hC : C.IsNullClasper L) :
    C.IsSurgeryResult N.orientation ↔ ∃ L' : Knot.Link (𝓡 3) N.carrier 1,
      IsNullSurgeryResult L (fun _ : Fin 1 => C) Finset.univ N.orientation L' :=
  FurtherTheory.NullMove.isSurgeryResult_iff (FurtherTheory.NullMove.disjoint_carrier hC.1.1)

/-- Property (the setting of the source). Simultaneous surgery on disjoint connected null claspers
turns a knot in an integral homology 3-sphere into a knot in an integral homology 3-sphere. -/
theorem isIntegralHomologySphere_iff_of_isNullSurgeryResult
    (hG : ∀ i ∈ I, IsConnected (G i).carrier ∧ (G i).IsNullClasper L)
    (hd : (I : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier)
    (h : IsNullSurgeryResult L G I N.orientation L') :
    Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  FurtherTheory.NullMove.isIntegralHomologySphere_iff (fun i hi => ⟨(hG i hi).1, (hG i hi).2.1⟩) hd
    (fun i hi => FurtherTheory.NullMove.disjoint_carrier (hG i hi).2.1.1) h

/-- Example (a null move which changes the pair). Surgery on the Y-clasper with twisted leaves,
which is null for a distant circle of the 3-sphere, gives a knot in an integral homology 3-sphere
which is not simply connected. -/
theorem exists_isNullSurgeryResult_twistedFarY :
    twistedFarY.IsYGraph ∧ twistedFarY.IsNullClasper farKnot.toSphere ∧
      ∃ (N : BordismB.ClosedOrientedManifold 3) (K' : Knot.Link (𝓡 3) N.carrier 1),
        IsNullSurgeryResult farKnot.toSphere (fun _ : Fin 1 => twistedFarY) Finset.univ
          N.orientation K' ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧ ¬ SimplyConnectedSpace N.carrier :=
  ⟨isYGraph_twistedFarY, isNullClasper_twistedFarY,
    StatementNotions.NullType.exists_isNullSurgeryResult_twistedFarY⟩

open scoped EuclideanSpace in
/-- Non-example. So this move does not lead back to a knot of the 3-sphere. -/
theorem not_isNullSurgeryResult_twistedFarY
    (K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsNullSurgeryResult farKnot.toSphere (fun _ : Fin 1 => twistedFarY) Finset.univ
        (Manifold.sphereOrientation 3) K₂ := by
  intro h
  obtain ⟨-, -, N, K', hN, -, hs⟩ := exists_isNullSurgeryResult_twistedFarY
  obtain ⟨g, -, -⟩ := (isNullSurgeryResult_iff h).1 hN
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact hs (g.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace)

/-- Property (towards the Alexander module). Let `F` be a group with a commutative normal subgroup
`B` and a commutative quotient.  Surgery on a null Y-clasper, or on none, does not change whether the
group of a knot of the 3-sphere has a homomorphism to `F` with non-commutative image. -/
theorem exists_mul_ne_mul_iff_of_isNullSurgeryResult {F : Type*} [Group F] {B : Subgroup F}
    [B.Normal] (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hF : ∀ a b : F ⧸ B, a * b = b * a)
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Fin 1 → GraphClasper (Manifold.sphereOrientation 3) K.carrier} {I : Finset (Fin 1)}
    (hG : ∀ i ∈ I, (G i).IsYGraph ∧ (G i).IsNullClasper K)
    (h : IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) K') :
    (∃ (x : K'.complement) (φ : FundamentalGroup K'.complement x →* F) (g g' : _),
        φ g * φ g' ≠ φ g' * φ g) ↔
      ∃ (x : K.complement) (φ : FundamentalGroup K.complement x →* F) (g g' : _),
        φ g * φ g' ≠ φ g' * φ g :=
  FurtherTheory.NullMove.isColourable_complement_iff hB hF hG h

/-- Non-example. Surgery on a null Y-clasper, or on none, does not turn the unknot into the
trefoil, whose group has a homomorphism onto the permutations of three letters. -/
theorem not_isNullSurgeryResult_trefoil
    (G : Fin 1 → GraphClasper (Manifold.sphereOrientation 3) Knot.unknot.toSphere.carrier)
    (I : Finset (Fin 1)) (hG : ∀ i ∈ I, (G i).IsYGraph ∧ (G i).IsNullClasper Knot.unknot.toSphere) :
    ¬ IsNullSurgeryResult Knot.unknot.toSphere G I (Manifold.sphereOrientation 3)
        (Knot.torusKnot 2 3 (by decide)) := fun h =>
  FurtherTheory.NullMove.not_isColourable_unknot
    ((exists_mul_ne_mul_iff_of_isNullSurgeryResult alternatingGroup_three_mul_comm
      quotient_alternatingGroup_three_mul_comm hG h).1 FurtherTheory.NullMove.isColourable_trefoil)

end Result

end NullMoveSanity

end Clasper

end
