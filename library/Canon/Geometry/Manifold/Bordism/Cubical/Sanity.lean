import Canon.Geometry.Manifold.Bordism.Cubical
import Canon.Lemmas.ComplementaryLemmas.ProductCollar
import Canon.Lemmas.ComplementaryLemmas.UnitCube.InSpace
import Canon.Lemmas.ComplementaryLemmas.UnitCube.Sides

/-!
# Tests for cubical bordisms

The strata of a cubical diagram: the top one is the whole manifold, and the strata shrink as more
faces are imposed.

The unit cube `[0,1]^k` is a `k`-bordism, with the sides `xᵢ = 0` incoming and the sides `xᵢ = 1`
outgoing. A part of a `k`-bordism in one direction that is not empty runs from an incoming to an
outgoing part in each later direction. So the square whose left and right edges are both incoming
is a cubical `2`-bordism, but no `2`-bordism.

The unit cube is neatly embedded in `ℝᵐ × [0,1]^k`. A neat embedding sends exactly the points of a
face to the ends of the interval of its direction.

Over each compact manifold `M` there is the chain `M × ℝᶜ ⊃ M × ℝᶜ⁻¹ ⊃ ⋯ ⊃ M`, with any choice of
arrows of time, and different arrows give different germs.

Standard coordinates for `p : ℝ² → ℝ` exist at no critical point, and the derivative of `p` along
the second one is not zero.
-/

namespace ChartedSpace.JanichStructure.Sanity

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- With no face imposed the stratum is the whole manifold. -/
theorem stratum_true (F : JanichStructure (m := m) X n) :
    F.stratum (fun _ => true) = Set.univ := by
  show (⋂ (i : Fin n) (_ : true = false), F.face i) = Set.univ
  simp

/-- The stratum of a single face is that face. -/
theorem stratum_single (F : JanichStructure (m := m) X n) (i : Fin n) :
    F.stratum (fun j => decide (j ≠ i)) = F.face i := by
  show (⋂ (j : Fin n) (_ : decide (j ≠ i) = false), F.face j) = F.face i
  simp

end ChartedSpace.JanichStructure.Sanity

namespace ComplementaryLemmas

open Set Topology Manifold CubicalBordism

open scoped ContDiff

namespace UnitCube

noncomputable section

variable {k : ℕ}

/-- The cube `[0,1]^k` as a cubical `k`-bordism: the side `xᵢ = 0` is the incoming side and the side
`xᵢ = 1` the outgoing side of the `i`-th direction. -/
def bordism (k : ℕ) : CubicalBordism k k where
  carrier := UnitCube k
  faces := janich k
  faceIn i := side i 0
  faceOut i := side i 1
  isClosed_faceIn i := isClosed_side i 0
  isClosed_faceOut i := isClosed_side i 1
  union_eq _ := rfl
  disjoint := disjoint_side

/-- The incoming sides of the earlier directions, read in the product. -/
theorem preimage_faceIn_of_lt {i j : Fin k} (h : j < i) (a : unitInterval) :
    insertAt i a ⁻¹' (bordism k).faceIn j = Prod.fst ⁻¹' (bordism i).faceIn ⟨j, h⟩ :=
  Set.ext fun p => insertAt_mem_side_of_lt h a 0 p

/-- The outgoing sides of the earlier directions, read in the product. -/
theorem preimage_faceOut_of_lt {i j : Fin k} (h : j < i) (a : unitInterval) :
    insertAt i a ⁻¹' (bordism k).faceOut j = Prod.fst ⁻¹' (bordism i).faceOut ⟨j, h⟩ :=
  Set.ext fun p => insertAt_mem_side_of_lt h a 1 p

/-- The incoming sides of the later directions, read in the product. -/
theorem preimage_faceIn_of_gt {i j : Fin k} (h : i < j) (a : unitInterval) :
    insertAt i a ⁻¹' (bordism k).faceIn j = {p | p.2 (after h) = 0} :=
  Set.ext fun p => (insertAt_mem_side_of_gt h a 0 p).trans
    ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩

/-- The outgoing sides of the later directions, read in the product. -/
theorem preimage_faceOut_of_gt {i j : Fin k} (h : i < j) (a : unitInterval) :
    insertAt i a ⁻¹' (bordism k).faceOut j = {p | p.2 (after h) = 1} :=
  Set.ext fun p => (insertAt_mem_side_of_gt h a 1 p).trans
    ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩

/-- The square whose two sides of the second direction are both incoming. -/
def twoIncoming : CubicalBordism 2 2 where
  carrier := UnitCube 2
  faces := janich 2
  faceIn i := if i = 0 then side i 0 else face i
  faceOut i := if i = 0 then side i 1 else ∅
  isClosed_faceIn i := by
    split_ifs
    · exact isClosed_side i 0
    · exact (isClosed_side i 0).union (isClosed_side i 1)
  isClosed_faceOut i := by
    split_ifs
    · exact isClosed_side i 1
    · exact isClosed_empty
  union_eq i := by
    split_ifs
    · rfl
    · exact union_empty _
  disjoint i := by
    split_ifs
    · exact disjoint_side i
    · exact disjoint_empty _

end

end UnitCube

/-- A cubical `0`-bordism is a `0`-bordism: it has no faces. -/
theorem isKBordism_zero {n : ℕ} (M : CubicalZeroBordism n) : M.IsKBordism := by
  rw [IsKBordism]
  exact fun i => i.elim0

/-- The unit cube is a `k`-bordism: its sides in the `i`-th direction are products of the unit cube
of the earlier directions and the unit cube of the later ones.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Example 8.5. -/
theorem isKBordism_unitCube (k : ℕ) : (UnitCube.bordism k).IsKBordism := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [IsKBordism]
    intro i S hS
    obtain ⟨a, ha, rfl⟩ : ∃ a : unitInterval, ((a : ℝ) = 0 ∨ (a : ℝ) = 1) ∧
        UnitCube.side i (a : ℝ) = S := by
      rcases hS with rfl | rfl
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
    refine ⟨i, by omega, UnitCube.bordism i, ih i i.2, UnitCube.insertAt i a,
      UnitCube.isSmoothEmbedding_insertAt i ha, UnitCube.range_insertAt i a, fun j => ?_,
      fun l j hj => ?_⟩
    · exact ⟨UnitCube.preimage_faceIn_of_lt (j := j.castLE i.2.le) j.2 a,
        UnitCube.preimage_faceOut_of_lt (j := j.castLE i.2.le) j.2 a⟩
    · have h : i < j := show (i : ℕ) < j by omega
      obtain rfl : UnitCube.after h = l := Fin.ext (show (j : ℕ) - i - 1 = l by omega)
      exact ⟨UnitCube.preimage_faceIn_of_gt h a, UnitCube.preimage_faceOut_of_gt h a⟩

/-- If a `k`-bordism has a nonempty face in some direction, then it has an incoming and an outgoing
part in each later direction: they contain the two ends of this face. -/
theorem nonempty_of_lt {k n : ℕ} (M : CubicalBordism k n) (hM : M.IsKBordism) (i j : Fin k)
    (hij : i < j) (hi : (M.faces.face i).Nonempty) :
    (M.faceIn j).Nonempty ∧ (M.faceOut j).Nonempty := by
  rw [IsKBordism] at hM
  rw [← M.union_eq, union_nonempty] at hi
  obtain ⟨S, hS, hne⟩ : ∃ S ∈ ({M.faceIn i, M.faceOut i} : Set (Set M.carrier)), S.Nonempty := by
    rcases hi with hi | hi
    exacts [⟨_, Or.inl rfl, hi⟩, ⟨_, Or.inr rfl, hi⟩]
  obtain ⟨d, -, N, -, e, -, rfl, -, h⟩ := hM i S hS
  obtain ⟨_, p, -⟩ := hne
  have hlt : (i : ℕ) < j := hij
  obtain ⟨h0, h1⟩ := h ⟨j - i - 1, by omega⟩ j (by simp only; omega)
  exact ⟨⟨e (p.1, fun _ => 0), h0.ge rfl⟩, ⟨e (p.1, fun _ => 1), h1.ge rfl⟩⟩

/-- The square whose left and right edges are both incoming is no `2`-bordism. -/
theorem not_isKBordism_twoIncoming : ¬ UnitCube.twoIncoming.IsKBordism := fun h => by
  obtain ⟨x, hx⟩ := (nonempty_of_lt _ h 0 1 Fin.zero_lt_one
    ⟨_, Or.inl (UnitCube.coord_insertAt_self 0 0 (fun j => j.elim0, fun _ => 0))⟩).2
  exact hx

/-! ### Neat embeddings -/

section Neat

/-- The unit cube, included in `ℝᵐ × [0,1]ᵏ`, is neatly embedded. -/
noncomputable def UnitCube.neatEmbedding (k m : ℕ) : (UnitCube.bordism k).NeatEmbedding m where
  toFun := UnitCube.inSpace m
  isSmoothEmbedding := UnitCube.isSmoothEmbedding_inSpace k m
  preimage_ambientStratum b := by
    refine Subset.antisymm (fun x hx => mem_iInter₂.2 fun i hi => hx.2 i hi) fun x hx => ?_
    exact ⟨fun j => ⟨x.coord_nonneg j, x.coord_le_one j⟩, fun j hj => mem_iInter₂.1 hx j hj⟩
  mapsTo_faceIn _ _ hx := hx
  mapsTo_faceOut _ _ hx := hx
  transverse b x _ := UnitCube.surjective_mfderiv_coord (fun j => b j = false) x

variable {k n m : ℕ} {M : CubicalBordism k n}

/-- A neat embedding maps into `ℝᵐ × [0,1]ᵏ`, and exactly the points of the `j`-th face go to the
ends of the `j`-th interval. -/
theorem neatEmbedding_mem_face_iff (e : M.NeatEmbedding m) (x : M.carrier) (j : Fin k) :
    (e.toFun x).2 j ∈ Icc (0 : ℝ) 1 ∧
      (x ∈ M.faces.face j ↔ (e.toFun x).2 j = 0 ∨ (e.toFun x).2 j = 1) := by
  have h1 : x ∈ e.toFun ⁻¹' ambientStratum m fun _ => true := by
    rw [e.preimage_ambientStratum, ChartedSpace.JanichStructure.Sanity.stratum_true]
    exact mem_univ x
  refine ⟨h1.1 j, ?_⟩
  rw [← ChartedSpace.JanichStructure.Sanity.stratum_single, ← e.preimage_ambientStratum]
  refine ⟨fun h => h.2 j (by simp), fun h => ⟨h1.1, fun i hi => ?_⟩⟩
  obtain rfl : i = j := by simpa using hi
  exact h

/-- Two points have no neat embedding in the space `ℝ⁰`. -/
theorem isEmpty_neatEmbedding (M : CubicalBordism 0 n) [Nontrivial M.carrier] :
    IsEmpty (M.NeatEmbedding 0) := ⟨fun e => by
  obtain ⟨x, y, h⟩ := exists_pair_ne M.carrier
  exact h (e.isSmoothEmbedding.isEmbedding.injective (Subsingleton.elim _ _))⟩

end Neat

/-! ### Chains of germs -/

namespace ProductGerm

noncomputable section

variable {k c : ℕ}

/-- The vector of `ℝᶜ` with zeros as the first `i` coordinates and then the given ones. -/
def pad (c i : ℕ) (v : EuclideanSpace ℝ (Fin (c - i))) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun j => if h : i ≤ j then v ⟨j - i, by omega⟩ else 0

/-- The first `i` coordinates are zero. -/
theorem pad_of_lt {i : ℕ} (v : EuclideanSpace ℝ (Fin (c - i))) {j : Fin c} (h : (j : ℕ) < i) :
    pad c i v j = 0 := dif_neg h.not_ge

/-- The coordinates from the `i`-th one on. -/
theorem pad_of_le {i : ℕ} (v : EuclideanSpace ℝ (Fin (c - i))) {j : Fin c} (h : i ≤ j) :
    pad c i v j = v ⟨j - i, by omega⟩ := dif_pos h

/-- The dimension falls by one in each step. -/
theorem sub_eq (i : Fin c) : c - i = c - (i + 1) + 1 := by omega

/-- The normal line of `M × ℝᶜ⁻ⁱ⁻¹` in `M × ℝᶜ⁻ⁱ` has the direction of the `i`-th coordinate. -/
theorem pad_cons (i : Fin c) (v : EuclideanSpace ℝ (Fin (c - (i + 1)))) (t : ℝ) :
    pad c i (ProductCollar.cons (sub_eq i) (v, t)) =
      pad c (i + 1) v + EuclideanSpace.single i t := by
  ext j
  rw [PiLp.add_apply, PiLp.single_apply]
  rcases lt_trichotomy (j : ℕ) i with hj | hj | hj
  · rw [pad_of_lt _ hj, pad_of_lt _ (by omega), if_neg (Fin.ne_of_lt hj), add_zero]
  · rw [pad_of_le _ hj.ge, pad_of_lt _ (by omega), ProductCollar.cons_zero _ _ (by simp [hj]),
      if_pos (Fin.ext hj), zero_add]
  · rw [pad_of_le _ hj.le, pad_of_le _ hj, ProductCollar.cons_succ _ _ (by simp only; omega),
      if_neg (Fin.ne_of_gt hj), add_zero]
    exact congrArg v (Fin.ext (by simp only; omega))

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant k) M]
  [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ M] [CompactSpace M] [T2Space M]

/-- The chain `M × ℝᶜ ⊃ M × ℝᶜ⁻¹ ⊃ ⋯ ⊃ M` with given arrows of time. -/
def morphism (o : Fin c → Orientation ℝ ℝ (Fin 1)) : GeometricBordismMorphism k c M where
  X i := M × EuclideanSpace ℝ (Fin (c - i))
  ident :=
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      left_inv := fun p => Prod.ext rfl (by
        ext j
        exact absurd j.2 (by simp))
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  collar i := ProductCollar.collar M (sub_eq i)
  isSmoothEmbedding_collar i := ProductCollar.isSmoothEmbedding_collar _
  isOpen_range_collar i := ProductCollar.isOpen_range_collar _
  arrow i _ := o i
  isLocallyConstant_arrow i := IsLocallyConstant.const _
  toAmbient i p := (p.1, pad c i p.2)
  isSmoothEmbedding_toAmbient :=
    IsSmoothEmbedding.id (I := (modelWithCornersEuclideanQuadrant k).prod (𝓡 c))
      (M := M × EuclideanSpace ℝ (Fin c)) (n := ∞)
  isOpen_range_toAmbient := by
    show IsOpen (range (id : M × EuclideanSpace ℝ (Fin c) → _))
    rw [range_id]
    exact isOpen_univ
  toAmbient_collar i y := Prod.ext rfl ((pad_cons i y.2 0).trans (by simp))
  toAmbient_last x := by
    refine Prod.ext rfl ?_
    ext j
    exact dif_neg (by simp)

/-- Near `M`, the points in the direction of the `i`-th normal line lie on the future side if and
only if the arrow of time points to them. -/
theorem mem_futureSide_iff (o : Fin c → Orientation ℝ ℝ (Fin 1)) (i : Fin c) (x : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (x, EuclideanSpace.single i t) ∈ (morphism (k := k) M o).futureSide i ↔
      o i = (Module.Basis.singleton (Fin 1) ℝ).orientation := by
  constructor
  · rintro ⟨_, ⟨y, s, rfl, hs⟩, h⟩
    have hst : (s : ℝ) = t := by
      have h2 := congrArg (fun p : M × EuclideanSpace ℝ (Fin c) => p.2 i) h
      have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin c) => w i) (pad_cons i y.2 (s : ℝ))
      simpa [pad_of_lt] using h3.symm.trans h2
    rcases hs with hs | hs
    · exact hs.2
    · exact absurd (hst ▸ hs.1) ht.1.not_gt
  · intro h
    refine ⟨_, ⟨(x, 0), ⟨t, by linarith [ht.1], ht.2⟩, rfl, Or.inl ⟨ht.1, h⟩⟩, Prod.ext rfl ?_⟩
    refine (pad_cons i 0 t).trans (add_eq_right.2 ?_)
    ext j
    exact dite_eq_right_iff.2 fun _ => rfl

/-- The arrows of time belong to the germ: two of these chains have the same germ if and only if
their arrows agree. -/
theorem germEquiv_iff [Nonempty M] (o o' : Fin c → Orientation ℝ ℝ (Fin 1)) :
    (morphism (k := k) M o).GermEquiv (morphism M o') ↔ o = o' := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ ⟨fun _ => .rfl, fun _ => .rfl⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx : Filter.Tendsto (fun t : ℝ => (x, EuclideanSpace.single i t)) (𝓝[>] 0)
      (𝓝ˢ (range fun x : M => (x, (0 : EuclideanSpace ℝ (Fin c))))) := by
    refine Filter.Tendsto.mono_right (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      (nhds_le_nhdsSet (mem_range_self x))
    exact (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_single i))).tendsto' 0 _ (Prod.ext rfl (by simp))
  obtain ⟨t, ht, ht'⟩ := ((hx.eventually (h.2 i)).and (Ioo_mem_nhdsGT one_pos)).exists
  have key : o i = (Module.Basis.singleton (Fin 1) ℝ).orientation ↔
      o' i = (Module.Basis.singleton (Fin 1) ℝ).orientation := by
    rw [← mem_futureSide_iff (k := k) M o i x ht', ← mem_futureSide_iff (k := k) M o' i x ht']
    exact iff_of_eq ht
  rcases (Module.Basis.singleton (Fin 1) ℝ).orientation_eq_or_eq_neg (o i) with h1 | h1
  · rw [h1, key.1 h1]
  · rcases (Module.Basis.singleton (Fin 1) ℝ).orientation_eq_or_eq_neg (o' i) with h2 | h2
    · exact (key.2 h2).trans h2.symm
    · rw [h1, h2]

end

end ProductGerm

/-! ### Standard coordinates -/

section Coordinates

/-- The differentials of a chart of the plane and of its inverse are inverse to each other. -/
theorem fderiv_chart_fderiv_symm {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {q : ℝ × ℝ}
    (hq : q ∈ e.source) (h : ContDiffOn ℝ ∞ e e.source) (h' : ContDiffOn ℝ ∞ e.symm e.target)
    (v : ℝ × ℝ) : fderiv ℝ e q (fderiv ℝ e.symm (e q) v) = v ∧
      fderiv ℝ e.symm (e q) (fderiv ℝ e q v) = v := by
  have hs : DifferentiableAt ℝ e.symm (e q) := (h'.contDiffAt
    (e.open_target.mem_nhds (e.map_source hq))).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ e q :=
    (h.contDiffAt (e.open_source.mem_nhds hq)).differentiableAt (by simp)
  have h1 : HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e q).comp (fderiv ℝ e.symm (e q))) (e q) :=
    HasFDerivAt.comp _ (by rw [e.left_inv hq]; exact hc.hasFDerivAt) hs.hasFDerivAt
  have h2 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm (e q)).comp (fderiv ℝ e q)) q :=
    hs.hasFDerivAt.comp _ hc.hasFDerivAt
  exact ⟨DFunLike.congr_fun (h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (e.eventually_right_inverse (e.map_source hq)))) v,
    DFunLike.congr_fun (h2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (e.eventually_left_inverse hq))) v⟩

variable {p : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- The derivative of `p` along the second standard coordinate is not zero: it is positive or
negative, so that standard coordinates orient the line. -/
theorem kernelCoordinates_fderiv_ne_zero (c : KernelCoordinates p q) :
    fderiv ℝ p q (fderiv ℝ c.chart.symm (c.chart q) (0, 1)) ≠ 0 := fun h => by
  have hmem : fderiv ℝ c.chart.symm (c.chart q) (0, 1) ∈
      LinearMap.ker (fderiv ℝ p q : (ℝ × ℝ) →ₗ[ℝ] ℝ) := h
  rw [c.ker_fderiv, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hinv := fderiv_chart_fderiv_symm c.mem_source c.contDiffOn c.contDiffOn_symm
  have h2 := congrArg (fderiv ℝ c.chart q) ha
  rw [map_smul, (hinv _).1, (hinv _).1] at h2
  simpa using congrArg Prod.snd h2

/-- At a critical point of `p` there are no standard coordinates. -/
theorem isEmpty_kernelCoordinates (h : fderiv ℝ p q = 0) : IsEmpty (KernelCoordinates p q) :=
  ⟨fun c => kernelCoordinates_fderiv_ne_zero c (by rw [h]; rfl)⟩

/-- Coordinates whose second one is a coordinate of the value of `p` are standard coordinates. -/
theorem exists_kernelCoordinates (c : StandardCoordinates p q) :
    ∃ c' : KernelCoordinates p q, c'.chart = c.chart := by
  have hp : p q ∈ c.lineChart.source := c.mapsTo c.mem_source
  have hinv := fderiv_chart_fderiv_symm c.mem_source c.contDiffOn c.contDiffOn_symm
  have hc : DifferentiableAt ℝ c.chart q :=
    (c.contDiffOn.contDiffAt (c.chart.open_source.mem_nhds c.mem_source)).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ c.lineChart (p q) :=
    (c.contDiffOn_line.contDiffAt (c.lineChart.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hls : DifferentiableAt ℝ c.lineChart.symm (c.chart q).2 := by
    rw [c.snd_chart q c.mem_source]
    exact (c.contDiffOn_line_symm.contDiffAt
      (c.lineChart.open_target.mem_nhds (c.lineChart.map_source hp))).differentiableAt (by simp)
  have hpe : p =ᶠ[𝓝 q] fun x => c.lineChart.symm (c.chart x).2 := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source] with x hx
    rw [c.snd_chart x hx, c.lineChart.left_inv (c.mapsTo hx)]
  have hce : (fun x => (c.chart x).2) =ᶠ[𝓝 q] fun x => c.lineChart (p x) := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source] with x hx using c.snd_chart x hx
  have hD : HasFDerivAt (fun x => (c.chart x).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ c.chart q)) q := hc.hasFDerivAt.snd
  have hP : HasFDerivAt p ((fderiv ℝ c.lineChart.symm (c.chart q).2).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ c.chart q))) q :=
    (hls.hasFDerivAt.comp q hD).congr_of_eventuallyEq hpe
  have hL : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ c.chart q) =
      (fderiv ℝ c.lineChart (p q)).comp (fderiv ℝ p q) :=
    hD.unique ((hl.hasFDerivAt.comp q hP.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hce)
  refine ⟨⟨c.chart, c.mem_source, c.contDiffOn, c.contDiffOn_symm, ?_⟩, rfl⟩
  ext v
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv : fderiv ℝ p q v = 0 := hv
    have h2 : (fderiv ℝ c.chart q v).2 = 0 := by
      have := DFunLike.congr_fun hL v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv, map_zero] at this
      exact this
    refine ⟨(fderiv ℝ c.chart q v).1, ?_⟩
    rw [← map_smul, ← (hinv v).2]
    refine congrArg _ ?_
    rw [(hinv v).2]
    exact Prod.ext (mul_one _) ((mul_zero _).trans h2.symm)
  · rintro ⟨a, rfl⟩
    show fderiv ℝ p q (a • _) = 0
    rw [map_smul, hP.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (hinv _).1]
    simp

/-- The coordinates of the plane, for the projection to the second one. -/
def standardCoordinatesSnd (q : ℝ × ℝ) : StandardCoordinates Prod.snd q where
  chart := OpenPartialHomeomorph.refl _
  lineChart := OpenPartialHomeomorph.refl _
  mem_source := mem_univ _
  mapsTo _ _ := mem_univ _
  contDiffOn := contDiffOn_id
  contDiffOn_symm := contDiffOn_id
  contDiffOn_line := contDiffOn_id
  contDiffOn_line_symm := contDiffOn_id
  snd_chart _ _ := rfl

end Coordinates

end ComplementaryLemmas
