import Canon.Lemmas.ComplementaryLemmas.Linking.Parallelogram

/-!
# The Hopf link

Two squares in space, of which each passes through the middle of the other one. Their boundaries
are linked: the first square is transverse to the boundary of the second one and meets it in one
point, with intersection number `1`.

## Main definitions

* `ComplementaryLemmas.Linking.firstSquare`, `ComplementaryLemmas.Linking.secondSquare`: the two squares.
* `ComplementaryLemmas.Linking.firstLoop`, `ComplementaryLemmas.Linking.secondLoop`: the chains of their sides.

## Main results

* `ComplementaryLemmas.Linking.isStrataTransverse_hopf`: the first square is transverse to the second loop.
* `ComplementaryLemmas.Linking.intersectionNumber_hopf`: their intersection number is `1`.
-/

open Set Function Manifold
open scoped ContDiff

noncomputable section

universe u

namespace ComplementaryLemmas.Linking

open ChainBoundary Bordism.Corners ColoredSquareModel

attribute [local instance] iccCharted isManifold_Icc squareCharted squareIsManifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The image in the tangent space of `X` of the tangent space of the stratum of a point of a
piece. -/
def stratumImage {n : ℕ} (σ : OrientedCornerMap.{u} J X n) (p : σ.carrier) : Submodule ℝ E :=
  Submodule.map (ContinuousLinearMap.toLinearMap (@id (EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (mfderiv (modelWithCornersEuclideanQuadrant n) J σ.toFun p)))
    (cornerTangent (chartAt (EuclideanQuadrant n) p p))

/-- At an interior point the image of the tangent space of the stratum contains the derivatives in
all directions. -/
theorem mem_stratumImage {n : ℕ} {σ : OrientedCornerMap.{u} J X n} {p : σ.carrier}
    (hp : ∀ i, (chartAt (EuclideanQuadrant n) p p).1 i ≠ 0)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hL : HasMFDerivAt (modelWithCornersEuclideanQuadrant n) J σ.toFun p L)
    (v : EuclideanSpace ℝ (Fin n)) : L v ∈ stratumImage σ p :=
  ⟨v, by simp [cornerTangent, hp], congrArg (fun L ↦ L v) hL.mfderiv⟩

/-- Two pieces are transverse if at their common points the images of the tangent spaces of their
strata span the tangent space. -/
theorem isStrataTransverse_of_sup_eq_top {m : Bool → ℕ} (σ : ∀ b, OrientedCornerMap.{u} J X (m b))
    (h : ∀ p q, (σ true).toFun p = (σ false).toFun q →
      stratumImage (σ true) p ⊔ stratumImage (σ false) q = ⊤) :
    OrientedCornerMap.IsStrataTransverse σ := fun p x hp ↦ by
  refine ⟨fun b ↦ (σ b).contMDiff_toFun.mdifferentiable (by simp) _, ?_⟩
  rw [iSupIndep_pair (i := true) (j := false) (by simp) (by simp), disjoint_iff,
    ← Submodule.dualAnnihilator_sup_eq]
  exact (congrArg _ (h _ _ ((hp _).trans (hp _).symm))).trans Submodule.dualAnnihilator_top

variable {a b : ℕ} (o : X → Orientation ℝ E (Fin (a + b))) (σ : OrientedCornerMap.{u} J X a)
  (τ : OrientedCornerMap.{u} J X b)

/-- Disjoint pieces have intersection number zero. -/
theorem intersectionNumber_eq_zero (h : ∀ p q, σ.toFun p ≠ τ.toFun q) :
    σ.intersectionNumber o τ = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ ↦
    (finsum_congr_Prop rfl fun h' ↦ absurd h' (h _ _)).trans finsum_zero

/-- Two pieces with one common point have the sign of this point as intersection number. -/
theorem intersectionNumber_eq_intersectionSign {p : σ.carrier} {q : τ.carrier}
    (h : ∀ p' q', σ.toFun p' = τ.toFun q' ↔ p' = p ∧ q' = q) :
    σ.intersectionNumber o τ = OrientedCornerMap.intersectionSign o σ τ p q := by
  classical
  refine (finsum_eq_single _ (p, q) fun pq hpq ↦ ?_).trans ?_
  · exact (finsum_congr_Prop rfl fun h' ↦
      absurd (Prod.ext_iff.2 ((h _ _).1 h')) hpq).trans finsum_zero
  · exact finsum_eq_if.trans (if_pos ((h _ _).2 ⟨rfl, rfl⟩))

end General

section Sign

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p u v a b : V)

/-- The sign with which a segment passes through a parallelogram. -/
theorem intersectionSign_parallelogram (o : V → Orientation ℝ V (Fin (2 + 1)))
    (q : unitInterval × unitInterval) {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) < 1) :
    OrientedCornerMap.intersectionSign o (parallelogram p u v) (segment a b) q t =
      SignType.sign (Module.Ray.someVector (o (planeMap p u v q)) ![u, v, b - a]) := by
  classical
  have h1 : (segment a b).orientation t = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation :=
    if_pos ht
  have h2 : Fin.append
      (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, V) (planeMap p u v) q
        (EuclideanSpace.basisFun (Fin 2) ℝ i) : V))
      (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (segmentMap a b) t
        (EuclideanSpace.basisFun (Fin 1) ℝ j) : V)) =
      fun i ↦ (![sg (side q.1), sg (side q.2), 1] : Fin 3 → ℝ) i • ![u, v, b - a] i := by
    have hd (w : EuclideanSpace ℝ (Fin 2)) :
        mfderiv (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, V) (planeMap p u v) q w =
          w 0 • sg (side q.1) • u + w 1 • sg (side q.2) • v :=
      congrArg (fun L ↦ L w) (hasMFDerivAt_planeMap p u v q).mfderiv
    have hs : mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (segmentMap a b) t
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) = b - a := by
      rw [EuclideanSpace.basisFun_apply]
      exact velocity_segmentMap a b ht
    funext i
    fin_cases i
    · exact (hd _).trans (by simp; rfl)
    · exact (hd _).trans (by simp; rfl)
    · exact hs.trans (by simp; rfl)
  have h3 := (Module.Ray.someVector (o (planeMap p u v q))).toMultilinearMap.map_smul_univ
    (![sg (side q.1), sg (side q.2), 1] : Fin 3 → ℝ) ![u, v, b - a]
  have h4 : OrientedCornerMap.intersectionSign o (parallelogram p u v) (segment a b) q t =
      (if squareOrientation q = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation then 1
        else -1) * 1 * SignType.sign (Module.Ray.someVector (o (planeMap p u v q)) fun i ↦
          (![sg (side q.1), sg (side q.2), 1] : Fin 3 → ℝ) i • ![u, v, b - a] i) :=
    congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (if_pos h1)) (congrArg (fun w ↦
      ((SignType.sign (Module.Ray.someVector (o (planeMap p u v q)) w) : SignType) : ℤ)) h2)
  have h5 : (Module.Ray.someVector (o (planeMap p u v q)) fun i ↦
      (![sg (side q.1), sg (side q.2), 1] : Fin 3 → ℝ) i • ![u, v, b - a] i) =
        sg (side q.1) * sg (side q.2) *
          Module.Ray.someVector (o (planeMap p u v q)) ![u, v, b - a] :=
    h3.trans (congrArg (· • _) (by simp [Fin.prod_univ_three]))
  have hn : -(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ≠
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := (Module.Ray.ne_neg_self _).symm
  rw [h4, h5, squareOrientation]
  cases side q.1 <;> cases side q.2 <;> simp [sg, hn, Left.sign_neg]

end Sign

section Hopf

/-- The square in the horizontal plane with the corners `(±1, ±1, 0)`. -/
def firstSquare : OrientedCornerMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  parallelogram !₂[-1, -1, 0] !₂[2, 0, 0] !₂[0, 2, 0]

/-- The sides of the square in the horizontal plane. -/
def firstLoop : GeometricChain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  sides !₂[-1, -1, 0] !₂[2, 0, 0] !₂[0, 2, 0]

/-- The square in a vertical plane with the corners `(0, 0, ±1)` and `(2, 0, ±1)`. -/
def secondSquare : OrientedCornerMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  parallelogram !₂[0, 0, -1] !₂[0, 0, 2] !₂[2, 0, 0]

/-- The sides of the square in a vertical plane. -/
def secondLoop : GeometricChain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  sides !₂[0, 0, -1] !₂[0, 0, 2] !₂[2, 0, 0]

/-- The first loop is a boundary of the first square. -/
theorem isChainBoundary_firstLoop : IsChainBoundary firstLoop (.single firstSquare 1) :=
  (isChainBoundary_single_iff one_ne_zero).2
    ⟨_, isPieceBoundary_parallelogram _ _ _, (one_smul _ _).symm⟩

/-- The second loop is a boundary of the second square. -/
theorem isChainBoundary_secondLoop : IsChainBoundary secondLoop (.single secondSquare 1) :=
  (isChainBoundary_single_iff one_ne_zero).2
    ⟨_, isPieceBoundary_parallelogram _ _ _, (one_smul _ _).symm⟩

/-- The points of the first square. -/
theorem firstSquare_eq_iff (q : unitInterval × unitInterval) (x : EuclideanSpace ℝ (Fin 3)) :
    planeMap !₂[-1, -1, 0] !₂[2, 0, 0] !₂[0, 2, 0] q = x ↔
      2 * (q.1 : ℝ) - 1 = x 0 ∧ 2 * (q.2 : ℝ) - 1 = x 1 ∧ 0 = x 2 := by
  have h (k) : planeMap (!₂[-1, -1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 0] !₂[0, 2, 0] q k =
      ![2 * (q.1 : ℝ) - 1, 2 * (q.2 : ℝ) - 1, 0] k := by
    fin_cases k <;> simp [planeMap] <;> ring
  simp [PiLp.ext_iff, Fin.forall_fin_succ, h]

/-- The points of the second square. -/
theorem secondSquare_apply (q : unitInterval × unitInterval) (k : Fin 3) :
    planeMap (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 2] !₂[2, 0, 0] q k =
      ![2 * (q.2 : ℝ), 0, 2 * (q.1 : ℝ) - 1] k := by
  fin_cases k <;> simp [planeMap] <;> ring

/-- The two loops are disjoint. -/
theorem disjoint_hopf : Disjoint (⋃ σ ∈ firstLoop.support, range σ.toFun)
    (⋃ τ ∈ secondLoop.support, range τ.toFun) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [mem_iUnion, mem_range] at hx hx'
  obtain ⟨σ, hσ, s, rfl⟩ := hx
  obtain ⟨τ, hτ, t, ht⟩ := hx'
  obtain ⟨q, hq, hqs⟩ := exists_boundary_of_mem_support (isPieceBoundary_parallelogram _ _ _) hσ s
  obtain ⟨q', hq', hqt⟩ := exists_boundary_of_mem_support (isPieceBoundary_parallelogram _ _ _) hτ t
  have h := (firstSquare_eq_iff q _).1 (hqs.trans (ht.symm.trans hqt.symm))
  have hb (q : unitInterval × unitInterval)
      (h : q ∈ (modelWithCornersEuclideanQuadrant 2).boundary (unitInterval × unitInterval)) :
      ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1) := by
    rw [boundary_square] at h
    exact h.imp (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))
      (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))
  obtain ⟨h0, h1, h2⟩ := h
  have e0 := h0.trans (secondSquare_apply q' 0)
  have e1 := h1.trans (secondSquare_apply q' 1)
  have e2 := h2.trans (secondSquare_apply q' 2)
  simp at e0 e1 e2
  have i0 := q.1.2.1
  have i1 := q.1.2.2
  rcases hb q hq with (h | h) | (h | h) <;> rcases hb q' hq' with (h' | h') | (h' | h') <;> linarith

/-- The common points of the first square with a segment. -/
theorem firstSquare_eq_segment_iff (q : unitInterval × unitInterval)
    (a b : EuclideanSpace ℝ (Fin 3)) (t : Icc (0 : ℝ) 1) :
    firstSquare.toFun q = (segment a b).toFun t ↔
      2 * (q.1 : ℝ) - 1 = a 0 + t * (b 0 - a 0) ∧ 2 * (q.2 : ℝ) - 1 = a 1 + t * (b 1 - a 1) ∧
        0 = a 2 + t * (b 2 - a 2) :=
  firstSquare_eq_iff q _

/-- The middle of the segment. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The side of the second square that passes through the first square. -/
theorem firstSquare_eq_axis_iff (q : unitInterval × unitInterval) (t : Icc (0 : ℝ) 1) :
    firstSquare.toFun q = (segment !₂[0, 0, -1] (!₂[0, 0, -1] + !₂[0, 0, 2])).toFun t ↔
      q = (half, half) ∧ t = half := by
  rw [firstSquare_eq_segment_iff, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  simp [half]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The other sides of the second square do not meet the first square. -/
theorem firstSquare_ne {τ : OrientedCornerMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1}
    (hτ : τ = segment (!₂[0, 0, -1] + !₂[0, 0, 2]) (!₂[0, 0, -1] + !₂[0, 0, 2] + !₂[2, 0, 0]) ∨
      τ = segment (!₂[0, 0, -1] + !₂[2, 0, 0]) (!₂[0, 0, -1] + !₂[0, 0, 2] + !₂[2, 0, 0]) ∨
        τ = segment !₂[0, 0, -1] (!₂[0, 0, -1] + !₂[2, 0, 0]))
    (q : firstSquare.carrier) (t : τ.carrier) : firstSquare.toFun q ≠ τ.toFun t := fun h ↦ by
  have h0 := q.1.2.2
  rcases hτ with rfl | rfl | rfl
  all_goals
    obtain ⟨h1, -, h2⟩ := (firstSquare_eq_segment_iff q _ _ t).1 h
    simp at h1 h2 <;> linarith

/-- The first square is transverse to the second loop. -/
theorem isStrataTransverse_hopf :
    GeometricChain.IsStrataTransverse (m := fun b : Bool ↦ cond b 2 1) fun b ↦
      Bool.rec (motive := fun b ↦ GeometricChain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) (cond b 2 1)) secondLoop (.single firstSquare 1) b := by
  intro σ hσ
  have h1 : σ true = firstSquare := Finset.mem_singleton.1 (Finsupp.support_single_subset (hσ true))
  have h2 : σ false ∈ secondLoop.support := hσ false
  refine isStrataTransverse_of_sup_eq_top σ ?_
  generalize σ true = s, σ false = c at h1 h2
  subst h1
  intro q t h
  obtain rfl := (eq_of_mem_support_sides h2).resolve_right fun h' ↦ firstSquare_ne h' q t h
  obtain ⟨rfl, rfl⟩ := (firstSquare_eq_axis_iff q t).1 h
  have hh : jj (side half) half ≠ 0 := by norm_num [jj, side, half]
  refine eq_top_iff.2 fun x _ ↦ ?_
  have h3 := mem_stratumImage (σ := firstSquare) (p := (half, half))
    (fun i ↦ by fin_cases i <;> exact hh) (hasMFDerivAt_planeMap _ _ _ _) (pt (-x 0 / 2) (-x 1 / 2))
  have h4 := mem_stratumImage
    (σ := segment (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) (!₂[0, 0, -1] + !₂[0, 0, 2]))
    (p := half) (fun i ↦ ?_) (hasMFDerivAt_segmentMap _ _ _) (EuclideanSpace.single 0 (x 2 / 2))
  · convert Submodule.add_mem_sup h3 h4
    have hs : side half = true := by norm_num [side, half]
    have hi : iccSign half = 1 := by norm_num [iccSign, half]
    change x = planeDeriv _ _ _ _ + (EuclideanSpace.single (0 : Fin 1) (x 2 / 2)) 0 •
      iccSign half • (!₂[0, 0, -1] + !₂[0, 0, 2] - !₂[0, 0, -1])
    ext k
    fin_cases k <;> simp [planeDeriv, hs, hi, sg]
  · exact (CornerSquareModel.chartAt_Icc_apply_of half half i).trans_ne (by norm_num [half])

/-- The first square meets the second loop with intersection number `1`. -/
theorem intersectionNumber_hopf
    (o : EuclideanSpace ℝ (Fin 3) → Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (2 + 1)))
    (ho : o 0 = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) :
    GeometricChain.intersectionNumber o (.single firstSquare 1) secondLoop = 1 := by
  have h0 {τ} (h) : firstSquare.intersectionNumber o τ = 0 :=
    intersectionNumber_eq_zero _ _ _ (firstSquare_ne (τ := τ) h)
  have h1 : firstSquare.intersectionNumber o
      (segment !₂[0, 0, -1] (!₂[0, 0, -1] + !₂[0, 0, 2])) = 1 := by
    refine (intersectionNumber_eq_intersectionSign _ _ _ firstSquare_eq_axis_iff).trans ?_
    refine (intersectionSign_parallelogram _ _ _ _ _ o _ (by norm_num [half])).trans ?_
    have hp : planeMap (!₂[-1, -1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 0] !₂[0, 2, 0]
        (half, half) = 0 := (firstSquare_eq_iff _ _).2 (by norm_num [half])
    have h : 0 < Module.Ray.someVector (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
        ![!₂[2, 0, 0], !₂[0, 2, 0], !₂[0, 0, -1] + !₂[0, 0, 2] - !₂[0, 0, -1]] := by
      rw [Module.Basis.orientation, someVector_pos_iff, Module.Basis.det_apply,
        Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply]
    rw [hp, ho, sign_pos h]
    rfl
  rw [GeometricChain.intersectionNumber, Finsupp.sum_single_index (by simp), secondLoop, sides,
    Finsupp.sum_sub_index (fun _ _ _ ↦ by ring), Finsupp.sum_sub_index (fun _ _ _ ↦ by ring),
    Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring), Finsupp.sum_single_index,
    Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index, h1, h0 (.inl rfl),
    h0 (.inr (.inl rfl)), h0 (.inr (.inr rfl))]
  all_goals simp

end Hopf

end ComplementaryLemmas.Linking
