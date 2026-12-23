/-
The signs of an ordered triangulation are the signs of the frames of its top simplices.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Bordism.SignedCountInvariant
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Triangulation.PositiveOrdering

/-!
# The signs of an ordered triangulation

An ordered simplex with the vertices `p₀, …, pₙ` is oriented at each of its points by the basis
`p₁ - p₀, …, pₙ - p₀` of its tangent space.  An ordered triangulation of an oriented manifold gives
every top simplex a sign, by the condition that the signed sum of the simplices is a fundamental
cycle.  The sign is `1` exactly when the triangulation carries this basis to a positive basis of the
tangent space of the manifold.

The basis is written in the affine coordinates of the open simplex: the point `t` of
`TriangulationB.openSimplex n` has the barycentric coordinate `t i` at the vertex `i + 1`, so the
derivative along the unit vector `i` is the one along the edge vector from the vertex `0` to the
vertex `i + 1`.

## Main results

* `DefectTQFT.OrderedTriangulation.exists_edgeBasis_sign_eq_one_iff`: the sign of a top simplex of a
  closed oriented manifold of any dimension, zero included, in terms of this basis.
* `DefectTQFT.OrderedTriangulation.sign_eq_one_iff_isPositiveOrdering`: the sign is `1` exactly
  when the order of the vertices is a positive ordering.
* `DefectTQFT.BordismTriangulation.sign_eq_one_iff_edgeBasis`: the same for a triangulated bordism.
* `TriangulationB.IsOfClass.exists_edgeBasis`, `TriangulationB.IsOfClass.sign_eq_one_iff`: the same
  for a triangulation of class `C¹` of any oriented manifold of positive dimension.
-/

open Module Topology
open AbstractSimplicialComplex (closedFace map_mem_closedFace)
open scoped Manifold

noncomputable section

universe u

namespace TriangulationB

/-- The barycentric coordinates of a point of the open simplex do not vanish. -/
theorem barycentric_ne_zero {n : ℕ} (t : openSimplex n) (i : Fin (n + 1)) :
    (barycentric t : stdSimplex ℝ (Fin (n + 1))) i ≠ 0 :=
  Fin.cases (sub_pos.2 t.2.2).ne' (fun i => (t.2.1 i).ne') i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

omit [FiniteDimensional ℝ E] in
/-- A simplex of a triangulation of class `C¹` is differentiable in its affine coordinates, with
the derivative, read in the chart, of the triangulation on the closed simplex. -/
theorem IsOfClass.exists_hasMFDerivAt (hT : T.IsOfClass I 1) {n : ℕ} (s : T.Simplex n)
    (t : openSimplex n) :
    ∃ (G : (Fin T.numVertices → ℝ) → E) (L : (Fin T.numVertices → ℝ) →L[ℝ] E)
      (D : EuclideanSpace ℝ (Fin n) →L[ℝ] E),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
        G y = extChartAt I (s.toSingular (barycentric t)) (T.toHomeomorph y)) ∧
      HasFDerivWithinAt G L (closedFace s.1)
        (stdSimplex.map s.vertex (barycentric t) : Fin T.numVertices → ℝ) ∧
      (∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s.1 → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0) ∧
      HasMFDerivAt (𝓡 n) I (fun u : openSimplex n => s.toSingular (barycentric u)) t D ∧
      ∀ i : Fin n, D (EuclideanSpace.single i 1) =
        L (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1) := by
  classical
  let x : T.complex.stdRealization := ⟨stdSimplex.map s.vertex (barycentric t),
    T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) _⟩
  obtain ⟨G, L, δ, -, -, hGeq, -, hGd, hL⟩ := hT.exists_chartFun x s.2.1
    (map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _)
  let W : (Fin (n + 1) → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ s.vertex).toContinuousLinearMap
  let V : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons (-∑ i, EuclideanSpace.proj i) fun i => EuclideanSpace.proj i)
  let P : EuclideanSpace ℝ (Fin n) → (Fin T.numVertices → ℝ) := fun c => W (V c + Pi.single 0 1)
  have hP : ∀ u : openSimplex n,
      P u = (stdSimplex.map s.vertex (barycentric u) : Fin T.numVertices → ℝ) := fun u => by
    have h : V u + Pi.single 0 1 = (Fin.cons (1 - ∑ i, u.1 i) fun i => u.1 i) :=
      funext (Fin.cases (by simp [V, ← sub_eq_neg_add]) fun i => by simp [V])
    rw [stdSimplex.map_coe]
    exact congrArg W h
  have hPmem : ∀ u : openSimplex n, P u ∈ closedFace s.1 := fun u => by
    rw [hP]
    exact map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
  have hPd : HasFDerivAt P (W.comp V) t := W.hasFDerivAt.comp _ (V.hasFDerivAt.add_const _)
  have hd : HasFDerivAt (G ∘ P) (L.comp (W.comp V)) (t : EuclideanSpace ℝ (Fin n)) :=
    ((show HasFDerivWithinAt G L (closedFace s.1) (P t) by rw [hP]; exact hGd).comp
      (t : EuclideanSpace ℝ (Fin n)) hPd.hasFDerivWithinAt fun c hc => hPmem ⟨c, hc⟩).hasFDerivAt
      ((openSimplex n).isOpen.mem_nhds t.2)
  have hcont : Continuous fun u : openSimplex n => s.toSingular (barycentric u) := by
    refine s.toSingular.continuous.comp (Continuous.subtype_mk (continuous_pi ?_) _)
    refine Fin.cases ?_ fun i => ?_
    · exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  refine ⟨G, L, L.comp (W.comp V), hGeq, hGd, hL, ⟨hcont.continuousAt, ?_⟩, fun i => ?_⟩
  · refine HasFDerivAt.hasFDerivWithinAt (hd.congr_of_eventuallyEq ?_)
    filter_upwards [(openSimplex n).isOpen.mem_nhds t.2,
      Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓡 n) (openSimplex n) t] with c hc hsym
    have hsymm : (extChartAt (𝓡 n) t).symm c = ⟨c, hc⟩ := Subtype.ext (by rw [hsym]; rfl)
    simp only [writtenInExtChartAt, Function.comp_apply, hsymm]
    refine ((congrArg G (hP ⟨c, hc⟩)).trans (hGeq ⟨_, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) _⟩ ?_)).symm
    exact map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
  · refine congrArg L ?_
    have hV : V (EuclideanSpace.single i 1) =
        (Pi.single i.succ 1 - Pi.single 0 1 : Fin (n + 1) → ℝ) := by
      refine funext (Fin.cases ?_ fun j => ?_)
      · simp [V]
      · simp [V, Pi.single_apply]
    show W (V (EuclideanSpace.single i 1)) = _
    rw [hV, map_sub]
    congr 1 <;> exact FunOnFinite.linearMap_piSingle ℝ _ _ _ _

/-- The edge vectors of a top simplex from its first vertex, carried along by the differential,
form a basis of the tangent space at every inner point of the simplex. -/
theorem IsOfClass.exists_edgeBasis (hT : T.IsOfClass I 1) {n : ℕ} (hn : finrank ℝ E = n)
    (s : T.Simplex n) (t : openSimplex n) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular (barycentric t))),
      ∀ (i : Fin (finrank ℝ E)) (k : Fin n), (k : ℕ) = i →
        b i = mfderiv (𝓡 n) I (fun u : openSimplex n => s.toSingular (barycentric u)) t
          (EuclideanSpace.single k (1 : ℝ)) := by
  classical
  obtain ⟨G, L, D, -, -, hL, hD, hDL⟩ := hT.exists_hasMFDerivAt s t
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have hsum : D v = L (∑ i : Fin n, v i •
        (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1)) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      simp [map_sum, hDL]
    have h0 := hL _ (fun i hi => ?_) ?_ (hsum.symm.trans hv)
    · refine PiLp.ext fun j => ?_
      have := congrFun h0 (s.vertex j.succ)
      simpa [Finset.sum_apply, Pi.single_apply] using this
    · have hne : ∀ k, i ≠ s.vertex k := fun k h => hi (h ▸ Finset.orderEmbOfFin_mem _ _ _)
      simp [Finset.sum_apply, hne]
    · simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum]
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E :=
    LinearMap.linearEquivOfInjective (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) hinj (by simp [hn])
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A).reindex (finCongr hn.symm)
  refine ⟨b, fun i k hk => ?_⟩
  obtain rfl : k = finCongr hn i := Fin.ext (by simpa using hk)
  rw [hD.mfderiv]
  show b i = D (EuclideanSpace.single (finCongr hn i) 1)
  simp [b, A]

/-- **The sign of a top simplex is that of its frame**: in a triangulation of class `C¹` with signs
whose chain is a fundamental cycle, a top simplex has the sign `1` exactly when the images of its
edge vectors from its first vertex are a positive basis of the tangent space. -/
theorem IsOfClass.sign_eq_one_iff (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M} {d : ℕ}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (s : T.Simplex (d + 1)) (t : openSimplex (d + 1))
    {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular (barycentric t)))}
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (d + 1)), (k : ℕ) = i →
      b i = mfderiv (𝓡 (d + 1)) I (fun u : openSimplex (d + 1) => s.toSingular (barycentric u)) t
        (EuclideanSpace.single k (1 : ℝ))) :
    ε s = 1 ↔ b.orientation = o.toFun (s.toSingular (barycentric t)) := by
  obtain ⟨G, L, D, hG, hGd, -, hD, hDL⟩ := hT.exists_hasMFDerivAt s t
  have hbL : ∀ (i : Fin (finrank ℝ E)) (k : Fin (d + 2)), (k : ℕ) = i + 1 →
      b i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1) := fun i k hk => by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 by rintro rfl; simp at hk)
    rw [hb i k (by simpa using hk), hD.mfderiv]
    exact hDL k
  rcases b.orientation_eq_or_eq_neg (o.toFun (s.toSingular (barycentric t))) with h | h
  · exact iff_of_true (hT.sign_eq_of_frame hε s (barycentric_ne_zero t) hG hGd b hbL 1
      (.inl ⟨h.symm, rfl⟩)) h.symm
  · have hb' : b.orientation = -o.toFun (s.toSingular (barycentric t)) := by
      rw [h]
      exact (neg_neg b.orientation).symm
    refine iff_of_false (fun h1 => ?_) fun h1 => Module.Ray.ne_neg_self _ (h1.symm.trans hb')
    have := hT.sign_eq_of_frame hε s (barycentric_ne_zero t) hG hGd b hbL (-1) (.inr ⟨hb', rfl⟩)
    exact absurd (h1.symm.trans this) (by decide)

omit [FiniteDimensional ℝ E] in
/-- A map of the open simplex preserves the orientation at a point exactly when the images of the
standard basis vectors are a positive basis there. -/
theorem preservesAt_iff_orientation_eq {n : ℕ} (hn : finrank ℝ E = n)
    {o : Manifold.Orientation I M} {F : openSimplex n → M} {t : openSimplex n}
    {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (F t))}
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin n), (k : ℕ) = i →
      b i = mfderiv (𝓡 n) I F t (EuclideanSpace.single k (1 : ℝ))) :
    ((Manifold.Orientation.euclidean n).restrictOpens (openSimplex n)).PreservesAt o F t ↔
      b.orientation = o.toFun (F t) := by
  let e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
  have key : ∀ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E, (∀ v, A v = mfderiv (𝓡 n) I F t v) →
      _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) e.orientation)) =
        bE.orientation := fun A hA => by
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    refine Eq.trans ?_ (hb i (finCongr hn i) rfl).symm
    rw [← hA]
    simp [e]
  refine ⟨fun ⟨A, hA, h⟩ => (key A hA).symm.trans h, fun h => ?_⟩
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := e.equiv bE (finCongr hn.symm)
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡 n) I F t
  have hAD : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) = D := e.ext fun i => by
    refine (e.equiv_apply i bE (finCongr hn.symm)).trans ((hb (finCongr hn.symm i) i rfl).trans ?_)
    simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hA : ∀ v, A v = mfderiv (𝓡 n) I F t v := fun v => LinearMap.congr_fun hAD v
  exact ⟨A, hA, (key A hA).trans h⟩

end TriangulationB

namespace DefectTQFT

open TriangulationB

variable {m : ℕ} {X : BordismB.ClosedOrientedManifold m}

/-- In dimension zero the sign of a point is `1` exactly when the empty basis is positive there. -/
theorem OrderedTriangulation.sign_eq_one_iff_zero {X : BordismB.ClosedOrientedManifold 0}
    (τ : OrderedTriangulation X) (s : τ.toTriangulation.Simplex 0) (t : openSimplex 0)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (TangentSpace (𝓡 0) (s.toSingular (barycentric t)))) :
    τ.sign s = 1 ↔ b.orientation = X.orientation.toFun (s.toSingular (barycentric t)) := by
  classical
  have h := BordismB.linearCombination_ite_of_isFundamentalCycle X τ.isFundamentalCycle
    (s.toSingular (barycentric t))
  have hsum : Finsupp.linearCombination ℤ (fun p => if SingularSimplex.toMap p
      (stdSimplex.vertex 0) = s.toSingular (barycentric t) then (1 : ℤ) else 0)
      (τ.toTriangulation.signedChain τ.sign) = τ.sign s := by
    have hpt : (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)) = barycentric t :=
      Subsingleton.elim _ _
    rw [signedChain, map_sum, Finset.sum_eq_single s]
    · rw [Finsupp.linearCombination_single, Simplex.toMap_toSSet, hpt, if_pos rfl, smul_eq_mul,
        mul_one]
    · intro s' _ hs'
      rw [Finsupp.linearCombination_single, Simplex.toMap_toSSet,
        if_neg fun h => hs' (Simplex.eq_of_toSingular_eq (barycentric_ne_zero t) h), smul_zero]
    · exact fun hs => absurd (Finset.mem_univ s) hs
  have hb : b.orientation = (Manifold.Orientation.euclidean 0).toFun 0 := by
    have hbb : b = (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm) :=
      Basis.eq_of_apply_eq fun i => (finCongr finrank_euclideanSpace_fin i).elim0
    rw [hbb]
    exact Basis.orientation_reindex _ _
  rw [hsum] at h
  rw [← Units.val_inj, h]
  split_ifs with h1
  · exact iff_of_true rfl (hb.trans h1.symm)
  · exact iff_of_false (by decide) fun h2 => h1 (h2.symm.trans hb)

/-- **The sign of a top simplex compares the order of its vertices with the orientation.**  At every
inner point of a top simplex of an ordered triangulation, the images of the edge vectors from its
first vertex, in the order of the vertices, are a basis of the tangent space of the manifold, and
the sign of the simplex is `1` exactly when this basis is positive. -/
theorem OrderedTriangulation.exists_edgeBasis_sign_eq_one_iff (τ : OrderedTriangulation X)
    (s : τ.toTriangulation.Simplex m) (t : openSimplex m) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
        (TangentSpace (𝓡 m) (s.toSingular (barycentric t))),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) (k : Fin m), (k : ℕ) = i →
        b i = mfderiv (𝓡 m) (𝓡 m) (fun u : openSimplex m => s.toSingular (barycentric u)) t
          (EuclideanSpace.single k (1 : ℝ))) ∧
      (τ.sign s = 1 ↔ b.orientation = X.orientation.toFun (s.toSingular (barycentric t))) := by
  obtain ⟨b, hb⟩ := τ.isOfClass.exists_edgeBasis finrank_euclideanSpace_fin s t
  refine ⟨b, hb, ?_⟩
  cases m with
  | zero => exact τ.sign_eq_one_iff_zero s t b
  | succ d => exact τ.isOfClass.sign_eq_one_iff τ.isFundamentalCycle s t hb

/-- The sign of a top simplex of an ordered triangulation is `1` exactly when the order of its
vertices is a positive ordering. -/
theorem OrderedTriangulation.sign_eq_one_iff_isPositiveOrdering (τ : OrderedTriangulation X)
    (s : τ.toTriangulation.Simplex m) :
    τ.sign s = 1 ↔ τ.toTriangulation.IsPositiveOrdering X.orientation s.vertex := by
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  constructor
  · intro h
    refine ⟨s.vertex.injective, (Finset.image_orderEmbOfFin_univ s.1 s.2.2).symm ▸ s.2.1,
      fun t => s.toSingular (barycentric t), fun t => rfl, fun t => ?_⟩
    obtain ⟨b, hb, hbo⟩ := τ.exists_edgeBasis_sign_eq_one_iff s t
    exact (preservesAt_iff_orientation_eq hm hb).2 (hbo.1 h)
  · rintro ⟨-, _, F, hF, hpres⟩
    obtain rfl : F = fun t => s.toSingular (barycentric t) := funext hF
    obtain ⟨t⟩ : Nonempty (openSimplex m) :=
      ⟨⟨WithLp.toLp 2 fun _ => 1 / (m + 1 : ℝ), fun i => by positivity, by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith⟩⟩
    obtain ⟨b, hb, hbo⟩ := τ.exists_edgeBasis_sign_eq_one_iff s t
    exact hbo.2 ((preservesAt_iff_orientation_eq hm hb).1 (hpres t))

/-- The sign of a top simplex of an ordered triangulation of a bordism compares the order of its
vertices with the orientation of the bordism in the same way. -/
theorem BordismTriangulation.sign_eq_one_iff_edgeBasis {Y : BordismB.ClosedOrientedManifold m}
    {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (τ : BordismTriangulation W τ₁ τ₂) (s : τ.toTriangulation.Simplex (m + 1))
    (t : openSimplex (m + 1)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (TangentSpace (𝓡∂ (m + 1)) (s.toSingular (barycentric t))),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) (k : Fin (m + 1)), (k : ℕ) = i →
        b i = mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1))
          (fun u : openSimplex (m + 1) => s.toSingular (barycentric u)) t
          (EuclideanSpace.single k (1 : ℝ))) ∧
      (τ.sign s = 1 ↔ b.orientation = W.orientation.toFun (s.toSingular (barycentric t))) := by
  obtain ⟨b, hb⟩ := τ.isOfClass.exists_edgeBasis finrank_euclideanSpace_fin s t
  exact ⟨b, hb, τ.isOfClass.sign_eq_one_iff τ.isFundamentalCycle s t hb⟩

end DefectTQFT
