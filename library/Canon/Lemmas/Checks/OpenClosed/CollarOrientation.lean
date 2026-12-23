/-
Collars and the boundary orientation.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Checks.OpenClosed.JanichCollar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.Orientation.Prod

/-!
# Collars reverse the boundary orientation

With the half line as first factor, a collar reverses orientation exactly when its bottom has the
boundary orientation, outward vector first.  This holds at every point, corners included.

## Main results

* `Checks.preservesAt_neg_iff_of_covector`: the two conditions agree at a point of the bottom.
* `Checks.reverses_collar_iff_of_janich`: they agree for the collar of a face of an ⟨n⟩-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module ChartedSpace

noncomputable section

namespace Checks

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The image of a product orientation of `ℝ × F` under an isomorphism to `E`, compared with the
orientation of a basis of `E` which consists of an outward vector and the images of a basis of
`F`. -/
theorem map_prod_eq_neg_iff [FiniteDimensional ℝ F]
    {e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1))}
    (he : ∀ i, e i = EuclideanSpace.single 0 1) (A : (EuclideanSpace ℝ (Fin 1) × F) ≃ₗ[ℝ] E)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ0 : ∀ w, ℓ (A (0, w)) = 0)
    (hℓ1 : 0 < ℓ (A (EuclideanSpace.single 0 1, 0)))
    (oF : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (h : finrank ℝ F + 1 = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ F)) ℝ F) (c : Basis (Fin (finrank ℝ E)) ℝ E)
    (hc0 : ℓ (c (Fin.cast h 0)) < 0)
    (hc : ∀ i : Fin (finrank ℝ F), c (Fin.cast h i.succ) = A (0, b i)) :
    _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (_root_.Orientation.prod e.orientation oF)) = -o ↔
      (b.orientation = oF ↔ c.orientation = o) := by
  set u := _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
    (_root_.Orientation.map _ A (_root_.Orientation.prod e.orientation oF)) with hu
  let B := (e.prod b).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) F)
  have hB : B.orientation = _root_.Orientation.prod e.orientation b.orientation :=
    (_root_.Orientation.prod_basis_orientation e b).symm
  let c₁ := (B.map A).reindex (finCongr A.finrank_eq)
  have hc₁ : c₁.orientation = _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A (_root_.Orientation.prod e.orientation b.orientation)) := by
    rw [Basis.orientation_reindex, Basis.orientation_map, hB]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h0 : c₁ (Fin.cast h 0) = A (EuclideanSpace.single 0 1, 0) := by
    have hi : (finCongr A.finrank_eq).symm (Fin.cast h 0) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) F
          (Sum.inl ⟨0, by omega⟩) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [Basis.prod_apply]
    simp [he]
  have hs : ∀ i : Fin (finrank ℝ F), c₁ (Fin.cast h i.succ) = A (0, b i) := by
    intro i
    have hi : (finCongr A.finrank_eq).symm (Fin.cast h i.succ) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) F (Sum.inr i) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv, hdim, Nat.add_comm]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [Basis.prod_apply]
    simp
  -- the given basis has the opposite orientation
  have hcc₁ : c.orientation = -c₁.orientation := by
    rw [← Basis.orientation_neg_single c₁ (Fin.cast h 0)]
    have hsucc : ∀ i, i ≠ Fin.cast h 0 → ∃ i' : Fin (finrank ℝ F), i = Fin.cast h i'.succ := by
      intro i hi
      obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.2 (show Fin.cast h.symm i ≠ 0 from fun e =>
        hi (Fin.ext (show (i : ℕ) = 0 from congrArg Fin.val e)))
      exact ⟨i', Fin.ext (show (i : ℕ) = i'.succ from (congrArg Fin.val hi').symm)⟩
    refine Basis.orientation_eq_of_forall_ne c _ (Fin.cast h 0) (fun i hi => ?_) ℓ
      (fun i hi => ?_) hc0 ?_
    · obtain ⟨i', rfl⟩ := hsucc i hi
      rw [Basis.unitsSMul_apply, Function.update_of_ne hi, Pi.one_apply, one_smul, hs, hc]
    · obtain ⟨i', rfl⟩ := hsucc i hi
      rw [Basis.unitsSMul_apply, Function.update_of_ne hi, Pi.one_apply, one_smul, hs, hℓ0]
    · rw [Basis.unitsSMul_apply, Function.update_self, h0, Units.smul_def, map_smul]
      simpa using hℓ1
  rcases Basis.orientation_eq_or_eq_neg b oF with hb | hb
  · have h1 : c₁.orientation = u := by rw [hc₁, ← hb]
    rw [hcc₁, h1, _root_.Orientation.neg_eq_iff]
    exact (iff_true_left hb.symm).symm
  · have hb' : b.orientation = -oF := (_root_.Orientation.neg_eq_iff.2 hb).symm
    have h1 : c₁.orientation = -u := by
      rw [hc₁, hb', _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg,
        _root_.Orientation.reindex_neg]
    have h2 : u = -c₁.orientation := by rw [h1, _root_.Orientation.neg_neg_eq]
    have hne : b.orientation ≠ oF := fun e => Module.Ray.ne_neg_self _ (e.symm.trans hb')
    rw [hcc₁, ← h2, iff_false_left hne]
    rcases Basis.orientation_eq_or_eq_neg c₁ o with ho | ho
    · rw [ho, h2]
      exact iff_of_true rfl fun e => Module.Ray.ne_neg_self _ e.symm
    · rw [ho, h2]
      exact iff_of_false (Module.Ray.ne_neg_self _) fun e => e rfl

/-- A vector outside the image of an injective map, followed by the images of a basis, is a
basis. -/
theorem exists_basis_cons (h : finrank ℝ F + 1 = finrank ℝ E) {L : F →ₗ[ℝ] E}
    (hL : Injective L) (b : Basis (Fin (finrank ℝ F)) ℝ F) {ℓ : E →ₗ[ℝ] ℝ}
    (hℓ : ∀ w, ℓ (L w) = 0) {v : E} (hv : ℓ v ≠ 0) :
    ∃ c : Basis (Fin (finrank ℝ E)) ℝ E, c (Fin.cast h 0) = v ∧
      ∀ i : Fin (finrank ℝ F), c (Fin.cast h i.succ) = L (b i) := by
  have hlin : LinearIndependent ℝ (Fin.cons v (L ∘ b) : Fin (finrank ℝ F + 1) → E) := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL),
      fun hmem => hv ?_⟩
    have hle : Submodule.span ℝ (range (L ∘ b)) ≤ LinearMap.ker ℓ :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hℓ (b i))
    exact hle hmem
  have hcard : Fintype.card (Fin (finrank ℝ F + 1)) = finrank ℝ E := by rw [Fintype.card_fin, h]
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank hlin hcard).reindex (finCongr h), ?_,
    fun i => ?_⟩
  · rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  · rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl

end Linear

/-- On the vectors of the bottom, the differential of a map of a cylinder is that of its
restriction to the bottom. -/
theorem mfderiv_bottom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
    [ChartedSpace G P] {c : EuclideanHalfSpace 1 × P → W} {x : P}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)) (w : F) :
    mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x) ((0, w) : EuclideanSpace ℝ (Fin 1) × F) =
      mfderiv J I (fun z => c (halfLineMk 0, z)) x w := by
  have h := mfderiv_comp (I := J) (I' := (𝓡∂ 1).prod J) (I'' := I) x hc
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt J ((𝓡∂ 1).prod J) (fun z : P => (halfLineMk 0, z)) x)
  rw [mfderiv_prod_right] at h
  exact (congrArg (fun L => L w) h).symm

section Covector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]

/-- **A collar reverses orientation exactly when its bottom has the boundary orientation.**  At a
point of the bottom, let the covector `ℓ` vanish along the bottom and be positive on the direction
of the collar.  The comparison is made with a basis whose first vector points outward and whose
other vectors are the images of a basis of the bottom. -/
theorem preservesAt_neg_iff_of_covector {oP : Manifold.Orientation J P}
    {o : Manifold.Orientation I W} {c : EuclideanHalfSpace 1 × P → W} {x : P}
    (hbij : Bijective (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x))) (ℓ : E →L[ℝ] ℝ)
    (hℓ0 : ∀ w : F, ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((0, w) : EuclideanSpace ℝ (Fin 1) × F)) = 0)
    (hℓ1 : 0 < ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F)))
    (h : finrank ℝ F + 1 = finrank ℝ E) (b : Basis (Fin (finrank ℝ F)) ℝ F)
    (C : Basis (Fin (finrank ℝ E)) ℝ E) (hC0 : ℓ (C (Fin.cast h 0)) < 0)
    (hC : ∀ i : Fin (finrank ℝ F), C (Fin.cast h i.succ) =
      mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x) ((0, b i) : EuclideanSpace ℝ (Fin 1) × F)) :
    (BordismB.halfLine.prod oP).PreservesAt (-o) c (halfLineMk 0, x) ↔
      (b.orientation = oP.toFun x ↔ C.orientation = o.toFun (c (halfLineMk 0, x))) := by
  let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
  let A : (EuclideanSpace ℝ (Fin 1) × F) ≃ₗ[ℝ] E := LinearEquiv.ofBijective D.toLinearMap hbij
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  refine Iff.trans ?_ (map_prod_eq_neg_iff (e := e)
    (fun i => by simp [e, Subsingleton.elim _ (0 : Fin 1)]) A ℓ.toLinearMap hℓ0 hℓ1 (oP.toFun x)
    (o.toFun (c (halfLineMk 0, x))) h b C hC0 hC)
  constructor
  · rintro ⟨A', hA', ho⟩
    have hAA' : A = A' := LinearEquiv.ext fun v => (hA' v).symm
    rw [hAA']
    exact ho
  · exact fun ho => ⟨A, fun _ => rfl, ho⟩

end Covector

/-- The map `j : P → W` carries the orientation of `P` to the boundary orientation of `W`, outward
vector first: a basis of a tangent space of `P` is positive exactly when its image, with an outward
vector in front, is a positive basis. -/
def IsBoundaryOriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
    [ChartedSpace G P] [IsManifold J 1 P] (oP : Manifold.Orientation J P) (j : P → W)
    (o : Manifold.Orientation I W) : Prop :=
  ∃ h : finrank ℝ F + 1 = finrank ℝ E, ∀ (x : P)
    (b : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J x))
    (C : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (j x))),
    IsOutwardPointing I (j x) (C (Fin.cast h 0)) →
      (∀ i : Fin (finrank ℝ F), C (Fin.cast h i.succ) = mfderiv J I j x (b i)) →
        (b.orientation = oP.toFun x ↔ C.orientation = o.toFun (j x))

section Janich

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- At a point which is sent to a wall, the differential takes a vector which points into the source
to a vector with nonnegative coordinate for this wall. -/
theorem mfderiv_apply_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → X} {x : M}
    (hf : MDifferentiableAt I (𝓠 m) f x) {q : Fin m}
    (hq : (chartAt (EuclideanQuadrant m) (f x) (f x)).1 q = 0) {v : E}
    (hv : extChartAt I x x + v ∈ range I) :
    0 ≤ EuclideanSpace.proj q (mfderiv I (𝓠 m) f x v) := by
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj q
  have hmin : IsLocalMinOn (fun y => ℓ (writtenInExtChartAt I (𝓠 m) x f y)) (range I)
      (extChartAt I x x) := by
    refine Eventually.of_forall fun y => ?_
    have h0 : ℓ (writtenInExtChartAt I (𝓠 m) x f (extChartAt I x x)) = 0 := by
      rw [writtenInExtChartAt, comp_apply, comp_apply, extChartAt_to_inv]
      exact hq
    change ℓ (writtenInExtChartAt I (𝓠 m) x f (extChartAt I x x)) ≤ _
    rw [h0]
    exact (chartAt (EuclideanQuadrant m) (f x) (f ((extChartAt I x).symm y))).2 q
  have h := hmin.hasFDerivWithinAt_nonneg (ℓ.hasFDerivAt.comp_hasFDerivWithinAt _ hf.hasMFDerivAt.2)
    (mem_posTangentConeAt_of_segment_subset (I.convex_range.segment_subset (mem_range_self _) hv))
  exact h

variable [IsManifold (𝓠 m) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
  {c : EuclideanHalfSpace 1 × P → X}

omit [FiniteDimensional ℝ F] [IsManifold J ∞ P] in
/-- At each point of a collar of a listed face some coordinate vanishes along the face and is
positive on the direction of the collar. -/
theorem exists_covector_of_janich (𝓙 : JanichStructure (m := m) X n) (i : Fin n)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓠 m) ∞ c)
    (hci : ∀ z, c (halfLineMk 0, z) ∈ 𝓙.face i) (x : P) :
    ∃ q : Fin m,
      (chartAt (EuclideanQuadrant m) (c (halfLineMk 0, x)) (c (halfLineMk 0, x))).1 q = 0 ∧
      (∀ w : F, EuclideanSpace.proj q (mfderiv ((𝓡∂ 1).prod J) (𝓠 m) c (halfLineMk 0, x)
        ((0, w) : EuclideanSpace ℝ (Fin 1) × F)) = 0) ∧
      0 < EuclideanSpace.proj q (mfderiv ((𝓡∂ 1).prod J) (𝓠 m) c (halfLineMk 0, x)
        ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F)) := by
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := m) (c (halfLineMk 0, x))
  obtain ⟨q, hq⟩ := exists_wall_of_janich 𝓙 i hB (hci x)
  have hself := mem_cornerBox_self hB.mem_source hB.pos
  have hq0 := (hq _ hself).1.1 (hci x)
  have hd : MDifferentiableAt ((𝓡∂ 1).prod J) (𝓠 m) c (halfLineMk 0, x) :=
    (hc _).mdifferentiableAt (by simp)
  have hcb : Continuous fun z => c (halfLineMk 0, z) :=
    hc.contMDiff.continuous.comp (Continuous.prodMk_right _)
  let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod J) (𝓠 m) c (halfLineMk 0, x)
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj q
  have hℓ0 : ∀ w : F, ℓ (D (0, w)) = 0 := fun w => by
    refine (congrArg ℓ (mfderiv_bottom hd w)).trans (mfderiv_apply_eq_zero
      (hd.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) ?_ w)
    filter_upwards [hcb.continuousAt.eventually (isOpen_cornerBox.mem_nhds hself)] with z hz
    exact (hq _ hz).1.1 (hci z)
  refine ⟨q, hq0, hℓ0, lt_of_le_of_ne (mfderiv_apply_nonneg hd hq0 ?_) fun h0 => ?_⟩
  · rw [extChartAt_prod, ModelWithCorners.range_prod]
    refine ⟨?_, ?_⟩
    · change extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) + EuclideanSpace.single 0 1 ∈
        range (𝓡∂ 1)
      rw [range_modelWithCornersEuclideanHalfSpace]
      have h := (chartAt (EuclideanHalfSpace 1) (halfLineMk 0) (halfLineMk 0)).2
      change 0 ≤ (chartAt (EuclideanHalfSpace 1) (halfLineMk 0) (halfLineMk 0)).1 0 + _
      simpa using add_nonneg h zero_le_one
    · simp
  · obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 1) × F, D v = EuclideanSpace.single q (1 : ℝ) :=
      (hc.mfderivToContinuousLinearEquiv (by simp) (halfLineMk 0, x)).surjective _
    have h1 : ℓ (D v) = 1 := by
      rw [hv]
      simp [ℓ]
    have h2 : v = v.1 0 • ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F) +
        (0, v.2) := by
      refine Prod.ext ?_ (by simp)
      ext k
      fin_cases k
      simp
    have h3 : ℓ (D (EuclideanSpace.single 0 1, 0)) = 0 := h0.symm
    rw [h2, map_add, map_smul, map_add, map_smul, h3, hℓ0, smul_zero, add_zero] at h1
    exact zero_ne_one h1

/-- **The boundary orientation of a face and its collars.**  A collar of a listed face of an
⟨n⟩-manifold reverses orientation exactly when its bottom carries the boundary orientation, outward
vector first. -/
theorem reverses_collar_iff_of_janich (𝓙 : JanichStructure (m := m) X n) (i : Fin n)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓠 m) ∞ c)
    (hci : ∀ z, c (halfLineMk 0, z) ∈ 𝓙.face i) {oP : Manifold.Orientation J P}
    {o : Manifold.Orientation (𝓠 m) X}
    (h : finrank ℝ F + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) :
    (BordismB.halfLine.prod oP).Reverses o c ↔
      IsBoundaryOriented oP (fun z => c (halfLineMk 0, z)) o := by
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod J) (𝓠 m) c p) := fun p =>
    (hc.mfderivToContinuousLinearEquiv (by simp) p).bijective
  have hout : ∀ (z : X) (q : Fin m), (chartAt (EuclideanQuadrant m) z z).1 q = 0 →
      ∀ v : EuclideanSpace ℝ (Fin m), IsOutwardPointing (𝓠 m) z v → v q < 0 := by
    rintro z q hq v ⟨-, ε, hε, hv⟩
    have h1 := hv (ε / 2) (half_pos hε) (half_lt_self hε)
    change _ ∈ interior (range (Subtype.val : EuclideanQuadrant m → _)) at h1
    rw [range_euclideanQuadrant, interior_euclideanQuadrant] at h1
    have h2 : 0 < ((chartAt (EuclideanQuadrant m) z z).1 - (ε / 2) • v) q := h1 q
    rw [PiLp.sub_apply, PiLp.smul_apply, hq, smul_eq_mul] at h2
    nlinarith
  constructor
  · refine fun hrev => ⟨h, fun x b C hC0 hC => ?_⟩
    obtain ⟨q, hq, hℓ0, hℓ1⟩ := exists_covector_of_janich 𝓙 i hc hci x
    have hd := (hc (halfLineMk 0, x)).mdifferentiableAt (by simp)
    exact (preservesAt_neg_iff_of_covector (hbij _) (EuclideanSpace.proj q) hℓ0 hℓ1 h b C
      (hout _ q hq _ hC0) fun i => (hC i).trans (mfderiv_bottom hd _).symm).1 (hrev _)
  · rintro ⟨_, hor⟩ ⟨t, x⟩
    refine (?_ : (BordismB.halfLine.prod oP).PreservesAt (-o) c (halfLineMk 0, x))
      |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x))
          (Continuous.prodMk_left x)) (fun p _ => hc p) ⟨halfLineMk 0, rfl⟩ ⟨t, rfl⟩
    obtain ⟨q, hq, hℓ0, hℓ1⟩ := exists_covector_of_janich 𝓙 i hc hci x
    let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      mfderiv ((𝓡∂ 1).prod J) (𝓠 m) c (halfLineMk 0, x)
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ => -1
    obtain ⟨C, hC0, hC⟩ := exists_basis_cons h (L := D.toLinearMap ∘ₗ LinearMap.inr ℝ _ F)
      ((hbij (halfLineMk 0, x)).1.comp fun _ _ e => congrArg Prod.snd e) (finBasis ℝ F)
      (ℓ := (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap) hℓ0 (v := v)
      (by simp [v])
    have hv : IsOutwardPointing (𝓠 m) (c (halfLineMk 0, x)) v := by
      refine ⟨isBoundaryPoint_quadrant_iff.2 ⟨q, hq⟩, 1, one_pos, fun t ht _ => ?_⟩
      change _ ∈ interior (range (Subtype.val : EuclideanQuadrant m → _))
      rw [range_euclideanQuadrant, interior_euclideanQuadrant]
      intro r
      have h1 := (chartAt (EuclideanQuadrant m) (c (halfLineMk 0, x)) (c (halfLineMk 0, x))).2 r
      change 0 < ((chartAt (EuclideanQuadrant m) (c (halfLineMk 0, x))
        (c (halfLineMk 0, x))).1 - t • v) r
      simpa [v] using add_pos_of_nonneg_of_pos h1 ht
    refine (preservesAt_neg_iff_of_covector (hbij _) (EuclideanSpace.proj q) hℓ0 hℓ1 h
      (finBasis ℝ F) C (by rw [hC0]; simp [v]) hC).2 (hor x (finBasis ℝ F) C ?_ fun i => ?_)
    · exact (congrArg (IsOutwardPointing (𝓠 m) (c (halfLineMk 0, x))) hC0).mpr hv
    · exact (hC i).trans (mfderiv_bottom ((hc _).mdifferentiableAt (by simp)) _)

end Janich

end Checks
