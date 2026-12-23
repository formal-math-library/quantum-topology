/-
A density without zeros on a filling with the determinants of a p₁-structure on the collar.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.P1.CollarData
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.FurtherNotions.P1Number.Extension

/-!
# The density of a p₁-structure on a filling

A function `ν` on a manifold stands for the top form whose value on the standard basis of the
tangent space at `y` is `ν y`; its coefficient in the chart at `x` is `ν y` times the determinant of
the change of coordinates.  On an oriented manifold a smooth positive form on an open set continues
from closed subsets to a smooth positive form on the whole manifold.

Let `W` be a filling of a closed oriented three-manifold `M` and `β` a smooth p₁-structure on `M`.
The outward normal and `β` map real bases of the tangent spaces on the collar to matrices of real
determinant.  These determinants continue to a smooth form without zeros.

## Main results

* `Manifold.exists_density`: continuation of positive forms from closed sets.
* `Manifold.exists_boundingDensity`: the form of a p₁-structure.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The determinant is a smooth function of a linear map. -/
theorem contDiff_clm_det : ContDiff ℝ ∞ fun T : E →L[ℝ] E => T.det := by
  let b := finBasis ℝ E
  have h : (fun T : E →L[ℝ] E => T.det) =
      fun T => (Matrix.of fun i j => b.repr (T (b j)) i).det := funext fun T => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    exact LinearMap.toMatrix_apply b b _ i j
  rw [h]
  exact FloerAnalysis.CR.contDiff_matrix_det fun i j =>
    (b.coord i).toContinuousLinearMap.contDiff.comp
      (ContinuousLinearMap.apply ℝ E (b j)).contDiff

/-- **Continuation of a positive form.**  A smooth form of top degree on an open set that is
positive for the orientation continues from a closed subset to a smooth form without zeros. -/
theorem exists_density [T2Space M] [CompactSpace M] (o : Orientation I M)
    (e : Basis (Fin (finrank ℝ E)) ℝ E) {U C : Set M} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) {δ : M → ℝ}
    (hδ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => δ y * (tangentCoordChange I x y y).det) x)
    (hs : ∀ x ∈ U, 0 < frameSign (o.toFun x) (fun i => (e i : TangentSpace I x)) * δ x) :
    ∃ ν : M → ℝ, (∀ x, ν x ≠ 0) ∧
      (∀ x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => ν y * (tangentCoordChange I x y y).det) x) ∧
      ∀ x ∈ C, ν x = δ x := by
  let s : M → ℝ := fun x => frameSign (o.toFun x) (fun i => (e i : TangentSpace I x))
  have loc : ∀ x, ∃ (V : Set M) (n : M → ℝ), IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, 0 < s y * n y) ∧
      (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => n z * (tangentCoordChange I y z z).det) y) ∧
      ∀ y ∈ V, y ∈ C → n y = δ y := by
    intro x
    by_cases hx : x ∈ C
    · exact ⟨U, δ, hU, hCU hx, hs, hδ, fun _ _ _ => rfl⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source := extChartAt_source_mem_nhds x
    have h2 : ∀ᶠ y in 𝓝 x, y ∉ C := hC.isOpen_compl.mem_nhds hx
    obtain ⟨V, hVs, hV, hxV⟩ := eventually_nhds_iff.1 ((o.locally_const x).and (h1.and h2))
    refine ⟨V, fun y => s x * (tangentCoordChange I y x y).det, hV, hxV, fun y hy => ?_,
      fun y hy => ?_, fun y hy hyC => absurd hyC (hVs y hy).2.2⟩
    · obtain ⟨⟨A, hA, hAo⟩, hyx, -⟩ := hVs y hy
      have hd : (tangentCoordChange I y x y).det ≠ 0 :=
        det_tangentCoordChange_ne_zero' I (mem_extChartAt_source y) hyx
      have h3 : s y = SignType.sign (tangentCoordChange I y x y).det * s x := by
        have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
        let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := e
        have h4 : (⇑A ∘ fun i => (e i : TangentSpace I y)) =
            ⇑((tangentCoordChange I y x y : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ ⇑b :=
          funext fun i => hA (e i)
        refine (frameSign_map A _ _).symm.trans ?_
        rw [hAo, h4]
        exact frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b _ hd
      have h5 : s x * s x = 1 := by
        simp only [s, frameSign]
        split_ifs <;> norm_num
      have h6 : s y * (s x * (tangentCoordChange I y x y).det) =
          |(tangentCoordChange I y x y).det| := by
        rw [h3, ← sign_mul_self]
        linear_combination SignType.sign (tangentCoordChange I y x y).det *
          (tangentCoordChange I y x y).det * h5
      rw [h6]
      exact abs_pos.2 hd
    · refine ((contMDiffAt_const (c := s x)).mul (contDiff_clm_det.contMDiff.contMDiffAt.comp y
        (contMDiffAt_coordChange_comp (hVs y hy).2.1))).congr_of_eventuallyEq
          (.of_forall fun z => ?_)
      show s x * (tangentCoordChange I z x z).det * (tangentCoordChange I y z z).det =
        s x * ((tangentCoordChange I z x z).comp (tangentCoordChange I y z z)).det
      rw [mul_assoc, ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  choose V n hV hxV hpos hsm hn using loc
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  refine ⟨fun y => ∑ᶠ i, f i y • n i y, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 : (∑ᶠ i, f i x • n i x) ∈ {t : ℝ | 0 < s x * t} :=
      f.finsum_smul_mem_convex (mem_univ x)
        (fun i hi => hpos i x (hf i (subset_tsupport _ hi)))
        (convex_halfSpace_gt (IsLinearMap.mk (mul_add _) fun c t => mul_left_comm _ _ _) 0)
    have h2 : (∑ᶠ i, f i x • n i x) = 0 := hx
    rw [h2] at h1
    simp at h1
  · have h2 : (fun y => (∑ᶠ i, f i y • n i y) * (tangentCoordChange I x y y).det) =
        fun y => ∑ᶠ i, f i y • (n i y * (tangentCoordChange I x y y).det) := funext fun y => by
      rw [mul_comm, ← smul_eq_mul, smul_finsum]
      exact finsum_congr fun i => by simp only [smul_eq_mul]; ring
    rw [h2]
    exact f.contMDiffAt_finsum fun i hi => hsm i x (hf i hi)
  · exact f.finsum_smul_mem_convex (t := {δ x}) (mem_univ x)
      (fun i hi => hn i x (hf i (subset_tsupport _ hi)) hx) (convex_singleton _)

end General

/-- The determinant of the values of a linear map on the standard basis. -/
def boundingDet (L : BoundingModel →L[ℝ] (Fin 4 → ℂ)) : ℂ :=
  (Matrix.of fun i j => L (boundingBasis j) i).det

/-- The first standard vector is the normal one. -/
theorem boundingBasis_zero : boundingBasis 0 = (EuclideanSpace.single 0 1, 0) := by
  rw [boundingBasis, Basis.reindex_apply,
    show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 from
      (Equiv.symm_apply_eq _).2 rfl]
  simp

/-- The other standard vectors are those of three-space. -/
theorem boundingBasis_succ (k : Fin 3) :
    boundingBasis k.succ = (0, EuclideanSpace.single k 1) := by
  rw [boundingBasis, Basis.reindex_apply,
    show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm k.succ = Sum.inr k from
      (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.add_comm k 1))]
  simp

/-- The determinant is smooth in the linear map. -/
theorem contDiff_boundingDet : ContDiff ℝ ∞ boundingDet :=
  FloerAnalysis.CR.contDiff_matrix_det fun i j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).contDiff.comp
      (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (boundingBasis j)).contDiff

/-- The determinant of a composite. -/
theorem boundingDet_comp (L : BoundingModel →L[ℝ] (Fin 4 → ℂ))
    (T : BoundingModel →L[ℝ] BoundingModel) :
    boundingDet (L.comp T) = (T.det : ℂ) * boundingDet L := by
  have h : (Matrix.of fun i j => L (T (boundingBasis j)) i) =
      (Matrix.of fun i j => L (boundingBasis j) i) *
        (LinearMap.toMatrix boundingBasis boundingBasis
          (T : BoundingModel →ₗ[ℝ] BoundingModel)).map Complex.ofRealHom := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← boundingBasis.sum_repr (T (boundingBasis j)), map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, Complex.real_smul, mul_comm, Matrix.map_apply,
      LinearMap.toMatrix_apply]
    rfl
  have h2 : (T.det : ℂ) = ((LinearMap.toMatrix boundingBasis boundingBasis
      (T : BoundingModel →ₗ[ℝ] BoundingModel)).map Complex.ofRealHom).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix boundingBasis,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [h2, mul_comm, boundingDet, boundingDet, ← Matrix.det_mul, ← h]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The standard basis, indexed by the dimension. -/
def euclideanStdBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)

/-- The vectors of the standard basis. -/
theorem euclideanStdBasis_cast (n : ℕ) (h : n = finrank ℝ (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    euclideanStdBasis n (Fin.cast h j) = EuclideanSpace.single j 1 := by
  simp [euclideanStdBasis]

/-- The determinant of the outward normal and a p₁-structure on the collar is real, with the sign of
the standard basis. -/
theorem exists_boundingDet_collarP1 (β : P1Lift o 0) (p : EuclideanHalfSpace 1 × M) :
    ∃ r : ℝ, boundingDet (collarP1 (fun _ => β) p) = -r ∧
      0 < frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) * r := by
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p.2) :=
    euclideanStdBasis 3
  obtain ⟨r, hr, hro, hdet⟩ := β.det_sign p.2 c
  refine ⟨r, ?_, ?_⟩
  · have h0 : ∀ k : Fin 3, collarP1 (fun _ => β) p (boundingBasis k.succ) 0 = 0 := fun k => by
      rw [boundingBasis_succ, collarP1_apply]
      simp
    have h1 : collarP1 (fun _ => β) p (boundingBasis 0) 0 = -1 := by
      rw [boundingBasis_zero, collarP1_apply]
      simp
    have h2 : ((Matrix.of fun i j => collarP1 (fun _ => β) p (boundingBasis j) i).submatrix Fin.succ
        (Fin.succAbove 0)) =
          Matrix.of fun i j => β.toFun p.2 (stabilizedFrame β.add_finrank c j) i := by
      ext i j
      have h3 : stabilizedFrame β.add_finrank c j =
          (0, (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3))) := by
        exact Prod.ext (Subsingleton.elim _ _)
          ((FurtherNotions.P1.stabilizedFrame_zero_snd _ _ _).trans (euclideanStdBasis_cast 3 _ j))
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, h3, Fin.succAbove_zero,
        boundingBasis_succ]
      rfl
    rw [boundingDet, Matrix.det_succ_row_zero, Finset.sum_eq_single 0, h2, hdet]
    · simp [h1]
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp [h0]
    · simp
  · by_cases h : 0 < r
    · rw [show frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) = 1
        from frameSign_basis_of_eq (b := c) (hro.1 h), one_mul]
      exact h
    · rw [show frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) = -1
        from frameSign_basis_of_ne (b := c) fun h' => h (hro.2 h')]
      have := lt_of_le_of_ne (not_lt.1 h) hr
      linarith

/-- The standard basis of the model space, indexed by the dimension. -/
def boundingFrame : Basis (Fin (finrank ℝ BoundingModel)) ℝ BoundingModel :=
  ((euclideanStdBasis 1).prod (euclideanStdBasis 3)).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3)))

/-- The sign of the standard basis at a point of the collar. -/
theorem frameSign_collar (W : BordismB.Bounding (𝓡 3) M o) (p : EuclideanHalfSpace 1 × M) :
    SignType.sign (show BoundingModel →L[ℝ] BoundingModel from
        mfderiv boundingCorners boundingCorners W.collar p).det *
      frameSign (W.orientation.toFun (W.collar p))
        (fun i => (boundingFrame i : TangentSpace boundingCorners (W.collar p))) =
      -frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) := by
  obtain ⟨A, hA, hAo⟩ := W.reverses_collar p
  rw [show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun i => Fin.ext rfl] at hAo
  replace hAo : _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) A
      ((BordismB.halfLine.prod o).toFun p) = (-W.orientation).toFun (W.collar p) := by
    refine Eq.trans ?_ hAo
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ)
      (M := TangentSpace boundingCorners (W.collar p))
      (ι := Fin (finrank ℝ BoundingModel))) _).symm
  let B : BoundingModel ≃ₗ[ℝ] BoundingModel := A
  have hB : (show BoundingModel →L[ℝ] BoundingModel from
      mfderiv boundingCorners boundingCorners W.collar p).det =
        LinearMap.det (B : BoundingModel →ₗ[ℝ] BoundingModel) :=
    congrArg LinearMap.det (LinearMap.ext fun v => (hA v).symm)
  have h1 : frameSign (V := TangentSpace boundingCorners (W.collar p))
      ((-W.orientation).toFun (W.collar p)) (⇑A ∘ ⇑boundingFrame) =
      frameSign (V := TangentSpace boundingCorners p)
        ((BordismB.halfLine.prod o).toFun p) ⇑boundingFrame := by
    rw [← hAo]
    exact frameSign_map A _ _
  have h2 : frameSign (V := TangentSpace boundingCorners p)
      ((BordismB.halfLine.prod o).toFun p) ⇑boundingFrame =
      frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) := by
    refine (frameSign_prod (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin 3))
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from BordismB.halfLine.toFun p.1)
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from o.toFun p.2)
      (euclideanStdBasis 1) (euclideanStdBasis 3)).trans ?_
    exact (congrArg₂ (· * ·) (frameSign_basis_of_eq rfl) rfl).trans (one_mul _)
  have h3 : frameSign (V := BoundingModel) (-(W.orientation.toFun (W.collar p)))
      ⇑(boundingFrame.map B) = -frameSign (V := BoundingModel)
        (W.orientation.toFun (W.collar p)) ⇑(boundingFrame.map B) := frameSign_neg_basis _ _
  have : FiniteDimensional ℝ (TangentSpace boundingCorners (W.collar p)) :=
    inferInstanceAs (FiniteDimensional ℝ BoundingModel)
  have h4 := frameSign_comp_basis (V := TangentSpace boundingCorners (W.collar p))
    (W.orientation.toFun (W.collar p)) boundingFrame (B : BoundingModel →ₗ[ℝ] BoundingModel)
    (LinearEquiv.isUnit_det' B).ne_zero
  rw [hB]
  refine h4.symm.trans (neg_eq_iff_eq_neg.1 (h3.symm.trans (h1.trans h2)))

/-- **The density of a p₁-structure on a filling.**  The determinants of the outward normal and a
smooth p₁-structure on the collar are the values of a smooth form without zeros. -/
theorem exists_boundingDensity (W : BordismB.Bounding (𝓡 3) M o) {β : P1Lift o 0}
    (hβ : BordismB.IsSmoothP1 β) :
    ∃ ν : W.carrier → ℝ, (∀ x, ν x ≠ 0) ∧
      (∀ x, ContMDiffAt boundingCorners 𝓘(ℝ, ℝ) ∞
        (fun y => ν y * (tangentCoordChange boundingCorners x y y).det) x) ∧
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < 1 →
        (Matrix.of fun i j => BordismB.collarValue W β p (boundingBasis j) i).det =
          (ν (W.collar p) : ℂ) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨ν, h1, h2, -⟩ := exists_density W.orientation boundingFrame isOpen_empty isClosed_empty
      Subset.rfl (δ := 0) (by simp) (by simp)
    exact ⟨ν, h1, h2, fun p => isEmptyElim p.2⟩
  have := W.compactSpace_boundary
  let g : W.carrier → EuclideanHalfSpace 1 × M := invFun W.collar
  have hg : ∀ p, g (W.collar p) = p := leftInverse_invFun W.injective_collar
  have hgl : ∀ p, IsLocalDiffeomorphAt boundingCorners boundingCorners ∞ g (W.collar p) :=
    isLocalDiffeomorphAt_invFun W.isLocalDiffeomorph_collar W.injective_collar
  let G (y : W.carrier) : BoundingModel →L[ℝ] BoundingModel :=
    mfderiv boundingCorners boundingCorners g y
  let T (p : EuclideanHalfSpace 1 × M) : BoundingModel →L[ℝ] BoundingModel :=
    mfderiv boundingCorners boundingCorners W.collar p
  have hGT : ∀ p, (G (W.collar p)).comp (T p) = .id ℝ BoundingModel := fun p => by
    have h := mfderiv_comp p ((hgl p).mdifferentiableAt (by simp))
      ((W.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))
    rw [show g ∘ W.collar = id from funext hg, mfderiv_id] at h
    exact h.symm
  let Φ (y : W.carrier) : BoundingModel →L[ℝ] (Fin 4 → ℂ) :=
    (collarP1 (fun _ => β) (g y)).comp (G y)
  have hr : ∀ p, ∃ r : ℝ, boundingDet (Φ (W.collar p)) = r ∧
      0 < frameSign (W.orientation.toFun (W.collar p))
        (fun i => (boundingFrame i : TangentSpace boundingCorners (W.collar p))) * r := fun p => by
    obtain ⟨r, hr, h⟩ := exists_boundingDet_collarP1 β p
    have h1 : (G (W.collar p)).det * (T p).det = 1 := by
      have h2 := congrArg ContinuousLinearMap.det (hGT p)
      rwa [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
    have h2 : (SignType.sign (T p).det : ℝ) * frameSign (W.orientation.toFun (W.collar p))
        (fun i => (boundingFrame i : TangentSpace boundingCorners (W.collar p))) =
        -frameSign (o.toFun p.2) (fun i => (euclideanStdBasis 3 i : TangentSpace (𝓡 3) p.2)) :=
      frameSign_collar W p
    refine ⟨-((G (W.collar p)).det * r), ?_, ?_⟩
    · rw [boundingDet_comp, hg, hr]
      push_cast
      ring
    · rcases lt_or_gt_of_ne (right_ne_zero_of_mul_eq_one h1) with hT | hT
      · have hG : (G (W.collar p)).det < 0 := by
          by_contra h3
          nlinarith
        rw [sign_neg hT, SignType.coe_neg_one, neg_one_mul, neg_inj] at h2
        rw [h2]
        nlinarith
      · have hG : 0 < (G (W.collar p)).det := by
          by_contra h3
          nlinarith
        rw [sign_pos hT, SignType.coe_one, one_mul] at h2
        rw [h2]
        nlinarith
  have hs : ∀ x ∈ range W.collar, ContMDiffAt boundingCorners 𝓘(ℝ, ℝ) ∞
      (fun y => (boundingDet (Φ y)).re * (tangentCoordChange boundingCorners x y y).det) x := by
    rintro _ ⟨p, rfl⟩
    have hs : IsSmoothCoframeAt boundingCorners Φ (W.collar p) :=
      (isSmoothCoframeAt_collarP1 (P1Lift.isSmoothFamily_const_iff.2 hβ) _).comp_mfderiv
        (hgl p).contMDiffAt
    refine (Complex.reCLM.contMDiff.contMDiffAt.comp _
      (contDiff_boundingDet.contMDiff.contMDiffAt.comp _ hs)).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
    show (boundingDet (Φ y)).re * (tangentCoordChange boundingCorners (W.collar p) y y).det =
      (boundingDet ((Φ y).comp (tangentCoordChange boundingCorners (W.collar p) y y))).re
    rw [boundingDet_comp (Φ y), Complex.re_ofReal_mul, mul_comm]
  obtain ⟨ν, h1, h2, h3⟩ := exists_density W.orientation boundingFrame
    W.isLocalDiffeomorph_collar.isOpen_range
    (isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous 1)
    (image_subset_range _ _) hs fun x ⟨p, hp⟩ => by
      obtain ⟨r, hr, h⟩ := hr p
      rw [← hp, hr, Complex.ofReal_re]
      exact h
  refine ⟨ν, h1, h2, fun p hp => ?_⟩
  obtain ⟨r, hr, -⟩ := hr p
  rw [h3 _ ⟨p, le_of_lt hp, rfl⟩, hr, Complex.ofReal_re, ← hr]
  have hG : ∀ w, G (W.collar p) w = (T p).inverse w := fun w => by
    obtain ⟨A, hA⟩ : (T p).IsInvertible := isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)
    have h := DFunLike.congr_fun (hGT p) (A.symm w)
    rw [← hA] at h ⊢
    simpa using h
  have hΦ : ∀ w, Φ (W.collar p) w = BordismB.collarValue W β p w := fun w => by
    show collarP1 (fun _ => β) (g (W.collar p)) (G (W.collar p) w) = _
    rw [hg, hG]
    rfl
  simp only [boundingDet, hΦ]

end Manifold
