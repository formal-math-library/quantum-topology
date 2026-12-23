/-
Fitted networks are carried by fillings.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.DefectTQFT.Proofs.FRS.Filling.Plaque
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Fitted networks are carried

The ribbons and coupons of a fitted network, read in the connecting manifold, form ribbons and
coupons of a bordism, hence a ribbon graph of a filling of weight `0` with the same figures.

## Main results

* `DefectTQFT.FRS.IsFitted.exists_graph`: a graph with the figures of the network, read through
  the given embedding.
* `DefectTQFT.FRS.IsFitted.exists_isCarried`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Module
open RibbonGraphB (level outward unitSquare spaceOrientation spaceCoord)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS


/-- A map of space whose derivative sends the first two axes to a positive pair of the slice and
the third upwards preserves orientation. -/
theorem preservesAt_slab {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] {o : Manifold.Orientation (𝓡∂ 2) X} {ψ : ℝ × ℝ × ℝ → X × ℝ}
    {q : ℝ × ℝ × ℝ} {u v : EuclideanSpace ℝ (Fin 2)} {a b β : ℝ}
    (huv : IsPositivePair o (ψ q).1 u v) (hβ : 0 < β)
    (h₁ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
      ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
    (h₂ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
      ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
    (h₃ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      ((a • u + b • v, β) : EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (o.prod realLine) ψ q := by
  obtain ⟨bE', hbE, hbo⟩ := huv
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := bE'
  set b₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    bE.reindex (finCongr finrank_euclideanSpace_fin) with hb₂
  have hv : ∀ i, b₂ i = ![u, v] i := fun i => by
    rw [hb₂, Basis.reindex_apply]
    show bE' _ = _
    exact (hbE _).trans (congrArg ![u, v] (by simp))
  have hv0 : b₂ 0 = u := hv 0
  have hv1 : b₂ 1 = v := hv 1
  set B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (b₂.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hB
  have hB0 : B 0 = (u, 0) := by
    rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (0 : Fin 3) =
      Sum.inl (0 : Fin 2) from rfl), ← hv0]
    simp [Basis.prod_apply]
  have hB1 : B 1 = (v, 0) := by
    rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (1 : Fin 3) =
      Sum.inl (1 : Fin 2) from rfl), ← hv1]
    simp [Basis.prod_apply]
  have hB2 : B 2 = (0, 1) := by
    rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (2 : Fin 3) =
      Sum.inr (0 : Fin 1) from rfl)]
    simp [Basis.prod_apply]
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  refine Orientation.preservesAt_of_basis_det_pos (n := 3) RibbonGraphB.finrank_space hn
    (Basis.ofEquivFun spaceCoord) B rfl ?_ ?_
  · rw [Orientation.prod_toFun]
    refine Eq.trans (congrArg (fun w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) => _root_.Orientation.prod w
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (show _ = bE.orientation from hbo.symm)) ?_
    refine (_root_.Orientation.prod_basis_orientation bE _).trans (congrArg Basis.orientation
      (show _ = B.reindex (finCongr hn.symm) from Basis.eq_of_apply_eq fun i => ?_))
    obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ
      (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    rcases s with j | j
    · rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply,
        show (finCongr hn.symm).symm (_root_.Orientation.finSumFinrankEquiv ℝ
          (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inl j)) =
            finSumFinEquiv (n := 1) (Sum.inl (finCongr finrank_euclideanSpace_fin j)) from
              Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv]; rfl),
        hB, Basis.reindex_apply, Equiv.symm_apply_apply]
      simp [Basis.prod_apply, hb₂]
    · have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
      rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply,
        show (finCongr hn.symm).symm (_root_.Orientation.finSumFinrankEquiv ℝ
          (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inr j)) =
            finSumFinEquiv (m := 2) (Sum.inr (0 : Fin 1)) from
            Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv, hj]; rfl),
        hB, Basis.reindex_apply, Equiv.symm_apply_apply]
      simp [Basis.prod_apply]
  · obtain ⟨e₀, e₁, e₂⟩ := CGP.UnitBall.ofEquivFun_spaceCoord_apply
    set M : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun x => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q x with hM
    have k₀ : M ((Basis.ofEquivFun spaceCoord) 0) = B 0 := by rw [e₀, hB0]; exact h₁
    have k₁ : M ((Basis.ofEquivFun spaceCoord) 1) = B 1 := by rw [e₁, hB1]; exact h₂
    have k₂ : M ((Basis.ofEquivFun spaceCoord) 2) = a • B 0 + b • B 1 + β • B 2 := by
      rw [e₂, hB0, hB1, hB2, Prod.smul_mk, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk,
        Prod.mk_add_mk]
      simp only [smul_zero, add_zero, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact h₃
    show 0 < B.det fun i => M ((Basis.ofEquivFun spaceCoord) i)
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, k₀, k₁, k₂, map_add, map_smul, Basis.repr_self]
    simp [hβ]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {N : Network X}

namespace IsFitted

omit [RightRigidCategory C] in
/-- A square which is extended smoothly has the derivative of its extension. -/
theorem mfderiv_eq_squareDeriv {f g : ℝ × ℝ → X.carrier} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q) (hgf : EqOn g f unitSquare) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q v : EuclideanSpace ℝ (Fin 2)) = squareDeriv f q v := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq)
  refine Eq.trans ?_ (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (mfderivWithin_congr (fun t ht => (hgf ht).symm) (hgf hq).symm)).symm
  rw [mfderivWithin_eq_mfderiv hu hg]
  rfl

omit [RightRigidCategory C] in
/-- The interior points of the manifold are those over `t² < h`. -/
theorem isInteriorPoint_iff_sq_lt (he : D.IsConnectingManifold W e) {z : W.carrier} :
    (𝓡∂ (2 + 1)).IsInteriorPoint z ↔ (e z).2 ^ 2 < D.height (e z).1 := by
  refine ⟨fun hz => ?_, he.isInteriorPoint_of_sq_lt⟩
  have hle : (e z).2 ^ 2 ≤ D.height (e z).1 :=
    (he.range_eq ▸ mem_range_self z : e z ∈ {p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1})
  refine hle.lt_of_ne fun heq => ?_
  obtain ⟨s, hs⟩ : e z ∈ range D.incl := D.range_incl ▸ heq
  exact Double.IsConnectingManifold.not_isInteriorPoint_outEnd (W := W) s
    (he.injective ((he.outEnd s).trans hs) ▸ hz)

omit [RightRigidCategory C] in
/-- The embedding is a local diffeomorphism at interior points. -/
theorem isLocalDiffeomorphAt_of_interior (he : D.IsConnectingManifold W e) {z : W.carrier}
    (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e z :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hz
    (Eventually.of_forall fun y => he.contMDiff y) (he.bijective_mfderiv z)

/-- The square of a coupon lifts to the manifold near the unit square. -/
theorem exists_plaqueLift (he : D.IsConnectingManifold W e)
    (c : Fin N.graph.coupons) :
    ∃ (O : Set (ℝ × ℝ)) (P : ℝ × ℝ → W.carrier), IsOpen O ∧ unitSquare ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ P O ∧
      ∀ q ∈ unitSquare, e (P q) = (N.plaque c q, 0) ∧ (𝓡∂ (2 + 1)).IsInteriorPoint (P q) ∧
        ∀ v : ℝ × ℝ, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (P q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) P q v) : EuclideanSpace ℝ (Fin 2) × ℝ) =
            (squareDeriv (N.plaque c) q v, 0) := by
  obtain ⟨O, g, hO, hsub, hg, hgeq⟩ :=
    D.exists_extension_square (N.plaque_contMDiffOn c) (N.plaque_interior c)
  have hlift : ∀ q, ∃ z, e z = (g q, (0 : ℝ)) := fun q => by
    have : ((g q, (0 : ℝ)) : X.carrier × ℝ) ∈ {p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1} := by
      simpa using D.isBoundaryDefining.nonneg (g q)
    exact (he.range_eq.symm ▸ this : _ ∈ range e)
  choose P hP using hlift
  set O' : Set (ℝ × ℝ) := O ∩ g ⁻¹' (𝓡∂ 2).interior X.carrier
  have hO' : IsOpen O' := hg.continuousOn.isOpen_inter_preimage hO
    ((𝓡∂ 2).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hint : ∀ q ∈ O', (𝓡∂ (2 + 1)).IsInteriorPoint (P q) := fun q hq => by
    refine he.isInteriorPoint_of_sq_lt ?_
    have hne : D.height (g q) ≠ 0 := fun h0 =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (g q)).1 hq.2
        ((D.isBoundaryDefining.eq_zero_iff _).1 h0)
    rw [hP]
    simpa using (D.isBoundaryDefining.nonneg (g q)).lt_of_ne' hne
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q => (g q, (0 : ℝ))) O :=
    hg.prodMk contMDiffOn_const
  have hcont : ContinuousOn P O :=
    (he.contMDiff.continuous.isClosedEmbedding he.injective).isInducing.continuousOn_iff.2
      (hG.continuousOn.congr fun q _ => hP q)
  have hPs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ P O' := fun q hq => by
    have hloc := isLocalDiffeomorphAt_of_interior he (hint q hq)
    have hGq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q => (g q, (0 : ℝ))) q :=
      hG.contMDiffAt (hO.mem_nhds hq.1)
    have hsrc : hloc.localInverse.source ∈ 𝓝 ((g q, (0 : ℝ)) : X.carrier × ℝ) :=
      hP q ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun q => hloc.localInverse (g q, (0 : ℝ))) q :=
      (hloc.localInverse.contMDiffOn_toFun.contMDiffAt hsrc).comp q hGq
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hGq.continuousAt.preimage_mem_nhds hsrc] with t ht
    exact he.injective ((hP t).trans (hloc.localInverse_right_inv ht).symm)
  have hsq : unitSquare ⊆ O' := fun q hq =>
    ⟨hsub hq, show g q ∈ _ from (hgeq hq).symm ▸ N.plaque_interior c q hq⟩
  refine ⟨O', P, hO', hsq, hPs, fun q hq => ⟨(hP q).trans (by rw [hgeq hq]), hint q (hsq hq),
    fun v => ?_⟩⟩
  have hgq := (hg.contMDiffAt (hO.mem_nhds (hsub hq))).mdifferentiableAt (by simp)
  have hd : squareDeriv (N.plaque c) q v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q v : EuclideanSpace ℝ (Fin 2)) :=
    (mfderiv_eq_squareDeriv hq hgq hgeq v).symm
  have h2 := congrArg (fun L => L v) (mfderiv_comp q
    (he.contMDiff.mdifferentiableAt (by simp) (x := P q))
    ((hPs.contMDiffAt (hO'.mem_nhds (hsq hq))).mdifferentiableAt (by simp)))
  have h3 : e ∘ P = fun q => (g q, (0 : ℝ)) := funext hP
  rw [h3, mfderiv_prodMk hgq mdifferentiableAt_const, mfderiv_const] at h2
  rw [hd]
  exact h2.symm

omit [RightRigidCategory C] in
/-- A positive pair at a point of the slice and an upward vector are read in space through a
reading of the manifold which preserves orientation. -/
theorem exists_frame (he : D.IsConnectingManifold W e) {z : W.carrier}
    (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) {g : ℝ × ℝ → X.carrier} {q : ℝ × ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q) (hgz : e z = (g q, 0))
    (hpos : IsPositivePair X.orientation (g q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (0, 1)))
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin (2 + 1))} {a b β : ℝ} (hβ : 0 < β)
    (h₁ : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z v₁ : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (1, 0), 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
    (h₂ : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z v₂ : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (0, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
    (h₃ : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z v₃ : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (a, b), β) : EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ∃ φ : ℝ × ℝ × ℝ → W.carrier, φ 0 = z ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation φ 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = v₃ := by
  set p₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set p₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set p₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (p₁ + a • p₃).prod (p₂ + b • p₃)
  set ψ : ℝ × ℝ × ℝ → X.carrier × ℝ := fun p => (g (q + L p), (β • p₃) p)
  have hA : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p => q + L p) 0 L :=
    hasMFDerivAt_iff_hasFDerivAt.2 (L.hasFDerivAt.const_add q)
  have hψ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ 0
      (ContinuousLinearMap.prod ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q).comp L) (β • p₃)) :=
    ((show HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (q + L 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q) by
      rw [map_zero, add_zero]; exact hg.hasMFDerivAt).comp (0 : ℝ × ℝ × ℝ) hA).prodMk
      (hasMFDerivAt_iff_hasFDerivAt.2 (β • p₃).hasFDerivAt)
  have hψ0 : ψ 0 = e z := by rw [hgz]; simp [ψ]
  have hloc := isLocalDiffeomorphAt_of_interior he hz
  set φ : ℝ × ℝ × ℝ → W.carrier := hloc.localInverse ∘ ψ
  have hφ0 : φ 0 = z :=
    (congrArg hloc.localInverse hψ0).trans hloc.localInverse_eventuallyEq_left.self_of_nhds
  have hsrc : hloc.localInverse.source ∈ 𝓝 (ψ 0) :=
    hψ0.symm ▸ hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 :=
    ((hloc.localInverse.contMDiffOn_toFun.contMDiffAt hsrc).mdifferentiableAt (by simp)).comp 0
      hψ.mdifferentiableAt
  have hev : e ∘ φ =ᶠ[𝓝 0] ψ := by
    filter_upwards [hψ.continuousAt.preimage_mem_nhds hsrc] with t ht
    exact hloc.localInverse_right_inv ht
  have hcomp : ∀ v : ℝ × ℝ × ℝ, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 v) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (L v), β * v.2.2) :
          EuclideanSpace ℝ (Fin 2) × ℝ) := fun v => by
    have h := congrArg (fun T => T v)
      (mfderiv_comp 0 (he.contMDiff.mdifferentiableAt (by simp) (x := φ 0)) hφd)
    rw [hev.mfderiv_eq, hψ.mfderiv, hφ0] at h
    exact h.symm
  have hL : L (1, 0, 0) = (1, 0) ∧ L (0, 1, 0) = (0, 1) ∧ L (0, 0, 1) = (a, b) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [L, p₁, p₂, p₃]
  refine ⟨φ, hφ0, hφd, ?_, ?_, ?_, ?_⟩
  · have hd : ∀ v : ℝ × ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ 0 v : EuclideanSpace ℝ (Fin 2) × ℝ) =
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (L v), β * v.2.2) :
            EuclideanSpace ℝ (Fin 2) × ℝ) := fun v => by
      rw [hψ.mfderiv]
      rfl
    have hψp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (X.orientation.prod realLine) ψ 0 := by
      refine preservesAt_slab (u := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (1, 0))
        (v := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q (0, 1)) (a := a) (b := b) (β := β) ?_ hβ
        ((hd _).trans (by rw [hL.1, mul_zero])) ((hd _).trans (by rw [hL.2.1, mul_zero]))
        ((hd _).trans ?_)
      · show IsPositivePair X.orientation (g (q + L 0)) _ _
        rw [map_zero, add_zero]
        exact hpos
      · rw [hL.2.2, mul_one, show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp]
        let g' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g q
        exact congrArg (fun w => (w, β)) ((g'.map_add _ _).trans
          (congrArg₂ (· + ·) (g'.map_smul a _) (g'.map_smul b _)))
    exact Manifold.Orientation.PreservesAt.of_comp_left (he.preserves (φ 0))
      (hψp.congr_of_eventuallyEq hev.symm) (he.contMDiff.mdifferentiableAt (by simp)) hφd
  all_goals refine (he.bijective_mfderiv z).injective ((hcomp _).trans ?_)
  · rw [hL.1, mul_zero]; exact h₁.symm
  · rw [hL.2.1, mul_zero]; exact h₂.symm
  · rw [hL.2.2, mul_one]; exact h₃.symm

/-- **A fitted network is drawn in the given connecting manifold**: a graph there has, read
through the given embedding, its figures. -/
theorem exists_graph (he : D.IsConnectingManifold W e) (h : IsFitted D W e N) :
    ∃ G, HasFigureOf (⟨W, G, 0⟩ : DecoratedCobordism DecoratedSurface.empty D.surface) e N ∧
      (fun w => (e ∘ w.1, w.2)) '' G.figure.2 = N.couponFigure := by
  classical
  choose T F φ hT hF hφm hφs hφi hφl hrel hfree using fun r => exists_evenRibbon he h r
  choose O P hO hsub hP hPq using fun c => exists_plaqueLift (N := N) he c
  let de : W.carrier → (EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) :=
    fun z => mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z
  let vel : Fin N.graph.ribbons → ℝ → (EuclideanSpace ℝ (Fin (2 + 1))) := fun r s =>
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T r) (Icc 0 1) s (1 : ℝ)
  have hinterior : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((𝓡∂ (2 + 1)).IsInteriorPoint (T r s) ↔
      (N.strand r (φ r s)).2 ^ 2 < D.height (N.strand r (φ r s)).1) := fun r s hs => by
    rw [isInteriorPoint_iff_sq_lt he, (hrel r s hs).1]
  have hlvl : ∀ r b, ∀ s ∈ Icc (0 : ℝ) 1, φ r s = level b → s = level b :=
    fun r b s hs hsb => hφi r hs (by cases b <;> simp [level]) (hsb.trans (hφl r b).symm)
  have hlmem : ∀ b, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  let R : BordismRibbons DecoratedSurface.empty D.surface W :=
    { graph := N.graph
      colouring := N.colouring
      strand := T
      framing := F
      plaque := P
      annular_eq := N.annular_eq
      strand_contMDiffOn := hT
      framing_contMDiffOn := hF
      framing_independent := fun r s hs => by
        obtain ⟨-, a, β, γ, ha, hβ, hv, hf⟩ := hrel r s hs
        have hli := N.framing_independent r (φ r s) (hφm r hs)
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        have hxy' : x • vel r s + y • (show (EuclideanSpace ℝ (Fin (2 + 1))) from F r s) = 0 := hxy
        have h1 := congrArg (de (T r s)) hxy'
        rw [map_zero, map_add, map_smul, map_smul] at h1
        rw [show de (T r s) (vel r s) = _ from hv, show de (T r s) (F r s) = _ from hf] at h1
        have h2 : (x * a + y * γ) • curveVelocity (N.strand r) (φ r s) +
            (y * β) • N.framing r (φ r s) = 0 := by
          refine Eq.trans ?_ h1
          module
        obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hli _ _ h2
        have hy : y = 0 := (mul_eq_zero.1 h4).resolve_right hβ.ne'
        subst hy
        simpa [ha.ne'] using h3
      plaque_contMDiffOn := fun c => ⟨O c, hO c, hsub c, hP c⟩
      plaque_immersion := fun c q hq => by
        have hli : LinearIndependent ℝ ![squareDeriv (N.plaque c) q (1, 0),
            squareDeriv (N.plaque c) q (0, 1)] := by
          obtain ⟨B, hB, -⟩ := N.plaque_positive c q hq
          have hB' : ![squareDeriv (N.plaque c) q (1, 0), squareDeriv (N.plaque c) q (0, 1)] =
              B ∘ Fin.cast finrank_euclideanSpace_fin.symm := by
            funext i
            rw [Function.comp_apply, hB]
            rfl
          rw [hB']
          exact B.linearIndependent.comp _ (Fin.cast_injective _)
        let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (P c) q
        refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
        have h1 : ∀ w, de (P c q) (L w) = (squareDeriv (N.plaque c) q w, 0) := (hPq c q hq).2.2
        have h2 := congrArg (de (P c q)) hv
        rw [map_zero, show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp,
          map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h1] at h2
        obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hli v.1 v.2
          (by simpa using congrArg Prod.fst h2)
        exact Prod.ext h3 h4
      plaque_interior := fun c q hq => (hPq c q hq).2.1
      strand_interior := fun r s hs hne => (hinterior r s hs).2
        (h.mem_open r _ (hφm r hs) fun b hb hsb => hne b hb (hlvl r b s hs hsb))
      strand_injective := fun r r' s hs s' hs' heq => by
        obtain ⟨rfl, h2⟩ := N.strand_injective r r' _ (hφm r hs) _ (hφm r' hs')
          ((hrel r s hs).1.symm.trans ((congrArg e heq).trans (hrel r' s' hs').1))
        exact ⟨rfl, hφi r hs hs' h2⟩
      plaque_injective := fun c c' q hq q' hq' heq => N.plaque_injective c c' q hq q' hq'
        (congrArg Prod.fst ((hPq c q hq).1.symm.trans ((congrArg e heq).trans (hPq c' q' hq').1)))
      strand_plaque := fun r c s hs q hq heq => by
        obtain ⟨b, top, hmem, hsb, hq2⟩ := N.strand_plaque r c _ (hφm r hs) q hq
          ((hrel r s hs).1.symm.trans ((congrArg e heq).trans (hPq c q hq).1))
        exact ⟨b, top, hmem, hlvl r b s hs hsb, hq2⟩
      legs_attached := fun c top => by
        obtain ⟨xs, hsort, hxs, hall⟩ := N.legs_attached c top
        refine ⟨xs, hsort, hxs, List.forall₂_iff_get.2 ⟨hall.length_eq, fun i hi hj => ?_⟩⟩
        have hx : xs.get ⟨i, hj⟩ ∈ Ioo (0 : ℝ) 1 := hxs _ (List.get_mem _ _)
        obtain ⟨hend, ⟨a, β, hβ, hv⟩, hν⟩ := (List.forall₂_iff_get.1 hall).2 i hi hj
        generalize (N.graph.legs c top).get ⟨i, hi⟩ = b at hend hv hν ⊢
        generalize xs.get ⟨i, hj⟩ = x at hx hend hv ⊢
        have hq : (x, level top) ∈ unitSquare :=
          ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
        obtain ⟨hPe, hPint, hPd⟩ := hPq c _ hq
        have hlb := hφl b.1 b.2
        obtain ⟨heT, a', β', γ, ha', hβ', hv', hf'⟩ := hrel b.1 _ (hlmem b.2)
        rw [hlb] at heT hv' hf'
        have hz : T b.1 (level b.2) = P c (x, level top) :=
          he.injective (heT.trans (hend.trans hPe.symm))
        set d₁ := squareDeriv (N.plaque c) (x, level top) (1, 0)
        set d₂ := squareDeriv (N.plaque c) (x, level top) (0, 1)
        let v₁ : EuclideanSpace ℝ (Fin (2 + 1)) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (P c) (x, level top) ((1 : ℝ), (0 : ℝ))
        let v₂ : EuclideanSpace ℝ (Fin (2 + 1)) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (P c) (x, level top) ((0 : ℝ), (1 : ℝ))
        have hw : de (P c (x, level top)) (vel b.1 (level b.2)) =
            a' • curveVelocity (N.strand b.1) (level b.2) := hz ▸ hv'
        refine ⟨hz, a' * a, a' * β, v₁, v₂, rfl, rfl, mul_pos ha' hβ, ?_, ?_⟩
        · refine (he.bijective_mfderiv (P c (x, level top))).injective ?_
          show de (P c (x, level top)) ((-outward b.2) • vel b.1 (level b.2)) =
            de (P c (x, level top)) ((a' * a) • v₁ + (a' * β * outward top) • v₂)
          rw [map_smul, hw, map_add, map_smul, map_smul, smul_comm, hv,
            show de (P c (x, level top)) v₁ = (d₁, 0) from hPd _,
            show de (P c (x, level top)) v₂ = (d₂, 0) from hPd _]
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_add, smul_smul,
            mul_assoc]
        have hob : -outward b.2 * -outward b.2 = 1 := by cases b.2 <;> norm_num [outward]
        have hcv : curveVelocity (N.strand b.1) (level b.2) =
            ((-outward b.2 * a) • d₁ + (-outward b.2 * (β * outward top)) • d₂, 0) := by
          have h1 := congrArg (fun w => (-outward b.2) • w) hv
          simp only [smul_smul, hob, one_smul, Prod.smul_mk, smul_add, smul_zero] at h1
          exact h1
        obtain ⟨Og, g, hOg, hsubg, hg, hgeq⟩ :=
          D.exists_extension_square (N.plaque_contMDiffOn c) (N.plaque_interior c)
        have hgdiff := (hg.contMDiffAt (hOg.mem_nhds (hsubg hq))).mdifferentiableAt
          (n := ∞) (by simp)
        have hgd := mfderiv_eq_squareDeriv hq hgdiff hgeq
        obtain ⟨ψ, hψ0, hψd, hψp, hψ1, hψ2, hψ3⟩ := exists_frame he hPint
          (g := g) (q := (x, level top))
          hgdiff (hPe.trans (by rw [hgeq hq]))
          (show IsPositivePair X.orientation (g (x, level top))
            (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g _ (1, 0))
            (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g _ (0, 1)) by
              rw [hgd, hgd, hgeq hq]; exact N.plaque_positive c _ hq)
          (v₁ := v₁) (v₂ := v₂) (v₃ := F b.1 (level b.2)) (a := γ * (-outward b.2 * a))
          (b := γ * (-outward b.2 * (β * outward top))) (β := β') hβ'
          (by rw [hgd]; exact hPd _) (by rw [hgd]; exact hPd _) (by
            refine (show de (P c (x, level top)) (F b.1 (level b.2)) = _ from hz ▸ hf').trans ?_
            let G : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
              mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (x, level top)
            show _ = (G (_, _), β')
            have h10 : G (1, 0) = d₁ := hgd _
            have h01 : G (0, 1) = d₂ := hgd _
            rw [show ∀ s t : ℝ, ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) from
              fun s t => by simp, map_add, map_smul, map_smul, h10, h01, hν, hcv]
            simp [Prod.smul_mk, smul_add, smul_smul])
        exact ⟨ψ, hψ0.trans hz.symm, hψd, hψp, hψ1, hψ2, hψ3⟩
      free_end := fun b hb => by
        obtain ⟨m, hm, hcol, hpos, hend, hnear⟩ := hfree b.1 b.2 hb
        exact ⟨true, m, hm, hcol, hpos, hend, hnear⟩
      marks_bottom := fun p hp => isEmptyElim p.pt
      marks_top := fun m hm => by
        obtain ⟨b, hb, hbm⟩ := h.marks_covered m hm
        refine ⟨b, hb, he.injective (((hrel b.1 _ (hlmem b.2)).1.trans ?_).trans
          (he.outEnd m.pt).symm)⟩
        rw [hφl]
        exact hbm }
  obtain ⟨G, hG, -⟩ := R.exists_cobordismGraph
  refine ⟨G, ?_, ?_⟩
  · show (fun z => _) '' G.figure.1 = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩, rfl⟩
      obtain ⟨heT, a', β, γ, ha', hβ, hv, hf⟩ := hrel r s hs
      refine ⟨r, φ r s, hφm r hs, (hinterior r s hs).1 hint, a * a', mul_pos ha ha', b * β,
        mul_pos hb hβ, b * γ + c * a', Network.figurePoint_ext heT ?_ ?_⟩
      · show de (T r s) ((a * outward (N.graph.dir r)) • vel r s) = _
        rw [N.dir_eq, map_smul, show de (T r s) (vel r s) = _ from hv, smul_smul]
        simp [outward]
      · show de (T r s) (b • (show (EuclideanSpace ℝ (Fin (2 + 1))) from F r s) + c • vel r s) = _
        rw [map_add, map_smul, map_smul, show de (T r s) (vel r s) = _ from hv,
          show de (T r s) (F r s) = _ from hf]
        module
    · rintro ⟨r, s', hs', hlt, a, ha, b, hb, c, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hφs r hs'
      obtain ⟨heT, a', β, γ, ha', hβ, hv, hf⟩ := hrel r s hs
      refine ⟨_, ⟨r, s, hs, a / a', div_pos ha ha', b / β, div_pos hb hβ,
        (c - b / β * γ) / a', (hinterior r s hs).2 hlt, rfl⟩, Network.figurePoint_ext heT ?_ ?_⟩
      · show de (T r s) ((a / a' * outward (N.graph.dir r)) • vel r s) = _
        rw [N.dir_eq, map_smul, show de (T r s) (vel r s) = _ from hv, smul_smul]
        simp [outward, ha'.ne']
      · show de (T r s) ((b / β) • (show (EuclideanSpace ℝ (Fin (2 + 1))) from F r s) +
          ((c - b / β * γ) / a') • vel r s) = _
        rw [map_add, map_smul, map_smul, show de (T r s) (vel r s) = _ from hv,
          show de (T r s) (F r s) = _ from hf, smul_smul, smul_add, smul_smul, smul_smul,
          div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ ha'.ne']
        module
  · show (fun w => _) '' G.figure.2 = _
    rw [hG]
    have hfun : ∀ c, e ∘ unitSquare.domRestrict (P c) =
        fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) :=
      fun c => funext fun q => (hPq c q q.2).1
    ext ⟨w, arr⟩
    constructor
    · rintro ⟨⟨w', _⟩, ⟨c, rfl, hw⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
      exact ⟨c, rfl, hfun c ▸ hw.comp_left e⟩
    · rintro ⟨c, rfl, ρ, hρ, hb, hm⟩
      exact ⟨(fun q => P c (ρ q : ℝ × ℝ), _), ⟨c, rfl, ρ, fun q => rfl, hb, hm⟩,
        Prod.ext (funext fun q => ((congrFun (hfun c) (ρ q)).trans (hρ q).symm)) rfl⟩

/-- **A fitted network is carried by a filling** on the given connecting manifold. -/
theorem exists_isCarried (he : D.IsConnectingManifold W e) (h : IsFitted D W e N) :
    ∃ G, IsCarried D N
      (⟨W, G, 0⟩ : DecoratedCobordism DecoratedSurface.empty D.surface) :=
  let ⟨G, h₁, h₂⟩ := h.exists_graph he
  ⟨G, rfl, e, he, h₁, h₂⟩

end IsFitted

end DefectTQFT.FRS

end
