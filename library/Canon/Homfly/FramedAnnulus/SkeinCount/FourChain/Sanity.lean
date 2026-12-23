import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.BentChain
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainSign
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.FourChainMap
import Canon.Lemmas.FurtherProofs.SkeinCount.PushedCurve
import Canon.Lemmas.SkeinCount.ChainBrane
import Canon.Lemmas.SkeinCount.PushedCrossing
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists

/-!
# Tests for four-chains and linking numbers

The threefold is `ℝ³` in `ℂ³` with the vector field `∂/∂x₃`, and the chain is the space
`y₁ = y₂ = 0`, cut along `ℝ³`.

* Two half-spaces with edge `ℝ³` are a four-chain if one of them leaves it upwards and the other one
  downwards, both keep the orientation of the edge, and neither returns to `ℝ³` or ends elsewhere.
* Every four-chain is immersed along its boundary, and the Lagrangian has no complex tangent
  vectors.  The chain depends neither on the length of the field nor, up to the order of the two
  sheets, on its sign.  Complex lines through `ℝ³` meet the two sheets with opposite signs.
* In a family of holomorphic half-planes transversality fails where the boundary is tangent to
  `∂/∂x₃` and where an interior point passes through `ℝ³`.  The linking number changes there.  At a
  tangency the framing of the boundary makes up for it.
* The boundary of a transverse surface is immersed.  If it is embedded, it is a framed link.
* The linking number is the number of intersections with the chain after a shift of the curve near
  its boundary along `Jν`, where `ν` is tangent to `L` and normal to the boundary and to the field.
* When a chain that crosses `ℝ³` in the boundary of a half-plane `σ` is pushed off `ℝ³` along `σ`,
  the intersections of `σ` with the boundary of a curve are added to its linking number.
* A disc whose boundary is the unit circle of the plane `x₃ = 0` has the linking number `-1`.
  Positive speed along a boundary means that the surface is on the left, in every chart.
* A four-chain is that of a brane in the sense of `SkeinsOnBranes.BraneFamily`, whose chain may come
  back to `L` in general, with the same transverse curves and the same linking numbers.
-/

noncomputable section

open Supplements Supplements.PushedCrossing Module Set SkeinsOnBranes Polynomial
open SkeinsOnBranes.Flat (chainMap)
open scoped Manifold ContDiff Topology

namespace SkeinCount.FourChainSanity

/-- Two half-spaces with edge `ℝ³`, bent upwards and downwards, are a four-chain. -/
theorem isFourChain_bentMap {g h : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hgp : IsProperMap g) (hhp : IsProperMap h) (hg : HasDerivAt g 1 0) (hh : HasDerivAt h (-1) 0)
    (hg0 : ∀ t, 0 ≤ t → (g t = 0 ↔ t = 0)) (hh0 : ∀ t, 0 ≤ t → (h t = 0 ↔ t = 0)) :
    IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation (bentMap g h) Flat.boundaryParam where
  isAlmostComplexStructure := Flat.isAlmostComplexStructure
  exists_isLagrangianEmbedding := ⟨_, Flat.isTamed, Flat.isLagrangian⟩
  contMDiff_field := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  field_ne_zero _ := Flat.field_ne_zero
  contMDiff := contMDiff_bentMap hgs hhs
  isProperMap := isProperMap_bentMap hgp hhp
  isBoundary := Flat.isBoundary_boundaryParam
  apply_edge := bentMap_boundaryParam ((hg0 0 le_rfl).2 rfl) ((hh0 0 le_rfl).2 rfl)
  mem_range := mem_range_of_bentMap (fun t ht => mt (hg0 t ht.le).1 ht.ne')
    (fun t ht => mt (hh0 t ht.le).1 ht.ne')
  exists_ray := Sum.rec (exists_ray_up hgs hhs hg hh) (exists_ray_down hgs hhs hg hh)

/-- The two halves of the space `y₁ = y₂ = 0` are a four-chain with boundary twice `ℝ³`. -/
theorem isFourChain_flat :
    IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation chainMap Flat.boundaryParam :=
  bentMap_id_neg ▸ isFourChain_bentMap contDiff_id contDiff_neg isProperMap_id
    (Homeomorph.neg ℝ).isProperMap (hasDerivAt_id 0) (hasDerivAt_neg 0) (fun _ _ => Iff.rfl)
    fun _ _ => neg_eq_zero

/-- It is none for the opposite almost complex structure: the halves leave in the wrong order. -/
theorem not_isFourChain_neg :
    ¬ IsFourChain (fun x => -Flat.complexStructure x) Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation chainMap Flat.boundaryParam := by
  intro h
  obtain ⟨ν, hν, he⟩ := h.exists_ray (.inl 0)
  have h0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have he' : Flat.halfLinear 1 ν = - -Flat.mulI (Flat.real Flat.field) :=
    (Flat.mfderiv_chainMap_inl _ ν).symm.trans (he.trans
      (congrArg (fun q => - -Flat.mulI q) (mfderiv_real 0 Flat.field)))
  have h2 := (im_halfLinear 1 ν).symm.trans ((congrArg Complex.im (congrFun (he'.trans
    (neg_neg _)) 2)).trans im_mulI_field)
  linarith

/-- The boundary is `2L` and not `L - L`: with the second half reversed it is no four-chain. -/
theorem not_isFourChain_reverse :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      (Flat.halfOrientation.sum (-Flat.halfOrientation)) chainMap Flat.boundaryParam := by
  intro h
  exact Module.Ray.ne_neg_self _ (h.isBoundary.toFun_eq (Flat.isBoundary_boundaryParam_of
    Flat.isBoundary_edge Flat.isBoundary_edge.reverse) (Sum.inr 0))

/-- One half goes up and the other one down: two halves that go up are no four-chain. -/
theorem not_isFourChain_up :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation (bentMap id id) Flat.boundaryParam := by
  intro h
  obtain ⟨ν, hν, he⟩ := h.exists_ray (.inr 0)
  have h0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have hd := mfderiv_bentMap contDiff_id contDiff_id (hasDerivAt_id 0) (hasDerivAt_id 0)
    (Sum.inr 0) ν
  have he' : Flat.halfLinear 1 ν = Flat.mulI (Flat.real Flat.field) :=
    hd.symm.trans (he.trans (congrArg Flat.mulI (mfderiv_real 0 Flat.field)))
  have h2 := (im_halfLinear 1 ν).symm.trans ((congrArg Complex.im (congrFun he' 2)).trans
    im_mulI_field)
  linarith

/-- A chain that returns to `ℝ³` is not allowed. -/
theorem not_isFourChain_return :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation (bentMap (fun t => t - t ^ 2) fun t => -t) Flat.boundaryParam := by
  intro h
  let p : EuclideanHalfSpace 4 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : bentMap (fun t => t - t ^ 2) (fun t => -t) (.inl p) = Flat.real 0 :=
    (halfLinear_bend _ _).trans (funext fun k => by
      fin_cases k <;> simp [p, Flat.real_apply])
  obtain ⟨m | m, hm⟩ := h.mem_range (.inl p) ⟨0, hp.symm⟩
  · have h1 := congrArg (fun v : EuclideanHalfSpace 4 => v.val 0) (Sum.inl_injective hm)
    simp [p, Flat.edge_val, Flat.edgeLinear_apply] at h1
  · exact Sum.inr_ne_inl hm

/-- A chain with an end at finite distance is not allowed. -/
theorem not_isFourChain_arctan :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation (bentMap Real.arctan fun t => -t) Flat.boundaryParam := by
  intro h
  have hK := h.isProperMap.isCompact_preimage (isCompact_closedBall (0 : Fin 3 → ℂ) 2)
  have hc : Continuous fun w : Flat.Chain => Sum.elim (fun v : EuclideanHalfSpace 4 => v.val 0)
      (fun _ => (0 : ℝ)) w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val).sumElim
      continuous_const
  obtain ⟨c, hc⟩ := (hK.image hc).bddAbove
  let p : EuclideanHalfSpace 4 := ⟨EuclideanSpace.single 0 (|c| + 1), by simp; positivity⟩
  have hp : bentMap Real.arctan (fun t => -t) (.inl p) ∈ Metric.closedBall (0 : Fin 3 → ℂ) 2 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro k
    have hk := congrFun (halfLinear_bend Real.arctan p.val) k
    refine (congrArg norm hk).trans_le ?_
    have ha : |Real.arctan (|c| + 1)| ≤ 2 := abs_le.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (|c| + 1), Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two (|c| + 1), Real.pi_le_four]⟩
    fin_cases k <;> simp [p, ha, -Complex.ofReal_arctan]
  have h1 := hc ⟨_, hp, rfl⟩
  simp [p] at h1
  linarith [le_abs_self c]

/-- A linear map is injective if it is so on a hyperplane and moves one more vector off its
image. -/
theorem injective_of_hyperplane {F V V' : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] {D : V →ₗ[ℝ] V'}
    {B : F →ₗ[ℝ] V} {ν : V} (hB : Function.Injective (D ∘ₗ B)) (hν : ∀ u, D ν ≠ D (B u))
    (hd : finrank ℝ F + 1 = finrank ℝ V) : Function.Injective D := by
  have hF : FiniteDimensional ℝ F := .of_injective B (Function.Injective.of_comp hB)
  have hA : Function.Injective (D ∘ₗ (LinearMap.toSpanSingleton ℝ V ν).coprod B) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, u⟩ h => ?_
    replace h : a • D ν + D (B u) = 0 := by simpa using h
    obtain rfl : a = 0 := by
      by_contra ha
      refine hν (-a⁻¹ • u) ?_
      rw [map_smul, map_smul, ← neg_eq_of_add_eq_zero_right h, neg_smul, smul_neg, neg_neg,
        inv_smul_smul₀ ha]
    rw [zero_smul, zero_add] at h
    exact Prod.ext rfl (hB (h.trans (map_zero (D ∘ₗ B)).symm))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_prod, finrank_self, add_comm, hd])).1 (Function.Injective.of_comp hA)
  exact (Function.Injective.of_comp_iff' D ⟨Function.Injective.of_comp hA, hs⟩).1 hA

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → X} {e : M ⊕ M → W}

/-- The four-chain of a map as in `SkeinCount.IsFourChain`. -/
def bundle [T2Space W] (h : IsFourChain J i o v w f e) : FourChain J i o v :=
  { h with carrier := W, orientation := w, toFun := f, edge := e }

/-- Both notions state the same laws: there is a four-chain exactly when some map of a Hausdorff
four-manifold is one. -/
theorem nonempty_iff_exists_isFourChain : Nonempty (FourChain J i o v) ↔
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (w : Manifold.Orientation (𝓡∂ 4) W) (f : W → X) (e : M ⊕ M → W),
      IsFourChain J i o v w f e :=
  ⟨fun ⟨C⟩ => ⟨C.carrier, _, inferInstance, _, inferInstance, _, _, _, C.isFourChain⟩,
    fun ⟨_, _, _, _, _, _, _, _, h⟩ => ⟨bundle h⟩⟩

/-- A four-chain for the field `v` is one for `-v`, with the two sheets exchanged. -/
theorem isFourChain_neg (h : IsFourChain J i o v w f e) :
    IsFourChain J i o (-v) w f (e ∘ Sum.swap) :=
  h.neg

/-- A four-chain for the field `v` is one for its positive multiples. -/
theorem isFourChain_smul (h : IsFourChain J i o v w f e) {c : M → ℝ}
    (hcs : ContMDiff IM 𝓘(ℝ, ℝ) ∞ c) (hc : ∀ m, 0 < c m) :
    IsFourChain J i o (fun m => c m • v m) w f e :=
  h.smul hcs hc

/-- The dimensions are three for `L` and six for `X`. -/
theorem finrank_eq (h : IsFourChain J i o v w f e) : finrank ℝ F = 3 ∧ finrank ℝ E = 6 := by
  obtain ⟨-, -, -, -, hd, -⟩ := h.isBoundary
  obtain ⟨σ, -, -, h6, -⟩ := h.exists_isLagrangianEmbedding
  rw [finrank_euclideanSpace_fin] at hd
  omega

/-- The Lagrangian `L` has no complex tangent vectors: `J` maps none of its tangent vectors to
another one. -/
theorem turned_ne (h : IsFourChain J i o v w f e) (m : M) {a : TangentSpace IM m} (ha : a ≠ 0)
    (b : TangentSpace IM m) : J (i m) (mfderiv IM 𝓘(ℝ, E) i m a) ≠ mfderiv IM 𝓘(ℝ, E) i m b := by
  obtain ⟨σ, hJ, hi, -, hσ⟩ := h.exists_isLagrangianEmbedding
  intro hab
  refine (hJ (i m) (mfderiv IM 𝓘(ℝ, E) i m a) fun h0 =>
    ha (hi.injective_mfderiv m (h0.trans (map_zero _).symm))).ne' ?_
  exact (congrArg (fun c : E => σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m a, c]) hab).trans
    (hσ m _ b)

/-- Along its boundary the chain has the tangent vectors of `L`. -/
theorem mfderiv_edge (h : IsFourChain J i o v w f e) (m : M ⊕ M) (u : F) :
    (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m) (mfderiv IM (𝓡∂ 4) e m u)) =
      mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m) u := by
  have key : ∀ (s : M → M ⊕ M) (x : M),
      HasMFDerivAt IM IM s x (ContinuousLinearMap.id ℝ F) → (∀ y, Sum.elim id id (s y) = y) →
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e (s x)) (mfderiv IM (𝓡∂ 4) e (s x) u)) =
        mfderiv IM 𝓘(ℝ, E) i x u := fun s x hs hi => by
    have h1 := ((h.contMDiff.mdifferentiable (by norm_num) _).hasMFDerivAt.comp x
      ((h.isBoundary.1.mdifferentiable one_ne_zero _).hasMFDerivAt.comp x hs)).mfderiv
    rw [show f ∘ e ∘ s = i from funext fun y => (h.apply_edge _).trans (congrArg i (hi y))] at h1
    exact (DFunLike.congr_fun h1 u).symm
  rcases m with x | x
  · exact key Sum.inl x (hasMFDerivAt_inl (p := .inl x)) fun _ => rfl
  · exact key Sum.inr x (hasMFDerivAt_inr (p := .inr x)) fun _ => rfl

/-- The rays are transverse to `L`: the chain is an immersion along its boundary. -/
theorem injective_mfderiv (h : IsFourChain J i o v w f e) (m : M ⊕ M) :
    Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m)) := by
  obtain ⟨ν, -, hν⟩ := h.exists_ray m
  obtain ⟨-, -, -, -, hd, -⟩ := h.isBoundary
  obtain ⟨_, -, hi, -⟩ := h.exists_isLagrangianEmbedding
  have hr : ∀ (x : M) (u : F), turnedField J i v x ≠ mfderiv IM 𝓘(ℝ, E) i x u := fun x u =>
    turned_ne h x (h.field_ne_zero x) u
  let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E :=
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m)).toLinearMap
  let B : F →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv IM (𝓡∂ 4) e m).toLinearMap
  refine injective_of_hyperplane (D := D) (B := B) (ν := ν) (fun a b hab => ?_) (fun u hu => ?_) hd
  · exact hi.injective_mfderiv _ ((mfderiv_edge h m a).symm.trans (hab.trans (mfderiv_edge h m b)))
  · have h1 := hν.symm.trans (hu.trans (mfderiv_edge h m u))
    rcases m with x | x
    · exact hr x (-u) ((neg_eq_iff_eq_neg.1 h1).trans (map_neg _ u).symm)
    · exact hr x u h1

end

/-- The rays are not tangent to `L`: two half-spaces that touch `ℝ³` along their edge are no
four-chain, for any vector field. -/
theorem not_isFourChain_touch {v : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x} :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3) v Flat.chainOrientation
      (bentMap (fun t => t ^ 2) fun t => -t ^ 2) Flat.boundaryParam := by
  intro h
  have hd : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hm := mfderiv_bentMap (contDiff_id.pow 2) (contDiff_id.pow 2).neg hd
    (hd.neg.congr_deriv neg_zero) (.inl 0) (EuclideanSpace.single 0 1)
  have h1 : Flat.halfLinear 0 (EuclideanSpace.single 0 1) = 0 := by
    rw [Flat.halfLinear_apply]
    ext k
    fin_cases k <;> simp
  have h0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    injective_mfderiv h (.inl 0) (hm.trans (h1.trans (map_zero _).symm))
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h0

/-- The complex structure `(x, y, z) ↦ (-y, x, i z)` of `ℂ³`, for which the plane `z = 0` of `ℝ³` is
a complex line. -/
def lineMap : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ((Matrix.toLin' !![0, -1, 0; 1, 0, 0; 0, 0, Complex.I]).restrictScalars ℝ).toContinuousLinearMap

/-- This structure maps one vector of `ℝ³` to another. -/
theorem lineMap_real : lineMap (Flat.real (EuclideanSpace.single 0 1)) =
    Flat.real (EuclideanSpace.single 1 1) := by
  ext k
  fin_cases k <;> simp [lineMap, Flat.real_apply, Matrix.vecHead, Matrix.vecTail]

/-- The two halves are no four-chain for this structure, though they leave `ℝ³` in the right
directions. -/
theorem not_isFourChain_line :
    ¬ IsFourChain (fun _ => lineMap) Flat.real (.euclidean 3) (fun _ => Flat.field)
      Flat.chainOrientation chainMap Flat.boundaryParam := fun h =>
  turned_ne h 0 (a := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (fun h0 => one_ne_zero ((PiLp.single_eq_zero_iff 2 0).1 h0))
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
    ((congrArg lineMap (mfderiv_real 0 _)).trans (lineMap_real.trans (mfderiv_real 0 _).symm))

/-- Twice the standard structure is no almost complex structure, so the two halves are no four-chain
for it, though they leave `ℝ³` in the right directions for half the field. -/
theorem not_isFourChain_double :
    ¬ IsFourChain (fun x => (2 : ℝ) • Flat.complexStructure x) Flat.real (.euclidean 3)
      (fun _ => ((1 / 2 : ℝ) • Flat.field : EuclideanSpace ℝ (Fin 3))) Flat.chainOrientation
      chainMap Flat.boundaryParam := by
  intro h
  have h1 : (2 : ℝ) • Flat.mulI ((2 : ℝ) • Flat.mulI 1) = -(1 : Fin 3 → ℂ) :=
    DFunLike.congr_fun (h.isAlmostComplexStructure.comp_self 0) (1 : Fin 3 → ℂ)
  have h2 := congrArg Complex.re (congrFun h1 0)
  norm_num [Flat.mulI_apply] at h2

/-- The vector field is smooth: the two halves are no four-chain for the field that is doubled on
one side of the plane `x₁ = 0`, though the rays are the same. -/
theorem not_isFourChain_jump :
    ¬ IsFourChain Flat.complexStructure Flat.real (.euclidean 3)
      (fun x => ((if x 0 < 0 then 1 else 2 : ℝ) • Flat.field : EuclideanSpace ℝ (Fin 3)))
      Flat.chainOrientation chainMap Flat.boundaryParam := by
  intro h
  have h1 : Continuous fun t : ℝ => (if t < 0 then 1 else 2 : ℝ) := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contMDiff_vectorSpace_iff_contDiff.1 h.contMDiff_field).continuous.comp
        (continuous_id.smul (continuous_const (y := EuclideanSpace.single 0 1))))).congr fun t => ?_
    by_cases ht : t < 0 <;> simp [Flat.field, ht]
  have h2 : Filter.Tendsto (fun t : ℝ => (if t < 0 then 1 else 2 : ℝ)) (𝓝[<] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => (if_pos ht).symm)
  have h3 := tendsto_nhds_unique ((h1.tendsto 0).mono_left nhdsWithin_le_nhds) h2
  norm_num at h3

/-- The flat chain. -/
def flat : FourChain Flat.complexStructure Flat.real (.euclidean 3) fun _ => Flat.field :=
  { isFourChain_flat with
    carrier := Flat.Chain
    orientation := Flat.chainOrientation
    toFun := chainMap
    edge := Flat.boundaryParam }

/-- **The model in coordinates.**  The almost complex structure is the multiplication by `i`, and
the flat chain consists of the half-spaces `v ↦ (v₁, v₂, v₃ ± i v₀)`.  In other chains they are
bent.  Curves are given by polynomials on the upper half-plane, or they are complex lines. -/
theorem flat_apply (z A : Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (v : EuclideanHalfSpace 4)
    (g h : ℝ → ℝ) (P : Fin 3 → ℝ[X]) (p : EuclideanHalfSpace 2) (a : EuclideanSpace ℝ (Fin 2)) :
    Flat.complexStructure z A = Complex.I • A ∧ Flat.real x = (fun k => (x k : ℂ)) ∧
      Flat.field = EuclideanSpace.single 2 1 ∧ flat.toFun = bentMap id (fun t => -t) ∧
      bentMap g h (.inl v) = ![(v.1 1 : ℂ), v.1 2, v.1 3 + g (v.1 0) * Complex.I] ∧
      bentMap g h (.inr v) = ![(v.1 1 : ℂ), v.1 2, v.1 3 + h (v.1 0) * Complex.I] ∧
      polyCurve P p = (fun k => aeval (EuclideanHalfSpace.toComplex p) (P k)) ∧
      complexLine x A a = Flat.real x + (⟨a 0, a 1⟩ : ℂ) • A :=
  ⟨rfl, rfl, rfl, bentMap_id_neg.symm, halfLinear_bend g _, halfLinear_bend h _, rfl, rfl⟩

/-- A complex line `x + z A` through `ℝ³` meets every four-chain with the sign `1` where this leaves
`ℝ³` upwards, and `-1` where it leaves downwards, if `A` gives a positive frame of the plane
`x₃ = 0`. -/
theorem intersectionSign_complexLine {v : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x}
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → Fin 3 → ℂ}
    {e : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → W}
    (h : IsFourChain Flat.complexStructure Flat.real (.euclidean 3) v w f e)
    {x : EuclideanSpace ℝ (Fin 3)} (hv : v x = Flat.field) {A : Fin 3 → ℂ}
    (hA : 0 < (A 0).re * (A 1).im - (A 1).re * (A 0).im) :
    Manifold.intersectionSign (.euclidean 2) w
        (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) f 0
          (e (.inl x)) = 1 ∧
      Manifold.intersectionSign (.euclidean 2) w
        (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) f 0
          (e (.inr x)) = -1 := by
  have h1 := (bundle h).intersectionSign_complexLine (x := x)
    (hv.trans_ne Flat.field_ne_zero) A
  have h2 : (Matrix.of ![fun k => (A k).re, fun k => (A k).im, Flat.field]).det =
      (A 0).re * (A 1).im - (A 1).re * (A 0).im := by
    rw [Matrix.det_fin_three]
    simp [Flat.field]
  rw [hv] at h1
  exact ⟨h1.1.trans (congrArg (fun t : SignType => (t : ℤ)) (sign_pos (h2.ge.trans_lt' hA))),
    h1.2.trans (congrArg (fun t : SignType => -(t : ℤ)) (sign_pos (h2.ge.trans_lt' hA)))⟩

/-- So it does with the orientation that a bundled four-chain records. -/
theorem intersectionSign_orientation {v : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x}
    (C : FourChain Flat.complexStructure Flat.real (.euclidean 3) v) {x : EuclideanSpace ℝ (Fin 3)}
    (hv : v x = Flat.field) {A : Fin 3 → ℂ} (hA : 0 < (A 0).re * (A 1).im - (A 1).re * (A 0).im) :
    Manifold.intersectionSign (.euclidean 2) C.orientation
        (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) C.toFun 0
          (C.edge (.inl x)) = 1 :=
  (intersectionSign_complexLine C.isFourChain hv hA).1

/-- A polynomial curve is transverse if its boundary is nowhere tangent to `∂/∂x₃` and if its
interior misses `ℝ³` and is transverse to the flat chain. -/
theorem isTransverse_polyCurve {P : Fin 3 → ℝ[X]}
    (hb : ∀ p, (EuclideanHalfSpace.toComplex p).im = 0 →
      aeval (EuclideanHalfSpace.toComplex p) (derivative (P 0)) ≠ 0 ∨
        aeval (EuclideanHalfSpace.toComplex p) (derivative (P 1)) ≠ 0)
    (hi : ∀ p, 0 < (EuclideanHalfSpace.toComplex p).im → (polyCurve P p 0).im = 0 →
      (polyCurve P p 1).im = 0 → (polyCurve P p 2).im ≠ 0 ∧ ((starRingEnd ℂ)
        (aeval (EuclideanHalfSpace.toComplex p) (derivative (P 0))) *
          aeval (EuclideanHalfSpace.toComplex p) (derivative (P 1))).im ≠ 0) :
    flat.IsTransverse (polyCurve P) where
  contMDiff := contMDiff_polyCurve P
  exists_linearIndependent p hp :=
    exists_linearIndependent_polyCurve P hp (hb p ((mem_boundary_half p).1 hp))
  notMem_range _ hp := notMem_range_polyCurve P (fun p h h0 h1 => (hi p h h0 h1).1) hp
  surjective_sumDeriv _ hp _ := surjective_polyCurve P (fun p h h0 h1 => (hi p h h0 h1).2) hp

/-- Before and after the boundary becomes tangent to `∂/∂x₃` the curve is transverse. -/
theorem isTransverse_cusp {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    flat.IsTransverse (polyCurve ![X ^ 2, X * (X ^ 2 + C s), C a * X]) :=
  isTransverse_polyCurve (P := cusp a s) (fun _ _ => derivative_cusp_ne_zero a hs _)
    fun _ hp h0 h1 => cusp_transverse ha hp h0 h1

/-- At that moment it is not. -/
theorem not_isTransverse_cusp (a : ℝ) :
    ¬ flat.IsTransverse (polyCurve ![X ^ 2, X * (X ^ 2 + C 0), C a * X]) := by
  intro h
  obtain ⟨m, -, hm⟩ := h.exists_linearIndependent (onAxis 0 le_rfl)
    ((mem_boundary_half _).2 (by simp [toComplex_onAxis]))
  have h1 := LinearIndependent.pair_iff.1 ((congrArg₂ (fun a b : Fin 3 → ℂ =>
    LinearIndependent ℝ ![a, b]) (mfderiv_cusp a) (mfderiv_real m Flat.field)).mp hm) 1 (-a)
    (by rw [one_smul, neg_smul, add_neg_cancel])
  exact one_ne_zero h1.1

/-- Before and after an interior point passes through `ℝ³` the curve is transverse. -/
theorem isTransverse_through {s : ℝ} (hs : s ≠ 0) :
    flat.IsTransverse (polyCurve ![X * (X ^ 2 + 1), X ^ 2 + 1, C s * X]) :=
  isTransverse_polyCurve (P := through s) (fun _ _ => derivative_through_ne_zero s _)
    fun _ hp h0 h1 =>
      ⟨(through_transverse hp h0 h1).1.trans_ne hs, (through_transverse hp h0 h1).2⟩

/-- At that moment it is not. -/
theorem not_isTransverse_through :
    ¬ flat.IsTransverse (polyCurve ![X * (X ^ 2 + 1), X ^ 2 + 1, C 0 * X]) := fun h =>
  h.notMem_range (onAxis 1 zero_le_one) ((mem_interior_half _).2 (by simp [toComplex_onAxis]))
    ⟨0, polyCurve_through_zero.symm⟩

/-- A curve that touches the chain is not transverse. -/
theorem not_isTransverse_touch :
    ¬ flat.IsTransverse (polyCurve ![X * (X ^ 2 + 1) ^ 2, X ^ 2, X]) := fun h =>
  not_surjective_touch _ (h.surjective_sumDeriv (onAxis 1 zero_le_one)
    ((mem_interior_half _).2 (by simp [toComplex_onAxis])) _ polyCurve_touch)

/-- A half-plane that is lifted off `ℝ³` misses the chain.  Its boundary does not lie on `ℝ³`, so it
is not transverse. -/
theorem not_isTransverse_lifted :
    ¬ flat.IsTransverse fun p => ![EuclideanHalfSpace.toComplex p + Complex.I, 0, 0] := fun h => by
  obtain ⟨m, hm, -⟩ := h.exists_linearIndependent (onAxis 0 le_rfl)
    ((mem_boundary_half _).2 (by simp [toComplex_onAxis]))
  simpa [toComplex_onAxis, Flat.real_apply] using congrArg Complex.im (congrFun hm 0)

/-- The half-plane `z ↦ (z, 0, s (Re z))`, for the function `s` with `s 0 = 0` and `s' t = |t|`. -/
def kink (p : EuclideanHalfSpace 2) : Fin 3 → ℂ :=
  ![EuclideanHalfSpace.toComplex p, 0,
    ((∫ t in (0 : ℝ)..(EuclideanHalfSpace.toComplex p).re, |t| : ℝ) : ℂ)]

/-- It is not smooth, so it is not transverse. -/
theorem not_isTransverse_kink : ¬ flat.IsTransverse kink := fun h => by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨t • e, by simp [e]⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => t • e := contDiff_id.smul contDiff_const
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ :=
    contMDiff_iff.2 ⟨hs.continuous.subtype_mk _, fun _ _ => hs.contDiffOn⟩
  have hre (t : ℝ) : (EuclideanHalfSpace.toComplex (γ t)).re = t := by
    simp [γ, e, EuclideanHalfSpace.toComplex]
  have h1 : ContDiff ℝ ∞ fun t => ∫ s in (0 : ℝ)..(EuclideanHalfSpace.toComplex (γ t)).re, |s| :=
    Complex.reCLM.contDiff.comp (contDiff_pi.1 (h.contMDiff.comp hγ).contDiff 2)
  simp only [hre] at h1
  have h3 := (contDiff_infty_iff_deriv.1 h1).2
  rw [funext fun t => Continuous.deriv_integral _ continuous_abs 0 t] at h3
  exact not_differentiableAt_abs_zero (h3.differentiable (by simp) 0)

/-- When the boundary of a curve becomes tangent to `∂/∂x₃` the linking number changes by one. -/
theorem linkingNumber_cusp {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    flat.linkingNumber Flat.isAlmostComplexStructure
        (polyCurve ![X ^ 2, X * (X ^ 2 + C s), C a * X]) =
      if s < 0 then 0 else if 0 < a then 1 else -1 := by
  rcases lt_or_gt_of_ne hs with hs | hs
  · rw [if_pos hs]
    exact intersectionNumber_cusp_of_neg a hs
  · rw [if_neg hs.not_gt]
    exact intersectionNumber_cusp_of_pos ha hs

/-- **The framing and the linking number have a constant sum** at such a tangency.  The framing of
the boundary `γ` by `∂/∂x₃` is the number of crossings, with signs, in its projection along `∂/∂x₃`:
there is one for `s < 0`, and none for `s > 0`. -/
theorem crossings_add_linkingNumber {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, γ t = ![t ^ 2, t * (t ^ 2 + s), a * t]) :
    (∑ᶠ q ∈ {q : ℝ × ℝ | q.1 < q.2 ∧ γ q.1 0 = γ q.2 0 ∧ γ q.1 1 = γ q.2 1},
        (SignType.sign (Matrix.of ![deriv γ q.1, deriv γ q.2, γ q.1 - γ q.2]).det : ℤ)) +
      flat.linkingNumber Flat.isAlmostComplexStructure
        (polyCurve ![X ^ 2, X * (X ^ 2 + C s), C a * X]) = if 0 < a then 1 else -1 := by
  have hd t : deriv γ t = ![2 * t, 3 * t ^ 2 + s, a] := by
    rw [funext hγ]
    refine (hasDerivAt_pi.2 fun k => ?_).deriv
    fin_cases k
    · simpa using hasDerivAt_pow 2 t
    · exact ((hasDerivAt_id t).mul ((hasDerivAt_pow 2 t).add_const s)).congr_deriv (by simp; ring)
    · simpa using (hasDerivAt_id t).const_mul a
  have hq (q : ℝ × ℝ) : q.1 < q.2 ∧ γ q.1 0 = γ q.2 0 ∧ γ q.1 1 = γ q.2 1 ↔
      q.1 = -q.2 ∧ 0 < q.2 ∧ q.2 ^ 2 = -s := by
    simp only [hγ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : q.1 = -q.2 := (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_left h1.ne
      have h5 : 0 < q.2 := by linarith
      replace h3 : q.1 * (q.1 ^ 2 + s) = q.2 * (q.2 ^ 2 + s) := h3
      rw [h4] at h3
      have h6 : q.2 * (q.2 ^ 2 + s) = 0 := by linarith
      exact ⟨h4, h5, by linarith [(mul_eq_zero.1 h6).resolve_left h5.ne']⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by simp [h1], by simp [h1, h3]⟩
  rw [linkingNumber_cusp ha hs]
  rcases lt_or_gt_of_ne hs with h | h
  · have hr := Real.sqrt_pos.2 (neg_pos.2 h)
    have hr2 := Real.sq_sqrt (neg_pos.2 h).le
    set r := √(-s)
    have e : {q : ℝ × ℝ | q.1 < q.2 ∧ γ q.1 0 = γ q.2 0 ∧ γ q.1 1 = γ q.2 1} = {(-r, r)} := by
      ext q
      refine (hq q).trans ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩
      · have h4 : q.2 = r := by nlinarith
        exact Prod.ext (h1.trans (congrArg Neg.neg h4)) h4
      · rintro rfl
        exact ⟨rfl, hr, hr2⟩
    have h2 : (Matrix.of ![deriv γ (-r), deriv γ r, γ (-r) - γ r]).det = 16 * r ^ 4 * a := by
      rw [hd, hd, hγ, hγ, Matrix.det_fin_three, show s = -r ^ 2 by linarith]
      simp
      ring
    rw [if_pos h, add_zero, e, finsum_mem_singleton, h2, sign_mul, sign_pos (by positivity),
      one_mul]
    rcases lt_or_gt_of_ne ha with h' | h'
    · rw [if_neg h'.not_gt, sign_neg h']
      rfl
    · rw [if_pos h', sign_pos h']
      rfl
  · have e : {q : ℝ × ℝ | q.1 < q.2 ∧ γ q.1 0 = γ q.2 0 ∧ γ q.1 1 = γ q.2 1} = ∅ :=
      eq_empty_of_forall_notMem fun q h1 => by nlinarith [((hq q).1 h1).2.2, sq_nonneg q.2]
    rw [e, finsum_mem_empty, zero_add, if_neg h.not_gt]

/-- When an interior point of a curve passes through `ℝ³` the linking number changes its sign. -/
theorem linkingNumber_through {s : ℝ} (hs : s ≠ 0) :
    flat.linkingNumber Flat.isAlmostComplexStructure
        (polyCurve ![X * (X ^ 2 + 1), X ^ 2 + 1, C s * X]) =
      if s < 0 then 1 else -1 :=
  intersectionNumber_through hs

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m} {C : FourChain J i o v}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {u : S → X}

omit [T2Space X] [CompactSpace S] in
/-- The boundary of a transverse surface is immersed. -/
theorem mfderiv_boundary_ne_zero (h : C.IsTransverse u) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))) ≠ 0 := by
  obtain ⟨m, -, hm⟩ := h.exists_linearIndependent p hp
  exact hm.ne_zero 0

omit [T2Space X] in
/-- If the boundary of a transverse surface is embedded, it is a link, which `v` frames. -/
theorem exists_isBoundaryLink {R : Set ℂ} {i : thickening R → X}
    {o : Manifold.Orientation (𝓡 3) (thickening R)} {v : ∀ m : thickening R, TangentSpace (𝓡 3) m}
    {C : FourChain J i o v} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (h : C.IsTransverse u) (hu : InjOn u ((𝓡∂ 2).boundary S)) :
    ∃ D : Homfly.ClosedLink R, IsBoundaryLink i v u D :=
  SkeinCount.exists_isBoundaryLink hi C.contMDiff_field h.contMDiff hu h.exists_linearIndependent

/-- The maps `Φ s` **shift** the surface `u` at its boundary along `Jν`, and not off `K`.  Here `ν`
is tangent to `L` and independent of the boundary and of the field `v`. -/
structure IsShift (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
    (v : ∀ m : M, TangentSpace IM m) (u : S → X) (K : Set S) (Φ : ℝ × S → X) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ
  apply_zero : ∀ p, Φ (0, p) = u p
  apply_of_notMem : ∀ s, ∀ p ∉ K, Φ (s, p) = u p
  exists_direction : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ (m : M) (ν : F), i m = u p ∧
    LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv IM 𝓘(ℝ, E) i m (v m)), (show E from mfderiv IM 𝓘(ℝ, E) i m ν)] ∧
    (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => Φ (s, p)) 0 (1 : ℝ)) =
      J (i m) (mfderiv IM 𝓘(ℝ, E) i m ν)

/-- **The linking number is `u_{Jν} · C`**: the number of intersections with the chain of every
curve that is obtained from `u` by a small shift along `Jν`, in a small neighbourhood `K` of the
boundary. -/
theorem exists_forall_linkingNumber_eq (h : C.IsTransverse u) (hJ : IsAlmostComplexStructure J)
    (hu : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ Φ, IsShift J i v u K Φ →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), C.linkingNumber hJ u = Manifold.intersectionNumber
        (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ)
        (fun p => Φ (s, p)) C.toFun := by
  obtain ⟨K, hK, hKc, hKu⟩ := h.exists_mem_nhdsSet hu
  exact ⟨K, hK, fun Φ hΦ => (h.eventually_intersectionNumber_eq hJ hu hΦ.contMDiff hΦ.apply_zero
    hΦ.exists_direction hKc hKu hΦ.apply_of_notMem).mono fun s hs => hs.symm⟩

end

/-- **Four-chains are the chains of radial branes.**  In general the chain of a brane may come back
to `L` in a curve `γ`, and the linking number has a second term, the intersection number of `∂u`
with a surface bounded by `γ`.  Here there is no `γ`, and both notions agree. -/
theorem exists_radialBrane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
    {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v)
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hJ : σ.IsTamed J)
    (hσ : ∀ x a b, σ.toFun x ![J x a, J x b] = σ.toFun x ![a, b])
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) :
    ∃ B : RadialBraneFamily (fun _ : Unit => σ) (𝓡 3) M, B.map () = i ∧ B.orientation = o ∧
      B.vectorField () = v ∧ B.IsCompatible () J ∧
      ∀ u : NodalMap E X, u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier) →
        (B.IsTransverse () u ↔ C.IsTransverse u.toFun) ∧ (C.IsTransverse u.toFun →
          (B.film.linkingNumber () u).degree =
            C.linkingNumber hJ.toIsAlmostComplexStructure u.toFun) :=
  ⟨C.brane hJ hσ hi, rfl, rfl, rfl, ⟨hJ, C.startsAlongRays⟩, fun _ hu =>
    ⟨C.isTransverse_brane_iff hJ hσ hi hu, C.degree_linkingNumber_brane hJ hσ hi hu⟩⟩

/-- At its boundary the disc and the flat chain span five dimensions. -/
theorem intersectionSign_disc_boundary {p : Canon.Models.CayleyDisc.Surface}
    (hp : p ∈ (𝓡∂ 2).boundary Canon.Models.CayleyDisc.Surface) (w : Flat.Chain) :
    Manifold.intersectionSign (BorderedRiemannSurface.orientation _) Flat.chainOrientation
      (almostComplexOrientation Flat.isAlmostComplexStructure) Disc.discMap chainMap p w =
      0 := by
  refine Manifold.intersectionSign_of_not_bijective fun h => ?_
  set z := Canon.Models.CayleyDisc.val p with hz
  have key : ∀ q, z.re * (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Disc.discMap
      chainMap p w q 0).im + z.im * (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
        Disc.discMap chainMap p w q 1).im = 0 := by
    rintro ⟨a, ν⟩
    have ha : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    have h1 : (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) Disc.discMap p a) =
        a 0 • Disc.stretch p • Complex.I • Flat.real (Disc.tangentVector z) +
          a 1 • Disc.stretch p • Flat.real (Disc.tangentVector z) := by
      rw [← Disc.mfderiv_discMap_into hp, ← Disc.mfderiv_discMap_along hp]
      exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) Disc.discMap p) ha).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))
    obtain ⟨e, h2⟩ := exists_mfderiv_chainMap w ν
    rw [Manifold.sumDeriv_apply, h1, h2, Flat.halfLinear_apply]
    simp [Flat.real_apply, Disc.tangentVector]
    ring
  obtain ⟨q, hq⟩ := h.2 ![z.re * Complex.I, z.im * Complex.I, 0]
  have h1 := key q
  rw [hq] at h1
  have h2 := Disc.sq_add_sq hp
  simp at h1
  nlinarith

/-- The disc `(z, i (1 - |z|²)²)`, corrected near its boundary so that it is holomorphic there, is
transverse.  Its boundary is the unit circle of the plane `x₃ = 0`. -/
theorem isTransverse_disc : flat.IsTransverse Disc.discMap where
  contMDiff := Disc.contMDiff_discMap
  exists_linearIndependent p hp := by
    refine ⟨_, (Disc.discMap_boundary hp).symm, (congrArg₂ (fun a b : Fin 3 → ℂ =>
      LinearIndependent ℝ ![a, b]) (Disc.mfderiv_discMap_along hp) (mfderiv_real _ Flat.field)).mpr
        (LinearIndependent.pair_iff.2 fun a b h => ?_)⟩
    have h1 (k : Fin 3) := congrArg Complex.re (congrFun h k)
    have h2 : b = 0 := by simpa [Flat.real_apply, Disc.tangentVector, Flat.field] using h1 2
    refine ⟨?_, h2⟩
    have h3 := Disc.sq_add_sq hp
    have h4 := h1 0
    have h5 := h1 1
    simp [Flat.real_apply, Disc.tangentVector, h2, (Disc.stretch_pos p).ne'] at h4 h5
    by_contra ha
    simp [h4.resolve_left ha, h5.resolve_left ha] at h3
  notMem_range _ hp := Disc.discMap_notMem hp
  surjective_sumDeriv p hp w hw := by
    obtain ⟨rfl, rfl⟩ := Disc.eq_middle hp hw
    exact Disc.crossing_bijective.2

/-- This disc has the linking number `-1`. -/
theorem linkingNumber_disc :
    flat.linkingNumber Flat.isAlmostComplexStructure Disc.discMap = -1 := by
  have ho : almostComplexOrientation Flat.isAlmostComplexStructure = Flat.ambient := by
    have key : ∀ o o' : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ), o.toFun = o'.toFun →
        o = o' := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl
      rfl
    exact key _ _ (funext almostComplexOrientation_flat)
  show Manifold.intersectionNumber Disc.orientation Flat.chainOrientation
    (almostComplexOrientation Flat.isAlmostComplexStructure) Disc.discMap chainMap = -1
  refine (finsum_eq_single _ (Disc.middle, Sum.inl Disc.chainPoint) fun q hq => ?_).trans
    (ho ▸ Disc.sign_crossing)
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1 with h | h
  · exact Manifold.intersectionSign_of_ne fun h' =>
      hq (Prod.ext (Disc.eq_middle h h').1 (Disc.eq_middle h h').2)
  · exact intersectionSign_disc_boundary h q.2

/-- **The surface lies on the left of its boundary**: a curve in the boundary has positive speed
exactly when its velocity, followed by a vector into the surface, is a positive frame. -/
theorem boundarySpeed_pos_iff {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {γ : ℝ → S} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (γ t)))
    (h0 : b 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ))
    (h1 : Manifold.IsOutwardPointing (𝓡∂ 2) (γ t) (-b 1)) :
    0 < BorderedRiemannSurface.boundarySpeed γ univ t ↔
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (BorderedRiemannSurface.orientation S).toFun (γ t) := by
  have key : ∀ (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ),
      b 0 = c • EuclideanSpace.single 1 1 → (-b 1) 0 < 0 → (0 < c ↔
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          planeBasis.orientation) := fun b c h0 h1 => by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, planeBasis, Basis.det_reindex, Basis.det_apply,
      Matrix.det_fin_two]
    simpa [Basis.toMatrix_apply, h0] using (mul_pos_iff_of_pos_left (neg_neg_iff_pos.1 h1)).symm
  obtain ⟨hb, h2⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h1
  exact key b _ (h0.trans (mfderiv_eq_boundarySpeed_smul hγ hb)) h2

/-- The direction of a curve along the boundary is the same in all charts. -/
theorem boundarySpeed_pos_iff_chartAt {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {γ : ℝ → S} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (hb : γ t ∈ (𝓡∂ 2).boundary S) {x : S}
    (hx : γ t ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    0 < BorderedRiemannSurface.boundarySpeed γ univ t ↔
      0 < deriv (fun s => (chartAt (EuclideanHalfSpace 2) x (γ s)).val 1) t := by
  have hx' := mem_chart_source (EuclideanHalfSpace 2) (γ t)
  set D := tangentCoordChange (𝓡∂ 2) (γ t) x (γ t) with hD
  have h0 := Manifold.det_plane_eq_mul_of_apply_single_one_zero D
    (Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero hx' hx hb (by simp))
  have h1 := det_tangentCoordChange_pos hx' hx
  rw [← hD, h0] at h1
  have h2 : 0 < D (EuclideanSpace.single 1 1) 1 := pos_of_mul_pos_right h1
    (Manifold.BoundaryChartChange.tangentCoordChange_single_zero_pos hx' hx hb).le
  have h3 : HasDerivAt (extChartAt (𝓡∂ 2) x ∘ γ)
      (D (BorderedRiemannSurface.boundarySpeed γ univ t • EuclideanSpace.single 1 1)) t := by
    have h := ((contMDiffAt_extChartAt' (n := ∞) hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      t hγ.hasMFDerivAt
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hx, ← hD] at h
    have h' : HasFDerivAt (extChartAt (𝓡∂ 2) x ∘ γ) (D.comp
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h
    exact h'.hasDerivAt.congr_deriv (congrArg D (mfderiv_eq_boundarySpeed_smul hγ hb))
  have h4 : deriv (fun s => (chartAt (EuclideanHalfSpace 2) x (γ s)).val 1) t =
      BorderedRiemannSurface.boundarySpeed γ univ t * D (EuclideanSpace.single 1 1) 1 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h3).deriv
    rw [map_smul, map_smul] at h
    exact h
  rw [h4, mul_pos_iff_of_pos_right h2]

/-- The unit circle of the plane `x₃ = 0`, run counterclockwise, framed by `∂/∂x₃`. -/
def circle : Homfly.ClosedLink univ :=
  ⟨⟨0, 1, Fin.elim0, fun _ =>
    (fun t => !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0], fun _ => !₂[0, 0, 1])⟩,
    Homfly.PlaneCircle.isSurfaceTangle_circle⟩

/-- It is the boundary of every map of the closed unit disc that is the identity on its boundary. -/
theorem isBoundaryLink_circle {u : Canon.Models.CayleyDisc.Surface → Fin 3 → ℂ}
    (hu : ∀ p ∈ (𝓡∂ 2).boundary Canon.Models.CayleyDisc.Surface, u p =
      ![((Canon.Models.CayleyDisc.val p).re : ℂ), (Canon.Models.CayleyDisc.val p).im, 0]) :
    IsBoundaryLink (fun m : thickening univ => Flat.real m) (fun _ => Flat.field) u circle := by
  refine ⟨fun _ => discLoop, fun _ => ⟨contMDiff_discLoop, periodic_discLoop⟩,
    fun _ t => ⟨discLoop_mem_boundary t, boundarySpeed_discLoop_pos t⟩, fun p hp => ?_,
    fun _ t => ⟨⟨Knot.unknotCurve (2 * Real.pi * t), by simp [thickening, Homfly.thickening]⟩, ?_,
      rfl, ?_⟩⟩
  · obtain ⟨t, ht, hu⟩ := existsUnique_discLoop hp
    exact ⟨((0 : Fin 1), t), ht,
      fun q hq => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (hu _ hq)⟩
  · rw [hu _ (discLoop_mem_boundary t), val_discLoop, rim_eq]
    funext k
    fin_cases k <;> simp [Flat.real_apply, Knot.unknotCurve]
  · show (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = Flat.field
    ext k
    fin_cases k <;> simp [Flat.field]

/-- The boundary of the disc above is this circle. -/
theorem isBoundaryLink_disc :
    IsBoundaryLink (fun m : thickening univ => Flat.real m) (fun _ => Flat.field) Disc.discMap
      circle :=
  isBoundaryLink_circle fun _ hp => (Disc.discMap_boundary hp).trans (funext fun k => by
    fin_cases k <;> simp [Flat.real_apply])

/-- A disc has a boundary: the empty link is not its boundary link. -/
theorem not_isBoundaryLink_empty :
    ¬ IsBoundaryLink (fun m : thickening univ => Flat.real m) (fun _ => Flat.field) Disc.discMap
      (Homfly.ClosedLink.empty univ) := by
  rintro ⟨γ, -, -, h, -⟩
  obtain ⟨⟨j, -⟩, -⟩ := (h _ (discLoop_mem_boundary 0)).exists
  exact j.elim0

/-- The boundary of the disc is the circle with this direction only: all links that are its boundary
have the class of the circle in the skein. -/
theorem mk_eq_circle {D : Homfly.ClosedLink univ}
    (hD : IsBoundaryLink (fun m : thickening univ => Flat.real m) (fun _ => Flat.field)
      Disc.discMap D)
    {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    Homfly.ClosedSkein.mk x v z D = Homfly.ClosedSkein.mk x v z circle := by
  refine hD.mk_eq (fun m => (hasMFDerivAt_space m).mdifferentiableAt)
    (fun _ _ h => Subtype.ext (Flat.real_injective h)) (fun m => ?_)
    (Disc.contMDiff_discMap.mdifferentiable (by norm_num)) isBoundaryLink_disc x v z
  rw [(hasMFDerivAt_space m).mfderiv]
  exact Flat.real_injective

/-- All links that are the boundary of one surface have the same class in the skein: the choice of
the parameters and of the order of the curves does not matter. -/
theorem isBoundaryLink_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {A : Set ℂ}
    {i : thickening A → X}
    {v : ∀ m : thickening A, TangentSpace (𝓡 3) m} {u : S → X} {D D' : Homfly.ClosedLink A}
    (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i) (hi1 : Function.Injective i)
    (hi2 : ∀ m, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m))
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) (h : IsBoundaryLink i v u D)
    (h' : IsBoundaryLink i v u D') {R : Type*} [CommRing R] (x y : Rˣ) (z : R) :
    Homfly.ClosedSkein.mk x y z D = Homfly.ClosedSkein.mk x y z D' :=
  h.mk_eq hi hi1 hi2 hu h' x y z

/-- **The direction of a boundary link depends on no chart**: a link is the boundary of a surface
exactly if it is given by curves along the boundary whose velocity, followed by some vector into the
surface, is a positive frame for the complex orientation. -/
theorem isBoundaryLink_iff_orientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {A : Set ℂ}
    {i : thickening A → X} {v : ∀ m : thickening A, TangentSpace (𝓡 3) m} {u : S → X}
    {D : Homfly.ClosedLink A} : IsBoundaryLink i v u D ↔ ∃ γ : Fin D.1.2.1 → ℝ → S,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) ∧ Function.Periodic (γ j) 1) ∧
      (∀ j t, γ j t ∈ (𝓡∂ 2).boundary S ∧ ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (γ j t)),
        b 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) t (1 : ℝ) ∧
        Manifold.IsOutwardPointing (𝓡∂ 2) (γ j t) (-b 1) ∧
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (BorderedRiemannSurface.orientation S).toFun (γ j t)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃! q : Fin D.1.2.1 × ℝ, q.2 ∈ Ico 0 1 ∧ γ q.1 q.2 = p) ∧
      ∀ j t, ∃ m : thickening A, i m = u (γ j t) ∧ (D.1.2.2.2 j).1 t = m ∧
        (D.1.2.2.2 j).2 t = v m := by
  refine exists_congr fun γ => and_congr_right fun hγ => and_congr_left' <|
    forall₂_congr fun j t => and_congr_right fun hb => ?_
  have hd := (hγ j).1.mdifferentiable (by norm_num) t
  refine ⟨fun h => ?_, fun ⟨b, h0, h1, h2⟩ => (boundarySpeed_pos_iff hd b h0 h1).2 h2⟩
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (.swap 0 1)).unitsSMul
      ![.mk0 _ h.ne', 1]
  have h0 : b 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) t (1 : ℝ) :=
    (by simp [b, Basis.unitsSMul_apply, Units.smul_def] :
      b 0 = BorderedRiemannSurface.boundarySpeed (γ j) univ t • EuclideanSpace.single 1 1).trans
      (mfderiv_eq_boundarySpeed_smul hd hb).symm
  have h1 : Manifold.IsOutwardPointing (𝓡∂ 2) (γ j t) (-b 1) :=
    (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨hb, (by simp [b, Basis.unitsSMul_apply] : (-b 1) 0 < 0)⟩
  exact ⟨b, h0, h1, (boundarySpeed_pos_iff hd b h0 h1).1 h⟩

/-- The closed curves of a link meet only at parameters that differ by a period. -/
theorem exists_int_of_apply_eq {A : Set ℂ} (D : Homfly.ClosedLink A) {j j' : Fin D.1.2.1} {t t' : ℝ}
    (h : (D.1.2.2.2 j).1 t = (D.1.2.2.2 j').1 t') : j = j' ∧ ∃ m : ℤ, t = t' + m := by
  have hf j t : (D.1.2.2.2 j).1 (Int.fract t) = (D.1.2.2.2 j).1 t := by
    simpa using (D.2.2.1 j).2.2.1.sub_int_mul_eq ⌊t⌋ (x := t)
  obtain ⟨hj, ht⟩ := D.2.2.2.2.1 j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
    ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ ((hf j t).trans (h.trans (hf j' t').symm))
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 ht
  exact ⟨hj, m, by rw [← hm]; ring⟩

/-- The link with all its curves run backwards. -/
def reverse {A : Set ℂ} (D : Homfly.ClosedLink A) : Homfly.ClosedLink A :=
  ⟨⟨D.1.1, D.1.2.1, D.1.2.2.1, fun j => (fun t => (D.1.2.2.2 j).1 (-t), fun t =>
    (D.1.2.2.2 j).2 (-t))⟩, by
    obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := D.2
    refine ⟨h1, fun j => ⟨(h2 j).1.comp contDiff_neg, (h2 j).2.1.comp contDiff_neg, fun t => ?_,
      fun t => ?_, fun t => ?_⟩, h3, fun j j' t ht t' ht' h => ?_, fun i j t ht t' => h5 i j t ht _,
      h6, fun j t => h7 j _, h8⟩
    · show (D.1.2.2.2 j).1 _ = _
      rw [neg_add, ← sub_eq_add_neg, (h2 j).2.2.1.sub_eq]
    · show (D.1.2.2.2 j).2 _ = _
      rw [neg_add, ← sub_eq_add_neg, (h2 j).2.2.2.1.sub_eq]
    · show deriv (fun t => (D.1.2.2.2 j).1 (-t)) t ≠ 0 ∧ ∀ a : ℝ, (D.1.2.2.2 j).2 (-t) ≠
        a • deriv (fun t => (D.1.2.2.2 j).1 (-t)) t
      rw [deriv_comp_neg]
      refine ⟨neg_ne_zero.2 ((h2 j).2.2.2.2 (-t)).1, fun a => ?_⟩
      rw [smul_neg, ← neg_smul]
      exact ((h2 j).2.2.2.2 (-t)).2 _
    · obtain ⟨hj, m, hm⟩ := exists_int_of_apply_eq D h
      refine ⟨hj, ?_⟩
      have h0 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
        by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
      obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h0)
      simpa using hm⟩

/-- **The direction matters**: the boundary link of a surface, run backwards, is not its boundary
link. -/
theorem not_isBoundaryLink_reverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {A : Set ℂ}
    {i : thickening A → X} {v : ∀ m : thickening A, TangentSpace (𝓡 3) m} {u : S → X}
    {D : Homfly.ClosedLink A} (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i) (hi1 : Function.Injective i)
    (hi2 : ∀ m, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m))
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) (h : IsBoundaryLink i v u D) (j : Fin D.1.2.1) :
    ¬ IsBoundaryLink i v u (reverse D) := by
  intro h'
  have hp : (_ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∈
      D.1.points := Or.inr (mem_iUnion.2 ⟨j, 0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [h.points_eq hi hi1 hi2 hu, ← h'.points_eq hi hi1 hi2 hu] at hp
  obtain hp | hp := hp
  · obtain ⟨k, -⟩ := mem_iUnion.1 hp
    obtain ⟨-, -, -, -, -, -, -, h0, -⟩ := D.2
    exact (range_eq_empty_iff.1 (h0.trans (image_empty _))).elim k
  · obtain ⟨j', t, -, a, e, b, ha, -, hq⟩ := mem_iUnion.1 hp
    have h1 : (D.1.2.2.2 j).1 0 = (D.1.2.2.2 j').1 (-t) := congrArg Prod.fst hq
    have h2 : (1 : ℝ) • deriv (D.1.2.2.2 j).1 0 = a • deriv (fun t => (D.1.2.2.2 j').1 (-t)) t :=
      congrArg (fun q => q.2.1) hq
    obtain ⟨rfl, m, hm⟩ := exists_int_of_apply_eq D h1
    have h3 : deriv (D.1.2.2.2 j).1 0 = deriv (D.1.2.2.2 j).1 (-t) := by
      rw [hm, ← deriv_comp_add_const]
      congr 1
      funext s
      simpa using (D.2.2.1 j).2.2.1.int_mul m s
    rw [deriv_comp_neg, ← h3, smul_neg, eq_neg_iff_add_eq_zero, ← add_smul] at h2
    exact ((D.2.2.1 j).2.2.2.2 0).1 ((smul_eq_zero.1 h2).resolve_left (by positivity))

end SkeinCount.FourChainSanity

end
