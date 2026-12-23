import Canon.AlgebraicTopology.KTheory.Twisted.DonovanKaroubi
import Canon.Lemmas.TangleGeneral.FrameMetric
import Canon.Topology.VectorBundle.Classical.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Real vector bundles as families of projections

A real vector bundle over a compact Hausdorff space has a Gauss map, a continuous map to a space
`ℝ^ι` that is linear and injective on the fibres. The images of the fibres are the ranges of a
continuous family of orthogonal projections.

## Main results

* `ComplementaryLemmas.GaussMap.exists_gaussMap`: a bundle over a compact Hausdorff space has a Gauss map.
* `ComplementaryLemmas.GaussMap.exists_embeddedBundle`: a bundle with a Gauss map is isomorphic to a family
  of subspaces of `ℝ^ι` that is given by a continuous family of orthogonal projections.
-/

open Bundle Matrix Module Set Topology TangleGeneral

noncomputable section

namespace ComplementaryLemmas.GaussMap

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A real vector bundle over a compact Hausdorff space has a continuous map to some `ℝ^ι` that is
linear and injective on the fibres. -/
theorem exists_gaussMap [CompactSpace X] [T2Space X] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : X → Type*) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ∀ x, E x →ₗ[ℝ] ι → ℝ), (∀ x, Function.Injective (φ x)) ∧
      Continuous fun v : TotalSpace F E => φ v.proj v.snd := by
  let t := trivializationAt F E
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (t x).baseSet)
    (fun x => (t x).open_baseSet) fun x _ => mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt F E x⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : s => (t a).baseSet) (fun a => (t a).open_baseSet)
    (fun x hx => by simpa [mem_iUnion] using hs hx)
  let b := (finBasis ℝ F).equivFun
  refine ⟨s × Fin (finrank ℝ F), inferInstance, fun x => LinearMap.pi fun p =>
    ρ p.1 x • (LinearMap.proj p.2 ∘ₗ b.toLinearMap ∘ₗ
      ((t p.1).continuousLinearMapAt ℝ x).toLinearMap), fun x v w hvw => ?_,
    continuous_pi fun p => ?_⟩
  · obtain ⟨a, ha⟩ := ρ.exists_pos (mem_univ x)
    have hxa : x ∈ (t a).baseSet := hρ a (subset_tsupport _ ha.ne')
    have h : (t a).continuousLinearMapAt ℝ x v = (t a).continuousLinearMapAt ℝ x w :=
      b.injective (funext fun j => mul_left_cancel₀ ha.ne' (congrFun hvw (a, j)))
    rw [← (t a).symmL_continuousLinearMapAt (R := ℝ) hxa v, h,
      (t a).symmL_continuousLinearMapAt hxa]
  · have hb : Continuous fun w : F => b w p.2 :=
      (continuous_apply p.2).comp b.toLinearMap.continuous_of_finiteDimensional
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v.proj ∈ tsupport (ρ p.1)
    · have hv' : v ∈ (t p.1).source := (t p.1).mem_source.2 (hρ p.1 hv)
      have h : ContinuousAt (fun v : TotalSpace F E => ρ p.1 v.proj * b (t p.1 v).2 p.2) v :=
        ((ρ p.1).continuous.comp (FiberBundle.continuous_proj F E)).continuousAt.mul
          (hb.continuousAt.comp (continuous_snd.continuousAt.comp ((t p.1).continuousAt hv')))
      refine h.congr (Filter.mem_of_superset ((t p.1).open_source.mem_nhds hv') fun w hw => ?_)
      change _ = ρ p.1 w.proj * b ((t p.1).continuousLinearMapAt ℝ w.proj w.snd) p.2
      rw [(t p.1).continuousLinearMapAt_apply_of_mem ℝ ((t p.1).mem_source.1 hw)]
    · have ho : IsOpen (TotalSpace.proj ⁻¹' (tsupport (ρ p.1))ᶜ : Set (TotalSpace F E)) :=
        (isClosed_tsupport _).isOpen_compl.preimage (FiberBundle.continuous_proj F E)
      refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.mem_of_superset (ho.mem_nhds hv) fun w hw => ?_)
      change (0 : ℝ) = ρ p.1 w.proj * _
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-- The orthogonal projection onto the span of the columns of a matrix with independent columns. -/
def columnProjection {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    Matrix ι ι ℝ :=
  A * frameLeftInverse A

section Columns

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℝ}

theorem columnProjection_transpose : (columnProjection A)ᵀ = columnProjection A := by
  simp only [columnProjection, frameLeftInverse, transpose_mul, transpose_nonsing_inv,
    transpose_transpose, Matrix.mul_assoc]

theorem columnProjection_mul_self (hA : Function.Injective A.mulVec) :
    IsIdempotentElem (columnProjection A) := by
  rw [IsIdempotentElem, columnProjection, Matrix.mul_assoc, ← Matrix.mul_assoc _ A,
    frameLeftInverse_mul hA, Matrix.one_mul]

theorem range_columnProjection (hA : Function.Injective A.mulVec) :
    LinearMap.range (columnProjection A).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨frameLeftInverse A *ᵥ v, by simp [columnProjection, mulVec_mulVec]⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨A *ᵥ c, by
      simp [columnProjection, frameLeftInverse_mulVec hA]⟩

/-- The projection varies continuously with independent columns. -/
theorem continuousOn_columnProjection :
    ContinuousOn (columnProjection : Matrix ι κ ℝ → Matrix ι ι ℝ)
      {A | Function.Injective A.mulVec} := by
  have h : Continuous fun q : Matrix ι κ ℝ × Matrix κ ι ℝ => q.1 * q.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact h.comp_continuousOn (continuousOn_id.prodMk continuousOn_frameLeftInverse)

/-- An orthogonal projection is determined by its range. -/
theorem eq_of_range_eq {P Q : Matrix ι ι ℝ} (hP : Pᵀ = P ∧ IsIdempotentElem P)
    (hQ : Qᵀ = Q ∧ IsIdempotentElem Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q := by
  classical
  have key : ∀ {P Q : Matrix ι ι ℝ}, IsIdempotentElem P →
      LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin → P * Q = Q := by
    intro P Q hP h
    refine toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ : Q *ᵥ v ∈ LinearMap.range P.mulVecLin := h ▸ ⟨v, rfl⟩
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← hu, mulVecLin_apply, mulVec_mulVec, hP.eq]
  have h1 := key hP.2 h
  have h2 := congrArg transpose (key hQ.2 h.symm)
  rw [transpose_mul, hP.1, hQ.1] at h2
  exact h2.symm.trans h1

end Columns

section Frames

variable (F) {ι : Type} {φ : ∀ x, E x →ₗ[ℝ] ι → ℝ}

/-- The matrix of a linear map on the fibre at `x`, in the frame that the trivialisation at `y`
gives there. -/
def frameMatrix (φ : ∀ x, E x →ₗ[ℝ] ι → ℝ) (y x : X) : Matrix ι (Fin (finrank ℝ F)) ℝ :=
  LinearMap.toMatrix' (φ x ∘ₗ ((trivializationAt F E y).symmL ℝ x).toLinearMap ∘ₗ
    (finBasis ℝ F).equivFun.symm.toLinearMap)

theorem frameMatrix_mulVec (y x : X) (c : Fin (finrank ℝ F) → ℝ) : frameMatrix F φ y x *ᵥ c =
    φ x ((trivializationAt F E y).symmL ℝ x ((finBasis ℝ F).equivFun.symm c)) := by
  rw [← toLin'_apply, frameMatrix, toLin'_toMatrix']
  rfl

theorem frameMatrix_injective (hφ : ∀ x, Function.Injective (φ x)) {y x : X}
    (hx : x ∈ (trivializationAt F E y).baseSet) :
    Function.Injective (frameMatrix F φ y x).mulVec := fun c d h => by
  rw [frameMatrix_mulVec, frameMatrix_mulVec] at h
  have h' := congrArg ((trivializationAt F E y).continuousLinearMapAt ℝ x) (hφ x h)
  rw [Trivialization.continuousLinearMapAt_symmL _ hx,
    Trivialization.continuousLinearMapAt_symmL _ hx] at h'
  exact (finBasis ℝ F).equivFun.symm.injective h'

theorem range_frameMatrix {y x : X} (hx : x ∈ (trivializationAt F E y).baseSet) :
    LinearMap.range (frameMatrix F φ y x).mulVecLin = LinearMap.range (φ x) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, (frameMatrix_mulVec F y x c).symm⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨(finBasis ℝ F).equivFun ((trivializationAt F E y).continuousLinearMapAt ℝ x v), by
      rw [mulVecLin_apply, frameMatrix_mulVec, LinearEquiv.symm_apply_apply,
        Trivialization.symmL_continuousLinearMapAt _ hx]⟩

theorem continuousOn_frameMatrix (hc : Continuous fun v : TotalSpace F E => φ v.proj v.snd)
    (y : X) : ContinuousOn (frameMatrix F φ y) (trivializationAt F E y).baseSet := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have h : ContinuousOn (fun x => (⟨x, (trivializationAt F E y).symm x
      ((finBasis ℝ F).equivFun.symm (Pi.single j 1))⟩ : TotalSpace F E))
      (trivializationAt F E y).baseSet :=
    (trivializationAt F E y).continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, trivial⟩
  refine ((continuous_apply i).comp_continuousOn (hc.comp_continuousOn h)).congr fun x hx => ?_
  simp only [frameMatrix, LinearMap.toMatrix'_apply]
  exact congrFun (congrArg (φ x) (Trivialization.symmL_apply _ hx _)) i

variable [Fintype ι]

theorem columnProjection_frameMatrix (hφ : ∀ x, Function.Injective (φ x)) {y x : X}
    (hx : x ∈ (trivializationAt F E y).baseSet) :
    columnProjection (frameMatrix F φ x x) = columnProjection (frameMatrix F φ y x) := by
  have hx' := mem_baseSet_trivializationAt F E x
  refine eq_of_range_eq
    ⟨columnProjection_transpose, columnProjection_mul_self (frameMatrix_injective F hφ hx')⟩
    ⟨columnProjection_transpose, columnProjection_mul_self (frameMatrix_injective F hφ hx)⟩ ?_
  rw [range_columnProjection (frameMatrix_injective F hφ hx'),
    range_columnProjection (frameMatrix_injective F hφ hx), range_frameMatrix F hx',
    range_frameMatrix F hx]

/-- The images of the fibres under a Gauss map, as an embedded bundle. -/
def toEmbeddedBundle (hφ : ∀ x, Function.Injective (φ x))
    (hc : Continuous fun v : TotalSpace F E => φ v.proj v.snd) : EmbeddedBundle X ι where
  proj := ⟨fun x => columnProjection (frameMatrix F φ x x),
      continuous_iff_continuousAt.2 fun y => by
    have hy := (trivializationAt F E y).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E y)
    have h : ContinuousOn (fun x => columnProjection (frameMatrix F φ y x))
        (trivializationAt F E y).baseSet :=
      continuousOn_columnProjection.comp (continuousOn_frameMatrix F hc y)
        fun x hx => frameMatrix_injective F hφ hx
    exact (h.continuousAt hy).congr
      (Filter.mem_of_superset hy fun x hx => (columnProjection_frameMatrix F hφ hx).symm)⟩
  isProj x := ⟨columnProjection_transpose (A := frameMatrix F φ x x), columnProjection_mul_self
    (frameMatrix_injective F hφ (mem_baseSet_trivializationAt F E x))⟩

theorem range_toEmbeddedBundle (hφ : ∀ x, Function.Injective (φ x))
    (hc : Continuous fun v : TotalSpace F E => φ v.proj v.snd) (x : X) :
    LinearMap.range ((toEmbeddedBundle F hφ hc).proj x).mulVecLin = LinearMap.range (φ x) :=
  (range_columnProjection (frameMatrix_injective F hφ (mem_baseSet_trivializationAt F E x))).trans
    (range_frameMatrix F (mem_baseSet_trivializationAt F E x))

/-- The inverse of a Gauss map near a point, extended to all vectors of `ℝ^ι`. -/
def localInverse (φ : ∀ x, E x →ₗ[ℝ] ι → ℝ) (y : X) (q : X × (ι → ℝ)) : TotalSpace F E :=
  ⟨q.1, (trivializationAt F E y).symm q.1
    ((finBasis ℝ F).equivFun.symm (frameLeftInverse (frameMatrix F φ y q.1) *ᵥ q.2))⟩

theorem continuousOn_localInverse (hφ : ∀ x, Function.Injective (φ x))
    (hc : Continuous fun v : TotalSpace F E => φ v.proj v.snd) (y : X) :
    ContinuousOn (localInverse F φ y) ((trivializationAt F E y).baseSet ×ˢ univ) := by
  have hL : ContinuousOn (fun q : X × (ι → ℝ) => frameLeftInverse (frameMatrix F φ y q.1))
      ((trivializationAt F E y).baseSet ×ˢ univ) :=
    (continuousOn_frameLeftInverse.comp (continuousOn_frameMatrix F hc y)
      fun x hx => frameMatrix_injective F hφ hx).comp continuousOn_fst fun q hq => hq.1
  have hm : Continuous fun q : Matrix (Fin (finrank ℝ F)) ι ℝ × (ι → ℝ) =>
      (finBasis ℝ F).equivFun.symm (q.1 *ᵥ q.2) :=
    (finBasis ℝ F).equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_fst.matrix_mulVec continuous_snd)
  have hb := hm.comp_continuousOn (hL.prodMk continuousOn_snd)
  exact (trivializationAt F E y).continuousOn_symm.comp (continuousOn_fst.prodMk hb)
    fun q hq => ⟨hq.1, trivial⟩

theorem localInverse_apply (hφ : ∀ x, Function.Injective (φ x)) {y x : X}
    (hx : x ∈ (trivializationAt F E y).baseSet) (v : E x) :
    localInverse F φ y (x, φ x v) = ⟨x, v⟩ := by
  obtain ⟨c, rfl⟩ : ∃ c, (trivializationAt F E y).symmL ℝ x ((finBasis ℝ F).equivFun.symm c) = v :=
    ⟨(finBasis ℝ F).equivFun ((trivializationAt F E y).continuousLinearMapAt ℝ x v), by
      rw [LinearEquiv.symm_apply_apply, Trivialization.symmL_continuousLinearMapAt _ hx]⟩
  rw [localInverse, ← frameMatrix_mulVec, frameLeftInverse_mulVec (frameMatrix_injective F hφ hx),
    Trivialization.symmL_apply _ hx]

end Frames

/-- The total space of a family of subspaces of `ℝ^ι` has the topology of a subspace of
`X × ℝ^ι`. -/
theorem isInducing_subbundle {X ι : Type} [TopologicalSpace X]
    (S : ∀ x, Submodule ℝ (Trivial X (ι → ℝ) x)) :
    IsInducing fun w : TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S) =>
      (w.proj, (w.snd : S w.proj).1) := by
  have h : IsInducing (VectorSubbundle.inclusion (F := ι → ℝ) (F₀ := ι → ℝ) (S := S)) := ⟨rfl⟩
  exact (Trivial.isInducing_toProd X (ι → ℝ)).comp h

/-- A Gauss map is an isomorphism onto the bundle of the images of the fibres. -/
theorem nonempty_vectorBundleIso {ι : Type} [Fintype ι] {φ : ∀ x, E x →ₗ[ℝ] ι → ℝ}
    (hφ : ∀ x, Function.Injective (φ x)) (hc : Continuous fun v : TotalSpace F E => φ v.proj v.snd)
    {S : ∀ x, Submodule ℝ (Trivial X (ι → ℝ) x)} (hS : ∀ x, LinearMap.range (φ x) = S x) :
    Nonempty (VectorBundleIso ℝ F E (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S)) := by
  have hin := (isInducing_subbundle S).continuous
  let e (x : X) : E x ≃ₗ[ℝ] VectorSubbundle.Fiber (ι → ℝ) S x :=
    (LinearEquiv.ofInjective (φ x) (hφ x)).trans (LinearEquiv.ofEq _ _ (hS x))
  have he (x : X) (w : VectorSubbundle.Fiber (ι → ℝ) S x) : φ x ((e x).symm w) = (w : S x).1 :=
    congrArg Subtype.val ((e x).apply_symm_apply w)
  have h1 : Continuous fun v : TotalSpace F E => TotalSpace.mk' (ι → ℝ) v.proj (e v.proj v.snd) :=
    (isInducing_subbundle S).continuous_iff.2 ((FiberBundle.continuous_proj F E).prodMk hc)
  have h2 : Continuous fun w : TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S) =>
      TotalSpace.mk' F w.proj ((e w.proj).symm w.snd) := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    let U := {w : TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S) |
      w.proj ∈ (trivializationAt F E w₀.proj).baseSet}
    have hU : U ∈ 𝓝 w₀ := ((trivializationAt F E w₀.proj).open_baseSet.preimage
      (continuous_fst.comp hin)).mem_nhds (mem_baseSet_trivializationAt F E w₀.proj)
    have h : ContinuousOn (fun w : TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S) =>
        localInverse F φ w₀.proj (w.proj, (w.snd : S w.proj).1)) U :=
      (continuousOn_localInverse F hφ hc w₀.proj).comp hin.continuousOn fun w hw => ⟨hw, trivial⟩
    refine (h.continuousAt hU).congr (Filter.mem_of_superset hU fun w hw => ?_)
    exact (congrArg (fun u => localInverse F φ w₀.proj (w.proj, u)) (he _ w.snd)).symm.trans
      (localInverse_apply F hφ hw _)
  exact ⟨⟨e, h1, h2⟩⟩

variable (F E) in
/-- A real vector bundle over a compact Hausdorff space is isomorphic to an embedded bundle. -/
theorem exists_embeddedBundle [CompactSpace X] [T2Space X] :
    ∃ (ι : Type) (_ : Fintype ι) (V : EmbeddedBundle X ι),
      Nonempty (VectorBundleIso ℝ F E (ι → ℝ) (VectorSubbundle.Fiber (E := Trivial X (ι → ℝ))
        (ι → ℝ) fun x => LinearMap.range (V.proj x).mulVecLin)) := by
  obtain ⟨ι, _, φ, hφ, hc⟩ := exists_gaussMap F E
  exact ⟨ι, inferInstance, toEmbeddedBundle F hφ hc, nonempty_vectorBundleIso hφ hc
    fun x => (range_toEmbeddedBundle F hφ hc x).symm⟩

/-- Embedded bundles that are isomorphic to the same family of vector spaces are isomorphic. -/
theorem isomorphic_of_vectorBundleIso {F : Type*} {E : X → Type*} [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {ι κ : Type} [Fintype ι] [Fintype κ]
    {V : EmbeddedBundle X ι} {W : EmbeddedBundle X κ}
    (e : VectorBundleIso ℝ F E (ι → ℝ) (VectorSubbundle.Fiber (E := Trivial X (ι → ℝ))
      (ι → ℝ) fun x => LinearMap.range (V.proj x).mulVecLin))
    (f : VectorBundleIso ℝ F E (κ → ℝ) (VectorSubbundle.Fiber (E := Trivial X (κ → ℝ))
      (κ → ℝ) fun x => LinearMap.range (W.proj x).mulVecLin)) : V.Isomorphic W := by
  classical
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {V : EmbeddedBundle X ι}
      {W : EmbeddedBundle X κ} (e : VectorBundleIso ℝ F E (ι → ℝ) (VectorSubbundle.Fiber
        (E := Trivial X (ι → ℝ)) (ι → ℝ) fun x => LinearMap.range (V.proj x).mulVecLin))
      (f : VectorBundleIso ℝ F E (κ → ℝ) (VectorSubbundle.Fiber (E := Trivial X (κ → ℝ))
        (κ → ℝ) fun x => LinearMap.range (W.proj x).mulVecLin)),
      ∃ A : C(X, Matrix κ ι ℝ), ∀ x v, A x *ᵥ v =
        (f.fiberEquiv x ((e.fiberEquiv x).symm ⟨V.proj x *ᵥ v, v, rfl⟩) :
          LinearMap.range (W.proj x).mulVecLin).1 := by
    intro ι κ _ _ V W e f
    let a (x : X) : (ι → ℝ) →ₗ[ℝ] κ → ℝ := (LinearMap.range (W.proj x).mulVecLin).subtype ∘ₗ
      (f.fiberEquiv x).toLinearMap ∘ₗ (e.fiberEquiv x).symm.toLinearMap ∘ₗ
        (V.proj x).mulVecLin.rangeRestrict
    refine ⟨⟨fun x => LinearMap.toMatrix' (a x), continuous_pi fun i => continuous_pi fun j => ?_⟩,
      fun x v => by
        change LinearMap.toMatrix' (a x) *ᵥ v = _
        rw [← toLin'_apply, toLin'_toMatrix']
        rfl⟩
    have h1 : Continuous fun x => (⟨x, ⟨V.proj x *ᵥ Pi.single j 1, _, rfl⟩⟩ :
        TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (E := Trivial X (ι → ℝ)) (ι → ℝ) fun x =>
          LinearMap.range (V.proj x).mulVecLin)) :=
      (isInducing_subbundle _).continuous_iff.2
        (continuous_id.prodMk (V.proj.continuous.matrix_mulVec continuous_const))
    have h2 := continuous_snd.comp ((isInducing_subbundle _).continuous.comp
      (f.continuous_toFun.comp (e.continuous_invFun.comp h1)))
    exact ((continuous_apply i).comp h2).congr fun x => (LinearMap.toMatrix'_apply (a x) i j).symm
  have hfix : ∀ {ι : Type} [Fintype ι] (V : EmbeddedBundle X ι) (x : X) (v : ι → ℝ),
      V.proj x *ᵥ (V.proj x *ᵥ v) = V.proj x *ᵥ v := fun V x v => by
    rw [mulVec_mulVec, (V.isProj x).2.eq]
  have hleft : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {V : EmbeddedBundle X ι}
      {W : EmbeddedBundle X κ} (e : VectorBundleIso ℝ F E (ι → ℝ) (VectorSubbundle.Fiber
        (E := Trivial X (ι → ℝ)) (ι → ℝ) fun x => LinearMap.range (V.proj x).mulVecLin))
      (f : VectorBundleIso ℝ F E (κ → ℝ) (VectorSubbundle.Fiber (E := Trivial X (κ → ℝ))
        (κ → ℝ) fun x => LinearMap.range (W.proj x).mulVecLin)) {x : X} {A : Matrix κ ι ℝ}
      {B : Matrix ι κ ℝ} (_ : ∀ v, A *ᵥ v = (f.fiberEquiv x ((e.fiberEquiv x).symm
        ⟨V.proj x *ᵥ v, v, rfl⟩) : LinearMap.range (W.proj x).mulVecLin).1)
      (_ : ∀ v, B *ᵥ v = (e.fiberEquiv x ((f.fiberEquiv x).symm
        ⟨W.proj x *ᵥ v, v, rfl⟩) : LinearMap.range (V.proj x).mulVecLin).1),
      A = W.proj x * A * V.proj x ∧ B * A = V.proj x := by
    intro ι κ _ _ V W e f x A B hA hB
    classical
    have hWA (v) : W.proj x *ᵥ (A *ᵥ v) = A *ᵥ v := by
      obtain ⟨u, hu⟩ := (f.fiberEquiv x ((e.fiberEquiv x).symm ⟨V.proj x *ᵥ v, v, rfl⟩) :
        LinearMap.range (W.proj x).mulVecLin).2
      rw [hA, ← hu, mulVecLin_apply, hfix]
    constructor
    · refine toLin'.injective (LinearMap.ext fun v => ?_)
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hWA, hA, hA]
      simp only [hfix]
    · refine toLin'.injective (LinearMap.ext fun v => ?_)
      have h : (⟨W.proj x *ᵥ (A *ᵥ v), _, rfl⟩ : LinearMap.range (W.proj x).mulVecLin) =
          f.fiberEquiv x ((e.fiberEquiv x).symm ⟨V.proj x *ᵥ v, v, rfl⟩) :=
        Subtype.ext ((hWA v).trans (hA v))
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, hB]
      refine (congrArg (fun u => (e.fiberEquiv x ((f.fiberEquiv x).symm u) :
        LinearMap.range (V.proj x).mulVecLin).1) h).trans ?_
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val ((e.fiberEquiv x).apply_symm_apply _)
  obtain ⟨A, hA⟩ := key e f
  obtain ⟨B, hB⟩ := key f e
  exact ⟨A, B, fun x => ⟨(hleft e f (hA x) (hB x)).1, (hleft f e (hB x) (hA x)).1,
    (hleft e f (hA x) (hB x)).2, (hleft f e (hB x) (hA x)).2⟩⟩

end ComplementaryLemmas.GaussMap
