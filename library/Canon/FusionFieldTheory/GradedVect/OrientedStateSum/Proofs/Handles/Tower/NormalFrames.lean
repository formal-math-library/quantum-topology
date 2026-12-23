/-
Frames of planes and of space given by a point and a nonzero normal vector.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelObjects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FramingPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceVertex
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Frames of planes and of space given by a normal vector

The oriented planes in space are those orthogonal to a nonzero normal vector, so over them a
classifying pair of `SO(2)` has frames that depend on the normal alone. For a classifying pair of
`SO(3)` with frames on space, reflected or not, these frames on the plane and the normal are
joined to the stabilised planar ones by a path of positive frames that depends on the point and
the normal. On the unit sphere both are framings, and framings of the sphere are homotopic.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_normalPlanes`: **the planar frames.**
* `FusionFieldTheory.Handles.Tower.exists_normalFramings`: **the path to them.**
-/

open Bundle Module Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open Stabilise

/-- The nonzero vectors of space, the normal vectors of planes. -/
abbrev NormalVector : Type := {w : EuclideanSpace ℝ (Fin 3) // w ≠ 0}

/-- The determinant of three vectors of space, as rows, in terms of the standard basis. -/
theorem basisFun_det_eq (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v = (Matrix.of fun i j => v i j).det := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1

/-- Moving the first of three rows to the end does not change the determinant. -/
theorem det_cons_eq (m a b : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i j : Fin 3 =>
      (Fin.cons m ![a, b] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det =
      (Matrix.of fun i j : Fin 3 => (![a, b, m] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

/-- Two vectors orthogonal to a point of the sphere and positive with it are the images of a
positive basis of the tangent plane. -/
theorem exists_tangentBasis (m : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : inner ℝ (m : EuclideanSpace ℝ (Fin 3)) u = 0)
    (hv : inner ℝ (m : EuclideanSpace ℝ (Fin 3)) v = 0)
    (hd : 0 < (Matrix.of fun i j : Fin 3 => (![u, v, (m : EuclideanSpace ℝ (Fin 3))] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) m),
      b.orientation = (Manifold.sphereOrientation 2).toFun m ∧ ∀ i : Fin 2,
        mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) m
          (b (Fin.cast finrank_euclideanSpace_fin.symm i)) = ![u, v] i := by
  have hF := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  let D : TangentSpace (𝓡 2) m →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) m
  have hr : ∀ i : Fin 2, ∃ a, D a = ![u, v] i := fun i => by
    have hm : ![u, v] i ∈ (ℝ ∙ (m : EuclideanSpace ℝ (Fin 3)))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by fin_cases i <;> assumption)
    rw [← range_mvfderiv_subtypeVal (n := 2) m] at hm
    exact hm
  choose a ha using hr
  have hli : LinearIndependent ℝ a := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h : g 0 • u + g 1 • v = 0 := by
      have h := congrArg D hg
      rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul, ha, ha] at h
      exact h
    have hrow := Matrix.linearIndependent_rows_of_det_ne_zero hd.ne'
    have hz := Fintype.linearIndependent_iff.1 hrow ![g 0, g 1, 0] (funext fun j => by
      simpa [Fin.sum_univ_three, Matrix.row] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) =>
        x j) h)
    fin_cases i
    exacts [hz 0, hz 1]
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
    finCongr finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) m) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) m) :=
    (basisOfLinearIndependentOfCardEqFinrank hli
      ((Fintype.card_fin 2).trans finrank_euclideanSpace_fin.symm)).reindex e.symm
  have hb : ∀ i : Fin 2, D (b (Fin.cast finrank_euclideanSpace_fin.symm i)) = ![u, v] i :=
    fun i => by simp [b, e, ha]
  refine ⟨b, ?_, hb⟩
  rw [Manifold.basis_orientation_eq_sphereOrientation_iff, basisFun_det_eq]
  exact hd.trans_eq ((det_cons_eq _ u v).symm.trans (congrArg
    (fun f : Fin 2 → EuclideanSpace ℝ (Fin 3) => (Matrix.of fun i j : Fin 3 =>
      (Fin.cons (m : EuclideanSpace ℝ (Fin 3)) f : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (funext fun i => (hb i).symm)))

/-- The unit vector of a nonzero vector, on the sphere. -/
def unitNormal (w : NormalVector) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖w.1‖⁻¹ • w.1, by simp [norm_smul, w.2]⟩

/-- The unit vector depends continuously on the vector. -/
theorem continuous_unitNormal : Continuous unitNormal :=
  ((continuous_subtype_val.norm.inv₀ fun w => norm_ne_zero_iff.2 w.2).smul
    continuous_subtype_val).subtype_mk _

/-- Two vectors positive with a vector are positive with its unit vector. -/
theorem det_unitNormal (w : NormalVector)
    (u v : EuclideanSpace ℝ (Fin 3))
    (h : 0 < (Matrix.of fun i j : Fin 3 =>
      (![u, v, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    0 < (Matrix.of fun i j : Fin 3 => (![u, v, (unitNormal w : EuclideanSpace ℝ (Fin 3))] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  refine (mul_pos (inv_pos.2 (norm_pos_iff.2 w.2)) h).trans_eq ?_
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [unitNormal]
  ring

section Planes

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E}

/-- **The planar frames of a normal vector**: linear maps that send two vectors orthogonal to the
normal and positive with it to a positive frame, continuous in the normal. -/
theorem exists_normalPlanes
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ) :
    ∃ (γ : NormalVector → X)
      (L : ∀ w, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (γ w)), Continuous γ ∧
      Continuous (fun z : NormalVector × EuclideanSpace ℝ (Fin 3) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ z.1) (L z.1 z.2)) ∧
      ∀ w u v, inner ℝ w.1 u = 0 → inner ℝ w.1 v = 0 →
        0 < (Matrix.of fun i j : Fin 3 =>
          (![u, v, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
        ∃ y : PositiveFrame φ, ∀ i, (⟨γ w, L w (![u, v] i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩ := by
  have hF := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e := contMDiff_coe_sphere
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨g, A, hg, hA, hfr⟩ := exists_classifyingMap (o := Manifold.sphereOrientation 2)
    (L := fun m => (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e m).toLinearMap) hφ
    (fun m => injective_mvfderiv_subtypeVal_sphere m)
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp (he.continuous_tangentMap (by simp)))
  refine ⟨fun w => g (unitNormal w), fun w => A (unitNormal w), hg.comp continuous_unitNormal,
    hA.comp ((continuous_unitNormal.comp continuous_fst).prodMk continuous_snd),
    fun w u v hu hv hd => ?_⟩
  set m := unitNormal w
  have hm : ∀ x, inner ℝ w.1 x = 0 → inner ℝ (m : EuclideanSpace ℝ (Fin 3)) x = 0 := fun x hx => by
    rw [show (m : EuclideanSpace ℝ (Fin 3)) = ‖w.1‖⁻¹ • w.1 from rfl, real_inner_smul_left, hx,
      mul_zero]
  obtain ⟨c, hc, hcv⟩ := exists_tangentBasis m (hm u hu) (hm v hv) (det_unitNormal w u v hd)
  obtain ⟨b, q, hbo, hb⟩ := hfr m
  let R := (A m).comp (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e m).toLinearMap
  let y : PositiveFrame φ :=
    { proj := g m
      vec := fun i => R (b i)
      exists_coord := ⟨q, 1, by rw [Matrix.det_one]; exact one_pos, fun i =>
        (hb i).trans (congrArg (TotalSpace.mk _) (by simp [Matrix.one_apply]))⟩ }
  let c₂ := c.reindex (finCongr finrank_euclideanSpace_fin)
  have hco : (c₂.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (Manifold.sphereOrientation 2).toFun m := by
    rw [← hc]
    congr 1
    ext i
    simp [c₂]
  have hpos : 0 < ((b.toMatrix c₂).transpose).det := by
    rw [Matrix.det_transpose, ← Basis.det_apply]
    exact EmbeddedFrames.det_pos_of_orientation_eq hbo hco
  obtain ⟨y', hy'⟩ := y.exists_recombine hpos
  refine ⟨y', fun i => Eq.trans (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g m)) ?_)
    (hy' i)⟩
  have hi : R (c₂ i) = A m (![u, v] i) := congrArg (A m) ((congrArg _ (by simp [c₂])).trans (hcv i))
  refine hi.symm.trans ?_
  conv_lhs => rw [← b.sum_repr (c₂ i), map_sum]
  simp only [map_smul, Basis.toMatrix_apply, Matrix.transpose_apply]
  rfl

end Planes

section Space

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {γ : NormalVector → X}
  {L : ∀ w, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (γ w)}

omit [TopologicalSpace X'] [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The three vectors with given positive coordinates in a frame of the pair form a positive
frame. -/
theorem exists_frame_repr {F : OrthonormalFrameB 3 E'} (hF : ∃ y : PositiveFrame φ', ∀ i,
      (⟨F.proj, F.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3)} (ha : 0 < (Matrix.of fun i j => a i j).det) :
    ∃ y : PositiveFrame φ', ∀ i,
      (⟨F.proj, F.basis.repr.symm (a i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec i⟩ := by
  obtain ⟨y, hy⟩ := hF
  let y₀ : PositiveFrame φ' :=
    { proj := F.proj
      vec := fun i => F.basis i
      exists_coord := by
        obtain ⟨q, C, hC, hb⟩ := y.exists_coord
        exact ⟨q, C, hC, fun i => (hy i).trans (hb i)⟩ }
  obtain ⟨y', hy'⟩ := y₀.exists_recombine ha
  exact ⟨y', fun i => (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) F.proj)
    (F.basis.sum_repr_symm (a i)).symm).trans (hy' i)⟩

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- **The path of frames of a point and a normal vector.** It begins at the frames `f` at the
image of the point under an isometry `R`, on the image of the plane and `s` times that of the
normal, and ends at the planar frames of the normal, stabilised. -/
theorem exists_normalFramings
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (hL : Continuous (fun z : NormalVector × EuclideanSpace ℝ (Fin 3) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ z.1) (L z.1 z.2)))
    (hLp : ∀ w a b, inner ℝ w.1 a = 0 → inner ℝ w.1 b = 0 →
      0 < (Matrix.of fun i j : Fin 3 =>
        (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
      ∃ y : PositiveFrame φ, ∀ i, (⟨γ w, L w (![a, b] i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩)
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hf : ∀ z, ∃ y : PositiveFrame φ', ∀ i,
      (⟨(f z).proj, (f z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec i⟩)
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (s : ℝ)
    (hR : ∀ a b c : EuclideanSpace ℝ (Fin 3),
      (Matrix.of fun i j : Fin 3 => (![R a, R b, s • R c] :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det =
        (Matrix.of fun i j : Fin 3 => (![a, b, c] :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ (g : ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector → X')
      (A : ∀ z, EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' (g z)),
      Continuous g ∧
      Continuous (fun z : (ℝ × EuclideanSpace ℝ (Fin 3) ×
          NormalVector) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2)) ∧
      (∀ t q w a b, inner ℝ w.1 a = 0 → inner ℝ w.1 b = 0 →
        0 < (Matrix.of fun i j : Fin 3 =>
          (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
        ∃ y : PositiveFrame φ', ∀ i, (⟨g (t, q, w), A (t, q, w) (![(a, 0), (b, 0), (0, 1)] i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩) ∧
      ∀ t q w a τ, inner ℝ w.1 a = 0 →
        (t ≤ 0 → (⟨g (t, q, w), A (t, q, w) (a, τ)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
          ⟨(f (R q)).proj, (f (R q)).basis.repr.symm (R a + (τ * s) • R w.1)⟩) ∧
        (1 ≤ t → (⟨g (t, q, w), A (t, q, w) (a, τ)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = Φ (⟨γ w, L w a⟩, τ)) := by
  have hF := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨hΦc, ψ, Ψ, -, hΨ⟩ := id hΦ
  -- the three families
  let cl : ℝ → ℝ := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one t
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl0 : ∀ t, 0 ≤ cl t ∧ cl t ≤ 1 := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  let k : ℝ → NormalVector → ℝ := fun a w => (1 - a) + a * ‖w.1‖⁻¹
  have hk : ∀ a w, 0 ≤ a → a ≤ 1 → 0 < k a w := fun a w h0 h1 => by
    rcases h0.eq_or_lt with h | h
    · simp [k, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1)
        (mul_pos h (inv_pos.2 (norm_pos_iff.2 w.2)))
  let Cm : ℝ → NormalVector → EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) := fun a w =>
    R.toLinearMap.comp (LinearMap.fst ℝ _ _) +
      (LinearMap.snd ℝ _ ℝ).smulRight ((k a w * s) • R w.1)
  let T₀ : EuclideanSpace ℝ (Fin 3) → ℝ → NormalVector →
      Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y := fun p a w =>
    ⟨(f p).proj, (f p).basis.repr.symm.toLinearEquiv.toLinearMap.comp (Cm a w)⟩
  let T₂ : NormalVector → Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y := fun w =>
    ⟨ψ (γ w), (Ψ (γ w)).toLinearMap.comp ((L w).prodMap LinearMap.id)⟩
  have hT₂ : ∀ w v, (⟨(T₂ w).1, (T₂ w).2 v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨γ w, L w v.1⟩, v.2) := fun w v => (hΨ (⟨γ w, L w v.1⟩, v.2)).symm
  have hT₂pos : ∀ w a b, inner ℝ w.1 a = 0 → inner ℝ w.1 b = 0 →
      0 < (Matrix.of fun i j : Fin 3 =>
        (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
      ∃ y : PositiveFrame φ', ∀ i, (⟨(T₂ w).1, (T₂ w).2 (![(a, 0), (b, 0), (0, 1)] i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩ := fun w a b ha hb hd => by
    obtain ⟨y, hy⟩ := hLp w a b ha hb hd
    obtain ⟨y', hy'⟩ := exists_positiveFrame hΦ hframe y
    have hzero : (⟨γ w, L w 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, 0⟩ := by
      rw [map_zero]
      exact congrArg (fun z : X => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) z (0 : E z))
        (congrArg TotalSpace.proj (hy 0))
    refine ⟨y', fun i => (hT₂ w _).trans ?_⟩
    fin_cases i
    · exact (congrArg (fun z => Φ (z, (0 : ℝ))) (hy 0)).trans (hy' (Fin.castSucc 0)).symm
    · exact (congrArg (fun z => Φ (z, (0 : ℝ))) (hy 1)).trans (hy' (Fin.castSucc 1)).symm
    · exact (congrArg (fun z => Φ (z, (1 : ℝ))) hzero).trans (hy' (Fin.last 2)).symm
  have hT₀pos : ∀ p a w x y', 0 ≤ a → a ≤ 1 → 0 < (Matrix.of fun i j : Fin 3 =>
        (![x, y', w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
      ∃ y : PositiveFrame φ', ∀ i, (⟨(T₀ p a w).1, (T₀ p a w).2 (![(x, 0), (y', 0), (0, 1)] i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩ :=
      fun p a w x y' h0 h1 hd => by
    have hd' : 0 < (Matrix.of fun i j : Fin 3 =>
        Cm a w ((![(x, 0), (y', 0), (0, 1)] :
          Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ) i) j).det := by
      refine (mul_pos (hk a w h0 h1) hd).trans_eq ?_
      rw [← hR, Matrix.det_fin_three, Matrix.det_fin_three]
      simp [Cm]
      ring
    exact exists_frame_repr (hf p) hd'
  have hT₀c : Continuous fun z : (EuclideanSpace ℝ (Fin 3) × ℝ × NormalVector) ×
      (EuclideanSpace ℝ (Fin 3) × ℝ) => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (T₀ z.1.1 z.1.2.1 z.1.2.2).1 ((T₀ z.1.1 z.1.2.1 z.1.2.2).2 z.2) := by
    have hfz : Continuous fun z : (EuclideanSpace ℝ (Fin 3) × ℝ × NormalVector) ×
        (EuclideanSpace ℝ (Fin 3) × ℝ) => f z.1.1 := by fun_prop
    have hc := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 3)) (E := E')
      Finset.univ (OrthonormalFrameB.continuous_proj.comp hfz)
      (c := fun i z => Cm z.1.2.1 z.1.2.2 z.2 i)
      (fun i _ => by
        have hw : Continuous fun z : (EuclideanSpace ℝ (Fin 3) × ℝ × NormalVector) ×
            (EuclideanSpace ℝ (Fin 3) × ℝ) => (z.1.2.2.1 : EuclideanSpace ℝ (Fin 3)) :=
          continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
        have hi : Continuous fun z : (EuclideanSpace ℝ (Fin 3) × ℝ × NormalVector) ×
            (EuclideanSpace ℝ (Fin 3) × ℝ) => ‖z.1.2.2.1‖⁻¹ :=
          hw.norm.inv₀ fun z => norm_ne_zero_iff.2 z.1.2.2.2
        have hC : Continuous fun z : (EuclideanSpace ℝ (Fin 3) × ℝ × NormalVector) ×
            (EuclideanSpace ℝ (Fin 3) × ℝ) =>
            R z.2.1 + z.2.2 • ((((1 - z.1.2.1) + z.1.2.1 * ‖z.1.2.2.1‖⁻¹) * s) • R z.1.2.2.1) :=
          by fun_prop
        exact ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous).comp hC)
      (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp hfz)
    exact hc.congr fun z => congrArg (TotalSpace.mk _) ((f z.1.1).basis.sum_repr_symm _)
  have hT₂c : Continuous fun z : NormalVector × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (T₂ z.1).1 ((T₂ z.1).2 z.2) :=
    (hΦc.comp ((hL.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))).congr fun z => (hT₂ _ _).symm
  -- the homotopy on the sphere
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → NormalVector := fun m =>
    ⟨m, ne_zero_of_mem_unit_sphere m⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun m =>
    planeCoords m
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) ∞ e := planeCoords.contMDiff.comp hv
  have hde : ∀ m x, mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) e m x =
      planeCoords (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) m x) :=
    fun m x => mfderiv_continuousLinearMap_comp planeCoords (hv.mdifferentiableAt (by simp)) x
  have hd : ∀ m, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) e m) :=
    fun m x x' h => injective_mvfderiv_subtypeVal_sphere m (LeftInverse.injective (g := spaceCoords)
      spaceCoords_planeCoords ((hde m x).symm.trans (h.trans (hde m x'))))
  have hfram : ∀ (T : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y),
      Continuous (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (T z.1).1 ((T z.1).2 z.2)) →
      (∀ (m : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) a b,
        inner ℝ (m : EuclideanSpace ℝ (Fin 3)) a = 0 →
        inner ℝ (m : EuclideanSpace ℝ (Fin 3)) b = 0 →
        0 < (Matrix.of fun i j : Fin 3 => (![a, b, (m : EuclideanSpace ℝ (Fin 3))] :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det →
        ∃ y : PositiveFrame φ', ∀ i, (⟨(T m).1, (T m).2 (![(a, 0), (b, 0), (0, 1)] i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩) →
      IsFraming φ' (Manifold.sphereOrientation 2) e (fun m => (T m).1)
        fun m => (T m).2.comp (spaceCoords.toLinearMap.prodMap LinearMap.id) := by
    intro T hTc hTp
    refine ⟨(FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E').comp
      (hTc.comp (continuous_id.prodMk (continuous_const (y := 0)))),
      hTc.comp (continuous_fst.prodMk ((spaceCoords.continuous.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))),
      fun m b hb => ?_⟩
    let D : TangentSpace (𝓡 2) m →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) m
    have horth : ∀ x, inner ℝ (m : EuclideanSpace ℝ (Fin 3)) (D x) = 0 := fun x =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.1
        ((range_mvfderiv_subtypeVal (n := 2) m).le ⟨x, rfl⟩)
    rw [Manifold.basis_orientation_eq_sphereOrientation_iff, basisFun_det_eq] at hb
    obtain ⟨y, hy⟩ := hTp m (D (b (Fin.cast finrank_euclideanSpace_fin.symm 0)))
      (D (b (Fin.cast finrank_euclideanSpace_fin.symm 1))) (horth _) (horth _) (by
        refine hb.trans_eq (Eq.trans (congrArg
          (fun f : Fin 2 → EuclideanSpace ℝ (Fin 3) => (Matrix.of fun i j : Fin 3 =>
            (Fin.cons (m : EuclideanSpace ℝ (Fin 3)) f :
              Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) ?_) (det_cons_eq _ _ _))
        funext i
        fin_cases i <;> rfl)
    refine ⟨y, fun i => (congrArg (TotalSpace.mk' _ _) (congrArg (T m).2 ?_)).trans (hy i)⟩
    fin_cases i
    · exact Prod.ext ((congrArg spaceCoords (hde m _)).trans (spaceCoords_planeCoords _)) rfl
    · exact Prod.ext ((congrArg spaceCoords (hde m _)).trans (spaceCoords_planeCoords _)) rfl
    · exact Prod.ext (map_zero spaceCoords) rfl
  have h₀ := hfram (fun m => T₀ 0 1 (ι m))
    (hT₀c.comp ((continuous_const.prodMk (continuous_const.prodMk (hι.comp continuous_fst))).prodMk
      continuous_snd))
    fun m a b _ _ h => hT₀pos 0 1 (ι m) a b zero_le_one le_rfl h
  have h₁ := hfram (fun m => T₂ (ι m))
    (hT₂c.comp ((hι.comp continuous_fst).prodMk continuous_snd))
    fun m a b ha hb h => hT₂pos (ι m) a b ha hb h
  obtain ⟨gm, Am, -, hAm, hfm, hend⟩ :=
    h₀.exists_homotopy hφ' (Manifold.sphereOrientation 2) he hd h₁
  let Tm : ℝ → NormalVector → Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y := fun t w =>
    ⟨gm t (unitNormal w),
      (Am t (unitNormal w)).comp (planeCoords.toLinearMap.prodMap LinearMap.id)⟩
  have hTmc : Continuous fun z : (ℝ × NormalVector) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (Tm z.1.1 z.1.2).1 ((Tm z.1.1 z.1.2).2 z.2) :=
    hAm.comp (((continuous_fst.comp continuous_fst).prodMk
      (continuous_unitNormal.comp (continuous_snd.comp continuous_fst))).prodMk
      ((planeCoords.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  -- the projection to the plane
  let P : NormalVector → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun w =>
    LinearMap.id - (innerₗ (EuclideanSpace ℝ (Fin 3)) w.1).smulRight ((‖w.1‖ ^ 2)⁻¹ • w.1)
  have hP : ∀ w x, P w x = x - inner ℝ w.1 x • ((‖w.1‖ ^ 2)⁻¹ • w.1) := fun w x => rfl
  have hPorth : ∀ w x, inner ℝ w.1 (P w x) = 0 := fun w x => by
    rw [hP, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 w.2)),
      mul_one, sub_self]
  have hPid : ∀ w x, inner ℝ w.1 x = 0 → P w x = x := fun w x hx => by rw [hP, hx]; simp
  have hunit : ∀ w x, inner ℝ w.1 x = 0 →
      inner ℝ (unitNormal w : EuclideanSpace ℝ (Fin 3)) x = 0 := fun w x hx => by
    rw [show (unitNormal w : EuclideanSpace ℝ (Fin 3)) = ‖w.1‖⁻¹ • w.1 from rfl,
      real_inner_smul_left, hx, mul_zero]
  -- the first end of the homotopy and the second
  have hseam : ∀ w x (τ : ℝ), inner ℝ w.1 x = 0 →
      (⟨(Tm 0 w).1, (Tm 0 w).2 (x, τ)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
          ⟨(T₀ 0 1 w).1, (T₀ 0 1 w).2 (x, τ)⟩ ∧
        (⟨(Tm 1 w).1, (Tm 1 w).2 (x, τ)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
          ⟨(T₂ (ι (unitNormal w))).1, (T₂ (ι (unitNormal w))).2 (x, τ)⟩ := fun w x τ hx => by
    have hr : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (unitNormal w) v = x := by
      have hm : x ∈ (ℝ ∙ (unitNormal w : EuclideanSpace ℝ (Fin 3)))ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hunit w x hx)
      rw [← range_mvfderiv_subtypeVal (n := 2) (unitNormal w)] at hm
      exact hm
    obtain ⟨v, hv⟩ := hr
    have hv' : planeCoords x = mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) e (unitNormal w) v :=
      ((hde _ v).trans (congrArg planeCoords hv)).symm
    have hback : spaceCoords (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) e (unitNormal w) v) =
        x := (congrArg spaceCoords hv').symm.trans (spaceCoords_planeCoords x)
    constructor
    · refine (congrArg (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (gm 0 (unitNormal w))
        (Am 0 (unitNormal w) (p, τ))) hv').trans ((hend _ v τ).1.trans ?_)
      refine congrArg (TotalSpace.mk' _ _) (congrArg (f 0).basis.repr.symm ?_)
      show R (spaceCoords (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) e (unitNormal w) v)) +
          τ • ((k 1 (ι (unitNormal w)) * s) • R (unitNormal w).1) =
        R x + τ • ((k 1 w * s) • R w.1)
      rw [hback]
      simp [k, ι, show (unitNormal w : EuclideanSpace ℝ (Fin 3)) = ‖w.1‖⁻¹ • w.1 from rfl,
        smul_smul, norm_smul, w.2, mul_comm, mul_left_comm]
    · refine (congrArg (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (gm 1 (unitNormal w))
        (Am 1 (unitNormal w) (p, τ))) hv').trans ((hend _ v τ).2.trans ?_)
      exact congrArg (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (T₂ (ι (unitNormal w))).1 ((T₂ (ι (unitNormal w))).2 (p, τ))) hback
  -- the path
  let sc : ℝ → NormalVector → NormalVector := fun a w =>
    ⟨((1 - cl a) * ‖w.1‖⁻¹ + cl a) • w.1, smul_ne_zero (by
      rcases (hcl0 a).1.eq_or_lt with h | h
      · simp [← h, w.2]
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hcl0 a).2)
          (inv_nonneg.2 (norm_nonneg _))) h).ne') w.2⟩
  let fam : ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector →
      Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y := fun z =>
    if z.1 ≤ 1 / 3 then T₀ ((1 - cl (3 * z.1)) • R z.2.1) (cl (3 * z.1)) z.2.2
    else if z.1 ≤ 2 / 3 then Tm (3 * z.1 - 1) z.2.2 else T₂ (sc (3 * z.1 - 2) z.2.2)
  let Ac : ∀ z, EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' (fam z).1 := fun z =>
    (fam z).2.comp ((P z.2.2).prodMap LinearMap.id)
  have hAc : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector) ×
      (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (fam z.1).1 (Ac z.1 z.2) := by
    let Z := (ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector) × (EuclideanSpace ℝ (Fin 3) × ℝ)
    have hw : Continuous fun z : Z => z.1.2.2 := continuous_snd.comp (continuous_snd.comp
      continuous_fst)
    have hwv : Continuous fun z : Z => (z.1.2.2.1 : EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtype_val.comp hw
    have hn : Continuous fun z : Z => ‖z.1.2.2.1‖⁻¹ :=
      hwv.norm.inv₀ fun z => norm_ne_zero_iff.2 z.1.2.2.2
    have hn2 : Continuous fun z : Z => (‖z.1.2.2.1‖ ^ 2)⁻¹ :=
      (hwv.norm.pow 2).inv₀ fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 z.1.2.2.2)
    have hPv : Continuous fun z : Z => (P z.1.2.2 z.2.1, z.2.2) := by
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
      simp only [hP]
      fun_prop
    let T : Z → (Σ y : X', EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' y) →
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E' := fun z F => ⟨F.1, F.2 (P z.1.2.2 z.2.1, z.2.2)⟩
    have ht : Continuous fun z : Z => z.1.1 := continuous_fst.comp continuous_fst
    have hc₀ : Continuous fun z : Z =>
        T z (T₀ ((1 - cl (3 * z.1.1)) • R z.1.2.1) (cl (3 * z.1.1)) z.1.2.2) :=
      hT₀c.comp ((((continuous_const.sub (hcl.comp (continuous_const.mul ht))).smul
        (R.continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).prodMk
          ((hcl.comp (continuous_const.mul ht)).prodMk hw)).prodMk hPv)
    have hcm : Continuous fun z : Z => T z (Tm (3 * z.1.1 - 1) z.1.2.2) :=
      hTmc.comp ((((continuous_const.mul ht).sub continuous_const).prodMk hw).prodMk hPv)
    have hsc : Continuous fun z : Z => sc (3 * z.1.1 - 2) z.1.2.2 :=
      ((((continuous_const.sub (hcl.comp ((continuous_const.mul ht).sub continuous_const))).mul
        hn).add (hcl.comp ((continuous_const.mul ht).sub continuous_const))).smul hwv).subtype_mk _
    have hc₂ : Continuous fun z : Z => T z (T₂ (sc (3 * z.1.1 - 2) z.1.2.2)) :=
      hT₂c.comp (hsc.prodMk hPv)
    have hfam : (fun z : Z => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (fam z.1).1 (Ac z.1 z.2)) =
        fun z => if z.1.1 ≤ 1 / 3 then
          T z (T₀ ((1 - cl (3 * z.1.1)) • R z.1.2.1) (cl (3 * z.1.1)) z.1.2.2)
        else if z.1.1 ≤ 2 / 3 then T z (Tm (3 * z.1.1 - 1) z.1.2.2)
        else T z (T₂ (sc (3 * z.1.1 - 2) z.1.2.2)) := by
      funext z
      show T z (fam z.1) = _
      simp only [fam]
      split_ifs <;> rfl
    rw [hfam]
    refine Continuous.if_le hc₀ (Continuous.if_le hcm hc₂ ht continuous_const ?_) ht
      continuous_const ?_
    · intro z hz
      rw [show 3 * z.1.1 - 1 = 1 by linarith, show 3 * z.1.1 - 2 = 0 by linarith,
        show sc 0 z.1.2.2 = ι (unitNormal z.1.2.2) from
          Subtype.ext (by simp [sc, cl, ι, unitNormal])]
      exact (hseam _ _ _ (hPorth _ _)).2
    · intro z hz
      rw [if_pos (by linarith), show 3 * z.1.1 - 1 = 0 by linarith,
        show cl (3 * z.1.1) = 1 by simp [cl, show 3 * z.1.1 = 1 by linarith],
        show ((1 : ℝ) - 1) • R z.1.2.1 = 0 by simp]
      exact (hseam _ _ _ (hPorth _ _)).1.symm
  refine ⟨fun z => (fam z).1, Ac, (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E').comp
    (hAc.comp (continuous_id.prodMk (continuous_const (y := 0)))), hAc,
    fun t q w a b ha hb hab => ?_, fun t q w a τ ha => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hAv : ∀ i, Ac (t, q, w) (![(a, 0), (b, 0), (0, 1)] i) =
        (fam (t, q, w)).2 (![(a, 0), (b, 0), (0, 1)] i) := fun i => by
      fin_cases i <;> simp [Ac, hPid w a ha, hPid w b hb]
    have key : ∀ F, F = T₀ ((1 - cl (3 * t)) • R q) (cl (3 * t)) w ∨ F = Tm (3 * t - 1) w ∨
        F = T₂ (sc (3 * t - 2) w) →
        ∃ y : PositiveFrame φ', ∀ i, (⟨F.1, F.2 (![(a, 0), (b, 0), (0, 1)] i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec i⟩ := by
      rintro F (rfl | rfl | rfl)
      · exact hT₀pos _ _ w a b (hcl0 _).1 (hcl0 _).2 hab
      · obtain ⟨c, hc, hcv⟩ := exists_tangentBasis (unitNormal w) (hunit w a ha) (hunit w b hb)
          (det_unitNormal w a b hab)
        obtain ⟨y, hy⟩ := (hfm (3 * t - 1)).2.2 (unitNormal w) c hc
        refine ⟨y, fun i => (congrArg (TotalSpace.mk' _ _)
          (congrArg (Am (3 * t - 1) (unitNormal w)) ?_)).trans (hy i)⟩
        fin_cases i
        · exact Prod.ext ((hde _ _).trans (congrArg planeCoords (hcv 0))).symm rfl
        · exact Prod.ext ((hde _ _).trans (congrArg planeCoords (hcv 1))).symm rfl
        · exact Prod.ext (map_zero planeCoords) rfl
      · have hpos : 0 < (1 - cl (3 * t - 2)) * ‖w.1‖⁻¹ + cl (3 * t - 2) := by
          rcases (hcl0 (3 * t - 2)).1.eq_or_lt with h | h
          · simp [← h, w.2]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hcl0 _).2)
              (inv_nonneg.2 (norm_nonneg _))) h
        refine hT₂pos _ a b (by simp [sc, real_inner_smul_left, ha])
          (by simp [sc, real_inner_smul_left, hb]) ((mul_pos hpos hab).trans_eq ?_)
        rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp [sc]
        ring
    obtain ⟨y, hy⟩ := key (fam (t, q, w)) (by simp only [fam]; split_ifs <;> simp)
    exact ⟨y, fun i => (congrArg (TotalSpace.mk' _ _) (hAv i)).trans (hy i)⟩
  · have h1 : t ≤ 1 / 3 := by linarith
    have hc : cl (3 * t) = 0 := by simp [cl, Set.projIcc_of_le_left zero_le_one
      (show 3 * t ≤ 0 by linarith)]
    have hF : fam (t, q, w) = T₀ (R q) 0 w := by
      simp only [fam, if_pos h1, hc, sub_zero, one_smul]
    refine (congrArg (fun x => TotalSpace.mk' _ (fam (t, q, w)).1 ((fam (t, q, w)).2 (x, τ)))
      (hPid w a ha)).trans ((congrArg (fun F => TotalSpace.mk' _ F.1 (F.2 (a, τ))) hF).trans ?_)
    refine congrArg (TotalSpace.mk' _ _) (congrArg (f (R q)).basis.repr.symm ?_)
    simp [Cm, k, smul_smul]
  · have hsc : sc (3 * t - 2) w = w := Subtype.ext (by
      simp [sc, cl, Set.projIcc_of_right_le zero_le_one (show 1 ≤ 3 * t - 2 by linarith)])
    have hF : fam (t, q, w) = T₂ w := by
      simp only [fam, if_neg (show ¬ t ≤ 1 / 3 by linarith),
        if_neg (show ¬ t ≤ 2 / 3 by linarith), hsc]
    exact (congrArg (fun x => TotalSpace.mk' _ (fam (t, q, w)).1 ((fam (t, q, w)).2 (x, τ)))
      (hPid w a ha)).trans ((congrArg (fun F => TotalSpace.mk' _ F.1 (F.2 (a, τ))) hF).trans
        (hT₂ w (a, τ)))

end Space

end FusionFieldTheory.Handles.Tower
