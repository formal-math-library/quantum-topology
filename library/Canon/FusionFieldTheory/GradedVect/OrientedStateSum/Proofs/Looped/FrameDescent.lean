/-
Linear maps to the fibres from positive frames on the frames of a manifold.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames

/-!
# Linear maps sending positive frames to positive frames

Let the tangent spaces of an oriented manifold be embedded by `L` in an inner product space.  A
family of linear maps of this space to fibres of a bundle that sends every oriented orthonormal
frame of a tangent space to a positive frame is the same, on the tangent spaces, as an equivariant
family of positive frames on the frames of the manifold.  So any two such families are homotopic
through such families.

## Main results

* `FusionFieldTheory.exists_linearMaps_of_positiveFrames`: the descent.
* `FusionFieldTheory.exists_positiveFrames_of_linearMaps`: the converse.
* `FusionFieldTheory.exists_linearMaps_homotopy`: the homotopy.
-/

open Bundle Module Set Topology Filter
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  {φ : Q → OrthonormalFrameB n E}
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {o : Manifold.Orientation I M} {L : ∀ m : M, TangentSpace I m →ₗ[ℝ] V}

/-- Linear maps that send the orthonormal frames to positive frames give positive frames on the
frames, equivariantly. -/
theorem exists_positiveFrames_of_linearMaps {g : M → X} (hg : Continuous g)
    (A : ∀ m, V →ₗ[ℝ] E (g m))
    (hA : Continuous fun z : M × V => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2))
    (hpos : ∀ z : EmbeddedFrames o L, ∃ y : PositiveFrame φ, ∀ i,
      (⟨g z.proj, A z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨y.proj, y.vec i⟩) :
    ∃ f : C(EmbeddedFrames o L, PositiveFrame φ),
      (∀ (γ : Matrix.rotationGroup n) z, f (γ • z) = γ • f z) ∧
      ∀ z i, (⟨g z.proj, A z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(f z).proj, (f z).vec i⟩ := by
  have hmem : ∀ z : EmbeddedFrames o L, ∃ (q : Q) (C : Matrix (Fin n) (Fin n) ℝ), 0 < C.det ∧
      ∀ i, (⟨g z.proj, A z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(φ q).proj, ∑ j, C i j • (φ q).basis j⟩ := fun z => by
    obtain ⟨y, hy⟩ := hpos z
    obtain ⟨q, C, hC, hq⟩ := y.exists_coord
    exact ⟨q, C, hC, fun i => (hy i).trans (hq i)⟩
  refine ⟨⟨fun z => ⟨g z.proj, fun i => A z.proj (z.vec i), hmem z⟩,
    PositiveFrame.isInducing_toProd.continuous_iff.2
      ((hg.comp EmbeddedFrames.continuous_proj).prodMk (continuous_pi fun i =>
        hA.comp (EmbeddedFrames.continuous_proj.prodMk
          ((continuous_apply i).comp EmbeddedFrames.continuous_vec))))⟩,
    fun γ z => PositiveFrame.ext_totalSpace rfl fun j => congrArg (TotalSpace.mk _) ?_,
    fun _ _ => rfl⟩
  change A z.proj ((γ • z).vec j) = ∑ i, γ.1.1 j i • A z.proj (z.vec i)
  rw [EmbeddedFrames.vec_smul, map_sum]
  simp

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- **An equivariant family of positive frames descends to linear maps**, whose value at a vector
is combined from the inner products of the vector with a frame. -/
theorem exists_linearMaps_of_positiveFrames (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle I M => L ξ.1 ξ.2) {T : Type} [TopologicalSpace T]
    (F : C(EmbeddedFrames o L × T, PositiveFrame φ))
    (hF : ∀ (γ : Matrix.rotationGroup n) z t, F (γ • z, t) = γ • F (z, t)) :
    ∃ (g : T → M → X) (A : ∀ t m, V →ₗ[ℝ] E (g t m)),
      Continuous (fun w : T × M => g w.1 w.2) ∧
      Continuous (fun w : (T × M) × V =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) ∧
      ∀ z t, (∀ v, (⟨g t z.proj, A t z.proj v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(F (z, t)).proj, ∑ i, inner ℝ (z.vec i) v • (F (z, t)).vec i⟩) ∧
        ∀ i, (⟨g t z.proj, A t z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(F (z, t)).proj, (F (z, t)).vec i⟩ := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let R : EmbeddedFrames o L → T → V → TotalSpace (EuclideanSpace ℝ (Fin n)) E := fun z t v =>
    ⟨(F (z, t)).proj, ∑ i, inner ℝ (z.vec i) v • (F (z, t)).vec i⟩
  have hRinv : ∀ (γ : Matrix.rotationGroup n) z t v, R (γ • z) t v = R z t v := by
    intro γ z t v
    have h : ∀ j, inner ℝ ((γ • z).vec j) v = ∑ i, γ.1.1 j i * inner ℝ (z.vec i) v := fun j => by
      simp [EmbeddedFrames.vec_smul, sum_inner, real_inner_smul_left]
    simp only [R, h]
    rw [hF]
    exact congrArg (TotalSpace.mk _) (PositiveFrame.sum_smul_vec_smul _ _ _)
  choose z₀ hz₀ using fun m => hP.surjective m
  let g : T → M → X := fun t m => (F (z₀ m, t)).proj
  let A : ∀ t m, V →ₗ[ℝ] E (g t m) := fun t m =>
    ∑ i, ((innerSL ℝ ((z₀ m).vec i)).toLinearMap).smulRight ((F (z₀ m, t)).vec i)
  have hR₀ : ∀ z t v, (⟨g t z.proj, A t z.proj v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      R z t v := fun z t v => by
    obtain ⟨γ, hγ⟩ := hP.exists_smul_eq (hz₀ z.proj)
    refine (congrArg (TotalSpace.mk _) ?_).trans
      ((hRinv γ (z₀ z.proj) t v).symm.trans (by rw [hγ]))
    simp [A, g]
  have hA : Continuous fun w : (T × M) × V =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2) := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    obtain ⟨c, hc, -⟩ := hP w₀.1.2
    let O : Set ((T × M) × V) := (fun w => w.1.2) ⁻¹' c.baseSet
    have hO : IsOpen O := c.open_baseSet.preimage (continuous_snd.comp continuous_fst)
    let s : O → EmbeddedFrames o L := fun w => c.toOpenPartialHomeomorph.symm (w.1.1.2, 1)
    have hs : ∀ w : O, (s w).proj = w.1.1.2 := fun w => c.proj_symm_apply' w.2
    have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)
      fun w => c.mem_target.2 w.2
    have hFs : Continuous fun w : O => F (s w, w.1.1.1) := F.continuous.comp
      (hsc.prodMk (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
    have hloc : Continuous fun w : O => R (s w) w.1.1.1 w.1.2 :=
      continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
        (f := fun w : O => (F (s w, w.1.1.1)).proj) (PositiveFrame.continuous_proj.comp hFs)
        (fun i _ => ((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hsc)).inner
          (continuous_snd.comp continuous_subtype_val))
        (fun i _ => (PositiveFrame.continuous_vec i).comp hFs)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
      (hloc.continuousAt.congr (Eventually.of_forall fun w => ?_))
    exact (hR₀ (s w) w.1.1.1 w.1.2).symm.trans (congrArg
      (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1.1.1 x) (A w.1.1.1 x w.1.2))
      (hs w))
  refine ⟨g, A, (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp
    (hA.comp (continuous_id.prodMk (continuous_const (y := 0)))), hA,
    fun z t => ⟨hR₀ z t, fun i => (hR₀ z t _).trans (congrArg (TotalSpace.mk _) ?_)⟩⟩
  have h : Orthonormal ℝ z.vec := z.2.1
  simp [orthonormal_iff_ite.1 h]

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [CompactSpace M] [T2Space M]
  {pr : Q → X}

/-- **Linear maps sending frames to positive frames are homotopic through such maps**, with the
given values on the tangent spaces at the ends. -/
theorem exists_linearMaps_homotopy
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ c.source)
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle I M => L ξ.1 ξ.2)
    {g₀ g₁ : M → X} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (A₀ : ∀ m, V →ₗ[ℝ] E (g₀ m)) (A₁ : ∀ m, V →ₗ[ℝ] E (g₁ m))
    (hA₀ : Continuous fun z : M × V =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g₀ z.1) (A₀ z.1 z.2))
    (hA₁ : Continuous fun z : M × V =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g₁ z.1) (A₁ z.1 z.2))
    (hpos₀ : ∀ z : EmbeddedFrames o L, ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₀ z.proj, A₀ z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨y.proj, y.vec i⟩)
    (hpos₁ : ∀ z : EmbeddedFrames o L, ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₁ z.proj, A₁ z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨y.proj, y.vec i⟩) :
    ∃ (g : ℝ → M → X) (A : ∀ t m, V →ₗ[ℝ] E (g t m)),
      Continuous (fun w : ℝ × M => g w.1 w.2) ∧
      Continuous (fun w : (ℝ × M) × V =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) ∧
      (∀ t, ∀ z : EmbeddedFrames o L, ∃ y : PositiveFrame φ, ∀ i,
        (⟨g t z.proj, A t z.proj (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨y.proj, y.vec i⟩) ∧
      ∀ m u, (⟨g 0 m, A 0 m (L m u)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨g₀ m, A₀ m (L m u)⟩ ∧
        (⟨g 1 m, A 1 m (L m u)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨g₁ m, A₁ m (L m u)⟩ := by
  obtain ⟨f₀, hf₀, he₀⟩ := exists_positiveFrames_of_linearMaps hg₀ A₀ hA₀ hpos₀
  obtain ⟨f₁, hf₁, he₁⟩ := exists_positiveFrames_of_linearMaps hg₁ A₁ hA₁ hpos₁
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_equivariant_homotopy hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) f₀ f₁ hf₀ hf₁
  let F' : C(EmbeddedFrames o L × ℝ, PositiveFrame φ) :=
    ⟨fun w => F (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2),
      F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))⟩
  obtain ⟨g, A, hg, hA, h⟩ := exists_linearMaps_of_positiveFrames hL hLc F'
    fun γ z t => hF γ z _
  refine ⟨g, A, hg, hA, fun t z => ⟨_, (h z t).2⟩, fun m u => ?_⟩
  obtain ⟨z, rfl⟩ := hP.surjective m
  obtain ⟨horth, b, -, hb⟩ := z.2
  have hLb : L z.proj u = ∑ i, b.repr u i • z.vec i :=
    (congrArg (L z.proj) (b.sum_repr u).symm).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hb i))))
  have key : ∀ {x : X} (B : V →ₗ[ℝ] E x) (y : PositiveFrame φ),
      (∀ i, (⟨x, B (z.vec i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩) →
      (⟨x, B (L z.proj u)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨y.proj, ∑ i, b.repr u i • y.vec i⟩ := by
    intro x B y hB
    obtain ⟨x', v, hv⟩ := y
    obtain rfl : x = x' := congrArg TotalSpace.proj (hB 0)
    refine congrArg (TotalSpace.mk _) ?_
    rw [hLb, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (map_smul _ _ _).trans (congrArg _ (TotalSpace.mk_injective _ (hB i)))
  have e0 : F' (z, 0) = f₀ z := by
    change F (z, projIcc (0 : ℝ) 1 zero_le_one 0) = f₀ z
    exact (congrArg (fun s => F (z, s)) (projIcc_left _)).trans (hF₀ z)
  have e1 : F' (z, 1) = f₁ z := by
    change F (z, projIcc (0 : ℝ) 1 zero_le_one 1) = f₁ z
    exact (congrArg (fun s => F (z, s)) (projIcc_right _)).trans (hF₁ z)
  exact ⟨(key _ _ (e0 ▸ (h z 0).2)).trans (key _ _ (he₀ z)).symm,
    (key _ _ (e1 ▸ (h z 1).2)).trans (key _ _ (he₁ z)).symm⟩

end FusionFieldTheory
