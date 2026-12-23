/-
Framings of surfaces stabilised by one line, for a classifying pair of the rotation group.
-/
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames

/-!
# Framings of stabilised surfaces

Let `e` immerse an oriented closed surface in `ℝ^r × ℝ^2`. A framing of the surface plus a line is
a continuous family of linear maps of `(ℝ^r × ℝ^2) × ℝ` to fibres of the bundle of a classifying
pair that sends every positive basis of a tangent plane, followed by the upward unit vector, to a
positive frame. Framings exist and any two are homotopic through framings: framings correspond to
maps of the orthonormal frames of the surface to the positive frames of the pair that are
equivariant for the rotations of the plane.

## Main definitions and results

* `FusionFieldTheory.IsFraming φ o e g A`: the notion.
* `FusionFieldTheory.exists_isFraming`, `FusionFieldTheory.IsFraming.exists_homotopy`.
-/

open Bundle Module Set Topology
open HigherBord (euclid)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FusionFieldTheory

/-- A rotation of the plane as a rotation of space that fixes the last axis. -/
def stabRotation : Matrix.rotationGroup 2 →* Matrix.rotationGroup 3 where
  toFun g := ⟨⟨(!![g.1.1 0 0, g.1.1 0 1, 0; g.1.1 1 0, g.1.1 1 1, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) ℝ),
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
      have h := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 g.1.2
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      have h11 := congrFun (congrFun h 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11])⟩,
    MonoidHom.mem_ker.2 (by
      have h : (g.1.1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := MonoidHom.mem_ker.1 g.2
      rw [Matrix.det_fin_two] at h
      change Matrix.det (_ : Matrix (Fin 3) (Fin 3) ℝ) = 1
      rw [Matrix.det_fin_three]
      simpa using h)⟩
  map_one' := Subtype.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp))
  map_mul' g h := Subtype.ext (Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))

/-- The rotation of space depends continuously on the rotation of the plane. -/
theorem continuous_stabRotation : Continuous stabRotation := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_matrix fun i j => ?_))
  have h : ∀ a b, Continuous fun g : Matrix.rotationGroup 2 => g.1.1 a b := fun a b =>
    Continuous.matrix_elem (continuous_subtype_val.comp continuous_subtype_val) a b
  fin_cases i <;> fin_cases j <;> simp [stabRotation] <;>
    first | exact h _ _ | exact continuous_const

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {r : ℕ}

/-- The linear maps `A x` to the fibres at `g x` are a framing of the stabilised surface: they
depend continuously on the point, and a positive basis of the tangent plane followed by the unit
vector of the line goes to a positive frame. -/
def IsFraming (φ : Q → OrthonormalFrameB 3 E) (o : Manifold.Orientation (𝓡 2) S)
    (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)) (g : S → X)
    (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)) : Prop :=
  Continuous g ∧
    Continuous (fun z : S × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2)) ∧
    ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
        (⟨g x, A x (![
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 0)), 0),
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
            (b (Fin.cast finrank_euclideanSpace_fin.symm 1)), 0),
          (0, 1)] i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩

/-- The differential of `e` in the Euclidean space. -/
def euclidDeriv (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)) (x : S) :
    TangentSpace (𝓡 2) x →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin 2) :=
  (euclid r 2).toLinearEquiv.toLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap

section Frames

variable {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}

/-- The action of the rotations of the plane on the frames of a surface, found at once. -/
instance : SMul (Matrix.rotationGroup 2) (EmbeddedFrames o (euclidDeriv e)) :=
  (inferInstance : MulAction (Matrix.rotationGroup 2) (EmbeddedFrames o (euclidDeriv e))).toSMul

/-- The two vectors of a frame of the surface and the upward unit vector. -/
def stabVec (z : EmbeddedFrames o (euclidDeriv e)) :
    Fin 3 → ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ :=
  ![((euclid r 2).symm (z.vec 0), 0), ((euclid r 2).symm (z.vec 1), 0), (0, 1)]

/-- The coordinates of a vector in a frame of the surface followed by the upward unit vector. -/
def stabCoord (z : EmbeddedFrames o (euclidDeriv e))
    (v : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) : Fin 3 → ℝ :=
  ![inner ℝ (z.vec 0) (euclid r 2 v.1), inner ℝ (z.vec 1) (euclid r 2 v.1), v.2]

/-- Rotating the frame rotates the coordinates. -/
theorem stabCoord_smul (γ : Matrix.rotationGroup 2) (z : EmbeddedFrames o (euclidDeriv e))
    (v : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) :
    stabCoord (γ • z) v = fun j => ∑ i, (stabRotation γ).1.1 j i * stabCoord z v i := by
  funext j
  fin_cases j <;>
    simp [stabCoord, stabRotation, EmbeddedFrames.vec_smul, Fin.sum_univ_two,
      Fin.sum_univ_three, inner_add_left, real_inner_smul_left]

/-- Rotating the frame rotates its vectors followed by the upward one. -/
theorem stabVec_smul (γ : Matrix.rotationGroup 2) (z : EmbeddedFrames o (euclidDeriv e))
    (j : Fin 3) : stabVec (γ • z) j = ∑ i, (stabRotation γ).1.1 j i • stabVec z i := by
  fin_cases j <;>
    simp [stabVec, stabRotation, EmbeddedFrames.vec_smul, Fin.sum_univ_two, Fin.sum_univ_three,
      map_add, map_smul]

/-- The stabilised frame depends continuously on the frame. -/
theorem continuous_stabVec (j : Fin 3) :
    Continuous fun z : EmbeddedFrames o (euclidDeriv e) => stabVec z j := by
  have h : ∀ i : Fin 2, Continuous fun z : EmbeddedFrames o (euclidDeriv e) =>
      (((euclid r 2).symm (z.vec i), 0) : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) := fun i =>
    ((euclid r 2).symm.continuous.comp
      ((continuous_apply i).comp EmbeddedFrames.continuous_vec)).prodMk continuous_const
  fin_cases j
  exacts [h 0, h 1, continuous_const]

/-- A frame of the surface comes from a positive basis, whose coordinates are the inner products
with the frame. -/
theorem exists_basis_of_frame {x : S} (z : EmbeddedFrames o (euclidDeriv e)) (hz : z.proj = x) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
        (∀ i, euclidDeriv e x (b i) = z.vec i) ∧
        ∀ i u, inner ℝ (z.vec i) (euclidDeriv e x u) = b.repr u i := by
  subst hz
  obtain ⟨hv, b, hb, hbv⟩ := z.2
  refine ⟨b, hb, hbv, fun i u => ?_⟩
  have hu : euclidDeriv e z.proj u = ∑ j, b.repr u j • z.vec j := by
    refine (congrArg (euclidDeriv e z.proj) (b.sum_repr u).symm).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun j _ =>
      (map_smul (euclidDeriv e z.proj) _ _).trans (congrArg _ (hbv j))
  rw [hu]
  exact (show Orthonormal ℝ z.vec from hv).inner_right_fintype _ i

/-- A tangent vector and a height recombine from their coordinates. -/
theorem sum_stabCoord_smul_stabVec {x : S} (z : EmbeddedFrames o (euclidDeriv e))
    (hz : z.proj = x) (u : TangentSpace (𝓡 2) x) (c : ℝ) :
    ∑ i, stabCoord z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c) i • stabVec z i =
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c) := by
  obtain ⟨b, -, hbv, hbi⟩ := exists_basis_of_frame z hz
  let D : TangentSpace (𝓡 2) x →ₗ[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap
  change ∑ i, stabCoord z (D u, c) i • stabVec z i = (D u, c)
  have h : ∀ i, inner ℝ (z.vec i) (euclid r 2 (D u)) = b.repr u i := fun i => hbi i u
  have hs : ∀ i, (euclid r 2).symm (z.vec i) = D (b i) := fun i => by
    rw [← hbv]
    exact (euclid r 2).symm_apply_apply _
  have hD : D u = b.repr u 0 • D (b 0) + b.repr u 1 • D (b 1) := by
    conv_lhs => rw [← b.sum_repr u, map_sum, Fin.sum_univ_two, map_smul, map_smul]
  simp [stabCoord, stabVec, h, hs, Fin.sum_univ_three, ← hD]

variable [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- The orthonormal frames of an immersed surface form a circle bundle. -/
theorem isPrincipalBundle_frames
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x)) :
    IsPrincipalBundle (Matrix.rotationGroup 2)
      (EmbeddedFrames.proj : EmbeddedFrames o (euclidDeriv e) → S) :=
  EmbeddedFrames.isPrincipalBundle_proj (fun x => (euclid r 2).injective.comp (hd x))
    ((euclid r 2).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))).continuous).comp (he.continuous_tangentMap (by simp))))

/-- An equivariant family of positive frames on the frames of the surface descends to a family of
framings. -/
theorem exists_isFraming_of_equivariant
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    {Z : Type} [TopologicalSpace Z] (F : C(EmbeddedFrames o (euclidDeriv e) × Z, PositiveFrame φ))
    (hF : ∀ γ z t, F (γ • z, t) = stabRotation γ • F (z, t)) :
    ∃ (g : Z → S → X) (A : ∀ t x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g t x)),
      Continuous (fun w : Z × S => g w.1 w.2) ∧
      Continuous (fun w : (Z × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) ∧
      (∀ t, IsFraming φ o e (g t) (A t)) ∧
      ∀ z t v, (⟨g t (EmbeddedFrames.proj z), A t (EmbeddedFrames.proj z) v⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨(F (z, t)).proj, ∑ i, stabCoord z v i • (F (z, t)).vec i⟩ := by
  have hP := isPrincipalBundle_frames (o := o) he hd
  let T : EmbeddedFrames o (euclidDeriv e) → Z → ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E :=
    fun z t v => ⟨(F (z, t)).proj, ∑ i, stabCoord z v i • (F (z, t)).vec i⟩
  have hTinv : ∀ (γ : Matrix.rotationGroup 2) z t v, T (γ • z) t v = T z t v := by
    intro γ z t v
    simp only [T, stabCoord_smul]
    rw [hF]
    exact congrArg (TotalSpace.mk _) (PositiveFrame.sum_smul_vec_smul _ _ _)
  choose z₀ hz₀ using fun m => hP.surjective m
  let g : Z → S → X := fun t x => (F (z₀ x, t)).proj
  let A : ∀ t x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g t x) := fun t x =>
    { toFun := fun v => ∑ i, stabCoord (z₀ x) v i • (F (z₀ x, t)).vec i
      map_add' := fun v w => by
        simp [stabCoord, Fin.sum_univ_three, inner_add_right, add_smul]
        abel
      map_smul' := fun c v => by
        simp [stabCoord, Fin.sum_univ_three, real_inner_smul_right, mul_smul] }
  have hT₀ : ∀ z t v, (⟨g t (EmbeddedFrames.proj z), A t (EmbeddedFrames.proj z) v⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = T z t v := fun z t v => by
    obtain ⟨γ, hγ⟩ := hP.exists_smul_eq (hz₀ (EmbeddedFrames.proj z))
    exact (hTinv γ (z₀ (EmbeddedFrames.proj z)) t v).symm.trans (by rw [hγ])
  have hA : Continuous (fun w : (Z × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    obtain ⟨c, hc, -⟩ := hP w₀.1.2
    let O : Set ((Z × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ)) :=
      (fun w => w.1.2) ⁻¹' c.baseSet
    have hO : IsOpen O := c.open_baseSet.preimage (continuous_snd.comp continuous_fst)
    let s : O → EmbeddedFrames o (euclidDeriv e) :=
      fun w => c.toOpenPartialHomeomorph.symm (w.1.1.2, 1)
    have hs : ∀ w : O, EmbeddedFrames.proj (s w) = w.1.1.2 := fun w => c.proj_symm_apply' w.2
    have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)
      fun w => c.mem_target.2 w.2
    have hFs : Continuous fun w : O => F (s w, w.1.1.1) := F.continuous.comp
      (hsc.prodMk (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
    have hcoord : ∀ i, Continuous fun w : O => stabCoord (s w) w.1.2 i := by
      have hv : ∀ j : Fin 2, Continuous fun w : O => (s w).vec j := fun j =>
        (continuous_apply j).comp (EmbeddedFrames.continuous_vec.comp hsc)
      have hw : Continuous fun w : O => w.1.2 := continuous_snd.comp continuous_subtype_val
      intro i
      fin_cases i
      exacts [(hv 0).inner ((euclid r 2).continuous.comp (continuous_fst.comp hw)),
        (hv 1).inner ((euclid r 2).continuous.comp (continuous_fst.comp hw)),
        continuous_snd.comp hw]
    have hloc : Continuous fun w : O => T (s w) w.1.1.1 w.1.2 :=
      continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 3)) (E := E) Finset.univ
        (f := fun w : O => (F (s w, w.1.1.1)).proj)
        (PositiveFrame.continuous_proj.comp hFs) (fun i _ => hcoord i)
        (fun i _ => (PositiveFrame.continuous_vec i).comp hFs)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
      (hloc.continuousAt.congr (Filter.Eventually.of_forall fun w => ?_))
    exact (hT₀ (s w) w.1.1.1 w.1.2).symm.trans (congrArg
      (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1.1.1 x) (A w.1.1.1 x w.1.2))
      (hs w))
  have hg : Continuous fun w : Z × S => g w.1 w.2 :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp
      (hA.comp (continuous_id.prodMk (continuous_const (y := 0))))
  refine ⟨g, A, hg, hA, fun t => ⟨hg.comp (continuous_const.prodMk continuous_id),
    hA.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd), fun x b hb => ?_⟩,
    hT₀⟩
  obtain ⟨β, hβ, -, hβi⟩ := exists_basis_of_frame (z₀ x) (hz₀ x)
  let b' := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
  have hb' : (b'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
    rw [← hb]
    congr 1
    ext i
    simp [b']
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => β.repr (b' i) j
  have hC : 0 < C.det := by
    have h : C = (β.toMatrix b')ᵀ := by
      ext i j
      simp [C, Basis.toMatrix_apply]
    rw [h, Matrix.det_transpose, ← Basis.det_apply]
    exact EmbeddedFrames.det_pos_of_orientation_eq hβ hb'
  obtain ⟨y, hy⟩ := (F (z₀ x, t)).exists_recombine
    (D := !![C 0 0, C 0 1, 0; C 1 0, C 1 1, 0; 0, 0, 1]) (by
      rw [Matrix.det_fin_three]
      rw [Matrix.det_fin_two] at hC
      simpa using hC)
  refine ⟨y, fun i => (congrArg (TotalSpace.mk (g t x)) ?_).trans (hy i)⟩
  have hi : ∀ k i, inner ℝ ((z₀ x).vec i)
      (euclid r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x (b' k))) = C k i :=
    fun k i => hβi i (b' k)
  have hb0 : b' 0 = b (Fin.cast finrank_euclideanSpace_fin.symm 0) := by simp [b']
  have hb1 : b' 1 = b (Fin.cast finrank_euclideanSpace_fin.symm 1) := by simp [b']
  change ∑ j, stabCoord (z₀ x) _ j • _ = _
  rw [← hb0, ← hb1]
  have h0 : ∀ i, inner ℝ ((z₀ x).vec i) (euclid r 2 0) = 0 := by simp
  fin_cases i <;> simp [stabCoord, Fin.sum_univ_three, hi]
  exact congrArg₂ (fun a b : ℝ => a • (F (z₀ x, t)).vec 0 + b • (F (z₀ x, t)).vec 1)
    (h0 0) (h0 1) |>.trans (by simp)

omit [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- A framing gives positive frames on the frames of the surface, equivariantly. -/
theorem IsFraming.exists_equivariant {g : S → X}
    {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)} (h : IsFraming φ o e g A) :
    ∃ f : C(EmbeddedFrames o (euclidDeriv e), PositiveFrame φ),
      (∀ γ z, f (γ • z) = stabRotation γ • f z) ∧
      ∀ z v, (⟨(f z).proj, ∑ i, stabCoord z v i • (f z).vec i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g z.proj, A z.proj (∑ i, stabCoord z v i • stabVec z i)⟩ := by
  have hmem : ∀ z : EmbeddedFrames o (euclidDeriv e), ∃ (q : Q) (C : Matrix (Fin 3) (Fin 3) ℝ),
      0 < C.det ∧ ∀ i, (⟨g z.proj, A z.proj (stabVec z i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(φ q).proj, ∑ j, C i j • (φ q).basis j⟩ := by
    intro z
    obtain ⟨b, hb, hbv, -⟩ := exists_basis_of_frame z rfl
    obtain ⟨y, hy⟩ := h.2.2 z.proj _ hb
    obtain ⟨q, C, hC, hq⟩ := y.exists_coord
    refine ⟨q, C, hC, fun i => Eq.trans ?_ ((hy i).trans (hq i))⟩
    have hs : ∀ k, (euclid r 2).symm (z.vec k) =
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e z.proj (b k) := fun k => by
      rw [← hbv]
      exact (euclid r 2).symm_apply_apply _
    simp [stabVec, hs, Basis.reindex_apply]
    rfl
  refine ⟨⟨fun z => ⟨g z.proj, fun i => A z.proj (stabVec z i), hmem z⟩,
    PositiveFrame.isInducing_toProd.continuous_iff.2
      ((h.1.comp EmbeddedFrames.continuous_proj).prodMk (continuous_pi fun i =>
        h.2.1.comp (EmbeddedFrames.continuous_proj.prodMk (continuous_stabVec i))))⟩,
    fun γ z => PositiveFrame.ext_totalSpace rfl fun j => congrArg (TotalSpace.mk _) ?_,
    fun z v => congrArg (TotalSpace.mk _) ?_⟩
  · change A z.proj (stabVec (γ • z) j) = ∑ i, (stabRotation γ).1.1 j i • A z.proj (stabVec z i)
    rw [stabVec_smul, map_sum]
    simp
  · rw [map_sum]
    simp

end Frames

/-- The charts of a surface, in coordinates. -/
theorem exists_chart_fin {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (x : S) :
    ∃ c : OpenPartialHomeomorph S (Fin 2 → ℝ), x ∈ c.source :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph, mem_chart_source _ x⟩

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [T2Space S] [CompactSpace S]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
  (o : Manifold.Orientation (𝓡 2) S) {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
  (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))

include hφ he hd in
/-- **Framings exist.** -/
theorem exists_isFraming :
    ∃ (g : S → X) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)),
      IsFraming φ o e g A := by
  let : MulAction (Matrix.rotationGroup 2) (PositiveFrame φ) := MulAction.compHom _ stabRotation
  have : ContinuousSMul (Matrix.rotationGroup 2) (PositiveFrame φ) :=
    ⟨(continuous_stabRotation.comp continuous_fst).smul continuous_snd⟩
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  obtain ⟨f, hf⟩ := exists_continuousMap_smul_of_subsingleton_homotopyGroup
    (isPrincipalBundle_frames (o := o) he hd) exists_chart_fin
    (PositiveFrame.subsingleton_homotopyGroup hφ)
  obtain ⟨g, A, -, -, hA, -⟩ := exists_isFraming_of_equivariant (Z := ℝ) he hd
    (f.comp ContinuousMap.fst) fun γ z _ => hf γ z
  exact ⟨g 0, A 0, hA 0⟩

include hφ he hd in
/-- **Any two framings are homotopic through framings**; they agree with the given ones on the
tangent planes and the line at the times zero and one. -/
theorem IsFraming.exists_homotopy {g₀ g₁ : S → X}
    {A₀ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g₀ x)}
    {A₁ : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g₁ x)}
    (h₀ : IsFraming φ o e g₀ A₀) (h₁ : IsFraming φ o e g₁ A₁) :
    ∃ (g : ℝ → S → X) (A : ∀ t x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g t x)),
      Continuous (fun z : ℝ × S => g z.1 z.2) ∧
      Continuous (fun z : (ℝ × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1.1 z.1.2) (A z.1.1 z.1.2 z.2)) ∧
      (∀ t, IsFraming φ o e (g t) (A t)) ∧
      ∀ x (u : TangentSpace (𝓡 2) x) (c : ℝ),
        (⟨g 0 x, A 0 x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨g₀ x, A₀ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ ∧
        (⟨g 1 x, A 1 x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨g₁ x, A₁ x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c)⟩ := by
  let : MulAction (Matrix.rotationGroup 2) (PositiveFrame φ) := MulAction.compHom _ stabRotation
  have : ContinuousSMul (Matrix.rotationGroup 2) (PositiveFrame φ) :=
    ⟨(continuous_stabRotation.comp continuous_fst).smul continuous_snd⟩
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  have hP := isPrincipalBundle_frames (o := o) he hd
  obtain ⟨f₀, hf₀, hT₀⟩ := h₀.exists_equivariant
  obtain ⟨f₁, hf₁, hT₁⟩ := h₁.exists_equivariant
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_equivariant_homotopy hP exists_chart_fin
    (PositiveFrame.subsingleton_homotopyGroup hφ) f₀ f₁ hf₀ hf₁
  obtain ⟨g, A, hg, hA, hfr, hgA⟩ := exists_isFraming_of_equivariant he hd
    ⟨fun w => F (w.1, Set.projIcc 0 1 zero_le_one w.2), F.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))⟩
    fun γ z t => hF γ z _
  refine ⟨g, A, hg, hA, hfr, fun x u c => ?_⟩
  obtain ⟨z, rfl⟩ := hP.surjective x
  have hsum := sum_stabCoord_smul_stabVec z rfl u c
  have key : ∀ (t : ℝ) (f : C(EmbeddedFrames o (euclidDeriv e), PositiveFrame φ))
      (g' : S → X) (A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' x)),
      (∀ v, (⟨(f z).proj, ∑ i, stabCoord z v i • (f z).vec i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' z.proj, A' z.proj (∑ i, stabCoord z v i • stabVec z i)⟩) →
      F (z, Set.projIcc 0 1 zero_le_one t) = f z → ∀ v,
      (⟨g t z.proj, A t z.proj v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' z.proj, A' z.proj (∑ i, stabCoord z v i • stabVec z i)⟩ :=
    fun t f g' A' hT h v => ((hgA z t v).trans (congrArg (fun y : PositiveFrame φ =>
      (⟨y.proj, ∑ i, stabCoord z v i • y.vec i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) h)).trans (hT v)
  exact ⟨(key 0 f₀ g₀ A₀ (hT₀ z) ((congrArg (fun t => F (z, t))
      (Set.projIcc_left zero_le_one)).trans (hF₀ z)) _).trans
        (congrArg (TotalSpace.mk _) (congrArg (A₀ z.proj) hsum)),
    (key 1 f₁ g₁ A₁ (hT₁ z) ((congrArg (fun t => F (z, t))
      (Set.projIcc_right zero_le_one)).trans (hF₁ z)) _).trans
        (congrArg (TotalSpace.mk _) (congrArg (A₁ z.proj) hsum))⟩

end FusionFieldTheory
