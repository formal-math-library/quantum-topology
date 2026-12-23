/-
Linear maps to the fibres given by equivariant families of positive frames.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameSimplex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames

/-!
# Linear maps of equivariant families of positive frames

An equivariant family of positive frames on the oriented orthonormal frames of a manifold is the
same as a continuous family of linear maps of the tangent spaces to the fibres that sends every
positive basis to a positive frame: a tangent vector goes to the combination of the positive frame
of any frame over its point with its coordinates in that frame.

## Main definitions and results

* `FusionFieldTheory.exists_linearMaps_of_equivariant`: the linear maps.
* `FusionFieldTheory.IsFamilyFrames φ o I G J g A`: linear maps that give the graph of a family.
* `FusionFieldTheory.exists_isFamilyFrames`: they exist for a graph given by positive frames.
-/

open Bundle Module Set Function Topology HigherBord
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → OrthonormalFrameB n E}
  {H : Type} [TopologicalSpace H] {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {o : Manifold.Orientation IM M} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] W}
  {Z : Type} [TopologicalSpace Z]

/-- **The linear maps of an equivariant family of positive frames.** See the module's doc. -/
theorem exists_linearMaps_of_equivariant (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    (F : C(EmbeddedFrames o L × Z, PositiveFrame φ))
    (hF : ∀ (g : Matrix.rotationGroup n) z t, F (g • z, t) = g • F (z, t)) :
    ∃ (g : Z × M → X) (A : ∀ q : Z × M, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)),
      Continuous (fun w : Z × TangentBundle IM M =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2)) ∧
      (∀ t m (b : Basis (Fin n) ℝ (TangentSpace IM m)),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m →
        ∃ y : PositiveFrame φ, ∀ i,
          (⟨g (t, m), A (t, m) (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
            ⟨y.proj, y.vec i⟩) ∧
      ∀ z t i (v : TangentSpace IM (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        (⟨g (t, EmbeddedFrames.proj z), A (t, EmbeddedFrames.proj z) v⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨(F (z, t)).proj, (F (z, t)).vec i⟩ := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let : SMul (Matrix.rotationGroup n) (EmbeddedFrames o L) :=
    (inferInstance : MulAction (Matrix.rotationGroup n) (EmbeddedFrames o L)).toSMul
  let T : EmbeddedFrames o L → Z → W → TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
    fun z t w => ⟨(F (z, t)).proj, ∑ i, ⟪z.vec i, w⟫ • (F (z, t)).vec i⟩
  have hTinv : ∀ (γ : Matrix.rotationGroup n) z t w, T (γ • z) t w = T z t w := by
    intro γ z t w
    simp only [T, EmbeddedFrames.vec_smul, sum_inner, real_inner_smul_left]
    rw [hF]
    exact congrArg (TotalSpace.mk _) (PositiveFrame.sum_smul_vec_smul _ _ _)
  choose z₀ hz₀ using fun m => hP.surjective m
  let g : Z × M → X := fun q => (F (z₀ q.2, q.1)).proj
  let A : ∀ q : Z × M, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q) := fun q =>
    { toFun := fun v => ∑ i, ⟪(z₀ q.2).vec i, L q.2 v⟫ • (F (z₀ q.2, q.1)).vec i
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul, ← inner_add_right]
        exact congrArg (fun u => ⟪(z₀ q.2).vec i, u⟫ • _) (map_add (L q.2) v w)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← real_inner_smul_right]
        exact congrArg (fun u => ⟪(z₀ q.2).vec i, u⟫ • _) (map_smul (L q.2) c v) }
  have hT₀ : ∀ z t (v : EuclideanSpace ℝ (Fin n)),
      (⟨g (t, EmbeddedFrames.proj z), A (t, EmbeddedFrames.proj z) v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = T z t (L (EmbeddedFrames.proj z) v) := by
    intro z t v
    obtain ⟨γ, hγ⟩ := hP.exists_smul_eq (hz₀ (EmbeddedFrames.proj z))
    exact (hTinv γ (z₀ (EmbeddedFrames.proj z)) t _).symm.trans (by rw [hγ])
  have hon : ∀ z : EmbeddedFrames o L, Orthonormal ℝ z.vec := fun z => z.2.1
  refine ⟨g, A, ?_, fun t m b hb => ?_, fun z t i v hv => ?_⟩
  · refine continuous_iff_continuousAt.2 fun w₀ => ?_
    have hπ : Continuous fun w : Z × TangentBundle IM M => w.2.1 :=
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
        (TangentSpace IM : M → Type _)).comp continuous_snd
    obtain ⟨c, hc, -⟩ := hP w₀.2.1
    let O : Set (Z × TangentBundle IM M) := (fun w => w.2.1) ⁻¹' c.baseSet
    have hO : IsOpen O := c.open_baseSet.preimage hπ
    let s : O → EmbeddedFrames o L := fun w => c.toOpenPartialHomeomorph.symm (w.1.2.1, 1)
    have hs : ∀ w : O, EmbeddedFrames.proj (s w) = w.1.2.1 := fun w => c.proj_symm_apply' w.2
    have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((hπ.comp continuous_subtype_val).prodMk continuous_const) fun w => c.mem_target.2 w.2
    have hFs : Continuous fun w : O => F (s w, w.1.1) :=
      F.continuous.comp (hsc.prodMk (continuous_fst.comp continuous_subtype_val))
    have hloc : Continuous fun w : O => T (s w) w.1.1 (L w.1.2.1 w.1.2.2) :=
      continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
        (f := fun w : O => (F (s w, w.1.1)).proj) (PositiveFrame.continuous_proj.comp hFs)
        (fun i _ => ((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hsc)).inner
          (hLc.comp (continuous_snd.comp continuous_subtype_val)))
        (fun i _ => (PositiveFrame.continuous_vec i).comp hFs)
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
      (hloc.continuousAt.congr (Filter.Eventually.of_forall fun w => ?_))
    have key : ∀ m (hm : EmbeddedFrames.proj (s w) = m) (v : EuclideanSpace ℝ (Fin n)),
        T (s w) w.1.1 (L m v) =
          (⟨g (w.1.1, m), A (w.1.1, m) v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
      rintro _ rfl v
      exact (hT₀ (s w) w.1.1 v).symm
    exact key _ (hs w) w.1.2.2
  · obtain ⟨β, hβo, hβ⟩ := exists_basis_vec (z₀ m) (hz₀ m)
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => β.repr (b i) j
    have hC : 0 < C.det := by
      have h : C = (β.toMatrix b)ᵀ := by
        ext i j
        simp [C, Basis.toMatrix_apply]
      rw [h, Matrix.det_transpose, ← Basis.det_apply]
      exact EmbeddedFrames.det_pos_of_orientation_eq hβo hb
    obtain ⟨y, hy⟩ := (F (z₀ m, t)).exists_recombine hC
    refine ⟨y, fun i => (congrArg (TotalSpace.mk _) ?_).trans (hy i)⟩
    change ∑ j, ⟪(z₀ m).vec j, L m (b i)⟫ • (F (z₀ m, t)).vec j = _
    refine Finset.sum_congr rfl fun j _ =>
      congrArg (fun c : ℝ => c • (F (z₀ m, t)).vec j) ?_
    have e : L m (b i) = ∑ k, β.repr (b i) k • (z₀ m).vec k := by
      conv_lhs => rw [← β.sum_repr (b i), map_sum]
      simp only [map_smul, hβ]
    exact (congrArg (fun u => ⟪(z₀ m).vec j, u⟫) e).trans
      ((hon (z₀ m)).inner_right_fintype _ j)
  · refine (hT₀ z t v).trans (congrArg (TotalSpace.mk _) ?_)
    rw [hv, Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.1 (hon z) i i, if_pos rfl, one_smul]
    · intro j _ hji
      rw [orthonormal_iff_ite.1 (hon z) j i, if_neg hji, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- Linear maps of the tangent spaces to the fibres, depending continuously on time and the
tangent vector, with positive frames on positive bases, that send the tangent vectors of a family
at its points in the boxes to their values in a graph. -/
def IsFamilyFrames {r l : ℕ} {k : Fin n → ℕ} (φ : Q → OrthonormalFrameB n E)
    (o : Manifold.Orientation IM M) (I : ∀ i, IntSimplex (k i) l)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n)) E n l))
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)) (g : (Fin l → ℝ) × M → X)
    (A : ∀ q, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)) : Prop :=
  (Continuous fun w : (Fin l → ℝ) × TangentBundle IM M =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2)) ∧
  (∀ t m (b : Basis (Fin n) ℝ (TangentSpace IM m)),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m →
    ∃ y : PositiveFrame φ, ∀ i,
      (⟨g (t, m), A (t, m) (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩) ∧
  ∀ t m, (familyPoint J (t, m)).2 ∈ boxFamily I → ∀ v : TangentSpace IM m,
    (((familyPoint J (t, m)).toInf,
        extendZeroProd r n (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) m v)),
      (⟨g (t, m), A (t, m) v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ G

/-- A simplex whose structure is an equivariant family of positive frames has such linear maps. -/
theorem exists_isFamilyFrames {r l : ℕ} {k : Fin n → ℕ} (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    (γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 k l)
    (I : ∀ i, IntSimplex (k i) l) (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (F : C(EmbeddedFrames o L × (Fin l → ℝ), PositiveFrame φ))
    (hF : ∀ (g : Matrix.rotationGroup n) z t, F (g • z, t) = g • F (z, t))
    (hγ : ∀ z t i (v : TangentSpace IM (EmbeddedFrames.proj z)),
      L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      (familyPoint J (t, EmbeddedFrames.proj z)).2 ∈ boxFamily I →
      (((familyPoint J (t, EmbeddedFrames.proj z)).toInf, extendZeroProd r n
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) v)),
        (⟨(F (z, t)).proj, (F (z, t)).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
          γ.1.2 0) :
    ∃ (g : (Fin l → ℝ) × M → X) (A : ∀ q, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)),
      IsFamilyFrames φ o I (γ.1.2 0) J g A := by
  obtain ⟨g, A, hc, hpos, hA⟩ := exists_linearMaps_of_equivariant hL hLc F hF
  refine ⟨g, A, hc, hpos, fun t m hm v => ?_⟩
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  obtain ⟨z, rfl⟩ := hP.surjective m
  obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
  let G : TangentSpace IM (EmbeddedFrames.proj z) →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ) :=
    (extendZeroProd r n).comp (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t)
      (EmbeddedFrames.proj z)).toLinearMap
  have h := γ.sum_smul_mem_graph 0 (u := fun i => G (b i))
    (e := fun i => A (t, EmbeddedFrames.proj z) (b i))
    (fun i => (hA z t i _ (hb i)).symm ▸ hγ z t i _ (hb i) hm) (fun i => b.repr v i)
  have e1 : ∑ i, b.repr v i • G (b i) = G v := by
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul]
  have e2 : ∑ i, b.repr v i • A (t, EmbeddedFrames.proj z) (b i) =
      A (t, EmbeddedFrames.proj z) v :=
    ((map_sum (A (t, EmbeddedFrames.proj z)) (fun i => b.repr v i • b i) _).trans
      (Finset.sum_congr rfl fun i _ => (A (t, EmbeddedFrames.proj z)).map_smul _ _)).symm.trans
        (congrArg (A (t, EmbeddedFrames.proj z)) (b.sum_repr v))
  rw [e1, e2] at h
  exact h

end FusionFieldTheory
