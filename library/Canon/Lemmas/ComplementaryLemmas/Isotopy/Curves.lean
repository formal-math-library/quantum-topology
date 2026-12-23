import Canon.Lemmas.ComplementaryLemmas.Isotopy.SizedSequence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Instances.Nat

/-!
# Curves in a cofibrant smooth simplicial set

In a cofibrant smooth simplicial set no curve passes through families of vertices of unbounded
dimension: let `x k` be a family of vertices on which `k` functions have independent differentials
somewhere, for every `k`. Then there are curves in the parameter spaces of these families that are
not all restrictions of one family of vertices (`not_cofibrant_of_curves`).

Such curves have to pass through certain finite sets of points (`exists_curve`); smooth functions
with given values at the natural numbers, also depending on parameters, are found in
`exists_contDiff_interpolation`.
-/

open CategoryTheory Opposite Simplicial Limits Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.SmoothCell

/-- Every sequence of smooth functions is given by one smooth function with another argument, for
which the natural numbers are put. -/
theorem exists_contDiff_interpolation {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℕ → V → F)
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) :
    ∃ G : ℝ × V → F, ContDiff ℝ ∞ G ∧ ∀ (k : ℕ) v, G (k, v) = h k v := by
  have ht (p : ℝ × V) : Convex ℝ {v : F | ∀ k : ℕ, p.1 = k → v = h k p.2} := by
    simp only [ofPred_forall]
    exact convex_iInter fun k => convex_iInter fun _ => convex_singleton _
  have hloc (p : ℝ × V) : ∃ U ∈ 𝓝 p, ∃ g : ℝ × V → F, ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, F) ∞ g U ∧
      ∀ y ∈ U, g y ∈ {v : F | ∀ k : ℕ, y.1 = k → v = h k y.2} := by
    by_cases hp : ∃ k : ℕ, p.1 = k
    · obtain ⟨k, hk⟩ := hp
      refine ⟨Prod.fst ⁻¹' Metric.ball (k : ℝ) 1,
        continuous_fst.continuousAt.preimage_mem_nhds (hk ▸ Metric.ball_mem_nhds _ one_pos),
        fun q => h k q.2, ((hh k).comp contDiff_snd).contMDiff.contMDiffOn, fun y hy l hl => ?_⟩
      have hlk : l = k := by
        by_contra hne
        exact (Nat.pairwise_one_le_dist hne).not_gt (Nat.dist_cast_real l k ▸ hl ▸ hy)
      rw [hlk]
    · refine ⟨Prod.fst ⁻¹' (range ((↑) : ℕ → ℝ))ᶜ, ?_, fun _ => 0, contMDiffOn_const,
        fun y hy l hl => (hy ⟨l, hl.symm⟩).elim⟩
      refine continuous_fst.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds ?_ ?_)
      · exact Nat.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
      · rintro ⟨k, hk⟩
        exact hp ⟨k, hk.symm⟩
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × V) (n := ⊤) ht hloc
  exact ⟨G, G.contMDiff.contDiff, fun k v => hG (k, v) k rfl⟩

/-- A point of Euclidean space as a point of the cartesian space. -/
def euclideanPoint (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    (ExtendedSimplex.cartesianSpace k).carrier :=
  ⟨x, trivial⟩

/-- This identification is smooth. -/
theorem contMDiff_euclideanPoint (k : ℕ) : ContMDiff (𝓡 k) (𝓡 k) ∞ (euclideanPoint k) :=
  fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 k) (I' := 𝓡 k) ⊤ _ x).1 contMDiffAt_id

/-- The line as a cartesian space. -/
abbrev realLine : CartesianSpace :=
  ExtendedSimplex.cartesianSpace 1

/-- A finite set of points of a cartesian space lies on a smooth curve. -/
theorem exists_curve {L : CartesianSpace} {T : Set L.carrier} (hT : T.Finite) :
    ∃ γ : realLine ⟶ L, T ⊆ range γ := by
  obtain ⟨e⟩ := L.diffeomorphic
  have : Nonempty L.carrier := ⟨e.symm 0⟩
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.1 hT.countable
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_interpolation (V := ℝ) (fun k _ => e (f k))
    fun _ => contDiff_const
  have hx : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => (x 0, (0 : ℝ)) := by fun_prop
  have hs : ContMDiff (𝓡 1) (𝓡 L.dim) ∞ fun x : realLine.carrier => e.symm (G (x.1 0, 0)) :=
    e.symm.contMDiff.comp (hG.contMDiff.comp (hx.contMDiff.comp contMDiff_subtype_val))
  refine ⟨(⟨_, hs⟩ : C^∞⟮𝓡 1, realLine.carrier; 𝓡 L.dim, L.carrier⟯), fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := hf ht
  refine ⟨euclideanPoint 1 (EuclideanSpace.single 0 (k : ℝ)), ?_⟩
  change e.symm (G (EuclideanSpace.single 0 (k : ℝ) 0, 0)) = f k
  rw [PiLp.single_apply, if_pos rfl, hGf, e.symm_apply_apply]

/-- Let `x k` be families of vertices of a smooth simplicial set on which the first `k` of a
sequence of functions have independent differentials somewhere. If any curves in their parameter
spaces give families of vertices over the line that are restrictions of a single family, then the
smooth simplicial set is not cofibrant. -/
theorem not_cofibrant_of_curves {K : SmoothSSet.{0}} (e : vertices.obj K ⟶ sequences)
    (L : ℕ → CartesianSpace) (x : ∀ k, (vertices.obj K).obj (op (L k)))
    (hx : ∀ k, HasRank k (e.app _ (x k)))
    (hglue : ∀ γ : ∀ k, realLine ⟶ L k, ∃ (M : CartesianSpace) (y : (vertices.obj K).obj (op M))
      (h : ℕ → (realLine ⟶ M)), ∀ k, (vertices.obj K).map (h k).op y =
        (vertices.obj K).map (γ k).op (x k)) :
    ¬ SmoothSSet.cofibrations (initial.to K) := by
  intro hK
  obtain ⟨l, hl⟩ := exists_lift_of_cofibrant hK forgetSize hasLiftingProperty_forgetSize e
  have hseq (L : CartesianSpace) (x : (vertices.obj K).obj (op L)) :
      SizedSequence.seq (l.app _ x) = e.app _ x := by
    rw [← hl]
    rfl
  have hT (k : ℕ) : ∃ γ : realLine ⟶ L k, k ≤ SizedSequence.size (l.app _ (x k)) realLine γ := by
    obtain ⟨T, hT, hT'⟩ := SizedSequence.exists_finite (l.app _ (x k)) (L k) (𝟙 _) k (by
      rw [hseq]
      exact hx k)
    obtain ⟨γ, hγ⟩ := exists_curve hT
    exact ⟨γ, hT' _ γ (by rintro _ ⟨t, ht, rfl⟩; exact hγ ht)⟩
  choose γ hγ using hT
  obtain ⟨M, y, h, hy⟩ := hglue γ
  obtain ⟨N, hN⟩ := SizedSequence.exists_size_le (l.app _ y)
  have hsize {L : CartesianSpace} (z : (vertices.obj K).obj (op L)) (g : realLine ⟶ L) :
      SizedSequence.size (l.app _ ((vertices.obj K).map g.op z)) realLine (𝟙 realLine) =
        SizedSequence.size (l.app _ z) realLine g :=
    congrArg (fun w => SizedSequence.size w realLine (𝟙 realLine))
      (NatTrans.naturality_apply l g.op z)
  have := hN realLine (h (N + 1))
  rw [← hsize, hy, hsize] at this
  exact absurd ((hγ (N + 1)).trans this) (by simp)

/-- The functions `f i (x i)` on Euclidean `k`-space have independent differentials at a point where
the derivatives of the functions `f i` are not zero. -/
theorem hasRank_of_deriv_ne_zero {k : ℕ}
    {s : ℕ → C^∞⟮𝓡 k, (ExtendedSimplex.cartesianSpace k).carrier; 𝓘(ℝ), ℝ⟯} {f : ℕ → ℝ → ℝ}
    {y : ℕ → ℝ} (hs : ∀ (i : Fin k) l, s i l = f i (l.1 i)) (hf : ∀ i, deriv (f i) (y i) ≠ 0) :
    HasRank (M := ExtendedSimplex.cartesianSpace k) k s := by
  let x₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i => y i
  refine ⟨euclideanPoint k x₀, ?_⟩
  have hsmooth : ContMDiff (𝓡 k) 𝓘(ℝ, Fin k → ℝ) ∞
      fun (q : (ExtendedSimplex.cartesianSpace k).carrier) (i : Fin k) => s i q :=
    contMDiff_pi_space.2 fun i => (s i).contMDiff
  have e := mfderiv_comp x₀ ((hsmooth (euclideanPoint k x₀)).mdifferentiableAt (by simp))
    ((contMDiff_euclideanPoint k x₀).mdifferentiableAt (by simp))
  have hd : HasFDerivAt (fun (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) => f i (x i))
      (ContinuousLinearMap.pi fun i => deriv (f i) (y i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) x₀ := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have h := (differentiableAt_of_deriv_ne_zero (hf i)).hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt x₀ (show HasDerivAt (f i) (deriv (f i) (y i)) (x₀ i) from h)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt
  have hcomp : (fun (q : (ExtendedSimplex.cartesianSpace k).carrier) (i : Fin k) => s i q) ∘
      euclideanPoint k = fun (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) => f i (x i) :=
    funext fun x => funext fun i => hs i _
  rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at e
  intro v
  refine ⟨mfderiv (𝓡 k) (𝓡 k) (euclideanPoint k) x₀
    (WithLp.toLp 2 fun i => (deriv (f i) (y i))⁻¹ * v i : EuclideanSpace ℝ (Fin k)), ?_⟩
  refine (DFunLike.congr_fun e _).symm.trans (funext fun i => ?_)
  exact mul_inv_cancel_left₀ (hf i) (v i)

end ComplementaryLemmas.SmoothCell
