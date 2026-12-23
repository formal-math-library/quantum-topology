/-
Structured simplices given by families of embeddings and of positive frames.
-/
import Canon.Bordism.Higher.ClosedManifold
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyBordism
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity
import Canon.Lemmas.Manifold.InteriorChart

/-!
# Structured simplices from families of positive frames

Let an oriented compact manifold `M` have its tangent spaces embedded by `L` in an inner product
space `W`, so that its oriented orthonormal frames form a principal `SO(n)`-bundle. A structure on
a family of embeddings of `M` whose differentials factor through `L` is the same as an equivariant
family of positive frames of the classifying pair on these frames: every closed oriented manifold
reads off one, and every such family is the structure of a simplex. The graph of a structured
simplex is determined by its values at one basis of each vertical tangent space.

## Main results

* `FusionFieldTheory.exists_positiveFrames_of_isEmbedding`: the frames of a closed oriented
  manifold.
* `FusionFieldTheory.exists_strSimplex_positiveFrames`: the structure of a family.
* `FusionFieldTheory.exists_tuple_positiveFrames`: the simplex of a family.
* `FusionFieldTheory.graph_eq_of_forall_mem`: graphs agreeing on bases are equal.
-/

open Bundle Module Set Function Filter Topology CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n l : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Two tuples of one entry with the same points agree when over each point they agree on `n`
linearly independent vectors. -/
theorem graph_eq_of_forall_mem {k k' : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 k l)
    (p' : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 k' l)
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p'.1.2 0))
    (h : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0),
      ∃ u : Fin n → (ℕ → ℝ) × (Fin n → ℝ), LinearIndependent ℝ u ∧
        ∀ i, ∃ e, ((y, u i), e) ∈ p.1.2 0 ∧ ((y, u i), e) ∈ p'.1.2 0) :
    p.1.2 0 = p'.1.2 0 := by
  suffices key : ∀ {y : TotalInf n l}, y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) →
      ∀ w e, ((y, w), e) ∈ p.1.2 0 ↔ ((y, w), e) ∈ p'.1.2 0 by
    ext ⟨⟨y, w⟩, e⟩
    refine ⟨fun hz => (key ⟨_, hz, rfl⟩ w e).1 hz, fun hz => (key ?_ w e).2 hz⟩
    exact hsupp.ge ⟨_, hz, rfl⟩
  intro y hy w e
  obtain ⟨u, hu, he⟩ := h y hy
  obtain ⟨x, V, T, hG⟩ := p.exists_linearEquiv_graph 0 hy
  obtain ⟨x', V', T', hG'⟩ := p'.exists_linearEquiv_graph 0 (hsupp.le hy)
  choose a ha ha' using he
  have hxe : x = x' := by
    obtain ⟨_, h1⟩ := (hG _ _).1 (ha 0)
    obtain ⟨_, h2⟩ := (hG' _ _).1 (ha' 0)
    exact congrArg TotalSpace.proj (h1.symm.trans h2)
  subst hxe
  have hfd : FiniteDimensional ℝ (E x) :=
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) E x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ E x)).symm.toLinearEquiv.finiteDimensional
  have hfin : finrank ℝ (E x) = n := by
    rw [LinearEquiv.finrank_eq ((trivializationAt (EuclideanSpace ℝ (Fin n)) E x
      ).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt _ E x)).toLinearEquiv]
    exact finrank_euclideanSpace_fin
  have hspan : ∀ (V : Submodule ℝ ((ℕ → ℝ) × (Fin n → ℝ))) (T : V ≃ₗ[ℝ] E x),
      (∀ i, u i ∈ V) → Submodule.span ℝ (range u) = V := by
    intro V T hV
    have : FiniteDimensional ℝ V := T.symm.finiteDimensional
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hV)) ?_
    rw [finrank_span_eq_card hu, T.finrank_eq, hfin, Fintype.card_fin]
  have hV : ∀ i, u i ∈ V := fun i => ((hG _ _).1 (ha i)).1
  have hV' : ∀ i, u i ∈ V' := fun i => ((hG' _ _).1 (ha' i)).1
  obtain rfl : V = V' := (hspan V T hV).symm.trans (hspan V' T' hV')
  have hT : T = T' := by
    refine LinearEquiv.toLinearMap_injective ?_
    let b : Basis (Fin n) ℝ V := (Basis.span hu).map (LinearEquiv.ofEq _ _ (hspan V T hV))
    refine b.ext fun i => ?_
    have hb : b i = ⟨u i, hV i⟩ := Subtype.ext (by simp [b, Basis.span_apply])
    obtain ⟨_, h1⟩ := (hG _ _).1 (ha i)
    obtain ⟨_, h2⟩ := (hG' _ _).1 (ha' i)
    rw [hb]
    exact TotalSpace.mk_inj.1 (h1.symm.trans h2)
  rw [hG, hG', hT]

section Family

variable {H : Type} [TopologicalSpace H] {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold IM ∞ M] {o : Manifold.Orientation IM M}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] W}
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → OrthonormalFrameB n E}

omit [NeZero n] in
/-- The basis of tangent vectors under a frame. -/
theorem exists_basis_vec (z : EmbeddedFrames o L) {m : M} (hm : EmbeddedFrames.proj z = m) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace IM m),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, L m (b i) = EmbeddedFrames.vec z i := by
  subst hm
  exact z.2.2

/-- The basis of the fibre that a positive frame is. -/
def positiveBasis (y : PositiveFrame φ) : Basis (Fin n) ℝ (E y.proj) :=
  basisOfLinearIndependentOfCardEqFinrank y.linearIndependent_vec (by
    obtain ⟨x, b, q, C, -, hb⟩ := y
    obtain rfl : x = (φ q).proj := congrArg TotalSpace.proj (hb 0)
    exact (finrank_eq_card_basis (φ q).basis.toBasis).symm)

omit [TopologicalSpace Q] in
/-- The basis consists of the vectors. -/
theorem positiveBasis_apply (y : PositiveFrame φ) (i : Fin n) : positiveBasis y i = y.vec i := by
  simp [positiveBasis]

variable [CompactSpace M]

omit [TopologicalSpace Q] [CompactSpace M] in
/-- **The structure of a family of positive frames.** Let a simplex of embedded bordisms consist of
the points in its boxes of the embedded family `J`. An equivariant
family of positive frames on the frames of `M` is the structure of a simplex over it, which sends
the differential of `J` at a vector with the value of a frame under `L` to the vector of the
positive frame. -/
theorem exists_strSimplex_positiveFrames [FiniteDimensional ℝ W] {r : ℕ} {k : Fin n → ℕ}
    (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2) (τ : PBordSimplex r n n k l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hτM : τ.M = familyPoint J '' {q | (familyPoint J q).2 ∈ boxFamily τ.I})
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hemb : IsEmbedding (familyPoint J))
    (hvert : ∀ p, (familyPoint J p).2 ∈ boxFamily τ.I →
      verticalSpace τ.M (familyPoint J p) = LinearMap.range
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J p.1) p.2).toLinearMap)
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (F : C(EmbeddedFrames o L × (Fin l → ℝ), PositiveFrame φ))
    (hF : ∀ (g : Matrix.rotationGroup n) z t, F (g • z, t) = g • F (z, t)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l, σ.I = τ.I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E σ.graphInf =
        (fun q => (familyPoint J q).toInf) '' {q | (familyPoint J q).2 ∈ boxFamily τ.I} ∧
      ∀ z t i (v : TangentSpace IM (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        (familyPoint J (t, EmbeddedFrames.proj z)).2 ∈ boxFamily τ.I →
        (((familyPoint J (t, EmbeddedFrames.proj z)).toInf, extendZeroProd r n
          (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) v)),
        (⟨(F (z, t)).proj, (F (z, t)).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
          σ.graphInf := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  choose z₀ hz₀ using fun m => hP.surjective m
  choose b₀ hb₀o hb₀ using fun m => exists_basis_vec (z₀ m) (hz₀ m)
  -- the map of the tangent space at a time
  let S : ∀ p : (Fin l → ℝ) × M, TangentSpace IM p.2 ≃ₗ[ℝ] E (F (z₀ p.2, p.1)).proj :=
    fun p => (b₀ p.2).equiv (positiveBasis (F (z₀ p.2, p.1))) (Equiv.refl _)
  have hS : ∀ z t x, EmbeddedFrames.proj z = x → ∀ b : Fin n → TangentSpace IM x,
      (∀ i, L x (b i) = EmbeddedFrames.vec z i) → ∀ i,
        (⟨(F (z₀ x, t)).proj, S (t, x) (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(F (z, t)).proj, (F (z, t)).vec i⟩ := by
    intro z t x hzx b hb i
    obtain ⟨g, rfl⟩ := hP.exists_smul_eq ((hz₀ x).trans hzx.symm)
    rw [hF]
    refine congrArg (TotalSpace.mk _) ?_
    have hbi : b i = ∑ j, g.1.1 i j • b₀ x j := hL x (by
      rw [hb, EmbeddedFrames.vec_smul, map_sum]
      simp only [map_smul, hb₀])
    rw [hbi, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, Basis.equiv_apply, positiveBasis_apply]
      rfl
  let B : Set ((Fin l → ℝ) × M) := {q | (familyPoint J q).2 ∈ boxFamily τ.I}
  let φ' : B ≃ₜ τ.M := (hemb.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, hτM]))
  let at' : τ.M → (Fin l → ℝ) × M := fun y => (φ'.symm y).1
  have hat : ∀ y, (familyPoint J (at' y)).2 ∈ boxFamily τ.I := fun y => (φ'.symm y).2
  have hφ' : ∀ y : τ.M, familyPoint J (at' y) = y := fun y =>
    congrArg Subtype.val (φ'.apply_symm_apply y)
  obtain ⟨D, hDv, hD, hvD⟩ : ∃ D : (Fin l → ℝ) × M → EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (Fin r → ℝ) × (Fin n → ℝ),
      (∀ p v, D p v = mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J p.1) p.2 v) ∧
      (∀ p, Injective (D p)) ∧
      ∀ p, (familyPoint J p).2 ∈ boxFamily τ.I →
        verticalSpace τ.M (familyPoint J p) = LinearMap.range (D p) :=
    ⟨fun p => (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J p.1) p.2).toLinearMap,
      fun _ _ => rfl, fun p => hd p.1 p.2, hvert⟩
  let base : τ.M → X := fun y => (F (z₀ (at' y).2, (at' y).1)).proj
  let triv : ∀ y : τ.M, verticalSpace τ.M (y : Total r n l) ≃ₗ[ℝ] E (base y) := fun y =>
    ((LinearEquiv.ofEq _ _ ((congrArg (verticalSpace τ.M) (hφ' y)).symm.trans
      (hvD _ (hat y)))).trans
      (LinearEquiv.ofInjective (D (at' y)) (hD _)).symm).trans (S (at' y))
  have htriv : ∀ (y : τ.M) (u : verticalSpace τ.M (y : Total r n l)) (v : EuclideanSpace ℝ (Fin n)),
      D (at' y) v = u → triv y u = S (at' y) v := fun y u v h => by
    refine congrArg (S (at' y)) ?_
    exact (LinearEquiv.ofInjective (D (at' y)) (hD _)).symm_apply_eq.2 (Subtype.ext h.symm)
  -- continuity, in a local frame
  have hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (base ⟨q.1.1, q.2.1⟩)
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    let pt : verticalBundle τ.M → (Fin l → ℝ) × M := fun q => at' ⟨q.1.1, q.2.1⟩
    have hpt : Continuous pt := (continuous_subtype_val.comp φ'.symm.continuous).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    obtain ⟨c, hc, -⟩ := hP (pt q₀).2
    let O₁ : Set (verticalBundle τ.M) := (fun q => (pt q).2) ⁻¹' c.baseSet
    have hO₁ : IsOpen O₁ := c.open_baseSet.preimage (continuous_snd.comp hpt)
    let z : O₁ → EmbeddedFrames o L := fun q => c.toOpenPartialHomeomorph.symm ((pt q.1).2, 1)
    have hz : ∀ q : O₁, EmbeddedFrames.proj (z q) = (pt q.1).2 := fun q => c.proj_symm_apply' q.2
    have hzc : Continuous z := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((continuous_snd.comp (hpt.comp continuous_subtype_val)).prodMk continuous_const)
      fun q => c.mem_target.2 q.2
    choose b hbo hb using fun q : O₁ => exists_basis_vec (z q) (hz q)
    let u : O₁ → Fin n → (Fin r → ℝ) × (Fin n → ℝ) := fun q i => D (pt q.1) (b q i)
    have huc : ∀ i, Continuous fun q => u q i := fun i => by
      refine ((continuous_mfderiv_family (hJ.of_le (by simp))).comp
        ((continuous_fst.comp (hpt.comp continuous_subtype_val)).prodMk
          (continuous_mk_of_comp_injective hL hLc
            (continuous_snd.comp (hpt.comp continuous_subtype_val)) (v := fun q => b q i)
            (((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hzc)).congr
              fun q => (hb q i).symm)))).congr fun q => ?_
      exact (hDv (pt q.1) (b q i)).symm
    have huD : ∀ q i, D (pt q.1) (b q i) = u q i := fun _ _ => rfl
    let U : O₁ → (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun q =>
      ∑ i, (ContinuousLinearMap.proj i).smulRight (u q i)
    have hU : ∀ q a, U q a = ∑ i, a i • u q i := fun q a => by simp [U]
    have hUinj : ∀ q, Injective (U q) := by
      intro q a a' h
      rw [hU, hU] at h
      have hli : LinearIndependent ℝ (u q) := by
        rw [← show D (pt q.1) ∘ b q = u q from funext (huD q)]
        exact (b q).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hD _))
      exact funext ((Fintype.linearIndependent_iffₛ.1 hli) a a' h)
    let q₁ : O₁ := ⟨q₀, hc⟩
    obtain ⟨ρ, hρ⟩ := (U q₁).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hUinj q₁))
    let ρc : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap ρ
    let N : O₁ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun q => ρc.comp (U q)
    have hN : Continuous N := continuous_clm_apply.2 fun a => by
      simp only [N, ContinuousLinearMap.comp_apply, hU]
      exact ρc.continuous.comp (continuous_finsetSum _ fun i _ => (huc i).const_smul (a i))
    have hN1 : N q₁ = 1 := ContinuousLinearMap.ext fun a => LinearMap.congr_fun hρ a
    have hopen : IsOpen (N ⁻¹' {f | IsUnit f}) := Units.isOpen.preimage hN
    let O₂ : Set O₁ := N ⁻¹' {f | IsUnit f}
    have hq₂ : q₁ ∈ O₂ := by
      change IsUnit (N q₁)
      rw [hN1]
      exact isUnit_one
    let cf : O₂ → Fin n → ℝ := fun q => Ring.inverse (N q.1) (ρc q.1.1.1.2)
    have hcf : Continuous cf := by
      refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun q => ?_)
        (ρc.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))))
      obtain ⟨v, hv⟩ : IsUnit (N q.1) := q.2
      exact ContinuousAt.comp (g := Ring.inverse) (hv ▸ NormedRing.inverse_continuousAt v)
        (hN.comp continuous_subtype_val).continuousAt
    have hval : ∀ q : O₂, (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (base ⟨q.1.1.1.1, q.1.1.2.1⟩)
        (triv ⟨q.1.1.1.1, q.1.1.2.1⟩ ⟨q.1.1.1.2, q.1.1.2.2⟩)) =
        ⟨base ⟨q.1.1.1.1, q.1.1.2.1⟩, ∑ i, cf q i • S (pt q.1.1) (b q.1 i)⟩ := by
      intro q
      have hw : q.1.1.1.2 ∈ LinearMap.range (D (pt q.1.1)) :=
        ((congrArg (verticalSpace τ.M) (hφ' ⟨q.1.1.1.1, q.1.1.2.1⟩)).symm.trans
          (hvD _ (hat _))).le
          q.1.1.2.2
      obtain ⟨v, hv⟩ := hw
      let bq : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b q.1
      have hbq : ∀ i, D (pt q.1.1) (bq i) = u q.1 i := huD q.1
      have hrep : q.1.1.1.2 = U q.1 (bq.equivFun v) := by
        rw [hU, ← hv]
        conv_lhs => rw [← bq.sum_equivFun v, map_sum]
        simp only [map_smul, hbq]
      have hcq : cf q = bq.equivFun v := by
        change Ring.inverse (N q.1) (ρc q.1.1.1.2) = _
        rw [hrep]
        exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ q.2) (bq.equivFun v)
      refine congrArg (TotalSpace.mk _) ((htriv _ _ v hv).trans ?_)
      exact ((congrArg (S (pt q.1.1)) (bq.sum_equivFun v)).symm.trans (map_sum _ _ _)).trans
        (Finset.sum_congr rfl fun i _ =>
          (map_smul _ _ _).trans (congrArg (· • _) (congrFun hcq i).symm))
    refine (hO₁.isOpenEmbedding_subtypeVal.continuousAt_iff (x := q₁)).1 ?_
    refine (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨q₁, hq₂⟩ : O₂))).1 ?_
    refine (Continuous.congr ?_ fun q => (hval q).symm).continuousAt
    have hSb : ∀ i, Continuous fun q : O₂ => (⟨base ⟨q.1.1.1.1, q.1.1.2.1⟩,
        S (pt q.1.1) (b q.1 i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := fun i =>
      ((PositiveFrame.continuous_vec i).comp (F.continuous.comp
        ((hzc.comp continuous_subtype_val).prodMk (continuous_fst.comp (hpt.comp
          (continuous_subtype_val.comp continuous_subtype_val)))))).congr fun q =>
        (hS (z q.1) (pt q.1.1).1 _ (hz q.1) (b q.1) (hb q.1) i).symm
    exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hSb 0))
      (fun i _ => (continuous_apply i).comp hcf) (fun i _ => hSb i)
  have hbase : Continuous base := by
    have h0 : Continuous fun y : τ.M => (⟨((y : Total r n l), 0), y.2, Submodule.zero_mem _⟩ :
        verticalBundle τ.M) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hcont.comp h0))
  let σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l :=
    StrSimplex.ofContinuous τ base hbase triv hcont
  refine ⟨σ, rfl, ?_, fun z t i v hv hbox => ?_⟩
  · refine σ.image_graphInf.trans ?_
    change Total.toInf '' τ.M = _
    rw [hτM, image_image]
  · obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
    obtain rfl : v = b i := hL _ (hv.trans (hb i).symm)
    have hy : familyPoint J (t, EmbeddedFrames.proj z) ∈ τ.M := hτM.ge (mem_image_of_mem _ hbox)
    let w : (Fin r → ℝ) × (Fin n → ℝ) :=
      mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) (b i)
    have hu : w ∈
        verticalSpace τ.M (familyPoint J (t, EmbeddedFrames.proj z)) := by
      rw [hvD _ hbox]
      exact ⟨b i, hDv (t, EmbeddedFrames.proj z) (b i)⟩
    refine ⟨⟨(familyPoint J (t, EmbeddedFrames.proj z), w), hy, hu⟩,
      Prod.ext rfl ?_⟩
    have hp : at' ⟨_, hy⟩ = (t, EmbeddedFrames.proj z) :=
      congrArg Subtype.val (φ'.symm_apply_apply ⟨(t, EmbeddedFrames.proj z), hbox⟩)
    refine Eq.trans ?_ (hS z t _ rfl b hb i)
    change (⟨(F (z₀ (at' ⟨_, hy⟩).2, (at' ⟨_, hy⟩).1)).proj, triv ⟨_, hy⟩ ⟨_, hu⟩⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
    rw [htriv ⟨_, hy⟩ ⟨_, hu⟩ (b i) (by rw [hp]; exact hDv (t, EmbeddedFrames.proj z) (b i))]
    exact congrArg (fun p : (Fin l → ℝ) × M => (⟨(F (z₀ p.2, p.1)).proj, S p (b i)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) hp

omit [TopologicalSpace Q] in
/-- **The simplex of a family of embeddings and positive frames.** Let `J` be a bounded family of
embeddings with the boundary outside the boxes, submersive at the cuts, and `F` an equivariant
family of positive frames on the frames of `M`. Some simplex of structured bordisms consists of
the points of `J` in the boxes and sends the differential of `J` at a vector with the value of a
frame under `L` to the vector of the positive frame of `F`. -/
theorem exists_tuple_positiveFrames [FiniteDimensional ℝ W] {r : ℕ} (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hinj : ∀ t, Injective (J t))
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hbdry : ∀ q : (Fin l → ℝ) × M, IM.IsBoundaryPoint q.2 →
      (familyPoint J q).2 ∉ boxFamily I)
    (hcut : ∀ t x, (familyPoint J (t, x)).2 ∈ boxFamily I → ∀ i j,
      (I i).a j (timePoint t) ≤ (J t x).2 i → (J t x).2 i ≤ (I i).b j (timePoint t) →
      ∀ w : Fin n → ℝ, ∃ v : TangentSpace IM x, ∀ i', i ≤ i' →
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x v).2 i' = w i')
    (F : C(EmbeddedFrames o L × (Fin l → ℝ), PositiveFrame φ))
    (hF : ∀ (g : Matrix.rotationGroup n) z t, F (g • z, t) = g • F (z, t)) :
    ∃ γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K l,
      γ.1.1 = I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
        (fun q => (familyPoint J q).toInf) '' {q | (familyPoint J q).2 ∈ boxFamily I} ∧
      ∀ z t i (v : TangentSpace IM (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        (familyPoint J (t, EmbeddedFrames.proj z)).2 ∈ boxFamily I →
        (((familyPoint J (t, EmbeddedFrames.proj z)).toInf, extendZeroProd r n
          (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) v)),
        (⟨(F (z, t)).proj, (F (z, t)).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
          γ.1.2 0 := by
  obtain ⟨τ, hτI, hτM, hemb, hvert⟩ :=
    exists_pBordSimplex_familyPoint I J hJ hinj hd hbdd hbdry hcut
  subst hτI
  obtain ⟨σ, hσI, hσM, hσ⟩ :=
    exists_strSimplex_positiveFrames hL hLc τ J hτM hJ hemb hvert hd F hF
  exact ⟨⟨(τ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, hσM, hσ⟩

end Family

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {o : Manifold.Orientation (𝓡∂ n) M}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {L : ∀ m : M, TangentSpace (𝓡∂ n) m →ₗ[ℝ] W}
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → OrthonormalFrameB n E}

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- **The positive frames of a closed oriented manifold.** The structure of a vertex that is
`(M, o)` embedded by `j`, with differentials `T ∘ L`, reads off an equivariant map from the frames
of `M` to the positive frames. -/
theorem exists_positiveFrames_of_isEmbedding
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hp : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j)
    (T : W → (Fin r → ℝ) × (Fin n → ℝ)) (hTc : Continuous T)
    (hT : ∀ x v, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x v = T (L x v)) :
    ∃ F : C(EmbeddedFrames o L, PositiveFrame φ),
      (∀ (g : Matrix.rotationGroup n) z, F (g • z) = g • F z) ∧
      ∀ z i, ((Total.toInf ((j (EmbeddedFrames.proj z)).1, (j (EmbeddedFrames.proj z)).2,
          ExtSimplex.vertex (0 : Fin 1)), extendZeroProd r n (T (EmbeddedFrames.vec z i))),
        (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
  obtain ⟨hj, -, -, hsupp, -, hfr⟩ := hp
  obtain ⟨r', hr'⟩ := p.2.1
  obtain ⟨σ₀, -, hσ₀⟩ := hr' 0
  obtain ⟨σ, -, hσ'⟩ := σ₀.exists_graphInf_eq (le_max_right r r')
  have hσ : σ.graphInf = p.1.2 0 := hσ'.trans hσ₀
  let jR : M → (Fin (max r r') → ℝ) × (Fin n → ℝ) := fun m => padProd r (max r r') n (j m)
  have hjR : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ)) ∞ jR :=
    (padProd r (max r r') n).contMDiff.comp hj
  have hinf : ∀ m, Total.toInf ((jR m).1, (jR m).2, ExtSimplex.vertex (0 : Fin 1)) =
      Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)) := fun m =>
    Prod.ext (extendZero_padCLM (le_max_left r r') _) rfl
  have hmem : ∀ m, ((jR m).1, (jR m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ σ.M := fun m => by
    have h : Total.toInf ((jR m).1, (jR m).2, ExtSimplex.vertex (0 : Fin 1)) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) :=
      hsupp.ge ⟨m, (hinf m).symm⟩
    rw [← hσ] at h
    obtain ⟨y, hy, hyx⟩ := σ.image_graphInf.le h
    exact Total.toInf_injective hyx ▸ hy
  have hv : ∀ z i, padProd r (max r r') n (T (EmbeddedFrames.vec z i)) ∈
      verticalSpace σ.M ((jR (EmbeddedFrames.proj (o := o) (L := L) z)).1,
        (jR (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) := by
    intro z i
    obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
    have h := σ.toPBordSimplex.mfderiv_mem_verticalSpace hmem
      (hjR.mdifferentiableAt (by simp)) (b i)
    have e : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (max r r') → ℝ) × (Fin n → ℝ)) jR (EmbeddedFrames.proj z)
        (b i) = padProd r (max r r') n (T (EmbeddedFrames.vec z i)) :=
      (mfderiv_padProd_comp _ (hj.mdifferentiableAt (by simp)) (b i)).trans
        (congrArg _ ((hT _ _).trans (congrArg T (hb i))))
    rw [e] at h
    exact h
  let pt : EmbeddedFrames o L → σ.M := fun z => ⟨_, hmem (EmbeddedFrames.proj z)⟩
  let w : EmbeddedFrames o L → Fin n → verticalBundle σ.M := fun z i =>
    ⟨((pt z).1, padProd r (max r r') n (T (EmbeddedFrames.vec z i))), (pt z).2, hv z i⟩
  have hwmem : ∀ z i, (((Total.toInf ((j (EmbeddedFrames.proj z)).1,
      (j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r n (T (EmbeddedFrames.vec z i))), σ.total (w z i)) :
          GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈ p.1.2 0 := fun z i =>
    hσ ▸ ⟨w z i, Prod.ext (Prod.ext (hinf _) (extendZeroProd_padProd (le_max_left r r') n _)) rfl⟩
  let vec : ∀ z, Fin n → E (σ.base (pt z)) := fun z i => σ.triv (pt z) ⟨(w z i).1.2, hv z i⟩
  have hpos : ∀ z, ∃ (q : Q) (C : Matrix (Fin n) (Fin n) ℝ), 0 < C.det ∧ ∀ i,
      (⟨σ.base (pt z), vec z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(φ q).proj, ∑ k, C i k • (φ q).basis k⟩ := by
    intro z
    obtain ⟨b, hbo, hb⟩ := exists_basis_vec z rfl
    obtain ⟨b', q, hb'o, hb'⟩ := hfr (EmbeddedFrames.proj z)
    let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    let c := b'.reindex e
    have hco : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o.toFun (EmbeddedFrames.proj z) := by
      rw [← hb'o]
      congr 1
      ext i
      simp [c, e]
    refine ⟨q, (c.toMatrix b).transpose, ?_, fun i => ?_⟩
    · rw [Matrix.det_transpose, ← Basis.det_apply]
      exact EmbeddedFrames.det_pos_of_orientation_eq hco hbo
    · let dj : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z) → (ℕ → ℝ) × (Fin n → ℝ) := fun v =>
        extendZeroProd r n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) v)
      have hsum := p.sum_smul_mem_graph 0 (x := Total.toInf ((j (EmbeddedFrames.proj z)).1,
        (j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)))
        (u := fun k => dj (c k)) (y := (φ q).proj) (e := fun k => (φ q).basis k)
        (fun k => by simpa [c, e, dj, extendZeroProd] using hb' (e.symm k))
        (fun k => c.repr (b i) k)
      have hvec : extendZeroProd r n (T (EmbeddedFrames.vec z i)) =
          ∑ k, c.repr (b i) k • dj (c k) := by
        rw [← hb i, ← hT]
        refine (congrArg dj (c.sum_repr (b i)).symm).trans ?_
        exact ((congrArg (extendZeroProd r n) (map_sum _ _ _)).trans (map_sum _ _ _)).trans
          (Finset.sum_congr rfl fun k _ =>
            (congrArg (extendZeroProd r n) (map_smul _ _ _)).trans (map_smul _ _ _))
      rw [← hvec] at hsum
      have huniq : ∀ {y u} {a a' : TotalSpace (EuclideanSpace ℝ (Fin n)) E},
          ((y, u), a) ∈ p.1.2 0 → ((y, u), a') ∈ p.1.2 0 → a = a' := fun h h' => by
        obtain ⟨x, V, T', hG⟩ := p.exists_linearEquiv_graph 0 ⟨_, h, rfl⟩
        obtain ⟨_, h1⟩ := (hG _ _).1 h
        obtain ⟨_, h2⟩ := (hG _ _).1 h'
        exact h1.trans h2.symm
      refine (huniq (hwmem z i) hsum).trans ?_
      refine congrArg (TotalSpace.mk _) (Finset.sum_congr rfl fun k _ => ?_)
      simp [Basis.toMatrix_apply]
  have hwc : ∀ i, Continuous fun z => w z i := fun i =>
    (((continuous_fst.comp (hjR.continuous.comp EmbeddedFrames.continuous_proj)).prodMk
      ((continuous_snd.comp (hjR.continuous.comp EmbeddedFrames.continuous_proj)).prodMk
        continuous_const)).prodMk ((padProd r (max r r') n).continuous.comp (hTc.comp
          ((continuous_apply i).comp EmbeddedFrames.continuous_vec)))).subtype_mk _
  refine ⟨⟨fun z => ⟨σ.base (pt z), vec z, hpos z⟩,
    PositiveFrame.isInducing_toProd.continuous_iff.2 (Continuous.prodMk ?_
      (continuous_pi fun i => σ.continuous_total.comp (hwc i)))⟩, fun g z => ?_, hwmem⟩
  · exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp
      (σ.continuous_total.comp (hwc 0))
  · refine PositiveFrame.ext_totalSpace rfl fun i => congrArg (TotalSpace.mk _) ?_
    change σ.triv (pt z) ⟨_, hv (g • z) i⟩ = ∑ k, g.1.1 i k • σ.triv (pt z) ⟨_, hv z k⟩
    simp only [← map_smul, ← map_sum]
    refine congrArg (σ.triv (pt z)) (Subtype.ext ?_)
    obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
    have hgb : EmbeddedFrames.vec (g • z) i = L _ (∑ k, g.1.1 i k • b k) := by
      rw [EmbeddedFrames.vec_smul, map_sum]
      simp only [map_smul, hb]
    change padProd r (max r r') n (T (EmbeddedFrames.vec (g • z) i)) = _
    rw [hgb, ← hT]
    refine ((congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _)).trans ?_
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Submodule.coe_sum _ _ _).symm
    exact (congrArg _ ((map_smul _ _ _).trans (congrArg (g.1.1 i k • ·)
      ((hT _ _).trans (congrArg T (hb k)))))).trans (map_smul _ _ _)

end Closed

end FusionFieldTheory
