import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Lemmas.Geometry.OrientedGrassmannianFibre
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Field.ZMod

open Bundle Module Set Topology Manifold
open scoped LinearAlgebra.Projectivization ContDiff InnerProductSpace

noncomputable section

namespace StiefelManifold

/-- Two vectors of `ℝ¹` are never linearly independent: `V_2(ℝ¹) = ∅`.
Catalogue: ht-def-stiefel-manifold-2. -/
theorem isEmpty_two_real : IsEmpty (StiefelManifold ℝ ℝ 2) :=
  ⟨fun v => by
    simpa only [Fintype.card_fin, finrank_self, Nat.not_ofNat_le_one] using
      v.2.fintype_card_le_finrank⟩

/-- `V_n(ℝᵐ)` is an open subset of `ℝᵐ × ⋯ × ℝᵐ` carrying the subspace topology: the inclusion is
an open embedding.
Catalogue: ht-def-stiefel-manifold-2. -/
theorem isOpenEmbedding_val (n m : ℕ) :
    IsOpenEmbedding (Subtype.val : StiefelManifold ℝ (EuclideanSpace ℝ (Fin m)) n → _) :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
    (ι := Fin n)).isOpenEmbedding_subtypeVal

/-- The source's space: for `ℝ^{n+k}` the frames are the open subset of independent tuples of the
product with its topology, and the standard basis gives one. -/
theorem range_val_eq (n k : ℕ) :
    range (Subtype.val : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n → _) =
        {v | LinearIndependent ℝ v} ∧
      IsOpen {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) | LinearIndependent ℝ v} ∧
      Nonempty (StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n) :=
  ⟨Subtype.range_coe_subtype, isOpen_setOfPred_linearIndependent,
    ⟨⟨⇑(EuclideanSpace.basisFun (Fin (n + k)) ℝ) ∘ Fin.castAdd k,
      (EuclideanSpace.basisFun (Fin (n + k)) ℝ).orthonormal.linearIndependent.comp _
        (Fin.castAdd_injective n k)⟩⟩⟩

/-- `V_1(F) = F - 0`, with its topology. -/
theorem exists_homeomorph_one (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] :
    ∃ h : StiefelManifold ℝ F 1 ≃ₜ {x : F // x ≠ 0}, ∀ v, (h v : F) = v.1 0 :=
  ⟨{ toFun := fun v => ⟨v.1 0, v.2.ne_zero 0⟩
     invFun := fun x => ⟨fun _ => x.1, linearIndependent_unique_iff.2 x.2⟩
     left_inv := fun v => Subtype.ext (funext fun i => congrArg v.1 (Subsingleton.elim 0 i))
     right_inv := fun _ => rfl
     continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
     continuous_invFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _ },
    fun _ => rfl⟩

end StiefelManifold

namespace Grassmannian

/-- The topology is final for the span: a set of planes is open exactly when its frames are. -/
theorem instTopologicalSpace_isOpen_iff (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] (n : ℕ) (U : Set (Grassmannian K V n)) :
    IsOpen[Grassmannian.instTopologicalSpace K V n] U ↔ IsOpen (StiefelManifold.span ⁻¹' U) :=
  Iff.rfl

/-- `G_1(V)` is the projective space of lines in `V` (`G_1(ℝ^{n+1}) = Pⁿ`), by a
homeomorphism sending each line to itself.
Catalogue: ht-def-grassmannian. -/
theorem exists_homeomorph_projectivization (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] : ∃ h : Grassmannian ℝ V 1 ≃ₜ ℙ ℝ V, ∀ X, (h X).submodule = X.1 := by
  have hq : IsQuotientMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) :=
    isQuotientMap_quotient_mk'
  have hr : ∀ v : StiefelManifold ℝ V 1, range v.1 = {v.1 0} := fun v => by
    ext x; simp only [mem_range, eq_comm, Fin.exists_fin_one, Fin.isValue, mem_singleton_iff]
  refine ⟨{ toFun := fun X => Projectivization.mk'' X.1 (Module.finrank_eq_of_rank_eq X.2)
            invFun := fun p => StiefelManifold.span
              ⟨fun _ => p.rep, linearIndependent_unique_iff.2 p.rep_nonzero⟩
            left_inv := fun X => Subtype.ext ?_
            right_inv := fun p => Projectivization.submodule_injective ?_
            continuous_toFun := continuous_coinduced_dom.2 ?_
            continuous_invFun := hq.continuous_iff.2 ?_ }, fun X => ?_⟩
  · beta_reduce
    show Submodule.span ℝ (range fun _ : Fin 1 => _) = _
    rw [Set.range_const, ← Projectivization.submodule_eq, Projectivization.submodule_mk'']
  · beta_reduce
    rw [Projectivization.submodule_mk'']
    show Submodule.span ℝ (range fun _ : Fin 1 => p.rep) = _
    rw [Set.range_const, ← Projectivization.submodule_eq]
  · have hc : Continuous fun v : StiefelManifold ℝ V 1 =>
        Projectivization.mk' ℝ ⟨v.1 0, v.2.ne_zero 0⟩ :=
      hq.continuous.comp (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Projectivization.submodule_injective ?_
    show (Projectivization.mk ℝ (v.1 0) (v.2.ne_zero 0)).submodule =
      (Projectivization.mk'' _ _).submodule
    rw [Projectivization.submodule_mk'', Projectivization.submodule_mk]
    show _ = Submodule.span ℝ (range v.1)
    rw [hr v]
  · have hc : Continuous fun v : {v : V // v ≠ 0} =>
        StiefelManifold.span (⟨fun _ => v.1, linearIndependent_unique_iff.2 v.2⟩ :
          StiefelManifold ℝ V 1) :=
      (continuous_coinduced_rng : Continuous (StiefelManifold.span :
        StiefelManifold ℝ V 1 → Grassmannian ℝ V 1)).comp
        ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Subtype.ext ?_
    show Submodule.span ℝ (range fun _ : Fin 1 => v.1) =
      Submodule.span ℝ (range fun _ : Fin 1 => (Projectivization.mk ℝ v.1 v.2).rep)
    rw [Set.range_const, Set.range_const, ← Projectivization.submodule_eq,
      Projectivization.submodule_mk]
  · exact Projectivization.submodule_mk'' _ _

/-- Degenerate case: `G_0(V)` is the single point `{0}`, even for infinite-dimensional `V` such as
`ℝ^∞`; no infinite-dimensional subspace is a `0`-plane.
Catalogue: ht-def-grassmannian. -/
theorem eq_bot_of_grassmannian_zero (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    (X : Grassmannian K V 0) : X.1 = ⊥ :=
  Submodule.rank_eq_zero.1 (X.2.trans Nat.cast_zero)

/-- The fibre of `γⁿ(V)` over an `n`-plane `X` is `n`-dimensional.
Catalogue: ht-con-tautological-bundle-over-the-grassmannian. -/
theorem rank_tautological (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] (n : ℕ)
    (X : Grassmannian K V n) : Module.rank K (Tautological K V n X) = n :=
  X.2

/-- `G_1(ℝ)` is one point, the whole line. -/
theorem subsingleton_grassmannian_one_real : Subsingleton (Grassmannian ℝ ℝ 1) :=
  ⟨fun X Y => Subtype.ext (((Ideal.eq_bot_or_top (I := X.1)).resolve_left fun h =>
      one_ne_zero (Nat.cast_one.symm.trans (X.2.symm.trans (Submodule.rank_eq_zero.2 h)))).trans
    ((Ideal.eq_bot_or_top (I := Y.1)).resolve_left fun h =>
      one_ne_zero (Nat.cast_one.symm.trans (Y.2.symm.trans (Submodule.rank_eq_zero.2 h)))).symm)⟩

/-- A point of `G_1(ℝ²)` is a line, neither the zero subspace nor the plane. -/
theorem finrank_eq_one_of_line (X : Grassmannian ℝ (ℝ × ℝ) 1) : finrank ℝ X.1 = 1 :=
  Module.finrank_eq_of_rank_eq X.2

/-- The projection `π : E(γⁿ) → G_n(V)`, `(X, x) ↦ X`, is continuous.
Catalogue: ht-con-tautological-bundle-over-the-grassmannian. -/
theorem continuous_proj_tautological (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] (n : ℕ) (F : Type*) :
    Continuous (TotalSpace.proj : TotalSpace F (Tautological K V n) → Grassmannian K V n) :=
  continuous_fst.comp
    (continuous_induced_dom
      (f := fun p : TotalSpace F (Tautological K V n) => (p.proj, (p.snd : V))))

/-- Over `G_1(ℝ¹) = P⁰`, a point, the total space of `γ¹` is `ℝ`, by `(X, x) ↦ x`; so `γ¹`
restricted to `P⁰` is the trivial line bundle over a point.
Catalogue: ht-con-tautological-bundle-over-the-grassmannian. -/
theorem exists_homeomorph_tautological_real :
    ∃ h : TotalSpace ℝ (Tautological ℝ ℝ 1) ≃ₜ ℝ, ∀ p, h p = (p.snd : ℝ) := by
  let X : Grassmannian ℝ ℝ 1 :=
    ⟨⊤, (rank_top ..).trans ((Module.rank_self ..).trans Nat.cast_one.symm)⟩
  have hX : ∀ Y : Grassmannian ℝ ℝ 1, Y = X := fun Y => Subtype.ext <|
    (Ideal.eq_bot_or_top (I := Y.1)).resolve_left fun h =>
      one_ne_zero (Nat.cast_one.symm.trans (Y.2.symm.trans (Submodule.rank_eq_zero.2 h)))
  refine ⟨{
      toFun := fun p => (p.snd : ℝ)
      invFun := fun r => ⟨X, ⟨r, Submodule.mem_top⟩⟩
      left_inv := ?_
      right_inv := fun r => rfl
      continuous_toFun := continuous_snd.comp (continuous_induced_dom
        (f := fun p : TotalSpace ℝ (Tautological ℝ ℝ 1) => (p.proj, (p.snd : ℝ))))
      continuous_invFun := continuous_induced_rng.2 (continuous_const.prodMk continuous_id) },
    fun p => rfl⟩
  rintro ⟨Y, y⟩
  obtain rfl := hX Y
  rfl

/-- `γⁿ(ℝ^{n+k})` has a base point for every `n, k`, since `n ≤ n + k`: the span of the first `n`
standard basis vectors.
Catalogue: ht-def-universal-bundle. -/
theorem exists_universalBundle (n k : ℕ) : ∃ X, Nonempty (UniversalBundle n k X) :=
  ⟨StiefelManifold.span ⟨⇑(EuclideanSpace.basisFun (Fin (n + k)) ℝ) ∘ Fin.castAdd k,
    (EuclideanSpace.basisFun (Fin (n + k)) ℝ).orthonormal.linearIndependent.comp _
      (Fin.castAdd_injective n k)⟩, ⟨0⟩⟩

/-- Test (the easiest instance of Lemma 5.3): the trivial line bundle over a point admits a
bundle map into `γ¹(ℝ¹)`, onto the top plane of `ℝ¹` by a linear isomorphism `ℝ ≅ ℝ¹`.
Catalogue: ht-def-universal-bundle. -/
theorem nonempty_bundleMap_trivial_universalBundle :
    Nonempty (Bundle.BundleMap ℝ ℝ (Bundle.Trivial Unit ℝ) (EuclideanSpace ℝ (Fin 1))
      (Grassmannian.UniversalBundle 1 0)) := by
  let X : Grassmannian ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨⊤, (rank_top ..).trans ((Module.finrank_eq_rank ..).symm.trans
      (by simp only [finrank_euclideanSpace, Fintype.card_unique, Nat.cast_one]))⟩
  let e : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm
  exact ⟨{
    baseMap := fun _ => X
    fiberEquiv := fun _ => e.trans Submodule.topEquiv.symm
    continuous_toFun := continuous_induced_rng.2 <| continuous_const.prodMk <| by
      exact e.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_snd.comp (Bundle.Trivial.homeomorphProd Unit ℝ).continuous) }⟩

end Grassmannian

namespace InfiniteStiefelManifold

/-- Every `n`-frame in `ℝ^∞` lies in a finite stage `ℝᵏ`: the frame has finitely many nonzero
coordinates.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem exists_mem_stage {n : ℕ} (v : InfiniteStiefelManifold n) :
    ∃ k, ∀ i, v.1 i ∈ RealInfinity.stage k := by
  refine ⟨Finset.univ.sup fun i => (v.1 i : ℕ →₀ ℝ).support.sup id + 1, fun i => ?_⟩
  intro j hj
  by_contra h
  have h1 : j ≤ (v.1 i : ℕ →₀ ℝ).support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
  have h2 : (v.1 i : ℕ →₀ ℝ).support.sup id + 1 ≤
      Finset.univ.sup fun i => (v.1 i : ℕ →₀ ℝ).support.sup id + 1 :=
    Finset.le_sup (f := fun i => (v.1 i : ℕ →₀ ℝ).support.sup id + 1) (Finset.mem_univ i)
  omega

/-- `ℝ^∞` is infinite-dimensional: `V_n(ℝ^∞)` is nonempty for every `n`.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem nonempty (n : ℕ) : Nonempty (InfiniteStiefelManifold n) :=
  let b : Module.Basis ℕ ℝ (ℕ →₀ ℝ) := Finsupp.basisSingleOne
  ⟨⟨fun i => b i.1, b.linearIndependent.comp _ Fin.val_injective⟩⟩

end InfiniteStiefelManifold

namespace OrientedGrassmannian

/-- The frames `(1)` and `(-1)` of `ℝ¹` give distinct oriented lines. So `G̃_1(ℝ¹)` has two points
over the single point of `G_1(ℝ¹)`: the orientation is recorded.
Catalogue: ht-def-oriented-grassmannian. -/
theorem mk_one_ne_mk_neg_one :
    (Quot.mk _ ⟨fun _ => (1 : ℝ), linearIndependent_unique_iff.2 one_ne_zero⟩ :
      OrientedGrassmannian ℝ 1) ≠
      Quot.mk _ ⟨fun _ => (-1 : ℝ),
        linearIndependent_unique_iff.2 (neg_ne_zero.2 one_ne_zero)⟩ := by
  intro h
  have key : ∀ v w : StiefelManifold ℝ ℝ 1,
      (StiefelManifold.span v = StiefelManifold.span w ∧ ∃ g : Matrix (Fin 1) (Fin 1) ℝ,
        0 < g.det ∧ ∀ j, w.1 j = ∑ i, g i j • v.1 i) → (0 < v.1 0) = (0 < w.1 0) := by
    rintro v w ⟨-, g, hg, hw⟩
    rw [Matrix.det_unique] at hg
    rw [hw 0, Fin.sum_univ_one, smul_eq_mul]
    exact propext (mul_pos_iff_of_pos_left hg).symm
  have := congrArg (Quot.lift (fun v : StiefelManifold ℝ ℝ 1 => 0 < v.1 0) key) h
  change (0 < (1 : ℝ)) = (0 < (-1 : ℝ)) at this
  norm_num at this

/-- Degenerate case: the zero plane has exactly one orientation (the class of the empty basis), so
`G̃_0(V)` is a single point.
Catalogue: ht-def-oriented-grassmannian. -/
theorem subsingleton_zero (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Subsingleton (OrientedGrassmannian V 0) :=
  ⟨by rintro ⟨v⟩ ⟨w⟩; exact congrArg _ (Subsingleton.elim v w)⟩

/-- Forgetting the orientation sends the class of a frame to its span; it is onto. -/
theorem proj_spec (V : Type*) [AddCommGroup V] [Module ℝ V] (n : ℕ) :
    (∀ v : StiefelManifold ℝ V n,
      OrientedGrassmannian.proj (Quot.mk _ v) = StiefelManifold.span v) ∧
      ∀ X : Grassmannian ℝ V n, ∃ o, OrientedGrassmannian.proj (V := V) (n := n) o = X := by
  refine ⟨fun _ => rfl, fun X => ?_⟩
  have : Module.Finite ℝ X.1 := Module.finite_of_rank_eq_nat X.2
  have b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  refine ⟨Quot.mk _ ⟨fun i => (b i : V),
    b.linearIndependent.map' X.1.subtype X.1.ker_subtype⟩, Subtype.ext ?_⟩
  show Submodule.span ℝ (range (X.1.subtype ∘ b)) = X.1
  rw [range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The orientation is recorded: forgetting it is not injective on the oriented lines of `ℝ¹`. -/
theorem not_injective_proj :
    ¬ Function.Injective (OrientedGrassmannian.proj (V := ℝ) (n := 1)) := by
  refine fun h => mk_one_ne_mk_neg_one (h (Subtype.ext ?_))
  show Submodule.span ℝ (range fun _ : Fin 1 => (1 : ℝ)) =
    Submodule.span ℝ (range fun _ : Fin 1 => (-1 : ℝ))
  rw [range_const, range_const, ← Set.neg_singleton, Submodule.span_neg]

/-- Exactly two orientations: over every subspace of dimension at least one the fibre of `proj`
has two points. -/
theorem encard_preimage_proj {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (X : Grassmannian ℝ V n) :
    (OrientedGrassmannian.proj ⁻¹' {X}).encard = 2 := by
  obtain ⟨P, Q, hne, he⟩ := exists_proj_preimage_eq_pair hn X
  rw [he, Set.encard_pair hne]

/-- Forgetting the orientation is continuous, the oriented planes having the quotient topology of
the frames. -/
theorem continuous_proj {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {n : ℕ} :
    Continuous (OrientedGrassmannian.proj (V := V) (n := n)) :=
  continuous_quot_lift _ continuous_coinduced_rng

end OrientedGrassmannian

namespace Manifold

section Identity

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The identity of `V` is an immersion. -/
theorem isSmoothImmersion_id_aux : IsSmoothImmersion 𝓘(ℝ, V) 𝓘(ℝ, V) (id : V → V) :=
  ⟨contMDiff_id, fun x => by rw [mfderiv_id]; exact fun _ _ h => h⟩

/-- The Gauss map of `id : V → V` is constantly `V`: the tangent plane of an open subset of `V` is
all of `V`.
Catalogue: ht-con-gauss-map-3. -/
theorem immersionGaussMap_id (x : V) :
    (immersionGaussMap 𝓘(ℝ, V) (isSmoothImmersion_id_aux V) x).1 = ⊤ :=
  eq_top_iff.2 fun v _ => LinearMap.mem_range.2
    ⟨v, by simp only [id_eq, mfderiv_id, ContinuousLinearMap.coe_id]; rfl⟩

/-- For `id : V → V` the map `g : E(τ_V) → E(γ)` is the identity on vectors, `g(x, v) = (V, v)`.
Catalogue: ht-con-gauss-map-3. -/
theorem tangentGaussMap_id_snd (x v : V) :
    ((tangentGaussMap 𝓘(ℝ, V) (isSmoothImmersion_id_aux V) ⟨x, v⟩).snd : V) = v := by
  show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) id x v = v
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.coe_id']
  rfl

end Identity

/-- `g` covers the Gauss map: `π(g(x, v)) = ĝ(x)`.
Catalogue: ht-con-gauss-map-3. -/
theorem proj_tangentGaussMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : M → W} (hf : IsSmoothImmersion I 𝓘(ℝ, W) f)
    (p : TotalSpace E (TangentSpace I : M → Type _)) :
    (tangentGaussMap I hf p).proj = immersionGaussMap I hf p.proj :=
  rfl

/-- The tangent line of a curve is its Gauss map for `n = 1`.
Catalogue: ht-con-gauss-map-2. -/
theorem tangentLine_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : M → W} (hE : finrank ℝ E = 1) (hf : IsSmoothImmersion I 𝓘(ℝ, W) f)
    (x : M) : (tangentLine I hE hf x).submodule = (immersionGaussMap I hf x).1 :=
  Projectivization.submodule_mk'' _ _

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

open Classical in
/-- Reversing the orientation at `x` flips the sign comparing `finBasis` with it. -/
theorem ite_orientation_neg (o o' : ManifoldOrientation I M) {x : M}
    (h : o'.toFun x = -o.toFun x) :
    (if (finBasis ℝ E).orientation = o'.toFun x then (1 : ℝ) else -1) =
      -(if (finBasis ℝ E).orientation = o.toFun x then (1 : ℝ) else -1) := by
  by_cases h1 : (finBasis ℝ E).orientation = o.toFun x
  · rw [if_pos h1, if_neg fun h2 => Module.Ray.ne_neg_self (o.toFun x) (h1.symm.trans (h2.trans h))]
  · have h2 : o.toFun x = -(finBasis ℝ E).orientation :=
      ((finBasis ℝ E).orientation_ne_iff_eq_neg _).1 (Ne.symm h1)
    rw [if_neg h1, if_pos (by rw [h, h2]; exact (neg_neg (finBasis ℝ E).orientation).symm), neg_neg]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}

/-- The unit tangent of an oriented curve lifts its tangent line along `S(W) → ℙ ℝ W`.
Catalogue: ht-con-gauss-map-2. -/
theorem mk_unitTangent (o : ManifoldOrientation I M) (hE : finrank ℝ E = 1)
    (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) :
    Projectivization.mk ℝ (unitTangent I o hE hf x : W)
      (ne_zero_of_mem_unit_sphere _) = tangentLine I hE hf x := by
  classical
  apply Projectivization.submodule_injective
  rw [Projectivization.submodule_mk]
  refine Eq.trans ?_ (Projectivization.submodule_mk'' _ _).symm
  set D : E →ₗ[ℝ] W :=
    (mfderiv I 𝓘(ℝ, W) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f x)) with hD
  set w : E := (if (finBasis ℝ E).orientation = o.toFun x then (1 : ℝ) else -1) •
    finBasis ℝ E ⟨0, hE ▸ Nat.one_pos⟩ with hw
  have hw0 : w ≠ 0 :=
    smul_ne_zero (by split <;> [exact one_ne_zero; exact neg_ne_zero.2 one_ne_zero])
    ((finBasis ℝ E).ne_zero _)
  have hv : D w ≠ 0 := fun h => hw0 ((hf.2 x) (h.trans (map_zero _).symm))
  have htop : Submodule.span ℝ {w} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw0).trans hE.symm)
  show Submodule.span ℝ {‖D w‖⁻¹ • D w} = LinearMap.range D
  rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.2 hv)).isUnit,
    LinearMap.range_eq_map, ← htop, Submodule.map_span, Set.image_singleton]

/-- Reversing the orientation of the curve at `x` negates its unit tangent at `x`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitTangent_neg (o o' : ManifoldOrientation I M) (hE : finrank ℝ E = 1)
    (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) (h : o'.toFun x = -o.toFun x) :
    (unitTangent I o' hE hf x : W) = -unitTangent I o hE hf x := by
  simp only [unitTangent]
  rw [ite_orientation_neg o o' h, neg_smul]
  erw [map_neg]
  exact (fun v => by rw [norm_neg, smul_neg] : ∀ v : W, ‖-v‖⁻¹ • -v = -(‖v‖⁻¹ • v)) _

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {k : ℕ} [Fact (finrank ℝ U = k + 1)] {g : M → U}

/-- The unit normal of an oriented hypersurface lifts its normal line along `S^k → P^k`.
Catalogue: ht-con-gauss-map-2. -/
theorem mk_unitNormal (ωU : Orientation ℝ U (Fin (k + 1))) (o : ManifoldOrientation I M)
    (hE : finrank ℝ E = k) (hU : finrank ℝ U = finrank ℝ E + 1)
    (hg : IsSmoothImmersion I 𝓘(ℝ, U) g) (x : M) :
    Projectivization.mk ℝ (unitNormal I ωU o hE hg x : U)
      (ne_zero_of_mem_unit_sphere _) = normalLine I hU hg x := by
  conv_rhs => rw [← Projectivization.mk_rep (normalLine I hU hg x)]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨_, (smul_smul _ _ _).symm⟩

/-- Reversing the orientation of the hypersurface at `x` negates its unit normal at `x`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitNormal_neg (ωU : Orientation ℝ U (Fin (k + 1))) (o o' : ManifoldOrientation I M)
    (hE : finrank ℝ E = k) (hg : IsSmoothImmersion I 𝓘(ℝ, U) g) (x : M)
    (h : o'.toFun x = -o.toFun x) :
    (unitNormal I ωU o' hE hg x : U) = -unitNormal I ωU o hE hg x := by
  simp only [unitNormal]
  rw [ite_orientation_neg o o' h, neg_mul, neg_smul]

end Oriented

/-- The constant orientation `θ` of a vector space `E`, as a manifold modelled on itself. -/
def constOrientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (θ : Orientation ℝ E (Fin (finrank ℝ E))) :
    ManifoldOrientation 𝓘(ℝ, E) E where
  toFun _ := θ
  eventually_det_pos _ := Filter.Eventually.of_forall fun _ b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm)

namespace Parabola

/-- The standard basis vector `eᵢ` of `ℝ²`. -/
abbrev e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

/-- The parabola `t ↦ (t, t²)` in `ℝ²`. -/
def curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • e 0 + t ^ 2 • e 1

/-- The velocity of the parabola. -/
theorem hasDerivAt_curve (t : ℝ) : HasDerivAt curve (e 0 + (2 * t) • e 1) t := by
  have := ((hasDerivAt_id t).smul_const (e 0)).add ((hasDerivAt_pow 2 t).smul_const (e 1))
  exact this.congr_deriv
    (by simp only [Fin.isValue, one_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])

/-- The differential of the parabola. -/
theorem mfderiv_curve (t s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) curve t s = s • (e 0 + (2 * t) • e 1) := by
  rw [mfderiv_eq_fderiv, (hasDerivAt_curve t).hasFDerivAt.fderiv]
  rfl

/-- The parabola is an immersion. -/
theorem isSmoothImmersion_curve :
    IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) curve := by
  refine ⟨contMDiff_iff_contDiff.2 ?_, fun t a b h => ?_⟩
  · exact (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
  · have key : ∀ x y : ℝ, x • (e 0 + (2 * t) • e 1) = y • (e 0 + (2 * t) • e 1) → x = y := by
      intro x y hxy
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
      simpa only [Fin.isValue, e, smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
        smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
        add_zero] using h0
    exact key a b ((mfderiv_curve t a).symm.trans (h.trans (mfderiv_curve t b)))

/-- `ℝ²` has dimension `dim ℝ + 1`. -/
theorem finrank_plane : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℝ + 1 := by
  simp only [finrank_euclideanSpace, Fintype.card_fin, finrank_self, Nat.reduceAdd]

/-- The tangent plane of the parabola at `t` is the line through `(1, 2t)`. -/
theorem mem_immersionGaussMap_curve (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ (immersionGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve t).1 ↔
      ∃ s : ℝ, s • (e 0 + (2 * t) • e 1) = u := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := LinearMap.mem_range.1 h
    exact ⟨s, (mfderiv_curve t s).symm.trans hs⟩
  · rintro ⟨s, rfl⟩
    exact LinearMap.mem_range.2 ⟨s, mfderiv_curve t s⟩

/-- `e₀` is tangent to the parabola at `t = 0`. -/
theorem e0_mem_immersionGaussMap_zero :
    e 0 ∈ (immersionGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve 0).1 :=
  (mem_immersionGaussMap_curve 0 _).2
    ⟨1, by simp only [Fin.isValue, mul_zero, zero_smul, add_zero, one_smul]⟩

/-- `e₀` is not tangent to the parabola at `t = 1`. -/
theorem e0_not_mem_immersionGaussMap_one :
    e 0 ∉ (immersionGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve 1).1 := by
  intro h
  obtain ⟨s, hs⟩ := (mem_immersionGaussMap_curve 1 _).1 h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
  simp only [Fin.isValue, e, mul_one, smul_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_eq_same, smul_eq_mul, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
    mul_zero, add_zero, one_ne_zero, zero_add, mul_eq_zero, OfNat.ofNat_ne_zero, or_false] at h0 h1
  all_goals linarith

/-- The Gauss map of the parabola takes different values at `t = 0` and `t = 1`: `ĝ(x)` is the
tangent plane at `x`, not at a fixed point.
Catalogue: ht-con-gauss-map-3. -/
theorem immersionGaussMap_curve_ne :
    immersionGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve 0 ≠
      immersionGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve 1 :=
  fun h => e0_not_mem_immersionGaussMap_one (h ▸ e0_mem_immersionGaussMap_zero)

/-- At `(1, 1) ∈ E(τ_ℝ)` the map `g` takes the value `Df_1(1) = (1, 2)`, the velocity of the
parabola at `t = 1`.
Catalogue: ht-con-gauss-map-3. -/
theorem tangentGaussMap_curve :
    ((tangentGaussMap 𝓘(ℝ, ℝ) isSmoothImmersion_curve ⟨1, (1 : ℝ)⟩).snd :
        EuclideanSpace ℝ (Fin 2)) =
      (1 : ℝ) • (e 0 + ((2 : ℝ) * 1) • e 1) :=
  mfderiv_curve 1 1

/-- The tangent lines of the parabola at `t = 0` and `t = 1` are different points of `P¹`.
Catalogue: ht-con-gauss-map-2. -/
theorem tangentLine_curve_ne :
    tangentLine 𝓘(ℝ, ℝ) (finrank_self ℝ) isSmoothImmersion_curve 0 ≠
      tangentLine 𝓘(ℝ, ℝ) (finrank_self ℝ) isSmoothImmersion_curve 1 := by
  intro h
  have h' := congrArg Projectivization.submodule h
  rw [tangentLine_submodule, tangentLine_submodule] at h'
  exact e0_not_mem_immersionGaussMap_one (h' ▸ e0_mem_immersionGaussMap_zero)

/-- `e₁` spans the normal line of the parabola at `t = 0`. -/
theorem e1_mem_normalLine_zero :
    e 1 ∈ (normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0).submodule := by
  rw [normalLine, Projectivization.submodule_mk'', Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨s, rfl⟩ := (mem_immersionGaussMap_curve 0 u).1 hu
  simp only [e, Fin.isValue, mul_zero, zero_smul, add_zero, EuclideanSpace.inner_single_right,
    PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul,
    conj_trivial]

/-- The normal lines of the parabola at `t = 0` and `t = 1` are different points of `P¹`.
Catalogue: ht-con-gauss-map-2. -/
theorem normalLine_curve_ne :
    normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0 ≠
      normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 1 := by
  intro h
  have hm := h ▸ e1_mem_normalLine_zero
  rw [normalLine, Projectivization.submodule_mk'', Submodule.mem_orthogonal] at hm
  have := hm _ ((mem_immersionGaussMap_curve 1 _).2 ⟨1, rfl⟩)
  simp only [e, Fin.isValue, mul_one, smul_add, one_smul, EuclideanSpace.inner_single_right,
    PiLp.add_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, PiLp.smul_apply,
    PiLp.single_eq_same, smul_eq_mul, zero_add, conj_trivial, one_mul, OfNat.ofNat_ne_zero] at this

/-- Non-instance: the normal line of the parabola at `t = 0` does not contain the tangent vector
`e₀`.
Catalogue: ht-con-gauss-map-2. -/
theorem e0_not_mem_normalLine_zero :
    e 0 ∉ (normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0).submodule := by
  rw [normalLine, Projectivization.submodule_mk'', Submodule.mem_orthogonal]
  intro hm
  have := hm _ ((mem_immersionGaussMap_curve 0 _).2 ⟨1, rfl⟩)
  simp only [e, Fin.isValue, mul_zero, zero_smul, add_zero, one_smul, inner_self_eq_norm_sq_to_K,
    PiLp.norm_single, norm_one, RCLike.ofReal_real_eq_id, id_eq, one_pow, one_ne_zero] at this

/-- The basis `(1)` of `ℝ`, indexed by `Fin (finrank ℝ ℝ)`; it gives the standard orientation. -/
def stdBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

/-- `Module.finBasis ℝ ℝ` is positively oriented iff its vector is positive. -/
theorem finBasis_orientation_iff (i : Fin (finrank ℝ ℝ)) :
    (finBasis ℝ ℝ).orientation = stdBasis.orientation ↔ 0 < finBasis ℝ ℝ i := by
  have : Unique (Fin (finrank ℝ ℝ)) := (finCongr (finrank_self ℝ)).unique
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique,
    Basis.toMatrix_apply, stdBasis, Basis.repr_reindex_apply, Basis.singleton_repr,
    Subsingleton.elim i default]

/-- The differential of the parabola at `t = 0`. -/
theorem mfderiv_curve_zero (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) curve 0 a = a • e 0 := by
  rw [mfderiv_curve, mul_zero, zero_smul, add_zero]

/-- Normalising a positive multiple of `e₀`. -/
theorem normalize_smul_e0 (a : ℝ) (ha : 0 < a) : ‖a • e 0‖⁻¹ • a • e 0 = e 0 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg ha.le, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

/-- For the standard orientation of `ℝ`, the unit tangent of the parabola at `t = 0` is `e₀`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitTangent_curve_zero :
    (unitTangent 𝓘(ℝ, ℝ) (constOrientation stdBasis.orientation) (finrank_self ℝ)
      isSmoothImmersion_curve 0 : EuclideanSpace ℝ (Fin 2)) = e 0 := by
  simp only [unitTangent]
  rw [mfderiv_curve_zero]
  refine normalize_smul_e0 _ ?_
  split_ifs with h
  · rw [one_smul]; exact (finBasis_orientation_iff _).1 h
  · rw [neg_one_smul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 fun h' => h ((finBasis_orientation_iff _).2 h'))
      ((finBasis ℝ ℝ).ne_zero _)

/-- For the reversed orientation of `ℝ`, the unit tangent of the parabola at `t = 0` is `-e₀`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitTangent_curve_zero_neg :
    (unitTangent 𝓘(ℝ, ℝ) (constOrientation (-stdBasis.orientation)) (finrank_self ℝ)
      isSmoothImmersion_curve 0 : EuclideanSpace ℝ (Fin 2)) = -e 0 := by
  rw [unitTangent_neg (constOrientation stdBasis.orientation) _ _ _ _ rfl, unitTangent_curve_zero]

/-- The sign computation behind the unit normal of the parabola at `t = 0`. -/
theorem sign_normal (ε c r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0)
    (hε : (0 < c → ε = 1) ∧ (c < 0 → ε = -1)) :
    ((ε * if 0 < 0 - c * r then 1 else -1) : ℝ) • ‖r • e 1‖⁻¹ • r • e 1 = -e 1 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, smul_smul, smul_smul,
    ← neg_one_smul ℝ (e 1)]
  congr 1
  rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hr with hr | hr
  · rw [hε.2 hc, if_neg (by nlinarith), abs_of_neg hr]
    linear_combination (-1 : ℝ) * inv_mul_cancel₀ hr.ne
  · rw [hε.2 hc, if_pos (by nlinarith), abs_of_pos hr]
    linear_combination (-1 : ℝ) * inv_mul_cancel₀ hr.ne'
  · rw [hε.1 hc, if_pos (by nlinarith), abs_of_neg hr]
    linear_combination (-1 : ℝ) * inv_mul_cancel₀ hr.ne
  · rw [hε.1 hc, if_neg (by nlinarith), abs_of_pos hr]
    linear_combination (-1 : ℝ) * inv_mul_cancel₀ hr.ne'

/-- The standard orientation of `ℝ²`, given by `(e₀, e₁)`. -/
abbrev planeOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (1 + 1)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- For the standard orientations of `ℝ` and `ℝ²`, the unit normal of the parabola at `t = 0` is
`-e₁`: `(-e₁, e₀)` is positively oriented.
Catalogue: ht-con-gauss-map-2. -/
theorem unitNormal_curve_zero :
    (unitNormal 𝓘(ℝ, ℝ) planeOrientation (constOrientation stdBasis.orientation)
      (finrank_self ℝ) isSmoothImmersion_curve 0 : EuclideanSpace ℝ (Fin 2)) = -e 1 := by
  simp only [unitNormal]
  set n := (normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0).rep with hn
  have hmem : n ∈ (normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0).submodule := by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  rw [normalLine, Projectivization.submodule_mk'', Submodule.mem_orthogonal] at hmem
  have h0 : n 0 = 0 := by
    have := hmem _ ((mem_immersionGaussMap_curve 0 _).2 ⟨1, rfl⟩)
    simpa only [Fin.isValue, e, mul_zero, zero_smul, add_zero, one_smul,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul] using this
  obtain ⟨r, hr⟩ : ∃ r : ℝ, n = r • e 1 := ⟨n 1, by
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, Fin.isValue, e, PiLp.smul_apply, ne_eq, zero_ne_one,
        not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero] using h0
    · simp only [Fin.mk_one, Fin.isValue, e, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
        mul_one]⟩
  have hr0 : r ≠ 0 := fun h => Projectivization.rep_nonzero
    (normalLine 𝓘(ℝ, ℝ) finrank_plane isSmoothImmersion_curve 0) (by rw [← hn, hr, h, zero_smul])
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Basis.det_apply,
    Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp only [Fin.cons_zero, Fin.cons_one, mfderiv_curve_zero]
  rw [hr]
  simp only [Fin.isValue, e, PiLp.smul_apply, PiLp.single_eq_same, PiLp.single_eq_of_ne,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_zero, mul_one]
  refine sign_normal _ _ r ((finBasis ℝ ℝ).ne_zero _) hr0 ⟨fun hc => if_pos ?_, fun hc => if_neg ?_⟩
  · exact (finBasis_orientation_iff _).2 hc
  · exact fun h => hc.not_gt ((finBasis_orientation_iff _).1 h)

end Parabola

end Manifold

namespace Grassmannian

/-- `q : V_1(ℝ²) → G_1(ℝ²)` is continuous, as the quotient topology requires. Under the discrete
topology on `G_1(ℝ²)` it is not: `V_1(ℝ²)` is connected and `q` is not constant.
Catalogue: ht-def-grassmannian. -/
theorem continuous_span_prod :
    Continuous (StiefelManifold.span : StiefelManifold ℝ (ℝ × ℝ) 1 → Grassmannian ℝ (ℝ × ℝ) 1) :=
  continuous_coinduced_rng

/-- Degenerate case written out on `ℝ^∞ = ℕ →₀ ℝ`: every `0`-plane is `{0}`. Measured by `finrank`,
the infinite-dimensional `⊤` would also be a `0`-plane.
Catalogue: ht-def-grassmannian. -/
theorem eq_bot_of_grassmannian_zero_finsupp (X : Grassmannian ℝ (ℕ →₀ ℝ) 0) : X.1 = ⊥ :=
  eq_bot_of_grassmannian_zero ℝ (ℕ →₀ ℝ) X

/-- The projection `E(γ¹) → G_1(𝔽₂²)` is continuous. It would not be if the total space were
topologised through the vector alone: the points `(X, 0)` and `(Y, 0)` would be inseparable.
Catalogue: ht-con-tautological-bundle-over-the-grassmannian. -/
theorem continuous_proj_tautological_zmod :
    Continuous (TotalSpace.proj :
      TotalSpace (ZMod 2) (Tautological (ZMod 2) (ZMod 2 × ZMod 2) 1) →
        Grassmannian (ZMod 2) (ZMod 2 × ZMod 2) 1) :=
  continuous_proj_tautological (ZMod 2) (ZMod 2 × ZMod 2) 1 (ZMod 2)

end Grassmannian

namespace InfiniteStiefelManifold

/-- The vector of a `1`-frame in `ℝ^∞` has only finitely many nonzero coordinates. In `ℝ^ℕ` the
constant sequence `1` is a `1`-frame without this property.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem eventually_zero_one (v : InfiniteStiefelManifold 1) : ∃ k, ∀ j, k ≤ j → v.1 0 j = 0 :=
  (exists_mem_stage v).imp fun _ hk => hk 0

end InfiniteStiefelManifold

namespace Manifold

/-- The Gauss map of the parabola `t ↦ (t, t²)` takes different values at `t = 0` and `t = 1`
(the tangent plane is taken at `x`, not at a fixed point).
Catalogue: ht-con-gauss-map-3. -/
theorem immersionGaussMap_parabola_ne
    (hf : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t : ℝ =>
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t ^ 2 • EuclideanSpace.single (1 : Fin 2) 1)) :
    immersionGaussMap 𝓘(ℝ, ℝ) hf 0 ≠ immersionGaussMap 𝓘(ℝ, ℝ) hf 1 :=
  Parabola.immersionGaussMap_curve_ne

/-- For `id : ℝ → ℝ` the map `g` sends `(0, 1)` to `(ℝ, 1)`, not to `(ℝ, -1)`.
Catalogue: ht-con-gauss-map-3. -/
theorem tangentGaussMap_real_id_snd (hf : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ)) :
    ((tangentGaussMap 𝓘(ℝ, ℝ) hf ⟨0, (1 : ℝ)⟩).snd : ℝ) = 1 :=
  tangentGaussMap_id_snd ℝ 0 1

/-- The tangent lines of the parabola `t ↦ (t, t²)` at `t = 0` and `t = 1` are different points of
`P¹`.
Catalogue: ht-con-gauss-map-2. -/
theorem tangentLine_parabola_ne
    (hf : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t : ℝ =>
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t ^ 2 • EuclideanSpace.single (1 : Fin 2) 1)) :
    tangentLine 𝓘(ℝ, ℝ) (finrank_self ℝ) hf 0 ≠ tangentLine 𝓘(ℝ, ℝ) (finrank_self ℝ) hf 1 :=
  Parabola.tangentLine_curve_ne

/-- The normal lines of the parabola `t ↦ (t, t²)` at `t = 0` and `t = 1` are different points of
`P¹`.
Catalogue: ht-con-gauss-map-2. -/
theorem normalLine_parabola_ne
    (hU : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℝ + 1)
    (hf : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t : ℝ =>
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t ^ 2 • EuclideanSpace.single (1 : Fin 2) 1)) :
    normalLine 𝓘(ℝ, ℝ) hU hf 0 ≠ normalLine 𝓘(ℝ, ℝ) hU hf 1 :=
  Parabola.normalLine_curve_ne

/-- For `id : ℝ → ℝ`, reversing the orientation at `0` negates the unit tangent at `0`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitTangent_real_id_neg (o o' : ManifoldOrientation 𝓘(ℝ, ℝ) ℝ)
    (hf : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ)) (h : o'.toFun 0 = -o.toFun 0) :
    (unitTangent 𝓘(ℝ, ℝ) o' (finrank_self ℝ) hf 0 : ℝ) =
      -unitTangent 𝓘(ℝ, ℝ) o (finrank_self ℝ) hf 0 :=
  unitTangent_neg o o' (finrank_self ℝ) hf 0 h

/-- For a curve in the oriented plane `ℝ²`, reversing the orientation of the curve at `0` negates
its unit normal at `0`.
Catalogue: ht-con-gauss-map-2. -/
theorem unitNormal_plane_neg [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1)]
    (ωU : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (1 + 1)))
    (o o' : ManifoldOrientation 𝓘(ℝ, ℝ) ℝ) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hg : IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g)
    (h : o'.toFun 0 = -o.toFun 0) :
    (unitNormal 𝓘(ℝ, ℝ) ωU o' (finrank_self ℝ) hg 0 : EuclideanSpace ℝ (Fin 2)) =
      -unitNormal 𝓘(ℝ, ℝ) ωU o (finrank_self ℝ) hg 0 :=
  unitNormal_neg ωU o o' (finrank_self ℝ) hg 0 h

end Manifold

namespace Grassmannian

/-- Over the line `X = ℝ e₀` of `ℝ²`, the fibre of the universal bundle `γ¹(ℝ^{1+1})` contains
`e₀` and does not contain `e₁`. So this fibre is neither all of `ℝ²` nor the orthogonal
complement `X^⊥ = ℝ e₁`.
Catalogue: ht-def-universal-bundle. -/
theorem universalBundle_fibre_span_single_zero :
    ∃ X : Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + 1))) 1,
      X.1 = Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} ∧
      (∃ p : UniversalBundle 1 1 X,
        (p : EuclideanSpace ℝ (Fin (1 + 1))) = EuclideanSpace.single 0 (1 : ℝ)) ∧
      ¬ ∃ p : UniversalBundle 1 1 X,
        (p : EuclideanSpace ℝ (Fin (1 + 1))) = EuclideanSpace.single 1 (1 : ℝ) := by
  have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (1 + 1))) ≠ 0 := by
    simp only [ne_eq, PiLp.single_eq_zero_iff, one_ne_zero, not_false_eq_true]
  let X : Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
    StiefelManifold.span ⟨fun _ => EuclideanSpace.single 0 (1 : ℝ),
      linearIndependent_unique_iff.2 h0⟩
  have hX : X.1 = Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} := by
    show Submodule.span ℝ (range fun _ : Fin 1 => _) = _
    rw [Set.range_const]
  refine ⟨X, hX, ⟨⟨_, hX ▸ Submodule.mem_span_singleton_self _⟩, rfl⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, h⟩
  change p = _ at h
  subst h
  rw [hX, Submodule.mem_span_singleton] at hp
  obtain ⟨a, ha⟩ := hp
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v 1) ha
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h1
  norm_num at h1

/-- The fibres of `γ¹(ℝ^{1+1})` over the two coordinate lines `ℝ e₀` and `ℝ e₁` of `ℝ²` meet only
in `0`. So no single nonzero subspace of `ℝ²` is the fibre over both lines.
Catalogue: ht-def-universal-bundle. -/
theorem universalBundle_fibres_coordinate_lines :
    ∃ X Y : Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + 1))) 1,
      X.1 = Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} ∧
      Y.1 = Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} ∧
      ∀ (p : UniversalBundle 1 1 X) (q : UniversalBundle 1 1 Y),
        (p : EuclideanSpace ℝ (Fin (1 + 1))) = (q : EuclideanSpace ℝ (Fin (1 + 1))) →
          (p : EuclideanSpace ℝ (Fin (1 + 1))) = 0 := by
  have hne : ∀ i : Fin (1 + 1),
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (1 + 1))) ≠ 0 := fun i => by
    simp only [ne_eq, PiLp.single_eq_zero_iff, one_ne_zero, not_false_eq_true]
  let L : Fin (1 + 1) → Grassmannian ℝ (EuclideanSpace ℝ (Fin (1 + 1))) 1 := fun i =>
    StiefelManifold.span ⟨fun _ => EuclideanSpace.single i (1 : ℝ),
      linearIndependent_unique_iff.2 (hne i)⟩
  have hL : ∀ i, (L i).1 = Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)} := fun i => by
    show Submodule.span ℝ (range fun _ : Fin 1 => _) = _
    rw [Set.range_const]
  refine ⟨L 0, L 1, hL 0, hL 1, ?_⟩
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  change p = q at h
  change p = 0
  rw [hL, Submodule.mem_span_singleton] at hp hq
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v 0) h
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h0
  norm_num at h0
  rw [h0, zero_smul]

end Grassmannian

namespace InfiniteStiefelManifold

/-- In `ℝ^∞` the pair `(e₀, e₀ + e₁)` is a `2`-frame, and no `2`-frame repeats a vector. So a frame
is not an arbitrary pair, and need not be orthonormal.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem exists_frame_single_add_and_not_repeat :
    (∃ v : InfiniteStiefelManifold 2,
      v.1 0 = (show RealInfinity from Finsupp.single 0 1) ∧
        v.1 1 = (show RealInfinity from Finsupp.single 0 1 + Finsupp.single 1 1)) ∧
      ¬ ∃ v : InfiniteStiefelManifold 2, v.1 0 = v.1 1 := by
  refine ⟨⟨⟨![show RealInfinity from Finsupp.single 0 1,
      show RealInfinity from Finsupp.single 0 1 + Finsupp.single 1 1], ?_⟩, rfl, rfl⟩, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • (Finsupp.single 0 1 : ℕ →₀ ℝ) +
        t • (Finsupp.single 0 1 + Finsupp.single 1 1 : ℕ →₀ ℝ) = 0 := hst
    have h0 := DFunLike.congr_fun hst' 0
    have h1 := DFunLike.congr_fun hst' 1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h0 h1
    norm_num at h0 h1
    exact ⟨by linarith, h1⟩
  · rintro ⟨v, hv⟩
    exact absurd (v.2.injective hv) (by decide)

/-- The projection `q : V_n(ℝ^∞) → G_n(ℝ^∞)` sends the frames `(e₀, e₁)` and `(e₀, e₀ + e₁)` to the
same plane, and the `1`-frames `(e₀)` and `(e₁)` to different lines. So `q` is neither injective
on frames nor constant.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem span_frames_eq_and_ne :
    (∀ v w : InfiniteStiefelManifold 2,
      v.1 = ![show RealInfinity from Finsupp.single 0 1,
        show RealInfinity from Finsupp.single 1 1] →
      w.1 = ![show RealInfinity from Finsupp.single 0 1,
        show RealInfinity from Finsupp.single 0 1 + Finsupp.single 1 1] →
      StiefelManifold.span v = StiefelManifold.span w) ∧
    ∀ v w : InfiniteStiefelManifold 1,
      v.1 0 = (show RealInfinity from Finsupp.single 0 1) →
      w.1 0 = (show RealInfinity from Finsupp.single 1 1) →
      StiefelManifold.span v ≠ StiefelManifold.span w := by
  refine ⟨fun v w hv hw => Subtype.ext ?_, fun v w hv hw h => ?_⟩
  · show Submodule.span ℝ (range v.1) = Submodule.span ℝ (range w.1)
    rw [hv, hw, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.union_empty]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro x ((rfl : x = _) | (rfl : x = _))
      · exact Submodule.subset_span (Or.inl rfl)
      · have : (show RealInfinity from Finsupp.single 1 1) =
            (show RealInfinity from Finsupp.single 0 1 + Finsupp.single 1 1) -
              (show RealInfinity from Finsupp.single 0 1) := (add_sub_cancel_left _ _).symm
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span (Or.inr rfl))
          (Submodule.subset_span (Or.inl rfl))
    · rintro x ((rfl : x = _) | (rfl : x = _))
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
          (Submodule.subset_span (Or.inr rfl))
  · have hr : ∀ u : InfiniteStiefelManifold 1, range u.1 = {u.1 0} := fun u => by
      ext x; simp only [mem_range, eq_comm, Fin.exists_fin_one, Fin.isValue, mem_singleton_iff]
    have h' : Submodule.span ℝ (range v.1) = Submodule.span ℝ (range w.1) :=
      congrArg Subtype.val h
    rw [hr, hr, hv, hw] at h'
    have hm : (show RealInfinity from Finsupp.single 0 1) ∈
        Submodule.span ℝ {(show RealInfinity from Finsupp.single 1 1)} :=
      h' ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    have ha' : a • (Finsupp.single 1 1 : ℕ →₀ ℝ) = Finsupp.single 0 1 := ha
    have h0 := DFunLike.congr_fun ha' 0
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul] at h0
    norm_num at h0

/-- Every coordinate of `ℝ^∞` is nonzero on some `1`-frame. So the frames do not all lie in one
finite stage `ℝᵏ`.
Catalogue: ht-con-infinite-stiefel-manifold. -/
theorem exists_frame_apply_ne_zero : ∀ m : ℕ, ∃ v : InfiniteStiefelManifold 1, v.1 0 m ≠ 0 :=
  fun m => ⟨⟨fun _ => show RealInfinity from Finsupp.single m 1,
    linearIndependent_unique_iff.2 (show (Finsupp.single m 1 : ℕ →₀ ℝ) ≠ 0 from
      Finsupp.single_ne_zero.2 one_ne_zero)⟩,
    show (Finsupp.single m 1 : ℕ →₀ ℝ) m ≠ 0 by simp only [Finsupp.single_eq_same, ne_eq,
      one_ne_zero, not_false_eq_true]⟩

end InfiniteStiefelManifold
