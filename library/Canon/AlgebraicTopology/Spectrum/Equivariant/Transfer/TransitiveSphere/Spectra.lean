import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GInnerProductSpace
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeAction

/-!
# Orthogonal spectra of a representation that is transitive on the unit sphere

The spectra and the points from which the morphisms of a faithful representation, transitive on
its unit sphere, are made.

## Main definitions

* `ComplementaryLemmas.shift U X`: the shift `sh_U X` of a coordinate-free orthogonal spectrum.
* `ComplementaryLemmas.embeddingSuspension ρ`: the suspension spectrum `Σ^∞_+ L_{G,V}`.
* `ComplementaryLemmas.complementRep V v`: the representation of the stabilizer of a unit vector `v` on
  the orthogonal complement of `v`.
-/

open CategoryTheory MonoidalCategory Topology OrthogonalEmbeddingSpace Filter
open scoped OnePoint

universe u

noncomputable section

namespace ComplementaryLemmas

/-- A continuous map `f : X → Y` extends continuously by `∞ ↦ ∞` if `n x ≤ n' (f x)` for a
continuous function `n'` on `Y` and a function `n` on `X` whose sublevel sets are compact. -/
theorem continuous_onePointMap_of_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {n : X → ℝ} {n' : Y → ℝ} (hn' : Continuous n')
    (hle : ∀ x, n x ≤ n' (f x)) (hn : ∀ R, IsClosed {x | n x ≤ R} ∧ IsCompact {x | n x ≤ R}) :
    Continuous (OnePoint.map f) := by
  refine OnePoint.continuous_map hf
    ((hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun K hK => ?_)
  obtain ⟨R, hR⟩ := (hK.2.image hn').bddAbove
  exact ⟨_, hn R, fun x hx hxK => hx ((hle x).trans (hR ⟨_, hxK, rfl⟩))⟩

section Shift

/-- `f ↦ f ⊕ U`, `O(V, W) → O(V ⊕ U, W ⊕ U)`, is continuous. -/
theorem continuous_lpSum_id {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] :
    Continuous fun f : OrthogonalEmbeddingSpace V W => f.lpSum (OrthogonalEmbeddingSpace.id U) := by
  have h : ∀ p : OrthogonalComplementBundle V W, ∃ q : OrthogonalComplementBundle
      (WithLp 2 (V × U)) (WithLp 2 (W × U)), OrthogonalEmbeddingSpace.lpSum (OnePoint.some p)
        (OrthogonalEmbeddingSpace.id U) = OnePoint.some q ∧
      (∀ x, q.1.1 x = WithLp.toLp 2 (p.1.1 x.fst, x.snd)) ∧ q.1.2 = WithLp.toLp 2 (p.1.2, 0) :=
    fun p => ⟨_, rfl, fun _ => rfl, rfl⟩
  choose q hq hq₁ hq₂ using h
  have e : (fun f : OrthogonalEmbeddingSpace V W => f.lpSum (OrthogonalEmbeddingSpace.id U)) =
      OnePoint.map q := by
    funext f
    induction f using OnePoint.rec with
    | infty => rfl
    | coe p => exact hq p
  rw [e]
  refine continuous_onePointMap_of_le (n := fun p => ‖p.1.2‖) (n' := fun p => ‖p.1.2‖) ?_
    (continuous_snd.comp continuous_subtype_val).norm (fun p => ?_) (isClosed_isCompact_bundle V W)
  · refine Topology.IsInducing.subtypeVal.continuous_iff.2
      (Continuous.prodMk (continuous_clm_apply.2 fun x => ?_) ?_)
    · simp only [hq₁]
      exact (WithLp.prod_continuous_toLp 2 W U).comp (((ContinuousLinearMap.apply ℝ W
        x.fst).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          continuous_const)
    · simp only [hq₂]
      exact (WithLp.prod_continuous_toLp 2 W U).comp
        ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)
  · rw [hq₂]
    simp

/-- The shift `sh_U X` of a coordinate-free orthogonal spectrum `X` by an inner product space `U`:
its value at `W` is `X(W ⊕ U)`, on which a point `f` of `O(W, W')` acts as `f ⊕ U`. -/
def shift (U : LinearIsometryEquivCat.{u}) (X : CoordinateFreeOrthogonalSpectrum.{u}) :
    CoordinateFreeOrthogonalSpectrum.{u} where
  X W := X.X (W ⊗ U)
  base W := X.base (W ⊗ U)
  act W W' x f := X.act (W ⊗ U) (W' ⊗ U) x (f.lpSum (OrthogonalEmbeddingSpace.id U.carrier))
  continuous_act W W' := (X.continuous_act (W ⊗ U) (W' ⊗ U)).comp
    (continuous_fst.prodMk ((continuous_lpSum_id U.carrier).comp continuous_snd))
  act_base W W' f := X.act_base _ _ _
  act_infty W W' x := X.act_infty _ _ x
  act_id W x := (congrArg (X.act (W ⊗ U) (W ⊗ U) x)
    (OrthogonalEmbeddingCat.lpSumFunctor.map_id (⟨W⟩, ⟨U⟩))).trans (X.act_id _ x)
  act_comp W W' W'' x f g := by
    refine (X.act_comp _ _ _ _ _ _).trans (congrArg (X.act (W ⊗ U) (W'' ⊗ U) x) ?_)
    induction f using OnePoint.rec with
    | infty => rfl
    | coe p =>
      induction g using OnePoint.rec with
      | infty => rfl
      | coe q =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl)
          ?_))
        change WithLp.toLp 2 (q.1.1 p.1.2, (0 : U.carrier)) +
          WithLp.toLp 2 (q.1.2, (0 : U.carrier)) =
            WithLp.toLp 2 (q.1.1 p.1.2 + q.1.2, (0 : U.carrier))
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]

end Shift

section Suspension

variable {V W W' W'' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

variable (V W) in
/-- The product `L(V, W) × W` of the space of isometric embeddings `V → W` with `W`. -/
abbrev EmbeddingProduct : Type u := {φ : V →L[ℝ] W // ∀ v, ‖φ v‖ = ‖v‖} × W

/-- An isometry `g` of `V` acts on `L(V, W) × W` by `(φ, w) ↦ (φ ∘ g, w)`. -/
def EmbeddingProduct.precomp (g : V ≃ₗᵢ[ℝ] V) (p : EmbeddingProduct V W) : EmbeddingProduct V W :=
  (⟨p.1.1.comp g.toLinearIsometry.toContinuousLinearMap,
    fun v => (p.1.2 (g v)).trans (g.norm_map v)⟩, p.2)

/-- A point `(ψ, w')` of `O(W, W')` acts on `S^W ∧ L(V, W)₊` by
`(φ, w) ↦ (ψ ∘ φ, ψ w + w')`. -/
def EmbeddingProduct.act : OnePoint (EmbeddingProduct V W) → OrthogonalEmbeddingSpace W W' →
    OnePoint (EmbeddingProduct V W')
  | OnePoint.some p, OnePoint.some q =>
    OnePoint.some (⟨q.1.1.comp p.1.1, fun v => (q.2.1 _).trans (p.1.2 v)⟩, q.1.1 p.2 + q.1.2)
  | _, _ => ∞

variable {G : Type*} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V))

variable (W) in
/-- The based space `S^W ∧ (L(V, W)/G)₊`: the orbits of `G` on the one-point compactification
of `L(V, W) × W`, which is `S^W ∧ L(V, W)₊`, as `L(V, W)` is compact. -/
abbrev EmbeddingLevel : Type u :=
  Quot fun x y : OnePoint (EmbeddingProduct V W) => ∃ g, y = OnePoint.map (.precomp (ρ g)) x

variable {ρ}

/-- `O(W, W')` acts on the spaces `S^W ∧ (L(V, W)/G)₊`. -/
def EmbeddingLevel.act (x : EmbeddingLevel W ρ) (f : OrthogonalEmbeddingSpace W W') :
    EmbeddingLevel W' ρ :=
  Quot.map (fun y => EmbeddingProduct.act y f) (fun y _ ⟨g, hg⟩ => ⟨g, by
    subst hg
    induction y using OnePoint.rec <;> induction f using OnePoint.rec <;> rfl⟩) x

variable (ρ) in
/-- The point `w ∧ Id·G` of `S^V ∧ (L(V, V)/G)₊`. -/
def suspensionPoint (w : OnePoint V) : EmbeddingLevel V ρ :=
  Quot.mk _ (OnePoint.map (fun w => (⟨ContinuousLinearMap.id ℝ V, fun _ => rfl⟩, w)) w)

/-- The isometric embeddings `A → B` form a closed set of continuous linear maps. -/
theorem isClosed_isometries (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    IsClosed {φ : A →L[ℝ] B | ∀ v, ‖φ v‖ = ‖v‖} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_eq
    (ContinuousLinearMap.apply ℝ B v).continuous.norm continuous_const

/-- The parts `‖w‖ ≤ R` of `L(A, B) × B` are closed and compact. -/
theorem isClosed_isCompact_product (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (R : ℝ) : IsClosed {p : EmbeddingProduct A B | ‖p.2‖ ≤ R} ∧
      IsCompact {p : EmbeddingProduct A B | ‖p.2‖ ≤ R} := by
  have : CompactSpace {φ : A →L[ℝ] B // ∀ v, ‖φ v‖ = ‖v‖} := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : A →L[ℝ] B) 1).of_isClosed_subset (isClosed_isometries A B)
      fun φ hφ => mem_closedBall_zero_iff.2
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hφ v, one_mul]))
  refine ⟨isClosed_le continuous_snd.norm continuous_const, ?_⟩
  have h := (isCompact_univ (X := {φ : A →L[ℝ] B // ∀ v, ‖φ v‖ = ‖v‖})).prod
    (isCompact_closedBall (0 : B) R)
  convert h using 1
  ext p
  simp

/-- `O(B, C)` acts continuously on the spaces `S^B ∧ L(A, B)₊`. -/
theorem EmbeddingProduct.continuous_act (A B C : Type u) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [FiniteDimensional ℝ C] :
    Continuous fun p : OnePoint (EmbeddingProduct A B) × OrthogonalEmbeddingSpace B C =>
      EmbeddingProduct.act p.1 p.2 := by
  refine continuous_prod_of_proper (f := fun r : EmbeddingProduct A B ×
      OrthogonalComplementBundle B C =>
    ((⟨r.2.1.1.comp r.1.1.1, fun v => (r.2.2.1 _).trans (r.1.1.2 v)⟩,
      r.2.1.1 r.1.2 + r.2.1.2) : EmbeddingProduct A C)) ?_ (fun _ _ => rfl)
    (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  · have h₂ := continuous_subtype_val.comp (continuous_snd : Continuous
      fun r : EmbeddingProduct A B × OrthogonalComplementBundle B C => r.2)
    exact (((continuous_fst.comp h₂).clm_comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).subtype_mk _).prodMk
        (((continuous_fst.comp h₂).clm_apply (continuous_snd.comp continuous_fst)).add
          (continuous_snd.comp h₂))
  · obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
    refine ⟨_, _, (isClosed_isCompact_product A B R).1, (isClosed_isCompact_product A B R).2,
      (isClosed_isCompact_bundle B C R).1, (isClosed_isCompact_bundle B C R).2, fun p q h => ?_⟩
    have hR' : ‖q.1.1 p.2 + q.1.2‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨_, h, rfl⟩)
    exact ⟨(norm_le_norm_apply_add q p.2).1.trans hR', (norm_le_norm_apply_add q p.2).2.trans hR'⟩

end Suspension

/-- The orthogonal spectrum `Σ^∞_+ L_{G,V}` of a representation `ρ` of `G` on `V`, the suspension
spectrum of the orthogonal space `W ↦ L(V, W)/G` of isometric embeddings modulo `G`. Its value at
`W` is `S^W ∧ (L(V, W)/G)₊`. -/
def embeddingSuspension {V : LinearIsometryEquivCat.{u}} {G : Type*} [Group G]
    (ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)) : CoordinateFreeOrthogonalSpectrum.{u} where
  X W := EmbeddingLevel W.carrier ρ
  base W := Quot.mk _ ∞
  act _ _ x f := x.act f
  continuous_act W W' := by
    have := locallyCompactSpace' W.carrier W'.carrier
    refine isQuotientMap_quot_mk.continuous_lift_prod_left
      (g := fun p : EmbeddingLevel W.carrier ρ × OrthogonalEmbeddingSpace W.carrier W'.carrier =>
        p.1.act p.2) ?_
    exact continuous_quot_mk.comp (EmbeddingProduct.continuous_act V.carrier W.carrier W'.carrier)
  act_base _ _ _ := rfl
  act_infty W W' x := by
    obtain ⟨y⟩ := x
    induction y using OnePoint.rec <;> rfl
  act_id W x := by
    obtain ⟨y⟩ := x
    induction y using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exact congrArg (fun z => Quot.mk _ (OnePoint.some z))
        (Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)) (add_zero _))
  act_comp U W W' x f g := by
    obtain ⟨y⟩ := x
    induction y using OnePoint.rec <;> induction f using OnePoint.rec <;>
      induction g using OnePoint.rec
    case coe.coe.coe p q r =>
      refine congrArg (fun z => Quot.mk _ (OnePoint.some z)) (Prod.ext (Subtype.ext rfl) ?_)
      exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
    all_goals rfl

section Transitive

variable {G : Type} [Group G] [TopologicalSpace G] (V : GInnerProductSpace.{0, 0} G)
  (v : Metric.sphere (0 : V) 1)

/-- The stabilizer `H` of the unit vector `v`. -/
def stabilizer : Subgroup G where
  carrier := {g | V.act g v = v}
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, hg]
  one_mem' := by rw [Set.mem_ofPred_eq, map_one, LinearIsometryEquiv.coe_one, id_eq]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, map_inv]
    exact (V.act g).symm_apply_eq.2 hg.symm

/-- The orthogonal complement `L` of the unit vector `v`. -/
abbrev complement : Submodule ℝ V := (Submodule.span ℝ {(v : V)})ᗮ

variable {V v} in
/-- `H` preserves `L`. -/
theorem act_mem_complement (h : stabilizer V v) {x : V} (hx : x ∈ complement V v) :
    V.act h x ∈ complement V v := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
  rw [← h.2, LinearIsometryEquiv.inner_map_map, hx]

/-- The representation of `H` on `L`. -/
abbrev complementRep : GInnerProductSpace.{0, 0} (stabilizer V v) where
  carrier := complement V v
  act :=
    { toFun := fun h =>
        { toFun := fun x => ⟨V.act h x, act_mem_complement h x.2⟩
          invFun := fun x => ⟨V.act (h⁻¹ : stabilizer V v) x, act_mem_complement h⁻¹ x.2⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _)
          left_inv := fun x => Subtype.ext (by
            change V.act (h⁻¹ : stabilizer V v) (V.act h x) = x
            rw [← Function.comp_apply (f := V.act _), ← LinearIsometryEquiv.coe_mul, ← map_mul]
            simp)
          right_inv := fun x => Subtype.ext (by
            change V.act h (V.act (h⁻¹ : stabilizer V v) x) = x
            rw [← Function.comp_apply (f := V.act _), ← LinearIsometryEquiv.coe_mul, ← map_mul]
            simp)
          norm_map' := fun x => (V.act h).norm_map x }
      map_one' := LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change V.act ((1 : stabilizer V v) : G) x = x
        simp)
      map_mul' := fun h k => LinearIsometryEquiv.ext fun x => Subtype.ext (by
        change V.act ((h * k : stabilizer V v) : G) x = V.act h (V.act k x)
        simp) }
  continuous_act x := ((V.continuous_act x).comp continuous_subtype_val).subtype_mk _

/-- `⟨v, v⟩ = 1`. -/
theorem inner_self_eq_one : inner ℝ (v : V) (v : V) = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2, one_pow]

variable {V v} in
/-- `v` is orthogonal to `L`. -/
theorem inner_complement (x : complement V v) : inner ℝ (v : V) (x : V) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2

/-- The isometry `ψ : L ⊕ ℝ ≅ V`, `(x, t) ↦ x + t v`. -/
def psi : WithLp 2 (complement V v × ℝ) ≃ₗᵢ[ℝ] V where
  toFun x := x.fst + x.snd • (v : V)
  map_add' x y := by
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add, add_smul]
    abel
  map_smul' c x := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, smul_add, smul_eq_mul,
      mul_smul, RingHom.id_apply]
  invFun y := WithLp.toLp 2 (⟨y - inner ℝ (v : V) y • (v : V),
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_one, mul_one, sub_self])⟩,
    inner ℝ (v : V) y)
  left_inv x := by
    have h : inner ℝ (v : V) ((x.fst : V) + x.snd • (v : V)) = x.snd := by
      rw [inner_add_right, inner_complement, inner_smul_right, inner_self_eq_one, mul_one, zero_add]
    refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) h)
    change (x.fst : V) + x.snd • (v : V) -
      inner ℝ (v : V) ((x.fst : V) + x.snd • (v : V)) • (v : V) = x.fst
    rw [h, add_sub_cancel_right]
  right_inv y := sub_add_cancel _ _
  norm_map' x := by
    change ‖(x.fst : V) + x.snd • (v : V)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg ((x.fst : V) + x.snd • (v : V))),
      pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real (by
        rw [inner_smul_right, real_inner_comm, inner_complement, mul_zero]), norm_smul,
      mem_sphere_zero_iff_norm.1 v.2, mul_one, ← pow_two, ← pow_two]
    rfl

variable {V}

/-- The point `(g|_L, s g v)` of the bundle over the isometric embeddings of `L` in `V`. -/
def radialPoint (g : G) (s : ℝ) : OrthogonalComplementBundle (complement V v) V :=
  ⟨((V.act g).toContinuousLinearEquiv.toContinuousLinearMap.comp (complement V v).subtypeL,
    s • V.act g v), fun x => (V.act g).norm_map x, fun x => by
      change inner ℝ (V.act g x) (s • V.act g v) = 0
      rw [inner_smul_right, LinearIsometryEquiv.inner_map_map, real_inner_comm, inner_complement,
        mul_zero]⟩

/-- The point `ψ⁻¹·G` of `(sh F_{G,V})(L) = O(V, L ⊕ ℝ)/G`. -/
def psiPoint : (shift ⟨ℝ⟩ (semifreeLevelSpectrum (V := ⟨V⟩) V.act)).X ⟨complement V v⟩ :=
  Quot.mk _ (OnePoint.some ⟨((psi V v).symm.toContinuousLinearEquiv.toContinuousLinearMap, 0),
    (psi V v).symm.norm_map, fun _ => inner_zero_right _⟩)

end Transitive

end ComplementaryLemmas
