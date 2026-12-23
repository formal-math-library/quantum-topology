/-
Tests of the Hermitian line of a connection on a closed oriented surface.
-/
import Canon.ChernSimons.Classical.Line.Sanity
import Canon.Lemmas.ChernSimons.DiscreteGroupLine
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.SlabDeck
import Canon.Lemmas.FurtherTheory.ChernSimons.DeckStep
import Canon.Lemmas.FurtherNotions.ClassicalLine.FiniteGroup
import Canon.FurtherNotions.ClassicalLine
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tests of the Chern–Simons line as a Hermitian line

* It is a line. The norm of an element is the modulus of each of its values, the elements of norm
  one are the unit vectors, and the inner product is the form that the line has as a space of
  functions.
* An isomorphism of connections induces one isometry, and reversal of the orientation one
  conjugate-linear isometry. The line of a disjoint union is the tensor product.
* For a finite group and a cocycle it is the metrized line of the bundle. For a simply connected
  group every section of the bundle gives an isometry onto `ℂ`, and those of two sections differ by
  the cocycle of their gauge transformation.
* The line of the empty surface is `ℂ`. An automorphism over the identity of the two-torus acts by
  `i`.
* For a finite group the line is the metrized line of a cocycle on the classifying space, for a
  compact simply connected group that of the sections of the bundle.
-/

namespace FurtherNotions.ClassicalLineSanity

noncomputable section

open ChernSimons ClassicalLine FiniteGauge MulOpposite
open scoped Manifold ContDiff ComplexConjugate TensorProduct

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (S : SurfaceField I G)

/-- The elements of the Chern–Simons line are the vectors of the Hermitian line. -/
def ofLine : D.line S.surface.orientation S.connection ≃ₗ[ℂ] hermitianLine D S :=
  LinearEquiv.refl ℂ (D.line S.surface.orientation S.connection)

/-- The inner product of two elements of the line can be read at every classifying map and
fundamental cycle. -/
theorem inner_ofLine (ρ σ : D.line S.surface.orientation S.connection) (F y) :
    inner ℂ (ofLine D S ρ) (ofLine D S σ) = conj (ρ.1 F y) * σ.1 F y :=
  lineInner_eq D S ρ σ F y

/-- The norm of an element of the line is the modulus of each of its values. -/
theorem norm_ofLine (σ : D.line S.surface.orientation S.connection) (F y) :
    ‖ofLine D S σ‖ = ‖σ.1 F y‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_ofLine D S σ σ F y, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

/-- The elements of norm one are the unit vectors. -/
theorem norm_eq_one_iff (σ : D.line S.surface.orientation S.connection) :
    @norm (hermitianLine D S) _ σ = 1 ↔ IsUnitVector D σ := by
  refine ⟨fun h F y => (norm_ofLine D S σ F y).symm.trans h, fun h => ?_⟩
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  exact (norm_ofLine D S σ F y).trans (h F y)

/-- The inner product is the form that the line has as a space of functions. -/
theorem inner_ofLine_eq_inner (ρ σ : D.line S.surface.orientation S.connection) :
    inner ℂ (ofLine D S ρ) (ofLine D S σ) = inner ℂ ρ σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  exact (inner_ofLine D S ρ σ F y).trans ((LineSanity.inner_line D ρ σ).1 F y).symm

/-- It is a line. -/
theorem finrank_hermitianLine : Module.finrank ℂ (hermitianLine D S) = 1 := by
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S
  refine finrank_eq_one (ofLine D S u) (fun h => ?_) fun σ =>
    (hspan ((ofLine D S).symm σ)).imp fun c hc => hc.symm
  have h1 : ‖ofLine D S u‖ = 1 := (norm_eq_one_iff D S u).2 hu
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

instance : FiniteDimensional ℂ (hermitianLine D S) :=
  Module.finite_of_finrank_eq_succ (finrank_hermitianLine D S)

variable {S} in
/-- An isomorphism of connections induces exactly one isometry of the Hermitian lines. -/
theorem existsUnique_isometry {S' : SurfaceField I G} (h : S'.Iso S) :
    ∃! Ψ : hermitianLine D S' ≃ₗᵢ[ℂ] hermitianLine D S,
      IsPushforwardOf D h Ψ.toLinearEquiv.toLinearMap := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, IsPushforwardOf D h Ψ :=
    UniversalData.exists_isPushforward (D := D) h.mem_connectionMaps h.preserves h.proj_map
  let Φ : hermitianLine D S' →ₗᵢ[ℂ] hermitianLine D S := ⟨Ψ, fun s => by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    obtain ⟨y', -, hy⟩ := y.exists_eq_push h.base h.preserves
    refine (norm_ofLine D S (Ψ s) F y).trans ?_
    rw [hΨ.apply_eq h.mem_connectionMaps s F hy]
    exact (norm_ofLine D S' s _ y').symm⟩
  refine ⟨Φ.toLinearIsometryEquiv ((finrank_hermitianLine D S').trans
    (finrank_hermitianLine D S).symm), hΨ, fun Ξ hΞ => LinearIsometryEquiv.ext fun s => ?_⟩
  exact LinearMap.congr_fun (hΞ.unique hΨ h.mem_connectionMaps h.preserves) s

/-- Reversal of the orientation induces exactly one conjugate-linear isometry. -/
theorem existsUnique_reversal : ∃! Φ : hermitianLine D S.reverse ≃ₛₗᵢ[starRingEnd ℂ]
    hermitianLine D S, IsReversal D S Φ.toLinearEquiv.toLinearMap := by
  obtain ⟨Φ, hΦ, hi⟩ := exists_isReversal D S
  let Φ' : hermitianLine D S.reverse →ₛₗ[starRingEnd ℂ] hermitianLine D S := Φ
  have hΦ' : Function.Bijective Φ' := hi.bijective
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨y', hy⟩ := y.exists_neg
  refine ⟨⟨LinearEquiv.ofBijective Φ' hΦ', fun s => ?_⟩, hΦ, fun Ξ hΞ =>
    LinearIsometryEquiv.ext fun s => ?_⟩
  · exact (norm_ofLine D S (Φ s) F y).trans
      ((hi.norm_eq s F y F y').trans (norm_ofLine D S.reverse s F y').symm)
  · exact lineOf_ext_apply (F := F) (y := y) ((hΞ s F y y' hy).trans (hΦ s F y y' hy).symm)

variable {S} in
/-- The line of a disjoint union is the tensor product of the lines of its parts. -/
theorem existsUnique_unionProduct {S₁ S₂ : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (h : SurfaceField.IsUnion h₁ h₂) :
    ∃! μ : hermitianLine D S₁ ⊗[ℂ] hermitianLine D S₂ ≃ₗᵢ[ℂ] hermitianLine D S,
      IsUnionProduct D h₁ h₂ (TensorProduct.curry μ.toLinearEquiv.toLinearMap) := by
  obtain ⟨μ, hμ, hb, hu⟩ := exists_isUnionProduct D h
  let μ' : hermitianLine D S₁ →ₗ[ℂ] hermitianLine D S₂ →ₗ[ℂ] hermitianLine D S := μ
  obtain ⟨u₁, hu₁, -⟩ := exists_isUnitVector D S₁
  obtain ⟨u₂, hu₂, -⟩ := exists_isUnitVector D S₂
  have hn : ‖ofLine D S₁ u₁ ⊗ₜ[ℂ] ofLine D S₂ u₂‖ = 1 := by
    rw [TensorProduct.norm_tmul, show ‖ofLine D S₁ u₁‖ = 1 from (norm_eq_one_iff D S₁ u₁).2 hu₁,
      show ‖ofLine D S₂ u₂‖ = 1 from (norm_eq_one_iff D S₂ u₂).2 hu₂, one_mul]
  have hμu : ‖TensorProduct.lift μ' (ofLine D S₁ u₁ ⊗ₜ[ℂ] ofLine D S₂ u₂)‖ = 1 :=
    (norm_eq_one_iff D S _).2 (hu u₁ u₂ hu₁ hu₂)
  have hf : Module.finrank ℂ (hermitianLine D S₁ ⊗[ℂ] hermitianLine D S₂) = 1 := by
    rw [Module.finrank_tensorProduct, finrank_hermitianLine, finrank_hermitianLine]
  refine ⟨⟨LinearEquiv.ofBijective (TensorProduct.lift μ') hb, fun t => ?_⟩, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hf (norm_ne_zero_iff.1
      (hn.symm ▸ one_ne_zero)) t
    rw [map_smul, norm_smul, norm_smul, hn]
    exact congrArg (‖c‖ * ·) hμu
  · exact ⟨h, fun s₁ s₂ F F₁ F₂ y y₁ y₂ => hμ.2 s₁ s₂ F F₁ F₂ y y₁ y₂⟩
  · intro Ξ hΞ
    have key : TensorProduct.curry Ξ.toLinearEquiv.toLinearMap = μ' := by
      obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
      obtain ⟨Φ, hΦ, hΦo⟩ := h.exists_diffeomorph
      obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.contMDiff_base h₂.contMDiff_base hΦo
      exact LinearMap.ext₂ fun s₁ s₂ => lineOf_ext_apply (F := F) (y := y) ((hΞ.2 s₁ s₂ F
        ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.mem_connectionMaps⟩
        ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.mem_connectionMaps⟩ y y₁ y₂ rfl rfl
        hy).trans (hμ.2 s₁ s₂ F _ _ y y₁ y₂ rfl rfl hy).symm)
    refine LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective ?_)
    exact TensorProduct.curry_injective (key.trans (LinearMap.ext₂ fun _ _ => rfl))

variable {S} in
/-- The line of the empty surface is `ℂ`. -/
theorem exists_isometry_complex (hS : IsEmpty S.surface.carrier) :
    ∃ e : hermitianLine D S ≃ₗᵢ[ℂ] ℂ,
      ∀ (σ : D.line S.surface.orientation S.connection) F y, e σ = σ.1 F y := by
  obtain ⟨e, he⟩ := exists_lineEquiv_of_isEmpty D hS
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  exact ⟨⟨(ofLine D S).symm.trans e, fun σ => (congrArg norm (he _ F y)).symm.trans
    (norm_ofLine D S _ F y).symm⟩, fun σ F y => (he σ F y).symm⟩

open AlgebraicTopology PrincipalBundleB Manifold in
/-- **The line of a finite group.** Let the group be finite, where a connection is no datum, and let
`α` be a cocycle with values in the circle on the base of a universal bundle `P` that pulls back,
along a classifying map `c` of the bundle of the data, to the cochain of the data modulo the
integers. Then the Hermitian line is Freed and Quinn's metrized line of `α`, the invariant sections
of the integration lines of the classifying maps. -/
theorem exists_isometry_metrizedLine [DiscreteTopology G] {B : Type} [TopologicalSpace B]
    {P : FiniteGauge.PrincipalBundleB G B} [ContractibleSpace P.TotalSpace]
    {α : singularCochain B (Additive Circle) 3}
    (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0)
    (c : ClassifyingMap P D.bundle.toCovering)
    (hc : ∀ C : SmoothSimplex D.IB D.B 3 →₀ ℤ,
      (chainPhase α (singularChainPush 3 c.base (toSingularChain 3 C)) : ℂ) = D.cochainPhase C) :
    ∃ Ψ : metrizedLine P α hα S.bundle.toCovering ≃ₗᵢ[ℂ] hermitianLine D S,
      ∀ l F y (f : ClassifyingMap P S.bundle.toCovering),
        (∀ q : S.bundle.E, f.toMap q = c.toMap (F.1 q)) →
          ((ofLine D S).symm (Ψ l)).1 F y = l f (ChernSimons.toFundamentalCycle y) := by
  choose s hs using exists_mem_line (S := S) (hα := hα) c hc
  choose f hf using exists_compositeMap (S := S) c
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  let Φ : metrizedLine P α hα S.bundle.toCovering →ₗᵢ[ℂ] hermitianLine D S :=
    { toFun l := ofLine D S (s l)
      map_add' l l' := congrArg (ofLine D S) (lineOf_ext_apply (F := F) (y := y)
        ((hs _ F y _ (hf F)).trans
          (congrArg₂ (· + ·) (hs l F y _ (hf F)) (hs l' F y _ (hf F))).symm))
      map_smul' a l := congrArg (ofLine D S) (lineOf_ext_apply (F := F) (y := y)
        ((hs _ F y _ (hf F)).trans (congrArg (a * ·) (hs l F y _ (hf F))).symm))
      norm_map' l := (norm_ofLine D S (s l) F y).trans ((congrArg norm (hs l F y _ (hf F))).trans
        (metrizedLine.norm_eq l _ _).symm) }
  have h := metrizedLine.finrank_eq_one P hα S.bundle.toCovering
  have := Module.finite_of_finrank_eq_succ h
  exact ⟨Φ.toLinearIsometryEquiv (h.trans (finrank_hermitianLine D S).symm), hs⟩

open LineSanity in
/-- **The line of sections.** For a compact simply connected group the Hermitian line of a
connection `η` on a bundle `Q` is Freed's line of the functions `f` of the sections of `Q` with
`f(q · g) = c_Y(q^*η, g) f(q)`, and every section identifies it with `ℂ`. -/
theorem exists_sectionMap [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    {Q : SurfaceBundle I G} (η : Q.Connection) :
    ∃ Φ : hermitianLine D (Q.field η) →ₗ[ℂ] Sections Q → ℂ,
      Set.range Φ = invariantFunctions D η ∧
        ∀ q, (Function.Bijective fun v => Φ v q) ∧ ∀ v w, inner ℂ v w = conj (Φ v q) * Φ w q := by
  obtain ⟨h₁, h₂⟩ := range_sectionMap D η
  exact ⟨sectionMap D η ∘ₗ (ofLine D (Q.field η)).symm.toLinearMap,
    ((ofLine D (Q.field η)).symm.surjective.range_comp _).trans h₁, fun q => ⟨(h₂ q).1,
      fun v w => (inner_ofLine_eq_inner D (Q.field η) v w).trans ((h₂ q).2 v w)⟩⟩

end General

section Sections

open LineSanity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {Q : SurfaceBundle I G} (η : Q.Connection)

/-- **The line of a simply connected group.** For a compact simply connected group every section `q`
of the bundle gives an isometry of the Hermitian line onto `ℂ`, and that of the section `q · g` is
the one of `q` times the number `c_Y(q^*η, g)`. -/
theorem exists_isometry_section : ∃ τ : Sections Q → (hermitianLine D (Q.field η) ≃ₗᵢ[ℂ] ℂ),
    ∀ q q' g, (∀ x, q'.1 x = op (g x) • q.1 x) →
      ∃ z, IsCocycleValue D η q g z ∧ ∀ σ, τ q' σ = z * τ q σ := by
  obtain ⟨hr, hs⟩ := range_sectionMap D η
  let τ (q : Sections Q) : hermitianLine D (Q.field η) ≃ₗ[ℂ] ℂ :=
    (ofLine D (Q.field η)).symm.trans
      (LinearEquiv.ofBijective (LinearMap.proj q ∘ₗ sectionMap D η) (hs q).1)
  have hτ (q : Sections Q) (σ : hermitianLine D (Q.field η)) : ‖τ q σ‖ = ‖σ‖ := by
    have h := (inner_ofLine_eq_inner D (Q.field η) ((ofLine D (Q.field η)).symm σ)
      ((ofLine D (Q.field η)).symm σ)).trans ((hs q).2 _ _)
    rw [LinearEquiv.apply_symm_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖σ‖ ^ 2 = ‖τ q σ‖ ^ 2 := Complex.ofReal_injective ((Complex.ofReal_pow _ 2).trans h)
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h').symm
  refine ⟨fun q => ⟨τ q, hτ q⟩, fun q q' g hg => ?_⟩
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D (Q.field η)
  have hi : sectionMap D η u ∈ invariantFunctions D η := hr ▸ ⟨u, rfl⟩
  obtain ⟨z, hz, h⟩ := hi q q' g hg
  refine ⟨z, hz, fun σ => ?_⟩
  obtain ⟨c, hc⟩ := hspan ((ofLine D (Q.field η)).symm σ)
  have hσ (q : Sections Q) : τ q σ = c * sectionMap D η u q := by
    show sectionMap D η ((ofLine D (Q.field η)).symm σ) q = _
    rw [hc, map_smul]
    rfl
  show τ q' σ = z * τ q σ
  rw [hσ, hσ, h, mul_left_comm]

end Sections

section FiniteGroup

open AlgebraicTopology

/-- **The line of a finite group.** Every cocycle `α` of degree three on the base of a universal
bundle of a finite group, with values in the circle, has universal data whose Hermitian lines are
the metrized lines of `α`: the bundle of the data has a map `Φ` to the universal bundle, and an
element `l` of the metrized line goes to the function with the value `l(Φ ∘ F, y)` at a classifying
map `F` and a fundamental cycle `y`. -/
theorem exists_universalData_isometry {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G] [LieGroup (𝓡 0) ∞ G]
    [IsTopologicalGroup G] {B : Type} [TopologicalSpace B] [T2Space B] [ParacompactSpace B]
    (P : FiniteGauge.PrincipalBundleB G B) [ContractibleSpace P.TotalSpace]
    (α : singularCochain B (Additive Circle) 3)
    (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0) :
    letI : MulAction G P.TotalSpace := MulAction.compHom P.TotalSpace (MulEquiv.inv' G).toMonoidHom
    ∃ (lam : singularCohomologyB ℤ B ℤ 4) (D : UniversalData (𝓡 0) G P.proj lam)
      (Φ : C(D.bundle.E, P.TotalSpace)), (∀ (g : G) p, Φ (op g • p) = op g • Φ p) ∧
        ∀ S : SurfaceField (𝓡 0) G,
          ∃ e : metrizedLine P α hα S.bundle.toCovering ≃ₗᵢ[ℂ] hermitianLine D S,
            ∀ (l : metrizedLine P α hα S.bundle.toCovering) F (y : Manifold.SmoothFundamentalCycle
              S.surface.orientation 2)
              (f : FiniteGauge.PrincipalBundleB.ClassifyingMap P S.bundle.toCovering),
              (∀ q, f.toMap q = Φ (F.1 q)) →
                (show D.line S.surface.orientation S.connection from e l).1 F y =
                  l f ⟨Manifold.toSingularChain 2 y.chain, y.isFundamentalCycle⟩ :=
  ClassicalLine.exists_isometry_metrizedLine P α hα

end FiniteGroup

section Deck

open FurtherTheory.DeckStep

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The step of the bundle of four tori over the two-torus moves no point of the surface, and its
isometry of the Hermitian line is `i`. -/
theorem inner_deck (Ψ : hermitianLine FiniteLevel.data slabField ≃ₗᵢ[ℂ]
    hermitianLine FiniteLevel.data slabField)
    (hΨ : IsPushforwardOf FiniteLevel.data deckIso Ψ.toLinearEquiv.toLinearMap) (σ) :
    inner ℂ σ (Ψ σ) = Complex.I * ‖σ‖ ^ 2 := by
  have h : Ψ σ = Complex.I • σ :=
    LinearMap.congr_fun (FiniteLevel.eq_smul_id_of_isPushforward_deck hΨ) σ
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

end Deck

end

end FurtherNotions.ClassicalLineSanity
