/-
The gauge transformations of the bundle of four tori over the two-torus.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.FiniteLevel.Slab
import Canon.Lemmas.ChernSimons.LineOperations

/-!
# The gauge transformations of the bundle of four tori over the torus

The bundle of four tori over the two-torus has one connection, which is flat, and every gauge
transformation is the action of one element of the group, which is central. For universal data
with the quarter class one of them, the step to the next torus, multiplies the line by `i` when it
pushes forward and by `-i` when it pulls back.

## Main definitions

* `ChernSimons.FiniteLevel.slabBundle`, `ChernSimons.FiniteLevel.slabConnection`
* `ChernSimons.FiniteLevel.deckGauge`: the step, as a gauge transformation.

## Main results

* `ChernSimons.FiniteLevel.isLocallyConstantCentral_slab`
* `ChernSimons.FiniteLevel.eq_smul_id_of_isPushforward_deck`
* `ChernSimons.FiniteLevel.eq_smul_id_of_isPushforward_deck_symm`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff
open ChernSimons.CircleTorus (squareChain)

noncomputable section

namespace ChernSimons

section Shift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {A : P.Connection} {ψ : P.bundle.E → P.bundle.E}
  {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
    D.line (P.field A).surface.orientation (P.field A).connection}
  {F₀ F₁ : PrincipalBundle.connectionMaps D.connection A.1} {c : ℂ}
  {y : Manifold.SmoothFundamentalCycle P.surface.orientation 2}

/-- If the sections at `F₀ ∘ ψ` are `c` times those at `F₀`, the map of lines of `ψ` is `c`. -/
theorem eq_smul_id_of_shift
    (hΨ : D.IsPushforward ψ (Diffeomorph.refl (𝓡 2) P.surface.carrier ∞) Ψ)
    (hd : ∀ q, F₁.1 q = F₀.1 (ψ q))
    (hi : ∀ σ : D.line (P.field A).surface.orientation (P.field A).connection,
      σ.1 F₁ y = c * σ.1 F₀ y) :
    Ψ = c • LinearMap.id :=
  LinearMap.ext fun σ => lineOf_ext_apply (F := F₀) (y := y)
    ((hΨ.2.2.2 σ F₀ F₁ y y (funext hd) (pushChain_eq_self _ (fun _ => rfl) 2 _).symm).trans (hi σ))

/-- If the sections at `F₁` are `c` times those at `F₁ ∘ ψ`, the map of lines of `ψ` is the
inverse `d` of `c`. -/
theorem eq_smul_id_of_shift_back
    (hΨ : D.IsPushforward ψ (Diffeomorph.refl (𝓡 2) P.surface.carrier ∞) Ψ)
    (hd : ∀ q, F₀.1 q = F₁.1 (ψ q))
    (hi : ∀ σ : D.line (P.field A).surface.orientation (P.field A).connection,
      σ.1 F₁ y = c * σ.1 F₀ y) {d : ℂ} (hc : d * c = 1) :
    Ψ = d • LinearMap.id :=
  LinearMap.ext fun σ => lineOf_ext_apply (F := F₀) (y := y) (by
    have e : (Ψ σ).1 F₁ y = σ.1 F₀ y :=
      hΨ.2.2.2 σ F₁ F₀ y y (funext hd) (pushChain_eq_self _ (fun _ => rfl) 2 _).symm
    show (Ψ σ).1 F₀ y = d * σ.1 F₀ y
    rw [← e, hi, ← mul_assoc, hc, one_mul])

end Shift

namespace FiniteLevel

attribute [local instance] charts lieGroup cyclicCharts isManifold_cyclic

/-- The bundle of four tori as a bundle over a surface. -/
@[reducible] def slabBundle : SurfaceBundle (𝓡 0) Gauge where
  surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
  EQ := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2))
  IQ := (𝓡 0).prod (𝓡 2)
  bundle := slab
  isSmooth := isSmooth_slab

/-- The connection of the bundle of four tori. -/
abbrev slabConnection : slabBundle.Connection := ⟨0, isConnection_slab⟩

/-- The step to the next torus, a gauge transformation. -/
def deckGauge : slabBundle.Gauge where
  toDiffeomorph :=
    { toFun := deck
      invFun := fun p => .of (p.pair.1 + -1, p.pair.2)
      left_inv := fun p => congrArg SlabTotal.of (Prod.ext (add_neg_cancel_right p.pair.1 1) rfl)
      right_inv := fun p => congrArg SlabTotal.of (Prod.ext (neg_add_cancel_right p.pair.1 1) rfl)
      contMDiff_toFun := contMDiff_deck
      contMDiff_invFun :=
        (contMDiff_of_discreteTopology (f := fun n : ZMod 4 => n + -1)).prodMap
          (contMDiff_id : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : FlatTorus 2 → FlatTorus 2)) }
  proj_apply _ := rfl
  map_smul g q := deck_smul (op g) q

/-- Every gauge transformation fixes the connection. -/
theorem isPullback_slab (φ : slabBundle.Gauge) :
    slabBundle.IsPullback φ slabConnection slabConnection :=
  funext fun _ => ContinuousLinearMap.ext fun _ =>
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The connection is flat. -/
theorem slabConnection_mem_flatConnections :
    slabConnection.1 ∈ slabBundle.bundle.flatConnections (𝓡 0) slabBundle.IQ slabBundle.isSmooth :=
  ⟨slabConnection.2, fun _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- A gauge transformation of the bundle is the action of one element of the group. -/
theorem exists_gauge_eq_smul (φ : slabBundle.Gauge) :
    ∃ g : Gauge, ∀ q, φ.toDiffeomorph q = op g • q := by
  have hex : ∀ q : SlabTotal, ∃ g : Gauge, φ.toDiffeomorph q = op g • q := fun q => by
    obtain ⟨g, hg⟩ := slabQuad_eq_iff.1 (φ.proj_apply q)
    exact ⟨g.unop, hg.symm⟩
  choose g hg using hex
  have hfree : ∀ (a b : Gauge) (p : SlabTotal), op a • p = op b • p → a = b := fun a b p h => by
    have h' := congrArg TorusTotal.point ((moved_smul 0 (op a) p).symm.trans
      ((congrArg (moved 0) h).trans (moved_smul 0 (op b) p)))
    exact shift_injective (add_right_cancel h')
  -- the element does not change on each torus
  have hloc : IsLocallyConstant g := IsLocallyConstant.iff_eventually_eq _ |>.2 fun q => by
    have hc : @Continuous SlabTotal SlabTotal _ _ (fun p => φ.toDiffeomorph p) :=
      φ.toDiffeomorph.continuous
    have hne : ∀ a : Gauge, a ≠ g q → ∀ᶠ p in nhds q, φ.toDiffeomorph p ≠ op a • p := fun a ha =>
      (isOpen_ne_fun hc (g := fun p : SlabTotal => op a • p)
        (contMDiff_slabShift (op a)).continuous).mem_nhds fun h =>
          ha (hfree _ _ q (h.symm.trans (hg q)))
    filter_upwards [Filter.eventually_all.2 fun a : {a : Gauge // a ≠ g q} => hne a.1 a.2] with p hp
    exact not_not.1 fun h => hp ⟨g p, h⟩ (hg p)
  have hplane : ∀ (n : ZMod 4) (x : FlatTorus 2), g (.of (n, x)) = g (.of (n, 0)) := fun n x => by
    have : PreconnectedSpace (FlatTorus 2) :=
      (FlatTorus.proj_surjective).denseRange.preconnectedSpace
      (FlatTorus.contMDiff_proj 1).continuous
    exact (hloc.comp_continuous (f := fun x : FlatTorus 2 => SlabTotal.of (n, x))
      (continuous_const.prodMk continuous_id)).apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ x) (Set.mem_univ 0)
  -- and the group permutes the tori transitively
  have hinv : ∀ (a : Gauge) (q : SlabTotal), g (op a • q) = g q := fun a q => by
    refine hfree _ _ (op a • q) ?_
    have e : op a • op (g q) • q = op (g q) • op a • q := by
      rw [← mul_smul, ← mul_smul, mul_comm]
    exact (hg _).symm.trans ((φ.map_smul a q).trans ((congrArg (op a • ·) (hg q)).trans e))
  refine ⟨g (.of (0, 0)), fun q => ?_⟩
  let a : Gauge := Multiplicative.ofAdd (Pi.single 0 (SlabTotal.pair q).1)
  have ha : op a • SlabTotal.of (0, 0) = SlabTotal.of ((SlabTotal.pair q).1, tailShift a + 0) :=
    congrArg SlabTotal.of
      (Prod.ext (show Multiplicative.toAdd a 0 + 0 = (SlabTotal.pair q).1 by simp [a]) rfl)
  refine (hg q).trans (congrArg (fun b => op b • q) ?_)
  exact (hplane _ (SlabTotal.pair q).2).trans
    ((hplane _ (tailShift a + 0)).symm.trans ((congrArg g ha).symm.trans (hinv a _)))

/-- Every gauge transformation of the bundle is locally constant central. -/
theorem isLocallyConstantCentral_slab (φ : slabBundle.Gauge) :
    slabBundle.IsLocallyConstantCentral φ := by
  obtain ⟨g, hg⟩ := exists_gauge_eq_smul φ
  exact ⟨LocallyConstant.const _ g,
    fun _ => Subgroup.mem_center_iff.2 fun h => mul_comm h g, hg⟩

/-- At some pair of classifying maps, related by the step, the sections differ by the factor `i`. -/
theorem exists_shifted_maps :
    ∃ (F₀ F₁ : PrincipalBundle.connectionMaps data.connection
        (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge))
      (y : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2),
      F₁.1 = F₀.1 ∘ deck ∧ ∀ σ : data.line (FlatTorus.orientation 2)
          (0 : ∀ q : slab.E, TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge),
        σ.1 F₁ y = Complex.I * σ.1 F₀ y := by
  obtain ⟨F₀, F₁, K, hd, hK, h0, h1, k, hk, hkK, hv⟩ := exists_sweep_cochain
  have hp : data.cylinderPhase hk squareChain = Complex.I := by
    show ((AddCircle.toCircle ((data.cochain _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
    rw [hv, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      show (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  refine ⟨F₀, F₁, ⟨squareChain, CircleTorus.isFundamentalCycle_squareChain⟩, hd, fun σ => ?_⟩
  have h := σ.2.1 ⟨squareChain, CircleTorus.isFundamentalCycle_squareChain⟩ F₀ F₁ K hK h0 h1 k hk
    hkK
  rwa [hp] at h

/-- The map of lines of the step is `i` times the identity. -/
theorem eq_smul_id_of_isPushforward_deck
    {Ψ : data.line slabBundle.surface.orientation slabConnection.1 →ₗ[ℂ]
      data.line slabBundle.surface.orientation slabConnection.1}
    (hΨ : data.IsPushforward (deckGauge.toDiffeomorph : SlabTotal → SlabTotal)
      (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) Ψ) : Ψ = Complex.I • LinearMap.id :=
  exists_shifted_maps.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    eq_smul_id_of_shift (P := slabBundle) (A := slabConnection) hΨ (congrFun h.1) h.2

/-- The map of lines of the inverse step is `-i` times the identity. -/
theorem eq_smul_id_of_isPushforward_deck_symm
    {Ψ : data.line slabBundle.surface.orientation slabConnection.1 →ₗ[ℂ]
      data.line slabBundle.surface.orientation slabConnection.1}
    (hΨ : data.IsPushforward (deckGauge.toDiffeomorph.symm : SlabTotal → SlabTotal)
      (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) Ψ) : Ψ = (-Complex.I) • LinearMap.id :=
  exists_shifted_maps.elim fun F₀ h => h.elim fun _ h => h.elim fun _ h =>
    eq_smul_id_of_shift_back (P := slabBundle) (A := slabConnection) hΨ
      (fun q => (congrArg F₀.1 (deckGauge.toDiffeomorph.apply_symm_apply q)).symm.trans
        (congrFun h.1 _).symm) h.2 (by rw [neg_mul, Complex.I_mul_I, neg_neg])

end FiniteLevel

end ChernSimons
