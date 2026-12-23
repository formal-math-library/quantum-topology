/-
The difference of the cochains of two universal data on the product of their bundles.
-/
import Canon.Lemmas.ChernSimons.DataIndependence.Refinement
import Canon.Lemmas.Geometry.Manifold.ChainPrism
import Canon.Lemmas.Topology.EquivariantSegment

/-!
# The difference of the cochains of two universal data

On the product of the total spaces of the bundles of two universal data at one level there are two
equivariant maps to the universal bundle, and its equivariant segments join them.  The difference
of the two cochains, corrected by the value of a cocycle of the level on this homotopy, has for
coboundary the difference of the two Chern–Weil forms.

## Main results

* `ChernSimons.UniversalData.exists_difference`: the corrected difference.
-/

open Bundle MulOpposite AlgebraicTopology Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- The value of a cochain on the image of a simplex depends only on the image. -/
theorem Manifold.SmoothSimplex.singularCochainMap_toSingular_congr {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] {Y : Type} [TopologicalSpace Y] {k : ℕ}
    {f : C(M, Y)} (α : singularCochain Y ℤ k) {σ σ' : SmoothSimplex I M k}
    (h : ∀ x, f (σ.1 x) = f (σ'.1 x)) :
    singularCochainMap ℤ ℤ k f α σ.toSingular = singularCochainMap ℤ ℤ k f α σ'.toSingular :=
  congrArg (fun τ => α (((TopCat.of Y).toSSetObjEquiv (.op (.mk k))).symm τ))
    (ContinuousMap.ext h : (⟨_, f.continuous.comp σ.continuous⟩ : C(_, Y)) =
      ⟨_, f.continuous.comp σ'.continuous⟩)

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} (D D' : UniversalData I G ξ lam)

/-- The projection of the product of the two bundles to the first base is smooth. -/
theorem contMDiff_proj_fst :
    ContMDiff (D.IP.prod D'.IP) D.IB ∞ fun n : D.bundle.E × D'.bundle.E => D.bundle.proj n.1 :=
  D.isSmooth.contMDiff_proj.comp contMDiff_fst

/-- The projection of the product of the two bundles to the second base is smooth. -/
theorem contMDiff_proj_snd :
    ContMDiff (D.IP.prod D'.IP) D'.IB ∞ fun n : D.bundle.E × D'.bundle.E => D'.bundle.proj n.2 :=
  D'.isSmooth.contMDiff_proj.comp contMDiff_snd

/-- **The difference of the cochains of two universal data.** On the three-chains of the product of
the two bundles there is a real cochain that modulo the integers is the difference of the two
cochains, does not change when a simplex is moved along the orbits, and has for coboundary the
difference of the two Chern–Weil forms. -/
theorem exists_difference :
    ∃ T : (SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ) →+ ℝ,
      (∀ τ τ' : SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3,
        (∀ x, ∃ g : G, τ'.1 x = op g • τ.1 x) →
          T (Finsupp.single τ' 1) = T (Finsupp.single τ 1)) ∧
      (∀ w : SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 4 →₀ ℤ,
        T (chainBoundary 3 w) =
          chainIntegral D.IB D.chernWeilForm (pushChain (D.contMDiff_proj_fst D') 4 w) -
            chainIntegral D'.IB D'.chernWeilForm (pushChain (D.contMDiff_proj_snd D') 4 w)) ∧
      ∀ c : SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ,
        (T c : AddCircle (1 : ℝ)) = D.cochain (pushChain (D.contMDiff_proj_fst D') 3 c) -
          D'.cochain (pushChain (D.contMDiff_proj_snd D') 3 c) := by
  have hU : IsUniversalPrincipalBundle G ξ := D.isFormOfLevel.1
  obtain ⟨S, hSg, hS0, hS1⟩ := hU.exists_equivariantSegment
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ lam
  obtain ⟨r⟩ := D.nonempty_refinement hα
  obtain ⟨r'⟩ := D'.nonempty_refinement hα
  -- the homotopy between the two classifying maps
  let h : C(ℝ × (D.bundle.E × D'.bundle.E), BG) :=
    ⟨fun z => ξ (S ((r.lift z.2.1, r'.lift z.2.2), z.1)),
      hU.2.2.2.1.continuous.comp (S.continuous.comp
        (((r.lift.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (r'.lift.continuous.comp (continuous_snd.comp continuous_snd))).prodMk
            continuous_fst))⟩
  have hh : ∀ (t : ℝ) (g : G) (n : D.bundle.E × D'.bundle.E), h (t, op g • n) = h (t, n) := by
    intro t g n
    refine ((hU.2.2.1 _ _).2 ⟨g⁻¹, ?_⟩).symm
    show g⁻¹ • S ((r.lift n.1, r'.lift n.2), t) =
      S ((r.lift (op g • n.1), r'.lift (op g • n.2)), t)
    rw [r.lift_smul, r'.lift_smul, ← hSg]
    rfl
  let T : (SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ) →+ ℝ :=
    r.cochain.comp (pushChain (D.contMDiff_proj_fst D') 3).toAddMonoidHom -
      r'.cochain.comp (pushChain (D.contMDiff_proj_snd D') 3).toAddMonoidHom -
        (Int.castAddHom ℝ).comp
          ((pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1).toAddMonoidHom.comp
            (crossOne 3 (Finsupp.single unitPath 1)).toAddMonoidHom)
  have hT : ∀ c, T c = r.cochain (pushChain (D.contMDiff_proj_fst D') 3 c) -
      r'.cochain (pushChain (D.contMDiff_proj_snd D') 3 c) -
        (pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1
          (crossOne 3 (Finsupp.single unitPath 1) c) : ℝ) := fun _ => rfl
  refine ⟨T, fun τ τ' hτ => ?_, fun w => ?_, fun c => ?_⟩
  · have h1 : τ'.map (D.contMDiff_proj_fst D') = τ.map (D.contMDiff_proj_fst D') :=
      Subtype.ext (funext fun x => by
        obtain ⟨g, hg⟩ := hτ x
        exact (congrArg (fun n => D.bundle.proj (Prod.fst n)) hg).trans (D.bundle.proj_smul _ _))
    have h2 : τ'.map (D.contMDiff_proj_snd D') = τ.map (D.contMDiff_proj_snd D') :=
      Subtype.ext (funext fun x => by
        obtain ⟨g, hg⟩ := hτ x
        exact (congrArg (fun n => D'.bundle.proj (Prod.snd n)) hg).trans (D'.bundle.proj_smul _ _))
    rw [hT, hT, pushChain_single, pushChain_single, pushChain_single, pushChain_single, h1, h2,
      crossOne_single, crossOne_single, map_smul, map_smul, map_sum, map_sum]
    refine congrArg (fun a : ℤ => _ - (a : ℝ)) (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [map_smul, map_smul]
    refine congrArg _ ?_
    rw [pulledCochain, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    refine congrArg _ (singularCochainMap_toSingular_congr α.1 fun x => ?_)
    obtain ⟨g, hg⟩ := hτ (stdSimplex.map j.predAbove x)
    exact (congrArg (fun n => h ((unitPath.comap (edgeMap j)).1 x, n)) hg).trans (hh _ g _)
  · have e := congrArg (pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1)
      (chainBoundary_crossOne 3 unitPath w)
    have hz : pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1
        (chainBoundary 4 (crossOne 4 (Finsupp.single unitPath 1) w)) = 0 :=
      DFunLike.congr_fun (pulledCochain_mem_smoothCocycles h α) _
    have h1 : pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1
        (pushChain (J := 𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP))
          (f := fun y => (unitPath.1 (stdSimplex.vertex 1), y))
          (contMDiff_const.prodMk contMDiff_id) 4 w) =
        pulledCochain D'.IB r'.base α.1 (pushChain (D.contMDiff_proj_snd D') 4 w) := by
      rw [pulledCochain_pushChain, pulledCochain_pushChain]
      refine congrArg (fun γ => pulledCochain (D.IP.prod D'.IP) γ α.1 w)
        (ContinuousMap.ext fun n => ?_)
      refine (congrArg (fun t => h (t, n)) unitPath_vertex_one).trans ?_
      exact (congrArg ξ (hS1 _)).trans (r'.base_proj n.2).symm
    have h0 : pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1
        (pushChain (J := 𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP))
          (f := fun y => (unitPath.1 (stdSimplex.vertex 0), y))
          (contMDiff_const.prodMk contMDiff_id) 4 w) =
        pulledCochain D.IB r.base α.1 (pushChain (D.contMDiff_proj_fst D') 4 w) := by
      rw [pulledCochain_pushChain, pulledCochain_pushChain]
      refine congrArg (fun γ => pulledCochain (D.IP.prod D'.IP) γ α.1 w)
        (ContinuousMap.ext fun n => ?_)
      refine (congrArg (fun t => h (t, n)) unitPath_vertex_zero).trans ?_
      exact (congrArg ξ (hS0 _)).trans (r.base_proj n.1).symm
    rw [map_add, map_sub, hz, h1, h0, zero_add] at e
    rw [hT, e, ← chainBoundary_pushChain, ← chainBoundary_pushChain, r.cochain_boundary,
      r'.cochain_boundary]
    push_cast
    ring
  · rw [hT, AddCircle.coe_sub, AddCircle.coe_sub, r.coe_cochain, r'.coe_cochain, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
      ⟨pulledCochain (𝓘(ℝ, ℝ).prod (D.IP.prod D'.IP)) h α.1
        (crossOne 3 (Finsupp.single unitPath 1) c), by simp⟩

end ChernSimons.UniversalData
