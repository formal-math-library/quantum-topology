/-
The paths that come from paths of the data at nearby parameters of a deformation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedDomain
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Pullbacks of paths of nearby parameters

Along a deformation of the complex structure, with the diffeomorphisms `Φ a` of the symmetric
products near `t₀`, the paths at `t₀` that are pulled back from paths of the data at nearby
parameters form a countably generated filter near a path `J₀`.  For these paths the surfaces form
a trivialised family, so their discs are smooth up to the boundary with exponential ends, have
non-negative domains and have Dirichlet integrals bounded by the multiplicities (Ozsváth and
Szabó, Holomorphic disks, p.50).

## Main definitions

* `FloerAnalysis.Beltrami.Deformation.nearbyPullbacks`: the filter.

## Main results

* `FloerAnalysis.Beltrami.Deformation.isTrivialisedFamily`: the trivialised family.
* `FloerAnalysis.Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks`: regularity.
* `FloerAnalysis.Beltrami.Deformation.eventually_nonneg_domain_nearbyPullbacks`: domains.
* `FloerAnalysis.Beltrami.Deformation.exists_eventually_dirichlet_nearbyPullbacks`: the bound.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis.Beltrami.Deformation

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {t₀ : ℝ} {τ : ℝ → ℝ}
  (Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯
    SymmetricProductSpace (F.At (τ a)) D₀.d)

/-- The parameters `a` near `t₀` with paths near `J₀` that are pulled back by `Φ a` from paths
of the data at the parameter `τ a`. -/
def nearbyPullbacks
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)) :
    Filter (ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)) :=
  (𝓝 t₀ ×ˢ 𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) K}] J₀) ⊓
    𝓟 {q | ∃ J, (F.dataAt A₀ (τ q.1)).IsPath J ∧ pullbackPath (Φ q.1) J = q.2}

variable {Φ} {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}

/-- The parameters tend to `t₀`. -/
theorem tendsto_fst_nearbyPullbacks : Tendsto Prod.fst (F.nearbyPullbacks A₀ Φ J₀) (𝓝 t₀) :=
  tendsto_fst.mono_left inf_le_left

/-- The paths tend to `J₀`. -/
theorem tendsto_snd_nearbyPullbacks : Tendsto Prod.snd (F.nearbyPullbacks A₀ Φ J₀) (𝓝 J₀) :=
  (tendsto_snd.mono_left inf_le_left).mono_right nhdsWithin_le_nhds

/-- The paths are almost complex. -/
theorem eventually_isAlmostComplexPath_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) q.2 :=
  (tendsto_snd.eventually eventually_mem_nhdsWithin).filter_mono inf_le_left

/-- The paths are pullbacks. -/
theorem eventually_exists_isPath_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∃ J, (F.dataAt A₀ (τ q.1)).IsPath J ∧ pullbackPath (Φ q.1) J = q.2 :=
  Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun _ hq => hq)

/-- The filter is countably generated. -/
theorem isCountablyGenerated_nearbyPullbacks (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) J₀) :
    (F.nearbyPullbacks A₀ Φ J₀).IsCountablyGenerated := by
  have : CompactSpace (SymmetricProductSpace (F.diagramAt t₀).Surface D₀.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hP : {K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d) |
      IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) K} =
      PathSpace.smoothPaths (Fin D₀.d → ℂ)
        (structureValues (∅ : Set (SymmetricProductSpace (F.At t₀) D₀.d))) := by
    ext K
    simp [mem_smoothPaths_iff]
    rfl
  have := PathSpace.firstCountableTopology_smoothPaths (E := Fin D₀.d → ℂ)
    (X := SymmetricProductSpace (F.At t₀) D₀.d)
    (A := structureValues (∅ : Set (SymmetricProductSpace (F.At t₀) D₀.d)))
  unfold nearbyPullbacks
  rw [hP, nhdsWithin_eq_map_subtype_coe (hP ▸ hJ₀)]
  infer_instance

variable (Φ) {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}

/-- **The surfaces near a parameter form a trivialised family.** -/
theorem isTrivialisedFamily (hW : IsClosed W) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (hmk : ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin D₀.d => 𝓘(ℝ, ℂ)))
      𝓘(ℝ, Fin D₀.d → ℂ) ∞ (fun q : ℝ × (Fin D₀.d → F.At t₀) => (Φ q.1).symm
        (SymmetricProductSpace.mk fun k => F.identify t₀ (τ q.1) (q.2 k))))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin D₀.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) D₀.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D₀.d → ℂ) x₀).target))) :
    IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
      (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W where
  isOpen_params := isOpen_univ
  base_mem := mem_univ t₀
  isClosed_support := hW
  apply_of_notMem a _ := hid a
  apply_base p := by
    have hinv : ∀ y : SymmetricProductSpace (F.At (τ t₀)) D₀.d,
        SymmetricProductSpace.map (F.toBase (τ t₀)).symm
          (SymmetricProductSpace.map (F.toBase (τ t₀)) y) = y := fun y => by
      rw [SymmetricProductSpace.map_map]
      exact (SymmetricProductSpace.map_congr fun x _ =>
        (F.toBase (τ t₀)).symm_apply_apply x).trans (SymmetricProductSpace.map_id' y)
    rw [← hinv (Φ t₀ (SymmetricProductSpace.mk p)), hbase t₀ hτ₀, SymmetricProductSpace.map_map,
      SymmetricProductSpace.map_mk]
    rfl
  invariant a _ := (F.dataAt A₀ (τ a)).metric_mul_I
  area_eq a _ := F.metric_dataAt_identify A₀ t₀ (τ a)
  contMDiffOn_tupleMap := (hmk.of_le (by simp)).contMDiffOn
  contDiffOn_pullback := hsmooth

variable {Φ} (hW : IsClosed W) (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal)
  (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
    Φ a (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))

omit hW in
include hid in
/-- Off the support the diffeomorphism is that of the surfaces. -/
theorem eqOn_compl_support (a : ℝ) :
    EqOn (Φ a) (symmetricHomeomorph (F.identify t₀ (τ a))) Wᶜ := by
  intro x hx
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact (hid a p hx).trans (symmetricMap_mk _ p).symm

omit hW in
include hWV hid in
/-- A pullback of a path of the data is the pulled back complex structure near the diagonal. -/
theorem eventually_eq_pullback_complexStructure :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ (F.dataAt A₀ t₀).nearDiagonal, q.2 s x = pullbackPath (Φ q.1)
        (complexStructurePath (SymmetricProductSpace (F.At (τ q.1)) D₀.d)) s x := by
  filter_upwards [F.eventually_exists_isPath_nearbyPullbacks A₀] with ⟨a, K⟩ hq
  obtain ⟨J, hJ, rfl⟩ : ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ pullbackPath (Φ a) J = K := hq
  intro s hs x hx
  refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) x ?_
  rw [intertwines_pullbackPath (Φ a) J s x v, intertwines_pullbackPath (Φ a) _ s x v]
  refine hJ.2.1 s hs _ ?_ _
  rw [F.nearDiagonal_dataAt_eq A₀ t₀ (τ a),
    ← image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV
      (F.eqOn_compl_support hid a)]
  exact mem_image_of_mem _ hx

omit hW in
include hWV hid in
/-- The discs of the pullbacks are smooth up to the boundary and have exponential ends. -/
theorem eventually_isSmooth_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper))
        (x : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d) y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D₀.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D₀.d → ℂ) u x.1 y.1 := by
  filter_upwards [F.eventually_exists_isPath_nearbyPullbacks A₀] with ⟨a, K⟩ hq
  obtain ⟨J, hJ, rfl⟩ : ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ pullbackPath (Φ a) J = K := hq
  intro x y φ u hu
  have hint := intertwines_pullbackPath (Φ a) J
  have hmem : ∀ s ∈ torus (range ∘ (F.diagramAt t₀).lower) ∪
      torus (range ∘ (F.diagramAt t₀).upper), s ∈ Wᶜ := fun s hs hsW =>
    disjoint_left.1 (F.dataAt A₀ t₀).disjoint_closure (subset_closure (hWV hsW)) hs
  obtain ⟨-, hw, -, hol⟩ := hu
  refine isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines (F.dataAt A₀ (τ a)) hint hJ
    (Tα := torus (range ∘ (F.diagramAt t₀).lower)) (Tβ := torus (range ∘ (F.diagramAt t₀).upper))
    (fun s hs => ?_) (fun s hs => ?_) x.2 y.2 hw hol
  · rw [F.eqOn_compl_support hid a (hmem s (Or.inl hs))]
    exact (F.diagramAt t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs
  · rw [F.eqOn_compl_support hid a (hmem s (Or.inr hs))]
    exact (F.diagramAt t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs

include hWV hid in
/-- The classes of discs of the pullbacks have domains without negative coefficient. -/
theorem eventually_nonneg_domain_nearbyPullbacks
    (hF : IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
      (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper))
        (x : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d) y),
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).Nonempty →
      ∃ f, IsDomain (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper),
          0 ≤ f p := by
  obtain ⟨J, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := (F.dataAt A₀ t₀).exists_isNearlySymmetric
  filter_upwards [(F.tendsto_fst_nearbyPullbacks A₀).eventually
      (Metric.ball_mem_nhds t₀ one_pos),
    F.eventually_eq_pullback_complexStructure A₀ hWV hid] with q hq hqV
  rintro x y φ ⟨-, u, hu, -⟩
  exact hF.exists_nonneg_isDomain (subset_univ _) hq
    (fun k => ((F.diagramAt t₀).isClosed_circles k).1)
    (fun k => ((F.diagramAt t₀).isClosed_circles k).2) (F.dataAt A₀ t₀).meetsEveryRegion
    ⟨hV, hdis, hBV, hT, hg⟩ hWV hqV hu

include hWV hid in
/-- **The Dirichlet integrals of the discs of the pullbacks are bounded by the multiplicities**,
with one constant. -/
theorem exists_eventually_dirichlet_nearbyPullbacks
    (hF : IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
      (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W)
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d → E}
    (he : ContMDiff 𝓘(ℝ, Fin D₀.d → ℂ) 𝓘(ℝ, E) ∞ e) :
    ∃ C : ℝ≥0, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper))
        (x : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d) y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ, ∀ M : ℕ,
      (∀ z ∈ (F.dataAt A₀ t₀).marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) z φ n → n ≤ (M : ℤ)) →
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal (C * M) := by
  have : CompactSpace (SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨J, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := (F.dataAt A₀ t₀).exists_isNearlySymmetric
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D₀.d → ℂ)
    (M := SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d)
  obtain ⟨C, hC⟩ := hF.exists_eventually_energy_le_mul (G := G)
    (fun k => ((F.diagramAt t₀).isClosed_circles k).1)
    (fun k => ((F.diagramAt t₀).isClosed_circles k).2)
    (isChartNull_iUnion fun k =>
      (isChartNull_range ((F.diagramAt t₀).lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_range ((F.diagramAt t₀).upper_isSmoothEmbedding k).contMDiff))
    (F.dataAt A₀ t₀).meetsEveryRegion ⟨hV, hdis, hBV, hT, hg⟩ hWV hJ₀
    (F.tendsto_fst_nearbyPullbacks A₀) (F.tendsto_snd_nearbyPullbacks A₀)
    (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
    (F.eventually_eq_pullback_complexStructure A₀ hWV hid)
  obtain ⟨K, hK⟩ := exists_forall_dirichletIntegral_stripForm_le G he
    (isCompact_univ : IsCompact (univ :
      Set (SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d)))
  refine ⟨K * C, ?_⟩
  filter_upwards [hC, F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid] with q hq hsm
  intro x y φ u hu M hM
  obtain ⟨hsmu, hexp⟩ := hsm x y φ u hu
  refine (hK u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hu.2.2.2.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, mul_assoc,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  gcongr
  exact hq x.1 y.1 φ u hu (EN.energy_ball_ne_top hsmu hexp) M hM

end FloerAnalysis.Beltrami.Deformation
