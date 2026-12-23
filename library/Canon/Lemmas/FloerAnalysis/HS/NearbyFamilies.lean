/-
Families over the triangle near the constant family at the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Families near the complex structure

For paths that tend to the complex structure the interpolations of the paths by fixed weights are
families over the triangle that tend to the constant family, and so do suitable families in any
dense sets.  So a property of the families along such sequences holds, for paths near the complex
structure, at some family of every generic set.

## Main results

* `FloerAnalysis.exists_seq_tendsto_complexStructure`: generic families tending to the constant
  family.
* `FloerAnalysis.exists_nhds_forall_generic`: from sequences to a neighbourhood of paths.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis.Scaling

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The interpolations by fixed weights of paths that tend to the complex structure tend to the
constant family. -/
theorem tendsto_interpolatedFamily_vertices
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {w σ : Fin 3 → ℂ → ℝ} (hws : ∀ k, ContDiffOn ℝ ∞ (w k) puncturedTriangle)
    (hw : ∀ k, ∀ z ∈ puncturedTriangle, 0 ≤ w k z)
    (hsum : ∀ z ∈ puncturedTriangle, ∑ k, w k z ≤ 1)
    (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) puncturedTriangle)
    (hσ01 : ∀ k, MapsTo (σ k) puncturedTriangle (Icc 0 1))
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace S d)))) :
    Tendsto (β := EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (fun n => interpolatedFamily w fun k z => J n k (σ k z)) atTop
      (𝓝 fun _ => complexStructure (SymmetricProductSpace S d)) := by
  have hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (complexStructurePath (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hV g
  have hconst : interpolatedFamily w (fun k z =>
        complexStructurePath (SymmetricProductSpace S d) (σ k z)) =
      fun _ => complexStructure (SymmetricProductSpace S d) := by
    funext z x
    have h0 : deviation (modelMap (complexStructure (d := d) (SymmetricProductSpace S d) x)) = 0 :=
      deviation_mulI
    simp only [interpolatedFamily, complexStructurePath, h0, smul_zero, Finset.sum_const_zero]
    exact ofDeviation_zero
  rw [← hconst]
  have hF : ∀ n k, ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J n k (σ k z) :=
    fun n k z hz => isNearlySymmetricPathFor_const (hJ n k) (hσ01 k hz)
  have hF₀ : ∀ k, ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => complexStructurePath (SymmetricProductSpace S d) (σ k z) :=
    fun k z hz => isNearlySymmetricPathFor_const hJ₀ (hσ01 k hz)
  refine FamilySpace.tendsto_nhds_iff.2 fun x₀ j L hL hLs => ?_
  set s := FamilySpace.familyDomain (Fin d → ℂ) x₀
  set t := PathSpace.chartDomain (Fin d → ℂ) x₀
  have hy : IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := isOpen_extChartAt_target x₀
  have hsu : UniqueDiffOn ℝ s :=
    FamilySpace.uniqueDiffOn_puncturedTriangle.prod hy.uniqueDiffOn
  have htu : UniqueDiffOn ℝ t := (uniqueDiffOn_Icc zero_lt_one).prod hy.uniqueDiffOn
  set U : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := {M | IsUnit (M + mulI (Fin d → ℂ))}
  set U₁ : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := {M | IsUnit (1 + M)}
  have hU : UniqueDiffOn ℝ U :=
    (Units.isOpen.preimage (continuous_id.add continuous_const)).uniqueDiffOn
  have hU₁ : UniqueDiffOn ℝ U₁ :=
    (Units.isOpen.preimage (continuous_const.add continuous_id)).uniqueDiffOn
  have hdev : ContDiffOn ℝ ∞ (deviation (E := Fin d → ℂ)) U := fun M hM =>
    (contDiffAt_deviation hM).contDiffWithinAt
  have hofd : ContDiffOn ℝ ∞ (ofDeviation (E := Fin d → ℂ)) U₁ := fun M hM =>
    (contDiffAt_ofDeviation hM).contDiffWithinAt
  have hsmul : ContDiffOn ℝ ∞ (fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => q.1 • q.2) univ :=
    (contDiff_fst.smul contDiff_snd).contDiffOn
  let φ : Fin 3 → ℂ × (Fin d → ℂ) → ℝ × (Fin d → ℂ) := fun k q => (σ k q.1, q.2)
  let wt : Fin 3 → ℂ × (Fin d → ℂ) → ℝ := fun k q => w k q.1
  have hφ : ∀ k, ContDiffOn ℝ ∞ (φ k) s := fun k =>
    ((hσ k).comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk contDiff_snd.contDiffOn
  have hφm : ∀ k, MapsTo (φ k) s t := fun k q hq => ⟨hσ01 k hq.1, hq.2⟩
  have hwt : ∀ k, ContDiffOn ℝ ∞ (wt k) s := fun k =>
    (hws k).comp contDiff_fst.contDiffOn fun q hq => hq.1
  let μ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Fin 3 →
      ℂ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun P k q =>
    wt k q • deviation ((coefficients P x₀ ∘ φ k) q)
  -- everything below is needed for the paths and for the complex structure alike
  have hpath : ∀ P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P →
      ContDiffOn ℝ ∞ (coefficients P x₀) t := fun P hP => contDiffOn_coefficients hP.1.2 x₀
  have hform := fun n q (hq : q ∈ s) => coefficients_interpolatedFamily hV hg (hF n) hw hsum x₀ hq
  have hform₀ := fun q (hq : q ∈ s) => coefficients_interpolatedFamily hV hg hF₀ hw hsum x₀ hq
  have hmem : ∀ n k, MapsTo (coefficients (J n k) x₀ ∘ φ k) s U := fun n k q hq =>
    (hform n q hq).1 k
  have hmem₀ : ∀ k, MapsTo
      (coefficients (complexStructurePath (SymmetricProductSpace S d)) x₀ ∘ φ k) s U :=
    fun k q hq => (hform₀ q hq).1 k
  have hC : ∀ n k, ContDiffOn ℝ ∞ (coefficients (J n k) x₀ ∘ φ k) s := fun n k =>
    (hpath _ (hJ n k)).comp (hφ k) (hφm k)
  have hC₀ : ∀ k, ContDiffOn ℝ ∞
      (coefficients (complexStructurePath (SymmetricProductSpace S d)) x₀ ∘ φ k) s := fun k =>
    (hpath _ hJ₀).comp (hφ k) (hφm k)
  have hμ : ∀ n k, ContDiffOn ℝ ∞ (μ (J n k) k) s := fun n k =>
    (hwt k).smul (hdev.comp (hC n k) (hmem n k))
  have hμ₀ : ∀ k, ContDiffOn ℝ ∞
      (μ (complexStructurePath (SymmetricProductSpace S d)) k) s := fun k =>
    (hwt k).smul (hdev.comp (hC₀ k) (hmem₀ k))
  have hsumC : ∀ n, ContDiffOn ℝ ∞ (fun q => ∑ k, μ (J n k) k q) s := fun n =>
    ContDiffOn.sum fun k _ => hμ n k
  have hsumC₀ : ContDiffOn ℝ ∞
      (fun q => ∑ k, μ (complexStructurePath (SymmetricProductSpace S d)) k q) s :=
    ContDiffOn.sum fun k _ => hμ₀ k
  have key : ∀ q ∈ s, ∀ i : ℕ, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) =>
        iteratedFDerivWithin ℝ i (FamilySpace.familyCoefficients
          (interpolatedFamily w fun k z => J p.1 k (σ k z)) x₀) s p.2)
      (atTop ×ˢ 𝓝[s] q) (𝓝 (iteratedFDerivWithin ℝ i (FamilySpace.familyCoefficients
          (interpolatedFamily w fun k z =>
            complexStructurePath (SymmetricProductSpace S d) (σ k z)) x₀) s q)) := by
    intro q hq i
    have h1 : ∀ k i, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) =>
        iteratedFDerivWithin ℝ i (coefficients (J p.1 k) x₀ ∘ φ k) s p.2) (atTop ×ˢ 𝓝[s] q)
        (𝓝 (iteratedFDerivWithin ℝ i
          (coefficients (complexStructurePath (SymmetricProductSpace S d)) x₀ ∘ φ k) s q)) := by
      intro k i
      refine tendsto_iteratedFDerivWithin_comp hsu htu (fun _ => hφ k) (hφ k)
        (fun n => hpath _ (hJ n k)) (hpath _ hJ₀) (fun _ => hφm k) (hφm k) hq
        (tendsto_iteratedFDerivWithin_self hsu (hφ k) hq) (fun m => ?_) i
      obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hy.mem_nhds hq.2)
      have hnb : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q.2 ρ ∈ 𝓝[t] φ k q := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q.2 hρ))
      exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hnb
        ((hpath _ hJ₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) htu _
          (hφm k hq))
        (PathSpace.tendsto_nhds_iff.1 (hlim k) x₀ m _
          (isCompact_Icc.prod (isCompact_closedBall _ _)) (prod_mono Subset.rfl hρT))
    have h2 : ∀ k i, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) =>
        iteratedFDerivWithin ℝ i (μ (J p.1 k) k) s p.2) (atTop ×ˢ 𝓝[s] q)
        (𝓝 (iteratedFDerivWithin ℝ i
          (μ (complexStructurePath (SymmetricProductSpace S d)) k) s q)) := fun k =>
      tendsto_iteratedFDerivWithin_comp (t := univ)
        (g := fun _ => fun r : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => r.1 • r.2) hsu
        uniqueDiffOn_univ (fun n => (hwt k).prodMk (hdev.comp (hC n k) (hmem n k)))
        ((hwt k).prodMk (hdev.comp (hC₀ k) (hmem₀ k))) (fun _ => hsmul) hsmul
        (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _) hq
        (fun m => tendsto_iteratedFDerivWithin_prodMk hsu (fun _ => hwt k) (hwt k)
          (fun n => hdev.comp (hC n k) (hmem n k)) (hdev.comp (hC₀ k) (hmem₀ k)) hq
          (tendsto_iteratedFDerivWithin_self hsu (hwt k) hq m)
          (tendsto_iteratedFDerivWithin_comp hsu hU (fun n => hC n k) (hC₀ k) (fun _ => hdev)
            hdev (fun n => hmem n k) (hmem₀ k) hq (h1 k)
            (tendsto_iteratedFDerivWithin_self hU hdev (hmem₀ k hq)) m))
        (tendsto_iteratedFDerivWithin_self uniqueDiffOn_univ hsmul (mem_univ _))
    have h3 := tendsto_iteratedFDerivWithin_comp (g := fun _ => ofDeviation (E := Fin d → ℂ))
      hsu hU₁ hsumC hsumC₀ (fun _ => hofd) hofd (fun n q hq => (hform n q hq).2.1)
      (fun q hq => (hform₀ q hq).2.1) hq
      (fun m => tendsto_iteratedFDerivWithin_sum hsu Finset.univ
        (f := fun k n => μ (J n k) k) (fun k n => hμ n k) hμ₀ hq fun k _ => h2 k m)
      (tendsto_iteratedFDerivWithin_self hU₁ hofd (hform₀ q hq).2.1) i
    rw [iteratedFDerivWithin_congr (fun r hr => (hform₀ r hr).2.2) hq]
    refine h3.congr' ?_
    filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
    exact (iteratedFDerivWithin_congr (fun r hr => (hform p.1 r hr).2.2) hp _).symm
  exact tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hL hLs
    ((contDiffOn_coefficients_family (contMDiffOn_interpolatedFamily hV hg
      (fun k => contMDiffOn_path_comp hJ₀.1 (hσ k) (hσ01 k)) hF₀ hws hw hsum) x₀
      ).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hsu)
    fun q hq => key q (hLs hq) j

variable [CompactSpace S]

/-- **Generic families near the constant family.**  For paths that tend to the complex structure
any generic properties hold at families of corner size one that tend to the constant family. -/
theorem exists_seq_tendsto_complexStructure
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace S d))))
    {P : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    (hP : ∀ n, HoldsForGenericTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) (P n)) :
    ∃ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ n, IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 (K n) ∧ P n (K n)) ∧
      Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace S d)) := by
  have hV := hdab.2.2.2.1
  have hg := hdab.2.2.2.2.2.2
  obtain ⟨w, σ, hws, hw, hsum, hσ, hσ01, hend⟩ := exists_vertex_weights
  set L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun n => interpolatedFamily w fun k z => J n k (σ k z)
  have hLlim := tendsto_interpolatedFamily_vertices hV hg hws hw hsum hσ hσ01 hJ hlim
  have hL : ∀ n, IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 (L n) := by
    intro n
    obtain ⟨hsm, hns, heq⟩ := interpolatedFamily_vertices hV hg hws hw hsum hσ hσ01 (hJ n)
    refine ⟨hsm, fun z hz => ⟨⟨hdab, hns z hz⟩, hdbc, hns z hz⟩, fun z hz h => ?_,
      fun z hz h => ?_, fun z hz h => ?_⟩
    · obtain ⟨h1, h0, e⟩ := (hend 1 le_rfl z hz).1 h
      exact (heq 0 z hz h1 h0).trans (congrArg _ e)
    · obtain ⟨h1, h0, e⟩ := (hend 1 le_rfl z hz).2.1 h
      exact (heq 1 z hz h1 h0).trans (congrArg _ e)
    · obtain ⟨h1, h0, e⟩ := (hend 1 le_rfl z hz).2.2 h
      exact (heq 2 z hz h1 h0).trans (congrArg _ e)
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d)
  let L₀ : SymmetricProductSpace S d → ℕ → Set (ℂ × (Fin d → ℂ)) := fun x i =>
    FamilySpace.triangleCore i ×ˢ
      Metric.closedBall (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (r x)
  have hLc : ∀ x i, IsCompact (L₀ x i) := fun x i =>
    (FamilySpace.isCompact_triangleCore i).prod (isCompact_closedBall _ _)
  have hLs : ∀ x ∈ t, ∀ i, L₀ x i ⊆ FamilySpace.familyDomain (Fin d → ℂ) x := fun x hx i =>
    prod_mono (FamilySpace.triangleCore_subset i) (hr x hx)
  have hsmooth : ∀ {Ja Jb Jc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
      {F}, IsTriangleFamily a b c B V g Ja Jb Jc 1 F → ∀ x, ContDiffOn ℝ ∞
        (FamilySpace.familyCoefficients F x) (FamilySpace.familyDomain (Fin d → ℂ) x) :=
    fun hF => ((isTriangleFamily_iff hdab hdbc).1 hF).1.1
  -- a family in the dense set that agrees with the interpolation up to `1 / (n + 1)`
  have hchoose : ∀ n, ∃ F, (IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 F ∧ P n F) ∧
      ∀ x ∈ t, ∀ i ≤ n, ∀ j ≤ n, ∀ p ∈ L₀ x i,
        dist (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv F x j p) <
          1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨-, G, -, hG, hPG⟩ := hP n 1 le_rfl
    have hid : Tendsto (fun F : {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace S d) //
          IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 F} => F.1)
        (𝓝 ⟨L n, hL n⟩) (𝓝 (L n)) := continuous_subtype_val.continuousAt
    have hev : ∀ᶠ F : {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
          IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 F} in 𝓝 ⟨L n, hL n⟩,
        ∀ x ∈ t, ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), ∀ p ∈ L₀ x i,
          dist (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv F.1 x j p) <
            1 / ((n : ℝ) + 1) :=
      t.eventually_all.2 fun x hx => (Finset.range (n + 1)).eventually_all.2 fun i _ =>
        (Finset.range (n + 1)).eventually_all.2 fun j _ =>
          FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
            (FamilySpace.tendsto_nhds_iff.1 hid x j _ (hLc x i) (hLs x hx i)) _
            Nat.one_div_pos_of_nat
    obtain ⟨F, hF, hFG⟩ := mem_closure_iff_nhds.1 (hG _) _ hev
    exact ⟨F.1, ⟨F.2, hPG F hFG⟩, fun x hx i hi j hj =>
      hF x hx i (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega))⟩
  choose K hK hKd using hchoose
  refine ⟨K, hK, FamilySpace.tendsto_nhds_of_cover hcov (fun n => hsmooth (hK n).1) ?_
    fun x hx i j => FamilySpace.tendstoUniformlyOn_familyDeriv_iff.2 fun ε hε => ?_⟩
  · exact fun x => (contDiffOn_coefficients
      (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hV g).1.2 x).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd).contDiffOn
      fun _ hq => ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j,
    FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
      (FamilySpace.tendsto_nhds_iff.1 hLlim x j _ (hLc x i) (hLs x hx i)) (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)]
    with n hi hj h1 h2 p hp
  have h3 := dist_triangle
    (FamilySpace.familyDeriv (fun _ => complexStructure (SymmetricProductSpace S d)) x j p)
    (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv (K n) x j p)
  have h4 := hKd n x hx i hi j hj p hp
  have h5 := h1 p hp
  linarith

/-- **From sequences to a neighbourhood.**  A property that holds eventually along families of
corner size one that tend to the constant family, for paths that tend to the complex structure,
holds, for all paths near the complex structure, at some family of every generic set. -/
theorem exists_nhds_forall_generic
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {Q : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    (hQ : ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace S d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ n, IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace S d)) →
        ∀ᶠ n in atTop, Q (K n)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
      ∀ P, HoldsForGenericTriangleFamily a b c B V g J₁ J₂ J₃ P → ∃ K, P K ∧ Q K := by
  have hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (complexStructurePath (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdab.2.2.2.1 g
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  set A := PathSpace.smoothPaths (X := SymmetricProductSpace S d) (Fin d → ℂ) fun _ _ => univ
  have hsm : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → P ∈ A := fun P hP =>
    ⟨contDiffOn_coefficients hP.1.2, fun _ _ _ => mem_univ _⟩
  have := PathSpace.firstCountableTopology_smoothPaths (X := SymmetricProductSpace S d)
    (E := Fin d → ℂ) (A := fun _ _ => univ)
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 (⟨_, hsm _ hJ₀⟩ : A))
  by_contra hno
  have hbad : ∀ n, ∃ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k) ∧
        ∀ h : J k ∈ A, (⟨J k, h⟩ : A) ∈ U n) ∧
      ∃ P, HoldsForGenericTriangleFamily a b c B V g (J 0) (J 1) (J 2) P ∧
        ∀ K, P K → ¬ Q K := by
    intro n
    obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ _ _ |>.1 (hU.mem n)
    by_contra hn
    refine hno ⟨W, hW, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
    by_contra hK
    exact hn ⟨![J₁, J₂, J₃], fun k => by
      fin_cases k
      exacts [⟨p₁, fun h => hWU m₁⟩, ⟨p₂, fun h => hWU m₂⟩, ⟨p₃, fun h => hWU m₃⟩],
      P, hP, fun K hPK hQK => hK ⟨K, hPK, hQK⟩⟩
  choose J hJ P hP hPQ using hbad
  have hlim : ∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace S d))) := fun k =>
    (continuous_subtype_val.tendsto _).comp
      (hU.tendsto fun n => (hJ n k).2 (hsm _ (hJ n k).1))
  obtain ⟨K, hK, hKlim⟩ :=
    exists_seq_tendsto_complexStructure hdab hdbc (fun n k => (hJ n k).1) hlim hP
  obtain ⟨n, hn⟩ := (hQ J (fun n k => (hJ n k).1) hlim K (fun n => (hK n).1) hKlim).exists
  exact hPQ n (K n) (hK n).2 hn

end FloerAnalysis
