/-
Cycles of the base of a smooth bundle carried into another base by an equivariant deformation.
-/
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.Geometry.Manifold.ChainPrism
import Canon.Lemmas.Geometry.Manifold.OpenRestrict
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Cycles carried by equivariant deformations

An equivariant deformation of an open set of a smooth bundle `P → B` into the image of a
map of bundles `Q → P` descends to a homotopy on an open set of `B`.  It carries a cycle of that
open set to the image of a cycle of the base of `Q`, with equal integrals of closed forms and
equal values of cocycles.

## Main results

* `PrincipalBundle.IsSmooth.exists_descent`: smooth invariant maps descend to the base.
* `PrincipalBundle.IsSmooth.exists_cycle_of_deformation`: the cycle of the smaller base.
-/

open Bundle MulOpposite Set Filter Manifold AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {ET HT : Type} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : Type} [TopologicalSpace T] [ChartedSpace HT T]
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- **Descent with a parameter.** A map on `T × W`, with `W` an open set of the total
space, that is smooth and constant on the orbits descends to a smooth map on `T` times the image
of `W`. -/
theorem IsSmooth.exists_descent (hP : P.IsSmooth IM I IP) {W : Set P.E} (hW : IsOpen W)
    {f : T × P.E → Y}
    (hf : ContMDiffOn (IT.prod IP) IY ∞ f (univ ×ˢ W))
    (hfG : ∀ (g : G) t p, p ∈ W → f (t, op g • p) = f (t, p)) {V : TopologicalSpace.Opens M}
    (hV : (V : Set M) ⊆ P.proj '' W) :
    ∃ fbar : T × V → Y, ContMDiff (IT.prod IM) IY ∞ fbar ∧
      ∀ t p (hp : P.proj p ∈ V), p ∈ W → fbar (t, ⟨P.proj p, hp⟩) = f (t, p) := by
  choose s hs hsb using fun b : V => hV b.2
  have hfib : ∀ t {p q : P.E}, p ∈ W → P.proj p = P.proj q → f (t, q) = f (t, p) :=
    fun t p q hp h => by
      obtain ⟨g, rfl⟩ := P.exists_smul_eq h
      exact hfG g t p hp
  refine ⟨fun x => f (x.1, s x.2), fun x => ?_,
    fun t p hp hpW => hfib t hpW (hsb ⟨P.proj p, hp⟩).symm⟩
  obtain ⟨t, b⟩ := x
  obtain ⟨e, hb, he, -, hesymm⟩ := hP.exists_trivialization b.1
  let σ : M → P.E := fun y => e.toOpenPartialHomeomorph.symm (y, (e (s b)).2)
  have hbase : P.proj (s b) ∈ e.baseSet := (hsb b).symm ▸ hb
  have hsrc : s b ∈ e.source := e.mem_source.2 hbase
  have hσb : σ b.1 = s b := by
    have h := e.symm_apply_mk_proj hsrc
    rw [hsb b] at h
    exact h
  have hσ : ContMDiffAt IM IP ∞ σ b.1 :=
    ((hesymm.contMDiffAt (e.open_target.mem_nhds (e.mem_target.2 hb))).comp b.1
      (contMDiffAt_id.prodMk contMDiffAt_const))
  have hmem : (t, σ b.1) ∈ (univ : Set T) ×ˢ W := ⟨mem_univ _, hσb ▸ hs b⟩
  have hin : ContMDiffAt (IT.prod IM) (IT.prod IP) ∞ (fun x : T × V => (x.1, σ x.2.1)) (t, b) :=
    contMDiffAt_fst.prodMk (hσ.comp (f := fun x : T × V => x.2.1) (t, b)
      (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt)
  have hcomp : ContMDiffAt (IT.prod IM) IY ∞ (fun x : T × V => f (x.1, σ x.2.1)) (t, b) :=
    (hf.contMDiffAt ((isOpen_univ.prod hW).mem_nhds hmem)).comp
      (f := fun x : T × V => (x.1, σ x.2.1)) (t, b) hin
  refine hcomp.congr_of_eventuallyEq ?_
  have h₁ : ∀ᶠ y in 𝓝 b.1, y ∈ e.baseSet := e.open_baseSet.mem_nhds hb
  filter_upwards [(continuous_subtype_val.comp continuous_snd).tendsto (t, b) |>.eventually h₁,
    ((hσ.continuousAt.tendsto.comp ((continuous_subtype_val.comp continuous_snd).tendsto
      (t, b)))).eventually (hW.mem_nhds hmem.2)] with y hy hyW
  exact hfib y.1 hyW ((e.proj_symm_apply' hy).trans (hsb y.2).symm)

variable {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G N} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- **A deformation carries cycles.** Let `K` deform the open set `W` of the total space
equivariantly to `ι ∘ r`, with `j` the map of bases of the bundle map `ι`.  A cycle over the image
of `W` has the integrals of closed forms and the values of cocycles of the image by `j` of a cycle
over the image of `r`. -/
theorem IsSmooth.exists_cycle_of_deformation (hP : P.IsSmooth IM I IP) (hQ : Q.IsSmooth IN I IQ)
    {W : Set P.E} (hW : IsOpen W)
    {r : P.E → Q.E} (hr : ContMDiffOn IP IQ ∞ r W)
    (hrG : ∀ (g : G) p, p ∈ W → r (op g • p) = op g • r p)
    {ι : Q.E → P.E} {j : N → M} (hj : ContMDiff IN IM ∞ j)
    (hjι : ∀ q, j (Q.proj q) = P.proj (ι q))
    {K : ℝ × P.E → P.E} (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod IP) IP ∞ K (univ ×ˢ W))
    (hKG : ∀ (g : G) t p, p ∈ W → K (t, op g • p) = op g • K (t, p))
    (hK₀ : ∀ p ∈ W, K (0, p) = p) (hK₁ : ∀ p ∈ W, K (1, p) = ι (r p))
    {k : ℕ} {z : SmoothSimplex IM M (k + 1) →₀ ℤ}
    (hz : ∀ σ ∈ z.support, ∀ x, σ.1 x ∈ P.proj '' W) (hzc : chainBoundary k z = 0) :
    ∃ z' : SmoothSimplex IN N (k + 1) →₀ ℤ, chainBoundary k z' = 0 ∧
      (∀ σ ∈ z'.support, ∀ x, σ.1 x ∈ Q.proj '' (r '' W)) ∧
      (∀ η : (x : M) → TangentSpace IM x [⋀^Fin (k + 1)]→L[ℝ] ℝ, IsSmoothForm IM η →
        extDeriv IM η = 0 → chainIntegral IM η (pushChain hj (k + 1) z') = chainIntegral IM η z) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (γ : C(M, Z))
        (α : singularCocyclesB ℤ Z ℤ (k + 1)),
        pulledCochain IM γ α.1 (pushChain hj (k + 1) z') = pulledCochain IM γ α.1 z := by
  classical
  let V : TopologicalSpace.Opens M := ⟨P.proj '' W, P.isOpenMap_proj W hW⟩
  obtain ⟨rbar, hrbar, hrb⟩ := hP.exists_descent (IT := 𝓘(ℝ, ℝ)) (T := ℝ) hW
    (f := fun x => Q.proj (r x.2))
    (hQ.contMDiff_proj.comp_contMDiffOn
      (hr.comp contMDiff_snd.contMDiffOn fun x hx => hx.2))
    (fun g t p hp => by
      show Q.proj (r (op g • p)) = Q.proj (r p)
      rw [hrG g p hp, Q.proj_smul]) (V := V) Subset.rfl
  obtain ⟨Kbar, hKbar, hKb⟩ := hP.exists_descent (IT := 𝓘(ℝ, ℝ)) (T := ℝ) hW
    (f := fun x => P.proj (K x)) (hP.contMDiff_proj.comp_contMDiffOn hK)
    (fun g t p hp => by
      show P.proj (K (t, op g • p)) = P.proj (K (t, p))
      rw [hKG g t p hp, P.proj_smul]) (V := V) Subset.rfl
  obtain ⟨d, hd, hdc⟩ := exists_pushChain_subtypeVal_eq (W := V) hz
  have hrc : ContMDiff IM IN ∞ fun b : V => rbar (0, b) :=
    hrbar.comp (contMDiff_const.prodMk contMDiff_id)
  have hval : ContMDiff IM IM ∞ (Subtype.val : V → M) := contMDiff_subtype_val
  have h₀ : ∀ b : V, Kbar (0, b) = b.1 := fun b => by
    obtain ⟨p, hp, hpb⟩ := b.2
    have := hKb 0 p (hpb ▸ b.2) hp
    simp only [hpb] at this
    rw [this, hK₀ p hp, hpb]
  have h₁ : ∀ b : V, Kbar (1, b) = j (rbar (0, b)) := fun b => by
    obtain ⟨p, hp, hpb⟩ := b.2
    have h := hKb 1 p (hpb ▸ b.2) hp
    have h' := hrb 0 p (hpb ▸ b.2) hp
    simp only [hpb] at h h'
    rw [h, h', hjι, hK₁ p hp]
  refine ⟨pushChain hrc (k + 1) d, ?_, fun σ hσ x => ?_, fun η hη hη' => ?_, fun γ α => ?_⟩
  · rw [chainBoundary_pushChain hrc, hdc hzc, map_zero]
  · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    obtain ⟨p, hp, hpb⟩ := (τ.1 x).2
    have h := hrb 0 p (hpb ▸ (τ.1 x).2) hp
    simp only [hpb] at h
    exact ⟨r p, mem_image_of_mem r hp, h.symm⟩
  · conv_rhs => rw [← hd]
    rw [pushChain_pushChain]
    exact chainIntegral_pushChain_eq_of_homotopy hKbar hval (hj.comp hrc) h₀ h₁ hη hη' (hdc hzc)
  · conv_rhs => rw [← hd]
    rw [pushChain_pushChain, pulledCochain_pushChain (hj.comp hrc), pulledCochain_pushChain hval]
    refine (pulledCochain_eq_of_homotopic ?_ α (hdc hzc)).symm
    exact ⟨{
      toFun := fun x => γ (Kbar ((x.1 : ℝ), x.2))
      continuous_toFun := γ.continuous.comp (hKbar.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      map_zero_left := fun b => congrArg γ (h₀ b)
      map_one_left := fun b => congrArg γ (h₁ b) }⟩

end PrincipalBundle
