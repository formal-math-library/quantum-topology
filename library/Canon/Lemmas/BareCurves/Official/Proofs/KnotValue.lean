/-
Lemmas only: the counts of the curves with boundary on the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.StartValue
import Canon.Lemmas.BareCurves.Leg.Forms
import Canon.Lemmas.BareCurves.Official.FlatOpen
import Canon.Lemmas.BareCurves.Official.FlatValue
import Canon.Lemmas.BareCurves.Official.Proofs.Finite
import Canon.Lemmas.BareCurves.Path.BraneSeries
import Canon.Lemmas.BareCurves.Path.TubePath

/-!
# The counts of the curves with boundary on the shifted conormal of a knot

When a power of `s` is put for the variable `Q ^ (1/2)`, the counts of the curves with a given
winding number have a sum.  It is the sum of the coloured invariants of the knot with the closed
idempotents.

## Main result

* `BareCurves.IsFlatConormal.finsum_rootVar_smul`: the sum of the counts.
-/

open AlgebraicTopology ConifoldTransition Filter KnotContact Manifold Metric Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region Annulus.IsIdempotentClosure)
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β : ℝ} {ξ : Space → Space}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  {J : EndoField E X} {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}
  {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
  {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {hF : thickening Annulus.region ≤ thickening phaseRegion}

/-- **The sum of the counts** of the curves with the winding number `k`, with a power of `s` in the
place of the variable `Q ^ (1/2)`. -/
theorem IsFlatConormal.finsum_rootVar_smul (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hξ : IsDualField K N N' ξ) (hd : IsDegree e i d)
    (hdeg : ∀ (u : BareMap (range i)) (v : u.carrier → Phase) (A),
      HasClass (range i) u.toFun A → (∀ p, (v p).2 ≠ 0 ∧ e (u.toFun p) = flatPoint (v p)) →
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) v = (d A).2)
    (hτ : IsCutArea τ F) (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hB : ∀ r ∈ Ioo 0 r₀, ∀ κ > 0, ∀ R' ≥ R, ∃ (J' : EndoField E X)
      (hJ' : IsAlmostComplexStructure J') (B' : Brane J' i 𝔰),
      IsFlatBrane K b g N N' R' h r κ e B' ∧ (∃ Ω, IsRealVolumeForm J' i Ω) ∧
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) →
          IsLagrangianPath i (fun _ => e) (fun _ => σ) (fun _ => J') ∧
          ∀ hJ A x, IsBraneSeries B σ hJ A x ↔ IsBraneSeries B' σ hJ' A x)
    {Z : ℤ → ℤ → CompletedSkein Annulus.region} (hZ : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀,
      ∀ σ : SymplecticForm 𝓘(ℝ, E) X, IsRestriction e σ (fun x => coneForm + a • τ x) →
        ∀ A, IsBraneSeries B σ hJ A (Z (d A).1 (d A).2))
    (hZ0 : ∀ k m, (k, m) ∉ range d → Z k m = 0) (hcl : IsSpinTest closes)
    (hcl₁ : ∀ c, closes ((OrientedFrameBundle.pushMap (preserves_includeSurface hF).2
      ((preserves_includeSurface hF).1.of_le (by simp)) rfl).comp c) ↔ spinTest 𝔰 c)
    (hcl' : IsTubeTest K N N' b g φ K₁ β closes closes')
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : IsTubeCount closes' Ψ)
    (hΨ' : ∀ μ : YoungDiagram, Ψ μ μ = 1 ∧
      ∀ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0)
    {M : ℤ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : IsBackwards K N L)
    {W : YoungDiagram → CountSkein Annulus.region} {H : YoungDiagram → Scalars}
    (hW : ∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ))
    (hH : ∀ μ, IsColouredInvariant (rootVar ^ M)⁻¹ rootVar L μ (H μ)) (k : ℕ) :
    ∑ᶠ m, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) • Z k m =
      CompletedSkein.of (∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, H μ • W μ) := by
  classical
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  have hh := hK.height_pos
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have hfin := (hK.finite_setOf_ne_zero hφ hd hτ hi hr₀ hB hZ hZ0 k).1
  obtain ⟨c₁, hc₁, H₁⟩ := exists_forall_mem_flatPart E X
  obtain ⟨c₂, hc₂, H₂⟩ := exists_isTubePath
  -- a small slope
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ : ∃ κ > 0, (k + 1) * (2 * Real.pi * β) * κ ≤ c₁ * h ∧
      k * (2 * Real.pi * β) * κ ≤ c₂ * h := by
    have hβ := hφ.pos
    have h1 : 0 < (k + 1) * (2 * Real.pi * β) := by positivity
    have h2 := mul_div_cancel₀ (min c₁ c₂ * h) h1.ne'
    refine ⟨min c₁ c₂ * h / ((k + 1) * (2 * Real.pi * β)), by positivity, h2.trans_le ?_,
      (le_trans ?_ h2.le).trans ?_⟩
    · gcongr
      exact min_le_left _ _
    · gcongr
      linarith
    · gcongr
      exact min_le_right _ _
  have hR : R ≤ R + 2 / κ := by
    have := div_pos two_pos hκ
    linarith
  -- the value in the flat part
  obtain ⟨s, δ, Jt, V', hJt⟩ := H₂ hK.toIsConormalFrame hφ hK.norm_lt hh hκ hκ₂ hK.le_norm
  obtain ⟨r₁, hr₁, hval⟩ := hJt.exists_isValue_flatPart hK.toIsConormalFrame hφ hξ hκ hh le_rfl hcl
    hcl₁ hcl' hΨ hΨ'
  obtain ⟨r, hr₂, hr₃⟩ : ∃ r, r ∈ Ioo 0 r₀ ∧ r ∈ Ioo 0 r₁ := by
    obtain ⟨r, h1, h2⟩ := exists_between (lt_min hr₀ hr₁)
    exact ⟨r, ⟨h1, h2.trans_le (min_le_left _ _)⟩, ⟨h1, h2.trans_le (min_le_right _ _)⟩⟩
  obtain ⟨J', hJ', B', hfl, ⟨Ω, hΩ⟩, a₁, ha₁, h1⟩ := hB r hr₂ κ hκ (R + 2 / κ) hR
  obtain ⟨ψ, j, hψ, hj, a₂, ha₂, h2⟩ := hK.exists_isOpenPart hτ hκ hR
  obtain ⟨σ₀, hσ₀, -⟩ := exists_flatForm hK.toIsConormalFrame hκ hh hj
  -- finitely many degrees
  obtain ⟨M₀, a₃, ha₃, h3⟩ := hK.exists_finset hφ hd hτ hi hκ (R + 2 / κ) k
  obtain ⟨a₄, ha₄, h4⟩ := hZ
  let M₁ : Finset ℤ := M₀ ∪ hfin.toFinset
  have hS := finite_setOf_degree hd k M₁
  have h5 (A) (hA : (d A).1 = k) := H₁ hK hφ hd hτ hi hκ le_rfl A (by
    rw [hA, Int.cast_natCast]
    exact hκ₁)
  choose! a₅ ha₅ h5 using h5
  -- a small area of the line
  obtain ⟨Js, hJs, hJs'⟩ := exists_isSmoothFamily (X := X) (e := fun _ => e)
    (he.contMDiff.comp contMDiff_snd) fun _ => ⟨he, hr⟩
  obtain ⟨U, hU, hJU, -⟩ := hJs 0
  obtain ⟨a₆, ha₆, h6⟩ := exists_forall_exists_isRestriction he hr (hJs' 0)
    (hJU 0 (mem_of_mem_nhds hU)) hτ
  have hs {c : ℝ} (hc : 0 < c) : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioc 0 c := Ioc_mem_nhdsGT hc
  obtain ⟨a, h71, h72, h73, h74, h75, h76⟩ := ((hs ha₁).and ((hs ha₂).and ((hs ha₃).and
    ((hs ha₄).and (((eventually_all_finite hS).2 fun A hA => hs (ha₅ A hA.1)).and
      (hs ha₆)))))).exists
  obtain ⟨σ, hσ⟩ := h6 a h76
  obtain ⟨h8, h9⟩ := h1 a h71 σ hσ
  have hLσ := h8.isLagrangianEmbedding 0
  obtain ⟨σ', hσ', hL', ho⟩ := h2 a h72 σ hσ hLσ J' hfl.isFlatOn
  obtain ⟨ε, hε, hε', C, hC⟩ :=
    h8.toIsTamePath.exists_forall_isTameMap (δ := 1 / 10) (by norm_num)
  have hM (u : BareMap (range i)) (J'' : u.carrier → EndoField E X)
      (hJ'' : ∀ p, IsWithin σ J' ε (u.toFun p) (J'' p (u.toFun p)) (J' (u.toFun p)))
      (hu : u.IsHolomorphic J'') (A) (hA : HasClass (range i) u.toFun A) (hk : (d A).1 = k) :
      ((∀ p, u.toFun p ∈ range ψ) → (d A).2 ∈ M₁) ∧
        (u ∈ BareMap.reduced (range i) → (d A).2 ∈ M₁ → ∀ p, u.toFun p ∈ range ψ) := by
    have h10 (p) := isWithin_mono (h8.isTamed 0) hε.le hε' (hJ'' p)
    refine ⟨fun hp => Finset.mem_union_left _ (h3 a h73 σ J' hσ (h8.isTamed 0) hfl.isFlatOn u J''
      h10 hu (fun p => ?_) A hA hk), fun hu' hA' p => ?_⟩
    · obtain ⟨q, hq⟩ := hp p
      exact ⟨q, q.2.1.le, q.2.2.le, by rw [← hq, hψ]⟩
    · obtain ⟨q, h11, h12, h13⟩ := (h5 A hk a (h75 A ⟨hk, hA'⟩) σ J' hσ hJ' (h8.isTamed 0)
        hfl.isFlatOn u hu' J'' h10 hu (hC 0 ⟨le_rfl, zero_le_one⟩ u J'' hJ'' hu).density_nonneg
          hA).2 p
      exact ⟨⟨q, h11, h12⟩, he.isEmbedding.injective ((hψ _).trans h13.symm)⟩
  -- up to each power of `z`
  rw [finsum_eq_sum_of_support_subset (s := M₁) _ fun m hm => Finset.mem_union_right _
    (hfin.mem_toFinset.2 (right_ne_zero_of_smul hm))]
  refine Subtype.ext (funext fun m => ?_)
  obtain ⟨n₀, h10⟩ := hval r hr₃ hj hσ₀ (fun q v w => by
    have h11 : σ₀.toFun q ![v, w] = _ := hσ₀ q v w
    have h12 : σ₀.toFun q ![v, slopeField κ q v] = _ := hσ₀ q v _
    have h13 : σ₀.toFun q ![w, slopeField κ q w] = _ := hσ₀ q w _
    rw [h11, h12, h13]
    exact hσ' q v w) hL' hL hW hH k le_rfl m
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup Annulus.region m
  obtain ⟨n, hn, hn'⟩ : ∃ n ≤ n₀, m ≤ 1 - n := ⟨min n₀ (1 - m), min_le_left _ _, by omega⟩
  obtain ⟨f, hf, hy⟩ := h10 n hn V π fun x hx => (hπ x).2 hx
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective
    ((∑ m ∈ M₁, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) • Z k m).1 (1 - n))
  obtain ⟨_, -, hgood⟩ := h8.exists_isGood (t₀ := 0) (fun _ => ⟨he, hr⟩)
    hK.isClosedEmbedding.isClosed_range hΩ hS ⟨le_rfl, zero_le_one⟩ B'
  have key := hfl.eq_of_isGood hκ hK hφ hd (h8.isTamed 0) hLσ hdeg hψ (ho _) hσ₀ hσ' hε hM
    (Z := Z k) (fun A hA _ => (h9 hJ A _).1 (by
      have h11 := h4 a h74 σ hσ A
      rwa [hA] at h11)) (hZ0 k) (fun δ hδ => (hgood n δ hδ).imp fun Λ hΛ => ⟨hΛ.1, hΛ.2.2⟩)
    (fun x hx => (hπ x).2 (orderSubgroup_antitone _ hn' hx)) hf (by exact_mod_cast hy) hy₀.symm
  refine (Subtype.prop (∑ m ∈ M₁, ((rootVar ^ (M * m) : Scalarsˣ) : Scalars) • Z k m) m (1 - n) hn'
    y₀ hy₀.symm).trans (QuotientAddGroup.eq.2 ((hπ _).1 ?_))
  rw [map_add, map_neg, key, neg_add_cancel]

end BareCurves
