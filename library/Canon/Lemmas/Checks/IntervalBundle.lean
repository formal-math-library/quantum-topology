/-
Bundles of singular manifolds over an interval are trivial.
-/
import Canon.Lemmas.FurtherTheory.ConicalFamilies.LineProduct
import Canon.Lemmas.FurtherTheory.StratifiedHomology.ComponentPoset
import Canon.Lemmas.Topology.Conical.Generation.Slice
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Family
import Canon.Lemmas.Topology.Conical.LevelEmbedding

/-!
# Bundles of singular manifolds over an interval

A continuous function on a singular manifold is a bundle over an open interval if near every number
of the interval it is, as a singular manifold, a product with the line.  Then it is such a product
over the whole interval, so the definition of a collar-gluing, which asks for a trivialisation, asks
for no more than a bundle.

No flow is needed.  A trivialisation over `(a, c)` and one over `(b, d)` that overlaps it give one
over `(a, d)`: an increasing diffeomorphism that fixes the numbers up to some `μ < c` and takes `c`
to `d` moves the manifold along the levels of the second trivialisation, and the first one followed
by this move is defined over `(a, d)`.  It is unchanged up to `μ`, so trivialisations over growing
intervals can be chosen to have a limit.

## Main definitions

* `Checks.IntervalBundle.IsTrivialOver f a b`: the function `f` is a trivial bundle over `(a, b)`.
* `Checks.IntervalBundle.IsBundleOver f a b`: it is one near every number of the interval.

## Main results

* `Checks.IntervalBundle.IsBundleOver.isTrivialOver`: bundles over an interval are trivial.
* `Checks.IntervalBundle.isTrivialOverInterval_iff_isBundleOver`: collar-gluings are the continuous
  functions with values in `[-1, 1]` that are bundles over `(-1, 1)`.
-/

open Set Filter Topology FurtherTheory

noncomputable section

namespace Checks.IntervalBundle

/-- Numbers `μ < γ ≤ δ` have a diffeomorphism of the line that fixes all numbers up to `μ` and
takes `γ` to `δ`. -/
theorem exists_diffeo {μ γ δ : ℝ} (h : μ < γ) (h' : γ ≤ δ) :
    ∃ e : ℝ ≃o ℝ, ContDiff ℝ (⊤ : ℕ∞) e ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm ∧ (∀ s, 0 < deriv e s) ∧
      (∀ s ≤ μ, e s = s) ∧ e γ = δ := by
  have hpos : 0 < expNegInvGlue (γ - μ) := expNegInvGlue.pos_of_pos (sub_pos.2 h)
  let κ := (δ - γ) / expNegInvGlue (γ - μ)
  have hκ : 0 ≤ κ := div_nonneg (sub_nonneg.2 h') hpos.le
  let q : ℝ → ℝ := fun s => κ * expNegInvGlue (s - μ)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  have hqm : Monotone q := fun s t hst =>
    mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (sub_le_sub_right hst μ)) hκ
  have hq0 : ∀ s, 0 ≤ q s := fun s => mul_nonneg hκ (expNegInvGlue.nonneg _)
  let g : ℝ → ℝ := fun s => s + q s
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_id.add hq
  have hgm : StrictMono g := strictMono_id.add_monotone hqm
  have hfix : ∀ s ≤ μ, g s = s := fun s hs => by
    simp [g, q, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hs)]
  have hsurj : Function.Surjective g := hg.continuous.surjective
    (tendsto_atTop_mono (fun s => le_add_of_nonneg_right (hq0 s)) tendsto_id)
    (tendsto_id.congr' (eventually_atBot.2 ⟨μ, fun s hs => (hfix s hs).symm⟩))
  let e : ℝ ≃o ℝ := hgm.orderIsoOfSurjective g hsurj
  have hd : ∀ s, HasDerivAt g (1 + deriv q s) s := fun s =>
    (hasDerivAt_id s).add (hq.differentiable (by simp) s).hasDerivAt
  have hd' : ∀ s, 0 < 1 + deriv q s := fun s => by
    have := hqm.deriv_nonneg (x := s)
    linarith
  refine ⟨e, hg, e.toHomeomorph.contDiff_symm_deriv (fun s => (hd' s).ne') hd hg, fun s => ?_,
    hfix, ?_⟩
  · show 0 < deriv g s
    rw [(hd s).deriv]
    exact hd' s
  · show γ + (δ - γ) / expNegInvGlue (γ - μ) * expNegInvGlue (γ - μ) = δ
    rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

variable {X X₀ : ConicallySmoothStratifiedSpace}

/-- The function `f` on the singular manifold `X` *is a trivial bundle over* `(a, b)`: the part of
`X` over the interval is the product of a singular manifold with the line, by an isomorphism over an
increasing diffeomorphism of the line with `(a, b)`. -/
def IsTrivialOver (f : X.carrier → ℝ) (a b : ℝ) : Prop :=
  ∃ (X₀ : ConicallySmoothStratifiedSpace) (φ : ℝ × X₀.carrier → X.carrier) (ψ : ℝ ≃o Ioo a b),
    IsOpenCylinderEmbedding φ ∧ ContDiff ℝ (⊤ : ℕ∞) (fun t => (ψ t : ℝ)) ∧
      (∀ t, 0 < deriv (fun t => (ψ t : ℝ)) t) ∧ range φ = f ⁻¹' Ioo a b ∧ ∀ t x, f (φ (t, x)) = ψ t

/-- An isomorphism of the product of `X₀` with the line, as a singular manifold, with the part of
`X` over `(a, b)`, the function `f` being `ψ t` at the image of `(t, x)`. -/
structure IsProductOver [ParacompactSpace (ℝ × X₀.carrier)] (f : X.carrier → ℝ) {a b : ℝ}
    (φ : ℝ × X₀.carrier → X.carrier) (ψ : ℝ ≃o Ioo a b) : Prop where
  /-- It is an open embedding of singular manifolds. -/
  embedding : IsOpenEmbeddingFamily (X := lineProduct X₀) (Fin 0 → ℝ) fun z => φ z.2
  /-- The coordinate of the interval is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) fun t => (ψ t : ℝ)
  /-- The coordinate of the interval has positive derivative. -/
  deriv_pos : ∀ t, 0 < deriv (fun t => (ψ t : ℝ)) t
  /-- All of the part over the interval is met. -/
  subset_range : f ⁻¹' Ioo a b ⊆ range φ
  /-- The value of the function. -/
  level : ∀ t x, f (φ (t, x)) = ψ t

/-- A trivialisation as an isomorphism of singular manifolds. -/
theorem IsTrivialOver.exists_isProductOver {f : X.carrier → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsTrivialOver f a b) :
    ∃ (X₀ : ConicallySmoothStratifiedSpace) (_ : ParacompactSpace (ℝ × X₀.carrier))
      (φ : ℝ × X₀.carrier → X.carrier) (ψ : ℝ ≃o Ioo a b), IsProductOver f φ ψ := by
  obtain ⟨X₀, φ, ψ, hφ, hψ, hd, hr, hl⟩ := h
  have := paracompactSpace_preimage ⟨f, hf⟩ (isOpen_Ioo (a := a) (b := b))
  have e := hφ.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hp : ParacompactSpace (ℝ × X₀.carrier) := e.isClosedEmbedding.paracompactSpace
  refine ⟨X₀, hp, φ, ψ, StratifiedHomology.isOpenEmbeddingFamily_of_components (X := lineProduct X₀)
    hφ.1 (fun z z' _ => hφ.2.2 z z') (fun z => ?_) _, hψ, hd, hr.ge, hl⟩
  obtain ⟨η, hη, w, hw⟩ := X₀.str.exists_mem_range_map z.2
  refine ⟨_, mem_charts_lineProduct hη, ⟨((splitHead η.dim).symm (z.1, w.1), w.2), ?_⟩, hφ.2.1 η hη⟩
  show lineMap η.map _ = z
  refine Prod.ext ?_ ?_
  · simp [lineMap, splitHead_symm_apply]
  · simpa [lineMap, splitHead_symm_apply] using hw

/-- An isomorphism of singular manifolds with the product is a trivialisation: the charts of the
base whose links meet all their strata give charts, so the base is a slice. -/
theorem IsProductOver.isTrivialOver [ParacompactSpace (ℝ × X₀.carrier)] {f : X.carrier → ℝ}
    {a b : ℝ} {φ : ℝ × X₀.carrier → X.carrier} {ψ : ℝ ≃o Ioo a b} (h : IsProductOver f φ ψ) :
    IsTrivialOver f a b := by
  have he : IsOpenEmbedding φ := h.embedding.isOpenEmbedding 0
  have hcov : ∀ x : X₀.carrier, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X₀.carrier),
        X.IsSliceChart φ n L a σ ∧ x ∈ range σ := fun x => by
    obtain ⟨η₀, hη₀, hx⟩ := X₀.str.exists_mem_range_map x
    obtain ⟨η, hη, hs, hr⟩ := X₀.str.exists_chart_surjective hη₀
    exact ⟨η.dim, η.link, η.str, η.map, ⟨X₀.str.isOpenEmbedding_map hη,
      StratifiedHomology.comp_mem_charts h.embedding 0 (mem_charts_lineProduct hη) hs⟩,
      hr.symm ▸ hx⟩
  refine ⟨ConicallySmoothStratifiedSpace.slice hcov he, φ, ψ,
    ConicallySmoothStratifiedSpace.isOpenCylinderEmbedding_slice hcov he, h.contDiff, h.deriv_pos,
    subset_antisymm ?_ h.subset_range, h.level⟩
  rintro _ ⟨z, rfl⟩
  exact mem_preimage.2 (h.level z.1 z.2 ▸ (ψ z.1).2)

/-- An increasing affine function takes `b` to `-1` and `d` to `1`. -/
theorem exists_affine {b d : ℝ} (h : b < d) :
    ∃ G : ℝ ≃o ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) G.symm ∧ (∀ s, 0 < deriv G s) ∧
      G b = -1 ∧ G d = 1 := by
  have hk : 0 < 2 / (d - b) := div_pos two_pos (sub_pos.2 h)
  have hd : ∀ s : ℝ, HasDerivAt (fun s => 2 / (d - b) * (s + -((b + d) / 2))) (2 / (d - b)) s :=
    fun s => by simpa using ((hasDerivAt_id s).add_const (-((b + d) / 2))).const_mul (2 / (d - b))
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun s => 2 / (d - b) * (s + -((b + d) / 2)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  let G : ℝ ≃o ℝ := (OrderIso.addRight (-((b + d) / 2))).trans (OrderIso.mulLeft₀ (2 / (d - b)) hk)
  refine ⟨G, hc, G.toHomeomorph.contDiff_symm_deriv (fun _ => hk.ne') hd hc, fun s => ?_, ?_, ?_⟩
  · exact (hd s).deriv ▸ hk
  · show 2 / (d - b) * (b + -((b + d) / 2)) = -1
    have := (sub_pos.2 h).ne'
    field_simp
    ring
  · show 2 / (d - b) * (d + -((b + d) / 2)) = 1
    have := (sub_pos.2 h).ne'
    field_simp
    ring

/-- A trivialisation after an increasing diffeomorphism of the line. -/
theorem exists_orderIso_comp {a c a' c' : ℝ} (ψ : ℝ ≃o Ioo a c)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) fun t => (ψ t : ℝ)) (hd : ∀ t, 0 < deriv (fun t => (ψ t : ℝ)) t)
    (e : ℝ ≃o ℝ) (he : ContDiff ℝ (⊤ : ℕ∞) e) (hed : ∀ s, 0 < deriv e s) (ha : e a = a')
    (hc : e c = c') :
    ∃ ψ' : ℝ ≃o Ioo a' c', (∀ t, (ψ' t : ℝ) = e (ψ t)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (ψ' t : ℝ)) ∧ ∀ t, 0 < deriv (fun t => (ψ' t : ℝ)) t := by
  have hmem : ∀ t, e (ψ t) ∈ Ioo a' c' := fun t =>
    ⟨ha ▸ e.strictMono (ψ t).2.1, hc ▸ e.strictMono (ψ t).2.2⟩
  let ψ' : ℝ ≃o Ioo a' c' := StrictMono.orderIsoOfSurjective (fun t => ⟨e (ψ t), hmem t⟩)
    (fun s t h => e.strictMono (ψ.strictMono h)) fun y => by
      have hy : e.symm y ∈ Ioo a c :=
        ⟨by rw [← e.lt_iff_lt, ha, e.apply_symm_apply]; exact y.2.1,
          by rw [← e.lt_iff_lt, hc, e.apply_symm_apply]; exact y.2.2⟩
      exact ⟨ψ.symm ⟨_, hy⟩, Subtype.ext (by simp)⟩
  refine ⟨ψ', fun _ => rfl, he.comp hψ, fun t => ?_⟩
  have h := HasDerivAt.comp t (he.differentiable (by simp) (ψ t)).hasDerivAt
    (hψ.differentiable (by simp) t).hasDerivAt
  show 0 < deriv (fun t => e (ψ t)) t
  rw [show deriv (fun t => e (ψ t)) t = _ from h.deriv]
  exact mul_pos (hed _) (hd t)

/-- An increasing diffeomorphism that fixes the numbers up to `μ`, as a change of levels in the
coordinate in which an interval `(b, d)` is `(-1, 1)`. -/
theorem isLevelMap {b d μ s₁ : ℝ} {G e : ℝ ≃o ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG' : ContDiff ℝ (⊤ : ℕ∞) G.symm) (hGb : G b = -1) (hGd : G d = 1)
    (he : ContDiff ℝ (⊤ : ℕ∞) e) (hbμ : b < μ) (hfix : ∀ s ≤ μ, e s = s) (h₁ : s₁ ≤ d)
    (h₂ : e s₁ ≤ d) :
    IsLevelMap (E := Fin 0 → ℝ) (fun z => G (e (G.symm z.2))) {z | G.symm z.2 < s₁} := by
  have hc : Continuous fun z : (Fin 0 → ℝ) × ℝ => G.symm z.2 := hG'.continuous.comp continuous_snd
  refine ⟨isOpen_lt hc continuous_const, (hG.comp (he.comp (hG'.comp contDiff_snd))).contDiffOn,
    fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have hb : b < G.symm z.2 := (OrderIso.lt_symm_apply _).2 (hGb ▸ hz'.1)
    refine ⟨?_, ?_⟩
    · rw [← hGb, G.lt_iff_lt, ← hfix b hbμ.le]
      exact e.strictMono hb
    · rw [← hGd, G.lt_iff_lt]
      exact (e.strictMono hz).trans_le h₂
  · have hb : G.symm z.2 ≤ b := by
      rw [OrderIso.symm_apply_le, hGb]
      exact not_lt.1 fun h => hz' ⟨h, by
        rw [← hGd, ← OrderIso.symm_apply_lt]
        exact lt_of_lt_of_le hz h₁⟩
    filter_upwards [hc.continuousAt.eventually_lt_const (hb.trans_lt hbμ)] with w hw
    rw [hfix _ hw.le, G.apply_symm_apply]

/-- A trivialisation over `(a, c)` and a second one over `(b, d)`, with `b < c ≤ d`, give one over
`(a, d)` which agrees with the first on the coordinates up to any `t₀`. -/
theorem IsProductOver.exists_extension [ParacompactSpace (ℝ × X₀.carrier)] {f : X.carrier → ℝ}
    (hf : Continuous f) {a b c d : ℝ} {φ : ℝ × X₀.carrier → X.carrier} {ψ : ℝ ≃o Ioo a c}
    (h : IsProductOver f φ ψ) (h₂ : IsTrivialOver f b d) (hbc : b < c) (hcd : c ≤ d) (t₀ : ℝ) :
    ∃ (φ' : ℝ × X₀.carrier → X.carrier) (ψ' : ℝ ≃o Ioo a d), IsProductOver f φ' ψ' ∧
      ∀ t ≤ t₀, (ψ' t : ℝ) = ψ t ∧ ∀ x, φ' (t, x) = φ (t, x) := by
  obtain ⟨X₂, φ₂, ψ₂, hφ₂, hψ₂, hd₂, hr₂, hl₂⟩ := h₂
  obtain ⟨G, hG, hG', hGd, hGb, hG1⟩ := exists_affine (hbc.trans_le hcd)
  obtain ⟨ψ₃, hψ₃, hψ₃c, hψ₃d⟩ := exists_orderIso_comp ψ₂ hψ₂ hd₂ G hG hGd hGb hG1
  have hlevel : IsLevelCylinder φ₂ (fun y => G (f y)) ψ₃ :=
    ⟨hφ₂, hG.continuous.comp hf, hr₂.trans (Set.ext fun y => by
      rw [mem_preimage, mem_preimage, ← hGb, ← hG1, mem_Ioo, mem_Ioo, G.lt_iff_lt, G.lt_iff_lt]),
      fun t x => by rw [hl₂, hψ₃], hψ₃c, hψ₃d⟩
  -- a number between `b` and `c` beyond the value at `t₀`
  obtain ⟨μ, hμ, hμc⟩ := exists_between (max_lt hbc (ψ t₀).2.2)
  obtain ⟨hbμ, hψμ⟩ := max_lt_iff.1 hμ
  obtain ⟨e, he, he', hed, hfix, hec⟩ := exists_diffeo hμc hcd
  have hea : e a = a := hfix a ((ψ t₀).2.1.trans hψμ).le
  obtain ⟨ψ', hψ', hψ'c, hψ'd⟩ := exists_orderIso_comp ψ h.contDiff h.deriv_pos e he hed hea hec
  have hL := isLevelMap hG hG' hGb hG1 he hbμ hfix hcd hec.le
  have hL' := isLevelMap hG hG' hGb hG1 he' hbμ
    (fun s hs => (OrderIso.symm_apply_eq _).2 (hfix s hs).symm) le_rfl
    (((OrderIso.symm_apply_eq _).2 hec.symm).le.trans hcd)
  -- the move of `X` along the levels, and its inverse
  let F := levelMove φ₂ (fun y => G (f y)) ψ₃ fun z : (Fin 0 → ℝ) × ℝ => G (e (G.symm z.2))
  let F' := levelMove φ₂ (fun y => G (f y)) ψ₃ fun z : (Fin 0 → ℝ) × ℝ => G (e.symm (G.symm z.2))
  have hF : ∀ p {y}, f y < c → f (F (p, y)) = e (f y) := fun p y hy =>
    G.injective ((hlevel.level_levelMove hL p (by simpa using hy)).trans (by simp))
  have hF' : ∀ p {y}, f y < d → f (F' (p, y)) = e.symm (f y) := fun p y hy =>
    G.injective ((hlevel.level_levelMove hL' p (by simpa using hy)).trans (by simp))
  have hF'F : ∀ p {y}, f y < c → F' (p, F (p, y)) = y := fun p y hy =>
    hlevel.levelMove_levelMove hL p (by simpa using hy) (by simp)
  have hFF' : ∀ p {y}, f y < d → F (p, F' (p, y)) = y := fun p y hy =>
    hlevel.levelMove_levelMove hL' p (by simpa using hy) (by simp)
  have hφc : ∀ z, f (φ z) < c := fun z => h.level z.1 z.2 ▸ (ψ z.1).2.2
  have hφd : ∀ p z, f (F (p, φ z)) < d := fun p z => by
    rw [hF p (hφc z), ← hec]
    exact e.strictMono (hφc z)
  obtain ⟨j, hj, hjφ⟩ := h.embedding.exists_conj (isOpenEmbeddingFamily_id (X := X))
    (hL'.isOpen.preimage (continuous_fst.prodMk (hlevel.continuous.comp continuous_snd)))
    (hlevel.isConicallySmoothFamilyOn_levelMove hL) (hlevel.continuousOn_levelMove hL)
    (hlevel.isConicallySmoothFamilyOn_levelMove hL') (hlevel.continuousOn_levelMove hL')
    (fun z => by simpa using hφc z.2) (fun z => by simpa using hφd z.1 z.2) (fun z => ⟨(_, _), rfl⟩)
    (fun z => hF'F z.1 (hφc z.2)) (fun w hw _ => hFF' w.1 (by simpa using hw))
    fun w _ => hlevel.strat_levelMove _ w
  refine ⟨fun z => F (0, φ z), ψ', ⟨?_, hψ'c, hψ'd, fun y hy => ?_, fun t x => ?_⟩, fun t ht => ?_⟩
  · refine cast (congrArg _ (funext fun z => ?_)) hj
    exact (hjφ z).trans (congrArg (fun p => F (p, φ z.2)) (Subsingleton.elim _ _))
  · have hy' : f (F' (0, y)) ∈ Ioo a c := by
      rw [hF' 0 hy.2]
      exact ⟨(OrderIso.lt_symm_apply _).2 (hea.symm ▸ hy.1),
        (OrderIso.symm_apply_lt _).2 (hec.symm ▸ hy.2)⟩
    obtain ⟨z, hz⟩ := h.subset_range hy'
    exact ⟨z, (congrArg (fun x => F (0, x)) hz).trans (hFF' 0 hy.2)⟩
  · rw [hF 0 (hφc _), hψ', h.level]
  · have hψt : (ψ t : ℝ) ≤ μ := (Subtype.coe_le_coe.2 (ψ.monotone ht)).trans hψμ.le
    refine ⟨(hψ' t).trans (hfix _ hψt), fun x => hlevel.levelMove_eq_self _ _ ?_⟩
    rw [h.level]
    simp [hfix _ hψt]

/-- A trivialisation over `(a, c)` extends over intervals that come as near to `(a, B)` as one
likes, if the function is a trivial bundle near every number between `a` and `B`. -/
theorem IsProductOver.exists_near [ParacompactSpace (ℝ × X₀.carrier)] {f : X.carrier → ℝ}
    (hf : Continuous f) {a c B : ℝ} {φ : ℝ × X₀.carrier → X.carrier} {ψ : ℝ ≃o Ioo a c}
    (h : IsProductOver f φ ψ) (hc : c ≤ B)
    (hloc : ∀ s ∈ Ioo a B, ∃ b d, s ∈ Ioo b d ∧ d ≤ B ∧ IsTrivialOver f b d) (t₀ : ℝ) {c₀ : ℝ}
    (hc₀ : c₀ < B) :
    ∃ c' ∈ Ioc c₀ B, ∃ (φ' : ℝ × X₀.carrier → X.carrier) (ψ' : ℝ ≃o Ioo a c'),
      IsProductOver f φ' ψ' ∧ ∀ t ≤ t₀, (ψ' t : ℝ) = ψ t ∧ ∀ x, φ' (t, x) = φ (t, x) := by
  let S : Set ℝ := {c' | c' ≤ B ∧ ∃ (φ' : ℝ × X₀.carrier → X.carrier) (ψ' : ℝ ≃o Ioo a c'),
    IsProductOver f φ' ψ' ∧ ∀ t ≤ t₀, (ψ' t : ℝ) = ψ t ∧ ∀ x, φ' (t, x) = φ (t, x)}
  have hcS : c ∈ S := ⟨hc, φ, ψ, h, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have hSB : BddAbove S := ⟨B, fun _ hs => hs.1⟩
  by_contra hno
  have hs : sSup S ≤ c₀ := csSup_le ⟨c, hcS⟩ fun c' hc' =>
    not_lt.1 fun hlt => hno ⟨c', ⟨hlt, hc'.1⟩, hc'.2⟩
  obtain ⟨b, d, ⟨hb, hd⟩, hdB, htriv⟩ := hloc (sSup S)
    ⟨((ψ 0).2.1.trans (ψ 0).2.2).trans_le (le_csSup hSB hcS), hs.trans_lt hc₀⟩
  obtain ⟨c', hc', hbc'⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hb
  obtain ⟨-, φ', ψ', h', hag⟩ := id hc'
  obtain ⟨φ'', ψ'', h'', hag'⟩ :=
    h'.exists_extension hf htriv hbc' ((le_csSup hSB hc').trans hd.le) t₀
  refine not_le.2 hd (le_csSup hSB ⟨hdB, φ'', ψ'', h'', fun t ht => ?_⟩)
  exact ⟨(hag' t ht).1.trans (hag t ht).1, fun x => ((hag' t ht).2 x).trans ((hag t ht).2 x)⟩

/-- A function that is a trivial bundle over `(a, c)` and near every number between `a` and `B` is
one over `(a, B)`: trivialisations over growing intervals, each agreeing with the one before it on
the coordinates up to larger and larger numbers, have a limit. -/
theorem IsProductOver.isTrivialOver_of_locally [ParacompactSpace (ℝ × X₀.carrier)]
    {f : X.carrier → ℝ} (hf : Continuous f) {a c B : ℝ} {φ : ℝ × X₀.carrier → X.carrier}
    {ψ : ℝ ≃o Ioo a c} (h : IsProductOver f φ ψ) (hc : c ≤ B)
    (hloc : ∀ s ∈ Ioo a B, ∃ b d, s ∈ Ioo b d ∧ d ≤ B ∧ IsTrivialOver f b d) :
    IsTrivialOver f a B := by
  let S := Σ' (c T : ℝ) (φ : ℝ × X₀.carrier → X.carrier) (ψ : ℝ ≃o Ioo a c),
    IsProductOver f φ ψ ∧ c ≤ B
  let T : S → ℝ := fun s => s.2.1
  let Φ : S → ℝ × X₀.carrier → X.carrier := fun s => s.2.2.1
  let Ψ : S → ℝ → ℝ := fun s t => s.2.2.2.1 t
  have step : ∀ (n : ℕ) (s : S), ∃ s' : S, T s + 1 ≤ T s' ∧ B - 1 / (n + 1) < Ψ s' (T s') ∧
      ∀ t ≤ T s, Ψ s' t = Ψ s t ∧ ∀ x, Φ s' (t, x) = Φ s (t, x) := by
    rintro n ⟨c, t₀, φ, ψ, h, hc⟩
    obtain ⟨c', hc', φ', ψ', h', hag⟩ := h.exists_near hf hc hloc t₀ (c₀ := B - 1 / (n + 1))
      (sub_lt_self _ (by positivity))
    obtain ⟨y, hy, hyc⟩ := exists_between (max_lt ((ψ' 0).2.1.trans (ψ' 0).2.2) hc'.1)
    obtain ⟨hya, hyB⟩ := max_lt_iff.1 hy
    refine ⟨⟨c', max (t₀ + 1) (ψ'.symm ⟨y, hya, hyc⟩), φ', ψ', h', hc'.2⟩, le_max_left _ _,
      hyB.trans_le ?_, hag⟩
    have := ψ'.monotone (le_max_right (t₀ + 1) (ψ'.symm ⟨y, hya, hyc⟩))
    rw [ψ'.apply_symm_apply] at this
    exact this
  choose next hT hB hag using step
  let seq : ℕ → S := fun n => Nat.rec ⟨c, 0, φ, ψ, h, hc⟩ next n
  have hTn : ∀ n : ℕ, (n : ℝ) ≤ T (seq n) := fun n => by
    induction n with
    | zero => exact Nat.cast_zero.le
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (hT n (seq n))
  have hagree : ∀ {n m : ℕ}, n ≤ m → ∀ t ≤ T (seq n), Ψ (seq m) t = Ψ (seq n) t ∧
      ∀ x, Φ (seq m) (t, x) = Φ (seq n) (t, x) := fun {n m} hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact fun t _ => ⟨rfl, fun _ => rfl⟩
    | succ m hm ih =>
      have hT' : Monotone fun n => T (seq n) :=
        monotone_nat_of_le_succ fun n => (le_add_of_nonneg_right zero_le_one).trans (hT n (seq n))
      intro t ht
      have h' := hag m (seq m) t (ht.trans (hT' hm))
      exact ⟨h'.1.trans (ih t ht).1, fun x => (h'.2 x).trans ((ih t ht).2 x)⟩
  choose ν hν using fun t : ℝ => (exists_nat_gt t).imp fun n hn => hn.trans_le (hTn n)
  -- the limit
  let u : ℝ → ℝ := fun t => Ψ (seq (ν t)) t
  let κ : ℝ × X₀.carrier → X.carrier := fun z => Φ (seq (ν z.1)) z
  have hlim : ∀ n, ∀ t ≤ T (seq n), u t = Ψ (seq n) t ∧ ∀ x, κ (t, x) = Φ (seq n) (t, x) :=
    fun n t ht => (le_total n (ν t)).elim (fun hn => hagree hn t ht) fun hn =>
      ⟨(hagree hn t (hν t).le).1.symm, fun x => ((hagree hn t (hν t).le).2 x).symm⟩
  have hmem : ∀ t, u t ∈ Ioo a B := fun t =>
    ⟨((seq (ν t)).2.2.2.1 t).2.1, ((seq (ν t)).2.2.2.1 t).2.2.trans_le (seq (ν t)).2.2.2.2.2⟩
  have hmono : StrictMono u := fun s t hst => by
    rw [(hlim (ν t) s (hst.trans (hν t)).le).1]
    exact (seq (ν t)).2.2.2.1.strictMono hst
  have hex : ∀ y ∈ Ioo a B, ∃ n t, t < T (seq n) ∧ (seq n).2.2.2.1 t = y := fun y hy => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy.2)
    let ψ' := (seq (k + 1)).2.2.2.1
    have hlt : y < ψ' (T (seq (k + 1))) := (lt_sub_comm.1 hk).trans (hB k (seq k))
    have hval : (ψ' (ψ'.symm ⟨y, hy.1, hlt.trans (ψ' _).2.2⟩) : ℝ) = y :=
      congrArg Subtype.val (ψ'.apply_symm_apply _)
    exact ⟨k + 1, _, ψ'.lt_iff_lt.1 (Subtype.coe_lt_coe.1 (hval.trans_lt hlt)), hval⟩
  let χ : ℝ ≃o Ioo a B := StrictMono.orderIsoOfSurjective (fun t => ⟨u t, hmem t⟩)
    (fun s t hst => hmono hst) fun y => by
      obtain ⟨n, t, ht, hy⟩ := hex y y.2
      exact ⟨t, Subtype.ext ((hlim n t ht.le).1.trans hy)⟩
  have hev : ∀ t, u =ᶠ[𝓝 t] Ψ (seq (ν t)) := fun t =>
    (eventually_lt_nhds (hν t)).mono fun s hs => (hlim _ s hs.le).1
  have hκ : IsProductOver f κ χ := by
    refine ⟨.of_locally fun z z' => ?_, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_,
      fun y hy => ?_, fun t x => ?_⟩
    · let n := ν (max z.2.1 z'.2.1)
      have hn := max_lt_iff.1 (hν (max z.2.1 z'.2.1))
      have hev' : ∀ w : (Fin 0 → ℝ) × ℝ × X₀.carrier, w.2.1 < T (seq n) →
          ∀ᶠ w' in 𝓝 w, κ w'.2 = Φ (seq n) w'.2 := fun w hw =>
        (continuous_snd.fst.continuousAt.eventually_lt_const hw).mono fun w' hw' =>
          (hlim n _ hw'.le).2 _
      exact ⟨_, (seq n).2.2.2.2.1.embedding, hev' z hn.1, hev' z' hn.2⟩
    · exact (seq (ν t)).2.2.2.2.1.contDiff.contDiffAt.congr_of_eventuallyEq (hev t)
    · exact ((seq (ν t)).2.2.2.2.1.deriv_pos t).trans_eq (hev t).deriv_eq.symm
    · obtain ⟨n, t, ht, hy'⟩ := hex (f y) hy
      obtain ⟨⟨t', x⟩, rfl⟩ := (seq n).2.2.2.2.1.subset_range (hy' ▸ ((seq n).2.2.2.1 t).2 :
        f y ∈ Ioo a (seq n).1)
      rw [(seq n).2.2.2.2.1.level] at hy'
      obtain rfl := (seq n).2.2.2.1.injective (Subtype.ext hy')
      exact ⟨(t, x), (hlim n t ht.le).2 x⟩
    · exact (seq (ν t)).2.2.2.2.1.level t x
  exact hκ.isTrivialOver

/-- The reflection of the line, on the product of a singular manifold with the line. -/
theorem isOpenEmbeddingFamily_neg [ParacompactSpace (ℝ × X₀.carrier)] :
    IsOpenEmbeddingFamily (X := lineProduct X₀) (Y := lineProduct X₀) (Fin 0 → ℝ)
      fun z => (-z.2.1, z.2.2) := by
  have hs : IsConicallySmoothFamilyOn (X := lineProduct X₀) (Y := lineProduct X₀) (Fin 0 → ℝ) univ
      fun z => (-z.2.1, z.2.2) :=
    (IsOpenCylinderEmbedding.isConicallySmoothFamilyOn_reparam (X := X₀) (Y := lineProduct X₀)
      (φ := id) ⟨IsOpenEmbedding.id, fun _ hη => mem_charts_lineProduct hη, fun _ _ => Iff.rfl⟩
      (S := univ) (θ := fun w => -w.2) isOpen_univ contDiff_snd.neg.contDiffOn
      fun _ _ _ _ => rfl).mono fun z _ => ⟨z, trivial, rfl⟩
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.id.prodMap
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _)).isOpenEmbedding,
    fun _ _ _ => Iff.rfl, hs, fun k hk =>
      (hs.mono (subset_univ _)).congr ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (hk z).trans (Prod.ext (neg_neg _).symm rfl)

/-- The function with the opposite sign is a trivial bundle over the opposite interval. -/
theorem IsTrivialOver.neg {f : X.carrier → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : IsTrivialOver f a b) : IsTrivialOver (fun y => -f y) (-b) (-a) := by
  obtain ⟨X₀, _, φ, ψ, hφ⟩ := h.exists_isProductOver hf
  let χ : ℝ ≃o Ioo (-b) (-a) := StrictMono.orderIsoOfSurjective
    (fun t => ⟨-(ψ (-t) : ℝ), neg_lt_neg (ψ (-t)).2.2, neg_lt_neg (ψ (-t)).2.1⟩)
    (fun s t hst => Subtype.coe_lt_coe.1
      (neg_lt_neg (Subtype.coe_lt_coe.2 (ψ.strictMono (neg_lt_neg hst))))) fun y =>
      ⟨-ψ.symm ⟨-y, lt_neg.1 y.2.2, neg_lt.1 y.2.1⟩, Subtype.ext (by simp)⟩
  refine IsProductOver.isTrivialOver (φ := fun z => φ (-z.1, z.2)) (ψ := χ)
    ⟨hφ.embedding.comp isOpenEmbeddingFamily_neg, (hφ.contDiff.comp contDiff_neg).neg, fun t => ?_,
      fun y hy => ?_, fun t x => congrArg _ (hφ.level _ x)⟩
  · have h := HasDerivAt.fun_neg (HasDerivAt.comp t
      (hφ.contDiff.differentiable (by simp) (-t)).hasDerivAt (hasDerivAt_neg t))
    show 0 < deriv (fun t => -(ψ (-t) : ℝ)) t
    rw [show deriv (fun t => -(ψ (-t) : ℝ)) t = _ from h.deriv]
    simpa using hφ.deriv_pos (-t)
  · obtain ⟨z, hz⟩ := hφ.subset_range (show f y ∈ Ioo a b from
      ⟨neg_lt_neg_iff.1 hy.2, neg_lt_neg_iff.1 hy.1⟩)
    exact ⟨(-z.1, z.2), (congrArg (fun t => φ (t, z.2)) (neg_neg z.1)).trans hz⟩

/-- The function `f` on the singular manifold `X` *is a bundle over* `(a, b)`: around every number
of the interval lies an open interval in it over which the function is a trivial bundle. -/
def IsBundleOver (f : X.carrier → ℝ) (a b : ℝ) : Prop :=
  ∀ s ∈ Ioo a b, ∃ c d, s ∈ Ioo c d ∧ Ioo c d ⊆ Ioo a b ∧ IsTrivialOver f c d

/-- The function with the opposite sign is a bundle over the opposite interval. -/
theorem IsBundleOver.neg {f : X.carrier → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : IsBundleOver f a b) : IsBundleOver (fun y => -f y) (-b) (-a) := fun s hs => by
  obtain ⟨c, d, hsc, hcd, ht⟩ := h (-s) ⟨lt_neg.1 hs.2, neg_lt.1 hs.1⟩
  exact ⟨-d, -c, ⟨neg_lt.1 hsc.2, lt_neg.1 hsc.1⟩, fun t ht' => by
    have := hcd (show -t ∈ Ioo c d from ⟨lt_neg.1 ht'.2, neg_lt.1 ht'.1⟩)
    exact ⟨neg_lt.1 this.2, lt_neg.1 this.1⟩, ht.neg hf⟩

/-- A trivial bundle over a part `(a, c)` of the interval is one over all that lies to the right
of `a`. -/
theorem IsBundleOver.extend_right {f : X.carrier → ℝ} (hf : Continuous f) {A B a c : ℝ}
    (h : IsBundleOver f A B) (ha : A ≤ a) (hc : c ≤ B) (hac : IsTrivialOver f a c) :
    IsTrivialOver f a B := by
  obtain ⟨X₀, _, φ, ψ, hφ⟩ := hac.exists_isProductOver hf
  refine hφ.isTrivialOver_of_locally hf hc fun s hs => ?_
  obtain ⟨b, d, hsb, hbd, ht⟩ := h s ⟨ha.trans_lt hs.1, hs.2⟩
  exact ⟨b, d, hsb, ((Ioo_subset_Ioo_iff (hsb.1.trans hsb.2)).1 hbd).2, ht⟩

/-- Every bundle of singular manifolds over an interval is trivial. -/
theorem IsBundleOver.isTrivialOver {f : X.carrier → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : IsBundleOver f a b) : IsTrivialOver f a b := by
  obtain ⟨s, hs⟩ := exists_between hab
  obtain ⟨c, d, hsc, hcd, ht⟩ := h s hs
  obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff (hsc.1.trans hsc.2)).1 hcd
  have h₁ := (h.neg hf).extend_right hf.neg le_rfl (neg_le_neg hac)
    ((h.extend_right hf hac hdb ht).neg hf)
  simpa using h₁.neg hf.neg

/-- So a collar-gluing is the same as a continuous function with values in `[-1, 1]` that is a
bundle over the open interval. -/
theorem isTrivialOverInterval_iff_isBundleOver {ι : Type} [Unique ι]
    (X : ι → ConicallySmoothStratifiedSpace) (f : C(Σ i, (X i).carrier, ℝ)) :
    IsTrivialOverInterval X f ↔ (∀ p, f p ∈ Icc (-1 : ℝ) 1) ∧
      IsBundleOver (fun x : (X default).carrier => f ⟨default, x⟩) (-1) 1 := by
  have hf : Continuous fun x : (X default).carrier => f ⟨default, x⟩ :=
    f.continuous.comp continuous_sigmaMk
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨j, X₀, φ, ψ, hφ, hψ, hd, hr, hl⟩ s hs
    obtain rfl := Unique.eq_default j
    refine ⟨-1, 1, hs, subset_rfl, X₀, φ, ψ, hφ, hψ, hd, ?_, hl⟩
    ext x
    exact Iff.trans ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk default) hz⟩,
      fun ⟨z, hz⟩ => ⟨z, sigma_mk_injective (β := fun i => (X i).carrier) hz⟩⟩
        (Set.ext_iff.1 hr ⟨default, x⟩)
  · obtain ⟨X₀, φ, ψ, hφ, hψ, hd, hr, hl⟩ := h.isTrivialOver hf (by norm_num)
    refine ⟨default, X₀, φ, ψ, hφ, hψ, hd, ?_, hl⟩
    ext ⟨i, x⟩
    obtain rfl := Unique.eq_default i
    exact Iff.trans ⟨fun ⟨z, hz⟩ => ⟨z, sigma_mk_injective (β := fun i => (X i).carrier) hz⟩,
      fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk default) hz⟩⟩ (Set.ext_iff.1 hr x)

end Checks.IntervalBundle
