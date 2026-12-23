/-
Chern–Simons lines of opposite orientations and of disjoint unions.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.SumCycles
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Sections of lines of opposite orientations and of disjoint unions

The phases of chains are multiplicative, so the conjugate of a section of the line, read at the
negated cycles, is a section for the opposite orientation, and products of sections of two lines
are sections of the line of the disjoint union.

## Main results

* `ChernSimons.UniversalData.cochainPhase_add`, `ChernSimons.UniversalData.cochainPhase_neg`
* `ChernSimons.UniversalData.exists_line_conj`
* `ChernSimons.UniversalData.exists_line_mul`, `ChernSimons.UniversalData.exists_line_mul₃`
-/

open Bundle MulOpposite Manifold ComplexConjugate
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The phase of a sum of chains is the product of the phases. -/
theorem cochainPhase_add (C C' : SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    D.cochainPhase (C + C') = D.cochainPhase C * D.cochainPhase C' := by
  simp only [cochainPhase, map_add, AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The phase of the negative of a chain is the conjugate phase. -/
theorem cochainPhase_neg (C : SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    D.cochainPhase (-C) = conj (D.cochainPhase C) := by
  simp only [cochainPhase, map_neg, AddCircle.coe_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj]

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The phase of a cylinder over a sum of cycles is the product of the phases. -/
theorem cylinderPhase_add {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k)
    (y y' : SmoothSimplex IY Y 2 →₀ ℤ) :
    D.cylinderPhase hk (y + y') = D.cylinderPhase hk y * D.cylinderPhase hk y' := by
  simp only [cylinderPhase, productPhase, map_add, cochainPhase_add]

/-- The phase of a cylinder over the negative of a cycle is the conjugate phase. -/
theorem cylinderPhase_neg {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k)
    (y : SmoothSimplex IY Y 2 →₀ ℤ) :
    D.cylinderPhase hk (-y) = conj (D.cylinderPhase hk y) := by
  simp only [cylinderPhase, productPhase, map_neg, cochainPhase_neg]

/-- The phase of a cylinder over the image of a cycle is that of the composite cylinder. -/
theorem cylinderPhase_pushChain {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY Y']
    {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) {φ : Y' → Y}
    (hφ : ContMDiff IY IY ∞ φ) (y : SmoothSimplex IY Y' 2 →₀ ℤ) :
    D.cylinderPhase hk (pushChain hφ 2 y) =
      D.cylinderPhase (hk.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMap hφ)) y := by
  simp only [cylinderPhase, productPhase, pushChain_crossOne_pushChain hk hφ]

variable [IsManifold IY ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {o : Orientation IY Y} {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- The conjugate of a section of the line, read at the negated cycles, is a section of the line
of the opposite orientation. -/
theorem exists_line_conj (s : D.line o A) :
    ∃ t : D.line (-o) A, ∀ F (y : SmoothFundamentalCycle o 2)
      (y' : SmoothFundamentalCycle (-o) 2), y'.chain = -y.chain → t.1 F y' = conj (s.1 F y) := by
  have h : ∀ y' : SmoothFundamentalCycle (-o) 2,
      ∃ y : SmoothFundamentalCycle o 2, y'.chain = -y.chain := fun y' =>
    ⟨⟨-y'.chain, by
      have h := y'.isFundamentalCycle.neg_orientation
      rwa [Orientation.neg_neg, ← map_neg] at h⟩, (neg_neg _).symm⟩
  choose l hl using h
  have hl' : ∀ (y' : SmoothFundamentalCycle (-o) 2) (y : SmoothFundamentalCycle o 2),
      y'.chain = -y.chain → l y' = y := fun y' y hy =>
    SmoothFundamentalCycle.chain_injective (neg_injective ((hl y').symm.trans hy))
  refine ⟨⟨fun F y' => conj (s.1 F (l y')), fun y' F₀ F₁ K hK h0 h1 k hk hkK => ?_,
    fun F y y' w hw f hf hfF => ?_⟩, fun F y y' hy => ?_⟩
  · show conj (s.1 F₁ (l y')) = D.cylinderPhase hk y'.chain * conj (s.1 F₀ (l y'))
    rw [show s.1 F₁ (l y') = D.cylinderPhase hk (l y').chain * s.1 F₀ (l y') from
      s.2.1 (l y') F₀ F₁ K hK h0 h1 k hk hkK, map_mul, hl y', cylinderPhase_neg]
  · show conj (s.1 F (l y')) = _ * conj (s.1 F (l y))
    have hw' : chainBoundary 2 (-w) = (l y').chain - (l y).chain := by
      rw [map_neg, hw, hl y', hl y]
      abel
    rw [s.2.2 F (l y) (l y') (-w) hw' f hf hfF, map_mul, map_neg, cochainPhase_neg,
      Complex.conj_conj]
  · show conj (s.1 F (l y')) = conj (s.1 F y)
    rw [hl' y' y hy]

/-- The conjugate of a section of the line of either orientation, read at the negated cycles, is a
section of the line of the other. -/
theorem exists_line_conj_of_eq {o' : Orientation IY Y} (ho : o' = -o)
    (s : D.line o A) :
    ∃ t : D.line o' A, ∀ F (y : SmoothFundamentalCycle o 2)
      (y' : SmoothFundamentalCycle o' 2), y'.chain = -y.chain → t.1 F y' = conj (s.1 F y) := by
  subst ho
  exact D.exists_line_conj s

section Parts

variable {Y₁ : Type} [TopologicalSpace Y₁] [ChartedSpace HY Y₁] [IsManifold IY ∞ Y₁]
  {o₁ : Orientation IY Y₁}
  {EQ₁ : Type} [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] {HQ₁ : Type} [TopologicalSpace HQ₁]
  {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} {Q₁ : PrincipalBundle.{0} G Y₁} [ChartedSpace HQ₁ Q₁.E]
  {A₁ : ∀ q : Q₁.E, TangentSpace IQ₁ q →L[ℝ] GroupLieAlgebra I G}
  {ψ₁ : Q₁.E → Q.E} {i₁ : Y₁ → Y}

omit [IsManifold IY ∞ Y] in
/-- The change of a section of a part along a path of classifying maps of the whole is the phase
of the cylinder over the image of the cycle. -/
theorem line_apply_path_comp (hi : ContMDiff IY IY ∞ i₁)
    (hψ : ψ₁ ∈ PrincipalBundle.connectionMaps A A₁) (hp : ∀ q, Q.proj (ψ₁ q) = i₁ (Q₁.proj q))
    (s : D.line o₁ A₁) {F₀ F₁ : PrincipalBundle.connectionMaps D.connection A}
    {K : ℝ × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K)
    (h0 : ∀ q, K (0, q) = F₀.1 q) (h1 : ∀ q, K (1, q) = F₁.1 q) {k : ℝ × Y → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    (y : SmoothFundamentalCycle o₁ 2) :
    s.1 ⟨F₁.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F₁.2 hψ⟩ y =
      D.cylinderPhase hk (pushChain hi 2 y.chain) *
        s.1 ⟨F₀.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩ y := by
  rw [cylinderPhase_pushChain]
  exact s.2.1 y ⟨F₀.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩
    ⟨F₁.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F₁.2 hψ⟩ _
    (PrincipalBundle.PullsBackToProd.comp_bundleMap hK hψ.1 hψ.2.1 hψ.2.2)
    (fun q => h0 (ψ₁ q)) (fun q => h1 (ψ₁ q)) _ _
    fun t q => (congrArg (fun m => k (t, m)) (hp q)).symm.trans (hkK t (ψ₁ q))

omit [IsManifold IY ∞ Y] in
/-- The change of a section of a part along a change of its cycle is the phase of the image of
the chain between the cycles. -/
theorem line_apply_cycle_comp (hi : ContMDiff IY IY ∞ i₁)
    (hψ : ψ₁ ∈ PrincipalBundle.connectionMaps A A₁) (hp : ∀ q, Q.proj (ψ₁ q) = i₁ (Q₁.proj q))
    (s : D.line o₁ A₁) (F : PrincipalBundle.connectionMaps D.connection A) {f : Y → D.B}
    (hf : ContMDiff IY D.IB ∞ f) (hfF : ∀ q, f (Q.proj q) = D.bundle.proj (F.1 q))
    {y y' : SmoothFundamentalCycle o₁ 2} {w : SmoothSimplex IY Y₁ 3 →₀ ℤ}
    (hw : chainBoundary 2 w = y'.chain - y.chain) :
    s.1 ⟨F.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩ y' =
      D.cochainPhase (pushChain hf 3 (pushChain hi 3 w)) *
        s.1 ⟨F.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩ y := by
  rw [pushChain_pushChain]
  exact s.2.2 _ y y' w hw _ (hf.comp hi) fun q => by
    rw [Function.comp_apply, ← hp, hfF]
    rfl

variable {Y₂ : Type} [TopologicalSpace Y₂] [ChartedSpace HY Y₂] [IsManifold IY ∞ Y₂]
  {o₂ : Orientation IY Y₂}
  {EQ₂ : Type} [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] {HQ₂ : Type} [TopologicalSpace HQ₂]
  {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂} {Q₂ : PrincipalBundle.{0} G Y₂} [ChartedSpace HQ₂ Q₂.E]
  {A₂ : ∀ q : Q₂.E, TangentSpace IQ₂ q →L[ℝ] GroupLieAlgebra I G}
  {ψ₂ : Q₂.E → Q.E} {i₂ : Y₂ → Y}

/-- The product of sections of the lines of two parts is a section of the line of the surface. -/
theorem exists_line_mul {Φ : (Y₁ ⊕ Y₂) ≃ₘ⟮IY, IY⟯ Y} (hΦ : ⇑Φ = Sum.elim i₁ i₂)
    (hΦo : (o₁.sum o₂).Preserves o Φ) (hi₁ : ContMDiff IY IY ∞ i₁) (hi₂ : ContMDiff IY IY ∞ i₂)
    (hψ₁ : ψ₁ ∈ PrincipalBundle.connectionMaps A A₁)
    (hψ₂ : ψ₂ ∈ PrincipalBundle.connectionMaps A A₂)
    (hp₁ : ∀ q, Q.proj (ψ₁ q) = i₁ (Q₁.proj q)) (hp₂ : ∀ q, Q.proj (ψ₂ q) = i₂ (Q₂.proj q))
    (s₁ : D.line o₁ A₁) (s₂ : D.line o₂ A₂) :
    ∃ t : D.line o A, ∀ (F : PrincipalBundle.connectionMaps D.connection A)
      (F₁ : PrincipalBundle.connectionMaps D.connection A₁)
      (F₂ : PrincipalBundle.connectionMaps D.connection A₂)
      (y : SmoothFundamentalCycle o 2)
      (y₁ : SmoothFundamentalCycle o₁ 2) (y₂ : SmoothFundamentalCycle o₂ 2),
      F₁.1 = F.1 ∘ ψ₁ → F₂.1 = F.1 ∘ ψ₂ →
      y.chain = pushChain hi₁ 2 y₁.chain + pushChain hi₂ 2 y₂.chain →
      t.1 F y = s₁.1 F₁ y₁ * s₂.1 F₂ y₂ := by
  choose l₁ l₂ hl using fun y : SmoothFundamentalCycle o 2 => y.exists_split hΦ hi₁ hi₂ hΦo
  let c₁ := fun F : PrincipalBundle.connectionMaps D.connection A =>
    (⟨F.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hψ₁⟩ :
      PrincipalBundle.connectionMaps D.connection A₁)
  let c₂ := fun F : PrincipalBundle.connectionMaps D.connection A =>
    (⟨F.1 ∘ ψ₂, PrincipalBundle.comp_mem_connectionMaps F.2 hψ₂⟩ :
      PrincipalBundle.connectionMaps D.connection A₂)
  refine ⟨⟨fun F y => s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y),
    fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw f hf hfF => ?_⟩,
    fun F F₁ F₂ y y₁ y₂ hF₁ hF₂ hy => ?_⟩
  · show s₁.1 (c₁ F₁) (l₁ y) * s₂.1 (c₂ F₁) (l₂ y) =
      D.cylinderPhase hk y.chain * (s₁.1 (c₁ F₀) (l₁ y) * s₂.1 (c₂ F₀) (l₂ y))
    rw [D.line_apply_path_comp hi₁ hψ₁ hp₁ s₁ hK h0 h1 hk hkK,
      D.line_apply_path_comp hi₂ hψ₂ hp₂ s₂ hK h0 h1 hk hkK, hl y, cylinderPhase_add]
    ring
  · obtain ⟨w₁, w₂, rfl⟩ := exists_split_pushChain hΦ hi₁ hi₂ 3 w
    rw [map_add, chainBoundary_pushChain, chainBoundary_pushChain, hl y, hl y',
      add_sub_add_comm, ← map_sub, ← map_sub, split_pushChain_inj hΦ hi₁ hi₂] at hw
    show s₁.1 (c₁ F) (l₁ y') * s₂.1 (c₂ F) (l₂ y') =
      _ * (s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y))
    rw [D.line_apply_cycle_comp hi₁ hψ₁ hp₁ s₁ F hf hfF hw.1,
      D.line_apply_cycle_comp hi₂ hψ₂ hp₂ s₂ F hf hfF hw.2, map_add, cochainPhase_add]
    ring
  · obtain ⟨e₁, e₂⟩ := (split_pushChain_inj hΦ hi₁ hi₂ 2).1 ((hl y).symm.trans hy)
    show s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y) = _
    rw [SmoothFundamentalCycle.chain_injective e₁, SmoothFundamentalCycle.chain_injective e₂,
      show c₁ F = F₁ from Subtype.ext hF₁.symm, show c₂ F = F₂ from Subtype.ext hF₂.symm]

variable {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace HY Y₀] [IsManifold IY ∞ Y₀]
  {o₀ : Orientation IY Y₀}
  {EQ₀ : Type} [NormedAddCommGroup EQ₀] [NormedSpace ℝ EQ₀] {HQ₀ : Type} [TopologicalSpace HQ₀]
  {IQ₀ : ModelWithCorners ℝ EQ₀ HQ₀} {Q₀ : PrincipalBundle.{0} G Y₀} [ChartedSpace HQ₀ Q₀.E]
  {A₀ : ∀ q : Q₀.E, TangentSpace IQ₀ q →L[ℝ] GroupLieAlgebra I G}
  {ψ₀ : Q₀.E → Q.E} {i₀ : Y₀ → Y}

/-- The product of sections of the lines of three parts is a section of the line of the surface. -/
theorem exists_line_mul₃ {Φ : (Y₀ ⊕ (Y₁ ⊕ Y₂)) ≃ₘ⟮IY, IY⟯ Y}
    (hΦ : ⇑Φ = Sum.elim i₀ (Sum.elim i₁ i₂))
    (hΦo : (o₀.sum (o₁.sum o₂)).Preserves o Φ) (hi₀ : ContMDiff IY IY ∞ i₀)
    (hi₁ : ContMDiff IY IY ∞ i₁) (hi₂ : ContMDiff IY IY ∞ i₂)
    (hψ₀ : ψ₀ ∈ PrincipalBundle.connectionMaps A A₀)
    (hψ₁ : ψ₁ ∈ PrincipalBundle.connectionMaps A A₁)
    (hψ₂ : ψ₂ ∈ PrincipalBundle.connectionMaps A A₂)
    (hp₀ : ∀ q, Q.proj (ψ₀ q) = i₀ (Q₀.proj q))
    (hp₁ : ∀ q, Q.proj (ψ₁ q) = i₁ (Q₁.proj q)) (hp₂ : ∀ q, Q.proj (ψ₂ q) = i₂ (Q₂.proj q))
    (s₀ : D.line o₀ A₀) (s₁ : D.line o₁ A₁) (s₂ : D.line o₂ A₂) :
    ∃ t : D.line o A, ∀ (F : PrincipalBundle.connectionMaps D.connection A)
      (F₀ : PrincipalBundle.connectionMaps D.connection A₀)
      (F₁ : PrincipalBundle.connectionMaps D.connection A₁)
      (F₂ : PrincipalBundle.connectionMaps D.connection A₂)
      (y : SmoothFundamentalCycle o 2) (y₀ : SmoothFundamentalCycle o₀ 2)
      (y₁ : SmoothFundamentalCycle o₁ 2) (y₂ : SmoothFundamentalCycle o₂ 2),
      F₀.1 = F.1 ∘ ψ₀ → F₁.1 = F.1 ∘ ψ₁ → F₂.1 = F.1 ∘ ψ₂ →
      y.chain = pushChain hi₀ 2 y₀.chain + pushChain hi₁ 2 y₁.chain + pushChain hi₂ 2 y₂.chain →
      t.1 F y = s₀.1 F₀ y₀ * s₁.1 F₁ y₁ * s₂.1 F₂ y₂ := by
  choose l₀ l₁ l₂ hl using
    fun y : SmoothFundamentalCycle o 2 => y.exists_split₃ hΦ hi₀ hi₁ hi₂ hΦo
  let c₀ := fun F : PrincipalBundle.connectionMaps D.connection A =>
    (⟨F.1 ∘ ψ₀, PrincipalBundle.comp_mem_connectionMaps F.2 hψ₀⟩ :
      PrincipalBundle.connectionMaps D.connection A₀)
  let c₁ := fun F : PrincipalBundle.connectionMaps D.connection A =>
    (⟨F.1 ∘ ψ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hψ₁⟩ :
      PrincipalBundle.connectionMaps D.connection A₁)
  let c₂ := fun F : PrincipalBundle.connectionMaps D.connection A =>
    (⟨F.1 ∘ ψ₂, PrincipalBundle.comp_mem_connectionMaps F.2 hψ₂⟩ :
      PrincipalBundle.connectionMaps D.connection A₂)
  refine ⟨⟨fun F y => s₀.1 (c₀ F) (l₀ y) * s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y),
    fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw f hf hfF => ?_⟩,
    fun F F₀ F₁ F₂ y y₀ y₁ y₂ hF₀ hF₁ hF₂ hy => ?_⟩
  · show s₀.1 (c₀ F₁) (l₀ y) * s₁.1 (c₁ F₁) (l₁ y) * s₂.1 (c₂ F₁) (l₂ y) =
      D.cylinderPhase hk y.chain *
        (s₀.1 (c₀ F₀) (l₀ y) * s₁.1 (c₁ F₀) (l₁ y) * s₂.1 (c₂ F₀) (l₂ y))
    rw [D.line_apply_path_comp hi₀ hψ₀ hp₀ s₀ hK h0 h1 hk hkK,
      D.line_apply_path_comp hi₁ hψ₁ hp₁ s₁ hK h0 h1 hk hkK,
      D.line_apply_path_comp hi₂ hψ₂ hp₂ s₂ hK h0 h1 hk hkK, hl y, cylinderPhase_add,
      cylinderPhase_add]
    ring
  · obtain ⟨w₀, w₁, w₂, rfl⟩ := exists_split₃_pushChain hΦ hi₀ hi₁ hi₂ 3 w
    rw [map_add, map_add, chainBoundary_pushChain, chainBoundary_pushChain,
      chainBoundary_pushChain, hl y, hl y', add_sub_add_comm, add_sub_add_comm, ← map_sub,
      ← map_sub, ← map_sub] at hw
    obtain ⟨e₀, e₁, e₂⟩ := split₃_pushChain_inj hΦ hi₀ hi₁ hi₂ 2 hw
    show s₀.1 (c₀ F) (l₀ y') * s₁.1 (c₁ F) (l₁ y') * s₂.1 (c₂ F) (l₂ y') =
      _ * (s₀.1 (c₀ F) (l₀ y) * s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y))
    rw [D.line_apply_cycle_comp hi₀ hψ₀ hp₀ s₀ F hf hfF e₀,
      D.line_apply_cycle_comp hi₁ hψ₁ hp₁ s₁ F hf hfF e₁,
      D.line_apply_cycle_comp hi₂ hψ₂ hp₂ s₂ F hf hfF e₂, map_add, map_add, cochainPhase_add,
      cochainPhase_add]
    ring
  · obtain ⟨e₀, e₁, e₂⟩ := split₃_pushChain_inj hΦ hi₀ hi₁ hi₂ 2 ((hl y).symm.trans hy)
    show s₀.1 (c₀ F) (l₀ y) * s₁.1 (c₁ F) (l₁ y) * s₂.1 (c₂ F) (l₂ y) = _
    rw [SmoothFundamentalCycle.chain_injective e₀, SmoothFundamentalCycle.chain_injective e₁,
      SmoothFundamentalCycle.chain_injective e₂, show c₀ F = F₀ from Subtype.ext hF₀.symm,
      show c₁ F = F₁ from Subtype.ext hF₁.symm, show c₂ F = F₂ from Subtype.ext hF₂.symm]

end Parts

end ChernSimons.UniversalData
