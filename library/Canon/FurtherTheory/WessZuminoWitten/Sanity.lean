/-
Tests of the Wess–Zumino–Witten lines.
-/
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Geometry.Manifold.LieGroup.WessZumino
import Canon.Lemmas.FurtherTheory.ChernSimons.LatitudeLines
import Canon.Lemmas.FurtherTheory.ChernSimons.TrivialisationChange
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoFamily
import Canon.Lemmas.Geometry.Manifold.ChainLocallyConstant
import Canon.Lemmas.Manifold.SmoothFundamentalCyclePush
import Canon.Lemmas.FurtherNotions.WessZuminoProducts
import Canon.Manifold.Models.ClosedBallBoundary

/-!
# Tests of the Wess–Zumino–Witten lines

* `finrank_line`, `exists_trivialisation`: the space `K_γ` is a line, trivialised by an extension,
  and by `line_eq_bot` it is zero when the periods of the lagrangian are not integers.
* `exists_smooth_transition`: the lines of a smooth family of loops form a smooth line bundle.
* `existsUnique_isometry`, `isProduct_pullbackLine`: the lines of two surfaces with the same
  boundary circles are isometric in one natural way, which respects the products, so the choice of
  the surface is harmless.
* `star_mem_line`, `mem_line_of_diffeomorph`, `exists_line_sum`: orientation, functoriality and
  additivity.
* `existsUnique_isProduct`, `isProduct_assoc`, `isProduct_const_iff`: the multiplication (A.2) with
  the properties (A.3) and (A.4).
* `exists_centralExtension`: the elements of norm one form the central extension (A.5) of the loop
  group.
* `existsUnique_isCocycle`, `isProduct_isCocycle`, `isProduct_isCocycle_zero`: the cocycle, its
  identity (4.2) and the formula (A.10).
* `isCocycle_apply_const`: on a closed surface the cocycle is that of (2.15), with the Wess–Zumino
  term.
* `finrank_line_disc`, `exists_latitude`, `exists_isCocycle_latitude`, `line_half_eq_bot`: examples
  in the group `SU(2)`.
-/

namespace FurtherTheory.WessZuminoWittenSanity

noncomputable section

open Bundle MulOpposite Manifold ChernSimons LieGroup FurtherNotions FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

/-- The phase is `exp (2πi x)`. -/
theorem phase_eq_exp (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
  rw [phase, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

/-- The phase of zero. -/
theorem phase_zero : phase 0 = 1 := by
  rw [phase, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one]

/-- The phase of a sum. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

/-- The phase of the negative. -/
theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  rw [phase, AddCircle.coe_neg, AddCircle.toCircle_neg, phase]
  exact Circle.coe_inv_eq_conj _

/-- The phase is one exactly for the integers. -/
theorem phase_eq_one_iff {x : ℝ} : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase, Circle.coe_eq_one, ← AddCircle.toCircle_zero (T := 1),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : LieGroup.InvariantQuadraticForm I G)

/-- The form of the lagrangian is the Wess–Zumino three-form of `-8π² ⟨ , ⟩`. -/
theorem form_eq_wessZuminoThreeForm :
    form P = (-(8 * Real.pi ^ 2) • P).wessZuminoThreeForm := by
  funext g
  ext v
  have h : ∀ x y : E, (-(8 * Real.pi ^ 2) • P).trCLM x y = -(8 * Real.pi ^ 2) * P.trCLM x y :=
    fun _ _ => rfl
  show -(8 * Real.pi ^ 2) * ((48 * Real.pi ^ 2)⁻¹ * wedgeOne I P.trCLM (leftMaurerCartan I)
      (wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g v) =
    (48 * Real.pi ^ 2)⁻¹ * wedgeOne I (-(8 * Real.pi ^ 2) • P).trCLM (leftMaurerCartan I)
      (wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g v
  rw [wedgeOne_apply, wedgeOne_apply, mul_left_comm]
  simp only [h, Finset.mul_sum, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] (W : BorderedField I G)
  {γ γ₁ γ₂ : W.circles.carrier → G}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- A map of the boundary to a simply connected group extends to the surface. -/
theorem nonempty_extension (hγ : ContMDiff (𝓡 1) I ∞ γ) :
    Nonempty (Extension I W.IY W.incl γ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let r' : BorderedField.BoundarySection W :=
    ⟨W.boundarySection, W.contMDiff_boundarySection, W.proj_boundarySection⟩
  let r : BorderedField.BoundarySection W := ⟨fun x => op (γ x) • W.boundarySection x,
    W.isSmooth.contMDiff_smul.comp (W.contMDiff_boundarySection.prodMk hγ),
    fun x => (W.bundle.proj_smul _ _).trans (W.proj_boundarySection x)⟩
  obtain ⟨g, hg, hgγ⟩ := UniversalData.exists_extension_quotient (r := r) (r' := r') fun _ => rfl
  exact ⟨⟨g, hg, hgγ⟩⟩

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- **Not a line**: if a period of the form is not an integer, the space is zero. -/
theorem line_eq_bot (h : ¬ HasIntegralPeriods I (form P)) :
    line P W.orientation W.incl γ = ⊥ := by
  obtain ⟨i⟩ := W.nonempty_index
  simp only [HasIntegralPeriods, not_forall] at h
  obtain ⟨z, hz, hn⟩ := h
  refine (Submodule.eq_bot_iff _).2 fun κ hκ => lp.ext (funext fun Γ => ?_)
  have h1 := hκ Γ Γ i.surface z (by rw [hz, sub_self])
  by_contra h0
  exact hn (phase_eq_one_iff.1 (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)))

variable {P W} [Fact (HasIntegralPeriods I (form P))]

/-- An extension trivialises the line, as a line with a norm. -/
theorem exists_trivialisation (Γ : Extension I W.IY W.incl γ) :
    ∃ e : ↥(line P W.orientation W.incl γ) ≃ₗᵢ[ℂ] ℂ, ∀ κ, e κ = κ.1 Γ := by
  let f : ↥(line P W.orientation W.incl γ) →ₗ[ℂ] ℂ :=
    { toFun := fun κ => κ.1 Γ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one P Γ
  have hf : Function.Bijective f := ⟨fun κ κ' h => line_ext Γ h, fun z => ⟨z • κ, by
    show z * κ.1 Γ = z
    rw [hκ, mul_one]⟩⟩
  exact ⟨⟨LinearEquiv.ofBijective f hf, fun κ => norm_line_apply κ Γ⟩, fun _ => rfl⟩

/-- So the line has dimension one. -/
theorem finrank_line (hγ : ContMDiff (𝓡 1) I ∞ γ) :
    Module.finrank ℂ ↥(line P W.orientation W.incl γ) = 1 := by
  obtain ⟨Γ⟩ := nonempty_extension W hγ
  obtain ⟨e, -⟩ := exists_trivialisation (P := P) Γ
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

omit [Fact (HasIntegralPeriods I (form P))] in
/-- **Smoothness**: smooth families of extensions trivialise the lines of a smooth family of loops,
and two of these trivialisations differ by a smooth function. -/
theorem exists_smooth_transition {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → W.circles.carrier → G}
    (Γ Γ' : ∀ v, Extension I W.IY W.incl (γ v))
    (hΓ : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => (Γ z.1).1 z.2)
    (hΓ' : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => (Γ' z.1).1 z.2) :
    ∃ t : V → ℝ, ContDiff ℝ ∞ t ∧ ∀ v (κ : line P W.orientation W.incl (γ v)),
      κ.1 (Γ' v) = phase (t v) * κ.1 (Γ v) :=
  have ⟨t, ht, h⟩ := exists_contDiff_phase P hΓ hΓ' fun v =>
    congrFun ((Γ v).2.2.trans (Γ' v).2.2.symm)
  ⟨t, ht, fun v κ => h v _ κ _ _ rfl rfl⟩

/-- Two lines with extensions are isometric by any number of modulus one. -/
theorem exists_isometry_apply {W' : BorderedField I G} {γ' : W'.circles.carrier → G}
    (Γ : Extension I W.IY W.incl γ) (Γ' : Extension I W'.IY W'.incl γ') (u : Circle) :
    ∃ e : ↥(line P W.orientation W.incl γ) ≃ₗᵢ[ℂ] ↥(line P W'.orientation W'.incl γ'),
      ∀ κ, (e κ).1 Γ' = u * κ.1 Γ := by
  obtain ⟨e₁, h₁⟩ := exists_trivialisation (P := P) Γ
  obtain ⟨e₂, h₂⟩ := exists_trivialisation (P := P) Γ'
  let m : ℂ ≃ₗᵢ[ℂ] ℂ := ⟨LinearEquiv.smulOfNeZero ℂ ℂ u (Circle.coe_ne_zero u), fun z => by
    show ‖(u : ℂ) * z‖ = ‖z‖
    rw [norm_mul, Circle.norm_coe, one_mul]⟩
  refine ⟨e₁.trans (m.trans e₂.symm), fun κ => ?_⟩
  rw [← h₂, ← h₁]
  exact e₂.apply_symm_apply _

/-- The orientation-preserving diffeomorphisms of the circles that bound two surfaces. -/
abbrev CirclesDiffeo (W' W : BorderedField I G) : Type :=
  {f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier //
    W'.circles.orientation.Preserves W.circles.orientation f}

/-- The isometry `e` compares the values at two extensions by the action of the closed surface that
they form together: `c` is any chain that fills it, `i` and `i'` are fundamental cycles of the two
surfaces that agree on the circles by `f`. -/
def IsPullback {W' : BorderedField I G} (f : CirclesDiffeo W' W)
    (e : ↥(line P W.orientation W.incl γ) ≃ₗᵢ[ℂ] ↥(line P W'.orientation W'.incl (γ ∘ f.1))) :
    Prop :=
  ∀ (i : W.Index) (i' : W'.Index) (Γ : Extension I W.IY W.incl γ)
    (Γ' : Extension I W'.IY W'.incl (γ ∘ f.1)) (c : SmoothSimplex I G 3 →₀ ℤ),
    i.boundary.chain = pushChain f.1.contMDiff 1 i'.boundary.chain →
    chainBoundary 2 c =
      pushChain Γ.2.1 2 i.surface.chain - pushChain Γ'.2.1 2 i'.surface.chain →
    ∀ κ, (e κ).1 Γ' = phase (chainIntegral I (form P) c) * κ.1 Γ

/-- **Any surface will do**: the lines of a loop for two surfaces bounded by the same circles are
isometric, by the action of the closed surface that two extensions form together. More generally,
an orientation-preserving diffeomorphism `f` of the circles gives `f^* : K_γ → K_(γ ∘ f)`. -/
theorem existsUnique_isometry {W' : BorderedField I G} (f : CirclesDiffeo W' W)
    (hγ : ContMDiff (𝓡 1) I ∞ γ) :
    ∃! e : ↥(line P W.orientation W.incl γ) ≃ₗᵢ[ℂ] ↥(line P W'.orientation W'.incl (γ ∘ f.1)),
      IsPullback f e := by
  obtain ⟨f, hf⟩ := f
  have hB := (exists_isGroupPotential P).choose_spec
  have hi := (exists_index_push f hf).choose_spec.choose_spec
  have Γ₀ := (nonempty_extension W hγ).some
  have Γ₀' := (nonempty_extension W' (hγ.comp f.contMDiff)).some
  have hc := (exists_chainBoundary_eq_sub f Γ₀.2.1 Γ₀'.2.1
    (Γ₀'.2.2.trans (congrArg (· ∘ f) Γ₀.2.2).symm) hi).choose_spec
  have he := (exists_isometry_apply (P := P) Γ₀ Γ₀' (AddCircle.toCircle
    ((exists_isGroupPotential P).choose (pushChain Γ₀'.2.1 2
      (exists_index_push f hf).choose_spec.choose.surface.chain) -
        (exists_isGroupPotential P).choose (pushChain Γ₀.2.1 2
          (exists_index_push f hf).choose.surface.chain)))).choose_spec
  exact ⟨_, fun j j' Γ Γ' c hj hc κ => apply_eq_of_apply_eq hB f hi hj (he κ) hc,
    fun e' he' => LinearIsometryEquiv.ext fun κ => line_ext Γ₀' ((he' _ _ Γ₀ Γ₀' _ hi hc κ).trans
      (apply_eq_of_apply_eq hB f hi hi (he κ) hc).symm)⟩

/-- The isometry `f^* : K_γ → K_(γ ∘ f)` of `existsUnique_isometry`. -/
def pullbackLine {W' : BorderedField I G} (f : CirclesDiffeo W' W) (hγ : ContMDiff (𝓡 1) I ∞ γ) :
    ↥(line P W.orientation W.incl γ) ≃ₗᵢ[ℂ] ↥(line P W'.orientation W'.incl (γ ∘ f.1)) :=
  (existsUnique_isometry f hγ).choose

/-- The boundary of a disjoint union lies in the images of the maps of its parts. -/
instance {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {J : ModelWithCorners ℝ EY HY} {Y Y' S S' : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace Y'] [ChartedSpace HY Y'] (i : S → Y) (i' : S' → Y')
    [h : Fact (CoversBoundary J i)] [h' : Fact (CoversBoundary J i')] :
    Fact (CoversBoundary J (Sum.map i i')) := by
  obtain ⟨hc, ht, hd, hb⟩ := h.out
  obtain ⟨hc', ht', -, hb'⟩ := h'.out
  refine ⟨inferInstance, inferInstance, hd, ?_⟩
  rw [ModelWithCorners.boundary_disjointUnion]
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · obtain ⟨x, rfl⟩ := hb hy
    exact ⟨.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := hb' hy
    exact ⟨.inr x, rfl⟩

/-- **Additivity**: elements of the lines of two surfaces give one of the line of their disjoint
union. -/
theorem exists_line_sum {Y S : Type} [TopologicalSpace Y] [ChartedSpace W.HY Y]
    [IsManifold W.IY ∞ Y] {o : Manifold.Orientation W.IY Y} {i : S → Y}
    [Fact (CoversBoundary W.IY i)]
    {γ' : S → G}
    (κ₁ : line P W.orientation W.incl γ) (κ₂ : line P o i γ') :
    ∃ κ : line P (W.orientation.sum o) (Sum.map W.incl i) (Sum.elim γ γ'), ∀ Γ Γ₁ Γ₂,
      Γ.1 = Sum.elim Γ₁.1 Γ₂.1 → κ.1 Γ = κ₁.1 Γ₁ * κ₂.1 Γ₂ := by
  let l (Γ : Extension I W.IY (Sum.map W.incl i) (Sum.elim γ γ')) : Extension I W.IY W.incl γ :=
    ⟨Γ.1 ∘ Sum.inl, Γ.2.1.comp ContMDiff.inl, funext fun x => congrFun Γ.2.2 (.inl x)⟩
  let r (Γ : Extension I W.IY (Sum.map W.incl i) (Sum.elim γ γ')) : Extension I W.IY i γ' :=
    ⟨Γ.1 ∘ Sum.inr, Γ.2.1.comp ContMDiff.inr, funext fun x => congrFun Γ.2.2 (.inr x)⟩
  refine ⟨⟨⟨fun Γ => κ₁.1 (l Γ) * κ₂.1 (r Γ), memℓp_infty ⟨‖κ₁.1‖ * ‖κ₂.1‖, ?_⟩⟩,
    fun Γ₀ Γ₁ y c hc => ?_⟩, fun Γ Γ₁ Γ₂ h => ?_⟩
  · rintro - ⟨Γ, rfl⟩
    exact (norm_mul _ _).trans_le (mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _) (norm_nonneg _) (norm_nonneg _))
  · show κ₁.1 (l Γ₁) * κ₂.1 (r Γ₁) = phase _ * (κ₁.1 (l Γ₀) * κ₂.1 (r Γ₀))
    obtain ⟨y₁, y₂, hy⟩ := y.exists_eq_sum
    have hs : ∀ Γ, pushChain Γ.2.1 2 y.chain =
        pushChain (l Γ).2.1 2 y₁.chain + pushChain (r Γ).2.1 2 y₂.chain := fun Γ => by
      rw [hy, map_add, pushChain_pushChain, pushChain_pushChain]
    have h1 : chainBoundary 1 (pushChain (l Γ₀).2.1 2 y₁.chain -
        pushChain (l Γ₁).2.1 2 y₁.chain) = 0 :=
      chainBoundary_sub_eq_zero _ _ ((l Γ₀).2.2.trans (l Γ₁).2.2.symm) y₁
    rw [hs, hs, add_sub_add_comm] at hc
    have h2 : chainBoundary 1 (pushChain (r Γ₀).2.1 2 y₂.chain -
        pushChain (r Γ₁).2.1 2 y₂.chain) = 0 := by
      have h := congrArg (chainBoundary 1) hc
      rwa [chainBoundary_chainBoundary, map_add, h1, zero_add, eq_comm] at h
    obtain ⟨c₁, hc₁⟩ := SecondHomology.exists_chainBoundary_eq_of_simplyConnected _ h1
    obtain ⟨c₂, hc₂⟩ := SecondHomology.exists_chainBoundary_eq_of_simplyConnected _ h2
    have h0 : chainBoundary 2 (c - c₁ - c₂) = 0 := by
      rw [map_sub, map_sub, hc, hc₁, hc₂, add_sub_cancel_left, sub_self]
    obtain ⟨n, hn⟩ := ‹Fact (HasIntegralPeriods I (form P))›.out (c - c₁ - c₂) h0
    have h3 : phase (chainIntegral I (form P) c) =
        phase (chainIntegral I (form P) c₁) * phase (chainIntegral I (form P) c₂) := by
      rw [← phase_add, ← mul_one (phase (_ + _)), ← phase_eq_one_iff.2 ⟨n, hn⟩, ← phase_add,
        map_sub, map_sub]
      congr 1
      ring
    rw [κ₁.2 _ _ y₁ c₁ hc₁, κ₂.2 _ _ y₂ c₂ hc₂, h3]
    ring
  · exact congrArg₂ (fun x y => κ₁.1 x * κ₂.1 y) (Subtype.ext (congrArg (· ∘ Sum.inl) h))
      (Subtype.ext (congrArg (· ∘ Sum.inr) h))

/-- A product is determined by one pair of extensions. -/
theorem isProduct_iff_apply {κ₁ : line P W.orientation W.incl γ₁}
    {κ₂ : line P W.orientation W.incl γ₂} {κ : line P W.orientation W.incl γ}
    (Γ₁ : Extension I W.IY W.incl γ₁) (Γ₂ : Extension I W.IY W.incl γ₂)
    (Γ : Extension I W.IY W.incl γ) (y : SmoothFundamentalCycle W.orientation 2)
    (hΓ : Γ.1 = Γ₁.1 * Γ₂.1) :
    IsProduct P κ₁ κ₂ κ ↔ κ.1 Γ = phase (-chainIntegral W.IY
      (gaugeForm P (pullback W.IY I Γ₁.1 (leftMaurerCartan I)) Γ₂.1) y.chain) *
        (κ₁.1 Γ₁ * κ₂.1 Γ₂) :=
  ⟨fun h => h.2 Γ₁ Γ₂ Γ y hΓ, isProduct_of_apply Γ₁ Γ₂ Γ y hΓ⟩

/-- **The multiplication (A.2)**: two elements have one product, and the norms are multiplied. -/
theorem existsUnique_isProduct (h₁ : ContMDiff (𝓡 1) I ∞ γ₁) (h₂ : ContMDiff (𝓡 1) I ∞ γ₂)
    (κ₁ : line P W.orientation W.incl γ₁) (κ₂ : line P W.orientation W.incl γ₂) :
    ∃ κ : line P W.orientation W.incl (γ₁ * γ₂), IsProduct P κ₁ κ₂ κ ∧ ‖κ‖ = ‖κ₁‖ * ‖κ₂‖ ∧
      ∀ κ', IsProduct P κ₁ κ₂ κ' → κ' = κ := by
  obtain ⟨Γ₁⟩ := nonempty_extension W h₁
  obtain ⟨Γ₂⟩ := nonempty_extension W h₂
  obtain ⟨i⟩ := W.nonempty_index
  have hΓ : (Γ₁.1 * Γ₂.1) ∘ W.incl = γ₁ * γ₂ := congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2
  let Γ : Extension I W.IY W.incl (γ₁ * γ₂) := ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1, hΓ⟩
  obtain ⟨κ₀, h0⟩ := exists_line_apply_eq_one P Γ
  set s := phase (-chainIntegral W.IY
    (gaugeForm P (pullback W.IY I Γ₁.1 (leftMaurerCartan I)) Γ₂.1) i.surface.chain) with hs
  have hκ : ((s * (κ₁.1 Γ₁ * κ₂.1 Γ₂)) • κ₀).1 Γ = s * (κ₁.1 Γ₁ * κ₂.1 Γ₂) := by
    show s * (κ₁.1 Γ₁ * κ₂.1 Γ₂) * κ₀.1 Γ = _
    rw [h0, mul_one]
  refine ⟨(s * (κ₁.1 Γ₁ * κ₂.1 Γ₂)) • κ₀, isProduct_of_apply Γ₁ Γ₂ Γ i.surface rfl hκ, ?_,
    fun κ' h' => line_ext Γ ((h'.2 Γ₁ Γ₂ Γ i.surface rfl).trans hκ.symm)⟩
  rw [← norm_line_apply _ Γ, hκ, norm_mul, norm_mul, norm_line_apply, norm_line_apply, hs, phase,
    Circle.norm_coe, one_mul]

/-- The isometries `f^*` respect the products, so these do not depend on the surface either. -/
theorem isProduct_pullbackLine {W' : BorderedField I G} (f : CirclesDiffeo W' W)
    (h₁ : ContMDiff (𝓡 1) I ∞ γ₁) (h₂ : ContMDiff (𝓡 1) I ∞ γ₂)
    {κ₁ : line P W.orientation W.incl γ₁} {κ₂ : line P W.orientation W.incl γ₂}
    {κ : line P W.orientation W.incl (γ₁ * γ₂)} (h : IsProduct P κ₁ κ₂ κ) :
    IsProduct P (pullbackLine f h₁ κ₁) (pullbackLine f h₂ κ₂) (pullbackLine f (h₁.mul h₂) κ) := by
  have hi := (exists_index_push f.1 f.2).choose_spec.choose_spec
  have he : ∀ {γ : W.circles.carrier → G} (hγ : ContMDiff (𝓡 1) I ∞ γ),
      IsPullback f (pullbackLine (P := P) f hγ) := fun hγ =>
    (existsUnique_isometry f hγ).choose_spec.1
  exact isProduct_of_apply_eq f.1 hi (nonempty_extension W h₁).some (nonempty_extension W h₂).some
    (nonempty_extension W' (h₁.comp f.1.contMDiff)).some
    (nonempty_extension W' (h₂.comp f.1.contMDiff)).some
    (fun c hc => he h₁ _ _ _ _ c hi hc κ₁) (fun c hc => he h₂ _ _ _ _ c hi hc κ₂)
    (fun _ _ c hc => he (h₁.mul h₂) _ _ _ _ c hi hc κ) h

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [Fact (HasIntegralPeriods I (form P))] in
/-- Products are bilinear. -/
theorem isProduct_bilinear {κ₁ κ₁' : line P W.orientation W.incl γ₁}
    {κ₂ κ₂' : line P W.orientation W.incl γ₂} {κ κ' : line P W.orientation W.incl γ} (z : ℂ) :
    (IsProduct P κ₁ κ₂ κ → IsProduct P κ₁' κ₂ κ' →
        IsProduct P (z • κ₁ + κ₁') κ₂ (z • κ + κ')) ∧
      (IsProduct P κ₁ κ₂ κ → IsProduct P κ₁ κ₂' κ' →
        IsProduct P κ₁ (z • κ₂ + κ₂') (z • κ + κ')) := by
  refine ⟨fun h h' => ⟨h.1, fun Γ₁ Γ₂ Γ y hΓ => ?_⟩, fun h h' => ⟨h.1, fun Γ₁ Γ₂ Γ y hΓ => ?_⟩⟩
  · show z * κ.1 Γ + κ'.1 Γ = _ * ((z * κ₁.1 Γ₁ + κ₁'.1 Γ₁) * κ₂.1 Γ₂)
    linear_combination z * h.2 Γ₁ Γ₂ Γ y hΓ + h'.2 Γ₁ Γ₂ Γ y hΓ
  · show z * κ.1 Γ + κ'.1 Γ = _ * (κ₁.1 Γ₁ * (z * κ₂.1 Γ₂ + κ₂'.1 Γ₂))
    linear_combination z * h.2 Γ₁ Γ₂ Γ y hΓ + h'.2 Γ₁ Γ₂ Γ y hΓ

/-- **Associativity (A.3)**. -/
theorem isProduct_assoc {γ₃ : W.circles.carrier → G}
    (hγ : ∀ γ ∈ [γ₁, γ₂, γ₃], ContMDiff (𝓡 1) I ∞ γ)
    {κ₁ : line P W.orientation W.incl γ₁}
    {κ₂ : line P W.orientation W.incl γ₂} {κ₃ : line P W.orientation W.incl γ₃}
    {κ₁₂ : line P W.orientation W.incl (γ₁ * γ₂)} {κ₂₃ : line P W.orientation W.incl (γ₂ * γ₃)}
    {κ : line P W.orientation W.incl (γ₁ * γ₂ * γ₃)} (e₁₂ : IsProduct P κ₁ κ₂ κ₁₂)
    (e₂₃ : IsProduct P κ₂ κ₃ κ₂₃) : IsProduct P κ₁₂ κ₃ κ ↔ IsProduct P κ₁ κ₂₃ κ := by
  obtain ⟨Γ₁⟩ := nonempty_extension W (hγ γ₁ (by simp))
  obtain ⟨Γ₂⟩ := nonempty_extension W (hγ γ₂ (by simp))
  obtain ⟨Γ₃⟩ := nonempty_extension W (hγ γ₃ (by simp))
  obtain ⟨i⟩ := W.nonempty_index
  let Γ₁₂ : Extension I W.IY W.incl (γ₁ * γ₂) :=
    ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1, congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2⟩
  let Γ₂₃ : Extension I W.IY W.incl (γ₂ * γ₃) :=
    ⟨Γ₂.1 * Γ₃.1, Γ₂.2.1.mul Γ₃.2.1, congrArg₂ (· * ·) Γ₂.2.2 Γ₃.2.2⟩
  let Γ : Extension I W.IY W.incl (γ₁ * γ₂ * γ₃) :=
    ⟨Γ₁₂.1 * Γ₃.1, Γ₁₂.2.1.mul Γ₃.2.1, congrArg₂ (· * ·) Γ₁₂.2.2 Γ₃.2.2⟩
  have hθ : ∀ {g : W.carrier → G}, ContMDiff W.IY I ∞ g →
      IsSmoothForm W.IY (pullback W.IY I g (leftMaurerCartan I)) := fun hg =>
    isSmoothForm_maurerCartan.pullback hg
  have key := congrArg (fun μ => chainIntegral W.IY μ i.surface.chain)
    (gaugeForm_maurerCartan_mul P (Γ₁.2.1.mdifferentiable (by simp))
      (Γ₂.2.1.mdifferentiable (by simp)) (Γ₃.2.1.mdifferentiable (by simp)))
  rw [chainIntegral_add (isSmoothForm_gaugeForm P (hθ Γ₁.2.1) (Γ₂.2.1.mul Γ₃.2.1))
      (isSmoothForm_gaugeForm P (hθ Γ₂.2.1) Γ₃.2.1),
    chainIntegral_add (isSmoothForm_gaugeForm P (hθ Γ₁.2.1) Γ₂.2.1)
      (isSmoothForm_gaugeForm P (hθ (Γ₁.2.1.mul Γ₂.2.1)) Γ₃.2.1)] at key
  have key' := congrArg (fun x => phase (-x)) key
  simp only [neg_add, phase_add] at key'
  rw [isProduct_iff_apply Γ₁₂ Γ₃ Γ i.surface rfl,
    isProduct_iff_apply Γ₁ Γ₂₃ Γ i.surface (mul_assoc _ _ _), e₁₂.2 Γ₁ Γ₂ Γ₁₂ i.surface rfl,
    e₂₃.2 Γ₂ Γ₃ Γ₂₃ i.surface rfl]
  refine Eq.congr_right ?_
  linear_combination -(κ₁.1 Γ₁ * κ₂.1 Γ₂ * κ₃.1 Γ₃) * key'

/-- **Constant loops (A.4)**: their constant extensions trivialise the lines, and the products are
those of the complex numbers. -/
theorem isProduct_const_iff (a b : G) (κ₁ : line P W.orientation W.incl fun _ => a)
    (κ₂ : line P W.orientation W.incl fun _ => b)
    (κ : line P W.orientation W.incl fun _ => a * b) :
    IsProduct P κ₁ κ₂ κ ↔ κ.1 ⟨fun _ => a * b, contMDiff_const, rfl⟩ =
      κ₁.1 ⟨fun _ => a, contMDiff_const, rfl⟩ * κ₂.1 ⟨fun _ => b, contMDiff_const, rfl⟩ := by
  obtain ⟨i⟩ := W.nonempty_index
  rw [isProduct_iff_apply ⟨fun _ => a, contMDiff_const, rfl⟩ ⟨fun _ => b, contMDiff_const, rfl⟩
    ⟨fun _ => a * b, contMDiff_const, rfl⟩ i.surface rfl, gaugeForm_maurerCartan_const,
    chainIntegral_zero, neg_zero, phase_zero, one_mul]

variable (P W) in
omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [Fact (HasIntegralPeriods I (form P))] in
/-- The elements of norm one of the lines of all smooth loops. -/
structure UnitElement where
  /-- The loop. -/
  loop : W.circles.carrier → G
  contMDiff_loop : ContMDiff (𝓡 1) I ∞ loop
  /-- The element of its line. -/
  element : line P W.orientation W.incl loop
  norm_element : ‖element‖ = 1

/-- Elements with the same value at a common extension are the same. -/
theorem UnitElement.ext_apply {a b : UnitElement P W} (Γ : Extension I W.IY W.incl a.loop)
    (Γ' : Extension I W.IY W.incl b.loop) (h : Γ.1 = Γ'.1) (hv : a.element.1 Γ = b.element.1 Γ') :
    a = b := by
  obtain ⟨γ, hγ, κ, hκ⟩ := a
  obtain ⟨γ', hγ', κ', hκ'⟩ := b
  obtain rfl : γ = γ' := Γ.2.2.symm.trans ((congrArg (· ∘ W.incl) h).trans Γ'.2.2)
  obtain rfl : Γ = Γ' := Subtype.ext h
  obtain rfl : κ = κ' := line_ext Γ hv
  rfl

/-- Two elements have one product. -/
theorem UnitElement.eq_of_isProduct {a b c c' : UnitElement P W}
    (h : IsProduct P a.element b.element c.element)
    (h' : IsProduct P a.element b.element c'.element) : c = c' := by
  obtain ⟨Γ₁⟩ := nonempty_extension W a.contMDiff_loop
  obtain ⟨Γ₂⟩ := nonempty_extension W b.contMDiff_loop
  obtain ⟨i⟩ := W.nonempty_index
  have hΓ : (Γ₁.1 * Γ₂.1) ∘ W.incl = a.loop * b.loop := congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2
  refine ext_apply ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1, hΓ.trans h.1.symm⟩
    ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1, hΓ.trans h'.1.symm⟩ rfl ?_
  rw [h.2 Γ₁ Γ₂ _ i.surface rfl, h'.2 Γ₁ Γ₂ _ i.surface rfl]

/-- The product of two elements. -/
def UnitElement.mul (a b : UnitElement P W) : UnitElement P W :=
  let h := existsUnique_isProduct a.contMDiff_loop b.contMDiff_loop a.element b.element
  ⟨a.loop * b.loop, a.contMDiff_loop.mul b.contMDiff_loop, h.choose, by
    rw [h.choose_spec.2.1, a.norm_element, b.norm_element, one_mul]⟩

theorem UnitElement.isProduct_mul (a b : UnitElement P W) :
    IsProduct P a.element b.element (a.mul b).element :=
  (existsUnique_isProduct a.contMDiff_loop b.contMDiff_loop a.element b.element).choose_spec.1

/-- There is an element with a given value of modulus one at an extension. -/
theorem UnitElement.exists_apply_eq {γ : W.circles.carrier → G} (Γ : Extension I W.IY W.incl γ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ a : UnitElement P W, ∃ h : a.loop = γ, a.element.1 ⟨Γ.1, Γ.2.1, Γ.2.2.trans h.symm⟩ = z := by
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one P Γ
  have h : (z • κ).1 Γ = z := by
    show z * κ.1 Γ = z
    rw [hκ, mul_one]
  exact ⟨⟨γ, Γ.2.2 ▸ Γ.2.1.comp W.contMDiff_incl, z • κ, by rw [← norm_line_apply _ Γ, h, hz]⟩,
    rfl, h⟩

/-- **The central extension (A.5)**: the elements of norm one of the lines form a group `S` under
the products, in an exact sequence `1 → Circle → S → Map(∂Y, G) → 1` with central first term. -/
theorem exists_centralExtension :
    ∃ (_ : Group (UnitElement P W)) (ι : Circle →* UnitElement P W),
      (∀ a b : UnitElement P W, IsProduct P a.element b.element (a * b).element) ∧
        Function.Injective ι ∧ (∀ a, a ∈ Set.range ι ↔ a.loop = 1) ∧ (∀ z a, ι z * a = a * ι z) ∧
        ∀ γ : W.circles.carrier → G, ContMDiff (𝓡 1) I ∞ γ → ∃ a : UnitElement P W, a.loop = γ := by
  obtain ⟨i⟩ := W.nonempty_index
  have hΓ (a : UnitElement P W) := nonempty_extension W a.contMDiff_loop
  let one {γ : W.circles.carrier → G} (h : γ = 1) : Extension I W.IY W.incl γ :=
    ⟨fun _ => 1, contMDiff_const, h.symm⟩
  choose ι hι hι1 using fun z : Circle =>
    UnitElement.exists_apply_eq (P := P) (W := W) (one rfl) z.norm_coe
  have hone : ∀ (z : Circle) (a b : UnitElement P W) (Γ : Extension I W.IY W.incl a.loop)
      (Γ' : Extension I W.IY W.incl b.loop), Γ.1 = Γ'.1 → b.element.1 Γ' = z * a.element.1 Γ →
        IsProduct P (ι z).element a.element b.element := fun z a b Γ Γ' h hb => by
    refine (isProduct_iff_apply (one (hι z)) Γ Γ' i.surface (h.symm.trans (one_mul _).symm)).2 ?_
    rw [gaugeForm_maurerCartan_const, chainIntegral_zero, neg_zero, phase_zero, one_mul, hb]
    exact congrArg (· * _) (hι1 z).symm
  have hinv : ∀ a : UnitElement P W, ∃ b : UnitElement P W,
      IsProduct P b.element a.element (ι 1).element := fun a => by
    obtain ⟨Γ⟩ := hΓ a
    let Γ' : Extension I W.IY W.incl a.loop⁻¹ := ⟨Γ.1⁻¹, Γ.2.1.inv, congrArg (·⁻¹) Γ.2.2⟩
    have ha : ‖a.element.1 Γ‖ = 1 := (norm_line_apply _ Γ).trans a.norm_element
    obtain ⟨b, hb, hb1⟩ := UnitElement.exists_apply_eq (P := P) Γ' (z := (a.element.1 Γ)⁻¹)
      (by rw [norm_inv, ha, inv_one])
    refine ⟨b, (isProduct_iff_apply ⟨Γ'.1, Γ'.2.1, Γ'.2.2.trans hb.symm⟩ Γ (one (hι 1)) i.surface
      (inv_mul_cancel Γ.1).symm).2 ?_⟩
    rw [gaugeForm_maurerCartan_inv_self P (Γ.2.1.mdifferentiable (by simp)), chainIntegral_zero,
      neg_zero, phase_zero, one_mul, hb1,
      inv_mul_cancel₀ (norm_ne_zero_iff.1 (ha.trans_ne one_ne_zero))]
    exact hι1 1
  have hcomm : ∀ a b : UnitElement P W, a.loop = 1 → a.mul b = b.mul a := fun a b h => by
    obtain ⟨Γ⟩ := hΓ b
    have h1 := a.isProduct_mul b
    have h2 := b.isProduct_mul a
    refine UnitElement.ext_apply ⟨Γ.1, Γ.2.1, ?_⟩ ⟨Γ.1, Γ.2.1, ?_⟩ rfl ?_
    · rw [h1.1, h, one_mul, Γ.2.2]
    · rw [h2.1, h, mul_one, Γ.2.2]
    · rw [h1.2 (one h) Γ _ i.surface (one_mul Γ.1).symm,
        h2.2 Γ (one h) _ i.surface (mul_one Γ.1).symm, gaugeForm_maurerCartan_const,
        phase_gaugeForm_const, chainIntegral_zero, neg_zero, phase_zero, mul_comm (a.element.1 _)]
  let _ : Mul (UnitElement P W) := ⟨UnitElement.mul⟩
  let _ : One (UnitElement P W) := ⟨ι 1⟩
  let _ : Inv (UnitElement P W) := ⟨fun a => (hinv a).choose⟩
  have hmul (a b : UnitElement P W) : IsProduct P a.element b.element (a * b).element :=
    a.isProduct_mul b
  let _ : Group (UnitElement P W) := Group.ofLeftAxioms
    (fun a b c => UnitElement.eq_of_isProduct (a := a) (b := b * c)
      ((isProduct_assoc (by simp [a.contMDiff_loop, b.contMDiff_loop, c.contMDiff_loop])
        (hmul a b) (hmul b c)).1 (hmul (a * b) c)) (hmul _ _))
    (fun a => (hΓ a).elim fun Γ =>
      UnitElement.eq_of_isProduct (hmul _ _) (hone 1 a a Γ Γ rfl (one_mul _).symm))
    fun a => UnitElement.eq_of_isProduct (hmul _ _) (hinv a).choose_spec
  refine ⟨inferInstance, ⟨⟨ι, rfl⟩, fun z w => ?_⟩, hmul, fun z w h => ?_,
    fun a => ⟨?_, fun h => ?_⟩, fun z a => hcomm _ _ (hι z), fun γ hγ => ?_⟩
  · refine UnitElement.eq_of_isProduct (hone z (ι w) (ι (z * w)) (one (hι w)) (one (hι _)) rfl ?_)
      (hmul _ _)
    exact (hι1 _).trans ((Circle.coe_mul z w).trans (congrArg _ (hι1 w).symm))
  · have key : ∀ {a b : UnitElement P W} (_ : a = b) (ha : a.loop = 1) (hb : b.loop = 1),
        a.element.1 (one ha) = b.element.1 (one hb) := by
      rintro _ _ rfl _ _
      rfl
    exact Circle.ext ((hι1 z).symm.trans ((key h (hι z) (hι w)).trans (hι1 w)))
  · rintro ⟨z, rfl⟩
    exact hι z
  · have ha : ‖a.element.1 (one h)‖ = 1 := (norm_line_apply _ _).trans a.norm_element
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 ha⟩, ?_⟩
    exact UnitElement.ext_apply (one (hι _)) (one h) rfl (hι1 _)
  · obtain ⟨Γ⟩ := nonempty_extension W hγ
    obtain ⟨a, ha, -⟩ := UnitElement.exists_apply_eq (P := P) Γ norm_one
    exact ⟨a, ha⟩

variable {a b : (y : W.carrier) → TangentSpace W.IY y [⋀^Fin 1]→L[ℝ] E} {g g₁ g₂ : W.carrier → G}

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [Fact (HasIntegralPeriods I (form P))] in
/-- A cocycle is determined by its value at the map itself. -/
theorem isCocycle_iff_apply (ha : IsSmoothForm W.IY a) (hg : ContMDiff W.IY I ∞ g)
    {κ : line P W.orientation W.incl (g ∘ W.incl)}
    (y : SmoothFundamentalCycle W.orientation 2) :
    IsCocycle P a hg κ ↔
      κ.1 ⟨g, hg, rfl⟩ = phase (chainIntegral W.IY (gaugeForm P a g) y.chain) := by
  refine ⟨fun h => ?_, isCocycle_of_apply ha hg y⟩
  rw [h ⟨g, hg, rfl⟩ y 0 (by rw [map_zero, sub_self]), map_zero, phase_zero, mul_one]

/-- There is one cocycle `c_Y(a, g)`, and its norm is one. -/
theorem existsUnique_isCocycle (ha : IsSmoothForm W.IY a) (hg : ContMDiff W.IY I ∞ g) :
    ∃ κ : line P W.orientation W.incl (g ∘ W.incl), IsCocycle P a hg κ ∧ ‖κ‖ = 1 ∧
      ∀ κ', IsCocycle P a hg κ' → κ' = κ := by
  obtain ⟨i⟩ := W.nonempty_index
  let Γ : Extension I W.IY W.incl (g ∘ W.incl) := ⟨g, hg, rfl⟩
  obtain ⟨κ₀, h0⟩ := exists_line_apply_eq_one P Γ
  set s := phase (chainIntegral W.IY (gaugeForm P a g) i.surface.chain) with hs
  have hκ : (s • κ₀).1 Γ = s := by
    show s * κ₀.1 Γ = s
    rw [h0, mul_one]
  refine ⟨s • κ₀, isCocycle_of_apply ha hg i.surface hκ, ?_,
    fun κ' h' => line_ext Γ (((isCocycle_iff_apply ha hg i.surface).1 h').trans hκ.symm)⟩
  rw [← norm_line_apply _ Γ, hκ, hs, phase, Circle.norm_coe]

/-- **The cocycle identity (4.2)**, for the gauge transform `b = Ad g₁⁻¹ a + g₁⁻¹dg₁` of `a`. -/
theorem isProduct_isCocycle (ha : IsSmoothForm W.IY a) (hb : IsSmoothForm W.IY b)
    (hab : ∀ y u, b y ![u] = @id E (adjoint I G (g₁ y)⁻¹ (a y ![u])) +
      pullback W.IY I g₁ (leftMaurerCartan I) y ![u])
    (h₁ : ContMDiff W.IY I ∞ g₁) (h₂ : ContMDiff W.IY I ∞ g₂)
    {c₁ : line P W.orientation W.incl (g₁ ∘ W.incl)}
    {c₂ : line P W.orientation W.incl (g₂ ∘ W.incl)}
    {c : line P W.orientation W.incl ((g₁ * g₂) ∘ W.incl)} (e₁ : IsCocycle P a h₁ c₁)
    (e₂ : IsCocycle P b h₂ c₂) : IsCocycle P a (h₁.mul h₂) c ↔ IsProduct P c₁ c₂ c := by
  obtain ⟨i⟩ := W.nonempty_index
  have hθ : IsSmoothForm W.IY (pullback W.IY I g₁ (leftMaurerCartan I)) :=
    isSmoothForm_maurerCartan.pullback h₁
  have key := congrArg (fun μ => chainIntegral W.IY μ i.surface.chain)
    (gaugeForm_mul P (h₁.mdifferentiable (by simp)) (h₂.mdifferentiable (by simp)) fun y u =>
      (hab y u).trans (congrArg (fun x : G => mulMulDeriv I (g₁ y)⁻¹ x 1 (a y ![u]) + _)
        (inv_inv (g₁ y))))
  rw [chainIntegral_add (isSmoothForm_gaugeForm P ha (h₁.mul h₂)) (isSmoothForm_gaugeForm P hθ h₂),
    chainIntegral_add (isSmoothForm_gaugeForm P ha h₁) (isSmoothForm_gaugeForm P hb h₂)] at key
  rw [isCocycle_iff_apply ha (h₁.mul h₂) i.surface, isProduct_iff_apply ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
    ⟨g₁ * g₂, h₁.mul h₂, rfl⟩ i.surface rfl, (isCocycle_iff_apply ha h₁ i.surface).1 e₁,
    (isCocycle_iff_apply hb h₂ i.surface).1 e₂, ← phase_add, ← phase_add]
  refine Eq.congr_right (congrArg phase ?_)
  linarith

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [Fact (HasIntegralPeriods I (form P))] in
/-- The value of the cocycle `exp (2πi W_Y(g))`, the case `a = 0`, at `g` is one. -/
theorem isCocycle_zero_iff (hg : ContMDiff W.IY I ∞ g)
    {κ : line P W.orientation W.incl (g ∘ W.incl)} :
    IsCocycle P 0 hg κ ↔ κ.1 ⟨g, hg, rfl⟩ = 1 := by
  obtain ⟨i⟩ := W.nonempty_index
  rw [isCocycle_iff_apply isSmoothForm_zero hg i.surface, gaugeForm, wedgeOne_zero_left,
    chainIntegral_zero, phase_zero]

/-- The action of the inverse map: `exp (2πi W_Y(g⁻¹))` is the inverse of `exp (2πi W_Y(g))`. -/
theorem isProduct_isCocycle_inv (hg : ContMDiff W.IY I ∞ g)
    {w : line P W.orientation W.incl (g ∘ W.incl)}
    {w' : line P W.orientation W.incl (g⁻¹ ∘ W.incl)} {κ : line P W.orientation W.incl 1}
    (e : IsCocycle P 0 hg w) (e' : IsCocycle P 0 hg.inv w') :
    IsProduct P w' w κ ↔ κ.1 ⟨1, contMDiff_one, rfl⟩ = 1 := by
  obtain ⟨i⟩ := W.nonempty_index
  have h : ContMDiff W.IY I ∞ g⁻¹ := hg.inv
  rw [isProduct_iff_apply ⟨g⁻¹, h, rfl⟩ ⟨g, hg, rfl⟩ ⟨1, contMDiff_one, rfl⟩ i.surface
      (inv_mul_cancel g).symm, (isCocycle_zero_iff hg).1 e, (isCocycle_zero_iff h).1 e',
    gaugeForm_maurerCartan_inv_self P (hg.mdifferentiable (by simp)), chainIntegral_zero, neg_zero,
    phase_zero, mul_one, mul_one]

/-- **The formula (A.10)** for the action of a product. -/
theorem isProduct_isCocycle_zero (h₁ : ContMDiff W.IY I ∞ g₁) (h₂ : ContMDiff W.IY I ∞ g₂)
    {w₁ : line P W.orientation W.incl (g₁ ∘ W.incl)}
    {w₂ : line P W.orientation W.incl (g₂ ∘ W.incl)}
    {w : line P W.orientation W.incl ((g₁ * g₂) ∘ W.incl)} (e₁ : IsCocycle P 0 h₁ w₁)
    (e₂ : IsCocycle P 0 h₂ w₂) (e : IsCocycle P 0 (h₁.mul h₂) w)
    (y : SmoothFundamentalCycle W.orientation 2) :
    IsProduct P (phase (chainIntegral W.IY
      (gaugeForm P (pullback W.IY I g₁ (leftMaurerCartan I)) g₂) y.chain) • w₁) w₂ w := by
  rw [isProduct_iff_apply ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩ ⟨g₁ * g₂, h₁.mul h₂, rfl⟩ y rfl,
    (isCocycle_zero_iff (h₁.mul h₂)).1 e, (isCocycle_zero_iff h₂).1 e₂]
  show 1 = _ * (_ * w₁.1 ⟨g₁, h₁, rfl⟩ * 1)
  rw [(isCocycle_zero_iff h₁).1 e₁, mul_one, mul_one, ← phase_add, neg_add_cancel, phase_zero]

end General

section Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : LieGroup.InvariantQuadraticForm I G}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold J ∞ Y] {S : Type} {o : Manifold.Orientation J Y} {i : S → Y}
  [Fact (CoversBoundary J i)] {γ : S → G}

/-- **Orientation**: complex conjugation maps the line to that of the opposite orientation. -/
theorem star_mem_line {κ : lp (fun _ : Extension I J i γ => ℂ) ∞} (hκ : κ ∈ line P o i γ) :
    star κ ∈ line P (-o) i γ := by
  intro Γ₀ Γ₁ y c hc
  have hy : IsFundamentalCycle o (toSingularChain 2 (-y.chain)) := by
    have h := y.isFundamentalCycle.neg_orientation
    rwa [Manifold.Orientation.neg_neg, ← map_neg] at h
  have h := hκ Γ₀ Γ₁ ⟨-y.chain, hy⟩ (-c) (by
    rw [map_neg, hc, map_neg, map_neg]
    abel)
  show star (κ Γ₁) = _ * star (κ Γ₀)
  rw [h, map_neg, phase_neg, star_mul', star_star]

/-- **Functoriality**: an orientation-preserving diffeomorphism of surfaces that respects the
boundary identifies the lines. -/
theorem mem_line_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY Y']
    [IsManifold J ∞ Y'] {o' : Manifold.Orientation J Y'} {i' : S → Y'}
    [Fact (CoversBoundary J i')] (φ : Y' ≃ₘ^∞⟮J, J⟯ Y)
    (hφ : o'.Preserves o φ) (hi : φ ∘ i' = i) {κ : lp (fun _ : Extension I J i γ => ℂ) ∞}
    (hκ : κ ∈ line P o i γ) {κ' : lp (fun _ : Extension I J i' γ => ℂ) ∞}
    (h : ∀ Γ Γ', Γ'.1 = Γ.1 ∘ φ → κ' Γ' = κ Γ) : κ' ∈ line P o' i' γ := by
  intro Γ₀ Γ₁ y c hc
  let t (Γ : Extension I J i' γ) : Extension I J i γ :=
    ⟨Γ.1 ∘ φ.symm, Γ.2.1.comp φ.symm.contMDiff, funext fun x => by
      rw [← hi]
      exact (congrArg Γ.1 (φ.symm_apply_apply (i' x))).trans (congrFun Γ.2.2 x)⟩
  have ht : ∀ Γ, Γ.1 = (t Γ).1 ∘ φ := fun Γ =>
    funext fun x => (congrArg Γ.1 (φ.symm_apply_apply x)).symm
  have hy : IsFundamentalCycle o (toSingularChain 2 (pushChain φ.contMDiff 2 y.chain)) := by
    rw [toSingularChain_pushChain]
    exact y.isFundamentalCycle.push_diffeomorph φ hφ
  have hp : ∀ Γ, pushChain (t Γ).2.1 2 (pushChain φ.contMDiff 2 y.chain) =
      pushChain Γ.2.1 2 y.chain := fun Γ => by
    rw [pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun (ht Γ) x).symm) _ _
  rw [h _ _ (ht Γ₁), h _ _ (ht Γ₀)]
  exact hκ (t Γ₀) (t Γ₁) ⟨_, hy⟩ c (by rw [hc, hp, hp])

/-- **Closed surfaces (2.15)**: the value of the cocycle `c_Y(a, g)` at a constant map is
`exp (2πi ∫_Y ⟨Ad_{g⁻¹} a ∧ g^*θ⟩)` times the exponential of the Wess–Zumino term of `g`. -/
theorem isCocycle_apply_const [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 2) Y} {g : Y → G}
    (hg : ContMDiff (𝓡 2) I ∞ g)
    (hP : HasIntegralPeriods I (-(8 * Real.pi ^ 2) • P).wessZuminoThreeForm)
    (y : SmoothFundamentalCycle o 2) {a : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] E}
    {κ : line P o (isEmptyElim : Empty → Y) (g ∘ isEmptyElim)} (hκ : IsCocycle P a hg κ) (p : G) :
    κ.1 ⟨fun _ => p, contMDiff_const, funext isEmptyElim⟩ =
      phase (chainIntegral (𝓡 2) (gaugeForm P a g) y.chain) *
        (simplyConnectedWessZuminoTerm (-(8 * Real.pi ^ 2) • P) hP 1 o hg).toCircle := by
  let W := (WessZuminoFilling.nonempty_of_simplyConnected o hg).some
  obtain ⟨b, hb⟩ :=
    SmoothFundamentalCycle.exists_chainBoundary_eq_sub ⟨W.cycle, W.isFundamentalCycle⟩ y
  have h : pushChain (contMDiff_const : ContMDiff (𝓡 2) I ∞ fun _ : Y => p) 2 y.chain = 0 :=
    pushChain_two_eq_zero_of_isLocallyConstant _ (IsLocallyConstant.const p)
      (chainBoundary_eq_zero_of_isFundamentalCycle y.isFundamentalCycle)
  rw [hκ ⟨fun _ => p, contMDiff_const, funext isEmptyElim⟩ y (W.chain + pushChain hg 3 b) (by
      rw [map_add, W.boundary_chain, one_smul, chainBoundary_pushChain, hb, map_sub,
        add_sub_cancel, h, sub_zero]),
    map_add, chainIntegral_pushChain_eq_zero hg (by simp), add_zero,
    simplyConnectedWessZuminoTerm, ← form_eq_wessZuminoThreeForm, Int.cast_one, one_mul, phase,
    phase]

end Surface

section SUTwo

open Metric Quaternion FurtherTheory.UnitQuaternion
open scoped Quaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere
  Quaternion.simplyConnectedSpace_sphere

/-- The product bundle over the two-sphere. -/
abbrev sphereBundle : BorderedField (𝓡 3) (sphere (0 : ℍ) 1) :=
  have : IsTopologicalGroup (sphere (0 : ℍ) 1) := topologicalGroup_of_lieGroup (𝓡 3) ∞
  (sphereField (𝓡 3) (sphere (0 : ℍ) 1)).toBordered

/-- The product bundle over the disc, with the constant section over the circle. -/
@[reducible] def discField : BorderedField (𝓡 3) (sphere (0 : ℍ) 1) where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := Manifold.ClosedBall 2
  finrank_eq := finrank_euclideanSpace_fin
  orientation := Manifold.ClosedBall.orientation 2
  circles :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      orientation := sphereOrientation 1 }
  incl := Manifold.ClosedBall.sphereInclusion 1
  contMDiff_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 1
  isBoundary := Manifold.ClosedBall.isBoundary_sphereInclusion 1
  EQ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)
  HQ := ModelProd (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 3))
  IQ := (𝓡∂ 2).prod (𝓡 3)
  bundle := TrivialisedFields.product (sphere (0 : ℍ) 1) (Manifold.ClosedBall 2)
  isSmooth := TrivialisedFields.isSmooth_product (𝓡 3) (sphere (0 : ℍ) 1) (𝓡∂ 2)
  connection := TrivialisedFields.form (𝓡 3) (𝓡∂ 2) fun _ => 1
  isConnection := TrivialisedFields.isConnection_form (𝓡 3) (𝓡∂ 2) contMDiff_const
  boundarySection x := (Manifold.ClosedBall.sphereInclusion 1 x, 1)
  contMDiff_boundarySection :=
    (Manifold.ClosedBall.contMDiff_sphereInclusion 1).prodMk contMDiff_const
  proj_boundarySection _ := rfl

/-- The circle bounds the disc. -/
instance : Fact (CoversBoundary (𝓡∂ 2) (Manifold.ClosedBall.sphereInclusion 1)) :=
  ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin,
    (Manifold.ClosedBall.isBoundary_sphereInclusion 1).2.2.1.ge⟩

/-- The disc has a boundary to be covered: the map of the empty set does not reach it. -/
theorem not_coversBoundary_disc :
    ¬ CoversBoundary (𝓡∂ 2) (isEmptyElim : Empty → Manifold.ClosedBall 2) := fun h => by
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨y, -⟩ := h.2.2.2
    ((Manifold.ClosedBall.isBoundary_sphereInclusion 1).2.2.1.le ⟨x, rfl⟩)
  exact isEmptyElim y

/-- The latitude sphere of angle `a`, as an extension of the map of the empty set. -/
abbrev latitude (a : ℝ) : Extension (𝓡 3) (𝓡 2)
    (isEmptyElim : Empty → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (isEmptyElim : Empty → sphere (0 : ℍ) 1) :=
  ⟨latitudeMap a, contMDiff_latitudeMap a, funext isEmptyElim⟩

/-- The integral of the lagrangian over the ball that a latitude sphere bounds. -/
theorem chainIntegral_form_levelForm (k a : ℝ) :
    chainIntegral (𝓡 3) (form (levelForm k)) (Finsupp.single (latitudeBall a) 1) =
      -(k * (a - Real.sin a * Real.cos a) / Real.pi) := by
  rw [form_levelForm, chainIntegral_const_smul, chainIntegral_latitudeBall]
  ring

/-- The periods of the form of level `k` are integers. -/
theorem hasIntegralPeriods_levelForm (k : ℤ) :
    HasIntegralPeriods (𝓡 3) (form (levelForm k)) := fun z hz => by
  obtain ⟨n, hn⟩ := hasIntegralPeriods_unitTrace z hz
  exact ⟨k * n, by rw [form_levelForm, chainIntegral_const_smul, hn, Int.cast_mul]⟩

/-- **An example**: with the disc every smooth loop in `SU(2)` has a line of dimension one. -/
theorem finrank_line_disc (k : ℤ)
    {γ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : ℍ) 1}
    (hγ : ContMDiff (𝓡 1) (𝓡 3) ∞ γ) :
    Module.finrank ℂ ↥(line (levelForm k) (Manifold.ClosedBall.orientation 2)
      (Manifold.ClosedBall.sphereInclusion 1) γ) = 1 :=
  have : Fact (HasIntegralPeriods (𝓡 3) (form (levelForm k))) := ⟨hasIntegralPeriods_levelForm k⟩
  finrank_line (W := discField) hγ

/-- At level `1/2` the space is zero. -/
theorem line_half_eq_bot :
    line (levelForm (1 / 2)) (sphereOrientation 2)
      (isEmptyElim : Empty → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (isEmptyElim : Empty → sphere (0 : ℍ) 1) = ⊥ := by
  refine line_eq_bot (levelForm (1 / 2)) sphereBundle fun h => ?_
  obtain ⟨n, hn⟩ := h _ chainBoundary_latitudeBall_pi
  rw [chainIntegral_form_levelForm, Real.sin_pi, zero_mul, sub_zero,
    mul_div_cancel_right₀ _ Real.pi_ne_zero] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- **An example**: over the two-sphere, for the group `SU(2)` and the form of level `k`, there is
an element with the values `exp (ik(2a - sin 2a))` at the spheres of latitude `a`, and its product
with itself is itself. -/
theorem exists_latitude (k : ℤ) :
    ∃ κ : line (levelForm k) (sphereOrientation 2)
        (isEmptyElim : Empty → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (isEmptyElim : Empty → sphere (0 : ℍ) 1),
      IsProduct (levelForm k) κ κ κ ∧
      ∀ a : ℝ, κ.1 ⟨latitudeMap a, contMDiff_latitudeMap a, funext isEmptyElim⟩ =
        Complex.exp ((k * (2 * a - Real.sin (2 * a)) : ℝ) * Complex.I) := by
  have : Fact (HasIntegralPeriods (𝓡 3) (form (levelForm k))) := ⟨hasIntegralPeriods_levelForm k⟩
  let y : SmoothFundamentalCycle (sphereOrientation 2) 2 :=
    ⟨sphereCycle, isFundamentalCycle_sphereCycle⟩
  obtain ⟨κ, hκ⟩ := exists_line_apply_eq_one (W := sphereBundle) (levelForm k) (latitude 0)
  refine ⟨κ, ?_, fun a => ?_⟩
  · refine isProduct_of_apply (W := sphereBundle) (latitude 0) (latitude 0) (latitude 0) y
      ((latitudeMap_mul_self 0).trans (by rw [mul_zero])).symm ?_
    have e : gaugeForm (levelForm k) (pullback (𝓡 2) (𝓡 3) (latitudeMap 0) (leftMaurerCartan (𝓡 3)))
        (latitudeMap 0) = 0 := by
      rw [latitudeMap_zero]
      exact gaugeForm_maurerCartan_const _ _ _
    rw [hκ, e, chainIntegral_zero, neg_zero, phase_zero, mul_one, mul_one]
  have h := κ.2 (latitude a) (latitude 0) y (Finsupp.single (latitudeBall a) 1)
    (chainBoundary_latitudeBall_eq_sub a)
  rw [chainIntegral_form_levelForm, phase_eq_exp] at h
  have h1 : Complex.exp (((2 * Real.pi * -(k * (a - Real.sin a * Real.cos a) / Real.pi) : ℝ)) *
      Complex.I) * κ.1 (latitude a) = 1 := h.symm.trans hκ
  refine mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans ?_)
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  rw [← add_mul, ← Complex.ofReal_add, Real.sin_two_mul]
  have e : 2 * Real.pi * -(k * (a - Real.sin a * Real.cos a) / Real.pi) +
      k * (2 * a - 2 * Real.sin a * Real.cos a) = 0 := by
    field_simp
    ring
  rw [e, Complex.ofReal_zero, zero_mul]

/-- **An example**: the value at the constant sphere of the cocycle of a sphere of latitude `a` and
its Maurer–Cartan form, next to the element of `exists_latitude`. -/
theorem exists_isCocycle_latitude (k : ℤ) (a : ℝ) :
    ∃ (κ : line (levelForm k) (sphereOrientation 2)
        (isEmptyElim : Empty → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (isEmptyElim : Empty → sphere (0 : ℍ) 1))
      (c : line (levelForm k) (sphereOrientation 2)
        (isEmptyElim : Empty → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (latitudeMap a ∘ isEmptyElim)),
      (∀ b : ℝ, κ.1 ⟨latitudeMap b, contMDiff_latitudeMap b, funext isEmptyElim⟩ =
        Complex.exp ((k * (2 * b - Real.sin (2 * b)) : ℝ) * Complex.I)) ∧
      IsProduct (levelForm k) κ κ κ ∧
      IsCocycle (levelForm k) (pullback (𝓡 2) (𝓡 3) (latitudeMap a) (leftMaurerCartan (𝓡 3)))
        (contMDiff_latitudeMap a) c ∧
      c.1 ⟨latitudeMap 0, contMDiff_latitudeMap 0, funext isEmptyElim⟩ =
        Complex.exp ((k * (Real.sin (4 * a) - Real.sin (2 * a) - 2 * a) : ℝ) * Complex.I) := by
  have : Fact (HasIntegralPeriods (𝓡 3) (form (levelForm k))) := ⟨hasIntegralPeriods_levelForm k⟩
  obtain ⟨κ, hp, hκ⟩ := exists_latitude k
  obtain ⟨c, hc, -⟩ := existsUnique_isCocycle (W := sphereBundle) (P := levelForm k)
    (isSmoothForm_maurerCartan.pullback (contMDiff_latitudeMap a)) (contMDiff_latitudeMap a)
  refine ⟨κ, c, hκ, hp, hc, ?_⟩
  let y : SmoothFundamentalCycle (sphereOrientation 2) 2 :=
    ⟨sphereCycle, isFundamentalCycle_sphereCycle⟩
  obtain ⟨s, h1, h2⟩ : ∃ s : ℝ, _ = phase (-s) * (_ * _) ∧ _ = phase s * phase _ :=
    ⟨_, (hκ (2 * a)).symm.trans ((hp.2 (latitude a) (latitude a) (latitude (2 * a)) y
      (latitudeMap_mul_self a).symm).trans (congrArg₂ (fun z w => _ * (z * w)) (hκ a) (hκ a))),
      hc ⟨latitudeMap 0, contMDiff_latitudeMap 0, funext isEmptyElim⟩ y
        (Finsupp.single (latitudeBall a) 1) (chainBoundary_latitudeBall_eq_sub a)⟩
  have h3 : phase s * phase (-s) = 1 := by rw [← phase_add, add_neg_cancel, phase_zero]
  have hE : ∀ x y z : ℝ, x + y = z → Complex.exp (x * Complex.I) * Complex.exp (y * Complex.I) =
      Complex.exp (z * Complex.I) := fun x y z h => by
    rw [← h, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h4 := hE (2 * Real.pi * chainIntegral (𝓡 3) (form (levelForm k))
      (Finsupp.single (latitudeBall a) 1)) (k * (2 * a - Real.sin (2 * a))) 0 (by
    rw [chainIntegral_form_levelForm, Real.sin_two_mul]
    field_simp
    ring)
  have h5 := hE (k * (Real.sin (4 * a) - Real.sin (2 * a) - 2 * a))
    (k * (2 * (2 * a) - Real.sin (2 * (2 * a)))) (k * (2 * a - Real.sin (2 * a))) (by
      rw [← mul_assoc 2 2 a]
      norm_num
      ring)
  rw [← phase_eq_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h4
  refine h2.trans (mul_right_cancel₀ (b := Complex.exp ((k * (2 * (2 * a) -
    Real.sin (2 * (2 * a))) : ℝ) * Complex.I)) (Complex.exp_ne_zero _) ?_)
  rw [h5, h1, mul_mul_mul_comm, h3, one_mul, ← mul_assoc, h4, one_mul]

end SUTwo

end

end FurtherTheory.WessZuminoWittenSanity
