/-
Reversals, products and traces of the Chern–Simons lines of fields.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.ChernSimons.FieldDecomposition
import Canon.Lemmas.ChernSimons.LineTensor
import Canon.Lemmas.Supplements.ChernSimons.CutMaps
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Operations on the lines of fields

The line of a field on a closed surface consists of the multiples of a section of modulus one, so
the reversal, the product of a disjoint union and the trace of a cut exist, are determined by
their values at split cycles, and commute with the maps of isomorphisms.

## Main results

* `ChernSimons.exists_isUnitVector`, `ChernSimons.lineOf_ext_apply`
* `ChernSimons.exists_isReversal`, `ChernSimons.IsReversal.natural`
* `ChernSimons.exists_isUnionProduct`, `ChernSimons.IsUnionProduct.natural`
* `ChernSimons.exists_lineEquiv_of_isEmpty`
* `ChernSimons.existsUnique_isGluingTrace`
-/

open Bundle MulOpposite Manifold ComplexConjugate
open scoped Manifold ContDiff TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

open UniversalData Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- A number of modulus one times its conjugate is one. -/
theorem mul_conj_eq_one {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', h]
  simp

variable (D) in
/-- A field on a surface has a classifying map and a fundamental cycle. -/
theorem exists_classifying_cycle (S : SurfaceField I G) :
    Nonempty (PrincipalBundle.connectionMaps D.connection S.connection) ∧
      Nonempty (SmoothFundamentalCycle S.surface.orientation 2) :=
  ⟨(D.connectionMaps_nonempty S.isConnection).to_subtype,
    SmoothFundamentalCycle.nonempty_surface _⟩

variable (D) in
/-- The line of a field consists of the multiples of a unit vector. -/
theorem exists_isUnitVector (S : SurfaceField I G) :
    ∃ u : D.line S.surface.orientation S.connection, IsUnitVector D u ∧ ∀ s :
        D.line S.surface.orientation S.connection, ∃ c : ℂ, s = c • u := by
  obtain ⟨u, hu, hu1, hspan⟩ := D.exists_line_generator S.isConnection S.surface.orientation
  exact ⟨⟨u, hu⟩, hu1, fun s => (hspan s.1 s.2).imp fun c hc => Subtype.ext hc⟩

/-- Sections of the line of a field that agree at one classifying map and cycle are equal. -/
theorem lineOf_ext_apply {S : SurfaceField I G} {s t : D.line S.surface.orientation S.connection}
    {F : PrincipalBundle.connectionMaps D.connection S.connection}
    {y : SmoothFundamentalCycle S.surface.orientation 2} (h : s.1 F y = t.1 F y) : s = t := by
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S
  obtain ⟨c, rfl⟩ := hspan s
  obtain ⟨d, rfl⟩ := hspan t
  have h0 : u.1 F y ≠ 0 := fun e => by simpa [e] using hu F y
  rw [mul_right_cancel₀ h0 (show c * u.1 F y = d * u.1 F y from h)]

/-- The modulus of a section of the line of a field is constant. -/
theorem norm_lineOf_apply {S : SurfaceField I G} (s : D.line S.surface.orientation S.connection)
    (F : PrincipalBundle.connectionMaps D.connection S.connection)
    (y : SmoothFundamentalCycle S.surface.orientation 2)
    (F' : PrincipalBundle.connectionMaps D.connection S.connection)
    (y' : SmoothFundamentalCycle S.surface.orientation 2) :
    ‖s.1 F y‖ = ‖s.1 F' y'‖ := by
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S
  obtain ⟨c, rfl⟩ := hspan s
  show ‖c * u.1 F y‖ = ‖c * u.1 F' y'‖
  rw [norm_mul, norm_mul, hu, hu]

/-- A bijective linear map of lines that keeps the modulus of sections is an isometry. -/
theorem IsIsometry.of_norm_eq {S' S : SurfaceField I G} {Ψ :
    D.line S'.surface.orientation S'.connection →ₗ[ℂ] D.line S.surface.orientation S.connection}
    (hb : Function.Bijective Ψ)
    (hn : ∀ (s : D.line S'.surface.orientation S'.connection) F y F' y',
        ‖(Ψ s).1 F y‖ = ‖s.1 F' y'‖) : IsIsometry D Ψ := by
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle D S'
  exact ⟨Or.inl rfl, hb, fun s hs F y => (hn s F y F' y').trans (hs F' y')⟩

/-- An isometry of lines is a bijection. -/
theorem IsIsometry.bijective {S' S : SurfaceField I G} {σ : ℂ →+* ℂ}
    {Ψ : D.line S'.surface.orientation S'.connection →ₛₗ[σ] D.line S.surface.orientation
        S.connection} (h : IsIsometry D Ψ) : Function.Bijective Ψ :=
  h.2.1

/-- An isometry of lines keeps the modulus of every section. -/
theorem IsIsometry.norm_eq {S' S : SurfaceField I G} {σ : ℂ →+* ℂ}
    {Ψ : D.line S'.surface.orientation S'.connection →ₛₗ[σ] D.line S.surface.orientation
        S.connection} (h : IsIsometry D Ψ) (s : D.line S'.surface.orientation S'.connection) (F y)
    (F' : PrincipalBundle.connectionMaps D.connection S'.connection)
    (y' : SmoothFundamentalCycle S'.surface.orientation 2) :
    ‖(Ψ s).1 F y‖ = ‖s.1 F' y'‖ := by
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S'
  obtain ⟨c, rfl⟩ := hspan s
  have hc : ‖σ c‖ = ‖c‖ := by
    rcases h.1 with rfl | rfl
    · rfl
    · exact Complex.norm_conj c
  rw [LinearMap.map_smulₛₗ]
  show ‖σ c * (Ψ u).1 F y‖ = ‖c * u.1 F' y'‖
  rw [norm_mul, norm_mul, hc, h.2.2 u hu F y, hu F' y']

variable (D) in
/-- The reversal of the line of a field is an isometry. -/
theorem exists_isReversal (S : SurfaceField I G) :
    ∃ Φ, IsReversal D S Φ ∧ IsIsometry D Φ := by
  choose t ht using fun s : D.line S.reverse.surface.orientation S.reverse.connection =>
    D.exists_line_conj_of_eq (Orientation.neg_neg S.surface.orientation).symm s
  have key : ∀ (s : D.line S.reverse.surface.orientation S.reverse.connection) F (y :
      SmoothFundamentalCycle S.surface.orientation 2)
      (y' : SmoothFundamentalCycle S.reverse.surface.orientation 2),
      y'.chain = -y.chain → (t s).1 F y = conj (s.1 F y') := fun s F y y' h =>
    ht s F y' y (by rw [h, neg_neg])
  let Φ : D.line S.reverse.surface.orientation S.reverse.connection →ₛₗ[starRingEnd ℂ] D.line
      S.surface.orientation S.connection :=
    { toFun := t
      map_add' := fun s s' => Subtype.ext (funext fun F => funext fun y => by
        obtain ⟨y', hy'⟩ := y.exists_neg
        show (t (s + s')).1 F y = (t s).1 F y + (t s').1 F y
        rw [key _ F y y' hy', key _ F y y' hy', key _ F y y' hy']
        exact map_add (starRingEnd ℂ) _ _)
      map_smul' := fun a s => Subtype.ext (funext fun F => funext fun y => by
        obtain ⟨y', hy'⟩ := y.exists_neg
        show (t (a • s)).1 F y = conj a * (t s).1 F y
        rw [key _ F y y' hy', key _ F y y' hy']
        exact map_mul (starRingEnd ℂ) _ _) }
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D S
  obtain ⟨y₀', hy₀'⟩ := y₀.exists_neg
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D S.reverse
  have h0 : u.1 F₀ y₀' ≠ 0 := fun e => by simpa [e] using hu F₀ y₀'
  refine ⟨Φ, key, Or.inr rfl,
    ⟨fun s s' h => lineOf_ext_apply (F := F₀) (y := y₀') ?_, fun w => ?_⟩, fun s hs F y => ?_⟩
  · apply (starRingEnd ℂ).injective
    rw [← key s F₀ y₀ y₀' hy₀', ← key s' F₀ y₀ y₀' hy₀']
    exact congrArg (fun v : D.line S.surface.orientation S.connection => v.1 F₀ y₀) h
  · refine ⟨(conj (w.1 F₀ y₀) / u.1 F₀ y₀') • u, lineOf_ext_apply (F := F₀) (y := y₀) ?_⟩
    refine (key _ F₀ y₀ y₀' hy₀').trans ?_
    show conj (conj (w.1 F₀ y₀) / u.1 F₀ y₀' * u.1 F₀ y₀') = _
    rw [div_mul_cancel₀ _ h0, Complex.conj_conj]
  · obtain ⟨z, hz⟩ := y.exists_neg
    show ‖(t s).1 F y‖ = _
    rw [key s F y z hz, Complex.norm_conj]
    exact hs F z

/-- The reversal commutes with the maps of isomorphisms of fields. -/
theorem IsReversal.natural {S' S : SurfaceField I G} {h : S'.Iso S}
    {Ψ : D.line S'.surface.orientation S'.connection →ₗ[ℂ]
        D.line S.surface.orientation S.connection} {Ψr :
            D.line S'.reverse.surface.orientation S'.reverse.connection →ₗ[ℂ]
                D.line S.reverse.surface.orientation S.reverse.connection}
    {Φ : D.line S.reverse.surface.orientation S.reverse.connection →ₛₗ[starRingEnd ℂ] D.line
        S.surface.orientation S.connection}
    {Φ' : D.line S'.reverse.surface.orientation S'.reverse.connection →ₛₗ[starRingEnd ℂ] D.line
        S'.surface.orientation S'.connection}
    (hΦ : IsReversal D S Φ) (hΦ' : IsReversal D S' Φ') (hΨ : IsPushforwardOf D h Ψ)
    (hΨr : IsPushforwardOf D h.reverse Ψr) (s :
        D.line S'.reverse.surface.orientation S'.reverse.connection) :
    Φ (Ψr s) = Ψ (Φ' s) := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨y₁, -, hy₁⟩ := y.exists_eq_push h.base h.preserves
  obtain ⟨y', hy'⟩ := y.exists_neg
  obtain ⟨y₁', hy₁'⟩ := y₁.exists_neg
  refine lineOf_ext_apply (F := F) (y := y) ?_
  rw [hΦ (Ψr s) F y y' hy', hΨ.apply_eq h.mem_connectionMaps (Φ' s) F hy₁,
    hΦ' s _ y₁ y₁' hy₁']
  refine congrArg conj ?_
  exact hΨr.apply_eq (ψ := h.map) h.mem_connectionMaps s F
    (show y'.chain = pushChain h.base.contMDiff 2 y₁'.chain by rw [hy', hy₁', map_neg, hy₁])

variable (D) in
/-- The lines of the parts of a disjoint union have a product, a bilinear map to the line of the
union that induces a bijection from their tensor product and keeps unit vectors. -/
theorem exists_isUnionProduct {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (h : SurfaceField.IsUnion h₁ h₂) :
    ∃ μ, IsUnionProduct D h₁ h₂ μ ∧ Function.Bijective (TensorProduct.lift μ) ∧
      ∀ s₁ s₂, IsUnitVector D s₁ → IsUnitVector D s₂ → IsUnitVector D (μ s₁ s₂) := by
  obtain ⟨Φ, hΦ, hΦo⟩ := h.exists_diffeomorph
  choose t ht using fun (s₁ : D.line S₁.surface.orientation S₁.connection) (s₂ :
      D.line S₂.surface.orientation S₂.connection) =>
    D.exists_line_mul (o := S.surface.orientation) hΦ hΦo h₁.contMDiff_base h₂.contMDiff_base
      h₁.mem_connectionMaps h₂.mem_connectionMaps h₁.proj_map h₂.proj_map s₁ s₂
  have hext : ∀ (F : PrincipalBundle.connectionMaps D.connection S.connection)
      (y : SmoothFundamentalCycle S.surface.orientation 2), ∃ F₁ y₁ F₂ y₂,
      ∀ s₁ s₂, (t s₁ s₂).1 F y = s₁.1 F₁ y₁ * s₂.1 F₂ y₂ := fun F y => by
    obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.contMDiff_base h₂.contMDiff_base hΦo
    exact ⟨⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.mem_connectionMaps⟩, y₁,
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.mem_connectionMaps⟩, y₂,
      fun s₁ s₂ => ht s₁ s₂ F _ _ y y₁ y₂ rfl rfl hy⟩
  let μ : D.line S₁.surface.orientation S₁.connection →ₗ[ℂ]
      D.line S₂.surface.orientation S₂.connection →ₗ[ℂ]
          D.line S.surface.orientation S.connection := LinearMap.mk₂ ℂ t
    (fun a a' b => Subtype.ext (funext fun F => funext fun y => by
      obtain ⟨F₁, y₁, F₂, y₂, e⟩ := hext F y
      show (t (a + a') b).1 F y = (t a b).1 F y + (t a' b).1 F y
      simp only [e]
      exact add_mul _ _ _))
    (fun c a b => Subtype.ext (funext fun F => funext fun y => by
      obtain ⟨F₁, y₁, F₂, y₂, e⟩ := hext F y
      show (t (c • a) b).1 F y = c * (t a b).1 F y
      simp only [e]
      exact mul_assoc _ _ _))
    (fun a b b' => Subtype.ext (funext fun F => funext fun y => by
      obtain ⟨F₁, y₁, F₂, y₂, e⟩ := hext F y
      show (t a (b + b')).1 F y = (t a b).1 F y + (t a b').1 F y
      simp only [e]
      exact mul_add _ _ _))
    (fun c a b => Subtype.ext (funext fun F => funext fun y => by
      obtain ⟨F₁, y₁, F₂, y₂, e⟩ := hext F y
      show (t a (c • b)).1 F y = c * (t a b).1 F y
      simp only [e]
      exact mul_left_comm _ _ _))
  have hunit : ∀ s₁ s₂, IsUnitVector D s₁ → IsUnitVector D s₂ → IsUnitVector D (μ s₁ s₂) :=
    fun s₁ s₂ e₁ e₂ F y => by
      obtain ⟨F₁, y₁, F₂, y₂, e⟩ := hext F y
      show ‖(t s₁ s₂).1 F y‖ = 1
      rw [e, norm_mul, e₁, e₂, mul_one]
  suffices hb : Function.Bijective (TensorProduct.lift μ) from
    ⟨μ, ⟨h, fun s₁ s₂ F F₁ F₂ y y₁ y₂ => ht s₁ s₂ F F₁ F₂ y y₁ y₂⟩, hb, hunit⟩
  obtain ⟨u₁, hu₁, hspan₁⟩ := exists_isUnitVector D S₁
  obtain ⟨u₂, hu₂, hspan₂⟩ := exists_isUnitVector D S₂
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  have h0 : (μ u₁ u₂).1 F y ≠ 0 := fun e => by
    simpa [e] using hunit u₁ u₂ hu₁ hu₂ F y
  have hgen : ∀ x :
      D.line S₁.surface.orientation S₁.connection ⊗[ℂ] D.line S₂.surface.orientation S₂.connection,
          ∃ c : ℂ, x = c • u₁ ⊗ₜ u₂ := by
    intro x
    induction x with
    | zero => exact ⟨0, (zero_smul ℂ _).symm⟩
    | tmul a b =>
      obtain ⟨c₁, rfl⟩ := hspan₁ a
      obtain ⟨c₂, rfl⟩ := hspan₂ b
      exact ⟨c₁ * c₂, by rw [TensorProduct.smul_tmul_smul]⟩
    | add x x' hx hx' =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hx'
      exact ⟨c + c', (add_smul c c' _).symm⟩
  refine ⟨fun x x' e => ?_, fun w => ⟨(w.1 F y / (μ u₁ u₂).1 F y) • u₁ ⊗ₜ u₂, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hgen x
    obtain ⟨c', rfl⟩ := hgen x'
    rw [map_smul, map_smul, TensorProduct.lift.tmul] at e
    rw [mul_right_cancel₀ h0 (congrArg (fun v :
        D.line S.surface.orientation S.connection => v.1 F y) e)]
  · refine lineOf_ext_apply (F := F) (y := y) ?_
    rw [map_smul, TensorProduct.lift.tmul]
    exact div_mul_cancel₀ _ h0

/-- The product of a disjoint union commutes with the maps of isomorphisms of fields. -/
theorem IsUnionProduct.natural {S₁ S₂ S S₁' S₂' S' : SurfaceField I G} {h₁ : S₁.Hom S}
    {h₂ : S₂.Hom S} {h₁' : S₁'.Hom S'} {h₂' : S₂'.Hom S'}
    {g : S'.Iso S}
    {g₁ : S₁'.Iso S₁} {g₂ : S₂'.Iso S₂} (e₁ : g.map ∘ h₁'.map = h₁.map ∘ g₁.map)
    (e₂ : g.map ∘ h₂'.map = h₂.map ∘ g₂.map)
    {μ : D.line S₁.surface.orientation S₁.connection →ₗ[ℂ]
        D.line S₂.surface.orientation S₂.connection →ₗ[ℂ] D.line S.surface.orientation S.connection}
    {μ' : D.line S₁'.surface.orientation S₁'.connection →ₗ[ℂ]
        D.line S₂'.surface.orientation S₂'.connection →ₗ[ℂ]
            D.line S'.surface.orientation S'.connection}
    {Ψ : D.line S'.surface.orientation S'.connection →ₗ[ℂ]
        D.line S.surface.orientation S.connection} {Ψ₁ :
            D.line S₁'.surface.orientation S₁'.connection →ₗ[ℂ]
                D.line S₁.surface.orientation S₁.connection}
    {Ψ₂ : D.line S₂'.surface.orientation S₂'.connection →ₗ[ℂ]
        D.line S₂.surface.orientation S₂.connection}
    (hμ : IsUnionProduct D h₁ h₂ μ) (hμ' : IsUnionProduct D h₁' h₂' μ')
    (hΨ : IsPushforwardOf D g Ψ) (hΨ₁ : IsPushforwardOf D g₁ Ψ₁) (hΨ₂ : IsPushforwardOf D g₂ Ψ₂)
    (s₁ : D.line S₁'.surface.orientation S₁'.connection) (s₂ :
        D.line S₂'.surface.orientation S₂'.connection) : μ (Ψ₁ s₁) (Ψ₂ s₂) = Ψ (μ' s₁ s₂) := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨Φ, hΦ, hΦo⟩ := hμ.1.exists_diffeomorph
  obtain ⟨Φ', hΦ', hΦo'⟩ := hμ'.1.exists_diffeomorph
  obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.contMDiff_base h₂.contMDiff_base hΦo
  obtain ⟨y₁', -, hy₁⟩ := y₁.exists_eq_push g₁.base g₁.preserves
  obtain ⟨y₂', -, hy₂⟩ := y₂.exists_eq_push g₂.base g₂.preserves
  obtain ⟨y', hy'⟩ :=
    y₁'.exists_join hΦ' h₁'.contMDiff_base h₂'.contMDiff_base hΦo' y₂'
  have b₁ : ∀ x, g.base (h₁'.base x) = h₁.base (g₁.base x) := fun x => by
    obtain ⟨q, rfl⟩ := S₁'.bundle.surjective_proj x
    rw [← h₁'.proj_map, ← g.proj_map, ← g₁.proj_map, ← h₁.proj_map]
    exact congrArg S.bundle.proj (congrFun e₁ q)
  have b₂ : ∀ x, g.base (h₂'.base x) = h₂.base (g₂.base x) := fun x => by
    obtain ⟨q, rfl⟩ := S₂'.bundle.surjective_proj x
    rw [← h₂'.proj_map, ← g.proj_map, ← g₂.proj_map, ← h₂.proj_map]
    exact congrArg S.bundle.proj (congrFun e₂ q)
  refine lineOf_ext_apply (F := F) (y := y) ?_
  rw [hμ.2 _ _ F ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.mem_connectionMaps⟩
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.mem_connectionMaps⟩ y y₁ y₂ rfl rfl hy,
    hΨ.apply_eq g.mem_connectionMaps _ F (y' := y') (by
      rw [hy, hy₁, hy₂, hy', map_add, pushChain_pushChain, pushChain_pushChain,
        pushChain_pushChain, pushChain_pushChain]
      exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (b₁ x).symm) 2 _)
        (pushChain_congr _ _ (fun x => (b₂ x).symm) 2 _)),
    hΨ₁.apply_eq g₁.mem_connectionMaps _ _ hy₁, hΨ₂.apply_eq g₂.mem_connectionMaps _ _ hy₂]
  refine (hμ'.2 s₁ s₂ _ ⟨_, _⟩ ⟨_, _⟩ y' y₁' y₂' ?_ ?_ hy').symm
  · exact funext fun q => congrArg F.1 (congrFun e₁ q).symm
  · exact funext fun q => congrArg F.1 (congrFun e₂ q).symm

variable (D) in
/-- The line of the empty surface is `ℂ`, by evaluation. -/
theorem exists_lineEquiv_of_isEmpty {S : SurfaceField I G} (hS : IsEmpty S.surface.carrier) :
    ∃ e : D.line S.surface.orientation S.connection ≃ₗ[ℂ] ℂ, ∀ s F y, s.1 F y = e s := by
  have hQ : IsEmpty S.bundle.E := ⟨fun q => hS.false (S.bundle.proj q)⟩
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D S
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D S
  have h0 : u.1 F₀ y₀ ≠ 0 := fun e => by simpa [e] using hu F₀ y₀
  let ev : D.line S.surface.orientation S.connection →ₗ[ℂ] ℂ :=
    { toFun := fun s => s.1 F₀ y₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective ev ⟨fun s t h => lineOf_ext_apply h,
    fun z => ⟨(z / u.1 F₀ y₀) • u, div_mul_cancel₀ z h0⟩⟩, fun s F y => ?_⟩
  rw [show F = F₀ from Subtype.ext (funext fun q => isEmptyElim q),
    show y = y₀ from SmoothFundamentalCycle.chain_injective
      ((smoothChain_eq_zero _).trans (smoothChain_eq_zero _).symm)]
  rfl

section Trace

variable {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Every fundamental cycle of the boundary of a cut splits along the old boundary and the two
copies of the surface. -/
theorem exists_cut_cycle_split
    (y : SmoothFundamentalCycle C.cut.boundary.surface.orientation 2) :
    ∃ (y₀ : SmoothFundamentalCycle W.boundary.surface.orientation 2)
      (y₁ y₂ : SmoothFundamentalCycle S.surface.orientation 2),
      y.chain = pushChain C.old.contMDiff_base 2 y₀.chain +
        pushChain C.plus.contMDiff_base 2 y₁.chain - pushChain C.minus.contMDiff_base 2 y₂.chain := by
  obtain ⟨Φ, hΦ, hΦo⟩ := C.exists_diffeomorph_boundary
  obtain ⟨y₀, y₁, y₂, hy⟩ := y.exists_split₃ hΦ C.old.contMDiff_base C.plus.contMDiff_base
    C.minus.contMDiff_base hΦo
  refine ⟨y₀, y₁, ⟨-y₂.chain, by
    have h := y₂.isFundamentalCycle.neg_orientation
    rwa [Orientation.neg_neg, ← map_neg] at h⟩, hy.trans ?_⟩
  rw [map_neg, sub_neg_eq_add]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Fundamental cycles of the old boundary and of the surface give one of the boundary of a
cut. -/
theorem exists_cut_cycle_join
    (y₀ : SmoothFundamentalCycle W.boundary.surface.orientation 2)
    (y₁ y₂ : SmoothFundamentalCycle S.surface.orientation 2) :
    ∃ y : SmoothFundamentalCycle C.cut.boundary.surface.orientation 2,
      y.chain = pushChain C.old.contMDiff_base 2 y₀.chain +
        pushChain C.plus.contMDiff_base 2 y₁.chain - pushChain C.minus.contMDiff_base 2 y₂.chain := by
  obtain ⟨Φ, hΦ, hΦo⟩ := C.exists_diffeomorph_boundary
  obtain ⟨y₂', hy₂'⟩ := y₂.exists_neg
  obtain ⟨y, hy⟩ := y₀.exists_join₃ hΦ C.old.contMDiff_base C.plus.contMDiff_base
    C.minus.contMDiff_base hΦo y₁ y₂'
  exact ⟨y, hy.trans (by rw [hy₂', map_neg, sub_eq_add_neg])⟩

/-- Three sections give a section of the line of the boundary of a cut with the product of their
values, the last one conjugated, at split cycles. -/
theorem exists_cut_section (a : D.line W.boundary.surface.orientation W.boundary.connection) (b c :
    D.line S.surface.orientation S.connection) :
    ∃ s : D.line C.cut.boundary.surface.orientation C.cut.boundary.connection,
      ∀ (F : PrincipalBundle.connectionMaps D.connection C.cut.boundary.connection)
        (F₀ : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
        (F₁ F₂ : PrincipalBundle.connectionMaps D.connection S.connection)
        (y : SmoothFundamentalCycle C.cut.boundary.surface.orientation 2)
        (y₀ : SmoothFundamentalCycle W.boundary.surface.orientation 2)
        (y₁ y₂ : SmoothFundamentalCycle S.surface.orientation 2),
        F.1 = Sum.elim F₀.1 (Sum.elim F₁.1 F₂.1) ∘ (cutBoundary C).symm →
        y.chain = pushChain C.old.contMDiff_base 2 y₀.chain +
            pushChain C.plus.contMDiff_base 2 y₁.chain -
            pushChain C.minus.contMDiff_base 2 y₂.chain →
          s.1 F y = a.1 F₀ y₀ * b.1 F₁ y₁ * conj (c.1 F₂ y₂) := by
  obtain ⟨Φ, hΦ, hΦo⟩ := C.exists_diffeomorph_boundary
  obtain ⟨c', hc'⟩ := D.exists_line_conj c
  obtain ⟨s, hs⟩ := D.exists_line_mul₃ (o := C.cut.boundary.surface.orientation) hΦ hΦo
    C.old.contMDiff_base C.plus.contMDiff_base C.minus.contMDiff_base C.old.mem_connectionMaps
    C.plus.mem_connectionMaps C.minus.mem_connectionMaps C.old.proj_map C.plus.proj_map
    C.minus.proj_map a b c'
  refine ⟨s, fun F F₀ F₁ F₂ y y₀ y₁ y₂ h hy => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := (eq_cutBoundary_iff C).1 h
  obtain ⟨y₂', hy₂'⟩ := y₂.exists_neg
  rw [hs F F₀ F₁ F₂ y y₀ y₁ y₂' h₀ h₁ h₂ (by rw [hy, hy₂', map_neg, sub_eq_add_neg]),
    hc' F₂ y₂ y₂' hy₂']

variable (D) in
/-- The trace of a cut exists and is unique. -/
theorem existsUnique_isGluingTrace : ∃! Tr, IsGluingTrace D C Tr := by
  obtain ⟨u₀, hu₀, hspan₀⟩ := exists_isUnitVector D W.boundary
  obtain ⟨v, hv, hspan⟩ := exists_isUnitVector D S
  obtain ⟨s₀, hs₀⟩ := exists_cut_section C u₀ v v
  obtain ⟨⟨G₀⟩, ⟨z₀⟩⟩ := exists_classifying_cycle D C.cut.boundary
  have hsplit : ∀ (F : PrincipalBundle.connectionMaps D.connection C.cut.boundary.connection)
      (y : SmoothFundamentalCycle C.cut.boundary.surface.orientation 2),
      ∃ (F₀ : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
        (F₁ F₂ : PrincipalBundle.connectionMaps D.connection S.connection) (y₀ : _) (y₁ y₂ : _),
        F.1 = Sum.elim F₀.1 (Sum.elim F₁.1 F₂.1) ∘ (cutBoundary C).symm ∧
        y.chain = pushChain C.old.contMDiff_base 2
            (y₀ : SmoothFundamentalCycle W.boundary.surface.orientation 2).chain +
          pushChain C.plus.contMDiff_base 2
            (y₁ : SmoothFundamentalCycle S.surface.orientation 2).chain -
          pushChain C.minus.contMDiff_base 2
            (y₂ : SmoothFundamentalCycle S.surface.orientation 2).chain := fun F y => by
    obtain ⟨y₀, y₁, y₂, hy⟩ := exists_cut_cycle_split C y
    exact ⟨⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.old.mem_connectionMaps⟩,
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.plus.mem_connectionMaps⟩,
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.minus.mem_connectionMaps⟩,
      y₀, y₁, y₂, (eq_cutBoundary_iff C).2 ⟨rfl, rfl, rfl⟩, hy⟩
  have h0 : s₀.1 G₀ z₀ ≠ 0 := fun e => by
    obtain ⟨F₀, F₁, F₂, y₀, y₁, y₂, he, hy⟩ := hsplit G₀ z₀
    have := congrArg (‖·‖) (hs₀ G₀ F₀ F₁ F₂ z₀ y₀ y₁ y₂ he hy)
    simp [e, hu₀ F₀ y₀, hv F₁ y₁, hv F₂ y₂] at this
  let Tr : D.line C.cut.boundary.surface.orientation C.cut.boundary.connection →ₗ[ℂ]
      D.line W.boundary.surface.orientation W.boundary.connection :=
    { toFun := fun t => (t.1 G₀ z₀ / s₀.1 G₀ z₀) • u₀
      map_add' := fun t t' => by
        show ((t.1 G₀ z₀ + t'.1 G₀ z₀) / s₀.1 G₀ z₀) • u₀ = _
        rw [add_div, add_smul]
      map_smul' := fun a t => by
        show (a * t.1 G₀ z₀ / s₀.1 G₀ z₀) • u₀ = a • (_ • u₀)
        rw [mul_div_assoc, mul_smul] }
  refine ⟨Tr, fun a b c s hs F₀ y₀ F y => ?_, fun Tr' hTr' => LinearMap.ext fun t => ?_⟩
  · obtain ⟨α, rfl⟩ := hspan₀ a
    obtain ⟨β, rfl⟩ := hspan b
    obtain ⟨γ, rfl⟩ := hspan c
    have hval : s.1 G₀ z₀ = α * β * conj γ * s₀.1 G₀ z₀ := by
      obtain ⟨F₀', F₁, F₂, z₁, y₁, y₂, he, hy⟩ := hsplit G₀ z₀
      rw [hs G₀ F₀' F₁ F₂ z₀ z₁ y₁ y₂ he hy, hs₀ G₀ F₀' F₁ F₂ z₀ z₁ y₁ y₂ he hy]
      show α * u₀.1 F₀' z₁ * (β * v.1 F₁ y₁) * conj (γ * v.1 F₂ y₂) = _
      rw [map_mul]
      ring
    show s.1 G₀ z₀ / s₀.1 G₀ z₀ * u₀.1 F₀ y₀ =
      β * v.1 F y * conj (γ * v.1 F y) * (α * u₀.1 F₀ y₀)
    rw [hval, mul_div_cancel_right₀ _ h0, map_mul, mul_mul_mul_comm β, mul_conj_eq_one (hv F y)]
    ring
  · have ht : t = (t.1 G₀ z₀ / s₀.1 G₀ z₀) • s₀ :=
      lineOf_ext_apply (div_mul_cancel₀ _ h0).symm
    obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D W.boundary
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    have h1 : Tr' s₀ = u₀ := lineOf_ext_apply (F := F₀) (y := y₀) (by
      rw [hTr' u₀ v v s₀ hs₀ F₀ y₀ F y, mul_conj_eq_one (hv F y), one_mul])
    conv_lhs => rw [ht, map_smul, h1]
    rfl

end Trace

end ChernSimons
