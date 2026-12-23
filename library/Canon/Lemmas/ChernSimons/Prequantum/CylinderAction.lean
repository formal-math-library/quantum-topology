/-
The parallel transport along a path of connections is the action of a cylinder.
-/
import Canon.Lemmas.ChernSimons.FieldActions
import Canon.Lemmas.ChernSimons.Prequantum.CylinderField
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.FurtherNotions.ClassicalLine

/-!
# The action of a cylinder

A smooth path `γ` of connections on a bundle over a closed oriented surface `Σ` is a connection on
the cylinder `[0, 1] × Σ`.  Its exponentiated action is an element of `L_{γ 1} ⊗ conj L_{γ 0}`, the
line of linear maps from `L_{γ 0}` to `L_{γ 1}`.  This linear map is the parallel transport along
the path: it is how Freed defines the connection on the Chern–Simons lines.

## Main result

* `ChernSimons.isTransport_iff_isActionOf`: the transport is the action of the cylinder.
-/

open Bundle MulOpposite Set Manifold ComplexConjugate
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

open UniversalData SurfaceBundle
open BordismB.CircleProduct (cylinderBend)
open FurtherNotions.ClassicalLine (lineInner lineInner_eq)

/-- Three-cycles of the product of a line with a closed surface bound. -/
theorem exists_chainBoundary_eq_line {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    {z : SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Y) 3 →₀ ℤ} (hz : chainBoundary 2 z = 0) :
    ∃ v, chainBoundary 3 v = z := by
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun w : ℝ × (ℝ × Y) => (w.1 * w.2.1, w.2.2) :=
    (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hi : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_surface
    (pushChain (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ)) 3 z)
    (by rw [chainBoundary_pushChain, hz, map_zero])
  have h := chainBoundary_pushChain_crossOne_three hG z
  rw [hz, map_zero, map_zero, add_zero, pushChain_eq_self _ (fun x => by simp)] at h
  refine ⟨pushChain hG 4 (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) z) +
    pushChain hi 4 v, ?_⟩
  rw [map_add, h, chainBoundary_pushChain, hv, pushChain_pushChain,
    pushChain_congr _ (hi.comp contMDiff_snd) (fun x => by simp), sub_add_cancel]

/-- The inclusion of the cylinder in the product of a line with the surface. -/
def lineMap (M : BordismB.ClosedOrientedManifold 2) (x : (cylinderBend M).carrier) :
    ℝ × M.carrier :=
  ((BordismB.cylinderDiffeomorph M x).1, (BordismB.cylinderDiffeomorph M x).2)

/-- It is smooth. -/
theorem contMDiff_lineMap (M : BordismB.ClosedOrientedManifold 2) :
    ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (lineMap M) :=
  ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd).comp
    (BordismB.cylinderDiffeomorph M).contMDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {γ : ℝ → P.Connection}

/-- Chains of the product of a line with a closed surface that have the same boundary have the same
phase. -/
theorem cochainPhase_eq_of_chainBoundary_eq {k : ℝ × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    {c c' : SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × P.surface.carrier) 3 →₀ ℤ}
    (h : chainBoundary 2 c = chainBoundary 2 c') :
    D.cochainPhase (pushChain hk 3 c) = D.cochainPhase (pushChain hk 3 c') := by
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_line (z := c - c') (by rw [map_sub, h, sub_self])
  have e := cochain_boundary_eq_zero D.cochain_mod_boundary hk (D.pullback_chernWeilForm_line k) v
  rw [chainBoundary_pushChain, hv, map_sub, map_sub, sub_eq_zero] at e
  rw [cochainPhase_eq, cochainPhase_eq, e]

/-- A classifying family of the path restricts to a classifying map of its connection on the
cylinder. -/
theorem mem_connectionMaps_cylinderConnection {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : P.IsClassifyingFamily D γ K) :
    (fun w : Icc (0 : ℝ) 1 × P.bundle.E => K (w.1, w.2) : P.cylinderBundle.E → D.bundle.E) ∈
      PrincipalBundle.connectionMaps D.connection (cylinderConnection γ) := by
  have h := IsFamilyMap.reparam (D := D) (IX := 𝓘(ℝ, ℝ)) hK (r := fun t : Icc (0 : ℝ) 1 => (t : ℝ))
    contMDiff_subtypeVal_Icc
  exact ⟨h.1, fun g w => h.2.1 g w.1 w.2, h.2.2⟩

/-- The value of the action of the cylinder at a classifying family of the path. -/
theorem IsActionOf.apply_cylinder {hγ : P.IsSmoothFamily γ}
    {s : D.line (cylinderField hγ).boundary.surface.orientation
      (cylinderField hγ).boundary.connection} (hs : IsActionOf D (cylinderField hγ) s)
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    {k : ℝ × P.surface.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    {y : SmoothFundamentalCycle P.surface.orientation 2}
    {z : SmoothFundamentalCycle (cylinderField hγ).boundary.surface.orientation 2}
    (hz : z.chain = pushChain (topEnd hγ).contMDiff_base 2 y.chain -
      pushChain (bottomEnd hγ).contMDiff_base 2 y.chain) :
    s.1 ⟨_, PrincipalBundle.comp_mem_connectionMaps (mem_connectionMaps_cylinderConnection hK)
        (cylinderField hγ).mem_connectionMaps⟩ z =
      D.productPhase hk (Finsupp.single (segmentPath 0 1) 1) y.chain := by
  obtain ⟨x, hx⟩ := z.exists_chainBoundary_eq_push (cylinderField hγ).contMDiff_incl
    (cylinderField hγ).isBoundary
  rw [hs ⟨_, mem_connectionMaps_cylinderConnection hK⟩ _ x z (k ∘ lineMap P.surface)
    (hk.comp (contMDiff_lineMap _)) rfl hx fun w => ?_]
  · have h01 : segmentPath 0 1 = SmoothSimplex.unitPath :=
      Subtype.ext (funext fun x => by simp [segmentPath, SmoothSimplex.map_apply])
    have hc := chainBoundary_pushChain_crossOne_two (J := 𝓡 2) (N := P.surface.carrier)
      (K := 𝓘(ℝ, ℝ).prod (𝓡 2)) (G := id) contMDiff_id y.chainBoundary_eq_zero
    rw [pushChain_eq_self _ fun _ => rfl] at hc
    rw [← pushChain_pushChain (contMDiff_lineMap _) hk, h01]
    refine cochainPhase_eq_of_chainBoundary_eq hk ?_
    rw [hc, chainBoundary_pushChain, hx, hz, map_sub, map_sub, pushChain_pushChain,
      pushChain_pushChain, pushChain_pushChain, pushChain_pushChain]
    exact congrArg₂ (· - ·)
      (pushChain_congr _ _ (fun p => congrArg
        (fun w : Icc (0 : ℝ) 1 × P.surface.carrier => ((w.1 : ℝ), w.2))
        (BordismB.CircleProduct.cylinder_ends P.surface p).1) _ _)
      (pushChain_congr _ _ (fun p => congrArg
        (fun w : Icc (0 : ℝ) 1 × P.surface.carrier => ((w.1 : ℝ), w.2))
        (BordismB.CircleProduct.cylinder_ends P.surface p).2) _ _)
  · exact (congrArg (fun v : Icc (0 : ℝ) 1 × P.surface.carrier => k (v.1, v.2))
      ((BordismB.cylinderDiffeomorph P.surface).apply_symm_apply _)).trans (hkK _ _)

/-- **The parallel transport along a path of connections is the action of the cylinder.** The line
of the boundary of `[0, 1] × Σ` is `L_{γ 1} ⊗ conj L_{γ 0}` by the product `μ` of a disjoint union
and the reversal `Φ` of orientation, and an element `a ⊗ conj b'` of it is the linear map
`ρ ↦ ⟨b', ρ⟩ a` from `L_{γ 0}` to `L_{γ 1}`. A linear map is the transport along `γ` exactly when it
is the exponentiated action of the connection of `γ` on the cylinder. -/
theorem isTransport_iff_isActionOf (hγ : P.IsSmoothFamily γ)
    {μ : D.line (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection →ₗ[ℂ]
      D.line (P.field (γ 0)).reverse.surface.orientation (P.field (γ 0)).reverse.connection →ₗ[ℂ]
        D.line (cylinderField hγ).boundary.surface.orientation
          (cylinderField hγ).boundary.connection}
    (hμ : IsUnionProduct D (topEnd hγ) (bottomEnd hγ) μ)
    {Φ : D.line (P.field (γ 0)).reverse.surface.orientation
      (P.field (γ 0)).reverse.connection →ₛₗ[starRingEnd ℂ]
        D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection}
    (hΦ : IsReversal D (P.field (γ 0)) Φ)
    {T : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ]
      D.line (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection} :
    IsTransport D P γ 0 1 T ↔ ∃ a b, IsActionOf D (cylinderField hγ) (μ a b) ∧
      ∀ ρ, T ρ = lineInner D (P.field (γ 0)) (Φ b) ρ • a := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hγ
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ 0))
  obtain ⟨y', hy'⟩ := y.exists_neg
  obtain ⟨z, hz⟩ := y.exists_sum y'
  let F₁ : PrincipalBundle.connectionMaps D.connection (γ 1).1 := ⟨_, IsFamilyMap.slice hK 1⟩
  let F₀ : PrincipalBundle.connectionMaps D.connection (γ 0).1 := ⟨_, IsFamilyMap.slice hK 0⟩
  have hact : ∀ s, IsActionOf D (cylinderField hγ) s → _ := fun s hs =>
    hs.apply_cylinder hK hk hkK (y := y) (z := z)
      (by rw [hz, hy', map_neg]; exact (sub_eq_add_neg _ _).symm)
  have hmul : ∀ a b, (μ a b).1 _ z = a.1 F₁ y * b.1 F₀ y' := fun a b =>
    hμ.2 a b ⟨_, PrincipalBundle.comp_mem_connectionMaps (mem_connectionMaps_cylinderConnection hK)
        (cylinderField hγ).mem_connectionMaps⟩ F₁ F₀ z y y' rfl rfl hz
  have hconj : ∀ b, (Φ b).1 F₀ y = conj (b.1 F₀ y') := fun b => hΦ b F₀ y y' hy'
  constructor
  · rintro ⟨-, hT⟩
    have hT' : ∀ ρ, (T ρ).1 F₁ y = _ := fun ρ =>
      hT ρ K k hk hK hkK F₀ F₁ (fun _ => rfl) (fun _ => rfl) y
    obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field (γ 0)).reverse
    obtain ⟨s, hs, -⟩ := exists_isActionOf D (cylinderField hγ)
    have h1 := mul_conj_eq_one (hu F₀ y')
    refine ⟨T (Φ u), u, ?_, fun ρ => lineOf_ext_apply (F := F₁) (y := y) ?_⟩
    · convert hs
      refine lineOf_ext_apply ((hmul _ u).trans (Eq.trans ?_ (hact s hs).symm))
      rw [hT', hconj]
      linear_combination D.productPhase hk (Finsupp.single (segmentPath 0 1) 1) y.chain * h1
    · refine (hT' ρ).trans (Eq.trans ?_ (congrArg₂ (· * ·)
        (lineInner_eq D _ (Φ u) ρ F₀ y).symm (hT' (Φ u)).symm))
      rw [hconj, Complex.conj_conj]
      linear_combination
        -D.productPhase hk (Finsupp.single (segmentPath 0 1) 1) y.chain * ρ.1 F₀ y * h1
  · rintro ⟨a, b, hab, hT⟩
    refine isTransport_of_apply_eq hγ hK hk hkK (y := y) fun ρ => ?_
    have h := (hmul a b).symm.trans (hact _ hab)
    rw [hT ρ]
    refine (congrArg (· * a.1 F₁ y) (lineInner_eq D _ (Φ b) ρ F₀ y)).trans ?_
    rw [hconj, Complex.conj_conj]
    linear_combination ρ.1 F₀ y * h

end ChernSimons
