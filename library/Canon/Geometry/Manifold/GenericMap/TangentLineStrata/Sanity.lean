import Canon.Geometry.Manifold.GenericMap.TangentLineStrata
import Canon.Lemmas.Geometry.Manifold.FoldJet

/-!
# Tests for the tangent-line stratification of the double-fold stratum

* For models of equal dimension the two parts are the two parts of `Manifold.doubleFoldStratum`,
  which splits the double-fold stratum by the image lines of the differentials.
* Two folds of the plane crossing at a common critical value lie in the part of distinct lines,
  two tangent folds in the part of equal lines; the lines are computed.
* A fold with a regular jet, and two points of one fold curve (different targets), lie in neither
  part.
* On the stratum the two images are lines, and the two parts partition the stratum.
-/

noncomputable section

namespace Manifold

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- For models of equal dimension (the source has a surface and the plane) each part of the
tangent-line stratification is the part of `doubleFoldStratum` with the same label: every fold jet
lies in `S₁^{(2),0}`, and the image `dσ(C)` of the kernel `C` of the map (1.6) is the whole image
line `im dσ`, by which `doubleFoldStratum` splits. -/
theorem tangentLineStratification_eq_doubleFoldStratum
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (b : Bool) :
    MultijetSpace.tangentLineStratification I I' M N b = doubleFoldStratum I I' b := by
  ext p
  constructor
  · rintro ⟨⟨hS, hc⟩, hb⟩
    refine ⟨fun i => (hS i).2, hc, ?_⟩
    rw [← (JetSpace.map_tangentLine_eq_range hdim (hS 0)).2.2,
      ← (JetSpace.map_tangentLine_eq_range hdim (hS 1)).2.2]
    exact hb
  · rintro ⟨hS, hc, hb⟩
    have hS' : ∀ i, Function.Surjective (JetSpace.normalMap (p.1 i)) ∧
        p.1 i ∈ JetSpace.boardmanStratum 1 0 := fun i =>
      ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum hdim (hS i), hS i⟩
    refine ⟨⟨hS', hc⟩, ?_⟩
    rw [(JetSpace.map_tangentLine_eq_range hdim (hS' 0)).2.2,
      (JetSpace.map_tangentLine_eq_range hdim (hS' 1)).2.2]
    exact hb

/-- The two parts are disjoint and their union is the double-fold stratum
`S₁,₀×₁,₀ = [(S₁^{(2),0} ∩ S₁,₀) × (S₁^{(2),0} ∩ S₁,₀)] ∩ β⁻¹(Δ_N)`. -/
theorem tangentLineStratification_true_union_false :
    MultijetSpace.tangentLineStratification I I' M N true ∪
        MultijetSpace.tangentLineStratification I I' M N false =
      MultijetSpace.doubleFoldLineLocus I I' M N ∧
    Disjoint (MultijetSpace.tangentLineStratification I I' M N true)
      (MultijetSpace.tangentLineStratification I I' M N false) := by
  refine ⟨?_, Set.disjoint_left.2 fun p h₁ h₂ => ?_⟩
  · ext p
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hl : (JetSpace.tangentLine (p.1 0)).map
          (JetSpace.differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
        (JetSpace.tangentLine (p.1 1)).map
          (JetSpace.differential one_le_two (p.1 1) : E →ₗ[ℝ] E')
      · exact Or.inl ⟨h, iff_of_true hl rfl⟩
      · exact Or.inr ⟨h, iff_of_false hl Bool.false_ne_true⟩
  · exact Bool.false_ne_true (h₂.2.1 (h₁.2.2 rfl))

/-- On the double-fold stratum of a surface into a surface (models of dimension `2`) the two
images `dσ₁(C₁)`, `dσ₂(C₂)` are lines. -/
theorem finrank_map_tangentLine_of_mem_tangentLineStratification (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) {b : Bool} {p : MultijetSpace I I' M N fun _ : Fin 2 => 2}
    (hp : p ∈ MultijetSpace.tangentLineStratification I I' M N b) (i : Fin 2) :
    Module.finrank ℝ ((JetSpace.tangentLine (p.1 i)).map
      (JetSpace.differential one_le_two (p.1 i) : E →ₗ[ℝ] E')) = 1 := by
  obtain ⟨hC, hCK, -⟩ := JetSpace.map_tangentLine_eq_range (hE.trans hE'.symm) (hp.1.1 i)
  have hmap : Module.finrank ℝ ((JetSpace.tangentLine (p.1 i)).map
      (JetSpace.differential one_le_two (p.1 i) : E →ₗ[ℝ] E')) =
      Module.finrank ℝ (JetSpace.tangentLine (p.1 i)) := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hCK x x.2 hx)
  omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A vector `v` with `D²σ(v, u) ∈ im dσ` for all `u ∈ ker dσ` lies in the kernel `C` of the map
(1.6) of the `2`-jet `σ`. -/
theorem mem_tangentLine_of_forall_mem_range (σ : JetSpace I I' M N 2) (v : E)
    (h : ∀ u ∈ JetSpace.kernel one_le_two σ, JetSpace.iteratedDerivative 2 le_rfl σ ![v, u] ∈
      LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E')) :
    v ∈ JetSpace.tangentLine σ := by
  simpa only [JetSpace.tangentLine, JetSpace.normalMap, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.mk₂_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Subtype.forall] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- For a smooth map `f` between normed spaces, a vector `v` with `D²f_a(v, u) ∈ im df_a` for all
`u` lies in the kernel `C` of the map (1.6) of the `2`-jet of `f` at `a`. -/
theorem mem_tangentLine_jet_two (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a v : E)
    (h : ∀ u, iteratedFDeriv ℝ 2 f a ![v, u] ∈ LinearMap.range (fderiv ℝ f a : E →ₗ[ℝ] E')) :
    v ∈ JetSpace.tangentLine (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a) := by
  refine mem_tangentLine_of_forall_mem_range _ _ _ _ fun u _ => ?_
  rw [iteratedDerivative_jet_two, differential_jet_two]
  exact h u

/-- For models of dimension `2`, the kernel `C` of the map (1.6) of a fold jet is the line spanned
by any of its nonzero vectors. -/
theorem tangentLine_eq_span_of_mem (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    {σ : JetSpace I I' M N 2} (hσ : σ ∈ JetSpace.boardmanStratum 1 0) {v : E} (hv : v ≠ 0)
    (h : v ∈ JetSpace.tangentLine σ) : JetSpace.tangentLine σ = Submodule.span ℝ {v} := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ E' := hE.trans hE'.symm
  have hC := (JetSpace.map_tangentLine_eq_range hdim
    ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum hdim hσ, hσ⟩).1
  refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h) ?_).symm
  rw [finrank_span_singleton hv]
  omega

/-- The image of the line `ℝ (1, 0)` under `(u, w) ↦ (u, 0)` is `ℝ (1, 0)`. -/
theorem map_span_fst_prod_zero :
    (Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}).map
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
  rw [Submodule.map_span, Set.image_singleton]
  simp

/-- The image of the line `ℝ (1, 0)` under `(u, w) ↦ (0, u)` is `ℝ (0, 1)`. -/
theorem map_span_zero_prod_fst :
    (Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}).map
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  rw [Submodule.map_span, Set.image_singleton]
  simp

/-- The lines `ℝ (1, 0)` and `ℝ (0, 1)` of the plane are different. -/
theorem span_one_zero_ne_span_zero_one :
    Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ≠ Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  intro h
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have := congrArg Prod.fst hc
  simp at this

/-- Two folds of the plane with the common critical value `0` whose fold curves cross in the
target: the `2`-jets of `(x, y) ↦ (x, y²)` at `(0, 0)` and of `(x, y) ↦ (y², x - 1)` at `(1, 0)`. -/
def foldCrossPair :
    MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2 :=
  ⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (0, 0),
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
      ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
    by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩

/-- Two folds of the plane with the common critical value `0` whose fold curves are tangent in the
target: the `2`-jets of `(x, y) ↦ (x, y²)` at `(0, 0)` and of `(x, y) ↦ (x - 1, y²)` at `(1, 0)`. -/
def foldTangentPair :
    MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2 :=
  ⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (0, 0),
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
      ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
    by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩

/-- Two points `(0, 0)` and `(1, 0)` of the fold curve of `(x, y) ↦ (x, y²)`, with their `2`-jets:
the critical values `(0, 0)` and `(1, 0)` differ. -/
def foldCurvePair :
    MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2 :=
  ⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (0, 0),
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
    by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩

/-- A fold and a regular point of the plane with the common value `0`: the `2`-jets of
`(x, y) ↦ (x, y²)` at `(0, 0)` and of the translation `(x, y) ↦ (x - 1, y)` at `(1, 0)`. -/
def foldRegularPair :
    MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2 :=
  ⟨![jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (0, 0),
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2),
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)],
    by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [jet, JetSpace.ends, Prod.ext_iff]⟩

/-- The vector `(1, 0)` lies in the kernel `C` of the map (1.6) of the `2`-jet of
`(x, y) ↦ (x, y²)` at a point `(t, 0)` of its fold curve. -/
theorem one_zero_mem_tangentLine_fst_snd_sq (t : ℝ) :
    ((1 : ℝ), (0 : ℝ)) ∈ JetSpace.tangentLine (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2), (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (t, 0)) := by
  refine mem_tangentLine_jet_two _ _ _ fun u => ?_
  rw [ContMDiffMap.coeFn_mk, iteratedFDeriv_two_fst_snd_sq]
  have h0 : ((0 : ℝ), 2 * ((1 : ℝ), (0 : ℝ)).2 * u.2) = 0 := by simp
  rw [h0]
  exact zero_mem _

/-- The vector `(1, 0)` lies in the kernel `C` of the map (1.6) of the `2`-jet of
`(x, y) ↦ (y², x - 1)` at `(1, 0)`. -/
theorem one_zero_mem_tangentLine_snd_sq_fst_sub :
    ((1 : ℝ), (0 : ℝ)) ∈ JetSpace.tangentLine (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
        ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)) := by
  refine mem_tangentLine_jet_two _ _ _ fun u => ?_
  rw [ContMDiffMap.coeFn_mk, iteratedFDeriv_two_snd_sq_fst_sub]
  have h0 : (2 * ((1 : ℝ), (0 : ℝ)).2 * u.2, (0 : ℝ)) = 0 := by simp
  rw [h0]
  exact zero_mem _

/-- The vector `(1, 0)` lies in the kernel `C` of the map (1.6) of the `2`-jet of
`(x, y) ↦ (x - 1, y²)` at `(1, 0)`. -/
theorem one_zero_mem_tangentLine_fst_sub_snd_sq :
    ((1 : ℝ), (0 : ℝ)) ∈ JetSpace.tangentLine (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
        ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)) := by
  refine mem_tangentLine_jet_two _ _ _ fun u => ?_
  rw [ContMDiffMap.coeFn_mk, iteratedFDeriv_two_fst_sub_snd_sq]
  have h0 : ((0 : ℝ), 2 * ((1 : ℝ), (0 : ℝ)).2 * u.2) = 0 := by simp
  rw [h0]
  exact zero_mem _

/-- The crossing folds `j²(x, y²)(0, 0)` and `j²(y², x - 1)(1, 0)` lie in the part of distinct
lines. Both fold curves are the axis `y = 0`, so `C₁ = C₂ = ℝ (1, 0)`, and the image lines are
the two axes `dσ₁(C₁) = ℝ (1, 0)` and `dσ₂(C₂) = ℝ (0, 1)` of the target plane. -/
theorem imageLines_foldCrossPair :
    foldCrossPair ∈ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) false ∧
    JetSpace.tangentLine (foldCrossPair.1 0) = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ∧
    JetSpace.tangentLine (foldCrossPair.1 1) = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ∧
    (JetSpace.tangentLine (foldCrossPair.1 0)).map
        (JetSpace.differential one_le_two (foldCrossPair.1 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ∧
    (JetSpace.tangentLine (foldCrossPair.1 1)).map
        (JetSpace.differential one_le_two (foldCrossPair.1 1) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  have h₀ : foldCrossPair.1 0 ∈ JetSpace.boardmanStratum 1 0 :=
    jet_two_fst_snd_sq_mem_boardmanStratum_of_snd 0
  have h₁ : foldCrossPair.1 1 ∈ JetSpace.boardmanStratum 1 0 :=
    jet_two_snd_sq_fst_sub_mem_boardmanStratum
  have hd₀ : JetSpace.differential one_le_two (foldCrossPair.1 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    differential_jet_two_fst_snd_sq_of_snd 0
  have hd₁ : JetSpace.differential one_le_two (foldCrossPair.1 1) =
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    differential_jet_two_snd_sq_fst_sub
  have hC₀ : JetSpace.tangentLine (foldCrossPair.1 0) = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} :=
    tangentLine_eq_span_of_mem _ _ (by simp) (by simp) h₀ (by simp)
      (one_zero_mem_tangentLine_fst_snd_sq 0)
  have hC₁ : JetSpace.tangentLine (foldCrossPair.1 1) = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} :=
    tangentLine_eq_span_of_mem _ _ (by simp) (by simp) h₁ (by simp)
      one_zero_mem_tangentLine_snd_sq_fst_sub
  have hL₀ : (JetSpace.tangentLine (foldCrossPair.1 0)).map
      (JetSpace.differential one_le_two (foldCrossPair.1 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
    rw [hC₀, hd₀]
    exact map_span_fst_prod_zero
  have hL₁ : (JetSpace.tangentLine (foldCrossPair.1 1)).map
      (JetSpace.differential one_le_two (foldCrossPair.1 1) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
    rw [hC₁, hd₁]
    exact map_span_zero_prod_fst
  refine ⟨⟨⟨fun i => ?_, fun i j => ?_⟩, ?_⟩, hC₀, hC₁, hL₀, hL₁⟩
  · fin_cases i
    · exact ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum rfl h₀, h₀⟩
    · exact ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum rfl h₁, h₁⟩
  · fin_cases i <;> fin_cases j <;> simp [foldCrossPair, jet, JetSpace.ends]
  · rw [hL₀, hL₁]
    exact iff_of_false span_one_zero_ne_span_zero_one Bool.false_ne_true

/-- The crossing folds lie in the part of distinct lines only. -/
theorem foldCrossPair_mem_tangentLineStratification_iff (b : Bool) :
    foldCrossPair ∈ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) b ↔ b = false := by
  cases b
  · exact iff_of_true imageLines_foldCrossPair.1 rfl
  · refine iff_of_false (fun h => ?_) (by decide)
    have h' := h.2.2 rfl
    rw [imageLines_foldCrossPair.2.2.2.1, imageLines_foldCrossPair.2.2.2.2] at h'
    exact span_one_zero_ne_span_zero_one h'

/-- The tangent folds `j²(x, y²)(0, 0)` and `j²(x - 1, y²)(1, 0)` lie in the part of equal lines:
`C₁ = C₂ = ℝ (1, 0)` and both image lines are the axis `ℝ (1, 0)` of the target plane. -/
theorem imageLines_foldTangentPair :
    foldTangentPair ∈ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) true ∧
    (JetSpace.tangentLine (foldTangentPair.1 0)).map
        (JetSpace.differential one_le_two (foldTangentPair.1 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} ∧
    (JetSpace.tangentLine (foldTangentPair.1 1)).map
        (JetSpace.differential one_le_two (foldTangentPair.1 1) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
  have h₀ : foldTangentPair.1 0 ∈ JetSpace.boardmanStratum 1 0 :=
    jet_two_fst_snd_sq_mem_boardmanStratum_of_snd 0
  have h₁ : foldTangentPair.1 1 ∈ JetSpace.boardmanStratum 1 0 :=
    jet_two_fst_sub_snd_sq_mem_boardmanStratum
  have hd₀ : JetSpace.differential one_le_two (foldTangentPair.1 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    differential_jet_two_fst_snd_sq_of_snd 0
  have hd₁ : JetSpace.differential one_le_two (foldTangentPair.1 1) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    differential_jet_two_fst_sub_snd_sq
  have hC₀ : JetSpace.tangentLine (foldTangentPair.1 0) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} :=
    tangentLine_eq_span_of_mem _ _ (by simp) (by simp) h₀ (by simp)
      (one_zero_mem_tangentLine_fst_snd_sq 0)
  have hC₁ : JetSpace.tangentLine (foldTangentPair.1 1) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} :=
    tangentLine_eq_span_of_mem _ _ (by simp) (by simp) h₁ (by simp)
      one_zero_mem_tangentLine_fst_sub_snd_sq
  have hL₀ : (JetSpace.tangentLine (foldTangentPair.1 0)).map
      (JetSpace.differential one_le_two (foldTangentPair.1 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
    rw [hC₀, hd₀]
    exact map_span_fst_prod_zero
  have hL₁ : (JetSpace.tangentLine (foldTangentPair.1 1)).map
      (JetSpace.differential one_le_two (foldTangentPair.1 1) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
    rw [hC₁, hd₁]
    exact map_span_fst_prod_zero
  refine ⟨⟨⟨fun i => ?_, fun i j => ?_⟩, ?_⟩, hL₀, hL₁⟩
  · fin_cases i
    · exact ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum rfl h₀, h₀⟩
    · exact ⟨JetSpace.surjective_normalMap_of_mem_boardmanStratum rfl h₁, h₁⟩
  · fin_cases i <;> fin_cases j <;> simp [foldTangentPair, jet, JetSpace.ends]
  · rw [hL₀, hL₁]
    exact iff_of_true rfl rfl

/-- The tangent folds lie in the part of equal lines only. -/
theorem foldTangentPair_mem_tangentLineStratification_iff (b : Bool) :
    foldTangentPair ∈ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) b ↔ b = true := by
  cases b
  · refine iff_of_false (fun h => ?_) Bool.false_ne_true
    refine Bool.false_ne_true (h.2.1 ?_)
    rw [imageLines_foldTangentPair.2.1, imageLines_foldTangentPair.2.2]
  · exact iff_of_true imageLines_foldTangentPair.1 rfl

/-- Two points of one fold curve, `j²(x, y²)` at `(0, 0)` and at `(1, 0)`, lie in neither part:
their critical values differ, and the stratum asks for a common target point. -/
theorem foldCurvePair_notMem_tangentLineStratification (b : Bool) :
    foldCurvePair ∉ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) b := by
  intro h
  have h01 := h.1.2 0 1
  change (((0 : ℝ), (0 : ℝ) ^ 2) : ℝ × ℝ) = ((1 : ℝ), (0 : ℝ) ^ 2) at h01
  simp at h01

/-- A fold jet and a regular jet with a common target point, `j²(x, y²)(0, 0)` and
`j²(x - 1, y)(1, 0)`, lie in neither part: both jets have to be fold jets. -/
theorem foldRegularPair_notMem_tangentLineStratification (b : Bool) :
    foldRegularPair ∉ MultijetSpace.tangentLineStratification 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (ℝ × ℝ) b := by
  intro h
  refine jet_two_notMem_boardmanStratum_one_zero_of_surjective _ (1, 0) le_rfl ?_ (h.1.1 1).2
  rw [ContMDiffMap.coeFn_mk]
  have hg : (fun p : ℝ × ℝ => (p.1 - 1, p.2)) = fun p : ℝ × ℝ => p - ((1 : ℝ), (0 : ℝ)) := by
    ext p <;> simp
  rw [hg, fderiv_sub_const, fderiv_fun_id]
  exact Function.surjective_id

end Manifold

end
