import Canon.Geometry.Manifold.Jet.Transversality.Generic
import Canon.Geometry.Manifold.GenericMap.Singularity.Sanity
import Canon.Lemmas.Geometry.Manifold.JetBundle.Line

/-!
# Tests of generic maps

The example is the corank stratification of `J^1(ℝ, ℝ)`: the jets `j¹f(x)` with `f' x ≠ 0` and
those with `f' x = 0`. A function is generic relative to it exactly when `f'' x ≠ 0` at every
critical point `x`.
-/

noncomputable section

namespace JetGenericSanity

open Set Manifold
open scoped Manifold ContDiff

/-- The two strata of `J^1(ℝ, ℝ)`: `S_0`, the jets `j¹f(x)` with `f' x ≠ 0`, and `S_1`, the jets
`j¹f(x)` with `f' x = 0`. -/
def oneJetStratum : Fin 2 → Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  ![{σ | ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x = σ ∧ deriv f x ≠ 0},
    {σ | ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x = σ ∧ deriv f x = 0}]

/-- The two strata are the regular jets and the critical jets, slices of the chart of
`J^1(ℝ, ℝ)`. -/
theorem oneJetStratum_eq : oneJetStratum = ![JetSpace.regularJets, JetSpace.criticalJets] := by
  rw [JetSpace.regularJets_eq, JetSpace.criticalJets_eq]
  rfl

/-- The corank stratification `J^1(ℝ, ℝ) = S_0 ⊔ S_1`: the stratum `S_0` has dimension `3` and
the stratum `S_1` has dimension `2`. The chart of each stratum is given by the coordinates
`(x, f x, f' x)` of the jet `j¹f(x)`. -/
def oneJetStratification :
    Stratification 𝓘(ℝ, JetSpace.Model ℝ ℝ 1) (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) where
  Index := Fin 2
  stratum := oneJetStratum
  dim := ![3, 2]
  chartedSpace := JetSpace.lineStrataChartedSpace oneJetStratum_eq
  isSmoothEmbedding := JetSpace.isSmoothEmbedding_lineStrata oneJetStratum_eq
  pairwise_disjoint := JetSpace.pairwise_disjoint_lineStrata oneJetStratum_eq
  iUnion_eq_univ := JetSpace.iUnion_lineStrata oneJetStratum_eq

/-- `x ↦ x²` as a smooth map. -/
def sqR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x ^ 2, contMDiff_iff_contDiff.2 (contDiff_id.pow 2)⟩

/-- `x ↦ x³` as a smooth map. -/
def cubeR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x ^ 3, contMDiff_iff_contDiff.2 (contDiff_id.pow 3)⟩

theorem deriv_sqR : deriv sqR = fun x => 2 * x := by
  funext x
  change deriv (fun x : ℝ => x ^ 2) x = 2 * x
  simp

theorem deriv_cubeR : deriv cubeR = fun x => 3 * x ^ 2 := by
  funext x
  change deriv (fun x : ℝ => x ^ 3) x = 3 * x ^ 2
  simp

/-- A smooth function on the line is generic relative to the corank stratification of
`J^1(ℝ, ℝ)` exactly when `f'' x ≠ 0` at every `x` with `f' x = 0`. -/
theorem oneJetStratification_isGeneric_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    oneJetStratification.IsGeneric f ↔ ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0 :=
  JetSpace.forall_isTransverse_jet_lineStrata_iff oneJetStratum_eq f

/-- `x ↦ x²` is generic: at its only critical point `0` the second derivative is `2`. -/
theorem isGeneric_sq : oneJetStratification.IsGeneric sqR := by
  rw [oneJetStratification_isGeneric_iff, deriv_sqR]
  intro x _
  simp

/-- The identity is generic: it has no critical point, so its jet misses the stratum `S_1`. -/
theorem isGeneric_id : oneJetStratification.IsGeneric
    (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  rw [oneJetStratification_isGeneric_iff]
  change ∀ x, deriv id x = 0 → deriv (deriv id) x ≠ 0
  intro x hx
  simp at hx

/-- `x ↦ x³` is not generic: at its critical point `0` the second derivative vanishes, so its
jet is tangent there to the stratum `S_1`. -/
theorem not_isGeneric_cube : ¬ oneJetStratification.IsGeneric cubeR := by
  rw [oneJetStratification_isGeneric_iff, deriv_cubeR]
  intro h
  refine h 0 (by simp) ?_
  have : deriv (fun x : ℝ => 3 * x ^ 2) = fun x => 6 * x := by
    funext x
    simp
    ring
  rw [this]
  simp

/-- A constant function is not generic: its jet lies in the stratum `S_1`, of dimension `2` in
the jet space of dimension `3`. -/
theorem not_isGeneric_const (c : ℝ) : ¬ oneJetStratification.IsGeneric
    (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  rw [oneJetStratification_isGeneric_iff]
  change ¬ ∀ x, deriv (fun _ : ℝ => c) x = 0 → deriv (deriv fun _ : ℝ => c) x ≠ 0
  intro h
  exact h 0 (by simp) (by simp)

/-- Genericity asks transversality to every stratum, not to one: the jet of `x ↦ x³` is
transverse to the open stratum `S_0`, and still `x ↦ x³` is not generic. -/
theorem exists_isTransverse_not_isGeneric :
    ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (i : oneJetStratification.Index),
      IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, JetSpace.Model ℝ ℝ 1) (𝓡 (oneJetStratification.dim i))
        (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
        (Subtype.val : oneJetStratification.stratum i → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) ∧
      ¬ oneJetStratification.IsGeneric f :=
  ⟨cubeR, (0 : Fin 2), JetSpace.isTransverse_jet_lineStrata_zero oneJetStratum_eq cubeR,
    not_isGeneric_cube⟩

/-- `J^1(ℝ, ℝ) ≅ ℝ³`: a diffeomorphism of the jet space with `ℝ³` takes the jet of `f` at `x` to
`(x, y, p) = (x, f x, f' x)`, and `f` is generic exactly when the curve of its jets crosses the
plane `p = 0` with nonzero speed in the direction of `p`. -/
theorem exists_diffeomorph_isGeneric_iff :
    ∃ Φ : Diffeomorph 𝓘(ℝ, JetSpace.Model ℝ ℝ 1) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) (ℝ × ℝ × ℝ) ∞,
      (∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
        Φ (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = (x, f x, deriv f x)) ∧
      ∀ f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, oneJetStratification.IsGeneric f ↔
        ∀ x, (Φ (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)).2.2 = 0 →
          deriv (fun y => (Φ (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f y)).2.2) x ≠ 0 := by
  refine ⟨JetSpace.lineDiffeomorph, JetSpace.lineDiffeomorph_jet, fun f => ?_⟩
  simp only [JetSpace.lineDiffeomorph_jet]
  exact oneJetStratification_isGeneric_iff f

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M] [IsManifold I ∞ M] [IsManifold I' ∞ N]
  [I.Boundaryless] [I'.Boundaryless]

/-- The jet prolongation of a smooth map is smooth and every stratum is a submanifold, so
genericity is the condition on the differentials alone: at every point `x` whose jet lies in a
stratum `S_i`, the image of `d(j^k f)_x` and the tangent space of `S_i` span the tangent space
of the jet space. -/
theorem isGeneric_iff_forall_sup_eq_top {k : ℕ}
    (𝒮 : Stratification 𝓘(ℝ, JetSpace.Model E E' k) (JetSpace I I' M N k))
    (f : C^∞⟮I, M; I', N⟯) :
    𝒮.IsGeneric f ↔ ∀ (i : 𝒮.Index) (x : M) (p : 𝒮.stratum i), jet I I' k f x = p →
      (LinearMap.range (mfderiv I 𝓘(ℝ, JetSpace.Model E E' k) (jet I I' k f) x :
          TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, JetSpace.Model E E' k) (jet I I' k f x)) :
          Submodule ℝ (JetSpace.Model E E' k)) ⊔
        LinearMap.range (mfderiv (𝓡 (𝒮.dim i)) 𝓘(ℝ, JetSpace.Model E E' k)
          (Subtype.val : 𝒮.stratum i → JetSpace I I' M N k) p :
            TangentSpace (𝓡 (𝒮.dim i)) p →ₗ[ℝ]
              TangentSpace 𝓘(ℝ, JetSpace.Model E E' k) (p : JetSpace I I' M N k)) = ⊤ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
  constructor
  · intro h i x p hp
    exact (h i x (mem_univ x) p hp).2.2
  · intro h i x _ p hp
    exact ⟨(Manifold.JetBundleSanity.contMDiff_jet I I' k f).mdifferentiableAt hn,
      (𝒮.isSmoothEmbedding i).contMDiff.mdifferentiableAt hn, h i x p hp⟩

/-- A map is not generic when its jet `j^k f (x)` lies in a stratum `S_i` with
`dim X + dim S_i < dim J^k(X, Y)`: there `d(j^k f)_x (T_x X) + T S_i` has dimension at most
`dim X + dim S_i`, short of the whole tangent space. So the jet of a generic map misses every
stratum of codimension above `dim X`. -/
theorem not_isGeneric_of_finrank_lt {k : ℕ}
    (𝒮 : Stratification 𝓘(ℝ, JetSpace.Model E E' k) (JetSpace I I' M N k))
    (f : C^∞⟮I, M; I', N⟯) {i : 𝒮.Index} {x : M} (hx : jet I I' k f x ∈ 𝒮.stratum i)
    (hdim : Module.finrank ℝ E + 𝒮.dim i < Module.finrank ℝ (JetSpace.Model E E' k)) :
    ¬ 𝒮.IsGeneric f := by
  intro h
  obtain ⟨-, -, hspan⟩ := h i x (mem_univ x) ⟨_, hx⟩ rfl
  have hfin : FiniteDimensional ℝ (JetSpace.Model E E' k) :=
    Module.finite_of_finrank_pos (lt_of_le_of_lt (Nat.zero_le _) hdim)
  have key : ∀ (A : E →ₗ[ℝ] JetSpace.Model E E' k)
      (B : EuclideanSpace ℝ (Fin (𝒮.dim i)) →ₗ[ℝ] JetSpace.Model E E' k),
      LinearMap.range A ⊔ LinearMap.range B = ⊤ →
        Module.finrank ℝ (JetSpace.Model E E' k) ≤ Module.finrank ℝ E + 𝒮.dim i := by
    intro A B hAB
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A)
      (LinearMap.range B)
    rw [hAB, finrank_top] at h1
    have h2 := LinearMap.finrank_range_le A
    have h3 := LinearMap.finrank_range_le B
    rw [finrank_euclideanSpace_fin] at h3
    omega
  exact absurd (key _ _ hspan) (not_le.2 hdim)

end General

end JetGenericSanity
