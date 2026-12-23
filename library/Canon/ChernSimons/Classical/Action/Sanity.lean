/-
Tests of the exponentiated Chern–Simons action.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.ActionGluing
import Canon.Lemmas.ChernSimons.ActionMap
import Canon.Lemmas.ChernSimons.ActionSum
import Canon.Lemmas.ChernSimons.CircleAction.CylinderPhase
import Canon.Lemmas.ChernSimons.CylinderCycles
import Canon.Lemmas.ChernSimons.EdgeCochain
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.CycleInvariance
import Canon.Lemmas.ChernSimons.FiniteLevel.Torus
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Manifold.Orientation.Sphere

/-!
# Tests of the exponentiated Chern–Simons action

For every universal data, so for every compact Lie group and every connection:

* a connection on a closed three-manifold has exactly one invariant; it is negated by a change of
  orientation, invariant under bundle maps over orientation-preserving diffeomorphisms (so under
  gauge transformations), additive on disjoint unions, and for a bundle with a section it is the
  integral of the pullback of the Chern–Simons form at the form of the level;
* a connection on a compact manifold with boundary has exactly one action, of norm one; it is
  conjugated by a change of orientation, natural, multiplicative on disjoint unions, and its
  values are those of the action of the manifold cut along a surface.

For every universal data of the circle at the square of the winding cocycle there is a connection
on the three-torus with the invariant `1/4`, and there are two connections on the cylinder over
the two-torus, equal on the boundary, the action of one being `i` times that of the other.

For the trivial group and the cochain `σ ↦ a (σ(v₁) - σ(v₀))`, which is the coboundary of
`τ ↦ a τ(v₀)`, the action of every three-manifold with boundary is the section
`(F, y) ↦ exp (2πi a ∑ n F(τ(v₀)))`, where `y = ∑ n τ`.
-/

namespace ChernSimons.ActionSanity

noncomputable section

open Bundle MulOpposite
open scoped Manifold ContDiff

open ChernSimons.TrivialGroup ChernSimons.UniversalData

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {oY : Manifold.Orientation IY Y}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] [IsEmpty X] [CompactSpace X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {o : Manifold.Orientation IX X} {j : Y → X} {hj : ContMDiff IY IX ∞ j} {ψ : Q.E → P.E}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {hbd : oY.IsBoundary j o} {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'}
  {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}

/-- The action of an empty manifold is the number one. -/
theorem eq_one_of_isEmpty {s : D.line oY A'} (hs : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s)
    (F : PrincipalBundle.connectionMaps D.connection A)
    (F' : PrincipalBundle.connectionMaps D.connection A')
    (x : Manifold.SmoothFundamentalCycle o 3) (y : Manifold.SmoothFundamentalCycle oY 2)
    (hF : F'.1 = F.1 ∘ ψ)
    (hxy : Manifold.chainBoundary 2 x.chain = Manifold.pushChain hj 2 y.chain) :
    s.1 F' y = 1 := by
  have hx : x.chain = 0 :=
    Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))
  rw [hs F F' x y (fun p => isEmptyElim p) (fun p => isEmptyElim p) hF hxy
    (fun p => isEmptyElim (P.proj p))]
  simp [hx, UniversalData.cochainPhase]

omit [CompactSpace X] in
/-- Only zero is the invariant of a connection on an empty manifold. -/
theorem closedActionValue_eq_zero_of_isEmpty {CS : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) : CS = 0 := by
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  rw [← hall F x f hf hfF, show x.chain = 0 from
    Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))]
  simp

/-- The zero section is not the action of an empty manifold. -/
theorem not_isExponentiatedAction_zero (F : PrincipalBundle.connectionMaps D.connection A)
    (F' : PrincipalBundle.connectionMaps D.connection A')
    (x : Manifold.SmoothFundamentalCycle o 3) (y : Manifold.SmoothFundamentalCycle oY 2)
    (hF : F'.1 = F.1 ∘ ψ)
    (hxy : Manifold.chainBoundary 2 x.chain = Manifold.pushChain hj 2 y.chain) :
    ¬ D.IsExponentiatedAction o hj ψ A hbd hψ hψj (0 : D.line oY A') := fun h =>
  zero_ne_one (eq_one_of_isEmpty D h F F' x y hF hxy)

end General

section Laws

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

section ClosedManifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {o : Manifold.Orientation (𝓡 3) X}
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 3) I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

omit [T2Space X] [CompactSpace X] [IsManifold IP ∞ P.E] in
/-- A connection has at most one invariant. -/
theorem closedActionValue_unique {CS CS' : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) (h' : D.IsClosedActionValue o A CS') : CS = CS' := by
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  rw [← hall F x f hf hfF, h'.2.2 F x f hf hfF]

/-- Every connection on a closed three-manifold has one invariant: the residue depends neither on
the classifying map nor on the fundamental cycle. -/
theorem existsUnique_isClosedActionValue [Nonempty X] (hA : P.IsConnection I IP hP A)
    (o : Manifold.Orientation (𝓡 3) X) : ∃! CS, D.IsClosedActionValue o A CS := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := Manifold.exists_smooth_retraction (n := 3) (M := X)
  obtain ⟨c, -, hc⟩ := Manifold.exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι o
    (n := 2) (by simp)
  obtain ⟨F₀⟩ := (D.exists_connectionMap (𝓡 3) (show Module.finrank ℝ _ ≤ 4 by simp) IP P hP A
    hA).to_subtype
  obtain ⟨f₀, hf₀, hf₀F⟩ := hP.exists_baseMap D.isSmooth F₀.2.1 F₀.2.2.1
  refine existsUnique_of_exists_of_unique ⟨(D.cochain (Manifold.pushChain hf₀ 3 c) :
      AddCircle (1 : ℝ)), ModelWithCorners.Boundaryless.boundary_eq_empty,
    ⟨F₀, ⟨c, hc⟩, f₀, hf₀, hf₀F⟩, fun F x f hf hfF => ?_⟩
    fun _ _ h h' => closedActionValue_unique D h h'
  rw [D.cochain_pushChain_eq hA (by simp) F₀ F hf₀ hf hf₀F hfF x.chainBoundary_eq_zero]
  obtain ⟨w, hw⟩ := hc.exists_boundary_eq_sub x.isFundamentalCycle
  obtain ⟨v, hv⟩ := Manifold.exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
    (hw.trans (map_sub (Manifold.toSingularChain 3) _ _).symm)
  have e := Manifold.cochain_boundary_eq_zero D.cochain_mod_boundary hf₀
    (Manifold.form_eq_zero_of_finrank_lt (by simp) _) v
  rw [Manifold.chainBoundary_pushChain hf₀, hv, map_sub, map_sub, sub_eq_zero] at e
  exact e

omit [T2Space X] [CompactSpace X] [IsManifold IP ∞ P.E] in
/-- A change of orientation negates the invariant. -/
theorem isClosedActionValue_neg_orientation {CS : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) : D.IsClosedActionValue (-o) A (-CS) := by
  obtain ⟨hb, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  refine ⟨hb, ⟨F, ⟨-x.chain, by rw [map_neg]; exact x.isFundamentalCycle.neg_orientation⟩, f, hf,
    hfF⟩, fun F' x' f' hf' hfF' => ?_⟩
  rw [← hall F' ⟨-x'.chain, by
    have h := x'.isFundamentalCycle.neg_orientation
    rwa [Manifold.Orientation.neg_neg, ← map_neg] at h⟩ f' hf' hfF']
  simp

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X']
  [IsManifold (𝓡 3) ∞ X'] {o' : Manifold.Orientation (𝓡 3) X'}
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G X'} [ChartedSpace HP' P'.E]
  [IsManifold IP' ∞ P'.E] {hP' : P'.IsSmooth (𝓡 3) I IP'}
  {A' : ∀ p : P'.E, TangentSpace IP' p →L[ℝ] GroupLieAlgebra I G}

omit [T2Space X] [CompactSpace X] in
include hP hP' in
/-- A bundle map over an orientation-preserving diffeomorphism keeps the invariant of the
connection it pulls back; over the identity this is gauge invariance. -/
theorem isClosedActionValue_pullback {CS : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) (Φ : X' ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (hΦ : o'.Preserves o Φ)
    {Λ : P'.E → P.E} (hΛ : Λ ∈ PrincipalBundle.connectionMaps A A')
    (hΛΦ : ∀ p, P.proj (Λ p) = Φ (P'.proj p)) : D.IsClosedActionValue o' A' CS := by
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  obtain ⟨x', -, -⟩ := x.exists_eq_push Φ hΦ
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty,
    ⟨⟨F.1 ∘ Λ, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ⟩, x', f ∘ Φ, hf.comp Φ.contMDiff,
      fun p => by rw [Function.comp_apply, ← hΛΦ, hfF]; rfl⟩, fun F' z f' hf' hfF' => ?_⟩
  obtain ⟨F₁, hF₁, hF₁e⟩ :=
    (PrincipalBundle.bijOn_connectionMaps (Θ := D.connection) hP hP' hΛ Φ hΛΦ).surjOn F'.2
  obtain ⟨f₁, hf₁, hf₁F⟩ := hP.exists_baseMap D.isSmooth hF₁.1 hF₁.2.1
  obtain rfl : f' = f₁ ∘ Φ := funext fun m => by
    obtain ⟨p, rfl⟩ := P'.surjective_proj m
    rw [hfF', Function.comp_apply, ← hΛΦ, hf₁F]
    exact congrArg D.bundle.proj (congrFun hF₁e p).symm
  obtain ⟨z', hz'⟩ := z.exists_push Φ hΦ
  rw [← hall ⟨F₁, hF₁⟩ z' f₁ hf₁ hf₁F, hz', Manifold.pushChain_pushChain]

variable {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X₂]
  [IsManifold (𝓡 3) ∞ X₂] {o₂ : Manifold.Orientation (𝓡 3) X₂}
  {EP₂ HP₂ : Type} [NormedAddCommGroup EP₂] [NormedSpace ℝ EP₂] [TopologicalSpace HP₂]
  {IP₂ : ModelWithCorners ℝ EP₂ HP₂} {P₂ : PrincipalBundle.{0} G X₂} [ChartedSpace HP₂ P₂.E]
  [IsManifold IP₂ ∞ P₂.E]
  {A₂ : ∀ p : P₂.E, TangentSpace IP₂ p →L[ℝ] GroupLieAlgebra I G}

omit [T2Space X] [CompactSpace X] [IsManifold IP ∞ P.E] [IsManifold IP' ∞ P'.E]
  [IsManifold IP₂ ∞ P₂.E] in
/-- The invariant of a disjoint union is the sum of the invariants of the parts. -/
theorem closedActionValue_union {CS₁ CS₂ CS : AddCircle (1 : ℝ)}
    (h₁ : D.IsClosedActionValue o' A' CS₁) (h₂ : D.IsClosedActionValue o₂ A₂ CS₂)
    (h : D.IsClosedActionValue o A CS)
    {l₁ : X' → X} (hl₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ l₁)
    {l₂ : X₂ → X} (hl₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ l₂)
    {Φ : (X' ⊕ X₂) ≃ₘ⟮𝓡 3, 𝓡 3⟯ X} (hΦ : ⇑Φ = Sum.elim l₁ l₂)
    (hΦo : (o'.sum o₂).Preserves o Φ)
    {Λ₁ : P'.E → P.E} (hΛ₁ : Λ₁ ∈ PrincipalBundle.connectionMaps A A')
    (hΛl₁ : ∀ p, P.proj (Λ₁ p) = l₁ (P'.proj p))
    {Λ₂ : P₂.E → P.E} (hΛ₂ : Λ₂ ∈ PrincipalBundle.connectionMaps A A₂)
    (hΛl₂ : ∀ p, P.proj (Λ₂ p) = l₂ (P₂.proj p)) : CS = CS₁ + CS₂ := by
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  obtain ⟨x₁, x₂, hx⟩ := x.exists_split hΦ hl₁ hl₂ hΦo
  rw [← hall F x f hf hfF,
    ← h₁.2.2 ⟨F.1 ∘ Λ₁, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ₁⟩ x₁ _ (hf.comp hl₁)
      (fun p => by rw [Function.comp_apply, ← hΛl₁, hfF]; rfl),
    ← h₂.2.2 ⟨F.1 ∘ Λ₂, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ₂⟩ x₂ _ (hf.comp hl₂)
      (fun p => by rw [Function.comp_apply, ← hΛl₂, hfF]; rfl),
    hx, map_add, map_add, AddCircle.coe_add, Manifold.pushChain_pushChain,
    Manifold.pushChain_pushChain]

/-- With a section `σ` the invariant is `∫_X σ^*α(A)`, with `α` the Chern–Simons form at the form
of the level: the Chern–Weil part of the definition, with its sign and factor. -/
theorem closedActionValue_eq_integral (hA : P.IsConnection I IP hP A) {CS : AddCircle (1 : ℝ)}
    (h : D.IsClosedActionValue o A CS) {σ : X → P.E} (hσ : ContMDiff (𝓡 3) IP ∞ σ)
    (hσp : ∀ m, P.proj (σ m) = m) (x : Manifold.SmoothFundamentalCycle o 3) :
    CS = (Manifold.chainIntegral (𝓡 3) (Manifold.pullback (𝓡 3) IP σ
      (P.chernSimonsForm I IP (k := 1) D.form ⟨A, hA⟩)) x.chain : AddCircle (1 : ℝ)) := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨-, ⟨F, -, f, hf, hfF⟩, hall⟩ := h
  rw [← hall F x f hf hfF,
    D.cochain_pushChain_eq_chernSimonsForm hA (by simp) F hf hfF hσ hσp x.chainBoundary_eq_zero]

end ClosedManifold

section Boundary

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 3) X}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {oY : Manifold.Orientation (𝓡 2) Y} {j : Y → X}
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡∂ 3) I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth (𝓡 2) I IQ}
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E} {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'}
  {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}

/-- A connection on a compact three-manifold with boundary has exactly one action, and it has
norm one. -/
theorem existsUnique_isExponentiatedAction (hA : P.IsConnection I IP hP A)
    (hA' : Q.IsConnection I IQ hQ A') (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j)
    (hbd : oY.IsBoundary j o) :
    (∃! s, D.IsExponentiatedAction o hj ψ A hbd hψ hψj s) ∧
      ∀ s, D.IsExponentiatedAction o hj ψ A hbd hψ hψj s → ∀ F' y, ‖s.1 F' y‖ = 1 := by
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty_threeManifold hA).to_subtype
  obtain ⟨y₀⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface oY
  obtain ⟨x₀, hx₀⟩ := y₀.exists_chainBoundary_eq_push hj hbd
  obtain ⟨f₀, hf₀, hf₀F⟩ := D.exists_baseMap_threeManifold hP F₀
  obtain ⟨u, hu, hu1, hspan⟩ := D.exists_line_generator hA' oY
  let G₀ : PrincipalBundle.connectionMaps D.connection A' :=
    ⟨F₀.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩
  have hu0 : u G₀ y₀ ≠ 0 := fun h => by simpa [h] using hu1 G₀ y₀
  let a : ℂ := D.cochainPhase (Manifold.pushChain hf₀ 3 x₀.chain) / u G₀ y₀
  let s₀ : D.line oY A' := a • ⟨u, hu⟩
  have hs₀ : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s₀ :=
    D.action_eq_of_eq hA hj hbd hψ hψj hx₀ hf₀ hf₀F (div_mul_cancel₀ _ hu0)
  have huniq : ∀ s, D.IsExponentiatedAction o hj ψ A hbd hψ hψj s → s = s₀ := fun s hs => by
    obtain ⟨c, hc⟩ := hspan s.1 s.2
    have h := hs F₀ G₀ x₀ y₀ f₀ hf₀ rfl hx₀ hf₀F
    rw [hc] at h
    refine Subtype.ext (hc.trans ?_)
    show c • u = a • u
    rw [show a = _ / u G₀ y₀ from rfl, eq_div_of_mul_eq hu0 (show c * u G₀ y₀ = _ from h)]
  refine ⟨⟨s₀, hs₀, huniq⟩, fun s hs F' y => ?_⟩
  rw [huniq s hs]
  show ‖a * u F' y‖ = 1
  rw [norm_mul, norm_div, hu1, hu1, D.norm_cochainPhase]
  simp

end Boundary

section Models

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace HX X] [IsManifold IX ∞ X] {o : Manifold.Orientation IX X}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {oY : Manifold.Orientation IY Y}
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {j : Y → X} {hj : ContMDiff IY IX ∞ j} {ψ : Q.E → P.E} {hbd : oY.IsBoundary j o}
  {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'} {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}

/-- A change of orientation conjugates the action: the section of the line of `-Y` with the
values `conj (s (F, y))` at `(F, -y)` is the action on `-X`. -/
theorem isExponentiatedAction_neg_orientation {s : D.line oY A'}
    (hs : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s) {hbd' : (-oY).IsBoundary j (-o)}
    {t : D.line (-oY) A'}
    (ht : ∀ F y y', y'.chain = -y.chain → t.1 F y' = starRingEnd ℂ (s.1 F y)) :
    D.IsExponentiatedAction (-o) hj ψ A hbd' hψ hψj t := by
  intro F F' x y f hf hFF' hx hfF
  let x' : Manifold.SmoothFundamentalCycle o 3 := ⟨-x.chain, by
    have h := x.isFundamentalCycle.neg_orientation
    rwa [Manifold.Orientation.neg_neg, ← map_neg] at h⟩
  let y' : Manifold.SmoothFundamentalCycle oY 2 := ⟨-y.chain, by
    have h := y.isFundamentalCycle.neg_orientation
    rwa [Manifold.Orientation.neg_neg, ← map_neg] at h⟩
  rw [ht F' y' y (neg_neg _).symm, hs F F' x' y' f hf hFF'
    (by show Manifold.chainBoundary 2 (-x.chain) = Manifold.pushChain _ 2 (-y.chain)
        rw [map_neg, map_neg, hx]) hfF]
  show starRingEnd ℂ (D.cochainPhase (Manifold.pushChain hf 3 (-x.chain))) = _
  rw [map_neg, cochainPhase_eq, cochainPhase_eq, map_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj, Complex.conj_conj]

variable {X' : Type} [TopologicalSpace X'] [CompactSpace X'] [ChartedSpace HX X']
  [IsManifold IX ∞ X'] {o' : Manifold.Orientation IX X'}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY Y'] [IsManifold IY ∞ Y']
  {oY' : Manifold.Orientation IY Y'}
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G X'} [ChartedSpace HP' P'.E]
  {B : ∀ p : P'.E, TangentSpace IP' p →L[ℝ] GroupLieAlgebra I G}
  {EQ' HQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {B' : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {j' : Y' → X'} {hj' : ContMDiff IY IX ∞ j'} {ψ' : Q'.E → P'.E}
  {hbd' : oY'.IsBoundary j' o'} {hψ' : ψ' ∈ PrincipalBundle.connectionMaps B B'}
  {hψj' : ∀ q, P'.proj (ψ' q) = j' (Q'.proj q)}

/-- Functoriality: the map of lines of a bundle map over an orientation-preserving diffeomorphism
takes the action of the pulled back connection to that of the connection. -/
theorem isExponentiatedAction_pushforward {s' : D.line oY' B'}
    (hs' : D.IsExponentiatedAction o' hj' ψ' B hbd' hψ' hψj' s')
    {Φ : X' ≃ₘ⟮IX, IX⟯ X} (hΦ : o'.Preserves o Φ) {Λ : P'.E → P.E}
    (hΛ : Λ ∈ PrincipalBundle.connectionMaps A B) (hΛΦ : ∀ p, P.proj (Λ p) = Φ (P'.proj p))
    {φ : Y' ≃ₘ⟮IY, IY⟯ Y} (hφ : oY'.Preserves oY φ) {χ : Q'.E → Q.E}
    (hχ : χ ∈ PrincipalBundle.connectionMaps A' B') (hjφ : ∀ y, j (φ y) = Φ (j' y))
    (hψχ : ∀ q, ψ (χ q) = Λ (ψ' q))
    {Ψ : D.line oY' B' →ₗ[ℂ] D.line oY A'} (hΨ : D.IsPushforward χ φ Ψ) :
    D.IsExponentiatedAction o hj ψ A hbd hψ hψj (Ψ s') :=
  hs'.map hΦ hΛ hΛΦ hφ hχ hjφ hψχ hΨ

end Models

section Cut

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 3) X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {oY : Manifold.Orientation (𝓡 2) Y} {j : Y → X}
  {Xc : Type} [TopologicalSpace Xc] [T2Space Xc] [CompactSpace Xc]
  [ChartedSpace (EuclideanHalfSpace 3) Xc] [IsManifold (𝓡∂ 3) ∞ Xc]
  {oc : Manifold.Orientation (𝓡∂ 3) Xc}
  {Yc : Type} [TopologicalSpace Yc] [T2Space Yc] [CompactSpace Yc]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Yc] [IsManifold (𝓡 2) ∞ Yc]
  {oYc : Manifold.Orientation (𝓡 2) Yc} {jc : Yc → Xc}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {Pc : PrincipalBundle.{0} G Xc} [ChartedSpace HP' Pc.E]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {EQ' HQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Qc : PrincipalBundle.{0} G Yc} [ChartedSpace HQ' Qc.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {Ac : ∀ p : Pc.E, TangentSpace IP' p →L[ℝ] GroupLieAlgebra I G}
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {Ac' : ∀ q : Qc.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E} {ψc : Qc.E → Pc.E}

/-- Gluing: at a classifying map of `X` the action takes the value that the action of the manifold
cut along `S` takes at the induced map and at a cycle with the same image, in which the two copies
of `S` cancel. -/
theorem action_eq_action_cut (hP : P.IsSmooth (𝓡∂ 3) I IP)
    {hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j} (hbd : oY.IsBoundary j o)
    {hjc : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ jc} (hbdc : oYc.IsBoundary jc oc)
    {pr : Xc → X} (hπ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ pr) {i : S → X}
    (hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hcut : ∀ p, (𝓡∂ 3).IsInteriorPoint p → p ∉ Set.range i → ∃ x, pr x = p ∧
      (𝓡∂ 3).IsInteriorPoint x ∧ oc.PreservesAt o pr x ∧ ∀ x', pr x' = p → x' = x)
    {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'} {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {hψc : ψc ∈ PrincipalBundle.connectionMaps Ac Ac'}
    {hψjc : ∀ q, Pc.proj (ψc q) = jc (Qc.proj q)}
    {s : D.line oY A'} (hs : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s)
    {sc : D.line oYc Ac'} (hsc : D.IsExponentiatedAction oc hjc ψc Ac hbdc hψc hψjc sc)
    {Λ : Pc.E → P.E} (hΛ : Λ ∈ PrincipalBundle.connectionMaps A Ac)
    (hΛpr : ∀ p, P.proj (Λ p) = pr (Pc.proj p))
    (F : PrincipalBundle.connectionMaps D.connection A)
    {F' : PrincipalBundle.connectionMaps D.connection A'}
    {Fc : PrincipalBundle.connectionMaps D.connection Ac'}
    (hF' : F'.1 = F.1 ∘ ψ) (hFc : Fc.1 = F.1 ∘ Λ ∘ ψc)
    (y : Manifold.SmoothFundamentalCycle oY 2) (yc : Manifold.SmoothFundamentalCycle oYc 2)
    (hy : Manifold.pushChain (hπ.comp hjc) 2 yc.chain = Manifold.pushChain hj 2 y.chain) :
    s.1 F' y = sc.1 Fc yc :=
  IsExponentiatedAction.eq_cut hP hbd hbdc hπ hi hcut hs hsc hΛ hΛpr F hF' hFc y yc hy

end Cut

section Additivity

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY}
  {X X₁ X₂ : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [TopologicalSpace X₁] [CompactSpace X₁] [ChartedSpace HX X₁] [IsManifold IX ∞ X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [ChartedSpace HX X₂] [IsManifold IX ∞ X₂]
  {o : Manifold.Orientation IX X} {o₁ : Manifold.Orientation IX X₁}
  {o₂ : Manifold.Orientation IX X₂}
  {Y Y₁ Y₂ : Type} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  [TopologicalSpace Y₁] [ChartedSpace HY Y₁] [IsManifold IY ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace HY Y₂] [IsManifold IY ∞ Y₂]
  {p : Manifold.Orientation IY Y} {p₁ : Manifold.Orientation IY Y₁}
  {p₂ : Manifold.Orientation IY Y₂} {j : Y → X} {j₁ : Y₁ → X₁} {j₂ : Y₂ → X₂}
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {P₁ : PrincipalBundle.{0} G X₁} [ChartedSpace HP P₁.E]
  {P₂ : PrincipalBundle.{0} G X₂} [ChartedSpace HP P₂.E]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {Q₁ : PrincipalBundle.{0} G Y₁} [ChartedSpace HQ Q₁.E]
  {Q₂ : PrincipalBundle.{0} G Y₂} [ChartedSpace HQ Q₂.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A₁ : ∀ p : P₁.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A₂ : ∀ p : P₂.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {B : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {B₁ : ∀ q : Q₁.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {B₂ : ∀ q : Q₂.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E} {ψ₁ : Q₁.E → P₁.E} {ψ₂ : Q₂.E → P₂.E}
  {l₁ : X₁ → X} {l₂ : X₂ → X} {i₁ : Y₁ → Y} {i₂ : Y₂ → Y}
  {Λ₁ : P₁.E → P.E} {Λ₂ : P₂.E → P.E} {χ₁ : Q₁.E → Q.E} {χ₂ : Q₂.E → Q.E}

/-- The action of a disjoint union is the product of the actions of the parts. -/
theorem isExponentiatedAction_union {hj₁ : ContMDiff IY IX ∞ j₁} {hj₂ : ContMDiff IY IX ∞ j₂}
    {hj : ContMDiff IY IX ∞ j}
    {ΦX : (X₁ ⊕ X₂) ≃ₘ⟮IX, IX⟯ X} (hΦX : ⇑ΦX = Sum.elim l₁ l₂)
    (hΦXo : (o₁.sum o₂).Preserves o ΦX) (hl₁ : ContMDiff IX IX ∞ l₁) (hl₂ : ContMDiff IX IX ∞ l₂)
    {ΦY : (Y₁ ⊕ Y₂) ≃ₘ⟮IY, IY⟯ Y} (hΦY : ⇑ΦY = Sum.elim i₁ i₂)
    (hΦYo : (p₁.sum p₂).Preserves p ΦY) (hi₁ : ContMDiff IY IY ∞ i₁) (hi₂ : ContMDiff IY IY ∞ i₂)
    (hji₁ : j ∘ i₁ = l₁ ∘ j₁) (hji₂ : j ∘ i₂ = l₂ ∘ j₂)
    {hb₁ : p₁.IsBoundary j₁ o₁} {hψ₁ : ψ₁ ∈ PrincipalBundle.connectionMaps A₁ B₁}
    {hψj₁ : ∀ q, P₁.proj (ψ₁ q) = j₁ (Q₁.proj q)}
    {hb₂ : p₂.IsBoundary j₂ o₂} {hψ₂ : ψ₂ ∈ PrincipalBundle.connectionMaps A₂ B₂}
    {hψj₂ : ∀ q, P₂.proj (ψ₂ q) = j₂ (Q₂.proj q)}
    {hb : p.IsBoundary j o} {hψ : ψ ∈ PrincipalBundle.connectionMaps A B}
    {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {s₁ : D.line p₁ B₁} (hs₁ : D.IsExponentiatedAction o₁ hj₁ ψ₁ A₁ hb₁ hψ₁ hψj₁ s₁)
    {s₂ : D.line p₂ B₂} (hs₂ : D.IsExponentiatedAction o₂ hj₂ ψ₂ A₂ hb₂ hψ₂ hψj₂ s₂)
    (hΛ₁ : Λ₁ ∈ PrincipalBundle.connectionMaps A A₁)
    (hΛ₂ : Λ₂ ∈ PrincipalBundle.connectionMaps A A₂)
    (hΛp₁ : ∀ p, P.proj (Λ₁ p) = l₁ (P₁.proj p)) (hΛp₂ : ∀ p, P.proj (Λ₂ p) = l₂ (P₂.proj p))
    (hχ₁ : χ₁ ∈ PrincipalBundle.connectionMaps B B₁)
    (hχ₂ : χ₂ ∈ PrincipalBundle.connectionMaps B B₂)
    (hcomm₁ : ψ ∘ χ₁ = Λ₁ ∘ ψ₁) (hcomm₂ : ψ ∘ χ₂ = Λ₂ ∘ ψ₂)
    {t : D.line p B}
    (ht : ∀ (F : PrincipalBundle.connectionMaps D.connection B)
      (F₁ : PrincipalBundle.connectionMaps D.connection B₁)
      (F₂ : PrincipalBundle.connectionMaps D.connection B₂)
      (y : Manifold.SmoothFundamentalCycle p 2)
      (y₁ : Manifold.SmoothFundamentalCycle p₁ 2) (y₂ : Manifold.SmoothFundamentalCycle p₂ 2),
      F₁.1 = F.1 ∘ χ₁ → F₂.1 = F.1 ∘ χ₂ →
      y.chain = Manifold.pushChain hi₁ 2 y₁.chain + Manifold.pushChain hi₂ 2 y₂.chain →
      t.1 F y = s₁.1 F₁ y₁ * s₂.1 F₂ y₂) :
    D.IsExponentiatedAction o hj ψ A hb hψ hψj t :=
  IsExponentiatedAction.of_mul hΦX hΦXo hl₁ hl₂ hΦY hΦYo hi₁ hi₂ hji₁ hji₂ hs₁ hs₂ hΛ₁ hΛ₂ hΛp₁
    hΛp₂ hχ₁ hχ₂ hcomm₁ hcomm₂ ht

end Additivity

end Laws

section NoBoundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] [IsEmpty Y] {oY : Manifold.Orientation IY Y}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] [CompactSpace X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {o : Manifold.Orientation IX X} {j : Y → X} {hj : ContMDiff IY IX ∞ j} {ψ : Q.E → P.E}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {hbd : oY.IsBoundary j o} {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'}
  {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}

/-- Without boundary the action is the number `exp (2πi CS(A))`. -/
theorem apply_eq_toCircle {s : D.line oY A'} (hs : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s)
    {CS : AddCircle (1 : ℝ)} (hCS : D.IsClosedActionValue o A CS)
    (F' : PrincipalBundle.connectionMaps D.connection A')
    (y : Manifold.SmoothFundamentalCycle oY 2) :
    s.1 F' y = (AddCircle.toCircle CS : ℂ) := by
  obtain ⟨hbd, ⟨F, x, f, hf, hfF⟩, hall⟩ := hCS
  obtain ⟨c, hc⟩ := x.isFundamentalCycle.2.1
  have hx : Manifold.chainBoundary 2 x.chain = 0 := by
    apply Manifold.toSingularChain_injective 2
    rw [← Manifold.singularChainBoundary_toSingularChain, map_zero, ← hc]
    have hc0 : c = 0 := Finsupp.ext fun τ => by
      have h := (TopCat.toSSetObjEquiv _ _ τ (stdSimplex.vertex 0)).2
      simp [hbd] at h
    rw [hc0, map_zero]
  have hy : y.chain = 0 := Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))
  rw [hs F F' x y f hf (funext fun q => isEmptyElim (Q.proj q)) (by rw [hx, hy, map_zero]) hfF,
    ← hall F x f hf hfF]
  rfl

end NoBoundary

attribute [local instance] charts lieGroup

section Example

variable [MulAction Unit Unit] (a : ℝ) {EY HY Y : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  (oY : Manifold.Orientation IY Y)
  {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  (o : Manifold.Orientation IX X) {j : Y → X} (hj : ContMDiff IY IX ∞ j)

/-- The exponential of `a` times the vertex sum. -/
abbrev vertexSection :
    ↥(PrincipalBundle.connectionMaps (data a).connection
      (0 : ∀ q : (bundle Y).E, TangentSpace IY q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)) →
      Manifold.SmoothFundamentalCycle oY 2 → ℂ :=
  fun F y => (Circle.exp (2 * Real.pi * (a * vertexSum (fun q : Y => (F.1 q : ℝ)) y.chain)) : ℂ)

/-- The exponential of the vertex sum is a section of the line. -/
theorem vertexSection_mem :
    vertexSection a oY ∈ (data a).line oY
      (0 : ∀ q : (bundle Y).E, TangentSpace IY q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) := by
  refine ⟨fun y F₀ F₁ K _ h0 h1 k hk hkK => ?_, fun F y y' w hw f hf hfF => ?_⟩
  · show (Circle.exp _ : ℂ) = ((AddCircle.toCircle ((edgeCochain a _ : ℝ) : AddCircle (1 : ℝ)) :
      Circle) : ℂ) * (Circle.exp _ : ℂ)
    erw [edgeCochain_cylinder a hk y.chain]
    rw [AddCircle.toCircle_apply_mk, div_one, ← Circle.coe_mul, ← Circle.exp_add]
    have e0 : (fun q : Y => k (0, q)) = fun q => (F₀.1 q : ℝ) :=
      funext fun q => (hkK 0 q).trans (h0 q)
    have e1 : (fun q : Y => k (1, q)) = fun q => (F₁.1 q : ℝ) :=
      funext fun q => (hkK 1 q).trans (h1 q)
    rw [e0, e1]
    congr 2
    ring
  · show (Circle.exp _ : ℂ) = (data a).cochainPhase _ * (Circle.exp _ : ℂ)
    obtain rfl : f = fun q : Y => (F.1 q : ℝ) := funext hfF
    erw [cochainPhase_pushChain a hf w]
    rw [hw, map_sub, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring

omit [MulAction Unit Unit] [IsManifold IY ∞ Y] [IsManifold IX ∞ X] in
/-- With the trivial group a smooth map is a map of the bundles with their connections. -/
theorem mem_connectionMaps_of_contMDiff (hj : ContMDiff IY IX ∞ j) :
    j ∈ PrincipalBundle.connectionMaps (P := bundle X) (Q := bundle Y)
      (0 : ∀ p : (bundle X).E, TangentSpace IX p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
      (0 : ∀ q : (bundle Y).E, TangentSpace IY q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
  ⟨hj, fun _ _ => rfl, fun _ =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- This section is the action of every compact three-manifold with this boundary: the
example. -/
theorem isExponentiatedAction_vertexSection [CompactSpace X] (hbd : oY.IsBoundary j o) :
    (data a).IsExponentiatedAction o hj (P := bundle X) (Q := bundle Y) j
      (0 : ∀ p : (bundle X).E, TangentSpace IX p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
      hbd (mem_connectionMaps_of_contMDiff hj) (fun _ => rfl)
      ⟨vertexSection a oY, vertexSection_mem a oY⟩ := by
  intro F F' x y f hf hF hxy hfF
  show (Circle.exp _ : ℂ) = _
  obtain rfl : f = fun p : X => (F.1 p : ℝ) := funext hfF
  erw [cochainPhase_pushChain a hf x.chain]
  rw [hxy, vertexSum_pushChain, hF]

end Example

section Empty

/-- The empty three-manifold. -/
abbrev EmptySpace : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))

/-- The empty surface. -/
abbrev EmptySurface : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))

/-- The orientation of an empty manifold. -/
def emptyOrientation {n : ℕ} :
    Manifold.Orientation (𝓡 n) ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) where
  toFun x := absurd x.2 (Set.notMem_empty _)
  locally_const x := absurd x.2 (Set.notMem_empty _)

/-- The inclusion of the empty boundary. -/
def emptyInclusion : EmptySurface → EmptySpace := fun x => absurd x.2 (Set.notMem_empty _)

/-- It is smooth. -/
theorem contMDiff_emptyInclusion : ContMDiff (𝓡 2) (𝓡 3) ∞ emptyInclusion :=
  fun x => absurd x.2 (Set.notMem_empty _)

/-- The empty surface is the oriented boundary of the empty three-manifold. -/
theorem isBoundary_emptyInclusion :
    (emptyOrientation (n := 2)).IsBoundary emptyInclusion (emptyOrientation (n := 3)) := by
  have : IsEmpty EmptySurface := ⟨fun p => Set.notMem_empty _ p.2⟩
  have : IsEmpty EmptySpace := ⟨fun p => Set.notMem_empty _ p.2⟩
  exact ⟨fun p => isEmptyElim p, Topology.IsEmbedding.of_subsingleton _,
    Subsingleton.elim _ _, fun p => isEmptyElim p, by simp, fun p => isEmptyElim p⟩

/-- The empty three-manifold is compact. -/
theorem compactSpace_emptySpace : CompactSpace EmptySpace :=
  have : IsEmpty EmptySpace := ⟨fun p => Set.notMem_empty _ p.2⟩
  inferInstance

attribute [local instance] compactSpace_emptySpace

variable [MulAction Unit Unit]

/-- The connection of the empty bundles. -/
abbrev emptyConnection (n : ℕ) :
    ∀ q : (bundle ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))).E,
      TangentSpace (𝓡 n) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit := 0

/-- Every action of the empty three-manifold has the value one. -/
theorem apply_eq_one (s : (data (1 / 4)).line emptyOrientation (emptyConnection 2))
    (hs : (data (1 / 4)).IsExponentiatedAction (P := bundle EmptySpace) (Q := bundle EmptySurface)
      emptyOrientation contMDiff_emptyInclusion emptyInclusion (emptyConnection 3)
      isBoundary_emptyInclusion (mem_connectionMaps_of_contMDiff contMDiff_emptyInclusion)
      (fun _ => rfl) s)
    (F' : PrincipalBundle.connectionMaps (data (1 / 4)).connection (emptyConnection 2))
    (y : Manifold.SmoothFundamentalCycle emptyOrientation 2) : s.1 F' y = 1 :=
  have : IsEmpty EmptySpace := ⟨fun p => Set.notMem_empty _ p.2⟩
  eq_one_of_isEmpty (data (1 / 4)) hs
    ⟨fun _ => (0 : ℝ), contMDiff_const, fun _ _ => rfl, fun _ =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩ F'
    ⟨0, by simp, by simp, fun p => absurd p.2 (Set.notMem_empty _)⟩ y
    (funext fun q => absurd (q : EmptySurface).2 (Set.notMem_empty _))
    (Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0)))

/-- The empty three-manifold has exactly one action, the number one. -/
theorem existsUnique_action_empty :
    ∃! s : (data (1 / 4)).line emptyOrientation (emptyConnection 2),
      (data (1 / 4)).IsExponentiatedAction (P := bundle EmptySpace) (Q := bundle EmptySurface)
        emptyOrientation contMDiff_emptyInclusion emptyInclusion (emptyConnection 3)
      isBoundary_emptyInclusion (mem_connectionMaps_of_contMDiff contMDiff_emptyInclusion)
      (fun _ => rfl) s :=
  ⟨⟨_, vertexSection_mem (1 / 4) emptyOrientation⟩,
    isExponentiatedAction_vertexSection (1 / 4) emptyOrientation emptyOrientation
      contMDiff_emptyInclusion isBoundary_emptyInclusion,
    fun s hs => Subtype.ext (funext fun F' => funext fun y =>
      (apply_eq_one s hs F' y).trans
        (apply_eq_one _ (isExponentiatedAction_vertexSection (1 / 4) emptyOrientation
          emptyOrientation contMDiff_emptyInclusion isBoundary_emptyInclusion) F' y).symm)⟩

/-- The invariant of the empty three-manifold is zero. -/
theorem isClosedActionValue_empty :
    (data (1 / 4)).IsClosedActionValue (P := bundle EmptySpace) emptyOrientation
      (emptyConnection 3) 0 := by
  have : IsEmpty EmptySpace := ⟨fun p => Set.notMem_empty _ p.2⟩
  refine ⟨Set.eq_empty_of_isEmpty _,
    ⟨⟨fun _ => (0 : ℝ), contMDiff_const, fun _ _ => rfl, fun _ =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    ⟨0, by simp, by simp, fun p => isEmptyElim p⟩, fun p => isEmptyElim p,
    fun p => isEmptyElim p, fun p => isEmptyElim p⟩, fun F x f hf _ => ?_⟩
  rw [show x.chain = 0 from Finsupp.ext fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))]
  simp

/-- A connection over a point has no invariant: a point has no fundamental three-cycle. -/
theorem not_isClosedActionValue_point (CS : AddCircle (1 : ℝ)) :
    ¬ (data (1 / 4)).IsClosedActionValue (P := bundle (EuclideanSpace ℝ (Fin 0)))
      (Manifold.Orientation.ofModel (𝓡 0)
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation)
      (0 : ∀ q : (bundle (EuclideanSpace ℝ (Fin 0))).E,
        TangentSpace (𝓡 0) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) CS := by
  rintro ⟨-, ⟨-, x, -⟩, -⟩
  simpa using x.isFundamentalCycle.1

end Empty

section Cylinder

/-- The action on the cylinder of the trivial group with the edge cochain: the section
`(F, y) ↦ exp (2πi a ∑ n F (τ v₀))` of the line of the two ends. -/
theorem exists_isExponentiatedAction_cylinder [MulAction Unit Unit] (a : ℝ) :
    ∃ s : (data a).line (cylinderEnds.orientation)
        (0 : ∀ q : (bundle cylinderEnds.carrier).E,
          TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit),
      (∀ F y, s.1 F y =
        (Circle.exp (2 * Real.pi * (a * vertexSum (fun q => (F.1 q : ℝ)) y.chain)) : ℂ)) ∧
      (data a).IsExponentiatedAction (sphereCylinder.orientation)
        sphereCylinder.contMDiff_outEnd (P := bundle sphereCylinder.carrier)
        (Q := bundle cylinderEnds.carrier) sphereCylinder.outEnd
        (0 : ∀ p : (bundle sphereCylinder.carrier).E,
          TangentSpace (𝓡∂ 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
        sphereCylinder.isBoundary_outEnd outEnd_mem_connectionMaps (fun _ => rfl) s :=
  ⟨⟨_, vertexSection_mem a (cylinderEnds.orientation)⟩, fun _ _ => rfl,
    isExponentiatedAction_vertexSection a _ _ sphereCylinder.contMDiff_outEnd
      sphereCylinder.isBoundary_outEnd⟩

/-- The action on the cylinder is no number: with `a = 1/4` it takes values at two cycles of its boundary
whose quotient is `-i`. -/
theorem exists_action_cylinder_ne [MulAction Unit Unit]
    (s : (data (1 / 4)).line (cylinderEnds.orientation)
      (0 : ∀ q : (bundle cylinderEnds.carrier).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
    (hs : (data (1 / 4)).IsExponentiatedAction (sphereCylinder.orientation)
      sphereCylinder.contMDiff_outEnd (P := bundle sphereCylinder.carrier)
      (Q := bundle cylinderEnds.carrier) sphereCylinder.outEnd
      (0 : ∀ p : (bundle sphereCylinder.carrier).E,
        TangentSpace (𝓡∂ 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
      sphereCylinder.isBoundary_outEnd outEnd_mem_connectionMaps (fun _ => rfl) s) :
    ∃ F y₀ y₁, s.1 F y₀ ≠ 0 ∧ s.1 F y₁ = -Complex.I * s.1 F y₀ := by
  obtain ⟨g, hg, y₀, y₁, x₀, x₁, hx₀, hx₁, hd⟩ := exists_cylinder_cycles
  let F : PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ p : (bundle sphereCylinder.carrier).E,
        TangentSpace (𝓡∂ 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
    ⟨g, hg, fun _ _ => rfl, fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  let F' : PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ q : (bundle cylinderEnds.carrier).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
    ⟨g ∘ sphereCylinder.outEnd, hg.comp sphereCylinder.contMDiff_outEnd, fun _ _ => rfl,
      fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  have e₀ := (hs F F' x₀ y₀ g hg rfl hx₀ fun _ => rfl).trans (cochainPhase_pushChain _ hg _)
  have e₁ := (hs F F' x₁ y₁ g hg rfl hx₁ fun _ => rfl).trans (cochainPhase_pushChain _ hg _)
  rw [hx₀, vertexSum_pushChain] at e₀
  rw [hx₁, vertexSum_pushChain, hd, mul_sub, mul_sub, Circle.exp_sub, Circle.coe_div, ← e₀] at e₁
  refine ⟨F', y₀, y₁, by rw [e₀]; exact Circle.coe_ne_zero _, e₁.trans ?_⟩
  rw [show 2 * Real.pi * (1 / 4 * 1) = Real.pi / 2 by ring, Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
  ring

/-- The cylinder has a boundary, so no invariant in `ℝ/ℤ`, also for the zero cochain, whose value
at every chain is zero. -/
theorem not_isClosedActionValue_cylinder [MulAction Unit Unit] (CS : AddCircle (1 : ℝ)) :
    ¬ (data 0).IsClosedActionValue (P := bundle sphereCylinder.carrier) sphereCylinder.orientation
      (0 : ∀ p : (bundle sphereCylinder.carrier).E,
        TangentSpace (𝓡∂ 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) CS := fun h => by
  have hy : Nonempty cylinderEnds.carrier :=
    ⟨Sum.inl ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact Set.notMem_empty _ (h.1 ▸ sphereCylinder.isBoundary_outEnd.2.2.1 ▸
    Set.mem_range_self (Classical.arbitrary cylinderEnds.carrier))

end Cylinder

section Closed

variable [MulAction Unit Unit] (a : ℝ) {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {o : Manifold.Orientation (𝓡 3) X}

/-- For the trivial group a closed three-manifold with a fundamental cycle has the invariant
zero. -/
theorem isClosedActionValue_zero (x : Manifold.SmoothFundamentalCycle o 3) :
    (data a).IsClosedActionValue (P := bundle X) o
      (0 : ∀ p : (bundle X).E, TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) 0 := by
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty,
    ⟨⟨fun _ => (0 : ℝ), contMDiff_const, fun _ _ => rfl, fun _ =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    x, fun _ => (0 : ℝ), contMDiff_const, fun _ => rfl⟩, fun F x f hf _ => ?_⟩
  show ((edgeCochain a _ : ℝ) : AddCircle (1 : ℝ)) = 0
  erw [edgeCochain_eq]
  rw [Manifold.chainBoundary_pushChain hf 2, x.chainBoundary_eq_zero]
  simp

/-- The three-sphere has the invariant zero and no other. -/
theorem isClosedActionValue_sphere_iff (CS : AddCircle (1 : ℝ)) :
    (data (1 / 4)).IsClosedActionValue
      (P := bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (Manifold.sphereOrientation 3)
      (0 : ∀ p : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).E,
        TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) CS ↔ CS = 0 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    Manifold.exists_smooth_retraction (n := 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  obtain ⟨c, -, hc⟩ := Manifold.exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι
    (Manifold.sphereOrientation 3) (n := 2) (by simp)
  have h0 := isClosedActionValue_zero (1 / 4) ⟨c, hc⟩
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  rw [← hall F x f hf hfF, h0.2.2 F x f hf hfF]

end Closed

section Circle

open Manifold ChernSimons.CircleAction
open ChernSimons.TrivialisedFields (product)
open Real (pi)

set_option maxSynthPendingDepth 3

attribute [local instance] PrincipalBundle.rightMulAction

variable (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
  (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))

/-- For the circle the connection `c (sin (2π x₀) dx₁ + cos (2π x₀) dx₂)`, `c = √(π / 2)`, on the
three-torus has the invariant a quarter and no other. -/
theorem isClosedActionValue_circle_torus_iff (CS : AddCircle (1 : ℝ)) :
    D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
      (torusConnection (Real.sqrt (pi / 2))) CS ↔ CS = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) :=
  ⟨fun h => closedActionValue_unique D h (isClosedActionValue_quarter D),
    fun h => h ▸ isClosedActionValue_quarter D⟩

/-- Zero and the negative of a quarter are not the invariant of that connection. -/
theorem not_isClosedActionValue_circle_torus :
    (¬ D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
      (torusConnection (Real.sqrt (pi / 2))) 0) ∧
    ¬ D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
      (torusConnection (Real.sqrt (pi / 2))) ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) := by
  constructor
  · intro h
    have e := ((isClosedActionValue_circle_torus_iff D _).1 h).symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e
    rw [zsmul_eq_mul, mul_one] at hn
    have : (4 * n : ℤ) = 1 := by
      exact_mod_cast (by rw [hn]; norm_num : (4 : ℝ) * (n : ℝ) = 1)
    omega
  · intro h
    have e := ((isClosedActionValue_circle_torus_iff D _).1 h).symm
    rw [← sub_eq_zero, ← AddCircle.coe_sub] at e
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e
    rw [zsmul_eq_mul, mul_one] at hn
    have : (2 * n : ℤ) = 1 := by
      exact_mod_cast (by rw [hn]; norm_num : (2 : ℝ) * (n : ℝ) = 1)
    omega

/-- For the circle two connections on the cylinder over the two-torus that agree on the boundary
have actions in the same line, and the second is `i` times the first: the action depends on the
interior. -/
theorem exists_action_circle_cylinder :
    ∃ s₀ s₁ : D.line slabEnds.orientation endConnection,
      D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap (slabConnection 0)
        slab.isBoundary_outEnd (endMap_mem_connectionMaps 0) (fun _ => rfl) s₀ ∧
      D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
        (slabConnection (Real.sqrt (pi / 2))) slab.isBoundary_outEnd
        (endMap_mem_connectionMaps (Real.sqrt (pi / 2))) (fun _ => rfl) s₁ ∧
      s₁ = Complex.I • s₀ ∧ s₁ ≠ s₀ := by
  obtain ⟨⟨s₀, hs₀, -⟩, -⟩ := existsUnique_isExponentiatedAction D
    (hψ := endMap_mem_connectionMaps 0) (hψj := fun _ => rfl) (isConnection_slabConnection 0)
    isConnection_endConnection slab.contMDiff_outEnd slab.isBoundary_outEnd
  obtain ⟨⟨s₁, hs₁, -⟩, -⟩ := existsUnique_isExponentiatedAction D
    (hψ := endMap_mem_connectionMaps (Real.sqrt (pi / 2))) (hψj := fun _ => rfl)
    (isConnection_slabConnection (Real.sqrt (pi / 2)))
    isConnection_endConnection slab.contMDiff_outEnd slab.isBoundary_outEnd
  exact ⟨s₀, s₁, hs₀, hs₁, eq_I_smul_of_isExponentiatedAction D hs₀ hs₁,
    ne_of_isExponentiatedAction D hs₀ hs₁⟩

/-- Such data exist, so the invariant a quarter is attained. -/
theorem exists_universalData_circle_torus :
    ∃ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)),
      D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
        (torusConnection (Real.sqrt (pi / 2))) ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) :=
  (ChernSimons.Universal.nonempty_universalData (𝓡 1)
    CircleLevel.isUniversalPrincipalBundle_circle _).elim fun D =>
      ⟨D, isClosedActionValue_quarter D⟩

end Circle

section Torus

open Manifold FiniteLevel

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup

/-- For the group `(ℤ / 4)³` the bundle `x ↦ 4 x` over the torus has the invariant one quarter:
classifying maps exist, and every one gives this value on every fundamental cycle. -/
theorem isClosedActionValue_torus :
    FiniteLevel.data.IsClosedActionValue (P := FiniteLevel.torus) (FlatTorus.orientation 3)
      (0 : ∀ p : FiniteLevel.torus.E,
        TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) FiniteLevel.Gauge)
      ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, ?_, fun F x f hf hfF => ?_⟩
  · obtain ⟨F, hF⟩ := FiniteLevel.data.exists_connectionMap (𝓡 3)
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) (𝓡 3) FiniteLevel.torus
      isSmooth_torus 0 isConnection_torus
    obtain ⟨f, hf, hfF⟩ := isSmooth_torus.exists_baseMap FiniteLevel.data.isSmooth hF.1 hF.2.1
    exact ⟨⟨F, hF⟩, ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩, f, hf, hfF⟩
  · exact (FiniteLevel.data.coe_cochain_pushChain_eq isConnection_torus F.2 F.2 hf hf hfF hfF x
      ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩).trans
      (congrArg _ (cochain_sweepCycle F.2 hf hfF))

/-- The invariant of this flat bundle is not zero: it is no function of the curvature and the
manifold alone. -/
theorem not_isClosedActionValue_torus_zero :
    ¬ FiniteLevel.data.IsClosedActionValue (P := FiniteLevel.torus) (FlatTorus.orientation 3)
      (0 : ∀ p : FiniteLevel.torus.E,
        TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra (𝓡 0) FiniteLevel.Gauge) 0 := by
  intro h
  obtain ⟨-, ⟨F, x, f, hf, hfF⟩, hall⟩ := h
  have e := (isClosedActionValue_torus.2.2 F x f hf hfF).symm.trans (hall F x f hf hfF)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e
  rw [zsmul_eq_mul, mul_one] at hn
  have : (4 * n : ℤ) = 1 := by
    exact_mod_cast (by rw [hn]; norm_num : (4 : ℝ) * (n : ℝ) = 1)
  omega

end Torus

end

end ChernSimons.ActionSanity
