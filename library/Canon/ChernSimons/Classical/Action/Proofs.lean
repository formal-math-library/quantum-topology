/-
Proof that the exponentiated Chern–Simons action is a unit vector of the boundary line.
-/
import Canon.ChernSimons.Classical.Action.Statements
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.ChernSimons.Universal.Existence

/-!
# The exponentiated Chern–Simons action: proof

## Main results

* `ChernSimons.chernSimons_exponentiatedAction_of_data`: the action is a unit vector of the line
  of the boundary.
* `ChernSimons.chernSimons_exponentiatedAction_proved`: the same, with the existence of
  universal data.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
-- the binders are those of the statement
set_option linter.unusedSectionVars false

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The numbers `exp (2πi h(F̄_* x))` of a connection on a compact oriented three-manifold form
one unit vector of the line of the boundary, and for a closed manifold are one number.

Route: relative fundamental chains with smooth simplices come from a collar of the boundary, which
makes the manifold a bordism, and from pushing into the interior, a smooth retract
(`Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_push`). The change of the number along a
homotopy of classifying maps is the cylinder phase of its restriction to the boundary, because the
Chern–Weil form vanishes for dimension reasons; a change of chains adds the image of the change of
the boundary cycle and a boundary (`ChernSimons.UniversalData.action_eq_of_eq`). So the numbers are
values of the section fixed by one of them (`ChernSimons.UniversalData.exists_line_generator`), and
for an empty boundary that section has a single value. -/
theorem chernSimons_exponentiatedAction_of_data
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 3) X)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (oY : Manifold.Orientation (𝓡 2) Y)
    (j : Y → X) (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : oY.IsBoundary j o)
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) (P : PrincipalBundle.{0} G X) [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡∂ 3) I IP)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (hA : P.IsConnection I IP hP A)
    {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G Y) [ChartedSpace HQ Q.E]
    [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth (𝓡 2) I IQ)
    (A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (hA' : Q.IsConnection I IQ hQ A')
    (ψ : Q.E → P.E) (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)) :
    (PrincipalBundle.connectionMaps D.connection A).Nonempty ∧
    (∃! s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s) ∧
    (∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
      ∀ F' y', ‖s.1 F' y'‖ = 1) ∧
    (IsEmpty Y → ∃ CS : AddCircle (1 : ℝ), D.IsClosedActionValue o A CS ∧
      ∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
        ∀ F' y', s.1 F' y' = (AddCircle.toCircle CS : ℂ)) := by
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty_threeManifold hA).to_subtype
  obtain ⟨y₀⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface oY
  obtain ⟨x₀, hx₀⟩ := y₀.exists_chainBoundary_eq_push hj hbd
  obtain ⟨f₀, hf₀, hf₀F⟩ := D.exists_baseMap_threeManifold hP F₀
  obtain ⟨u, hu, hu1, hspan⟩ := D.exists_line_generator hA' oY
  let G₀ : PrincipalBundle.connectionMaps D.connection A' :=
    ⟨F₀.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩
  let p₀ : ℂ := D.cochainPhase (Manifold.pushChain hf₀ 3 x₀.chain)
  have hu0 : u G₀ y₀ ≠ 0 := fun h => by simpa [h] using hu1 G₀ y₀
  let s₀ : D.line oY A' := (p₀ / u G₀ y₀) • ⟨u, hu⟩
  have hs₀ : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s₀ :=
    D.action_eq_of_eq hA hj hbd hψ hψj hx₀ hf₀ hf₀F (div_mul_cancel₀ p₀ hu0)
  have hval : ∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s → s.1 G₀ y₀ = p₀ :=
    fun s hs => hs F₀ G₀ x₀ y₀ f₀ hf₀ rfl hx₀ hf₀F
  have huniq : ∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s → s = s₀ := by
    intro s hs
    obtain ⟨c, hc⟩ := hspan s.1 s.2
    have h := hval s hs
    rw [hc] at h
    refine Subtype.ext (hc.trans ?_)
    show c • u = (p₀ / u G₀ y₀) • u
    rw [eq_div_of_mul_eq hu0 (show c * u G₀ y₀ = p₀ from h)]
  refine ⟨⟨F₀.1, F₀.2⟩, ⟨s₀, hs₀, huniq⟩, fun s hs F' y' => ?_, fun hY => ?_⟩
  · rw [huniq s hs]
    show ‖p₀ / u G₀ y₀ * u F' y'‖ = 1
    rw [norm_mul, norm_div, hu1, hu1, D.norm_cochainPhase]
    simp
  have hQ : IsEmpty Q.E := ⟨fun q => hY.false (Q.proj q)⟩
  have hF' : ∀ F' : PrincipalBundle.connectionMaps D.connection A', F' = G₀ := fun F' =>
    Subtype.ext (funext fun q => isEmptyElim q)
  have hy' : ∀ y' : Manifold.SmoothFundamentalCycle oY 2, y' = y₀ := fun y' =>
    Manifold.SmoothFundamentalCycle.chain_injective
      ((Manifold.smoothChain_eq_zero _).trans (Manifold.smoothChain_eq_zero _).symm)
  refine ⟨(D.cochain (Manifold.pushChain hf₀ 3 x₀.chain) : AddCircle (1 : ℝ)),
    ⟨by rw [← hbd.2.2.1, Set.range_eq_empty], ⟨F₀, x₀, f₀, hf₀, hf₀F⟩,
      fun F x f hf hfF => ?_⟩, fun s hs F' y' => ?_⟩
  · have hx : Manifold.chainBoundary 2 x.chain = Manifold.pushChain hj 2 y₀.chain := by
      rw [x.chainBoundary_eq_zero_of_isEmpty hbd, Manifold.smoothChain_eq_zero y₀.chain, map_zero]
    have h := hs₀ F G₀ x y₀ f hf (funext fun q => isEmptyElim q) hx hfF
    rw [hval s₀ hs₀] at h
    exact AddCircle.injective_toCircle one_ne_zero (Circle.ext h.symm)
  · rw [hF' F', hy' y', hval s hs]
    rfl

end ChernSimons

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- The numbers of a connection form one unit vector of the line of the boundary, and universal
data exist.

Route: universal data exist by `ChernSimons.Universal.nonempty_universalData`. For the universal
connection of Narasimhan and Ramanan, which the source assumes, the frames of `ℓ²` of a faithful
unitary representation pull back every connection
(`ChernSimons.Universal.connectionMaps_frameBundle_nonempty`) and two pull backs are homotopic
(`ChernSimons.Universal.exists_connectionFamily_frameBundle`). Departures: the base is not
finite-dimensional, and the form of the level is not taken from the Chern–Weil isomorphism: on the
frames of each `ℂ^N` de Rham's theorem (`Manifold.PeriodRealisation.exists_closedForm_of_isCompact`)
and a transgression (`ChernSimons.Universal.exists_transgression`) give an invariant form with the
periods of the level, and one form serves all `N` (`ChernSimons.Universal.exists_form_periods`), so
the cochain refinement exists because `ℝ` is divisible. For given data, in place of Proposition B.1
of the source, the numbers agree for all choices by `ChernSimons.UniversalData.action_eq_of_eq` and
are values of one section by `ChernSimons.UniversalData.exists_line_generator`
(`ChernSimons.chernSimons_exponentiatedAction_of_data`). -/
theorem chernSimons_exponentiatedAction_proved (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ (D : UniversalData I G ξ lam)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 3) X)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (oY : Manifold.Orientation (𝓡 2) Y)
    (j : Y → X) (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : oY.IsBoundary j o)
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) (P : PrincipalBundle.{0} G X) [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡∂ 3) I IP)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (hA : P.IsConnection I IP hP A)
    {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G Y) [ChartedSpace HQ Q.E]
    [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth (𝓡 2) I IQ)
    (A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (hA' : Q.IsConnection I IQ hQ A')
    (ψ : Q.E → P.E) (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)),
    (PrincipalBundle.connectionMaps D.connection A).Nonempty ∧
    (∃! s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s) ∧
    (∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
      ∀ F' y', ‖s.1 F' y'‖ = 1) ∧
    (IsEmpty Y → ∃ CS : AddCircle (1 : ℝ), D.IsClosedActionValue o A CS ∧
      ∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
        ∀ F' y', s.1 F' y' = (AddCircle.toCircle CS : ℂ)) :=
  ⟨Universal.nonempty_universalData I hξ lam,
    chernSimons_exponentiatedAction_of_data I⟩

end ChernSimons
