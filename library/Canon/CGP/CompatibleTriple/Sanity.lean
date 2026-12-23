/-
Tests for compatible triples.
-/
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.TwoColours
import Canon.Lemmas.RibbonGraph.RoundClassUnique
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.CGP.TripleDiffeomorphism

/-!
# Tests for `CGP.IsCompatible`

The example is the unknot of the 3-sphere coloured by the module `V_α`: the round annulus
`RibbonGraphB.roundGraph (typicalModule r α) d`, directed counterclockwise when `d = true` and
clockwise when `d = false`.  The first cohomology of its complement with coefficients in `ℂ/2ℤ`
is `ℂ/2ℤ`: the class `RibbonGraphB.roundClass _ d _ a` takes the value `a` on a loop that winds
once around the unknot in the counterclockwise sense.

The example with two edges is an unlink of two circles coloured by `X` and `Y`, with the class
`RibbonGraphB.twoColourClass X Y d _ a` that winds around the first circle only: the colour of
each edge is compared with the meridians of that edge and of no other.
-/

namespace CGP.CompatibleTripleSanity

universe u

open CategoryTheory MonoidalCategory RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-- Value. The unknot of the 3-sphere coloured by `V_α`, with the class taking the value `a` on a
loop winding once counterclockwise around it, is a compatible triple exactly when `a`, for the
unknot directed counterclockwise, or `-a`, for the unknot directed clockwise, is the class of
`α + r - 1` modulo `2ℤ`, the degree of `V_α`. -/
theorem isCompatible_roundGraph_typicalModule_iff (r : ℕ) [NeZero r] (α : ℂ) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatible r (roundGraph (typicalModule r α) d) (roundClass (typicalModule r α) d _ a) ↔
      (if d then (1 : ℤ) else -1) • a =
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r α) d
    have h1 := h _ _ (isEdge_roundGraph _ d) μ hμ
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ] at h1
    exact (hasDegree_typicalModule_iff r α _).1 h1
  · intro h e X he μ hμ
    obtain ⟨rfl, rfl⟩ := (isEdge_roundGraph_iff _ d).1 he
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ]
    exact (hasDegree_typicalModule_iff r α _).2 h

/-- Example. The unknot of the 3-sphere directed counterclockwise and coloured by `V_α`, with the
class taking the value `α + r - 1` modulo `2ℤ` on a loop winding once counterclockwise around it,
is a compatible triple. -/
theorem isCompatible_roundGraph_typicalModule (r : ℕ) [NeZero r] (α : ℂ) :
    IsCompatible r (roundGraph (typicalModule r α) true)
      (roundClass (typicalModule r α) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :=
  (isCompatible_roundGraph_typicalModule_iff r α true _).2 (one_zsmul _)

/-- Example. For the unknot directed clockwise the class takes the opposite value on the same
loop: the degree of a colour refers to the direction of its ribbon. -/
theorem isCompatible_roundGraph_typicalModule_reversed (r : ℕ) [NeZero r] (α : ℂ) :
    IsCompatible r (roundGraph (typicalModule r α) false)
      (roundClass (typicalModule r α) false _
        (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) :=
  (isCompatible_roundGraph_typicalModule_iff r α false _).2 (by simp)

/-- Non-example. At `r = 2` the unknot coloured by `V_α` with the zero class is not a compatible
triple unless `α` is an odd integer: the degree of `V_α` is the class of `α + 1`. -/
theorem not_isCompatible_roundGraph_zero (α : ℂ) (hα : ∀ k : ℤ, α ≠ 2 * k + 1) (d : Bool) :
    ¬ IsCompatible 2 (roundGraph (typicalModule 2 α) d) (roundClass (typicalModule 2 α) d _ 0) := by
  rw [isCompatible_roundGraph_typicalModule_iff, smul_zero]
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h.symm)
  refine hα (k - 1) ?_
  rw [zsmul_eq_mul] at hk
  push_cast at hk ⊢
  linear_combination -hk

/-- Non-example. The unknot directed counterclockwise and coloured by `V_α` is not compatible
with the class that suits the other direction, unless `2 (α + r - 1)` is an even integer. -/
theorem not_isCompatible_roundGraph_wrong_direction (r : ℕ) [NeZero r] (α : ℂ)
    (hα : ∀ k : ℤ, α + r - 1 ≠ k) :
    ¬ IsCompatible r (roundGraph (typicalModule r α) true)
      (roundClass (typicalModule r α) true _
        (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) := by
  rw [isCompatible_roundGraph_typicalModule_iff]
  intro h
  rw [if_pos rfl, one_zsmul, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  refine hα k ?_
  rw [zsmul_eq_mul] at hk
  linear_combination (-1 / 2 : ℂ) * hk

/-- Value. For every `α` there is exactly one class of the complement of the unknot coloured by
`V_α` that makes a compatible triple. -/
theorem existsUnique_isCompatible_roundGraph (r : ℕ) [NeZero r] (α : ℂ) (d : Bool) :
    ∃! w, IsCompatible r (roundGraph (typicalModule r α) d) w := by
  refine ⟨roundClass (typicalModule r α) d _
      ((if d then (1 : ℤ) else -1) • ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))),
    (isCompatible_roundGraph_typicalModule_iff r α d _).2 (by cases d <;> simp), ?_⟩
  intro w hw
  obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r α) d
  refine eq_of_evalLoop_meridian_eq _ d hμ _ _ ?_
  rw [(hasDegree_typicalModule_iff r α _).1 (hw _ _ (isEdge_roundGraph _ d) μ hμ),
    evalLoop_roundClass_of_isMeridian _ d _ _ μ hμ]
  cases d <;> simp [roundSign]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. A ribbon graph without ribbons is compatible with every class. -/
theorem isCompatible_of_strands_eq_empty (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (h : T.strands = ∅)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatible r T w :=
  fun e X _ μ hμ => absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty h e μ)

/-- Property. Two classes compatible with the same graph take the same value on the meridians of
every ribbon with a nonzero colour: the class determines, and is determined on meridians by, the
degrees of the colours. -/
theorem evalLoop_eq_of_isCompatible (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w w' : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsCompatible r T w) (h' : IsCompatible r T w') (e : Set M) (X : WeightModuleB r)
    (he : T.IsEdge e X) (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : T.IsMeridian e μ) (lam : ℂ)
    (hlam : Module.End.HasEigenvalue (X.obj.ρ UnrolledSl2.H) lam) :
    singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w' :=
  (h e X he μ hμ lam hlam).symm.trans (h' e X he μ hμ lam hlam)

/-- Property. In a compatible triple every weight of the colour of a ribbon lies in the class
that the cohomology class takes on every meridian of the ribbon. -/
theorem mk_eq_evalLoop_of_isCompatible (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsCompatible r T w) (e : Set M) (X : WeightModuleB r) (he : T.IsEdge e X)
    (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : T.IsMeridian e μ) (lam : ℂ)
    (hlam : Module.End.HasEigenvalue (X.obj.ρ UnrolledSl2.H) lam) :
    (lam : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w :=
  h e X he μ hμ lam hlam

/-- Property. In a compatible triple the colour of every ribbon is homogeneous, of the degree
that the class takes on some closed curve of the complement, a meridian of the ribbon: every
ribbon has a meridian, so the condition bears on every ribbon.  A ribbon is given by one of its
coloured points. -/
theorem exists_hasDegree_of_isCompatible (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsCompatible r T w)
    (z : Σ x : M, TangentSpace I x × TangentSpace I x × WeightModuleB r) (hz : z ∈ T.strands) :
    ∃ (e : Set M) (μ : C(Circle, ↥(T.support)ᶜ)), z.1 ∈ e ∧ T.IsMeridian e μ ∧
      WeightModuleB.hasDegree r
        (singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w) z.2.2.2 := by
  obtain ⟨e, μ, hx, he, hμ⟩ := T.exists_isMeridian_of_mem_strands hz
  exact ⟨e, μ, hx, hμ, h e _ he μ hμ⟩

/-- Property. The drawing does not matter: for the ribbon graph drawn by a drawing, the triple is
compatible exactly when the colour of every ribbon of the diagram has the degree that the class
takes on the meridians of the edge that the ribbon draws. -/
theorem isCompatible_graph_iff (r : ℕ) [NeZero r] (P : InManifold.Drawing (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatible r P.graph w ↔
      ∀ (ρ : Fin P.diagram.graph.ribbons) (μ : C(Circle, ↥(P.graph.support)ᶜ)),
        P.graph.IsMeridian (P.edge ρ) μ →
          WeightModuleB.hasDegree r
            (singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w)
            (P.diagram.colouring.ribbon ρ) := by
  constructor
  · exact fun h ρ μ hμ => h _ _ (P.isEdge ρ) μ hμ
  · intro h e X he μ hμ
    obtain ⟨ρ, rfl, hρ⟩ := P.exists_ribbon_of_isMeridian he hμ
    exact h ρ μ hρ

/-- Property. With the zero class a triple is compatible exactly when every ribbon of the graph,
each taken by its own colour, is homogeneous of degree `0`. -/
theorem isCompatible_zero_iff (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o) :
    IsCompatible r T 0 ↔ ∀ z ∈ T.strands, WeightModuleB.hasDegree r 0 z.2.2.2 := by
  constructor
  · intro h z hz
    obtain ⟨e, μ, -, -, hdeg⟩ := exists_hasDegree_of_isCompatible r T 0 h z hz
    rwa [map_zero] at hdeg
  · intro h e X he μ _
    obtain ⟨z, hz, -, rfl⟩ := he.exists_mem_strands he.nonempty.some_mem
    rw [map_zero]
    exact h z hz

/-- Value. The unlink of two circles coloured by `X` and `Y`, with the class that takes the value
`a` on a loop winding once around the first circle and winds around that circle only, is
compatible exactly when `X` has the degree `± a` and `Y` the degree `0`. -/
theorem isCompatible_twoColour_iff (r : ℕ) [NeZero r] (X Y : WeightModuleB r) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatible r (twoColourDrawing X Y d).graph (twoColourClass X Y d _ a) ↔
      WeightModuleB.hasDegree r (roundSign d • a) X ∧ WeightModuleB.hasDegree r 0 Y := by
  constructor
  · intro h
    obtain ⟨μ₀, h₀⟩ := (twoColourDrawing X Y d).exists_isMeridian (0 : Fin 2)
    obtain ⟨μ₁, h₁⟩ := (twoColourDrawing X Y d).exists_isMeridian (1 : Fin 2)
    have d₀ := h _ _ ((twoColourDrawing X Y d).isEdge (0 : Fin 2)) μ₀ h₀
    have d₁ := h _ _ ((twoColourDrawing X Y d).isEdge (1 : Fin 2)) μ₁ h₁
    rw [evalLoop_twoColourClass_fst X Y d a h₀] at d₀
    rw [evalLoop_twoColourClass_snd X Y d a h₁] at d₁
    exact ⟨d₀, d₁⟩
  · rintro ⟨hX, hY⟩ e Z he μ hμ
    obtain ⟨ρ, rfl, rfl⟩ := (twoColourDrawing X Y d).isEdge_iff.1 he
    obtain rfl | rfl : ρ = (0 : Fin 2) ∨ ρ = (1 : Fin 2) :=
      (Fin.forall_fin_two (p := fun i => i = 0 ∨ i = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ ρ
    · rw [evalLoop_twoColourClass_fst X Y d a hμ]
      exact hX
    · rw [evalLoop_twoColourClass_snd X Y d a hμ]
      exact hY

/-- Example with two edges of different degrees. For odd `r` the unlink coloured by `V_α` and
`V_0` is compatible with the class that takes the value `α + r - 1` around the first circle and
winds around that circle only. -/
theorem isCompatible_twoColour_typicalModule (r : ℕ) [NeZero r] (hr : Odd r) (α : ℂ) :
    IsCompatible r (twoColourDrawing (typicalModule r α) (typicalModule r 0) true).graph
      (twoColourClass (typicalModule r α) (typicalModule r 0) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :=
  (isCompatible_twoColour_iff r _ _ true _).2
    ⟨(hasDegree_typicalModule_iff r α _).2 (one_zsmul _), hasDegree_zero_typicalModule_zero hr⟩

/-- Non-example. One edge of the right degree is not enough: with the zero class the unlink
coloured by `V_0` and `V_α` at `r = 1` is not compatible unless `α` is an even integer. -/
theorem not_isCompatible_twoColour_zero (α : ℂ) (hα : ∀ k : ℤ, α ≠ 2 * k) :
    ¬ IsCompatible 1 (twoColourDrawing (typicalModule 1 0) (typicalModule 1 α) true).graph
      (twoColourClass (typicalModule 1 0) (typicalModule 1 α) true _ 0) := by
  rw [isCompatible_twoColour_iff]
  rintro ⟨-, h⟩
  have h0 := ((hasDegree_typicalModule_iff 1 α 0).1 h).symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
  refine hα k ?_
  rw [zsmul_eq_mul] at hk
  push_cast at hk ⊢
  linear_combination -hk

/-- Property. Compatibility depends only on the triple up to orientation-preserving
diffeomorphism, and so on no surgery presentation. -/
theorem isCompatible_iff_of_isTripleDiffeomorphism {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (r : ℕ) [NeZero r] {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T' : InManifold (WeightModuleB r) o'}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsTripleDiffeomorphism f T w T' w') : IsCompatible r T' w' ↔ IsCompatible r T w :=
  h.isCompatible_iff

end CGP.CompatibleTripleSanity
