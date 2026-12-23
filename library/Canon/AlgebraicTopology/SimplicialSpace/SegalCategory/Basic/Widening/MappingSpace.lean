import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic

universe u

open CategoryTheory Simplicial SimplexCategory unitInterval

namespace SegalCategoryMappingSpaceWidening

/-- The Čech nerve of `ℝ`, `X_n = ℝ^{n+1}`, faces and degeneracies by precomposition. -/
def cech : SimplicialObject DeltaGenerated.{0} where
  obj n := DeltaGenerated.of (Fin (n.unop.len + 1) → ℝ)
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => x ∘ f.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Čech nerve of `ℝ` is not a Segal category: its space of objects `X₀ = ℝ` is not
discrete. -/
theorem not_isSegalCategory_cech : ¬ cech.IsSegalCategory := by
  rintro ⟨hd, -⟩
  change DiscreteTopology (Fin 1 → ℝ) at hd
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (0 : Fin 1 → ℝ) 1
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  have := congrFun (γ.source.symm.trans (h.trans γ.target)) 0
  simp at this

/-- In the Čech nerve of `ℝ` every point of `X(a, b)` is the edge `(a, b)` (source `a`,
target `b`). -/
theorem homFiber_cech (a b : cech _⦋0⦌) (f : cech.homFiber a b) : f.1 = ![a 0, b 0] := by
  obtain ⟨f, ha, hb⟩ := f
  funext i
  fin_cases i
  · exact congrFun ha 0
  · exact congrFun hb 0

/-- In the Čech nerve of `ℝ`, `X(a, b)` is nonempty: it contains the edge `(a, b)`. -/
theorem homFiber_cech_nonempty (a b : cech _⦋0⦌) : Nonempty (cech.homFiber a b) :=
  ⟨⟨![a 0, b 0], funext fun i => by fin_cases i; rfl, funext fun i => by fin_cases i; rfl⟩⟩

/-- In the Čech nerve of `ℝ` every point of `X(a, b, c)` is the triangle `(a, b, c)`. -/
theorem homFiber₃_cech (a b c : cech _⦋0⦌) (s : cech.homFiber₃ a b c) :
    s.1 = ![a 0, b 0, c 0] := by
  obtain ⟨s, ha, hb, hc⟩ := s
  funext i
  fin_cases i
  · exact congrFun ha 0
  · exact congrFun hb 0
  · exact congrFun hc 0

/-- In the Čech nerve of `ℝ` the faces `d₂ : X(a, b, c) → X(a, b)`, `d₀ : X(a, b, c) → X(b, c)`
and `d₁ : X(a, b, c) → X(a, c)` send the triangle `(x₀, x₁, x₂)` to its edges `(x₀, x₁)`,
`(x₁, x₂)` and `(x₀, x₂)`. -/
theorem homFiber₃_faces_cech (a b c : cech _⦋0⦌) (s : cech.homFiber₃ a b c) :
    (SimplicialObject.homFiber₃.fst s).1 = ![s.1 0, s.1 1] ∧
      (SimplicialObject.homFiber₃.snd s).1 = ![s.1 1, s.1 2] ∧
      (SimplicialObject.homFiber₃.comp s).1 = ![s.1 0, s.1 2] := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;> rfl

/-- For a Segal category `X` (so `X₀` discrete) the mapping space `X(a, b)` is an open and closed
subset of the space of edges `X₁`. -/
theorem isClopen_homFiber (X : SimplicialObject DeltaGenerated.{u}) (h : X.IsSegalCategory)
    (a b : X _⦋0⦌) :
    IsClopen {f : X _⦋1⦌ | (X.δ 1).hom.hom f = a ∧ (X.δ 0).hom.hom f = b} := by
  have := h.1
  exact ((isClopen_discrete {a}).preimage (X.δ 1).hom.hom.continuous).inter
    ((isClopen_discrete {b}).preimage (X.δ 0).hom.hom.continuous)

/-- In the Čech nerve of `ℝ` the mapping space `X(a, b)` is not an open and closed subset of
`X₁ = ℝ²`: it is the single point `(a, b)` of a connected space. -/
theorem not_isClopen_homFiber_cech (a b : cech _⦋0⦌) :
    ¬ IsClopen {f : cech _⦋1⦌ | (cech.δ 1).hom.hom f = a ∧ (cech.δ 0).hom.hom f = b} := by
  intro h
  have : PreconnectedSpace (cech _⦋1⦌) := inferInstanceAs (PreconnectedSpace (Fin (1 + 1) → ℝ))
  have hu := h.eq_univ
    ⟨(show cech _⦋1⦌ from ![a 0, b 0]), funext fun i => by fin_cases i; rfl,
      funext fun i => by fin_cases i; rfl⟩
  have hmem := (Set.eq_univ_iff_forall.mp hu (show cech _⦋1⦌ from ![a 0 + 1, b 0])).1
  have h0 := congrFun hmem 0
  change a 0 + 1 = a 0 at h0
  linarith

end SegalCategoryMappingSpaceWidening
