import Canon.CategoryTheory.Presentable.DGCategory.LeftModuleObject

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  Opposite

namespace LeftModuleObjectSanity

open SSet SSet.nerveSimplexCategoryOp

/-- The unmarked part followed by `φ` is the identity of `N(Δᵒᵖ)` (`φ ∘ incl = 𝟭`). -/
theorem unmarkedIncl_comp_markedToBase :
    unmarkedIncl.{u} ≫ markedToBase.{u} = 𝟙 nerveSimplexCategoryOp.{u} := rfl

/-- The unmarked part misses the marked objects: the vertex `[n]` of `N(Δᵒᵖ)` goes to `[n]`,
not to `[n]+`. -/
theorem unmarkedIncl_vertex_ne (n : ℕ) :
    unmarkedIncl.{u}.app _ (vertex.{u} n) ≠ deltaPlusVertex.{u} (.plusPt n) := by
  intro h
  have h0 := congrArg (fun x : deltaPlusOpNerve.{u} _⦋0⦌ => (x.down.obj 0).unop) h
  change DeltaPlus.bare n = DeltaPlus.plusPt n at h0
  cases h0

/-- The Segal map `[0]+ ⟶ [n]+`, `0 ↦ n`, `+ ↦ +` is inert: under `φ` it is `[1] ⟶ [n + 1]`,
`0 ↦ n, 1 ↦ n + 1`, the last interval. -/
theorem isInert_segalEdge (n : ℕ) : DeltaPlus.IsInert (DeltaPlus.segalEdge n) := by
  intro j
  fin_cases j
  · rfl
  · rfl

/-- The map `[n] ⟶ [n]+`, `i ↦ i` is inert: under `φ` it is `[n] ⟶ [n + 1]`, the first
interval. -/
theorem isInert_unitIncl (n : ℕ) : DeltaPlus.IsInert (DeltaPlus.unitIncl n) := by
  intro j
  exact (Nat.zero_add _).symm

/-- `φ` sends the Segal map `[0]+ ⟶ [n]+`, `0 ↦ n`, to the last Segal map
`ρⁿ : [1] ⟶ [n + 1]`, `0 ↦ n, 1 ↦ n + 1`. -/
theorem toSimplex_map_segalEdge (n : ℕ) :
    DeltaPlus.toSimplex.map (DeltaPlus.segalEdge n) = SimplexCategory.mkOfSucc (Fin.last n) := by
  ext j
  fin_cases j
  · rfl
  · rfl

/-- Non-instance (the action `A ⊗ M ⟶ M`): the action map
`[0]+ ⟶ [1]+`, `0 ↦ 0`, `+ ↦ +` is not inert, though it reaches the marked vertex: under `φ` it
is `[1] ⟶ [2]`, `0 ↦ 0, 1 ↦ 2`. -/
theorem not_isInert_actionEdge : ¬ DeltaPlus.IsInert DeltaPlus.actionEdge := by
  intro h
  have h1 := h 1
  revert h1
  decide

/-- The marked vertex goes on the last vertex: `N(φᵒᵖ)` sends the Segal map `[0]+ ⟶ [n]+` to
the last Segal map `ρⁿ : [1] ⟶ [n + 1]` of `Δ`, `0 ↦ n, 1 ↦ n + 1` (not to the first one). -/
theorem markedToBase_segalEdge (n : ℕ) :
    markedToBase.{u}.app _ (deltaPlusEdge.{u} (DeltaPlus.segalEdge n)) =
      edge.{u} (SimplexCategory.mkOfSucc (Fin.last n)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change AsSmall.up.map (DeltaPlus.toSimplex.map (DeltaPlus.segalEdge n)).op =
    AsSmall.up.map (SimplexCategory.mkOfSucc (Fin.last n)).op
  rw [toSimplex_map_segalEdge]
  rfl

section

variable {M : MonoidalInfinityCategory.{u}} {A : M.AlgebraObject}

theorem isCocartesianEdge_segalEdge (N : MonoidalInfinityCategory.LeftModuleObject A) (n : ℕ) :
    IsCocartesianEdge M.proj (N.sec.app _ (deltaPlusEdge (DeltaPlus.segalEdge n))) :=
  N.map_inert _ (isInert_segalEdge n)

/-- Consequence: the module sits in `C`: its object lies over `[1]` (the marked vertex `+`
of `[0]+` is the last vertex of `φ [0]+ = [1]`). -/
theorem proj_obj (N : MonoidalInfinityCategory.LeftModuleObject A) :
    M.proj.app _ N.obj = vertex.{u} 1 := by
  change (N.sec ≫ M.proj).app _ _ = _
  rw [N.sec_proj]
  exact ComposableArrows.ext₀ rfl

end

/-- A constant map sends every vertex to its value. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
  simp only [op_id, Functor.map_id_apply]

/-- The fiber of an identity is a point. -/
noncomputable def isTerminalFiberId {X : SSet.{u}} (x : X _⦋0⦌) : IsTerminal (fiber (𝟙 X) x) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 X) (const (X := Δ[0]) x))).symm

/-- The fiber inclusion of an identity is the constant map. -/
theorem fiber_fst_id {X : SSet.{u}} (x : X _⦋0⦌) :
    pullback.fst (𝟙 X) (const (X := Δ[0]) x) = const x := by
  simpa using pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) x)

/-- The source vertex of the edge of `f : [m] ⟶ [n]` is `[n]`. -/
theorem edge_vertex_zero {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (yonedaEquiv.symm (edge.{u} f)).app _ (stdSimplex.obj₀Equiv.symm 0) = vertex n :=
  ComposableArrows.ext₀ rfl

/-- The target vertex of the edge of `f : [m] ⟶ [n]` is `[m]`. -/
theorem edge_vertex_one {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (yonedaEquiv.symm (edge.{u} f)).app _ (stdSimplex.obj₀Equiv.symm 1) = vertex m :=
  ComposableArrows.ext₀ rfl

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := by
  intro A
  let e : sHom A X ≅ sHom A Y :=
    { hom := eHomWhiskerLeft SSet A f
      inv := eHomWhiskerLeft SSet A (inv f)
      hom_inv_id := by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
      inv_hom_id := by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id] }
  exact (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor

/-- The Segal transports of the identity of `N(Δᵒᵖ)`: the constant homotopies along `ρⁱ`. -/
noncomputable def segalTransportId (n : ℕ) : SegalTransport (𝟙 nerveSimplexCategoryOp.{u}) n where
  proj _ := (isTerminalFiberId _).from _
  transport i := snd _ _ ≫ yonedaEquiv.symm (edge (SimplexCategory.mkOfSucc i))
  transport_over _ := Category.comp_id _
  transport_zero _ := by rw [fiber_fst_id, lift_snd_assoc, const_comp, edge_vertex_zero]
  transport_one _ := by
    rw [fiber_fst_id, comp_const, lift_snd_assoc, const_comp, edge_vertex_one]
  transport_cocartesian _ _ := isCocartesianEdge_id _

/-- `𝟙 : N(Δᵒᵖ) ⟶ N(Δᵒᵖ)` is a monoidal ∞-category (the point). -/
theorem isMonoidalFibration_id : IsMonoidalFibration (𝟙 nerveSimplexCategoryOp.{u}) where
  innerFibration := ⟨innerFibrations.id_mem _⟩
  exists_cocartesian f x :=
    ⟨edge f, (by rw [fiber_fst_id, const_app_zero]; exact ComposableArrows.ext₀ rfl), rfl,
      isCocartesianEdge_id _⟩
  segal n := ⟨segalTransportId n, by
    have : IsIso (Pi.lift (segalTransportId.{u} n).proj) :=
      ⟨⟨(isTerminalFiberId _).from _, (isTerminalFiberId _).hom_ext _ _,
        Pi.hom_ext _ _ fun _ => (isTerminalFiberId _).hom_ext _ _⟩⟩
    exact isCategoricalEquivalence_of_isIso _⟩

/-- The terminal monoidal ∞-category. -/
noncomputable def terminalMonoidal : MonoidalInfinityCategory.{u} :=
  ⟨_, 𝟙 _, isMonoidalFibration_id⟩

/-- The unit algebra of the terminal monoidal ∞-category: the identity section. -/
noncomputable def terminalAlgebra : terminalMonoidal.{u}.AlgebraObject :=
  ⟨𝟙 _, Category.comp_id _, fun _ _ => isCocartesianEdge_id _⟩

/-- Degenerate case: the unit algebra of the terminal monoidal ∞-category is a left module over
itself: the diagram `N(φᵒᵖ)` itself (every edge is coCartesian for an identity). -/
noncomputable def terminalModule :
    MonoidalInfinityCategory.LeftModuleObject terminalAlgebra.{u} where
  sec := markedToBase
  sec_proj := Category.comp_id _
  sec_restrict := unmarkedIncl_comp_markedToBase
  map_inert _ _ := isCocartesianEdge_id _

/-- The module of the terminal example sits at the vertex `[1]` (its object is `φ [0]+`). -/
theorem terminalModule_obj : terminalModule.{u}.obj = vertex.{u} 1 :=
  ComposableArrows.ext₀ rfl

end LeftModuleObjectSanity
