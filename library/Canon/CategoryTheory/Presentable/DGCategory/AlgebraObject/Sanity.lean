import Canon.CategoryTheory.Presentable.DGCategory.AlgebraObject

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  Opposite

namespace SSet

open nerveSimplexCategoryOp

/-- A constant map sends every vertex to its value. -/
private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
  simp only [op_id, Functor.map_id_apply]

/-- The fiber of an identity is a point. -/
noncomputable def isTerminalFiberId {X : SSet.{u}} (x : X _⦋0⦌) : IsTerminal (fiber (𝟙 X) x) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 X) (const (X := Δ[0]) x))).symm

private theorem fiber_fst_id {X : SSet.{u}} (x : X _⦋0⦌) :
    pullback.fst (𝟙 X) (const (X := Δ[0]) x) = const x := by
  simpa using pullback.condition (f := 𝟙 X) (g := const (X := Δ[0]) x)

private theorem edge_vertex_zero {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (yonedaEquiv.symm (edge.{u} f)).app _ (stdSimplex.obj₀Equiv.symm 0) = vertex n :=
  ComposableArrows.ext₀ rfl

private theorem edge_vertex_one {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (yonedaEquiv.symm (edge.{u} f)).app _ (stdSimplex.obj₀Equiv.symm 1) = vertex m :=
  ComposableArrows.ext₀ rfl

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id_dgAlg {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- An isomorphism of simplicial sets is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso_dgAlg {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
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
  transport_cocartesian _ _ := isCocartesianEdge_id_dgAlg _

/-- Degenerate case: `𝟙 : N(Δᵒᵖ) ⟶ N(Δᵒᵖ)` is a monoidal ∞-category (the point, the terminal
monoidal ∞-category). -/
theorem isMonoidalFibration_id : IsMonoidalFibration (𝟙 nerveSimplexCategoryOp.{u}) where
  innerFibration := ⟨innerFibrations.id_mem _⟩
  exists_cocartesian f x :=
    ⟨edge f, (by rw [fiber_fst_id, const_app_zero]; exact ComposableArrows.ext₀ rfl), rfl,
      isCocartesianEdge_id_dgAlg _⟩
  segal n := ⟨segalTransportId n, by
    have : IsIso (Pi.lift (segalTransportId.{u} n).proj) :=
      ⟨⟨(isTerminalFiberId _).from _, (isTerminalFiberId _).hom_ext _ _,
        Pi.hom_ext _ _ fun _ => (isTerminalFiberId _).hom_ext _ _⟩⟩
    exact isCategoricalEquivalence_of_isIso_dgAlg _⟩

/-- The terminal monoidal ∞-category. -/
noncomputable def terminalMonoidal : MonoidalInfinityCategory.{u} :=
  ⟨_, 𝟙 _, isMonoidalFibration_id⟩

/-- Degenerate case: the terminal monoidal ∞-category has exactly one algebra object. -/
theorem algebraObject_terminalMonoidal :
    Nonempty terminalMonoidal.{u}.AlgebraObject ∧ Subsingleton terminalMonoidal.{u}.AlgebraObject :=
  ⟨⟨⟨𝟙 _, Category.comp_id _, fun _ _ => isCocartesianEdge_id_dgAlg _⟩⟩,
    ⟨fun ⟨s, hs, _⟩ ⟨t, ht, _⟩ => by
      change s ≫ 𝟙 _ = 𝟙 _ at hs
      change t ≫ 𝟙 _ = 𝟙 _ at ht
      rw [Category.comp_id] at hs ht
      subst hs ht
      rfl⟩⟩

/-- Characterisation (the unit): the fiber over `[0]` of a monoidal ∞-category is nonempty. -/
theorem nonempty_unit {E : SSet.{u}} {p : E ⟶ nerveSimplexCategoryOp.{u}}
    (hp : IsMonoidalFibration p) : Nonempty ((fiber p (vertex 0)) _⦋0⦌) := by
  obtain ⟨T, hT⟩ := hp.segal 0
  have := hT Δ[0]
  let y : hoFunctor.obj (sHom Δ[0] (∏ᶜ fun _ : Fin 0 => fiber p (vertex 1))) :=
    (hoFunctor.obj.equiv _).symm (yonedaEquiv (toUnit Δ[0] ≫
      eHomEquiv SSet (Pi.lift fun i => Fin.elim0 i)))
  let x := hoFunctor.obj.equiv _ ((hoEHomMap Δ[0] (Pi.lift T.proj)).objPreimage y)
  exact ⟨yonedaEquiv ((eHomEquiv SSet).symm
    (stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x))⟩

/-- Non-instance: a map from a simplicial set without vertices (the empty fibration) is not a
monoidal ∞-category. -/
theorem not_isMonoidalFibration_of_isEmpty {E : SSet.{u}} (p : E ⟶ nerveSimplexCategoryOp.{u})
    [IsEmpty (E _⦋0⦌)] : ¬ IsMonoidalFibration p :=
  fun hp => (nonempty_unit hp).elim fun x => IsEmpty.false ((pullback.fst p _).app _ x)

/-- Characterisation (the tensor product): every vertex of `C^⊗_[2]` has a coCartesian lift over
the active edge `δ 1 : [1] ⟶ [2]`, whose target is the tensor product. -/
theorem exists_tensor (M : MonoidalInfinityCategory.{u})
    (x : (fiber M.proj (vertex 2)) _⦋0⦌) :
    ∃ e : M.total _⦋1⦌, M.total.δ 1 e = (pullback.fst M.proj _).app _ x ∧
      M.proj.app _ e = edge (SimplexCategory.δ (n := 1) 1) ∧ IsCocartesianEdge M.proj e :=
  M.isMonoidalFibration.exists_cocartesian _ x

/-- The Segal map `ρⁱ : [1] ⟶ [n]`, `0 ↦ i, 1 ↦ i + 1`, is convex. -/
theorem isConvex_mkOfSucc {n : ℕ} (i : Fin n) :
    SimplexCategory.IsConvex (SimplexCategory.mkOfSucc i) := by
  intro j
  rcases j with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · simp at hk

/-- Characterisation: an algebra object carries every Segal map `ρⁱ : [n] ⟶ [1]` of `Δᵒᵖ` to a
coCartesian edge, so `A([n])` is `(A, …, A)` in `C^⊗_[n] ≃ Cⁿ`. -/
theorem AlgebraObject.isCocartesianEdge_mkOfSucc {M : MonoidalInfinityCategory.{u}}
    (A : M.AlgebraObject) {n : ℕ} (i : Fin n) :
    IsCocartesianEdge M.proj (A.sec.app _ (edge (SimplexCategory.mkOfSucc i))) :=
  A.map_convex _ (isConvex_mkOfSucc i)

/-- Non-instance: the active map `δ 1 : [1] ⟶ [2]`, `0 ↦ 0, 1 ↦ 2` (the multiplication), is
injective but not convex, so an algebra's multiplication need not be coCartesian. -/
theorem not_isConvex_δ_one : ¬ SimplexCategory.IsConvex (SimplexCategory.δ (n := 1) 1) := by
  intro h
  have h1 := h 1
  revert h1
  decide

end SSet
