import Canon.AlgebraicTopology.SimplicialSet.Marked.Stratified

universe u

namespace SSet.Stratified

open CategoryTheory Simplicial Opposite

/-- `(−)♭ ⊣ (−)₀ ⊣ (−)♯`, and both composites with `(−)₀` are the identity of `sSet`. -/
theorem minimal_forget_maximal_adjoint :
    Nonempty (minimalFunctor.{u} ⊣ forget) ∧ Nonempty (forget.{u} ⊣ maximalFunctor) ∧
      minimalFunctor.{u} ⋙ forget = 𝟭 _ ∧ maximalFunctor.{u} ⋙ forget = 𝟭 _ :=
  ⟨⟨Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := Hom.hom f
          invFun g := ⟨g, fun n _ h ↦ Y.degenerate_subset n (degenerate_app_apply h g)⟩
          left_inv _ := rfl
          right_inv _ := rfl } }⟩,
   ⟨Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ⟨f, fun _ _ _ ↦ trivial⟩
          invFun g := Hom.hom g
          left_inv _ := rfl
          right_inv _ := rfl } }⟩, rfl, rfl⟩

/-- `(−)♯ ⊣ core`: a map `X♯ ⟶ Y` is a map from `X` into the core of `Y`. -/
theorem maximalFunctor_adj_coreFunctor : Nonempty (maximalFunctor.{u} ⊣ coreFunctor) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := Subcomplex.lift (Hom.hom f) <| by
            rintro _ _ ⟨x, rfl⟩ k g _
            rw [← NatTrans.naturality_apply]
            exact Hom.map_thin f k _ trivial
          invFun g := ⟨g ≫ (coreSubcomplex 0 Y).ι, fun k x _ ↦ by
            have h := (g.app _ x).2 k (𝟙 _) (Nat.zero_le k)
            rwa [op_id, Functor.map_id_apply] at h⟩
          left_inv _ := rfl
          right_inv _ := rfl } }⟩

/-- The core contains every vertex of `Y`. -/
theorem mem_core_of_vertex (Y : Stratified.{u}) (x : Y.toSSet _⦋0⦌) :
    ∃ y : (coreFunctor.obj Y) _⦋0⦌, @Subtype.val (Y.toSSet _⦋0⦌) _ y = x :=
  ⟨⟨x, fun k f _ ↦ Y.degenerate_subset k ⟨0, Nat.succ_pos k, f, x, rfl⟩⟩, rfl⟩

/-- The minimal marking of `Δ²` leaves a `2`-simplex not thin: `(−)♭` marks only degeneracies in
dimension `2` too. -/
theorem minimalFunctor_top_not_thin :
    ∃ x : (Δ[2] : SSet.{u}) _⦋2⦌, x ∉ (minimalFunctor.obj (Δ[2] : SSet.{u})).thin 1 :=
  ⟨stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide),
    (mem_nonDegenerate_iff_notMem_degenerate _ _).1
      ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2
        (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> decide))⟩

/-- The maximal marking of `Δ²` makes a nondegenerate `2`-simplex thin: `(−)♯` marks in dimension
`2` too. -/
theorem maximalFunctor_top_thin :
    ∃ x : (Δ[2] : SSet.{u}) _⦋2⦌, x ∈ (maximalFunctor.obj (Δ[2] : SSet.{u})).thin 1 ∧
      x ∉ (Δ[2] : SSet.{u}).degenerate 2 :=
  ⟨stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide), trivial,
    (mem_nonDegenerate_iff_notMem_degenerate _ _).1
      ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2
        (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> decide))⟩

/-- The core tests the simplex itself, not only its edges: there are a marked simplicial set and a
`2`-simplex with every edge thin that is not in the core (`Δ²` with every edge thin and only the
degenerate simplices thin above dimension `1`; the top simplex is not thin). -/
theorem coreFunctor_omits_nonthin_triangle :
    ∃ (X : Stratified.{u}) (x : X.toSSet _⦋2⦌),
      (∀ f : ⦋1⦌ ⟶ ⦋2⦌, X.toSSet.map f.op x ∈ X.thin 0) ∧
        ∀ y : (coreFunctor.obj X) _⦋2⦌, @Subtype.val (X.toSSet _⦋2⦌) _ y ≠ x := by
  refine ⟨⟨Δ[2], fun k ↦ {x | k = 0 ∨ x ∈ Δ[2].degenerate (k + 1)}, fun _ _ h ↦ Or.inr h⟩,
    stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide), fun _ ↦ Or.inl rfl, ?_⟩
  rintro ⟨y, hy⟩ rfl
  have h := hy 1 (𝟙 _) (Nat.zero_le 1)
  rw [op_id, Functor.map_id_apply] at h
  exact h.elim (fun h ↦ Nat.one_ne_zero h) ((mem_nonDegenerate_iff_notMem_degenerate _ _).1
    ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> decide)))

/-- `(−)₀` keeps every simplex, thin or not: the underlying simplicial set of `(Δ¹)♭` has a
nondegenerate edge. -/
theorem forget_minimal_edge_nondegenerate :
    ∃ x : (forget.obj (minimalFunctor.obj (Δ[1] : SSet.{u}))) _⦋1⦌,
      x ∉ (forget.obj (minimalFunctor.obj (Δ[1] : SSet.{u}))).degenerate 1 :=
  ⟨stdSimplex.edge 1 0 1 (by decide),
    (mem_nonDegenerate_iff_notMem_degenerate _ _).1
      ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2
        (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; decide))⟩

/-- On a `1`-trivial marked simplicial set the core is the edge core `SSet.Marked.core` for the
thin edges (the simplices all of whose edges are thin): the two cores agree, and a simplex lies in
the edge core exactly when it lies in `coreFunctor.obj X`. -/
theorem coreFunctor_eq_marked_coreFunctor_of_isNTrivial_one :
    ∀ X : Stratified.{u}, IsNTrivial 1 X →
      (SSet.Marked.core ⟨X.toSSet, X.thin 0, X.degenerate_subset 0⟩ : X.toSSet.Subcomplex) =
          coreSubcomplex 0 X ∧
        ∀ (n : SimplexCategoryᵒᵖ) (x : X.toSSet.obj n),
          x ∈ (SSet.Marked.core ⟨X.toSSet, X.thin 0, X.degenerate_subset 0⟩).obj n ↔
            ∃ y : (coreFunctor.obj X).obj n, @Subtype.val (X.toSSet.obj n) _ y = x := by
  intro X hX
  have h : (SSet.Marked.core ⟨X.toSSet, X.thin 0, X.degenerate_subset 0⟩ :
      X.toSSet.Subcomplex) = coreSubcomplex 0 X := by
    refine Subfunctor.ext (funext fun U ↦ Set.ext fun x ↦
      ⟨fun hx k f _ ↦ ?_, fun hx f ↦ hx 0 f le_rfl⟩)
    rcases k with _ | k
    · exact hx f
    · rw [hX (k + 1) (Nat.le_add_left 1 k)]
      trivial
  have hn := fun n ↦ Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj h) n)
  exact ⟨h, fun n x ↦ ⟨fun hx ↦ ⟨⟨x, (hn n x).1 hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ (hn n _).2 y.2⟩⟩

end SSet.Stratified
