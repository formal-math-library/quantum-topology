import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow.Algebra
import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence

universe u

namespace SSet.DeltaPowAlgebraSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The vertex named by a functor `F` names `F`. -/
theorem toHom_ofHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex lies in `Alg^n_M(N)` exactly when its functor carries inert edges to inert edges. -/
theorem mem_deltaPowOperadAlgebras_iff {n : ℕ} {M N : SSet.{u}}
    {π : M ⟶ nerveDeltaPowOp.{u} n} {ρ : N ⟶ nerveDeltaPowOp.{u} n}
    (v : (relativeFunctorSpace π ρ) _⦋0⦌) :
    v ∈ (deltaPowOperadAlgebras π ρ).obj (op ⦋0⦌) ↔
      ∀ e, IsDeltaPowInertEdge π e →
        IsDeltaPowInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  constructor
  · intro hv
    simp only [deltaPowOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    exact hB v hvB
  · intro h
    have hle : Subcomplex.ofSimplex v ≤ deltaPowOperadAlgebras π ρ := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact h
    exact hle _ (Subcomplex.mem_ofSimplex_obj v)

/-- The edge `a → b` of `N(Δ^{n,op})` given by a map `f : b → a` of `Δⁿ`, one map a factor. -/
def powEdge {n : ℕ} {a b : Fin n → SimplexCategory} (f : ∀ k, b k ⟶ a k) :
    (nerveDeltaPowOp.{u} n) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := op (AsSmall.up.obj a)) (X₁ := op (AsSmall.up.obj b))
    (Quiver.Hom.op (AsSmall.up.map (show b ⟶ a from f)))

/-- The edge `([3], [3]) → ([2], [2])` of `N(Δ^{2,op})` given by `(δ 0, δ 3)`: the inclusions of
`{1, 2, 3}` and of `{0, 1, 2}` into `[3]`. Its end is not `C_2`. -/
def edgeThreeTwo : (nerveDeltaPowOp.{u} 2) _⦋1⦌ :=
  powEdge (a := fun _ => ⦋3⦌) (b := fun _ => ⦋2⦌) ![SimplexCategory.δ 0, SimplexCategory.δ 3]

/-- The edge `([2], [2]) → ([1], [1])` of `N(Δ^{2,op})` given by `(δ 0, δ 1)`: in the first factor
the inclusion of `{1, 2}` (inert), in the second the map `0 ↦ 0, 1 ↦ 2` (not inert). -/
def edgeMixed : (nerveDeltaPowOp.{u} 2) _⦋1⦌ :=
  powEdge (a := fun _ => ⦋2⦌) (b := fun _ => ⦋1⦌) ![SimplexCategory.δ 0, SimplexCategory.δ 1]

/-- Definition 3.3 against the standing edges `I → C_n` of Definition 5.1: each `ρ^{i_k}`, the
inclusion of `{i_k, i_k + 1}`, is inert, so every edge `nerveDeltaPowOp.inertEdge m i` is inert. -/
theorem isInert_inertEdge {n : ℕ} (m : Fin n → ℕ) (i : ∀ k, Fin (m k)) :
    IsInertDeltaPowOpEdge (nerveDeltaPowOp.inertEdge.{u} m i) := by
  intro k
  change SimplexCategory.IsInert (SimplexCategory.mkOfSucc (i k))
  refine ⟨(i k : ℕ), (i k).isLt, ?_⟩
  ext (x : Fin 2)
  match x with
  | 0 =>
    show (i k : ℕ) = (0 : ℕ) + i k
    omega
  | 1 =>
    show (i k : ℕ) + 1 = (1 : ℕ) + i k
    omega

/-- At the object `I = ([3], [3])` and `i = (1, 2) ∈ |I|`: the edge `I → C_2` is inert. -/
example : IsInertDeltaPowOpEdge
    (nerveDeltaPowOp.inertEdge.{u} (n := 2) (fun _ => 3) ![1, 2]) :=
  isInert_inertEdge _ _

/-- Definition 3.3: the edge given by `(δ 0, δ 3)`, the inclusions of `{1, 2, 3}` and of
`{0, 1, 2}` into `[3]`, is inert; its end `([2], [2])` is not `C_2`, so it is none of the edges
`I → C_n`. A reading that takes only the edges `I → C_n` as inert fails this. -/
theorem isInert_edgeThreeTwo : IsInertDeltaPowOpEdge edgeThreeTwo.{u} := by
  intro k
  fin_cases k
  · refine ⟨1, ?_, ?_⟩
    · show 1 + 2 ≤ 3
      omega
    · ext x
      fin_cases x <;> rfl
  · refine ⟨0, ?_, ?_⟩
    · show 0 + 2 ≤ 3
      omega
    · ext x
      fin_cases x <;> rfl

/-- Definition 3.3 asks *each* component to be inert: the edge given by `(δ 0, δ 1)` has an inert
first component but its second component `0 ↦ 0, 1 ↦ 2` skips `1`, so it is not inert. A reading
that asks it of some component, or of the first alone, fails this. -/
theorem not_isInert_edgeMixed : ¬ IsInertDeltaPowOpEdge edgeMixed.{u} := by
  intro h
  obtain ⟨j, hj, e⟩ := h 1
  have h0 := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 0 : Fin 3) : ℕ)) e
  have h1 := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 1 : Fin 3) : ℕ)) e
  change (0 : ℕ) = 0 + j at h0
  change (2 : ℕ) = 1 + j at h1
  omega

/-- Definition 5.10 in the trivial case `π = 𝟙`: the edge of `(δ 0, δ 3)` is an inert morphism. -/
theorem isDeltaPowInertEdge_id_edgeThreeTwo :
    IsDeltaPowInertEdge (𝟙 (nerveDeltaPowOp.{u} 2)) edgeThreeTwo :=
  ⟨isInert_edgeThreeTwo, isCocartesianEdge_id _⟩

/-- Definition 5.10 asks both clauses: the edge of `(δ 0, δ 1)` is coCartesian for the identity
but lies over a non-inert edge, so it is not an inert morphism. A reading by coCartesian edges
alone fails this. -/
theorem not_isDeltaPowInertEdge_id_edgeMixed :
    ¬ IsDeltaPowInertEdge (𝟙 (nerveDeltaPowOp.{u} 2)) edgeMixed ∧
      IsCocartesianEdge (𝟙 (nerveDeltaPowOp.{u} 2)) edgeMixed :=
  ⟨fun h => not_isInert_edgeMixed h.1, isCocartesianEdge_id _⟩

/-- Over the identity of `N(Δ^{n,op})` the inert morphisms are exactly the edges over inert
edges. -/
theorem isDeltaPowInertEdge_id_iff {n : ℕ} (e : (nerveDeltaPowOp.{u} n) _⦋1⦌) :
    IsDeltaPowInertEdge (𝟙 (nerveDeltaPowOp.{u} n)) e ↔ IsInertDeltaPowOpEdge e :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_id _⟩⟩

/-- Definition 5.12: the identity of `N(Δ^{2,op})` is a `Δ^{2,op}`-algebra in `N(Δ^{2,op})`, the
inert clause checked edge by edge. -/
theorem id_mem_deltaPowOperadAlgebras_two :
    relativeFunctorSpace.ofHom (𝟙 _) (Category.id_comp (𝟙 (nerveDeltaPowOp.{u} 2))) ∈
      (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} 2)) (𝟙 _)).obj (op ⦋0⦌) := by
  rw [mem_deltaPowOperadAlgebras_iff, toHom_ofHom]
  intro e he
  simpa using he

/-- Definition 5.12: algebras push forward. If `φ : N ⟶ P` lies over `N(Δ^{n,op})` and carries
inert morphisms to inert morphisms, an `M`-algebra `v` in `N` gives the `M`-algebra `φ ∘ v` in `P`.
The inert clause of `v` is used. -/
theorem deltaPowOperadAlgebras_pushforward {n : ℕ} {M N P : SSet.{u}}
    {π : M ⟶ nerveDeltaPowOp.{u} n} {ρ : N ⟶ nerveDeltaPowOp.{u} n}
    {σ : P ⟶ nerveDeltaPowOp.{u} n} (φ : N ⟶ P) (hφ : φ ≫ σ = ρ)
    (hI : ∀ e, IsDeltaPowInertEdge ρ e → IsDeltaPowInertEdge σ (φ.app _ e))
    (v : (relativeFunctorSpace π ρ) _⦋0⦌) (hv : v ∈ (deltaPowOperadAlgebras π ρ).obj (op ⦋0⦌)) :
    relativeFunctorSpace.ofHom (relativeFunctorSpace.toHom v ≫ φ)
        (by rw [Category.assoc, hφ, toHom_comp]) ∈
      (deltaPowOperadAlgebras π σ).obj (op ⦋0⦌) := by
  rw [mem_deltaPowOperadAlgebras_iff, toHom_ofHom]
  rw [mem_deltaPowOperadAlgebras_iff] at hv
  intro e he
  exact hI _ (hv e he)

/-- At `n = 1` Definition 3.3 is the inert class of `Δᵒᵖ`: the edge of `N(Δ^{1,op})` given by
`f : [k] → [l]` is inert exactly when the edge of `N(Δᵒᵖ)` given by `f` is. -/
theorem isInert_powEdge_one_iff {k l : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) :
    IsInertDeltaPowOpEdge
        (powEdge.{u} (n := 1) (a := fun _ => ⦋l⦌) (b := fun _ => ⦋k⦌) (fun _ => f)) ↔
      IsInertDeltaOpEdge.{u} (ULift.up (ComposableArrows.mk₁ f.op)) :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The splitting of the first factor at the edge of `(δ 0, δ 3)`: its first factor `δ 0` is an
inert edge of `N(Δᵒᵖ)` and its other factor `(δ 3)` an inert edge of `N(Δ^{1,op})`. -/
theorem head_tail_edgeThreeTwo :
    IsInertDeltaOpEdge ((nerveDeltaPowOpHead.{u} 1).app _ edgeThreeTwo) ∧
      IsInertDeltaPowOpEdge ((nerveDeltaPowOpTail.{u} 1).app _ edgeThreeTwo) :=
  (isInertDeltaPowOpEdge_iff_head_tail _).1 isInert_edgeThreeTwo

/-- The splitting of the first factor at the edge of `(δ 0, δ 1)`: the first factor `δ 0` is inert,
so by `isInertDeltaPowOpEdge_iff_head_tail` the other factor `(δ 1)` is not. A splitting that took
the last factor as the head fails the first clause (`δ 1 : [1] → [2]` is not inert). -/
theorem head_tail_edgeMixed :
    IsInertDeltaOpEdge ((nerveDeltaPowOpHead.{u} 1).app _ edgeMixed) ∧
      ¬ IsInertDeltaPowOpEdge ((nerveDeltaPowOpTail.{u} 1).app _ edgeMixed) := by
  have hhead : IsInertDeltaOpEdge ((nerveDeltaPowOpHead.{u} 1).app _ edgeMixed) := by
    refine ⟨1, ?_, ?_⟩
    · show 1 + 1 ≤ 2
      omega
    · ext x
      fin_cases x <;> rfl
  refine ⟨hhead, fun htail => not_isInert_edgeMixed ?_⟩
  exact (isInertDeltaPowOpEdge_iff_head_tail _).2 ⟨hhead, htail⟩

/-- The splitting separates the objects `([3], [2])` and `([3], [1])` of `Δ^{2,op}`, which have the
same first factor: the other factors `([2])`, `([1])` differ. A map that kept the first factor
alone fails this. -/
theorem split_vertex_ne :
    (nerveDeltaPowOpSplit.{u} 1).app _ (nerveDeltaPowOp.vertex ![3, 2]) ≠
      (nerveDeltaPowOpSplit.{u} 1).app _ (nerveDeltaPowOp.vertex ![3, 1]) := by
  intro h
  have h' := congrArg
    (fun x : (deltaOpNerve.{u} ⊗ nerveDeltaPowOp.{u} 1) _⦋0⦌ =>
      (AsSmall.down.obj (x.2.obj 0).unop 0).len) h
  change (2 : ℕ) = 1 at h'
  omega

/-- The two vertices of `split_vertex_ne` have the same first factor `[3]`. -/
theorem head_vertex_eq :
    (nerveDeltaPowOpHead.{u} 1).app _ (nerveDeltaPowOp.vertex ![3, 2]) =
      (nerveDeltaPowOpHead.{u} 1).app _ (nerveDeltaPowOp.vertex ![3, 1]) := by
  apply ULift.ext
  apply ComposableArrows.ext₀
  rfl

/-- The splitting is bijective on simplices of every dimension (it is an isomorphism), while the
first factor alone is not injective (`head_vertex_eq`, `split_vertex_ne`). -/
theorem split_bijective (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveDeltaPowOpSplit.{u} n).app k) :=
  ((nerveDeltaPowOpSplitIso.{u} n).app k).toEquiv.bijective

/-- Splitting the edge of `(δ 0, δ 1)` and putting it back together gives the same edge. -/
theorem join_split_edgeMixed :
    (nerveDeltaPowOpJoin.{u} 1).app _ ((nerveDeltaPowOpSplit.{u} 1).app _ edgeMixed) =
      edgeMixed := by
  change ((nerveDeltaPowOpSplitIso.{u} 1).hom ≫ (nerveDeltaPowOpSplitIso.{u} 1).inv).app _
    edgeMixed = edgeMixed
  rw [Iso.hom_inv_id]
  rfl

/-- An edge put together from an edge `e₀` of `N(Δᵒᵖ)` and an edge `e₁` of `N(Δ^{n,op})` is inert
exactly when both are: the join puts `e₀` in the first factor. -/
theorem isInert_join_iff {n : ℕ} (e₀ : deltaOpNerve.{u} _⦋1⦌) (e₁ : (nerveDeltaPowOp.{u} n) _⦋1⦌) :
    IsInertDeltaPowOpEdge ((nerveDeltaPowOpJoin.{u} n).app _ (e₀, e₁)) ↔
      IsInertDeltaOpEdge e₀ ∧ IsInertDeltaPowOpEdge e₁ := by
  rw [isInertDeltaPowOpEdge_iff_head_tail]
  exact Iff.rfl

/-- The edge of `N(Δ^{2,op})` put together from the first factor of the edge of `(δ 0, δ 1)` (the
inert `δ 0`) in front and its other factor (the non-inert `(δ 1)`) behind is not inert: the
non-inert factor is not lost by the join. -/
theorem not_isInert_join_mixed :
    ¬ IsInertDeltaPowOpEdge ((nerveDeltaPowOpJoin.{u} 1).app _
      ((nerveDeltaPowOpHead.{u} 1).app _ edgeMixed, (nerveDeltaPowOpTail.{u} 1).app _ edgeMixed)) :=
  fun h => head_tail_edgeMixed.2 ((isInert_join_iff _ _).1 h).2

/-- A vertex lies in `Alg¹_M(N)` exactly when its functor carries inert edges to inert edges. -/
theorem mem_planarOperadAlgebras_iff {M N : SSet.{u}} {π : M ⟶ deltaOpNerve.{u}}
    {ρ : N ⟶ deltaOpNerve.{u}} (v : (relativeFunctorSpace π ρ) _⦋0⦌) :
    v ∈ (planarOperadAlgebras π ρ).obj (op ⦋0⦌) ↔
      ∀ e, IsPlanarInertEdge π e →
        IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  refine ⟨fun hv => isPlanarInertEdge_of_mem_planarOperadAlgebras hv, fun h => ?_⟩
  have hle : Subcomplex.ofSimplex v ≤ planarOperadAlgebras π ρ := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact h
  exact hle _ (Subcomplex.mem_ofSimplex_obj v)

/-- The object `([1], id)` of `Δ_{/[1]}`. -/
abbrev idOverOne : Over (⦋1⦌ : SimplexCategory) := Over.mk (𝟙 ⦋1⦌)

/-- The object `([0], const 0)` of `Δ_{/[1]}`. -/
abbrev pointOverOne : Over (⦋1⦌ : SimplexCategory) :=
  Over.mk (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The map `([0], const 0) ⟶ ([1], id)` of `Δ_{/[1]}`: the inclusion of the vertex `0`. -/
def vertexZeroIncl : pointOverOne ⟶ idOverOne :=
  Over.homMk (SimplexCategory.δ 1) (by ext i; fin_cases i; rfl)

/-- The edge `([1], id) → ([0], const 0)` of `N((Δ_{/[1]})ᵒᵖ)` of the inclusion of the
vertex `0`. -/
def vertexZeroEdge : (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map vertexZeroIncl.op)

/-- Lemma 4.10 at a named edge: the restriction of `([1], id)` to the vertex `0` is an inert
morphism of `Δᵒᵖ_{/[1]}`: it lies over the inert map `[0] → [1]`, `0 ↦ 0`, and it is coCartesian
(it is not an identity, and `Δᵒᵖ_{/[1]} → Δᵒᵖ` is not an isomorphism). A projection that is not an
opfibration fails the second clause. -/
theorem isPlanarInertEdge_vertexZeroEdge :
    IsPlanarInertEdge bimodulePatternProj.{u} vertexZeroEdge := by
  refine ⟨?_, isCocartesianEdge_bimodulePatternProj _⟩
  change SimplexCategory.IsInert (SimplexCategory.δ (n := 0) 1)
  refine ⟨0, by simp, ?_⟩
  ext i
  fin_cases i
  rfl

/-- The inert edge `[1] → [0]` of `N(Δᵒᵖ)`, opposite to `δ 1 : [0] → [1]`, `0 ↦ 0`. -/
def inertDeltaOpEdge : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 0) 1).op)

/-- The end inclusion at `1` carries the inert edge `[1] → [0]` of `N(Δᵒᵖ)` to an inert morphism of
`Δᵒᵖ_{/[1]}` (the restriction of `([1], const 1)` to its first vertex). -/
theorem isPlanarInertEdge_endpoint_one :
    IsPlanarInertEdge bimodulePatternProj.{u} ((bimoduleEndpoint 1).app _ inertDeltaOpEdge) :=
  isPlanarInertEdge_bimoduleEndpoint 1 _ ⟨⟨0, by show 0 + 0 ≤ 1; omega,
    by ext i; fin_cases i; rfl⟩, isCocartesianEdge_id _⟩

/-- Each end inclusion, as a functor `Δᵒᵖ → Δᵒᵖ_{/[1]}` over `Δᵒᵖ`, is an associative algebra
in `Δᵒᵖ_{/[1]}`: it carries inert edges to inert morphisms. This uses that every edge of
`Δᵒᵖ_{/[1]}` is coCartesian. -/
theorem endpoint_mem_planarOperadAlgebras (ε : Fin 2) :
    relativeFunctorSpace.ofHom (bimoduleEndpoint.{u} ε) (bimoduleEndpoint_comp_proj ε) ∈
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) bimodulePatternProj).obj (op ⦋0⦌) := by
  rw [mem_planarOperadAlgebras_iff, toHom_ofHom]
  exact isPlanarInertEdge_bimoduleEndpoint ε

/-- The identity of `Δᵒᵖ_{/[1]}` is a bimodule in `Δᵒᵖ_{/[1]}`. -/
theorem id_mem_monoidalBimodules_pattern :
    relativeFunctorSpace.ofHom (𝟙 _) (Category.id_comp bimodulePatternProj.{u}) ∈
      (monoidalBimodules bimodulePatternProj.{u}).obj (op ⦋0⦌) := by
  rw [monoidalBimodules, mem_planarOperadAlgebras_iff, toHom_ofHom]
  intro e he
  simpa using he

/-- The identity of `Δᵒᵖ_{/[1]}` as a vertex of `Bimod` of `Δᵒᵖ_{/[1]}`. -/
noncomputable def idBimodulePattern : (monoidalBimodules bimodulePatternProj.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨_, id_mem_monoidalBimodules_pattern⟩

/-- The functor of the algebra at the end `0` of a bimodule `w` is `bimoduleEndpoint 0` followed by
the functor of `w`. -/
theorem toHom_restrictAlg_fst {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (w : (monoidalBimodules q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom
        ((monoidalBimodulesRestrictAlg q ≫ CartesianMonoidalCategory.fst _ _).app _ w).1 =
      bimoduleEndpoint 0 ≫ relativeFunctorSpace.toHom w.1 :=
  relativeFunctorSpace.toHom_precomp _ _ _ w.1

/-- The functor of the algebra at the end `1` of a bimodule `w` is `bimoduleEndpoint 1` followed by
the functor of `w`. -/
theorem toHom_restrictAlg_snd {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (w : (monoidalBimodules q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom
        ((monoidalBimodulesRestrictAlg q ≫ CartesianMonoidalCategory.snd _ _).app _ w).1 =
      bimoduleEndpoint 1 ≫ relativeFunctorSpace.toHom w.1 :=
  relativeFunctorSpace.toHom_precomp _ _ _ w.1

/-- The vertex `[0]` of `N(Δᵒᵖ)`. -/
abbrev deltaOpVertexZero : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))

/-- The two end inclusions differ at the vertex `[0]`. -/
theorem bimoduleEndpoint_zero_ne_one :
    (bimoduleEndpoint.{u} 0).app _ deltaOpVertexZero ≠
      (bimoduleEndpoint.{u} 1).app _ deltaOpVertexZero := by
  intro h
  have h' := congrArg (fun x : (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋0⦌ =>
    ((AsSmall.down.obj (x.obj 0)).unop.hom.toOrderHom 0 : Fin 2)) h
  change (0 : Fin 2) = 1 at h'
  exact absurd h' (by decide)

/-- Definition 5.43 at `n = 0`, at the identity bimodule of `Δᵒᵖ_{/[1]}`: its two algebras are the
two end inclusions, and they differ. A restriction that used one end twice fails this. -/
theorem restrictAlg_id_ends :
    relativeFunctorSpace.toHom ((monoidalBimodulesRestrictAlg bimodulePatternProj.{u} ≫
        CartesianMonoidalCategory.fst _ _).app _ idBimodulePattern).1 = bimoduleEndpoint 0 ∧
      relativeFunctorSpace.toHom ((monoidalBimodulesRestrictAlg bimodulePatternProj.{u} ≫
        CartesianMonoidalCategory.snd _ _).app _ idBimodulePattern).1 = bimoduleEndpoint 1 ∧
      bimoduleEndpoint.{u} 0 ≠ bimoduleEndpoint 1 := by
  refine ⟨?_, ?_, fun h => bimoduleEndpoint_zero_ne_one (congrArg (fun F =>
    F.app _ deltaOpVertexZero) h)⟩
  · rw [toHom_restrictAlg_fst]
    change bimoduleEndpoint 0 ≫ relativeFunctorSpace.toHom
      (relativeFunctorSpace.ofHom (𝟙 _) (Category.id_comp bimodulePatternProj.{u})) = _
    rw [toHom_ofHom, Category.comp_id]
  · rw [toHom_restrictAlg_snd]
    change bimoduleEndpoint 1 ≫ relativeFunctorSpace.toHom
      (relativeFunctorSpace.ofHom (𝟙 _) (Category.id_comp bimodulePatternProj.{u})) = _
    rw [toHom_ofHom, Category.comp_id]

/-- `SSet.monoidalBimodulesRestrictAlg_ι` in `Δᵒᵖ_{/[1]}`, at its identity bimodule: read in
functors over `Δᵒᵖ`, the end at `0` of the restriction to algebras is the earlier restriction
`SSet.monoidalBimodulesRestrict`. -/
theorem restrictAlg_ι_idBimodulePattern :
    ((monoidalBimodulesRestrictAlg bimodulePatternProj.{u} ≫
        ((planarOperadAlgebras (𝟙 deltaOpNerve.{u}) bimodulePatternProj).ι ⊗ₘ
          (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) bimodulePatternProj).ι)) ≫
        CartesianMonoidalCategory.fst _ _).app _ idBimodulePattern =
      (monoidalBimodulesRestrict bimodulePatternProj.{u} ≫
        CartesianMonoidalCategory.fst _ _).app _ idBimodulePattern := by
  rw [monoidalBimodulesRestrictAlg_ι]

/-- The functor `N(Δᵒᵖ) → N(Δ^{n+1,op})`, `x ↦ (x, I)`. -/
noncomputable def atVertex {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    deltaOpNerve.{u} ⟶ nerveDeltaPowOp.{u} (n + 1) :=
  lift (𝟙 _) (const I) ≫ nerveDeltaPowOpJoin n

/-- `atVertex I` lies over `SSet.algInternalHomBase` at `I`. -/
theorem atVertex_eq {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    fst deltaOpNerve.{u} Δ[0] ≫ atVertex I =
      (deltaOpNerve.{u} ◁ yonedaEquiv.symm I) ≫ (𝟙 deltaOpNerve.{u} ▷ _) ≫
        nerveDeltaPowOpJoin n := by
  simp only [atVertex, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.yonedaEquiv_symm_zero]

/-- The vertex of `ALG^{1,n}` of the terminal `C` over `I` named by `atVertex I`. -/
noncomputable def atVertexPt {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (algInternalHomTotal (𝟙 deltaOpNerve.{u}) (𝟙 (nerveDeltaPowOp.{u} (n + 1)))) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ atVertex I)) (yonedaEquiv.symm I) (by
    rw [(ihom deltaOpNerve.{u}).map_id, Category.comp_id, algInternalHomBase,
      ← curry_natural_left, atVertex_eq]))

/-- The vertex `atVertexPt I` names the functor `atVertex I`. -/
theorem homOfVertex_atVertexPt {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map (𝟙 (nerveDeltaPowOp.{u} (n + 1))))
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _ (atVertexPt I)) = atVertex I := by
  have hv : (pullback.fst ((ihom deltaOpNerve.{u}).map (𝟙 (nerveDeltaPowOp.{u} (n + 1))))
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _ (atVertexPt I) =
        yonedaEquiv (curry (fst _ Δ[0] ≫ atVertex I)) := by
    unfold atVertexPt
    erw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  rw [homOfVertex, hv, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A degenerate edge of `N(Δ^{n,op})` (the image of an edge under `const I`) is inert. -/
theorem isInert_const {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) (e : deltaOpNerve.{u} _⦋1⦌) :
    IsInertDeltaPowOpEdge ((const I).app _ e) := by
  intro k
  have h : ((const I).app _ e).hom = 𝟙 _ := by
    change (I.map (homOfLE (by decide : (0 : Fin 1) ≤ 0))) = 𝟙 _
    rw [show homOfLE (by decide : (0 : Fin 1) ≤ 0) = 𝟙 (0 : Fin 1) from Subsingleton.elim _ _]
    exact I.map_id 0
  rw [h]
  refine ⟨0, ?_, ?_⟩
  · simp only [zero_add]
    exact le_of_eq rfl
  · ext i
    simp only [SimplexCategory.subinterval]
    exact (Nat.add_zero _).symm

/-- Degenerate (`C` is the terminal `Δ^{n+1}`-monoidal ∞-category): the vertex over `I` named by
`x ↦ (x, I)` lies in `ALG^{1,n}_{Δᵒᵖ}(C)`; the inert clause is checked through the splitting. -/
theorem atVertexPt_mem {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    atVertexPt I ∈
      (algInternalHom (𝟙 deltaOpNerve.{u}) (𝟙 (nerveDeltaPowOp.{u} (n + 1)))).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex (atVertexPt I) ≤
      algInternalHom (𝟙 deltaOpNerve.{u}) (𝟙 (nerveDeltaPowOp.{u} (n + 1))) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    intro e he
    rw [homOfVertex_atVertexPt]
    exact ⟨(isInertDeltaPowOpEdge_iff_head_tail _).2 ⟨he.1, isInert_const I e⟩,
      isCocartesianEdge_id _⟩
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- Degenerate (terminal `C`): the vertex `atVertexPt I` lies over `I`, so its image under
`SSet.algInternalHomProj` is `I`. -/
theorem proj_atVertexPt {n : ℕ} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (algInternalHomProj (𝟙 deltaOpNerve.{u}) (𝟙 (nerveDeltaPowOp.{u} (n + 1)))).app _
      ⟨atVertexPt I, atVertexPt_mem I⟩ = I := by
  change (pullback.snd ((ihom deltaOpNerve.{u}).map (𝟙 (nerveDeltaPowOp.{u} (n + 1))))
    (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _ (atVertexPt I) = I
  unfold atVertexPt
  erw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply _ _

end SSet.DeltaPowAlgebraSanity
