import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut.Widening.ExampleCutAlgebra
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe u

open CategoryTheory Limits Simplicial Opposite SimplexCategory MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

noncomputable section

namespace SSet.CutSanity

/-- `⟨1⟩ → Cut([1])` is a bijection: `Cut([1])` has exactly the two elements `∗ ↦` the
one-class relation and `1 ↦ {0} ∪ {1}`.
Catalogue: ht-def-cut-in-n. -/
theorem ofFinPointed_bijective_one : Function.Bijective (Cut.ofFinPointed (n := 1)) := by
  have hn : (Cut.ofFinPointed (n := 1) none).rel 0 1 := Setoid.ker_def.2 rfl
  have hs : ∀ k, ¬ (Cut.ofFinPointed (n := 1) (some k)).rel 0 1 := fun k h => by
    have := Setoid.ker_def.1 h
    fin_cases k
    exact absurd this (by decide)
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · cases a with
    | none => cases b with
      | none => rfl
      | some k => exact (hs k (h ▸ hn)).elim
    | some k => cases b with
      | none => exact (hs k (h ▸ hn)).elim
      | some k' => exact congrArg some (Subsingleton.elim _ _)
  · by_cases h : c.rel 0 1
    · refine ⟨none, Cut.ext (Setoid.ext fun a b => ⟨fun _ => ?_, fun _ => Setoid.ker_def.2 rfl⟩)⟩
      fin_cases a <;> fin_cases b
      exacts [c.rel.iseqv.refl _, h, c.rel.iseqv.symm h, c.rel.iseqv.refl _]
    · refine ⟨some 0, Cut.ext (Setoid.ext fun a b => ?_)⟩
      fin_cases a <;> fin_cases b
      · exact ⟨fun _ => c.rel.iseqv.refl _, fun _ => Setoid.ker_def.2 rfl⟩
      · exact ⟨fun h' => absurd (Setoid.ker_def.1 h') (by decide), fun h' => absurd h' h⟩
      · exact ⟨fun h' => absurd (Setoid.ker_def.1 h') (by decide),
          fun h' => absurd (c.rel.iseqv.symm h') h⟩
      · exact ⟨fun _ => c.rel.iseqv.refl _, fun _ => Setoid.ker_def.2 rfl⟩

/-- Non-instance: the partition `{0, 2} ∪ {1}` of `[2]` is not a cut (its classes are not convex).
Catalogue: ht-def-cut-in-n. -/
theorem not_cut_parity : ¬ ∃ c : Cut 2, c.rel 0 2 ∧ ¬ c.rel 0 1 :=
  fun ⟨c, h02, h01⟩ => h01 (c.convex 0 1 2 (by decide) (by decide) h02)

/-- Agreement: `α''` for `δ¹ : [1] → [2]` (image `{0, 2}`) carries the cut `1 ∈ ⟨2⟩`
(`{0} ∪ {1, 2}`) to the cut `Cut(δ¹)(1) = 1 ∈ ⟨1⟩` (`{0} ∪ {1}`).
Catalogue: ht-def-cut-in-n. -/
theorem comap_delta_one :
    Cut.comap (SimplexCategory.δ (n := 1) 1).toOrderHom (Cut.ofFinPointed (some 0)) =
      Cut.ofFinPointed (cutMap (SimplexCategory.δ (n := 1) 1).toOrderHom 0) := by
  refine Cut.ext (Setoid.ext fun a b => ?_)
  show Setoid.ker (fun x : Fin 3 => decide (x.val < 1))
      ((SimplexCategory.δ (n := 1) 1).toOrderHom a) ((SimplexCategory.δ (n := 1) 1).toOrderHom b) ↔
    Setoid.ker (fun x : Fin 2 => decide
      (x.val < (cutMap (SimplexCategory.δ (n := 1) 1).toOrderHom 0).elim 0 fun k => k.val + 1)) a b
  rw [Setoid.ker_def, Setoid.ker_def]
  fin_cases a <;> fin_cases b <;> decide

/-- Degenerate case `n = 0`: `Cut([0])` has exactly one element, matching `⟨0⟩ = {∗}`.
Catalogue: ht-def-cut-in-n. -/
theorem cut_zero_unique (c : Cut 0) : c = Cut.ofFinPointed none := by
  refine Cut.ext (Setoid.ext fun a b => ?_)
  obtain rfl : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
  exact ⟨fun _ => Setoid.ker_def.2 rfl, fun _ => Setoid.refl' c.rel a⟩

/-- `Cut(δ¹) : ⟨2⟩ → ⟨1⟩` (`δ¹ : [1] → [2]`, image `{0, 2}`) sends `1, 2` to `1`, its fibre
listed in increasing order `1, 2` (inclusion of the first class), not `2, 1`.
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem cutFunctor_delta_one_fibre :
    (Ass.Hom.fibre (cutFunctor.map (SimplexCategory.δ (n := 1) 1).op) (0 : Fin 1) :
      List (Fin 2)) = [0, 1] := by
  decide

/-- `Cut(δ⁰) : ⟨2⟩ → ⟨1⟩` (`δ⁰ : [1] → [2]`, image `{1, 2}`) is inert: `1 ↦ ∗`, `2 ↦ 1`
(`α(j - 1) < i ≤ α(j)`).
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem cutMap_delta_zero :
    cutMap (SimplexCategory.δ (n := 1) 0).toOrderHom 0 = none ∧
      cutMap (SimplexCategory.δ (n := 1) 0).toOrderHom 1 = some 0 := by
  decide

/-- `Cut : N(Δ)ᵒᵖ → Assoc^⊗` sends the vertex `[n]` to `⟨n⟩` (`Cut([n]) = ⟨n⟩`).
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem cutNerve_vertex (n : ℕ) : cutNerve.{u}.app _ (deltaOpVertex n) = assVertex n :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- Every triple `([n], ⟨m⟩, α)` has `m = n`: `α : Cut([n]) ≅ ⟨m⟩` is a bijection
`⟨n⟩ ≃ ⟨m⟩`.
Catalogue: ht-con-auxiliary-category-of-triples-n-m-and-the-fibration-n-op-ass. -/
theorem cutTriples_right_eq (X : CutTriples) : (X.obj.right : ℕ) = X.obj.left.unop.len := by
  have : IsIso X.obj.hom := X.property
  let m : ℕ := X.obj.right
  have h1 := congrArg (fun h : Ass.Hom X.obj.left.unop.len X.obj.left.unop.len =>
    h.toFinPointed.hom.toFun) (IsIso.hom_inv_id X.obj.hom)
  have h2 := congrArg (fun h : Ass.Hom X.obj.right X.obj.right => h.toFinPointed.hom.toFun)
    (IsIso.inv_hom_id X.obj.hom)
  have e : Option (Fin X.obj.left.unop.len) ≃ Option (Fin m) :=
    ⟨(Ass.Hom.toFinPointed X.obj.hom).hom.toFun,
      (Ass.Hom.toFinPointed (inv X.obj.hom)).hom.toFun, fun x => congrFun h1 x,
      fun x => congrFun h2 x⟩
  have := Fintype.card_congr e
  simp only [Fintype.card_option, Fintype.card_fin] at this
  show m = _
  omega

/-- Non-instance: `([1], ⟨1⟩, 1 ↦ ∗)` is not a triple: the structure map must be an isomorphism,
not merely a map `Cut([1]) → ⟨1⟩` between objects of the same size.
Catalogue: ht-con-auxiliary-category-of-triples-n-m-and-the-fibration-n-op-ass. -/
theorem not_isCutTriple_null :
    ¬ IsCutTriple (⟨op ⦋1⦌, show Assoc from (1 : ℕ), Ass.ofOrdering (m := 1) [] List.nodup_nil⟩ :
      Comma cutFunctor (𝟭 Assoc)) := by
  intro h
  obtain ⟨g, hg, -⟩ := h.out
  have := congrArg (fun φ : Ass.Hom 1 1 => φ.toFinPointed.hom.toFun (some (0 : Fin 1))) hg
  change (Ass.Hom.toFinPointed g).hom.toFun none = some (0 : Fin 1) at this
  exact Option.some_ne_none _ ((Ass.Hom.toFinPointed g).hom.map_point.symm.trans this).symm

/-- The swap automorphism `σ` of `⟨2⟩` in `Assoc^⊗`. -/
def swap2 : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (2 : ℕ)) := (
  ⟨FinPointed.ofPartial (fun k => some (Fin.rev k)), fun j => [Fin.rev j],
    fun _ => List.nodup_singleton _, fun i j => by
      change i ∈ [Fin.rev j] ↔ some (Fin.rev i) = some j
      rw [List.mem_singleton, Option.some_inj]
      exact ⟨fun h => h ▸ Fin.rev_rev j, fun h => h ▸ (Fin.rev_rev i).symm⟩⟩ : Ass.Hom 2 2)

/-- `σ ∘ σ = id`. -/
theorem swap2_comp_swap2 : swap2 ≫ swap2 = 𝟙 _ := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun j => ?_)
  · cases o with
    | none => rfl
    | some k => exact congrArg some (Fin.rev_rev k)
  · change [Fin.rev (Fin.rev j)] = [j]
    rw [Fin.rev_rev]

instance : IsIso swap2 := ⟨swap2, swap2_comp_swap2, swap2_comp_swap2⟩

/-- The triple `([2], ⟨2⟩, φ)` for an automorphism `φ` of `⟨2⟩`. -/
def triple2 (φ : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (2 : ℕ))) [IsIso φ] : CutTriples :=
  ⟨⟨op ⦋2⦌, show Assoc from (2 : ℕ), φ⟩, (inferInstance : IsIso φ)⟩

/-- The morphism `([2], ⟨2⟩, σ) → ([2], ⟨2⟩, id)` with components `(id, σ)`. -/
def swapMor : triple2 swap2 ⟶ triple2 (𝟙 _) :=
  ObjectProperty.homMk ⟨𝟙 _, swap2, by
    erw [cutFunctor.map_id, Category.id_comp]; exact swap2_comp_swap2.symm⟩

/-- `([n], ⟨m⟩, α) ↦ ⟨m⟩` sends the square `(id, σ)` to its `Assoc^⊗` component `σ` (fibre of `0`
is `[1]`), not to `Cut(id) = id` (fibre `[0]`).
Catalogue: ht-con-auxiliary-category-of-triples-n-m-and-the-fibration-n-op-ass. -/
theorem forget_map_swapMor_fibre :
    (Ass.Hom.fibre (CutTriples.forget.map swapMor : Ass.Hom 2 2) (0 : Fin 2) : List (Fin 2)) =
      [1] :=
  rfl

/-- `θ` sends the edge `swapMor` of `N(Δ̄ᵒᵖ)` to the edge `σ` of `Assoc^⊗` (fibre of `0` is `[1]`).
Catalogue: ht-con-auxiliary-category-of-triples-n-m-and-the-fibration-n-op-ass. -/
theorem cutFibration_swapMor_fibre :
    (Ass.Hom.fibre ((cutFibration.{u}.app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ swapMor))).down.hom : Ass.Hom 2 2) (0 : Fin 2) :
        List (Fin 2)) = [1] :=
  rfl

/-- For `q = [1] : Δ⁰ → N(Δᵒᵖ)`, the underlying ∞-category `O⟨1⟩` has a vertex.
Catalogue: ht-not-fibers-o-n-and-the-underlying-category-of-a-planar-operad. -/
theorem planarUnderlying_const_nonempty :
    Nonempty (Δ[0] ⟶ planarUnderlying (const (X := Δ[0]) (deltaOpVertex.{u} 1))) :=
  ⟨pullback.lift (𝟙 _) (𝟙 _) rfl⟩

/-- For `q = [1] : Δ⁰ → N(Δᵒᵖ)`, the fibre `O⟨0⟩` has no vertex.
Catalogue: ht-not-fibers-o-n-and-the-underlying-category-of-a-planar-operad. -/
theorem planarFiber_const_zero_isEmpty :
    IsEmpty ((planarFiber (const (X := Δ[0]) (deltaOpVertex.{u} 1)) 0) _⦋0⦌) := by
  refine ⟨fun z => ?_⟩
  have h := congrArg (fun φ => (φ.app (op ⦋0⦌) z).down.obj 0)
    (pullback.condition (f := const (X := Δ[0]) (deltaOpVertex.{u} 1))
      (g := const (X := Δ[0]) (deltaOpVertex.{u} 0)))
  change op ⦋1⦌ = op ⦋0⦌ at h
  exact absurd (congrArg (fun a => a.unop.len) h) (by decide)

/-- Degenerate case: for `O^⊗ = Assoc^⊗` the planar ∞-operad is `N(Δᵒᵖ)` itself.
Catalogue: ht-con-planar-operad-associated-to-a-fibration-of-operads-over-asso. -/
theorem planarOperadOfFibration_id_isIso :
    IsIso (planarOperadOfFibration (𝟙 assNerve.{u})) := by
  unfold planarOperadOfFibration; infer_instance

/-- For `O^⊗ = {⟨1⟩} ⊆ Assoc^⊗` the fibre `O⟨2⟩` is empty (`Cut([2]) = ⟨2⟩ ≠ ⟨1⟩`): the pullback
is taken along `Cut`, not along a constant.
Catalogue: ht-con-planar-operad-associated-to-a-fibration-of-operads-over-asso. -/
theorem planarOperadOfFibration_point_fiber_two_isEmpty :
    IsEmpty ((planarFiber (planarOperadOfFibration (const (X := Δ[0]) (assVertex.{u} 1))) 2)
      _⦋0⦌) := by
  refine ⟨fun z => ?_⟩
  have h1 := congrArg (fun φ => ((φ.app (op ⦋0⦌) z).down.obj 0).unop.len)
    (pullback.condition (f := planarOperadOfFibration (const (X := Δ[0]) (assVertex.{u} 1)))
      (g := const (X := Δ[0]) (deltaOpVertex.{u} 2)))
  have h2 := congrArg (fun φ => ((φ.app (op ⦋0⦌) ((pullback.fst
      (planarOperadOfFibration (const (X := Δ[0]) (assVertex.{u} 1)))
      (const (X := Δ[0]) (deltaOpVertex.{u} 2))).app _ z)).down.obj 0 : ℕ))
    (pullback.condition (f := const (X := Δ[0]) (assVertex.{u} 1)) (g := cutNerve.{u}))
  change _ = 2 at h1
  change (1 : ℕ) = _ at h2
  exact absurd (h2.trans h1) (by decide)

theorem AlgebraicTopology_Quasicategory_Algebra_Cut_Sanity.isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) :
    IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The identity of `N(Δᵒᵖ)` is an A∞-algebra object of the terminal planar ∞-operad.
Catalogue: ht-def-a-algebra-object. -/
theorem isAInfinityAlgebra_id : IsAInfinityAlgebra (𝟙 deltaOpNerve.{u}) (𝟙 _) :=
  ⟨Category.comp_id _, fun _ he => ⟨he, AlgebraicTopology_Quasicategory_Algebra_Cut_Sanity.isCocartesianEdge_id _⟩⟩

/-- Non-instance: the constant map at `[0]` is not a section of `𝟙 : N(Δᵒᵖ) → N(Δᵒᵖ)`.
Catalogue: ht-def-a-algebra-object. -/
theorem not_isAInfinityAlgebra_const :
    ¬ IsAInfinityAlgebra (𝟙 deltaOpNerve.{u}) (const (deltaOpVertex.{u} 0)) := fun h => by
  have h' := congrArg (fun φ => (φ.app (op ⦋0⦌) (deltaOpVertex.{u} 1)).down.obj 0) h.1
  change op ⦋0⦌ = op ⦋1⦌ at h'
  exact absurd (congrArg (fun a => a.unop.len) h') (by decide)

/-- A vertex of `Fun_{N(Δᵒᵖ)}(N(Δᵒᵖ), O)` lies in `Alg_{A∞}(O)` iff it is an A∞-algebra object.
Catalogue: ht-def-a-algebra-object. -/
theorem mem_planarAInfinityAlgebras_iff {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q) _⦋0⦌) :
    v ∈ (planarAInfinityAlgebras q).obj (op ⦋0⦌) ↔
      IsAInfinityAlgebra q (relativeFunctorSpace.toHom v) := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  rw [Subsingleton.elim f (𝟙 _)]; simpa using h

/-- Non-instance: the constant map at `⟨1⟩` is not an algebra over `Cut` in `Assoc^⊗` (`Cut([2])`
is `⟨2⟩`).
Catalogue: ht-def-a-algebra-objects-of-the-planar-operad-associated-to-a-fibra. -/
theorem not_isFibrationAInfinityAlgebra_const :
    ¬ IsFibrationAInfinityAlgebra (𝟙 assNerve.{u}) (const (assVertex.{u} 1)) := fun h => by
  have h' := congrArg (fun φ => ((φ.app (op ⦋0⦌) (deltaOpVertex.{u} 2)).down.obj 0 : ℕ)) h.1
  change (1 : ℕ) = 2 at h'
  exact absurd h' (by decide)

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
lemma AlgebraicTopology_Quasicategory_Algebra_Cut_Sanity.toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of `Fun_{Assoc^⊗}(N(Δᵒᵖ), O^⊗)` lies in `Alg_{A∞}(O)` iff its functor carries every
inert edge of `N(Δᵒᵖ)` to an inert edge of `O^⊗`; lying over `Cut` is automatic. -/
theorem mem_fibrationAInfinityAlgebras_iff {C : SSet.{u}} (q : C ⟶ assNerve.{u})
    (v : (relativeFunctorSpace cutNerve.{u} q) _⦋0⦌) :
    v ∈ (fibrationAInfinityAlgebras q).obj (op ⦋0⦌) ↔
      ∀ e, IsInertDeltaOpEdge e →
        IsInertOver (q ≫ assProj) ((relativeFunctorSpace.toHom v).app _ e) := by
  refine ⟨fun h => ((by simpa using h (𝟙 _) :
    IsFibrationAInfinityAlgebra q (relativeFunctorSpace.toHom v))).2, fun h f => ?_⟩
  rw [Subsingleton.elim f (𝟙 _)]
  simpa [IsFibrationAInfinityAlgebra] using
    And.intro (AlgebraicTopology_Quasicategory_Algebra_Cut_Sanity.toHom_comp' v) h

/-- The inclusion of the subinterval `{1, 2}`, opposite to `δ⁰ : [1] → [2]`, as an edge `[2] → [1]`
of `N(Δᵒᵖ)`. -/
def upperPieceEdge : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)

/-- The edge `upperPieceEdge` is inert. -/
theorem isInertDeltaOpEdge_upperPieceEdge : IsInertDeltaOpEdge upperPieceEdge.{u} :=
  ⟨1, le_refl _, by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    change (Fin.succAbove (0 : Fin 3) x : ℕ) = x.val + 1
    rw [Fin.succAbove_zero]
    rfl⟩

/-- The functor `N(Δᵒᵖ) → Assoc^⊗ × N(Δᵒᵖ)` with components `Cut` and the identity, which lies
over `Cut` for the first projection. -/
def cutGraph : deltaOpNerve.{u} ⟶ assNerve.{u} ⊗ deltaOpNerve.{u} := lift cutNerve (𝟙 _)

/-- The vertex of the functors over `Assoc^⊗` given by `cutGraph`. -/
def cutGraphVertex :
    (relativeFunctorSpace cutNerve.{u} (fst assNerve.{u} deltaOpNerve.{u})) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst deltaOpNerve.{u} Δ[0] ≫ cutGraph)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, cutGraph, lift_fst]))

/-- The vertex `cutGraphVertex` names the functor `cutGraph`. -/
theorem toHom_cutGraphVertex : relativeFunctorSpace.toHom cutGraphVertex.{u} = cutGraph := by
  rw [relativeFunctorSpace.toHom, homOfVertex, cutGraphVertex, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Lying over `Cut` is not enough: `cutGraph` sends the inert edge `[2] → [1]` to an edge that
is not coCartesian over `N(Fin∗)`, as its second component `[2] → [1]` has no left inverse. -/
theorem not_isInertOver_cutGraph :
    ¬ IsInertOver (fst assNerve.{u} deltaOpNerve.{u} ≫ assProj)
      (cutGraph.app _ upperPieceEdge.{u}) := by
  rintro ⟨-, hc⟩
  let a : Δ[1] ⟶ deltaOpNerve.{u} := yonedaEquiv.symm upperPieceEdge
  let x : deltaOpNerve.{u} _⦋0⦌ := deltaOpVertex 2
  have hx : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ const x := by
    apply yonedaEquiv.injective
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  let h₂ : (Λ[2, 0] : SSet.{u}) ⟶ deltaOpNerve.{u} := horn₂₀.isPushout.desc a (const x) hx
  let s : Δ[2] ⟶ assNerve.{u} :=
    SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ a ≫ cutNerve
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have h01 : (horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι) ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 _ :=
    yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have hedge : horn₂₀.ι₀₁ ≫ lift (Λ[2, 0].ι ≫ s) h₂ = a ≫ cutGraph := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, cutGraph, Category.assoc, lift_fst, ← Category.assoc,
        ← Category.assoc, h01, Category.id_comp]
    · rw [Category.assoc, lift_snd, cutGraph, Category.assoc, lift_snd, Category.comp_id,
        horn₂₀.isPushout.inl_desc]
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 (lift (Λ[2, 0].ι ≫ s) h₂) (s ≫ assProj)
    (by rw [he, ← yonedaEquiv_comp, hedge, yonedaEquiv_comp, Equiv.apply_symm_apply])
    ⟨by rw [lift_fst_assoc, Category.assoc]⟩
  obtain ⟨t, ht⟩ := yonedaEquiv.symm.surjective (l ≫ snd _ _)
  have hh : Λ[2, 0].ι ≫ yonedaEquiv.symm t = h₂ := by
    rw [ht, ← Category.assoc, hl, lift_snd]
  have k01 := congrArg (fun φ => yonedaEquiv (horn₂₀.ι₀₁ ≫ φ)) hh
  have k02 := congrArg (fun φ => yonedaEquiv (horn₂₀.ι₀₂ ≫ φ)) hh
  simp only [h₂, horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inr_desc, horn.ι_ι_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, a] at k01 k02
  obtain ⟨t⟩ := t
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  have e01 : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op :=
    (nerve.δ₂_mk₂_eq f g).symm.trans (congrArg ULift.down k01)
  have e02 : ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (𝟙 (op ⦋2⦌)) :=
    (nerve.δ₁_mk₂_eq f g).symm.trans ((congrArg ULift.down k02).trans
      (ComposableArrows.ext₁ rfl rfl rfl))
  obtain rfl : x₀ = op ⦋2⦌ := congrArg (fun X => X.left) e01
  obtain rfl : x₁ = op ⦋1⦌ := congrArg (fun X => X.right) e01
  obtain rfl : x₂ = op ⦋2⦌ := congrArg (fun X => X.right) e02
  have hid : f ≫ g = 𝟙 _ := eq_of_heq (congr_arg_heq ComposableArrows.hom e02)
  have hs : Function.Surjective f.unop.toOrderHom := fun y =>
    ⟨g.unop.toOrderHom y,
      congrArg (fun k : ⦋2⦌ ⟶ ⦋2⦌ => k.toOrderHom y) (congrArg Quiver.Hom.unop hid)⟩
  exact absurd (Fintype.card_le_of_surjective _ hs) (by decide)

/-- `Cut` itself is an algebra of the identity of `Assoc^⊗`, and the vertex naming it lies in
`Alg_{A∞}(Assoc)`. -/
theorem isFibrationAInfinityAlgebra_cut :
    IsFibrationAInfinityAlgebra (𝟙 assNerve.{u}) cutNerve.{u} :=
  CutAlgebraExample.isFibrationAInfinityAlgebra_cutNerve

/-- `Alg_{A∞}(Assoc)` has a vertex: the one naming `Cut`. -/
theorem nonempty_fibrationAInfinityAlgebras_id :
    ((fibrationAInfinityAlgebras (𝟙 assNerve.{u})).obj (op ⦋0⦌)).Nonempty :=
  ⟨_, CutAlgebraExample.cutVertex_mem_fibrationAInfinityAlgebras⟩

/-- The graph of `Cut` is not an algebra for the projection `Assoc^⊗ × N(Δᵒᵖ) ⟶ Assoc^⊗`, though
it lies over `Cut`. -/
theorem not_isFibrationAInfinityAlgebra_cutGraph :
    ¬ IsFibrationAInfinityAlgebra (fst assNerve.{u} deltaOpNerve.{u})
      (lift cutNerve.{u} (𝟙 _)) := fun h =>
  not_isInertOver_cutGraph (h.2 _ isInertDeltaOpEdge_upperPieceEdge)

/-- The functors over `Assoc^⊗` that are not algebras are left out: `cutGraph` is a vertex of
`Fun_{Assoc^⊗}(N(Δᵒᵖ), Assoc^⊗ × N(Δᵒᵖ))` outside `Alg_{A∞}`. -/
theorem cutGraphVertex_notMem_fibrationAInfinityAlgebras :
    cutGraphVertex.{u} ∉
      (fibrationAInfinityAlgebras (fst assNerve.{u} deltaOpNerve.{u})).obj (op ⦋0⦌) := fun h =>
  not_isInertOver_cutGraph (toHom_cutGraphVertex.{u} ▸
    ((mem_fibrationAInfinityAlgebras_iff _ _).1 h) _ isInertDeltaOpEdge_upperPieceEdge)

/-- `N(Δ_sᵒᵖ) → N(Δᵒᵖ)` sends `[2]ₛ` to `[2]`.
Catalogue: ht-def-nonunital-a-algebra-object. -/
theorem semiDeltaOpInclusion_vertex :
    semiDeltaOpInclusion.{u}.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ (op ⦋2⦌ₛ))) =
      deltaOpVertex 2 :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The inclusion `N(Δ_sᵒᵖ) → N(Δᵒᵖ)` is a nonunital A∞-algebra of the terminal planar ∞-operad.
Catalogue: ht-def-nonunital-a-algebra-object. -/
theorem isNonunitalAInfinityAlgebra_inclusion :
    IsNonunitalAInfinityAlgebra (𝟙 deltaOpNerve.{u}) semiDeltaOpInclusion.{u} :=
  ⟨Category.comp_id _, fun _ he => ⟨he, AlgebraicTopology_Quasicategory_Algebra_Cut_Sanity.isCocartesianEdge_id _⟩⟩

/-- The restriction of an A∞-algebra object along `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)` is a nonunital one.
Catalogue: ht-def-nonunital-a-algebra-object. -/
theorem IsAInfinityAlgebra.restrict {O : SSet.{u}} {q : O ⟶ deltaOpNerve.{u}}
    {A : deltaOpNerve.{u} ⟶ O} (hA : IsAInfinityAlgebra q A) :
    IsNonunitalAInfinityAlgebra q (semiDeltaOpInclusion ≫ A) :=
  ⟨by rw [Category.assoc, hA.1, Category.comp_id], fun e he => hA.2 _ he⟩

/-- A vertex of `Fun_{N(Δᵒᵖ)}(N(Δ_sᵒᵖ), O)` lies in `Alg^nu_{A∞}(O)` iff it is a nonunital
A∞-algebra object.
Catalogue: ht-def-nonunital-a-algebra-object. -/
theorem mem_nonunitalAInfinityAlgebras_iff {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace semiDeltaOpInclusion.{u} q) _⦋0⦌) :
    v ∈ (nonunitalAInfinityAlgebras q).obj (op ⦋0⦌) ↔
      IsNonunitalAInfinityAlgebra q (relativeFunctorSpace.toHom v) := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  rw [Subsingleton.elim f (𝟙 _)]; simpa using h

/-- Two morphisms `⟨m⟩ → ⟨1⟩` of `Assoc^⊗` agree when their maps and their one fibre agree. -/
theorem ass_hom_ext_one {m : ℕ} {f g : Ass.Hom m 1} (hf : ∀ k : Fin m, (Ass.Hom.toFinPointed f).hom.toFun (some k) = (Ass.Hom.toFinPointed g).hom.toFun (some k))
    (h : f.fibre 0 = g.fibre 0) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (funext fun j => ?_)
  · cases o with
    | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
    | some k => exact hf k
  · rwa [Subsingleton.elim j 0]

/-- `Cut` sends the edge opposite to `δ¹ : [1] → [2]` (image `{0, 2}`) to the multiplication
`⟨2⟩ → ⟨1⟩` in which `1` comes before `2`; the opposite order is excluded. -/
theorem cutNerve_fold_edge :
    cutNerve.{u}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 1).op)) =
      assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) := by
  have h : (cutFunctor.map (SimplexCategory.δ (n := 1) 1).op : Ass.Hom 2 1) =
      Ass.ofOrdering (m := 2) [0, 1] (by decide) :=
    ass_hom_ext_one (m := 2) (fun (k : Fin 2) => by revert k; decide)
      (show (_ : List (Fin 2)) = _ by decide)
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
  erw [Category.comp_id, Category.id_comp]
  exact h

/-- `Cut` sends the edge opposite to `δ⁰ : [1] → [2]` (image `{1, 2}`) to the inert map that keeps
`2` and discards `1`. -/
theorem cutNerve_last_edge :
    cutNerve.{u}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)) =
      assEdge (Ass.ofOrdering (m := 2) [1] (by decide)) := by
  have h : (cutFunctor.map (SimplexCategory.δ (n := 1) 0).op : Ass.Hom 2 1) =
      Ass.ofOrdering (m := 2) [1] (by decide) :=
    ass_hom_ext_one (m := 2) (fun (k : Fin 2) => by revert k; decide)
      (show (_ : List (Fin 2)) = _ by decide)
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
  erw [Category.comp_id, Category.id_comp]
  exact h

/-- The morphism of `Assoc^⊗` to which `Cut` sends the edge opposite to `α`. -/
def cutArrow {a b : SimplexCategory} (α : a ⟶ b) : Ass.Hom b.len a.len :=
  (cutNerve.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ α.op))).down.hom

/-- For every `α : [m] → [n]`, `Cut(α)` sends `i + 1 ∈ ⟨n⟩` to `j + 1 ∈ ⟨m⟩` exactly when
`α(j) < i + 1 ≤ α(j + 1)`. -/
theorem cutArrow_rule {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin n) (j : Fin m) :
    (Ass.Hom.toFinPointed (cutArrow α)).hom.toFun (some (show Fin (⦋n⦌).len from i)) = some (show Fin (⦋m⦌).len from j) ↔
      (α.toOrderHom j.castSucc).val ≤ i.val ∧ i.val < (α.toOrderHom j.succ).val := by
  change cutMap α.toOrderHom i = some j ↔ _
  have key : ∀ x : Fin (m + 1), x.val < cutThreshold α.toOrderHom (i.val + 1) ↔
      (α.toOrderHom x).val < i.val + 1 := fun x => by
    constructor
    · intro hx
      by_contra h
      have hle : cutThreshold α.toOrderHom (i.val + 1) ≤ x.val := by
        rw [cutThreshold, ← Fin.card_Iio x]
        refine Finset.card_le_card fun y hy => ?_
        rw [Finset.mem_filter] at hy; rw [Finset.mem_Iio]; by_contra hxy
        exact h (lt_of_le_of_lt (Fin.le_def.1 (α.toOrderHom.monotone (not_lt.1 hxy))) hy.2)
      omega
    · intro hx
      have hle : x.val + 1 ≤ cutThreshold α.toOrderHom (i.val + 1) := by
        rw [cutThreshold, ← Fin.card_Iic x]
        refine Finset.card_le_card fun y hy => ?_
        rw [Finset.mem_Iic] at hy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_lt (Fin.le_def.1 (α.toOrderHom.monotone hy)) hx⟩
      omega
  have k₁ := key j.castSucc
  have k₂ := key j.succ
  have hj := j.isLt
  unfold cutMap
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff]
    show cutThreshold _ _ - 1 = _ ↔ _
    simp only [Fin.val_castSucc, Fin.val_succ] at k₁ k₂
    constructor
    · intro e; constructor
      · have := k₁.1 (by omega); omega
      · by_contra hc; have := k₂.2 (by omega); omega
    · rintro ⟨h1, h2⟩
      have a := k₁.2 (by omega)
      by_contra hne
      have := k₂.1 (by omega); omega
  · simp only [Fin.val_castSucc, Fin.val_succ] at k₁ k₂
    simp only [false_iff, not_and, not_lt]
    intro h1
    have a := k₁.2 (by omega)
    by_contra hc
    by_cases hb : j.val + 1 < cutThreshold α.toOrderHom (i.val + 1)
    · have := k₂.1 hb; omega
    · have hl : (⦋m⦌ : SimplexCategory).len = m := rfl
      omega

/-- Every fibre of `Cut(α)` is ordered as a subset of `⟨n⟩°`. -/
theorem cutArrow_fibre_sorted {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (⦋m⦌).len) :
    ((cutArrow α).fibre j).Pairwise (· < ·) :=
  ((List.sortedLT_finRange _).pairwise).filter _

end SSet.CutSanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Cut

open SimplexCategory

/-- The cut `[2] = {0} ∪ {1, 2}` in `[2]`: the element `1 ∈ ⟨2⟩°` of Lurie, *Higher Algebra*,
Construction 4.1.2.9 (pdf p. 462), written out as the kernel of `x ↦ (x = 0)`. Catalogue: ht-def-cut-in-n -/
def cutTwo : Cut 2 where
  rel := Setoid.ker fun x : Fin 3 => decide (x = 0)
  convex a b c hab hbc h := by
    rw [Setoid.ker_def] at h ⊢
    revert a b c; decide
  atMostTwo a b c := by
    simp only [Setoid.ker_def]
    revert a b c; decide

/-- The witness is non-degenerate: it has two classes, `0` and `1` lie in different ones, while
`1` and `2` lie in the same one. -/
theorem cutTwo_two_classes :
    ¬ cutTwo.rel 0 1 ∧ cutTwo.rel 1 2 := by
  refine ⟨fun h => ?_, Setoid.ker_def.2 rfl⟩
  have := Setoid.ker_def.1 h
  simp at this

/-- It is the cut `Cut.ofFinPointed (some 0)` of the module, i.e. `1 ∈ ⟨2⟩°`. -/
theorem cutTwo_eq : cutTwo = Cut.ofFinPointed (n := 2) (some 0) := by
  refine Cut.ext (Setoid.ext fun a b => ?_)
  show (decide (a = 0) = decide (b = 0)) ↔ (decide (a.val < 1) = decide (b.val < 1))
  revert a b; decide

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Cut

namespace SSet.CutSanity.CocartesianOperad

variable (C : Type) [Category.{0} C]

/-- An object of the category of operators over `Assoc^⊗` of `C` with the coproduct as tensor:
a family of objects of `C`. -/
structure Family : Type where
  /-- The object of `Assoc^⊗` below the family. -/
  base : Assoc
  /-- The objects at the places of `base`. -/
  colour : Fin (show ℕ from base) → C

variable {C}

/-- A morphism of families: a morphism of `Assoc^⊗` and, at each place sent to a place, a morphism
of `C`. -/
@[ext] structure Family.Hom (x y : Family C) where
  /-- The morphism of `Assoc^⊗`. -/
  map : x.base ⟶ y.base
  /-- The components. -/
  app : ∀ k j, (Ass.Hom.toFinPointed map).hom.toFun (some k) = some j → (x.colour k ⟶ y.colour j)

/-- A place that a composite keeps is kept by the first factor. -/
theorem isSome_of_comp {a b c : Assoc} (f : a ⟶ b) (g : b ⟶ c) {k : Fin (show ℕ from a)}
    {l : Fin (show ℕ from c)}
    (h : (Ass.Hom.toFinPointed (f ≫ g)).hom.toFun (some k) = some l) :
    ((Ass.Hom.toFinPointed f).hom.toFun (some k)).isSome := by
  cases hj : (Ass.Hom.toFinPointed f).hom.toFun (some k) with
  | some j => rfl
  | none =>
    change (Ass.Hom.toFinPointed g).hom.toFun ((Ass.Hom.toFinPointed f).hom.toFun (some k)) = _ at h
    rw [hj] at h
    exact absurd ((Ass.Hom.toFinPointed g).hom.map_point.symm.trans h) (Option.some_ne_none _).symm

/-- The second factor keeps the intermediate place. -/
theorem snd_of_comp {a b c : Assoc} (f : a ⟶ b) (g : b ⟶ c) {k : Fin (show ℕ from a)}
    {l : Fin (show ℕ from c)} {j : Fin (show ℕ from b)}
    (hj : (Ass.Hom.toFinPointed f).hom.toFun (some k) = some j)
    (h : (Ass.Hom.toFinPointed (f ≫ g)).hom.toFun (some k) = some l) :
    (Ass.Hom.toFinPointed g).hom.toFun (some j) = some l := by
  rw [← hj]
  exact h

/-- The composite of morphisms of families. -/
def Family.Hom.comp {x y z : Family C} (φ : x.Hom y) (ψ : y.Hom z) : x.Hom z where
  map := φ.map ≫ ψ.map
  app k l h :=
    φ.app k _ (Option.some_get (isSome_of_comp φ.map ψ.map h)).symm ≫
      ψ.app _ l (snd_of_comp φ.map ψ.map (Option.some_get (isSome_of_comp φ.map ψ.map h)).symm h)

/-- The components of a composite, at any name of the intermediate place. -/
theorem Family.Hom.comp_app {x y z : Family C} (φ : x.Hom y) (ψ : y.Hom z) {k l}
    (h : (Ass.Hom.toFinPointed (φ.map ≫ ψ.map)).hom.toFun (some k) = some l) {j}
    (hj : (Ass.Hom.toFinPointed φ.map).hom.toFun (some k) = some j) :
    (φ.comp ψ).app k l h = φ.app k j hj ≫ ψ.app j l (snd_of_comp φ.map ψ.map hj h) := by
  obtain rfl : ((Ass.Hom.toFinPointed φ.map).hom.toFun (some k)).get
      (isSome_of_comp φ.map ψ.map h) = j := Option.get_of_eq_some _ hj
  rfl

/-- Morphisms with equal maps and components are equal. -/
theorem Family.Hom.ext' {x y : Family C} {φ ψ : x.Hom y} (hm : φ.map = ψ.map)
    (ha : ∀ k j h h', φ.app k j h = ψ.app k j h') : φ = ψ := by
  obtain ⟨m, a⟩ := φ
  obtain ⟨m', a'⟩ := ψ
  obtain rfl : m = m' := hm
  exact congrArg _ (funext fun k => funext fun j => funext fun h => ha k j h h)

instance : Category (Family C) where
  Hom := Family.Hom
  id x := ⟨𝟙 _, fun _ _ h => eqToHom (congrArg x.colour (Option.some_injective _ h))⟩
  comp := Family.Hom.comp
  id_comp {x y} φ := Family.Hom.ext' (Category.id_comp φ.map) fun k l h h' => by
    rw [Family.Hom.comp_app _ _ h (rfl : _ = some k)]
    exact Category.id_comp _
  comp_id {x y} φ := Family.Hom.ext' (Category.comp_id φ.map) fun k l h h' => by
    rw [Family.Hom.comp_app _ _ h h']
    exact Category.comp_id _
  assoc {w x y z} φ ψ χ := Family.Hom.ext' (Category.assoc φ.map ψ.map χ.map) fun k l h h' => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (isSome_of_comp φ.map (ψ.map ≫ χ.map) h')
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1
      (isSome_of_comp ψ.map χ.map (snd_of_comp φ.map (ψ.map ≫ χ.map) hi h'))
    have hij : (Ass.Hom.toFinPointed (φ.map ≫ ψ.map)).hom.toFun (some k) = some j := by
      change (Ass.Hom.toFinPointed ψ.map).hom.toFun ((Ass.Hom.toFinPointed φ.map).hom.toFun _) = _
      rw [hi]
      exact hj
    exact (Family.Hom.comp_app (φ.comp ψ) χ h hij).trans
      ((congrArg (· ≫ χ.app j l _) (Family.Hom.comp_app φ ψ hij hi)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (φ.app k i hi ≫ ·) (Family.Hom.comp_app ψ χ _ hj).symm).trans
            (Family.Hom.comp_app φ (ψ.comp χ) h' hi).symm)))

variable (C)

/-- The projection to `Assoc^⊗`. -/
def forget : Family C ⥤ Assoc where
  obj := Family.base
  map := Family.Hom.map

/-- The cocartesian monoidal category of operators of `C` over `Assoc^⊗`. -/
def proj : (uliftFunctor.{u}.obj (nerve (Family C)) : SSet.{u}) ⟶ assNerve.{u} :=
  uliftFunctor.map (nerveMap (forget C))

variable {C}

/-- The functor over `Cut` whose value at `[n]` is the family constant at `B [n]`. -/
def spread (B : SimplexCategoryᵒᵖ ⥤ C) : SimplexCategoryᵒᵖ ⥤ Family C where
  obj a := ⟨cutFunctor.obj a, fun _ => B.obj a⟩
  map f := ⟨cutFunctor.map f, fun _ _ _ => B.map f⟩
  map_id a := Family.Hom.ext' (cutFunctor.map_id a) fun _ _ _ _ => B.map_id a
  map_comp {a b c} f g := Family.Hom.ext' (cutFunctor.map_comp f g) fun k l h h' => by
    let φ : Family.Hom (⟨cutFunctor.obj a, fun _ => B.obj a⟩ : Family C)
        ⟨cutFunctor.obj b, fun _ => B.obj b⟩ := ⟨cutFunctor.map f, fun _ _ _ => B.map f⟩
    let ψ : Family.Hom (⟨cutFunctor.obj b, fun _ => B.obj b⟩ : Family C)
        ⟨cutFunctor.obj c, fun _ => B.obj c⟩ := ⟨cutFunctor.map g, fun _ _ _ => B.map g⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (isSome_of_comp φ.map ψ.map h')
    exact (B.map_comp f g).trans (Family.Hom.comp_app φ ψ h' hj).symm

/-- The map `N(Δᵒᵖ) → C^⊔` over `Cut` of `spread B`. -/
def spreadMap (B : SimplexCategoryᵒᵖ ⥤ C) :
    deltaOpNerve.{u} ⟶ uliftFunctor.{u}.obj (nerve (Family C)) :=
  uliftFunctor.map (nerveMap (spread B))

/-- `spreadMap B` lies over `Cut`. -/
theorem spreadMap_proj (B : SimplexCategoryᵒᵖ ⥤ C) :
    spreadMap.{u} B ≫ proj C = cutNerve := rfl

/-- A coCartesian edge over a coCartesian edge is coCartesian for the composite. -/
theorem isCocartesianEdge_comp {X Y Z : SSet.{u}} (q : X ⟶ Y) (p : Y ⟶ Z) (x : X _⦋1⦌)
    (hq : IsCocartesianEdge q x) (hp : IsCocartesianEdge p (q.app _ x)) :
    IsCocartesianEdge (q ≫ p) x := by
  intro n σ τ hσ sq
  obtain ⟨⟨l₁⟩⟩ := hp n (σ ≫ q) τ (by rw [← hσ]; rfl) ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨⟨l⟩⟩ := hq n σ l₁.l hσ ⟨l₁.fac_left.symm⟩
  exact ⟨⟨⟨l.l, l.fac_left, by rw [← Category.assoc, l.fac_right, l₁.fac_right]⟩⟩⟩

/-- An object of `C`, at every place, is an algebra of the cocartesian monoidal category `C^⊔`
(each object is a monoid for the coproduct in exactly one way). -/
theorem isFibrationAInfinityAlgebra_const (c : C) :
    IsFibrationAInfinityAlgebra (proj.{u} C) (spreadMap ((Functor.const _).obj c)) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨e⟩ := e
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin : FinPointed.inert (Ass.toFinPointed.map (cutFunctor.map f)) :=
    CutAlgebraExample.cutFunctor_map_inert f he
  let φ := (spread ((Functor.const _).obj c)).map f
  have hq : IsCocartesianEdge (proj.{u} C) (ULift.up (ComposableArrows.mk₁ φ)) := by
    refine isCocartesianEdge_uliftFunctor_nerveMap _ φ fun z g w hw => ?_
    have hne : (Ass.Hom.toFinPointed (cutFunctor.map f)).hom.toFun none = none :=
      (Ass.Hom.toFinPointed (cutFunctor.map f)).hom.map_point
    have hpre : ∀ j, ∃ k, (Ass.Hom.toFinPointed (cutFunctor.map f)).hom.toFun (some k) = some j := by
      intro j
      obtain ⟨o, ho, -⟩ := hin j
      cases o with
      | none => exact absurd (hne.symm.trans ho) (Option.some_ne_none _).symm
      | some k => exact ⟨k, ho⟩
    have hgw : ∀ k j l, (Ass.Hom.toFinPointed (cutFunctor.map f)).hom.toFun (some k) = some j →
        (Ass.Hom.toFinPointed w).hom.toFun (some j) = some l →
          (Ass.Hom.toFinPointed g.map).hom.toFun (some k) = some l := fun k j l hk hl => by
      refine (congrArg (fun m => (Ass.Hom.toFinPointed m).hom.toFun (some k))
        (hw : cutFunctor.map f ≫ w = g.map)).symm.trans ?_
      exact (congrArg (Ass.Hom.toFinPointed w).hom.toFun hk).trans hl
    refine ⟨(⟨w, fun j l hl => g.app _ l (hgw _ j l (hpre j).choose_spec hl)⟩ :
      Family.Hom _ z), ⟨rfl, ?_⟩, fun h hh => ?_⟩
    · refine Family.Hom.ext' hw fun k l h₁ h₂ => ?_
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (isSome_of_comp _ _ h₁)
      refine (Family.Hom.comp_app φ _ h₁ hj).trans ((Category.id_comp _).trans ?_)
      obtain rfl : (hpre j).choose = k := by
        obtain ⟨o, -, huniq⟩ := hin j
        exact Option.some_injective _ ((huniq _ (hpre j).choose_spec).trans (huniq _ hj).symm)
      rfl
    · obtain ⟨hm, hg⟩ := hh
      refine Family.Hom.ext' hm fun j l h₁ h₂ => ?_
      subst hg
      exact ((Family.Hom.comp_app φ h (hgw _ j l (hpre j).choose_spec h₂) (hpre j).choose_spec).trans
        (Category.id_comp _)).symm
  have hφ : (spreadMap.{u} ((Functor.const _).obj c)).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      ULift.up (ComposableArrows.mk₁ φ) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hφ]
  exact ⟨hin, isCocartesianEdge_comp _ _ _ hq
    (AssCocartesian.isCocartesianEdge_assProj _ hin)⟩

/-- A coCartesian edge of a nerve factors every morphism with the same source and image. -/
theorem exists_comp_eq {E B : Type} [Category.{0} E] [Category.{0} B] (P : E ⥤ B) {x y z : E}
    (f : x ⟶ y) (g : x ⟶ z)
    (hc : IsCocartesianEdge (uliftFunctor.{u}.map (nerveMap P)) (ULift.up (ComposableArrows.mk₁ f)))
    (hP : ComposableArrows.mk₁ (P.map f) = ComposableArrows.mk₁ (P.map g)) :
    ∃ h : y ⟶ z, f ≫ h = g := by
  let a : Δ[1] ⟶ uliftFunctor.{u}.obj (nerve E) :=
    yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ f))
  let b : Δ[1] ⟶ uliftFunctor.{u}.obj (nerve E) :=
    yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ g))
  have hab : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b := by
    apply yonedaEquiv.injective
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have haP : a ≫ uliftFunctor.map (nerveMap P) = b ≫ uliftFunctor.map (nerveMap P) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hm : ∀ {v : E} (m : x ⟶ v),
        (uliftFunctor.{u}.map (nerveMap P)).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ m)) =
          (ULift.up (ComposableArrows.mk₁ (P.map m)) : (uliftFunctor.{u}.obj (nerve B)) _⦋1⦌) :=
      fun m => ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [hm f, hm g, hP]
  let h₂ : (Λ[2, 0] : SSet.{u}) ⟶ uliftFunctor.{u}.obj (nerve E) :=
    horn₂₀.isPushout.desc a b hab
  have h01 : horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 _ :=
    yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have h02 : horn₂₀.ι₀₂.{u} ≫ Λ[2, 0].ι ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 _ :=
    yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have sq : CommSq h₂ Λ[2, 0].ι (uliftFunctor.map (nerveMap P))
      (SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ a ≫ uliftFunctor.map (nerveMap P)) :=
    ⟨horn₂₀.isPushout.hom_ext
      (by rw [horn₂₀.isPushout.inl_desc_assoc, reassoc_of% h01])
      (by rw [horn₂₀.isPushout.inr_desc_assoc, reassoc_of% h02, haP])⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 h₂ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]; exact Equiv.apply_symm_apply _ _) sq
  obtain ⟨t, ht⟩ := yonedaEquiv.symm.surjective l
  have hh : Λ[2, 0].ι ≫ yonedaEquiv.symm t = h₂ := by rw [ht, hl]
  have k01 := congrArg (fun φ => yonedaEquiv (horn₂₀.ι₀₁ ≫ φ)) hh
  have k02 := congrArg (fun φ => yonedaEquiv (horn₂₀.ι₀₂ ≫ φ)) hh
  simp only [h₂, horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inr_desc, horn.ι_ι_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, a, b] at k01 k02
  obtain ⟨t⟩ := t
  obtain ⟨x₀, x₁, x₂, p, q, rfl⟩ := ComposableArrows.mk₂_surjective t
  have e01 : ComposableArrows.mk₁ p = ComposableArrows.mk₁ f :=
    (nerve.δ₂_mk₂_eq p q).symm.trans (congrArg ULift.down k01)
  have e02 : ComposableArrows.mk₁ (p ≫ q) = ComposableArrows.mk₁ g :=
    (nerve.δ₁_mk₂_eq p q).symm.trans (congrArg ULift.down k02)
  obtain rfl : x₀ = x := congrArg (fun X => X.left) e01
  obtain rfl : x₁ = y := congrArg (fun X => X.right) e01
  obtain rfl : x₂ = z := congrArg (fun X => X.right) e02
  obtain rfl : p = f := eq_of_heq (congr_arg_heq ComposableArrows.hom e01)
  exact ⟨q, eq_of_heq (congr_arg_heq ComposableArrows.hom e02)⟩

/-- The graph of the identity: each place of `Cut([n])` gets `[n]`. It lies over `Cut` in the
cocartesian monoidal category of `Δᵒᵖ` but is no algebra, as `[2] → [1]` has no left inverse. -/
theorem not_isFibrationAInfinityAlgebra_spread_id :
    ¬ IsFibrationAInfinityAlgebra (proj.{u} SimplexCategoryᵒᵖ) (spreadMap (𝟭 _)) := by
  intro hA
  let f : op ⦋2⦌ ⟶ op ⦋1⦌ := (SimplexCategory.δ (n := 1) 0).op
  let φ := (spread (𝟭 SimplexCategoryᵒᵖ)).map f
  have he : IsInertDeltaOpEdge (ULift.up (ComposableArrows.mk₁ f) : deltaOpNerve.{u} _⦋1⦌) :=
    (CutAlgebraExample.deltaZeroEdge_inert_not_active.{u}).1
  have hc := (hA.2 _ he).2
  have hφ : (spreadMap.{u} (𝟭 _)).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      ULift.up (ComposableArrows.mk₁ φ) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hφ] at hc
  change IsCocartesianEdge (uliftFunctor.map (nerveMap (forget _ ⋙ Ass.toFinPointed)))
    (ULift.up (ComposableArrows.mk₁ φ)) at hc
  obtain ⟨h, hh⟩ := exists_comp_eq (forget (SimplexCategoryᵒᵖ) ⋙ Ass.toFinPointed) φ
    (z := ⟨cutFunctor.obj (op ⦋1⦌), fun _ => op ⦋2⦌⟩) ⟨cutFunctor.map f, fun _ _ _ => 𝟙 _⟩ hc rfl
  have hk : (Ass.Hom.toFinPointed (cutFunctor.map f)).hom.toFun (some (⟨1, by decide⟩ : Fin 2)) =
      some (⟨0, by decide⟩ : Fin 1) := rfl
  have hl : (Ass.Hom.toFinPointed (φ.map ≫ h.map)).hom.toFun (some (⟨1, by decide⟩ : Fin 2)) =
      some (⟨0, by decide⟩ : Fin 1) :=
    (congrArg (fun m : Family.Hom _ _ => (Ass.Hom.toFinPointed m.map).hom.toFun _) hh).trans hk
  have e : f ≫ h.app _ _ (snd_of_comp φ.map h.map hk hl) = 𝟙 (op ⦋2⦌) := by
    refine (Family.Hom.comp_app φ h hl hk).symm.trans ?_
    revert hl
    change ∀ hl, (φ ≫ h).app _ _ hl = 𝟙 _
    rw [hh]
    exact fun _ => rfl
  have hs : Function.Surjective f.unop.toOrderHom := fun y =>
    ⟨(h.app _ _ (snd_of_comp φ.map h.map hk hl)).unop.toOrderHom y,
      congrArg (fun k : ⦋2⦌ ⟶ ⦋2⦌ => k.toOrderHom y) (congrArg Quiver.Hom.unop e)⟩
  exact absurd (Fintype.card_le_of_surjective _ hs) (by decide)

/-- The vertex of the functors over `Assoc^⊗` that names `spreadMap B`. -/
def spreadVertex (B : SimplexCategoryᵒᵖ ⥤ C) :
    (relativeFunctorSpace cutNerve.{u} (proj C)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst deltaOpNerve.{u} Δ[0] ≫ spreadMap B)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, spreadMap_proj]))

/-- The vertex `spreadVertex B` names `spreadMap B`. -/
theorem toHom_spreadVertex (B : SimplexCategoryᵒᵖ ⥤ C) :
    relativeFunctorSpace.toHom (spreadVertex.{u} B) = spreadMap B := by
  rw [relativeFunctorSpace.toHom, homOfVertex, spreadVertex, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- In the cocartesian monoidal category of `C` every object, with its fold maps, is a vertex of
`Alg_{A∞}`. -/
theorem spreadVertex_const_mem (c : C) :
    spreadVertex ((Functor.const _).obj c) ∈
      (fibrationAInfinityAlgebras (proj.{u} C)).obj (op ⦋0⦌) :=
  (mem_fibrationAInfinityAlgebras_iff _ _).2
    (by rw [toHom_spreadVertex]; exact (isFibrationAInfinityAlgebra_const c).2)

/-- In the cocartesian monoidal category of `Δᵒᵖ` the functor over `Cut` with `[n]` at each place of
`Cut([n])` is outside `Alg_{A∞}`. -/
theorem spreadVertex_id_notMem :
    spreadVertex (𝟭 SimplexCategoryᵒᵖ) ∉
      (fibrationAInfinityAlgebras (proj.{u} SimplexCategoryᵒᵖ)).obj (op ⦋0⦌) := fun h =>
  not_isFibrationAInfinityAlgebra_spread_id
    ⟨rfl, toHom_spreadVertex (𝟭 SimplexCategoryᵒᵖ) ▸ (mem_fibrationAInfinityAlgebras_iff _ _).1 h⟩

end SSet.CutSanity.CocartesianOperad
