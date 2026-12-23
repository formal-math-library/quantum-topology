import Canon.AlgebraicTopology.Quasicategory.Operad.ApproximationTheory
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Nonunital
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Core

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet ApproximationSanity

noncomputable section

namespace ApproximationTheorySanity

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` is inert: only `i` goes to `1`. -/
theorem proj_inert (n : ℕ) (i : Fin n) : FinPointed.inert (FinPointed.proj n i) := by
  intro j
  refine ⟨some i, ?_, ?_⟩
  · change (if i = i then some (0 : Fin 1) else none) = some j
    rw [if_pos rfl, Subsingleton.elim j 0]
  · rintro (_ | k) hk
    · change (none : Option (Fin 1)) = some j at hk
      exact absurd hk (Option.some_ne_none j).symm
    · change (if k = i then some (0 : Fin 1) else none) = some j at hk
      split_ifs at hk with h
      rw [h]

/-- Every edge is `q`-Cartesian for an isomorphism `q` (lift through `q⁻¹`). -/
theorem isCartesianEdge_of_isIso {C X : SSet.{u}} (q : C ⟶ X) [IsIso q] (e : C _⦋1⦌) :
    IsCartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- A vertex satisfying `R` lies in `largestWith X 0 R` (via the subcomplex it generates). -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- The edge named by the arrow vertex of an edge `e` is `e`. -/
theorem edgeOfArrowVertex_diagramVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (diagramVertex (SSet.yonedaEquiv.symm e)) = e := by
  change SSet.yonedaEquiv (diagramOf (SSet.yonedaEquiv.symm
    (diagramVertex (SSet.yonedaEquiv.symm e)))) = e
  rw [diagramOf_diagramVertex, Equiv.apply_symm_apply]

/-- Evaluating the vertex of `Fun(K, X)` named by `g` at `k` gives `g(k)`. -/
theorem evalAt_diagramVertex {K X : SSet.{u}} (g : K ⟶ X) (k : K _⦋0⦌) :
    (evalAt X k).app _ (diagramVertex g) = g.app _ k := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, ← const_comp (diagramVertex g) (evalAt X k),
    ← yonedaEquiv_symm_zero (diagramVertex g), diagramVertex, Equiv.symm_apply_apply, evalAt,
    ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const k) (curry (fst K Δ[0] ≫ g)) = lift (const k) (𝟙 Δ[0]) ≫
      (K ◁ curry (fst K Δ[0] ≫ g)) by rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_fst_assoc, const_comp]

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom,
    ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- `N(Fin∗)` abbreviated. -/
abbrev nFin : SSet.{u} := finPointedNerve.{u}

/-- Evaluation `Fun(Δ¹, N(Fin∗)) → N(Fin∗)` at `0`. -/
abbrev evalZero : (ihom (Δ[1] : SSet.{u})).obj nFin.{u} ⟶ nFin.{u} :=
  evalAt nFin (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)

/-- `Δ¹ → N(Fin∗)` constant at `⟨2⟩`: every edge lies over `id_⟨2⟩`, none over `id_⟨1⟩`. -/
abbrev twoOver : (Δ[1] : SSet.{u}) ⟶ nFin.{u} := const (finStarVertex 2)

/-- Degenerate case: every object of `Tup_0` is `⟨0⟩ → ⟨0⟩` (an active map to `⟨0⟩` has empty
source), so `Tup_0` is the point (the `0`-tuples). -/
theorem tup_zero_left (X : FinPointed.Tup 0) : X.of.obj.left = (0 : ℕ) := by
  by_contra h
  have hx := X.of.property (some ⟨0, Nat.pos_of_ne_zero h⟩)
  cases h' : X.of.obj.hom.hom.toFun (some ⟨0, Nat.pos_of_ne_zero h⟩) with
  | none => exact Option.some_ne_none _ (hx h')
  | some j => exact Fin.elim0 j

/-- The object `⟨2⟩ → ⟨1⟩` of `Tup_1` (the one-tuple `({1, 2})`). -/
def tupFold : FinPointed.Tup 1 := ⟨⟨Over.mk (FinPointed.fold 2), fold_isActive 2⟩⟩

/-- The transposition of `⟨2⟩`. -/
def swapIso : FinPointed.of 2 ≅ FinPointed.of 2 :=
  InducedCategory.isoMk (Pointed.Iso.mk (Equiv.optionCongr (Equiv.swap 0 1)) rfl)

/-- The transposition as an automorphism of `tupFold` in `Tup_1`. -/
def tupSwap : tupFold ⟶ tupFold :=
  CoreHom.mk (ObjectProperty.isoMk _ (Over.isoMk swapIso (by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | i
    · rfl
    · fin_cases i <;> rfl)))

/-- Test (`Tup_1` is the groupoid of finite sets): `Tup_1` is not discrete, the transposition of
`{1, 2}` is a non-identity automorphism. -/
theorem tupSwap_ne_id : tupSwap ≠ 𝟙 tupFold := by
  intro h
  have := congrArg (fun g : tupFold ⟶ tupFold =>
    g.iso.hom.hom.left.hom.toFun (some ⟨0, by decide⟩)) h
  exact absurd this (by decide)

/-- For `f = id`, the edges inert relative to `f` are the inert edges of `O^⊗`. -/
theorem isRelativeInert_id_iff {O : SSet.{u}} (p : O ⟶ nFin.{u}) (e : O _⦋1⦌) :
    IsRelativeInert p (𝟙 O) e ↔ IsInertOver p e := Iff.rfl

/-- For `f : Δ⁰ → N(Fin∗)` at `⟨1⟩` (not an isomorphism), the degenerate edge is inert relative to
`f`: coCartesianness is asked in `O^⊗` (for `p`), not for `f` or `p ∘ f`. -/
theorem isRelativeInert_const :
    IsRelativeInert (𝟙 nFin.{u}) (const (X := Δ[0]) (finStarVertex 1))
      ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :=
  ⟨(approximationPreoperad (𝟙 nFin.{u}) (const (X := Δ[0]) (finStarVertex 1))).marked_inert
    ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    (Or.inr (σ_mem_degenerate (X := Δ[0]) 0 (stdSimplex.obj₀Equiv.symm 0))),
    isCocartesianEdge_of_isIso _ _⟩

/-- The fold `⟨2⟩ → ⟨1⟩` is `id`-active in `N(Fin∗)`. -/
theorem isRelativeActive_fold :
    IsRelativeActive (𝟙 nFin.{u}) (𝟙 _) (finStarEdge (FinPointed.fold 2)) :=
  ⟨isCartesianEdge_of_isIso _ _, fold_isActive 2⟩

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is not `id`-active (it sends `2` to `∗`). -/
theorem not_isRelativeActive_proj :
    ¬ IsRelativeActive (𝟙 nFin.{u}) (𝟙 _) (finStarEdge (FinPointed.proj 2 0)) :=
  fun h => Option.some_ne_none _ (h.2 (some ⟨1, by decide⟩) rfl)

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` (not degenerate) is marked in `N(Fin∗)♮`. -/
theorem proj_mem_marked :
    finStarEdge (FinPointed.proj 2 0) ∈ (approximationPreoperad (𝟙 nFin.{u}) (𝟙 _)).marked :=
  Or.inl ⟨proj_inert 2 0, isCocartesianEdge_of_isIso _ _⟩

/-- For `f = id`, `C♮` has the marking of `O^{⊗,♮}`. -/
theorem approximationPreoperad_id_marked (O : InfinityOperad.{u}) :
    (approximationPreoperad O.proj (𝟙 O.toSSet)).marked = O.toPreoperad.marked := rfl

/-- The identity `C → C` is fibrous relative to any `f`. -/
theorem isFibrous_id {C O : SSet.{u}} (p : O ⟶ nFin.{u}) (f : C ⟶ O) :
    IsFibrous p f (𝟙 C) := by
  refine ⟨innerFibrations.id_mem _, fun y α hα _ => ⟨α, hα, rfl, isCocartesianEdge_of_isIso _ _⟩,
    fun n y e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ h₁ h₂ => ⟨τ₀, ?_, Category.comp_id _, fun i => ⟨τ i, ?_,
      Category.comp_id _, h₂ i⟩⟩, fun n x α z _ h => ⟨x, α, rfl, fun i =>
        ⟨(h i).1, (h i).2.2.2.symm, rfl, isCocartesianEdge_of_isIso _ _⟩⟩⟩
  · rw [h₀, Category.comp_id]
  · rw [h₁ i, Category.comp_id]

/-- `∅ → N(Fin∗)` is not fibrous relative to `id`: condition (4) at `n = 0` asks for an object
over `⟨0⟩`. -/
theorem not_isFibrous_empty : ¬ IsFibrous (𝟙 nFin.{u}) (𝟙 _) (emptyMap nFin.{u}) := fun h => by
  obtain ⟨y, -⟩ := h.2.2.2 0 (finStarVertex 0) Fin.elim0 Fin.elim0 rfl fun i => i.elim0
  exact PEmpty.elim y

/-- The arrow vertex of `fold : ⟨2⟩ → ⟨1⟩`. -/
abbrev foldArrow : ((ihom (Δ[1] : SSet.{u})).obj nFin.{u}) _⦋0⦌ :=
  diagramVertex (SSet.yonedaEquiv.symm (finStarEdge (FinPointed.fold 2)))

theorem evalZero_foldArrow : evalZero.{u}.app _ foldArrow = finStarVertex 2 := by
  rw [evalAt_diagramVertex]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The vertex `(⟨2⟩, fold)` of `N(Fin∗) ×_{N(Fin∗)} Fun(Δ¹, N(Fin∗))`. -/
def foldVertex : (pullback (𝟙 nFin.{u}) evalZero.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (const (finStarVertex 2)) (const foldArrow) (by
    rw [Category.comp_id, const_comp, evalZero_foldArrow]))

theorem snd_foldVertex : (pullback.snd (𝟙 nFin.{u}) evalZero.{u}).app _ foldVertex = foldArrow := by
  rw [foldVertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd, ← yonedaEquiv_symm_zero,
    Equiv.apply_symm_apply]

theorem fst_foldVertex :
    (pullback.fst (𝟙 nFin.{u}) evalZero.{u}).app _ foldVertex = finStarVertex 2 := by
  rw [foldVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst, ← yonedaEquiv_symm_zero,
    Equiv.apply_symm_apply]

/-- `(⟨2⟩, fold : ⟨2⟩ → ⟨1⟩)` lies in `Env(N(Fin∗))` (the fold is active). -/
theorem foldVertex_mem :
    foldVertex.{u} ∈ (relativeEnvelope (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by
    change IsRelativeActive (𝟙 nFin.{u}) (𝟙 _)
      (edgeOfArrowVertex ((pullback.snd (𝟙 nFin.{u}) evalZero.{u}).app _ foldVertex))
    rw [snd_foldVertex, edgeOfArrowVertex_diagramVertex]
    exact ⟨isCartesianEdge_of_isIso _ _, fold_isActive 2⟩)

/-- No vertex `(x, ρ¹ : ⟨2⟩ → ⟨1⟩)` lies in `Env(N(Fin∗))`: `ρ¹` is not active. -/
theorem not_mem_relativeEnvelope_proj (v : (pullback (𝟙 nFin.{u}) evalZero.{u}) _⦋0⦌)
    (hv : (pullback.snd (𝟙 nFin.{u}) evalZero.{u}).app _ v =
      diagramVertex (SSet.yonedaEquiv.symm (finStarEdge (FinPointed.proj 2 0)))) :
    v ∉ (relativeEnvelope (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).obj (op ⦋0⦌) := fun h => by
  have h' := (of_mem_largestWith h).2
  change IsActiveOver (𝟙 nFin.{u})
    (edgeOfArrowVertex ((pullback.snd (𝟙 nFin.{u}) evalZero.{u}).app _ v)) at h'
  rw [hv, edgeOfArrowVertex_diagramVertex] at h'
  exact Option.some_ne_none _ (h' (some ⟨1, by decide⟩) rfl)

/-- Degenerate case: the envelope of `∅ → C` has no object. -/
theorem isEmpty_relativeEnvelope_empty {C O : SSet.{u}} (p : O ⟶ nFin.{u}) (f : C ⟶ O) :
    IsEmpty ((relativeEnvelope p f (emptyMap C) : SSet.{u}) _⦋0⦌) :=
  ⟨fun v => PEmpty.elim ((pullback.fst (emptyMap C)
    (evalAt C (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).app _ v.1)⟩

/-- The forgetful map sends `(⟨2⟩, fold)` to the target `⟨1⟩` of `fold`. -/
theorem forget_foldVertex :
    (relativeEnvelope.forget (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).app _ ⟨foldVertex, foldVertex_mem⟩ =
      finStarVertex 1 := by
  change (evalAt nFin.{u} (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)).app _
    ((pullback.snd (𝟙 nFin.{u}) evalZero.{u}).app _ foldVertex) = _
  rw [snd_foldVertex, evalAt_diagramVertex]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The forgetful map is not the projection to `E`: on `(⟨2⟩, fold)` they give `⟨1⟩ ≠ ⟨2⟩`. -/
theorem forget_foldVertex_ne_fst :
    (relativeEnvelope.forget (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).app _ ⟨foldVertex, foldVertex_mem⟩ ≠
      (pullback.fst (𝟙 nFin.{u}) evalZero.{u}).app _ foldVertex := by
  rw [forget_foldVertex, fst_foldVertex]
  intro h
  have := congrArg (fun x : nFin.{u} _⦋0⦌ => (x.down.obj 0 : ℕ)) h
  change (1 : ℕ) = 2 at this
  omega

/-- `id : N(Fin∗) → N(Fin∗)` is an `N(Fin∗)`-algebra object of `N(Fin∗)` (over `ρⁱ` it gives the
inert `ρⁱ`). -/
theorem isRelativeAlgebra_id : IsRelativeAlgebra (𝟙 nFin.{u}) (𝟙 _) (𝟙 _) (𝟙 nFin.{u}) :=
  ⟨rfl, fun n i e he _ => ⟨by
    change FinPointed.inert e.down.hom
    rw [show e = finStarEdge (FinPointed.proj n i) from he]
    exact proj_inert n i, isCocartesianEdge_of_isIso _ _⟩⟩

/-- The constant functor at `⟨1⟩` is not an algebra: it does not lie over `N(Fin∗)`. -/
theorem not_isRelativeAlgebra_const :
    ¬ IsRelativeAlgebra (𝟙 nFin.{u}) (𝟙 _) (𝟙 _) (const (finStarVertex.{u} 1)) := fun h => by
  have := congrArg (fun φ : nFin.{u} ⟶ nFin.{u} => ((φ.app _ (finStarVertex 0)).down.obj 0 : ℕ))
    h.1
  change (1 : ℕ) = 0 at this
  omega

/-- `id : Δ¹ → Δ¹` over `⟨2⟩` is an algebra (no edge lies over any `ρⁱ`). -/
theorem isRelativeAlgebra_twoOver :
    IsRelativeAlgebra (𝟙 nFin.{u}) twoOver twoOver (𝟙 (Δ[1] : SSet.{u})) :=
  ⟨by rw [Category.id_comp, Category.comp_id], fun n i e he _ => by
    have := congrArg (fun x : nFin.{u} _⦋1⦌ => (x.down.obj 1 : ℕ)) he
    change (2 : ℕ) = 1 at this
    omega⟩

/-- `id : N(Fin∗) → N(Fin∗)` names a vertex of `Alg_{N(Fin∗)}(N(Fin∗))`. -/
theorem id_mem_relativeAlgebras :
    vertexOfHom (𝟙 nFin.{u}) (f := 𝟙 _ ≫ 𝟙 _) (q := 𝟙 _) rfl ∈
      (relativeAlgebraObjects (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by rw [toHom_vertexOfHom]; exact isRelativeAlgebra_id)

/-- `id : Δ¹ → Δ¹` over `⟨2⟩` names a vertex of `Alg_{Δ¹}(Δ¹)`. -/
theorem twoOver_mem_relativeAlgebras :
    vertexOfHom (𝟙 (Δ[1] : SSet.{u})) (f := twoOver ≫ 𝟙 _) (q := twoOver)
      (by rw [Category.id_comp, Category.comp_id]) ∈
      (relativeAlgebraObjects (𝟙 nFin.{u}) twoOver twoOver).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by
    rw [toHom_vertexOfHom]; exact isRelativeAlgebra_twoOver)

/-- Local constancy concerns edges over `id_⟨1⟩` only: `id : Δ¹ → Δ¹` over `⟨2⟩` is locally
constant although its edge `0 → 1` (over `id_⟨2⟩`) is not invertible. -/
theorem isLocallyConstantAlgebra_twoOver :
    IsLocallyConstantAlgebra (𝟙 nFin.{u}) twoOver twoOver (𝟙 (Δ[1] : SSet.{u})) :=
  ⟨isRelativeAlgebra_twoOver, fun e he => by
    have := congrArg (fun x : nFin.{u} _⦋1⦌ => (x.down.obj 0 : ℕ)) he
    change (2 : ℕ) = 1 at this
    omega⟩

/-- A locally constant algebra is an algebra: the constant functor at `⟨1⟩` is not one. -/
theorem not_isLocallyConstantAlgebra_const :
    ¬ IsLocallyConstantAlgebra (𝟙 nFin.{u}) (𝟙 _) (𝟙 _) (const (finStarVertex.{u} 1)) :=
  fun h => not_isRelativeAlgebra_const h.1

/-- `id : Δ¹ → Δ¹` over `⟨2⟩` names a vertex of `Alg^loc_{Δ¹}(Δ¹)`. -/
theorem twoOver_mem_locallyConstantAlgebras :
    vertexOfHom (𝟙 (Δ[1] : SSet.{u})) (f := twoOver ≫ 𝟙 _) (q := twoOver)
      (by rw [Category.id_comp, Category.comp_id]) ∈
      (locallyConstantAlgebras (𝟙 nFin.{u}) twoOver twoOver).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by
    rw [toHom_vertexOfHom]; exact isLocallyConstantAlgebra_twoOver)

/-- `Alg^loc_C(O') ⊆ Alg_C(O')`. -/
theorem locallyConstantAlgebras_le {C O O' : SSet.{u}} (p : O ⟶ nFin.{u}) (f : C ⟶ O)
    (q : O' ⟶ nFin.{u}) : locallyConstantAlgebras p f q ≤ relativeAlgebraObjects p f q := by
  unfold locallyConstantAlgebras relativeAlgebraObjects Subcomplex.largestWith
  exact sSup_le_sSup fun A hA s hs => (hA s hs).1

/-- The nondegenerate edge `0 → 1` of `Δ¹`. -/
abbrev e01 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)

/-- The constant map `Δ¹ → Δ¹` at the vertex `k`. -/
abbrev c1 (k : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ k)

/-- `Δ¹ → N(Fin∗)` constant at `⟨1⟩`: every edge lies over `id_⟨1⟩`. -/
abbrev oneOver : (Δ[1] : SSet.{u}) ⟶ nFin.{u} := const (finStarVertex 1)

theorem yonedaEquiv_id_eq_e01 : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) = e01 := by
  ext i; fin_cases i <;> rfl

/-- The horn `Λ[2, 0] → Δ¹` with edge `{0, 1}` the edge `0 → 1` and edge `{0, 2}` at `0`. -/
def badHorn₀ : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (c1 0) (by
    simp only [Category.comp_id]
    change SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
    erw [← Functor.map_comp]; congr 1; ext i; fin_cases i; rfl)

theorem horn_edge_eq_ι₀₁ :
    horn.edge.{u} 2 0 0 1 (by decide) (by decide) = horn₂₀.ι₀₁.app _ e01 := by
  apply Subtype.ext
  change _ = (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι).app (op ⦋1⦌) e01
  rw [horn.ι_ι]
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

theorem badHorn₀_edge :
    badHorn₀.{u}.app _ (horn.edge 2 0 0 1 (by decide) (by decide)) = e01 := by
  rw [horn_edge_eq_ι₀₁, ← NatTrans.comp_app_apply, badHorn₀, horn₂₀.isPushout.inl_desc]
  rfl

/-- `badHorn₀` has no filler: it would need an edge `1 → 0` of `Δ¹`. -/
theorem no_lift₀ (l : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (h : Λ[2, 0].ι ≫ l = badHorn₀) : False := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective l
  have h1 := horn₂₀.ι₀₁ ≫= h
  have h2 := horn₂₀.ι₀₂ ≫= h
  rw [horn.ι_ι_assoc, badHorn₀, horn₂₀.isPushout.inl_desc] at h1
  rw [horn.ι_ι_assoc, badHorn₀, horn₂₀.isPushout.inr_desc] at h2
  change SSet.stdSimplex.map _ ≫ _ = _ at h1 h2
  erw [← Functor.map_comp] at h1 h2
  have F1 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    (SSet.stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_injective
      (h1.trans (CategoryTheory.Functor.map_id _ _).symm)
  have F2 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const _ _ 0 :=
    (SSet.stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_injective h2
  have e1 := congrArg (fun k => k.toOrderHom 1) F1
  have e2 := congrArg (fun k => k.toOrderHom 1) F2
  have m := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  change g.toOrderHom 1 = 1 at e1
  change g.toOrderHom 2 = 0 at e2
  rw [e1, e2] at m
  exact absurd m (by decide)

/-- The horn `Λ[2, 2] → Δ¹` with edge `{1, 2}` the edge `0 → 1` and edge `{0, 2}` at `1`. -/
def badHorn₂ : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₂.isPushout.desc (c1 1) (𝟙 _) (by
    simp only [Category.comp_id]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    erw [← Functor.map_comp]; congr 1; ext i; fin_cases i; rfl)

theorem badHorn₂_edge :
    badHorn₂.{u}.app _ (horn.edge 2 2 1 2 (by decide) (by decide)) = e01 := by
  have : horn.edge.{u} 2 2 1 2 (by decide) (by decide) = horn₂₂.ι₁₂.app _ e01 := by
    apply Subtype.ext
    change _ = (horn₂₂.ι₁₂ ≫ Λ[2, 2].ι).app (op ⦋1⦌) e01
    rw [horn.ι_ι]
    apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i <;> rfl
  rw [this, ← NatTrans.comp_app_apply, badHorn₂, horn₂₂.isPushout.inr_desc]
  rfl

/-- `badHorn₂` has no filler: it would need an edge `1 → 0` of `Δ¹`. -/
theorem no_lift₂ (l : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (h : Λ[2, 2].ι ≫ l = badHorn₂) : False := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective l
  have h1 := horn₂₂.ι₀₂ ≫= h
  have h2 := horn₂₂.ι₁₂ ≫= h
  rw [horn.ι_ι_assoc, badHorn₂, horn₂₂.isPushout.inl_desc] at h1
  rw [horn.ι_ι_assoc, badHorn₂, horn₂₂.isPushout.inr_desc] at h2
  change SSet.stdSimplex.map _ ≫ _ = _ at h1 h2
  erw [← Functor.map_comp] at h1 h2
  have F1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const _ _ 1 :=
    (SSet.stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_injective h1
  have F2 : SimplexCategory.δ 0 ≫ g = 𝟙 _ :=
    (SSet.stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_injective
      (h2.trans (CategoryTheory.Functor.map_id _ _).symm)
  have e1 := congrArg (fun k => k.toOrderHom 0) F1
  have e2 := congrArg (fun k => k.toOrderHom 0) F2
  have m := g.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  change g.toOrderHom 0 = 1 at e1
  change g.toOrderHom 1 = 0 at e2
  rw [e1, e2] at m
  exact absurd m (by decide)

/-- Every edge of `Δ¹` lies over `id_⟨1⟩` under `const ⟨1⟩`. -/
theorem oneOver_app (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    oneOver.app _ e = finStarEdge (𝟙 (FinPointed.of 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    (by rfl))

/-- The degenerate edge at `⟨1⟩` is `id_⟨1⟩`. -/
theorem σ_finStarVertex_one :
    finPointedNerve.{u}.σ 0 (finStarVertex 1) = finStarEdge (𝟙 (FinPointed.of 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    (by rfl))

/-- The edge `0 → 1` of `Δ¹` lies over the active `id_⟨1⟩` under `const ⟨1⟩`. -/
theorem isActiveOver_oneOver : IsActiveOver (𝟙 nFin.{u}) (oneOver.app _ e01) :=
  fun _ h => h

/-- The `f`-Cartesian conjunct is tested: for `f = const ⟨1⟩ : Δ¹ → N(Fin∗)` (and `p = id`) the
edge `0 → 1` lies over the active `id_⟨1⟩` but is not `f`-Cartesian (the right horn `Λ[2, 2]`
with vertices `1, 0, 1` has no filler), so it is not `f`-active. -/
theorem not_isRelativeActive_oneOver : ¬ IsRelativeActive (𝟙 nFin.{u}) oneOver e01 := fun h => by
  have sq : CommSq badHorn₂ Λ[2, 2].ι oneOver (const (finStarVertex 1)) :=
    ⟨by rw [comp_const, comp_const]⟩
  obtain ⟨⟨L⟩⟩ := h.1 0 badHorn₂ _ badHorn₂_edge sq
  exact no_lift₂ L.l L.fac_left

/-- The `f`-Cartesian conjunct is tested in the envelope too: for `f = const ⟨1⟩` the pair `(0, 0 → 1)`
is not an object of the envelope of `id : Δ¹ → Δ¹`, although `0 → 1` lies over the active `id_⟨1⟩`. -/
theorem not_mem_relativeEnvelope_oneOver
    (v : (pullback (𝟙 (Δ[1] : SSet.{u})) (evalAt Δ[1] (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌)
    (hv : (pullback.snd (𝟙 (Δ[1] : SSet.{u})) (evalAt Δ[1] (stdSimplex.obj₀Equiv.symm 0))).app _ v =
      diagramVertex (SSet.yonedaEquiv.symm e01)) :
    v ∉ (relativeEnvelope (𝟙 nFin.{u}) oneOver (𝟙 _)).obj (op ⦋0⦌) := fun h => by
  have h' := of_mem_largestWith h
  rw [hv, edgeOfArrowVertex_diagramVertex] at h'
  exact not_isRelativeActive_oneOver h'

/-- The edge `0 → 1` of `Δ¹` is not locally `const ⟨1⟩`-coCartesian: in the base change along
its image, the left horn `Λ[2, 0]` with first component `0, 1, 0` has no filler. -/
theorem not_isLocallyCocartesianEdge_e01 : ¬ IsLocallyCocartesianEdge oneOver.{u} e01 := by
  intro h
  have hb : SSet.yonedaEquiv.symm (oneOver.{u}.app _ e01) = const (finStarVertex 1) := by
    rw [← SSet.yonedaEquiv_symm_comp, comp_const]
  let τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 1)
  let H : (Λ[2, 0] : SSet.{u}) ⟶ pullback oneOver.{u} (SSet.yonedaEquiv.symm (oneOver.app _ e01)) :=
    pullback.lift badHorn₀ (Λ[2, 0].ι ≫ τ) (by simp only [hb, comp_const])
  have hτ : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ τ = 𝟙 _ := by
    rw [horn.ι_ι_assoc, ← (SSet.stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_id]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    erw [← Functor.map_comp]; congr 1; ext i; fin_cases i <;> rfl
  have hy : SSet.yonedaEquiv.symm e01 = 𝟙 (Δ[1] : SSet.{u}) := by
    rw [← yonedaEquiv_id_eq_e01, Equiv.symm_apply_apply]
  have hedge : H.app _ (horn.edge 2 0 0 1 (by decide) (by decide)) =
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e01) (𝟙 _)
        (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])) := by
    rw [horn_edge_eq_ι₀₁, ← NatTrans.comp_app_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp e01 (horn₂₀.ι₀₁ ≫ H), Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc]
      erw [pullback.lift_fst]
      rw [badHorn₀, horn₂₀.isPushout.inl_desc, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc]
      erw [pullback.lift_snd]
      rw [hτ, Category.comp_id, hy]
  have sq : CommSq H Λ[2, 0].ι (pullback.snd _ _) τ := ⟨pullback.lift_snd _ _ _⟩
  obtain ⟨⟨L⟩⟩ := h 0 H τ hedge sq
  exact no_lift₀ (L.l ≫ pullback.fst _ _)
    (by rw [← Category.assoc, L.fac_left]; exact pullback.lift_fst _ _ _)

/-- A map `φ : K → Δ¹` from a simplicial subset of `Δ[m]` reads vertex values off `K`: two
simplices of `K` with the same `m`-vertex at the given positions have the same value. -/
theorem app_apply_eq {m : ℕ} {K : (Δ[m] : SSet.{u}).Subcomplex} (φ : (K : SSet.{u}) ⟶ Δ[1])
    {d d' : ℕ} (s : (K : SSet.{u}) _⦋d⦌) (s' : (K : SSet.{u}) _⦋d'⦌) (j : Fin (d + 1))
    (j' : Fin (d' + 1)) (h : s.1 j = s'.1 j') : φ.app _ s j = φ.app _ s' j' := by
  have e1 : φ.app _ s j =
      φ.app _ ((K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s) 0 := by
    rw [NatTrans.naturality_apply]; rfl
  have e2 : φ.app _ s' j' =
      φ.app _ ((K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d'⦌ j').op s') 0 := by
    rw [NatTrans.naturality_apply]; rfl
  rw [e1, e2]
  congr 2
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  exact congrArg Fin.val h

/-- A left horn `Λ[n + 2, 0] → Δ¹` whose edge `{0, 1}` is degenerate extends to `Δ[n + 2]`. -/
theorem exists_extension (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1])
    (hσ : σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) 0 =
      σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) 1) :
    ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1], Λ[n + 2, 0].ι ≫ l = σ := by
  have hc : ∀ k : Fin (n + 3), ({0, 0, k} : Finset (Fin (n + 3))).card ≤ n + 2 := fun k => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  let E : ∀ k : Fin (n + 3), (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ := fun k =>
    horn.edge (n + 2) 0 0 k (Fin.zero_le _) (hc k)
  let g : Fin (n + 3) → Fin 2 := fun k => σ.app _ (E k) 1
  have g0 : ∀ k, g 0 ≤ g k := fun k => by
    have := SSet.stdSimplex.monotone_apply (σ.app _ (E k)) (show (0 : Fin 2) ≤ 1 by decide)
    refine le_of_eq_of_le ?_ this
    exact app_apply_eq σ _ _ _ _ rfl
  have g1 : g 1 = g 0 := by
    refine (app_apply_eq σ _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (hc 1)) _ 1 rfl).trans ?_
    exact hσ.symm.trans (app_apply_eq σ _ _ _ _ rfl)
  have gm : Monotone g := by
    intro j k hjk
    by_cases hj0 : j = 0
    · subst hj0; exact g0 k
    by_cases hj1 : j = 1
    · subst hj1; rw [g1]; exact g0 k
    by_cases hk1 : k = 1
    · subst hk1
      exfalso
      have : (j : ℕ) ≤ 1 := hjk
      have h0 : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
      have h1 : (j : ℕ) ≠ 1 := fun h => hj1 (Fin.ext h)
      omega
    have hcard : ({0, j, k} : Finset (Fin (n + 3))).card ≤ n + 2 := by
      have hsub : ({0, j, k} : Finset (Fin (n + 3))) ⊆ Finset.univ.erase 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rcases hx with rfl | rfl | rfl
        · exact zero_ne_one
        · exact hj1
        · exact hk1
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have := SSet.stdSimplex.monotone_apply (σ.app _ (horn.edge (n + 2) 0 j k hjk hcard))
      (show (0 : Fin 2) ≤ 1 by decide)
    exact (app_apply_eq σ (E j) (horn.edge (n + 2) 0 j k hjk hcard) 1 0 rfl).trans_le
      (this.trans_eq (app_apply_eq σ (horn.edge (n + 2) 0 j k hjk hcard) (E k) 1 1 rfl))
  refine ⟨SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk ⟨g, gm⟩), ?_⟩
  refine NatTrans.ext (funext fun d => ?_)
  induction d using Opposite.rec with | _ d => ?_
  obtain ⟨d⟩ := d
  ext t i
  change (g (t.1 i) : ℕ) = (σ.app _ t i : ℕ)
  exact congrArg Fin.val (app_apply_eq σ (E (t.1 i)) t 1 i rfl)

/-- In `Δ¹ × N(Fin∗)` over `N(Fin∗)` (the second projection), an edge whose `Δ¹`-component is
degenerate is coCartesian. -/
theorem isCocartesianEdge_snd (e : ((Δ[1] : SSet.{u}) ⊗ nFin.{u}) _⦋1⦌)
    (he : (fst (Δ[1] : SSet.{u}) nFin.{u}).app _ e 0 = (fst (Δ[1] : SSet.{u}) nFin.{u}).app _ e 1) :
    IsCocartesianEdge (snd (Δ[1] : SSet.{u}) nFin.{u}) e := by
  intro n σ τ hσ sq
  obtain ⟨l, hl⟩ := exists_extension n (σ ≫ fst _ _) (by
    rw [NatTrans.comp_app_apply, hσ]; exact he)
  exact ⟨⟨{ l := lift l τ
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, hl]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- `Δ¹ × N(Fin∗)`, over `N(Fin∗)` by the second projection. -/
abbrev lineOver : ((Δ[1] : SSet.{u}) ⊗ nFin.{u}) ⟶ nFin.{u} := snd _ _

/-- `A = (id, const ⟨1⟩) : Δ¹ → Δ¹ × N(Fin∗)`: the identity of `Δ¹` over the constant `⟨1⟩`. -/
abbrev lineAlg : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ nFin.{u} := lift (𝟙 _) oneOver

theorem lineAlg_comp : lineAlg.{u} ≫ lineOver = oneOver ≫ 𝟙 nFin.{u} := by
  rw [lift_snd, Category.comp_id]

theorem eq_e01_of_ne (e : (Δ[1] : SSet.{u}) _⦋1⦌) (h : e 0 ≠ e 1) : e = e01 := by
  have m := SSet.stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  have h0 : (e 0 : ℕ) ≠ e 1 := fun h' => h (Fin.ext h')
  have m' : (e 0 : ℕ) ≤ e 1 := m
  have := (e 1).isLt
  fin_cases i
  · change (e 0 : ℕ) = 0; omega
  · change (e 1 : ℕ) = 1; omega

/-- `A = (id, const ⟨1⟩) : Δ¹ → Δ¹ × N(Fin∗)` (`C = Δ¹` over the constant `⟨1⟩`) is an algebra:
the edge `0 → 1` is not locally coCartesian, and the degenerate edges go to coCartesian edges. -/
theorem isRelativeAlgebra_lineAlg :
    IsRelativeAlgebra (𝟙 nFin.{u}) oneOver lineOver lineAlg := by
  refine ⟨lineAlg_comp, fun n i e he hloc => ?_⟩
  by_cases h : e 0 = e 1
  · refine ⟨?_, isCocartesianEdge_snd _ (by rw [← NatTrans.comp_app_apply, lift_fst]; exact h)⟩
    have : lineOver.app _ (lineAlg.app _ e) = finStarEdge (FinPointed.proj n i) := by
      rw [← NatTrans.comp_app_apply, lineAlg_comp]; exact he
    rw [this]
    exact proj_inert n i
  · rw [eq_e01_of_ne e h, Category.comp_id] at hloc
    exact absurd hloc not_isLocallyCocartesianEdge_e01

/-- `A(0 → 1)` is not invertible in `Δ¹ × N(Fin∗)`: its `Δ¹`-component would need an edge
`1 → 0`. -/
theorem not_isInvertibleEdge_lineAlg :
    ¬ ((Δ[1] : SSet.{u}) ⊗ nFin.{u}).IsInvertibleEdge (lineAlg.app _ e01) := by
  rintro ⟨I⟩
  let k := (fst (Δ[1] : SSet.{u}) nFin.{u}).app _ I.inv.edge
  have nat : ∀ (i : Fin 2) (y : ((Δ[1] : SSet.{u}) ⊗ nFin.{u}) _⦋1⦌),
      (fst (Δ[1] : SSet.{u}) nFin.{u}).app _ (((Δ[1] : SSet.{u}) ⊗ nFin.{u}).δ i y) =
        (Δ[1] : SSet.{u}).δ i ((fst (Δ[1] : SSet.{u}) nFin.{u}).app _ y) :=
    fun i y => NatTrans.naturality_apply _ _ _
  have hs : (Δ[1] : SSet.{u}).δ 1 k = (fst (Δ[1] : SSet.{u}) nFin.{u}).app _
      (((Δ[1] : SSet.{u}) ⊗ nFin.{u}).δ 0 (lineAlg.app _ e01)) :=
    (I.inv.map (fst (Δ[1] : SSet.{u}) nFin.{u})).src_eq
  have ht : (Δ[1] : SSet.{u}).δ 0 k = (fst (Δ[1] : SSet.{u}) nFin.{u}).app _
      (((Δ[1] : SSet.{u}) ⊗ nFin.{u}).δ 1 (lineAlg.app _ e01)) :=
    (I.inv.map (fst (Δ[1] : SSet.{u}) nFin.{u})).tgt_eq
  rw [nat, ← NatTrans.comp_app_apply, lift_fst] at hs ht
  have a0 : k 0 = 1 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) hs
  have a1 : k 1 = 0 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) ht
  have m := SSet.stdSimplex.monotone_apply k (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a0, a1] at m
  exact absurd m (by decide)

/-- Condition (c) is exercised: `A = (id, const ⟨1⟩)` is an algebra, but its edge `0 → 1` lies
over `id_⟨1⟩` and goes to a non-invertible edge, so `A` is not locally constant. -/
theorem not_isLocallyConstantAlgebra_lineAlg :
    ¬ IsLocallyConstantAlgebra (𝟙 nFin.{u}) oneOver lineOver lineAlg := fun h =>
  not_isInvertibleEdge_lineAlg (h.2 e01 (oneOver_app e01))

/-- Positive non-vacuous instance: `id : N(Fin∗) → N(Fin∗)` is locally constant (the only edge
over `id_⟨1⟩` is the identity, which is invertible). -/
theorem isLocallyConstantAlgebra_id :
    IsLocallyConstantAlgebra (𝟙 nFin.{u}) (𝟙 _) (𝟙 _) (𝟙 nFin.{u}) := by
  refine ⟨isRelativeAlgebra_id, fun e he => ?_⟩
  change e = _ at he
  subst he
  exact ⟨(SSet.Edge.InvStruct.invStructId (finStarVertex.{u} 1)).ofEq σ_finStarVertex_one⟩

/-- `A = (id, const ⟨1⟩)` names a vertex of `Alg_{Δ¹}(Δ¹ × N(Fin∗))`. -/
theorem lineAlg_mem_relativeAlgebras :
    vertexOfHom lineAlg.{u} lineAlg_comp ∈
      (relativeAlgebraObjects (𝟙 nFin.{u}) oneOver lineOver).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by rw [toHom_vertexOfHom]; exact isRelativeAlgebra_lineAlg)

/-- `A = (id, const ⟨1⟩)` is not a vertex of `Alg^loc_{Δ¹}(Δ¹ × N(Fin∗))`. -/
theorem lineAlg_not_mem_locallyConstantAlgebras :
    vertexOfHom lineAlg.{u} lineAlg_comp ∉
      (locallyConstantAlgebras (𝟙 nFin.{u}) oneOver lineOver).obj (op ⦋0⦌) := fun h => by
  have h' := of_mem_largestWith h
  change IsLocallyConstantAlgebra (𝟙 nFin.{u}) oneOver lineOver
    (relativeFunctorSpace.toHom (vertexOfHom lineAlg.{u} lineAlg_comp)) at h'
  rw [toHom_vertexOfHom] at h'
  exact not_isLocallyConstantAlgebra_lineAlg h'

/-- `id : N(Fin∗) → N(Fin∗)` names a vertex of `Alg^loc_{N(Fin∗)}(N(Fin∗))`. -/
theorem id_mem_locallyConstantAlgebras :
    vertexOfHom (𝟙 nFin.{u}) (f := 𝟙 _ ≫ 𝟙 _) (q := 𝟙 _) rfl ∈
      (locallyConstantAlgebras (𝟙 nFin.{u}) (𝟙 _) (𝟙 _)).obj (op ⦋0⦌) :=
  mem_largestWith_zero (by rw [toHom_vertexOfHom]; exact isLocallyConstantAlgebra_id)

end ApproximationTheorySanity
