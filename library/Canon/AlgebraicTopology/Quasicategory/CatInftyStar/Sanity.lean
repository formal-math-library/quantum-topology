import Canon.AlgebraicTopology.Quasicategory.CatInftyStar
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.CoproductsOnly
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.EquivalenceInvariance
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.Quasicategory
import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.Idempotent
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.Quasicategory.CatInftyChain
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.Quasicategory.NerveLimit
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for the subcategory `Cat_∞^⋆`

A chain `C₀ ⟶ C₁ ⟶ ⋯ ⟶ Cₙ` of functors of quasi-categories is a simplex of `Cat_∞`
(`SSet.quasicategoryOfQuasicategories.chainSimplex`), and it lies in `Cat_∞^⋆` exactly when each
`Cᵢ` is idempotent complete with finite colimits and each composite `Cᵢ ⟶ Cⱼ` preserves finite
colimits.  So the vertices of `Cat_∞^⋆` are its objects, the edges between two objects are the
functors that preserve finite colimits, and the composite of two of them is one, with the
triangle it bounds.  Any simplex of `Cat_∞`, whatever its homotopies, lies in `Cat_∞^⋆` as soon
as its edges do.

The finite chains `Δ[n]` are objects, since a colimit there is a supremum, and a map of chains
is a morphism exactly when it preserves the least vertex, the colimit of the empty diagram: the
inclusion of the vertex `0` of `Δ[1]` is a morphism and the inclusion of the vertex `1` is not.
The nerve of `ℕ` is an object, although the diagram `0 ⟶ 1 ⟶ 2 ⟶ ⋯` has no colimit there: only
finite colimits are asked for.  The nerve of `ℤ` is not an object, having no initial object.
Preserving the least element is not enough for a morphism: binary joins must be kept as well.
Finite coproducts do not suffice either, for objects or for morphisms, as the opposites of
finite sets and of non-empty finite sets show.
Preserving all colimits is too much: testing the extended natural numbers for infinity is a
morphism, although it does not preserve the supremum of the finite ones.
Finite colimits are not enough for an object: the coherent nerve of the even differential modules
over two elements has them all and is no object, an idempotent there having no splitting.
`Cat_∞^⋆` is itself an ∞-category.  The edges of chains in `Cat_∞^⋆` are the morphisms of the
category `SSet.CatStar`.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory Simplicial Limits Opposite ExactFunctorSanity
  quasicategoryOfQuasicategories

namespace CatInftyStarSanity

/-! ### Chains of functors -/

/-- The simplex of a chain `C₀ ⟶ ⋯ ⟶ Cₙ` of functors lies in `Cat_∞^⋆` exactly when every `Cᵢ`
is idempotent complete with finite colimits and every composite `Cᵢ ⟶ Cⱼ` of the chain preserves
finite colimits. -/
theorem chainSimplex_mem_catInftyStar_iff {n : ℕ} (x : ComposableArrows QCat.{u} n) :
    chainSimplex x ∈ catInftyStar.obj (op ⦋n⦌) ↔
      (∀ i : Fin (n + 1), IsIdempotentComplete (x.obj i).obj ∧ HasFiniteColimits (x.obj i).obj) ∧
        ∀ (i j : Fin (n + 1)) (h : i ≤ j), IsRightExact (x.map (homOfLE h)).hom := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨fun i ↦ ?_, fun i j h ↦ ?_⟩
    · have := h₀ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
      rw [map_chainSimplex] at this
      exact this
    · have := h₁ (SimplexCategory.mkOfLe i j h)
      rw [map_chainSimplex, edgeFunctor_chainSimplex] at this
      exact this
  · rintro ⟨h₀, h₁⟩
    refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
    · rw [map_chainSimplex]
      exact h₀ _
    · rw [map_chainSimplex, edgeFunctor_chainSimplex]
      exact h₁ _ _ (e.toOrderHom.monotone (Fin.zero_le _))

/-- The objects: a quasi-category is a vertex of `Cat_∞^⋆` exactly when it is idempotent complete
and has finite colimits. -/
theorem mk₀_mem_catInftyStar_iff (C : QCat.{u}) :
    chainSimplex (ComposableArrows.mk₀ C) ∈ catInftyStar.obj (op ⦋0⦌) ↔
      IsIdempotentComplete C.obj ∧ HasFiniteColimits C.obj := by
  rw [chainSimplex_mem_catInftyStar_iff]
  refine ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact isRightExact_id C.obj

/-- The morphisms: a functor `F : C ⟶ D` of quasi-categories is an edge of `Cat_∞^⋆` exactly
when `C` and `D` are objects of it and `F` preserves finite colimits. -/
theorem mk₁_mem_catInftyStar_iff {C D : QCat.{u}} (F : C ⟶ D) :
    chainSimplex (ComposableArrows.mk₁ F) ∈ catInftyStar.obj (op ⦋1⦌) ↔
      (IsIdempotentComplete C.obj ∧ HasFiniteColimits C.obj) ∧
        (IsIdempotentComplete D.obj ∧ HasFiniteColimits D.obj) ∧ IsRightExact F.hom := by
  rw [chainSimplex_mem_catInftyStar_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀ 0, h₀ 1, h₁ 0 1 (by decide)⟩
  · rintro ⟨hC, hD, hF⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact hC
      · exact hD
    · fin_cases i <;> fin_cases j
      · exact isRightExact_id C.obj
      · exact hF
      · exact absurd hij (by decide)
      · exact isRightExact_id D.obj

/-- The composite of two functors that preserve finite colimits preserves them. -/
theorem isRightExact_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsRightExact F)
    (hG : IsRightExact G) : IsRightExact (F ≫ G) := fun K _ p c hc ↦ by
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K _ c₁ h₁
  refine ⟨c₂, a₂.trans (congrArg _ a₁), l₂.trans ((congrArg _ l₁).trans ?_), h₂⟩
  show _ = (((ihom K).map ((ihom Δ[1]).map (F ≫ G))).app _) (coconeLegs c)
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- `Cat_∞^⋆` is a subcategory: the composite of two of its morphisms is a morphism, and the
triangle of two composable morphisms and their composite is a `2`-simplex of it. -/
theorem mk₂_mem_catInftyStar {C D E : QCat.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : chainSimplex (ComposableArrows.mk₁ F) ∈ catInftyStar.obj (op ⦋1⦌))
    (hG : chainSimplex (ComposableArrows.mk₁ G) ∈ catInftyStar.obj (op ⦋1⦌)) :
    chainSimplex (ComposableArrows.mk₁ (F ≫ G)) ∈ catInftyStar.obj (op ⦋1⦌) ∧
      chainSimplex (ComposableArrows.mk₂ F G) ∈ catInftyStar.obj (op ⦋2⦌) := by
  obtain ⟨hC, hD, hF⟩ := (mk₁_mem_catInftyStar_iff F).1 hF
  obtain ⟨-, hE, hG⟩ := (mk₁_mem_catInftyStar_iff G).1 hG
  have hFG : IsRightExact (F ≫ G).hom := isRightExact_comp hF hG
  refine ⟨(mk₁_mem_catInftyStar_iff _).2 ⟨hC, hE, hFG⟩,
    (chainSimplex_mem_catInftyStar_iff _).2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · fin_cases i
    · exact hC
    · exact hD
    · exact hE
  · fin_cases i <;> fin_cases j
    · exact isRightExact_id C.obj
    · exact hF
    · exact hFG
    · exact absurd hij (by decide)
    · exact isRightExact_id D.obj
    · exact hG
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact isRightExact_id E.obj

/-! ### Arbitrary simplices -/

/-- A vertex of `Cat_∞^⋆` is an idempotent complete quasi-category with finite colimits, and the
functor of an edge of `Cat_∞^⋆` preserves finite colimits. -/
theorem isRightExact_edgeFunctor_of_mem_catInftyStar
    (e : quasicategoryOfQuasicategories.{u} _⦋1⦌) (he : e ∈ catInftyStar.obj (op ⦋1⦌)) :
    (IsIdempotentComplete (e.obj ⟨⟨0⟩⟩).obj ∧ HasFiniteColimits (e.obj ⟨⟨0⟩⟩).obj) ∧
      (IsIdempotentComplete (e.obj ⟨⟨1⟩⟩).obj ∧ HasFiniteColimits (e.obj ⟨⟨1⟩⟩).obj) ∧
        IsRightExact (edgeFunctor e) := by
  refine ⟨he.1 (SimplexCategory.δ 1), he.1 (SimplexCategory.δ 0), ?_⟩
  have h := he.2 (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- `Cat_∞^⋆` has all the higher simplices of `Cat_∞` over its edges: a simplex of `Cat_∞`,
whatever its homotopies, lies in `Cat_∞^⋆` exactly when each of its edges does. -/
theorem mem_catInftyStar_iff_forall_edge {n : ℕ}
    (σ : quasicategoryOfQuasicategories.{u} _⦋n⦌) :
    σ ∈ catInftyStar.obj (op ⦋n⦌) ↔ ∀ e : ⦋1⦌ ⟶ ⦋n⦌,
      quasicategoryOfQuasicategories.map e.op σ ∈ catInftyStar.obj (op ⦋1⦌) := by
  refine ⟨fun h e ↦ catInftyStar.map e.op h, fun h ↦ ⟨fun i ↦ ?_, fun e ↦ ?_⟩⟩
  · have h₀ := (h (SimplexCategory.σ 0 ≫ i)).1 (SimplexCategory.δ 0)
    rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_self (i := 0), Category.id_comp] at h₀
    exact h₀
  · have h₁ := (h e).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h₁

/-- Every functor from an object of `Cat_∞^⋆` to a terminal quasi-category is a morphism: the
point is an object, and every cocone there is a colimit cocone. -/
theorem mk₁_mem_catInftyStar_of_isTerminal {C D : QCat.{u}}
    (hC : chainSimplex (ComposableArrows.mk₀ C) ∈ catInftyStar.obj (op ⦋0⦌))
    (hD : IsTerminal D.obj) (F : C ⟶ D) :
    chainSimplex (ComposableArrows.mk₁ F) ∈ catInftyStar.obj (op ⦋1⦌) := by
  refine (mk₁_mem_catInftyStar_iff F).2 ⟨(mk₀_mem_catInftyStar_iff C).1 hC,
    ⟨isIdempotentComplete_of_isTerminal hD, hasFiniteColimits_of_isTerminal hD⟩,
    fun K _ p c _ ↦ ?_⟩
  have hT := isTerminalCoconeSpace hD (p ≫ F.hom)
  exact ⟨vertexOfIsTerminal hT, yonedaEquiv.symm.injective (hD.hom_ext _ _),
    yonedaEquiv.symm.injective ((isTerminalIhom (isTerminalIhom hD _) _).hom_ext _ _),
    isHomInitial_of_isTerminal hT _⟩

/-! ### Finite chains -/

/-- Example: the finite chain `Δ[n]` is an object of `Cat_∞^⋆`; every diagram there has a
colimit, the supremum of its vertices. -/
theorem stdSimplex_mem_catInftyStar (n : ℕ) :
    chainSimplex (ComposableArrows.mk₀
      (⟨Δ[n], ChainColimit.quasicategory_stdSimplex n⟩ : QCat.{u})) ∈
        catInftyStar.obj (op ⦋0⦌) :=
  (mk₀_mem_catInftyStar_iff _).2
    ⟨fun p ↦ ChainColimit.exists_isColimitCocone p,
      fun _ _ p ↦ ChainColimit.exists_isColimitCocone p⟩

/-- Characterisation: a map of finite chains is a morphism of `Cat_∞^⋆` exactly when it preserves
the least vertex, the colimit of the empty diagram; the other finite colimits are suprema of
non-empty finite sets of vertices, which every map of chains preserves. -/
theorem mk₁_stdSimplex_mem_catInftyStar_iff {n m : ℕ} (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk F :
        (⟨Δ[n], ChainColimit.quasicategory_stdSimplex n⟩ : QCat.{u}) ⟶
          ⟨Δ[m], ChainColimit.quasicategory_stdSimplex m⟩)) ∈ catInftyStar.obj (op ⦋1⦌) ↔
      F.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
  rw [mk₁_mem_catInftyStar_iff, ← mk₀_mem_catInftyStar_iff, ← mk₀_mem_catInftyStar_iff]
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨c, hc⟩ := ChainColimit.exists_isColimitCocone (emptyDiagram.{u} Δ[n])
    exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).1 (h _ _ c hc)
  · refine fun h ↦ ⟨stdSimplex_mem_catInftyStar n, stdSimplex_mem_catInftyStar m,
      fun K _ p c hc ↦ ?_⟩
    rcases isEmpty_or_nonempty (K _⦋0⦌) with hK | hK
    · exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).2 h
    · exact ChainColimit.mapsToColimit_of_nonempty F hc

/-- Example: the inclusion of the least vertex of `Δ[1]` is a morphism of `Cat_∞^⋆`. -/
theorem const_zero_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₁
      (ObjectProperty.homMk (const (stdSimplex.obj₀Equiv.symm 0)) :
        (⟨Δ[0], ChainColimit.quasicategory_stdSimplex 0⟩ : QCat.{u}) ⟶
          ⟨Δ[1], ChainColimit.quasicategory_stdSimplex 1⟩)) ∈ catInftyStar.obj (op ⦋1⦌) :=
  (mk₁_stdSimplex_mem_catInftyStar_iff _).2 (InitialVertex.const_app_zero _ _)

/-- Non-example: the inclusion of the greatest vertex of `Δ[1]` is a functor between objects of
`Cat_∞^⋆` but no morphism of it: it does not preserve the initial object. -/
theorem const_one_not_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₁
      (ObjectProperty.homMk (const (stdSimplex.obj₀Equiv.symm 1)) :
        (⟨Δ[0], ChainColimit.quasicategory_stdSimplex 0⟩ : QCat.{u}) ⟶
          ⟨Δ[1], ChainColimit.quasicategory_stdSimplex 1⟩)) ∉ catInftyStar.obj (op ⦋1⦌) :=
  fun h ↦ by
    have h1 := (mk₁_stdSimplex_mem_catInftyStar_iff _).1 h
    rw [InitialVertex.const_app_zero] at h1
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h1) (by decide)

/-! ### Nerves of `ℕ` and `ℤ` -/

/-- In the nerve of `ℕ` every diagram with finitely many vertices has a colimit, the greatest of
its vertices, or `0` when there is none. -/
theorem exists_isColimitCocone_nerve_nat {K : SSet.{0}} [Finite (K _⦋0⦌)] (q : K ⟶ nerve ℕ) :
    ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c := by
  have hL := isLUB_csSup' (Set.finite_range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k)).bddAbove
  obtain ⟨c, hc⟩ := (NerveLimit.exists_coconeApex_eq_iff q (nerveEquiv.symm (sSup _))).2 fun k ↦ by
    rw [Equiv.apply_symm_apply]
    exact hL.1 ⟨k, rfl⟩
  refine ⟨c, (NerveLimit.isColimitCocone_iff_isLUB q c).2 ?_⟩
  rw [hc, Equiv.apply_symm_apply]
  exact hL

/-- Example: the nerve of `ℕ` is an object of `Cat_∞^⋆`: a finite diagram has a colimit there,
although the diagram `0 ⟶ 1 ⟶ 2 ⟶ ⋯` has none. -/
theorem nerve_nat_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀ (⟨nerve ℕ, inferInstance⟩ : QCat.{0})) ∈
      catInftyStar.obj (op ⦋0⦌) := by
  refine (mk₀_mem_catInftyStar_iff _).2 ⟨fun p ↦ ?_, fun K _ p ↦ exists_isColimitCocone_nerve_nat p⟩
  have : Subsingleton ((nerve (SingleObj (ULift.{0} (ZMod 2))) : SSet.{0}) _⦋0⦌) :=
    ⟨idem_vertex_eq⟩
  exact exists_isColimitCocone_nerve_nat p

/-- The diagram `0 ⟶ 1 ⟶ 2 ⟶ ⋯` in the nerve of `ℕ`, the identity of the nerve, has no colimit:
its vertices have no upper bound. -/
theorem not_exists_isColimitCocone_id_nerve_nat :
    ¬ ∃ c : (coconeSpace (𝟙 (nerve ℕ))) _⦋0⦌, IsColimitCocone c := by
  rintro ⟨c, hc⟩
  have h := (NerveLimit.isColimitCocone_iff_isLUB (𝟙 (nerve ℕ)) c).1 hc
  exact (Nat.lt_succ_self _).not_ge
    (h.1 ⟨nerveEquiv.symm (nerveEquiv (coconeApex c) + 1), nerveEquiv.apply_symm_apply _⟩)

/-- Non-example: the nerve of `ℤ` is a quasi-category but no object of `Cat_∞^⋆`: it has no
initial object, the colimit of the empty diagram. -/
theorem nerve_int_not_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀ (⟨nerve ℤ, inferInstance⟩ : QCat.{0})) ∉
      catInftyStar.obj (op ⦋0⦌) := fun h ↦ by
  obtain ⟨c, hc⟩ := ((mk₀_mem_catInftyStar_iff _).1 h).2 emptySSet.{0} (emptyDiagram _)
  have hb := ChainColimit.le_of_isColimitCocone_of_isInitial Subcomplex.isInitialBot hc
    (nerveEquiv (coconeApex c) - 1)
  omega

/-! ### A functor that keeps the initial object only -/

/-- Non-example: testing whether a set of truth values is the whole type gives a functor between
objects of `Cat_∞^⋆` that preserves the initial object and is no morphism of it: it does not
preserve binary coproducts. -/
theorem nerveMap_eq_univ_not_mem_catInftyStar (h : Monotone fun s : Set Bool ↦ s = Set.univ) :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk (nerveMap h.functor) :
      (⟨nerve (Set Bool), inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve Prop, inferInstance⟩)) ∉
        catInftyStar.obj (op ⦋1⦌) :=
  fun hmem ↦ not_isRightExact_nerveMap_eq_univ h ((mk₁_mem_catInftyStar_iff _).1 hmem).2.2

/-- The source and the target of that functor are objects of `Cat_∞^⋆`. -/
theorem nerve_set_bool_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀ (⟨nerve (Set Bool), inferInstance⟩ : QCat.{0})) ∈
        catInftyStar.obj (op ⦋0⦌) ∧
      chainSimplex (ComposableArrows.mk₀ (⟨nerve Prop, inferInstance⟩ : QCat.{0})) ∈
        catInftyStar.obj (op ⦋0⦌) :=
  ⟨(mk₀_mem_catInftyStar_iff _).2
      ⟨isIdempotentComplete_nerve _, hasFiniteColimits_nerve_of_semilatticeSup _⟩,
    (mk₀_mem_catInftyStar_iff _).2
      ⟨isIdempotentComplete_nerve _, hasFiniteColimits_nerve_of_semilatticeSup _⟩⟩

/-! ### Finite coproducts do not suffice -/

/-- Non-example: the opposite of the category of non-empty finite sets is idempotent complete with
finite coproducts and is no object of `Cat_∞^⋆`: the two points of a pair have no coequalizer. -/
theorem nerve_nonemptyFinSetOp_not_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀
      (⟨nerve FoundationalLemmas.CoproductsOnly.NonemptyFinSetOp, inferInstance⟩ : QCat.{0})) ∉
        catInftyStar.obj (op ⦋0⦌) := fun h ↦
  FoundationalLemmas.CoproductsOnly.not_hasFiniteColimits_nerve_nonempty
    ((mk₀_mem_catInftyStar_iff _).1 h).2

/-- Non-example: whether a finite set is empty gives a functor, from the opposite of finite sets,
that preserves finite coproducts and is no morphism of `Cat_∞^⋆`. -/
theorem nerveMap_isEmptyFunctor_not_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk
      (nerveMap FoundationalLemmas.CoproductsOnly.isEmptyFunctor) :
        (⟨nerve FoundationalLemmas.CoproductsOnly.FinSetOp, inferInstance⟩ : QCat.{0}) ⟶
          ⟨nerve Prop, inferInstance⟩)) ∉ catInftyStar.obj (op ⦋1⦌) := fun h ↦
  FoundationalLemmas.CoproductsOnly.not_isRightExact_isEmptyFunctor
    ((mk₁_mem_catInftyStar_iff _).1 h).2.2

/-- Example, not from an order: the opposite of the category of finite sets is an object. -/
theorem nerve_finSetOp_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀
      (⟨nerve FoundationalLemmas.CoproductsOnly.FinSetOp, inferInstance⟩ : QCat.{0})) ∈
        catInftyStar.obj (op ⦋0⦌) :=
  (mk₀_mem_catInftyStar_iff _).2
    FoundationalLemmas.CoproductsOnly.isIdempotentComplete_and_hasFiniteColimits_nerve

/-! ### A morphism that keeps finite colimits only -/

/-- Example: testing an extended natural number for infinity is a morphism of `Cat_∞^⋆`, although
it does not preserve the supremum of the finite numbers: only finite colimits are to be kept. -/
theorem nerveMap_eq_top_mem_catInftyStar (h : Monotone fun a : ℕ∞ ↦ a = ⊤) :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk (nerveMap h.functor) :
      (⟨nerve ℕ∞, inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve Prop, inferInstance⟩)) ∈
        catInftyStar.obj (op ⦋1⦌) :=
  (mk₁_mem_catInftyStar_iff _).2
    ⟨⟨isIdempotentComplete_nerve _, hasFiniteColimits_nerve_of_semilatticeSup _⟩,
      ⟨isIdempotentComplete_nerve _, hasFiniteColimits_nerve_of_semilatticeSup _⟩,
      (isRightExact_nerveMap_iff_sup_bot h).2
        ⟨eq_false (by simp), fun a b ↦ propext max_eq_top⟩⟩

/-! ### Finite colimits without split idempotents -/

attribute [local instance] FoundationalLemmas.DifferentialModules.kanComplex_sHom in
/-- Non-example: the coherent nerve of the even-dimensional differential modules over two elements
has all finite colimits and is no object of `Cat_∞^⋆`: the projection of a plane onto a line is an
idempotent with no colimit there, as its image would have odd dimension. -/
theorem nerve_evenModule_not_mem_catInftyStar :
    chainSimplex (ComposableArrows.mk₀
      (⟨SimplicialNerve FoundationalLemmas.DifferentialModules.EvenModule, inferInstance⟩ :
        QCat.{1})) ∉ catInftyStar.obj (op ⦋0⦌) := fun h ↦
  FoundationalLemmas.DifferentialModules.not_isIdempotentComplete
    ((mk₀_mem_catInftyStar_iff _).1 h).1

/-! ### Equivalences and ordinary categories -/

/-- Invariance: a quasi-category equivalent to an object is an object, and the equivalence is a
morphism. -/
theorem mk₁_mem_catInftyStar_of_isEquivalence {C D : QCat.{u}} {F : C ⟶ D}
    (hC : chainSimplex (ComposableArrows.mk₀ C) ∈ catInftyStar.obj (op ⦋0⦌))
    (hF : InfinityCat.IsEquivalence F.hom) :
    chainSimplex (ComposableArrows.mk₁ F) ∈ catInftyStar.obj (op ⦋1⦌) :=
  (mk₁_mem_catInftyStar_iff F).2 ⟨(mk₀_mem_catInftyStar_iff C).1 hC,
    (FoundationalLemmas.isIdempotentComplete_and_hasFiniteColimits_iff_of_isEquivalence
      hF).1 ((mk₀_mem_catInftyStar_iff C).1 hC),
    fun _ _ _ c hc ↦ (hF.mapsToColimit_iff c).2 hc⟩

/-- Agreement with categories: the nerve of a category is an object exactly when the category has
finite colimits, since coequalizers split idempotents. -/
theorem nerve_mem_catInftyStar_iff_hasFiniteColimits (D : Type) [SmallCategory D] :
    chainSimplex (ComposableArrows.mk₀ (⟨nerve D, inferInstance⟩ : QCat.{0})) ∈
        catInftyStar.obj (op ⦋0⦌) ↔ Limits.HasFiniteColimits D := by
  rw [mk₀_mem_catInftyStar_iff, isIdempotentComplete_nerve_iff,
    hasFiniteColimits_nerve_iff_hasFiniteColimits.{0, 0}]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have : HasCoequalizers D := inferInstance
  refine ⟨fun X p hp ↦ ⟨coequalizer p (𝟙 X), coequalizer.desc p (by simpa using hp),
    coequalizer.π p (𝟙 X), ?_, coequalizer.π_desc _ _⟩⟩
  ext
  simpa using coequalizer.condition p (𝟙 X)

/-- Agreement with categories: between categories with finite colimits, the nerve of a functor is
a morphism exactly when the functor preserves finite colimits. -/
theorem nerveMap_mem_catInftyStar_iff_preservesFiniteColimits {D D' : Type} [SmallCategory D]
    [SmallCategory D'] [Limits.HasFiniteColimits D] [Limits.HasFiniteColimits D'] (G : D ⥤ D') :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk (nerveMap G) :
      (⟨nerve D, inferInstance⟩ : QCat.{0}) ⟶ ⟨nerve D', inferInstance⟩)) ∈
        catInftyStar.obj (op ⦋1⦌) ↔ Limits.PreservesFiniteColimits G := by
  rw [mk₁_mem_catInftyStar_iff, ← isRightExact_nerveMap_iff_preservesFiniteColimits.{0, 0} G]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨(mk₀_mem_catInftyStar_iff _).1 ((nerve_mem_catInftyStar_iff_hasFiniteColimits D).2 ‹_›),
      (mk₀_mem_catInftyStar_iff _).1 ((nerve_mem_catInftyStar_iff_hasFiniteColimits D').2 ‹_›), h⟩⟩

/-! ### An ∞-category -/

/-- `Cat_∞^⋆` is an ∞-category: every inner horn of its simplices has a filler among them. -/
theorem quasicategory_catInftyStar : Quasicategory (catInftyStar : SSet.{u + 1}) :=
  FoundationalLemmas.quasicategory_catInftyStar

/-! ### The category `SSet.CatStar` -/

/-- Link: a morphism of the category `SSet.CatStar` is an edge of `Cat_∞^⋆`. -/
theorem mk₁_mem_catInftyStar_of_catStar_hom {X Y : SSet.CatStar.{u}} (f : X ⟶ Y) :
    chainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk f.hom.hom :
      (⟨X.obj.obj, X.obj.property.1⟩ : QCat.{u}) ⟶ ⟨Y.obj.obj, Y.obj.property.1⟩)) ∈
        catInftyStar.obj (op ⦋1⦌) :=
  (mk₁_mem_catInftyStar_iff _).2 ⟨X.obj.property.2, Y.obj.property.2, f.property⟩

/-- Link: every functor that is an edge of `Cat_∞^⋆` is a morphism of the category
`SSet.CatStar`. -/
theorem exists_catStar_hom_of_mk₁_mem_catInftyStar {C D : QCat.{u}} {F : C ⟶ D}
    (h : chainSimplex (ComposableArrows.mk₁ F) ∈ catInftyStar.obj (op ⦋1⦌)) :
    ∃ (X Y : SSet.CatStar.{u}) (f : X ⟶ Y) (hX : X.obj.obj = C.obj) (hY : Y.obj.obj = D.obj),
      f.hom.hom = eqToHom hX ≫ F.hom ≫ eqToHom hY.symm := by
  obtain ⟨hC, hD, hF⟩ := (mk₁_mem_catInftyStar_iff F).1 h
  exact ⟨⟨⟨C.obj, C.property, hC⟩⟩, ⟨⟨D.obj, D.property, hD⟩⟩,
    ⟨ObjectProperty.homMk F.hom, hF⟩, rfl, rfl, by simp⟩

end CatInftyStarSanity

end SSet
