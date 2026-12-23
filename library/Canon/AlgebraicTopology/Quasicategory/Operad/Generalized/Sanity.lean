import Canon.AlgebraicTopology.Quasicategory.Operad.Generalized
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Unital.Sanity
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital
import Canon.AlgebraicTopology.SimplicialSet.Cone.Sanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace GeneralizedOperadSanity

/-- The empty simplicial subset has no simplices. -/
theorem bot_elim {X : SSet.{u}} {n : ℕ} (x : ((⊥ : X.Subcomplex) : SSet.{u}) _⦋n⦌) : False := by
  simpa using x.2

/-- A simplicial set with no vertices has no simplices. -/
theorem elim_of_noVertex {X : SSet.{u}} (h : X _⦋0⦌ → False) {n : ℕ} (x : X _⦋n⦌) : False :=
  h (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)

/-- A map out of an inner horn into a simplicial set with no vertices is absurd. -/
theorem horn_elim {X : SSet.{u}} (h : X _⦋0⦌ → False) {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ X) : False :=
  h (f.app _ (horn.const n i 0 (op ⦋0⦌)))

/-- A map out of an inner horn into the empty simplicial subset is absurd. -/
theorem horn_bot_elim {X : SSet.{u}} {n : ℕ} {i : Fin (n + 3)}
    (f : (Λ[n + 2, i] : SSet.{u}) ⟶ ((⊥ : X.Subcomplex) : SSet.{u})) : False :=
  horn_elim bot_elim f

/-- A map from a simplicial set with no vertices is an inner fibration. -/
theorem innerFibrations_of_noVertex {X Y : SSet.{u}} (h : X _⦋0⦌ → False) (p : X ⟶ Y) :
    innerFibrations p := by
  intro _ _ _ hi
  obtain @⟨n, i, _, _⟩ := hi
  exact ⟨fun {f} _ => (horn_elim h f).elim⟩

/-- Every edge of `N(Fin∗)` is coCartesian for the identity. -/
theorem isCocartesianEdge_id (e : finPointedNerve.{u} _⦋1⦌) :
    IsCocartesianEdge (𝟙 finPointedNerve.{u}) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩⟩⟩

/-- Identities are categorical equivalences. -/
theorem isCategoricalEquivalence_id (X : SSet.{u}) : IsCategoricalEquivalence (𝟙 X) := by
  intro A
  rw [show A.hoEHomMap (𝟙 X) = 𝟭 _ by
    simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]]
  infer_instance

/-- The inert map `⟨1⟩ → ⟨0⟩` of `Fin∗`. -/
def toZero : FinPointed.of 1 ⟶ FinPointed.of 0 := FinPointed.ofPartial fun _ => none

/-- The active, non-inert map `⟨0⟩ → ⟨1⟩` of `Fin∗`. -/
def fromZero : FinPointed.of 0 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun j => j.elim0

/-- The empty simplicial set `∅ = ⊥ ⊆ Δ⁰`. -/
abbrev emptyBase : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance : Quasicategory emptyBase.{u} := ⟨fun _ _ σ₀ _ _ => (horn_bot_elim σ₀).elim⟩

/-- The empty family `∅ × N(Fin∗)` has no vertices. -/
theorem emptyFamily_noVertex (x : (emptyBase.{u} ⊗ finPointedNerve.{u}) _⦋0⦌) : False :=
  bot_elim x.1

/-- The constant square at `⟨1⟩` is an inert pullback square: `⟨1⟩° ⊔_{⟨1⟩°} ⟨1⟩° ≅ ⟨1⟩°`, the
legs overlap. Catches a definition that asks the legs to split `⟨m⟩°` (the ∞-operadic squares
with `⟨n''⟩ = ⟨0⟩` only), which has no room for the squares HA 2.3.2.1 adds.
Catalogue: ht-def-generalized-operad. -/
theorem const_isInertPullbackSquare :
    IsInertPullbackSquare (const (X := leftCone (Λ[2, 2] : SSet.{u})) (finStarVertex.{u} 1)) := by
  refine ⟨fun _ k => ⟨some k, rfl, fun _ h => h⟩, ?_⟩
  intro w e _ s i hi
  exact ⟨Or.inl ⟨hi, rfl⟩, fun _ _ => ⟨hi, rfl⟩⟩

/-- `Comm^⊗ = N(Fin∗)` over itself is a generalized ∞-operad (every edge is coCartesian, lifts
and fillers are taken in the base). Catches a definition no terminal object satisfies, e.g. a
lifting clause quantified over all (not only inert) edges with the wrong endpoint.
Catalogue: ht-def-generalized-operad. -/
theorem isGeneralizedInfinityOperad_id : IsGeneralizedInfinityOperad (𝟙 finPointedNerve.{u}) :=
  ⟨fun _ _ _ _ => inferInstance, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩,
    fun _ d hd _ h => ⟨d, h.trans (Category.comp_id _), Category.comp_id _,
      fun e => ⟨hd.1 e, isCocartesianEdge_id _⟩⟩,
    fun _ _ _ _ _ τ _ _ _ hτ => ⟨τ, hτ.trans (Category.comp_id _), Category.comp_id _⟩⟩

/-- The empty simplicial set over `N(Fin∗)` is a generalized ∞-operad but not an ∞-operad (an
∞-operad has an object over `⟨0⟩`; a generalized one need not). Catches the conflation of
generalized ∞-operads with ∞-operads (HA 2.3.2.5 needs `O^⊗_⟨0⟩` contractible).
Catalogue: ht-def-generalized-operad. -/
theorem bot_isGeneralized_not_isInfinityOperad :
    IsGeneralizedInfinityOperad (⊥ : finPointedNerve.{u}.Subcomplex).ι ∧
      ¬ IsInfinityOperad (⊥ : finPointedNerve.{u}.Subcomplex).ι :=
  ⟨⟨innerFibrations_of_noVertex bot_elim _, fun x => (bot_elim x).elim,
      fun c₀ => (horn_bot_elim c₀).elim,
      fun c => (bot_elim (c.app _ (yonedaEquiv
        (leftConePoint.app (Λ[2, 2] : SSet.{u}) : Δ[0] ⟶ leftCone _)))).elim⟩,
    fun h => by
      obtain ⟨x, -⟩ := h.2.2.2 0 Fin.elim0 (fun i => i.elim0)
      exact bot_elim x⟩

/-- The point over `⟨1⟩` is not a generalized ∞-operad: `⟨1⟩ → ⟨0⟩` is inert and has no lift.
Catches a definition that drops the coCartesian lifts of inert edges (clause (1)).
Catalogue: ht-def-generalized-operad. -/
theorem point_not_isGeneralizedInfinityOperad :
    ¬ IsGeneralizedInfinityOperad (const (X := Δ[0]) (finStarVertex.{u} 1)) := by
  intro h
  obtain ⟨e, -, he, -⟩ := h.2.1 (stdSimplex.obj₀Equiv.symm 0) (finStarEdge toZero)
    (fun j => j.elim0) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => (show ℕ from z.down.right)) he
  exact Nat.one_ne_zero this

/-- `⟨1⟩ → ⟨0⟩` is a marked edge of the generalized ∞-operadic pattern. Catches a pattern that
marks only the degenerate edges.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
theorem toZero_mem_markedEdges :
    finStarEdge.{u} toZero ∈ generalizedOperadPattern.{u}.markedEdges :=
  Or.inl fun j => j.elim0

/-- The active edge `⟨0⟩ → ⟨1⟩` is not marked: it is neither inert (`1 ∈ ⟨1⟩°` has no preimage)
nor degenerate (its endpoints differ). Catches a pattern that marks every edge (or the idle maps,
or the active ones) instead of the inert ones.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
theorem fromZero_not_mem_markedEdges :
    finStarEdge.{u} fromZero ∉ generalizedOperadPattern.{u}.markedEdges := by
  rintro (h | ⟨m, hm, f, y, hy⟩)
  · obtain ⟨i, hi, -⟩ := h (show Fin 1 from 0)
    rcases i with _ | j
    · cases hi
    · exact j.elim0
  · obtain rfl : m = 0 := by omega
    have h₀₁ : finPointedNerve.δ 0 (finStarEdge.{u} fromZero) =
        finPointedNerve.δ 1 (finStarEdge.{u} fromZero) := by
      rw [← hy]
      simp only [SimplicialObject.δ, ← FunctorToTypes.map_comp_apply, ← op_comp]
      congr 3
      exact Subsingleton.elim _ _
    have := congrArg (fun z : finPointedNerve.{u} _⦋0⦌ => (show ℕ from z.down.left)) h₀₁
    exact Nat.one_ne_zero this

/-- The pattern has the constant square at `⟨1⟩` among its diagrams. Catches a pattern whose
squares are the ∞-operadic (splitting) ones only.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
theorem generalizedOperadPattern_index_nonempty : Nonempty generalizedOperadPattern.{u}.Index :=
  ⟨⟨_, const_isInertPullbackSquare⟩⟩

/-- The edge `⟨1⟩ → ⟨0⟩`, as a map `Δ¹ ⟶ N(Fin∗)`. -/
abbrev toZeroEdge : (Δ[1] : SSet.{0}) ⟶ finPointedNerve.{0} :=
  yonedaEquiv.symm (finStarEdge toZero)

/-- Every arrow of the diagram `⟨1⟩ → ⟨0⟩` is inert (two identities and `⟨1⟩ → ⟨0⟩`). -/
theorem toZero_map_inert (i j : Fin 2) (φ : i ⟶ j) :
    FinPointed.inert ((ComposableArrows.mk₁ toZero).map φ) := by
  fin_cases i <;> fin_cases j
  · obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    exact fun k => ⟨some k, rfl, fun _ h => h⟩
  · exact fun k => k.elim0
  · exact absurd (leOfHom φ) (by decide)
  · exact fun k => k.elim0

/-- `toZeroEdge` sends every edge of `Δ¹` to an inert edge. -/
theorem toZeroEdge_inert (τ : (Δ[1] : SSet.{0}) _⦋1⦌) :
    FinPointed.inert (toZeroEdge.app _ τ).down.hom := by
  apply toZero_map_inert
  exact homOfLE (stdSimplex.monotone_apply τ (Fin.zero_le 1))

/-- `toZeroEdge` sends the edge `0 → 1` of `Δ¹` to `⟨1⟩ → ⟨0⟩`. -/
theorem toZeroEdge_app (τ : (Δ[1] : SSet.{0}) _⦋1⦌) (h₀ : τ 0 = 0) (h₁ : τ 1 = 1) :
    toZeroEdge.app _ τ = finStarEdge toZero := by
  obtain rfl : τ = SSet.yonedaEquiv (𝟙 _) := SSet.stdSimplex.ext _ _ fun j => by
    fin_cases j
    · exact h₀
    · exact h₁
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- `Λ²₂ → Δ⁰`. -/
abbrev collapseBase : (Λ[2, 2] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- `(Λ²₂)^◁ → Δ⁰^◁ ≅ Δ¹`, the cone point to one vertex and the base `Λ²₂` to the other. -/
def coneCollapse : leftCone (Λ[2, 2] : SSet.{0}) ⟶ Δ[1] :=
  leftConeFunctor.map collapseBase ≫ ConeSanity.leftCone_stdSimplex_zero.some.hom

/-- `coneCollapse` sends an edge from the cone point to a vertex of `Λ²₂` to `0 → 1`. -/
theorem coneCollapse_leg (v : (Λ[2, 2] : SSet.{0}) _⦋0⦌)
    (σ : (leftCone (Λ[2, 2] : SSet.{0})) _⦋1⦌)
    (h₁ : (leftCone (Λ[2, 2] : SSet.{0})).δ 1 σ =
      yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{0})))
    (h₀ : (leftCone (Λ[2, 2] : SSet.{0})).δ 0 σ = (leftConeIncl.app _).app _ v) :
    coneCollapse.app _ σ 0 = 0 ∧ coneCollapse.app _ σ 1 = 1 := by
  let ε := ConeSanity.leftCone_stdSimplex_zero.some
  have kp : leftConePoint.app (Λ[2, 2] : SSet.{0}) ≫ coneCollapse =
      leftConePoint.app Δ[0] ≫ ε.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε.hom) (leftConePoint.naturality collapseBase).symm).trans
        (congrArg (· ≫ ε.hom) (Category.id_comp _)))
  have kb : leftConeIncl.app (Λ[2, 2] : SSet.{0}) ≫ coneCollapse =
      collapseBase ≫ leftConeIncl.app Δ[0] ≫ ε.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ε.hom) (leftConeIncl.naturality collapseBase).symm).trans
        (Category.assoc _ _ _))
  have hne : coneCollapse.app _ ((leftCone (Λ[2, 2] : SSet.{0})).δ 1 σ) ≠
      coneCollapse.app _ ((leftCone (Λ[2, 2] : SSet.{0})).δ 0 σ) := by
    have hp : coneCollapse.app _ (SSet.yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{0}))) =
        ε.hom.app _ (SSet.yonedaEquiv (leftConePoint.app Δ[0])) :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv kp).trans
        (SSet.yonedaEquiv_comp _ _))
    have hb : coneCollapse.app _ ((leftConeIncl.app _).app _ v) =
        ε.hom.app _ ((leftConeIncl.app Δ[0]).app _ (collapseBase.app _ v)) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) v) kb
    intro h
    rw [h₁, h₀] at h
    have inj : Function.Injective fun y : (leftCone Δ[0]) _⦋0⦌ => ε.hom.app _ y :=
      fun y y' h => by simpa using congrArg (ε.inv.app _) h
    exact (ConeSanity.leftConeIncl_mono Δ[0]).2 (collapseBase.app _ v)
      (inj (hp.symm.trans (h.trans hb))).symm
  rw [δ_naturality_apply, δ_naturality_apply] at hne
  have hle : coneCollapse.app _ σ 0 ≤ coneCollapse.app _ σ 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le 1)
  have hne' : coneCollapse.app _ σ 0 ≠ coneCollapse.app _ σ 1 := fun h =>
    hne (stdSimplex.obj₀Equiv.injective h)
  revert hle hne'
  generalize coneCollapse.app _ σ 0 = a
  generalize coneCollapse.app _ σ 1 = b
  revert a b
  decide

/-- The square `(Λ²₂)^◁ → Δ¹ → N(Fin∗)` with cone point `⟨1⟩`, the base `Λ²₂` constant at
`⟨0⟩` and every leg `⟨1⟩ → ⟨0⟩`. -/
def collapsedSquare : leftCone (Λ[2, 2] : SSet.{0}) ⟶ finPointedNerve.{0} :=
  coneCollapse ≫ toZeroEdge

/-- The square with cone point `⟨1⟩`, its base `Λ²₂` constant at `⟨0⟩` and every leg `⟨1⟩ → ⟨0⟩`
has all its edges inert but is not an inert pullback square: `⟨0⟩° ⊔_{⟨0⟩°} ⟨0⟩° = ∅ ≇ ⟨1⟩°`,
the element `1 ∈ ⟨1⟩°` survives neither leg. Catches an `IsInertPullbackSquare` that drops the
pushout-bijection condition (every square of inert edges), which also makes clauses (2) and (3)
of `IsGeneralizedInfinityOperad` range over squares HA 2.3.2.1 does not impose.
Catalogue: ht-def-generalized-operad.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
theorem collapsedSquare_not_isInertPullbackSquare :
    (∀ e : (leftCone (Λ[2, 2] : SSet.{0})) _⦋1⦌,
      FinPointed.inert (collapsedSquare.app _ e).down.hom) ∧
      ¬ IsInertPullbackSquare collapsedSquare := by
  refine ⟨fun e => toZeroEdge_inert _, fun h => ?_⟩
  let w (k : Fin 3) : (Λ[2, 2] : SSet.{0}) _⦋0⦌ := horn.const 0 2 k (op ⦋0⦌)
  have hw (k : Fin 3) : (w k).1 = stdSimplex.obj₀Equiv.symm k :=
    stdSimplex.obj₀Equiv.injective rfl
  let e (k : Fin 3) := (ConeSanity.leftCone_edge_from_point _ (w k)).choose
  have he (k : Fin 3) := (ConeSanity.leftCone_edge_from_point _ (w k)).choose_spec
  have hd (k : Fin 3) : collapsedSquare.app _ (e k) = finStarEdge toZero := by
    obtain ⟨h₀, h₁⟩ := coneCollapse_leg (w k) (e k) (he k).1 (he k).2
    exact toZeroEdge_app _ h₀ h₁
  have H := h.2 w e fun k => ⟨hw k, he k⟩
  have key (x : finPointedNerve.{0} _⦋1⦌) (hx : x = finStarEdge toZero)
      (h0 : 0 < (show ℕ from x.down.left)) :
      (x.down.hom.hom.toFun (some ⟨0, h0⟩)).isSome = false := by
    subst hx
    rfl
  obtain ⟨⟨_, h0⟩ | ⟨_, h0⟩, -⟩ := H 0 ((hd 0).symm ▸ Nat.one_pos)
  · exact Bool.false_ne_true ((key _ (hd 0) _).symm.trans h0)
  · exact Bool.false_ne_true ((key _ (hd 1) _).symm.trans h0)

/-- `Comm^⊗` as a generalized ∞-operad (HA Example 2.3.2.2's terminal object). Its structure map
is the identity, so it is a degenerate inhabitant (see the inhabitant block at the end). -/
def comm : GeneralizedInfinityOperad.{u} := ⟨finPointedNerve, 𝟙 _, isGeneralizedInfinityOperad_id⟩

/-- The empty family `∅ × N(Fin∗) → N(Fin∗)` is a generalized ∞-operad (no objects). Catches a
definition requiring an object over `⟨0⟩`.
Catalogue: ht-def-generalized-operad. -/
theorem snd_isGeneralizedInfinityOperad :
    IsGeneralizedInfinityOperad (snd emptyBase.{u} finPointedNerve.{u}) :=
  ⟨innerFibrations_of_noVertex emptyFamily_noVertex _, fun x => (emptyFamily_noVertex x).elim,
    fun c₀ => (horn_elim emptyFamily_noVertex c₀).elim,
    fun c => (emptyFamily_noVertex (c.app _ (yonedaEquiv
      (leftConePoint.app (Λ[2, 2] : SSet.{u}) : Δ[0] ⟶ leftCone _)))).elim⟩

/-- The empty generalized ∞-operad (a degenerate inhabitant). -/
def empty : GeneralizedInfinityOperad.{u} := ⟨_, _, snd_isGeneralizedInfinityOperad⟩

/-- `(Comm^⊗)^♮` marks exactly the edges over inert maps of `Fin∗`. Catches a marking by only
part of the inert edges (inert loops, or only the degenerate edges) or by more than them.
Catalogue: ht-def-inert-morphisms-maps-of-generalized-operads-and-alg-o-o0. -/
theorem comm_toPreoperad_marked :
    comm.{u}.toPreoperad.marked = {e | FinPointed.inert e.down.hom} := by
  ext e
  refine ⟨?_, fun h => Or.inl ⟨h, isCocartesianEdge_id e⟩⟩
  rintro (h | h)
  · exact h.1
  · exact comm.toPreoperad.marked_inert e (Or.inr h)

/-- The structure map of a generalized ∞-operad is a map of generalized ∞-operads to `Comm^⊗`.
Catches an `O^{⊗,♮}` over a base other than `N(Fin∗)` by the structure map.
Catalogue: ht-def-inert-morphisms-maps-of-generalized-operads-and-alg-o-o0. -/
theorem proj_isOperadMap (O : GeneralizedInfinityOperad.{u}) :
    IsOperadMap O.proj comm.proj O.proj :=
  ⟨Category.comp_id _, fun _ he => ⟨he.1, isCocartesianEdge_id _⟩⟩

/-- The `n`-simplices of `Opgn∞` are the simplicial functors from the simplicial thickening of
`[n]` to the simplicial category of generalized ∞-operads. Catches `Op∞` (∞-operads only) in
place of `Opgn∞`.
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
theorem infinityCategory_simplices (n : ℕ) :
    GeneralizedInfinityOperad.infinityCategory.{u} _⦋n⦌ = EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift (Fin (n + 1))))
      (ForgetEnrichment SSet.{u} GeneralizedInfinityOperad.{u}) := rfl

/-- The morphisms `O → O'` of `POp∞°` are the maps `O^{⊗,♮} ⊗ Δ⁰ → O'^{⊗,♮}` of marked simplicial
sets over `N(Fin∗)`. Catches a mapping space not built from `O^{⊗,♮}`.
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
theorem hom_equiv_vertex (O O' : ForgetEnrichment SSet.{u} GeneralizedInfinityOperad.{u}) :
    Nonempty ((O ⟶ O') ≃ ((ForgetEnrichment.to SSet.{u} O).toPreoperad.tensor.obj Δ[0] ⟶
      (ForgetEnrichment.to SSet.{u} O').toPreoperad)) :=
  ⟨SimplicialCategory.homEquiv' O O'⟩

/-- Between ∞-operads that are generalized ∞-operads (HA 2.3.2.5), the mapping spaces of `Opgn∞`
are those of `Op∞`: both are `Map_{POp∞}(O^{⊗,♮}, O'^{⊗,♮})` for the same marking by inert
edges, so `Op∞ ⊆ Opgn∞` is full. Catches an `O^{⊗,♮}` for `Opgn∞` marked otherwise than `Op∞`'s
(all edges, or only the degenerate ones).
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
theorem hom_eq_of_isInfinityOperad (O O' : InfinityOperad.{u})
    (h : IsGeneralizedInfinityOperad O.proj) (h' : IsGeneralizedInfinityOperad O'.proj) :
    (EnrichedCategory.Hom (V := SSet.{u}) (⟨_, _, h⟩ : GeneralizedInfinityOperad.{u})
      ⟨_, _, h'⟩) = EnrichedCategory.Hom (V := SSet.{u}) O O' := rfl

/-- `Map(Comm^⊗, ∅)` has no vertices: a map `Comm^{⊗,♮} ⊗ Δ⁰ → ∅^{⊗,♮}` over `N(Fin∗)` would send
`(⟨0⟩, ∗)` to an object of the empty family. Catches a mapping space not made of maps into the
target (a point, or maps of the underlying preoperads forgetting `O'^⊗`).
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
theorem isEmpty_hom_comm_empty :
    IsEmpty ((EnrichedCategory.Hom (V := SSet.{u}) comm.{u} empty.{u}) _⦋0⦌) :=
  ⟨fun f => emptyFamily_noVertex (f.hom.hom.app _
    (show (finPointedNerve.{u} ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ from
      (finStarVertex 0, yonedaEquiv (𝟙 _))))⟩

/-- For `C = ∅` the empty family `∅ × N(Fin∗) → ∅ × N(Fin∗)` is a unital `C`-family. Catches
a definition with a condition not vacuous on an empty `C` (e.g. a fibre asked to be nonempty).
Catalogue: ht-def-unital-c-family-of-operads. -/
theorem empty_isUnitalOperadFamily :
    IsUnitalOperadFamily (𝟙 (emptyBase.{u} ⊗ finPointedNerve.{u})) :=
  ⟨⟨inferInstance, fun _ _ _ _ => inferInstance, fun x => (bot_elim x.1).elim,
      fun _ x => (bot_elim x.1).elim, fun c => (bot_elim c).elim⟩, fun x => (bot_elim x.1).elim⟩

/-- For `C = ∅` the empty family is a `C`-family of ∞-operads.
Catalogue: ht-def-c-family-of-operads. -/
theorem empty_isCFamilyOfOperads : IsCFamilyOfOperads (𝟙 (emptyBase.{u} ⊗ finPointedNerve.{u})) :=
  empty_isUnitalOperadFamily.1

/-- The empty simplicial set over `Δ⁰ × N(Fin∗)` is not a `Δ⁰`-family: its fibre over the point
is empty, not an ∞-operad. Catches fibres asked to be generalized ∞-operads only.
Catalogue: ht-def-c-family-of-operads. -/
theorem bot_not_isOperadFamily :
    ¬ IsCFamilyOfOperads (⊥ : ((Δ[0] : SSet.{u}) ⊗ finPointedNerve.{u}).Subcomplex).ι := by
  intro h
  obtain ⟨x, -⟩ := (h.2.2.2.2 (stdSimplex.obj₀Equiv.symm 0)).2.2.2 0 Fin.elim0 (fun i => i.elim0)
  exact bot_elim ((pullback.fst ((⊥ : ((Δ[0] : SSet.{u}) ⊗ finPointedNerve.{u}).Subcomplex).ι ≫
    fst _ _) (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0))).app _ x)

/-- Nor is it a unital `Δ⁰`-family, although every object over `⟨0⟩` is vacuously initial.
Catches a unital family that is not asked to be a `C`-family.
Catalogue: ht-def-unital-c-family-of-operads. -/
theorem bot_not_isUnitalOperadFamily :
    ¬ IsUnitalOperadFamily (⊥ : ((Δ[0] : SSet.{u}) ⊗ finPointedNerve.{u}).Subcomplex).ι :=
  fun h => bot_not_isOperadFamily h.1

/-- The vertex `i` of `∂Δ[1]`. -/
def bdVertex (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    simp only [boundary_obj_eq_univ 0 1, Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply,
      Set.mem_univ]⟩

/-- The face `boundary.ι i : Δ[0] ⟶ ∂Δ[1]` is the vertex `1 - i`. -/
theorem yonedaEquiv_boundary_ι (i : Fin 2) :
    yonedaEquiv (boundary.ι.{u} (n := 0) i) = bdVertex i.rev := by
  apply Subtype.ext
  ext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Maps out of `∂Δ[1]` agreeing on both vertices are equal. -/
theorem bdVertex_hom_ext {X : SSet.{u}} {f g : (∂Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ i, f.app _ (bdVertex i) = g.app _ (bdVertex i)) : f = g := by
  refine boundary.hom_ext (fun i => yonedaEquiv.injective ?_)
  rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_boundary_ι]
  exact h _

/-- A simplex of `∂Δ[1]` is constant. -/
theorem boundaryOne_const {m : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋m⦌) (i j : Fin (m + 1)) :
    stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 j := by
  by_contra hne
  apply s.2
  intro k
  by_cases hk : stdSimplex.asOrderHom s.1 i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, by omega⟩

/-- The map `∂Δ[1] ⟶ X` with vertex `0 ↦ x` and vertex `1 ↦ y`. -/
def boundaryOneDesc {X : SSet.{u}} (x y : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X where
  app m := ↾fun s => X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom s.1 0 = 0 then x else y)
  naturality m m' f := by
    induction m using Opposite.rec with | _ m => ?_
    induction m' using Opposite.rec with | _ m' => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    induction m' using SimplexCategory.rec with | _ m' => ?_
    ext s
    have h : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map f s).1 0 =
        stdSimplex.asOrderHom s.1 0 :=
      boundaryOne_const s (f.unop.toOrderHom 0) 0
    change X.map (SimplexCategory.const ⦋m'⦌ ⦋0⦌ 0).op
        (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map f s).1 0 = 0 then x else y) =
      X.map f (X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
        (if stdSimplex.asOrderHom s.1 0 = 0 then x else y))
    rw [h, show (SimplexCategory.const ⦋m'⦌ ⦋0⦌ 0).op = (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op ≫ f
      from Quiver.Hom.unop_inj (SimplexCategory.eq_const_to_zero _), Functor.map_comp_apply]

/-- `boundaryOneDesc x y` sends the vertex `0` to `x`. -/
theorem boundaryOneDesc_zero {X : SSet.{u}} (x y : X _⦋0⦌) :
    (boundaryOneDesc x y).app _ (bdVertex 0) = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) 0 = 0 then x else y) = x
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  exact if_pos rfl

/-- `boundaryOneDesc x y` sends the vertex `1` to `y`. -/
theorem boundaryOneDesc_one {X : SSet.{u}} (x y : X _⦋0⦌) :
    (boundaryOneDesc x y).app _ (bdVertex 1) = y := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = 0 then x else y) = y
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  exact if_neg (show (1 : Fin 2) ≠ 0 by decide)

/-- The edge `e`, as a map `Δ[1] ⟶ X`, sends the vertex `0` to its source. -/
theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (e : X _⦋1⦌) :
    (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 0) = X.δ 1 e := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = X.map (SimplexCategory.δ 1).op e
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]

/-- The edge `e`, as a map `Δ[1] ⟶ X`, sends the vertex `1` to its target. -/
theorem yonedaEquiv_symm_app_one {X : SSet.{u}} (e : X _⦋1⦌) :
    (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) = X.δ 0 e := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = X.map (SimplexCategory.δ 0).op e
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]

/-- In a unital family, an object `x` over `⟨0⟩` has an edge to every object `y` that its image
has an edge to in `C × N(Fin∗)`, lying over that edge (the `m = 0` case of `p`-initiality).
Catches `p`-final in place of `p`-initial (edges into `x`), and dropping the initiality clause.
Catalogue: ht-def-unital-c-family-of-operads. -/
theorem IsUnitalOperadFamily.exists_edge {O C : SSet.{u}} {p : O ⟶ C ⊗ finPointedNerve.{u}}
    (h : IsUnitalOperadFamily p) (x y : O _⦋0⦌)
    (hx : (p ≫ snd _ _).app _ x = finStarVertex 0) (g : (C ⊗ finPointedNerve.{u}) _⦋1⦌)
    (h₁ : (C ⊗ finPointedNerve.{u}).δ 1 g = p.app _ x)
    (h₀ : (C ⊗ finPointedNerve.{u}).δ 0 g = p.app _ y) :
    ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ O.δ 0 e = y ∧ p.app _ e = g := by
  obtain ⟨ω, hω, hωp⟩ := h.2 x hx 0 (boundaryOneDesc x y) (yonedaEquiv.symm g)
    (fun v hv => by
      obtain rfl : v = bdVertex 0 := Subtype.ext hv
      exact boundaryOneDesc_zero x y)
    (bdVertex_hom_ext fun i => by
      fin_cases i
      · exact (yonedaEquiv_symm_app_zero g).trans
          (h₁.trans (congrArg (p.app _) (boundaryOneDesc_zero x y).symm))
      · exact (yonedaEquiv_symm_app_one g).trans
          (h₀.trans (congrArg (p.app _) (boundaryOneDesc_one x y).symm)))
  refine ⟨yonedaEquiv ω, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 0)) hω).trans (boundaryOneDesc_zero x y)
  · rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 1)) hω).trans (boundaryOneDesc_one x y)
  · rw [← yonedaEquiv_comp, hωp, Equiv.apply_symm_apply]

/-- The point over `⟨1⟩` is not a unital generalized ∞-operad. Catches a definition that does
not ask `p` to be a generalized ∞-operad.
Catalogue: ht-def-unital-generalized-operad. -/
theorem point_not_isUnitalGeneralized :
    ¬ IsUnitalGeneralizedInfinityOperad (const (X := Δ[0]) (finStarVertex.{u} 1)) :=
  fun h => point_not_isGeneralizedInfinityOperad h.1

/-- The empty generalized ∞-operad is unital (its family is the empty one over `C = ∅`). Catches
the conflation with unital ∞-operads (HA 2.3.1.1), which have an object over `⟨0⟩`.
Catalogue: ht-def-unital-generalized-operad. -/
theorem snd_isUnitalGeneralized :
    IsUnitalGeneralizedInfinityOperad (snd emptyBase.{u} finPointedNerve.{u}) :=
  ⟨snd_isGeneralizedInfinityOperad, emptyBase, _, 𝟙 _, 𝟙 _, by simp only [Category.id_comp],
    isCategoricalEquivalence_id _, empty_isUnitalOperadFamily⟩

/-- An assembly map is a map of generalized ∞-operads (it preserves inert edges). Catches an
assembly asked only to lie over `N(Fin∗)`.
Catalogue: ht-def-assembly-of-a-generalized-operad. -/
theorem isAssembly_isOperadMap {O : GeneralizedInfinityOperad.{u}} {O' : InfinityOperad.{u}}
    {γ : O.toSSet ⟶ O'.toSSet} (h : GeneralizedInfinityOperad.IsAssembly γ) :
    IsOperadMap O.proj O'.proj γ :=
  h.fst

/-- An assembly functor gives, for every generalized ∞-operad, a map of generalized ∞-operads
`O^⊗ → Assem(O^⊗)`. Catches a carrier recording only the assembled ∞-operads, not the unit.
Catalogue: ht-con-the-assembly-functor-assem-opgn-op. -/
theorem assembly_isOperadMap (F : GeneralizedInfinityOperad.AssemblyFunctor.{u})
    (O : GeneralizedInfinityOperad.{u}) : IsOperadMap O.proj (F O).target.proj (F O).map :=
  isAssembly_isOperadMap (F O).isAssembly

/-- Restriction along the identity is the identity. -/
theorem precomp_id {A S C : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S) :
    relativeFunctorSpace.precomp (𝟙 A) (Category.id_comp f) q = 𝟙 _ := by
  apply pullback.hom_ext <;> simp only [relativeFunctorSpace.precomp, pre_id,
    NatTrans.id_app, pullback.map_id, Category.id_comp]

/-- `𝟙 : Comm^⊗ → Comm^⊗` exhibits the ∞-operad `Comm^⊗` as the assembly of the generalized
∞-operad `Comm^⊗` (HA Remark 2.3.3.3: an ∞-operad is its own assembly). Catches an `IsAssembly`
whose comparison is not restriction along `γ`, or that asks it of test objects other than the
∞-operads.
Catalogue: ht-def-assembly-of-a-generalized-operad. -/
theorem isAssembly_comm_id :
    GeneralizedInfinityOperad.IsAssembly (O := comm.{u})
      (O' := TensorProductSanity.commOperad.{u}) (𝟙 finPointedNerve.{u}) := by
  refine ⟨⟨Category.id_comp _, fun e he => he⟩, fun O'' => ⟨𝟙 _, ?_,
    isCategoricalEquivalence_id _⟩⟩
  exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (precomp_id TensorProductSanity.commOperad.{u}.proj O''.proj).symm))

/-- Maps out of a simplicial set without vertices are equal. -/
theorem hom_ext_of_noVertex {X Y : SSet.{u}} (h : X _⦋0⦌ → False) (f g : X ⟶ Y) : f = g := by
  ext m x
  exact (h (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim

/-- Vertices of `Fun(A, S)`, for `A` without vertices, are equal. -/
theorem ihom_hom_ext {A S : SSet.{u}} (h : A _⦋0⦌ → False) (f g : Δ[0] ⟶ (ihom A).obj S) :
    f = g :=
  uncurry_injective (hom_ext_of_noVertex (X := A ⊗ Δ[0]) (fun x => h x.1) _ _)

/-- The map from a simplicial set without vertices. -/
def homOfNoVertex {X Y : SSet.{u}} (h : X _⦋0⦌ → False) : X ⟶ Y where
  app m := ↾fun x => (h (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim
  naturality m _ _ := by
    ext x
    exact (h (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim

/-- A vertex lies in `largestWith _ 0 R` if it satisfies `R`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} (x : X _⦋0⦌) (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem toHom_comp {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A categorical equivalence into a simplicial set with a vertex has a vertex in its
source (essential surjectivity at `A = Δ⁰`). -/
theorem nonempty_of_isCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) (y : Y _⦋0⦌) : Nonempty (X _⦋0⦌) := by
  have := hf Δ[0]
  let w := (hoEHomMap Δ[0] f).objPreimage
    ((hoFunctor.obj.equiv _).symm (Y.toEHomStdSimplexZero.app _ y))
  let v := Functor.functorHomEquiv (F := Δ[0]) (G := X) Δ[0]
    (yonedaEquiv.symm (hoFunctor.obj.equiv _ w))
  exact ⟨v.app (op ⦋0⦌) (yonedaEquiv (𝟙 _)) (yonedaEquiv (𝟙 _))⟩

/-- The active edge `⟨0⟩ → ⟨1⟩` is not inert. -/
theorem fromZero_not_inert : ¬ FinPointed.inert (finStarEdge.{u} fromZero).down.hom := by
  intro h
  obtain ⟨i, hi, -⟩ := h (show Fin 1 from 0)
  rcases i with _ | j
  · cases hi
  · exact j.elim0

/-- `Alg_∅(Triv)` has a vertex, the map out of the empty family. -/
def emptyTrivAlgebra : (operadAlgebras (snd emptyBase.{u} finPointedNerve.{u})
    OperadUnitalSanity.trivOperad.{u}.proj : SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ homOfNoVertex emptyFamily_noVertex))
      (𝟙 Δ[0]) (ihom_hom_ext emptyFamily_noVertex _ _)),
    mem_largestWith_zero _ fun e _ => (elim_of_noVertex emptyFamily_noVertex e).elim⟩

/-- `Alg_Comm(Triv)` has no vertex: a section of `Triv^⊗ ⊆ N(Fin∗)` would carry the
active edge `⟨0⟩ → ⟨1⟩` into `Triv^⊗`. -/
theorem isEmpty_commTrivAlgebras : IsEmpty ((operadAlgebras (𝟙 finPointedNerve.{u})
    OperadUnitalSanity.trivOperad.{u}.proj : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun v => fromZero_not_inert.{u} ?_⟩
  have hmem := ((relativeFunctorSpace.toHom v.1).app _ (finStarEdge.{u} fromZero)).2
  have heq : ((relativeFunctorSpace.toHom v.1).app _ (finStarEdge.{u} fromZero)).1 =
      finStarEdge.{u} fromZero :=
    congrArg (fun φ => φ.app _ (finStarEdge.{u} fromZero)) (toHom_comp v.1)
  rw [heq, OperadUnitalSanity.mem_trivSub_one] at hmem
  exact hmem

/-- `∅ → Comm^⊗` does not assemble the empty generalized ∞-operad to `Comm^⊗`: against
`O'' = Triv^⊗`, `Alg_Comm(Triv)` is empty while `Alg_∅(Triv)` is a point, so composition with
`γ` is no equivalence. Catches an `IsAssembly` that asks only for a map of generalized ∞-operads
(dropping the equivalence of algebra categories).
Catalogue: ht-def-assembly-of-a-generalized-operad. -/
theorem not_isAssembly_snd_empty :
    ¬ GeneralizedInfinityOperad.IsAssembly (O := empty.{u})
      (O' := TensorProductSanity.commOperad.{u}) (snd emptyBase.{u} finPointedNerve.{u}) := by
  rintro ⟨_, h⟩
  obtain ⟨θ, -, hθ⟩ := h OperadUnitalSanity.trivOperad
  obtain ⟨v⟩ := nonempty_of_isCategoricalEquivalence θ hθ emptyTrivAlgebra
  exact isEmpty_commTrivAlgebras.false v

/-- The empty simplicial set is not a reduced ∞-operad; the proof uses the contractibility
clause (its underlying ∞-category is empty, and `∅ → Δ⁰`, a monomorphism, has no section). As `∅`
is already not an ∞-operad (`bot_isGeneralized_not_isInfinityOperad`) and is vacuously unital,
this catches a definition that keeps only unitality (dropping both the ∞-operad and the
contractibility conjuncts), not one dropping contractibility alone; `nonempty_color` does that.
Catalogue: ht-def-reduced-operad-2. -/
theorem bot_not_isReducedInfinityOperad :
    ¬ IsReducedInfinityOperad (⊥ : finPointedNerve.{u}.Subcomplex).ι := by
  intro h
  let A := underlyingCategory (⊥ : finPointedNerve.{u}.Subcomplex).ι
  have hA (x : A _⦋0⦌) : False := bot_elim ((pullback.fst (⊥ : finPointedNerve.{u}.Subcomplex).ι
    (const (X := Δ[0]) (finStarVertex 1))).app _ x)
  have hm : MorphismProperty.monomorphisms SSet.{u} (toUnit A) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n => ?_
    rw [mono_iff_injective]
    intro a _ _
    exact (elim_of_noVertex hA a).elim
  have := h.2.2 (toUnit A) hm
  have sq : CommSq (𝟙 A) (toUnit A) (toUnit A) (𝟙 _) :=
    ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  exact hA (sq.lift.app (op ⦋0⦌) PUnit.unit)

/-- A reduced ∞-operad is unital in the sense of HA 2.3.1.1. Catches a definition dropping
unitality.
Catalogue: ht-def-reduced-operad-2. -/
theorem IsReducedInfinityOperad.isUnital {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsReducedInfinityOperad p) : IsUnitalInfinityOperad p :=
  h.2.1

/-- A reduced ∞-operad has a colour: `O^⊗_⟨1⟩ → Δ⁰` is a trivial fibration, so it lifts against
`∅ ⊆ Δ⁰`. Catches a definition dropping contractibility or weakening it to ⸢Kan complex⸣ (the
empty family's `O^⊗_⟨1⟩` is Kan).
Catalogue: ht-def-reduced-operad-2. -/
theorem IsReducedInfinityOperad.nonempty_color {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsReducedInfinityOperad p) : Nonempty ((underlyingCategory p) _⦋0⦌) := by
  let A := underlyingCategory p
  let i := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  have := h.2.2 i (MorphismProperty.monomorphisms.infer_property i)
  let f₀ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ A := homOfNoVertex bot_elim
  have sq : CommSq f₀ i (toUnit A) (toUnit _) := ⟨toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- The underlying ∞-category of `Comm^⊗` is trivially fibred over `Δ⁰` (it is `Δ⁰`). -/
theorem trivialFibrations_toUnit_underlyingCategory_id :
    trivialFibrations (toUnit (underlyingCategory (𝟙 finPointedNerve.{u}))) := by
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have : IsIso (toUnit (underlyingCategory (𝟙 finPointedNerve.{u}))) := by
    rw [show toUnit (underlyingCategory (𝟙 finPointedNerve.{u})) =
      pullback.snd (𝟙 finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 1)) ≫ toUnit _
      from toUnit_unique _ _]
    infer_instance
  exact MorphismProperty.rlp_of_isIso _ _

/-- `Comm^⊗` (the identity of `N(Fin∗)`) is a reduced ∞-operad. It is unital (the
Unital witness module: `⟨0⟩` is initial in `Fin∗`) and its underlying ∞-category is `Δ⁰`.
Catches a definition the terminal ∞-operad fails, e.g. one asking `O^⊗_⟨1⟩` to be empty (the
`⊥ ⊆ Δ⁰` lifting read backwards) or replacing unitality by the absence of nullary operations.
Catalogue: ht-def-reduced-operad-2. -/
theorem comm_isReducedInfinityOperad :
    IsReducedInfinityOperad
      HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital.commOperad.{u}.proj :=
  ⟨HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital.commOperad.isInfinityOperad,
    HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital.isUnitalInfinityOperad_commOperad,
    trivialFibrations_toUnit_underlyingCategory_id⟩

/-- The colourless ∞-operad `{⟨0⟩}` is unital but not reduced: its underlying ∞-category is
empty, not contractible (the two-colour ∞-operad is not in the
library). Catches a definition dropping the contractibility clause, the only clause this
unital ∞-operad fails.
Catalogue: ht-def-reduced-operad-2. -/
theorem zeroOperad_isUnital_not_isReduced :
    IsUnitalInfinityOperad OperadUnitalSanity.zeroOperad.{u}.proj ∧
      ¬ IsReducedInfinityOperad OperadUnitalSanity.zeroOperad.{u}.proj := by
  refine ⟨OperadUnitalSanity.isUnitalInfinityOperad_zeroSub, fun h => ?_⟩
  obtain ⟨c⟩ := IsReducedInfinityOperad.nonempty_color h
  have hc := ConcreteCategory.congr_hom (congr_app (pullback.condition
    (f := OperadUnitalSanity.zeroSub.{u}.ι) (g := const (X := Δ[0]) (finStarVertex 1)))
    (op ⦋0⦌)) c
  exact Nat.one_ne_zero ((OperadUnitalSanity.obj_zero_eq hc).symm.trans
    ((pullback.fst OperadUnitalSanity.zeroSub.{u}.ι _ |>.app _ c).2 0))

/-- The point over `⟨1⟩` is not a reduced ∞-operad family. Catches a definition that does not
ask `p` to be a generalized ∞-operad.
Catalogue: ht-def-reduced-operad-family-generalized-operad. -/
theorem point_not_isReducedOperadFamily :
    ¬ IsReducedOperadFamily (const (X := Δ[0]) (finStarVertex.{u} 1)) :=
  fun h => point_not_isGeneralizedInfinityOperad h.1

/-- The empty generalized ∞-operad is reduced (its `O^⊗_⟨0⟩` is empty, hence Kan, and it has no
fibres). Catches the conflation with reduced ∞-operads (HA 2.3.4.1).
Catalogue: ht-def-reduced-operad-family-generalized-operad. -/
theorem snd_isReducedOperadFamily :
    IsReducedOperadFamily (snd emptyBase.{u} finPointedNerve.{u}) := by
  refine ⟨snd_isGeneralizedInfinityOperad, ?_, emptyBase, _, 𝟙 _, 𝟙 _,
    by simp only [Category.id_comp],
    isCategoricalEquivalence_id _, empty_isCFamilyOfOperads, fun c => (bot_elim c).elim⟩
  rw [KanComplex.iff]
  intro n i f _
  exact (elim_of_noVertex (fun x => emptyFamily_noVertex ((pullback.fst
    (snd emptyBase.{u} finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 0))).app _ x))
    (yonedaEquiv (f (i.succAbove 0) (Fin.succAbove_ne i 0)))).elim

/-- In a reduced ∞-operad family, `O^⊗_⟨0⟩` is a Kan complex. Catches a definition dropping the
Kan condition on `O^⊗_⟨0⟩`.
Catalogue: ht-def-reduced-operad-family-generalized-operad. -/
theorem isReducedOperadFamily_kan {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (h : IsReducedOperadFamily p) : KanComplex (fiber p (finStarVertex 0)) :=
  h.2.1

end GeneralizedOperadSanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AugmentedSimplexCategory MonoidalCategory.ExternalProduct

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Generalized

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (HA Example 2.1.1.18). -/
def commOperad : InfinityOperad.{u} where
  toSSet := finPointedNerve.{u}
  proj := 𝟙 _
  isInfinityOperad := by
    refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩,
      ?_, ?_⟩
    · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
      exact ⟨τ₀, by simpa using h₀, by simp, fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
    · intro n c hc
      exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
        ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
          Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- Restriction along the identity is the identity. -/
theorem precomp_id {A S C : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S) :
    relativeFunctorSpace.precomp (𝟙 A) (Category.id_comp f) q = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [relativeFunctorSpace.precomp]

/-- The identity of `Comm^⊗` exhibits `Comm^⊗` as the assembly of the generalized ∞-operad
`Comm^⊗` (HA Definition 2.3.3.1; see also HA Remark 2.3.3.3 for a characterisation of
assemblies). -/
def commAssembly : GeneralizedInfinityOperad.Assembly GeneralizedOperadSanity.comm.{u} where
  target := commOperad
  map := 𝟙 finPointedNerve.{u}
  isAssembly := by
    refine ⟨⟨Category.id_comp _, fun e he => he⟩, fun O'' => ⟨𝟙 _, ?_,
      GeneralizedOperadSanity.isCategoricalEquivalence_id _⟩⟩
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (precomp_id commOperad.{u}.proj O''.proj).symm))

/-- `K(Bool) = N(Disc Bool)`, the nerve of the discrete category on two objects. -/
abbrev boolNerve : SSet.{0} := nerve (Discrete Bool)

/-- The vertex `b` of `N(Disc Bool)`. -/
def boolVertex (b : Bool) : boolNerve _⦋0⦌ := ComposableArrows.mk₀ ⟨b⟩

/-- A simplex of `N(Disc Bool)` is constant. -/
theorem obj_eq {n : ℕ} (s : ComposableArrows (Discrete Bool) n) (i : Fin (n + 1)) :
    s.obj i = s.obj 0 :=
  Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i)))).symm

/-- A simplex of `N(Disc Bool)` is determined by its vertex `0`. -/
theorem composableArrows_ext {n : ℕ} {s t : ComposableArrows (Discrete Bool) n}
    (h : s.obj 0 = t.obj 0) : s = t :=
  ComposableArrows.ext (fun i => (obj_eq s i).trans (h.trans (obj_eq t i).symm))
    (fun _ _ => Subsingleton.elim _ _)

/-- Simplicial operators do not change the value of a simplex of `N(Disc Bool)`. -/
theorem map_obj_zero {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (s : boolNerve _⦋n⦌) :
    (boolNerve.map g.op s).obj 0 = s.obj 0 :=
  obj_eq s _

/-- Maps into `N(Disc Bool)` agreeing on vertices are equal. -/
theorem hom_ext_of_vertices {X : SSet.{0}} {f g : X ⟶ boolNerve}
    (h : ∀ x : X _⦋0⦌, (f.app _ x).obj 0 = (g.app _ x).obj 0) : f = g := by
  ext ⟨n⟩ s : 4
  induction n using SimplexCategory.rec with | _ n => ?_
  apply composableArrows_ext
  have hf := congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0)
    (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s)
  have hg := congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0)
    (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s)
  simp only at hf hg
  rw [map_obj_zero] at hf hg
  exact hf.symm.trans ((h _).trans hg)

/-- A map into `N(Disc Bool)` takes equal values at the two ends of an edge. -/
theorem edge_obj {X : SSet.{0}} (f : X ⟶ boolNerve) (e : X _⦋1⦌) :
    (f.app _ (X.δ 1 e)).obj 0 = (f.app _ (X.δ 0 e)).obj 0 := by
  have h1 := congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) (NatTrans.naturality_apply f
    (SimplexCategory.δ (1 : Fin 2)).op e)
  have h0 := congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) (NatTrans.naturality_apply f
    (SimplexCategory.δ (0 : Fin 2)).op e)
  simp only [SimplicialObject.δ] at h1 h0 ⊢
  rw [h1, h0, map_obj_zero, map_obj_zero]

/-- The source of the edge `a → b` of a horn. -/
theorem δ_one_edge {n : ℕ} (i a b : Fin (n + 3)) (hab : a ≤ b) (H) :
    (Λ[n + 2, i] : SSet.{0}).δ 1 (horn.edge (n + 2) i a b hab H) =
      horn.const n i a (op ⦋0⦌) := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The target of the edge `a → b` of a horn. -/
theorem δ_zero_edge {n : ℕ} (i a b : Fin (n + 3)) (hab : a ≤ b) (H) :
    (Λ[n + 2, i] : SSet.{0}).δ 0 (horn.edge (n + 2) i a b hab H) =
      horn.const n i b (op ⦋0⦌) := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- A map `Λ[n + 2, i] ⟶ N(Disc Bool)` takes the value of vertex `i` at every vertex `k`
(the edge `{i, k}` lies in the horn). -/
theorem horn_vertex {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ boolNerve)
    (k : Fin (n + 3)) :
    (f.app _ (horn.const n i k (op ⦋0⦌))).obj 0 =
      (f.app _ (horn.const n i i (op ⦋0⦌))).obj 0 := by
  rcases le_total k i with h | h
  · have := edge_obj f (horn.edge (n + 2) i k i h (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega)))
    rwa [δ_one_edge, δ_zero_edge] at this
  · have := edge_obj f (horn.edge (n + 2) i i k h (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)))
    rw [δ_one_edge, δ_zero_edge] at this
    exact this.symm

/-- Every map `Λ[n + 2, i] ⟶ N(Disc Bool)` is constant. -/
theorem horn_const {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ boolNerve) :
    f = const (boolVertex ((f.app _ (horn.const n i i (op ⦋0⦌))).obj 0).as) := by
  apply hom_ext_of_vertices
  intro x
  have hx : x = horn.const n i (stdSimplex.obj₀Equiv x.1) (op ⦋0⦌) := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [hx, horn_vertex]
  rfl

/-- The chosen terminal type has at most one element. -/
lemma terminal_subsingleton : Subsingleton (⊤_ Type) :=
  ⟨fun _ _ ↦ Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

/-- The trivial augmentation, read as a presheaf on `Δ₊`. -/
noncomputable abbrev aug (K : SSet.{0}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation Type).obj K)

/-- Maps into a trivially augmented simplicial set ignore the augmentation. -/
noncomputable def dropHomEquiv (A : SimplicialObject.Augmented Type) (Z : SSet.{0}) :
    (SimplicialObject.Augmented.drop.obj A ⟶ Z) ≃
      (A ⟶ (SimplicialObject.trivAugmentation Type).obj Z) where
  toFun g :=
    { left := g
      right := terminal.from A.right
      w := by ext; exact terminal_subsingleton.elim _ _ }
  invFun f := f.left
  left_inv _ := rfl
  right_inv _ := Comma.hom_ext _ _ rfl (terminal.hom_ext _ _)

/-- Maps out of the join `K ⋆ L` are maps out of the external product of the augmented
`K` and `L` into `Z(− ⊕ −)` (the Day-convolution universal property). -/
noncomputable def joinHomEquiv (K L Z : SSet.{0}) :
    (join.obj (K, L) ⟶ Z) ≃ ((externalProductBifunctor _ _ Type).obj (aug K, aug L) ⟶
      tensor AugmentedSimplexCategoryᵒᵖ ⋙ aug Z) :=
  (dropHomEquiv _ Z).trans <|
    (equivAugmentedSimplicialObject.toAdjunction.homEquiv _ _).trans <|
      Functor.homEquivOfIsLeftKanExtension _ ((tensor _).lanUnit.app _) _

/-- The maps `aug K ⊠ aug L ⟶ K(Bool)(− ⊕ −)`, which classify maps `K ⋆ L ⟶ K(Bool)`. -/
abbrev JoinMaps (K L : SSet.{0}) : Type :=
  (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
    (aug K, aug L) ⟶ tensor AugmentedSimplexCategoryᵒᵖ ⋙ aug boolNerve

/-- The point of the chosen terminal type. -/
def terminalPt : ⊤_ Type := Types.terminalIso.toEquiv.symm PUnit.unit

/-- The object `⦋n⦌` of `Δ₊ᵒᵖ`. -/
abbrev augOf (n : ℕ) : AugmentedSimplexCategoryᵒᵖ := op (WithInitial.of ⦋n⦌)

/-- The object `⦋-1⦌` of `Δ₊ᵒᵖ`. -/
abbrev augStar : AugmentedSimplexCategoryᵒᵖ := op WithInitial.star

/-- The augmented `K(Bool)` does not change values along maps of `Δ₊`. -/
theorem augMap_obj_zero {n m : ℕ} (g : augOf n ⟶ augOf m) (s : boolNerve _⦋n⦌) :
    (((aug boolNerve).map g s : boolNerve _⦋m⦌)).obj 0 = s.obj 0 :=
  obj_eq s _

variable {K L : SSet.{0}}

/-- The value of `α` at a vertex `x` of `K` (the join vertex `(x, ∗)`). -/
def leftVal (α : JoinMaps K L) (x : K _⦋0⦌) : Discrete Bool :=
  ((α.app (augOf 0, augStar) (x, terminalPt) : boolNerve _⦋0⦌)).obj 0

/-- The value of `α` at a vertex `y` of `L` (the join vertex `(∗, y)`). -/
def rightVal (α : JoinMaps K L) (y : L _⦋0⦌) : Discrete Bool :=
  ((α.app (augStar, augOf 0) (terminalPt, y) : boolNerve _⦋0⦌)).obj 0

/-- The map `⦋-1⦌ ⟶ c` of `Δ₊`. -/
def fromStar (c : AugmentedSimplexCategory) : WithInitial.star ⟶ c :=
  WithInitial.starInitial.to c

/-- The join edge `(x, y)` joins `(x, ∗)` to `(∗, y)`, so their values agree. -/
theorem leftVal_eq_rightVal (α : JoinMaps K L) (x : K _⦋0⦌) (y : L _⦋0⦌) :
    leftVal α x = rightVal α y := by
  have h1 := NatTrans.naturality_apply α
    ((𝟙 (augOf 0), (fromStar _).op) : (augOf 0, augOf 0) ⟶ (augOf 0, augStar))
    ((x, y) : (aug K).obj (augOf 0) × (aug L).obj (augOf 0))
  have h2 := NatTrans.naturality_apply α
    (((fromStar _).op, 𝟙 (augOf 0)) : (augOf 0, augOf 0) ⟶ (augStar, augOf 0))
    ((x, y) : (aug K).obj (augOf 0) × (aug L).obj (augOf 0))
  have e1 : leftVal α x = ((α.app (augOf 0, augOf 0) (x, y) : boolNerve _⦋1⦌)).obj 0 := by
    refine Eq.trans ?_
      ((congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) h1).trans (augMap_obj_zero _ _))
    refine congrArg (fun z => ((α.app (augOf 0, augStar) z : boolNerve _⦋0⦌)).obj 0)
      (Prod.ext ?_ ?_)
    · exact (congrFun (congrArg (fun f => f.hom) ((aug K).map_id (augOf 0))) x).symm
    · exact terminal_subsingleton.elim _ _
  have e2 : rightVal α y = ((α.app (augOf 0, augOf 0) (x, y) : boolNerve _⦋1⦌)).obj 0 := by
    refine Eq.trans ?_
      ((congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) h2).trans (augMap_obj_zero _ _))
    refine congrArg (fun z => ((α.app (augStar, augOf 0) z : boolNerve _⦋0⦌)).obj 0)
      (Prod.ext ?_ ?_)
    · exact terminal_subsingleton.elim _ _
    · exact (congrFun (congrArg (fun f => f.hom) ((aug L).map_id (augOf 0))) y).symm
  rw [e1, e2]

/-- The vertex `0` of `⦋n⦌`, as a map `⦋n⦌ ⟶ ⦋0⦌` of `Δ₊ᵒᵖ`. -/
def vertexZero (n : ℕ) : (augOf n ⟶ augOf 0) :=
  (inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op

/-- `α` takes one value on the simplices `(x, ∗)`. -/
theorem val_of_star (α : JoinMaps K L) (k₀ : K _⦋0⦌) (l₀ : L _⦋0⦌) (n : ℕ) (x : K _⦋n⦌)
    (y : ⊤_ Type) :
    ((α.app (augOf n, augStar) (x, y) : boolNerve _⦋n⦌)).obj 0 = leftVal α k₀ := by
  have h := NatTrans.naturality_apply α
    ((vertexZero n, 𝟙 augStar) : (augOf n, augStar) ⟶ (augOf 0, augStar))
    ((x, y) : (aug K).obj (augOf n) × (aug L).obj augStar)
  have h' := (congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) h).trans (augMap_obj_zero _ _)
  refine h'.symm.trans (Eq.trans ?_ ((leftVal_eq_rightVal α ((aug K).map (vertexZero n) x)
    l₀).trans (leftVal_eq_rightVal α k₀ l₀).symm))
  exact congrArg (fun z => ((α.app (augOf 0, augStar) z : boolNerve _⦋0⦌)).obj 0)
    (Prod.ext rfl (terminal_subsingleton.elim _ _))

/-- `α` takes one value on the simplices `(∗, y)`. -/
theorem val_star_of (α : JoinMaps K L) (k₀ : K _⦋0⦌) (n : ℕ) (x : ⊤_ Type) (y : L _⦋n⦌) :
    ((α.app (augStar, augOf n) (x, y) : boolNerve _⦋n⦌)).obj 0 = leftVal α k₀ := by
  have h := NatTrans.naturality_apply α
    ((𝟙 augStar, vertexZero n) : (augStar, augOf n) ⟶ (augStar, augOf 0))
    ((x, y) : (aug K).obj augStar × (aug L).obj (augOf n))
  have h' := (congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) h).trans (augMap_obj_zero _ _)
  refine h'.symm.trans (Eq.trans ?_
    (leftVal_eq_rightVal α k₀ ((aug L).map (vertexZero n) y)).symm)
  exact congrArg (fun z => ((α.app (augStar, augOf 0) z : boolNerve _⦋0⦌)).obj 0)
    (Prod.ext (terminal_subsingleton.elim _ _) rfl)

/-- `α` takes one value on the simplices `(x, y)`. -/
theorem val_of_of (α : JoinMaps K L) (k₀ : K _⦋0⦌) (l₀ : L _⦋0⦌) (n m : ℕ) (x : K _⦋n⦌)
    (y : L _⦋m⦌) :
    ((α.app (augOf n, augOf m) (x, y) : boolNerve _⦋n + m + 1⦌)).obj 0 = leftVal α k₀ := by
  have h := NatTrans.naturality_apply α
    (((vertexZero n, (fromStar _).op)) : (augOf n, augOf m) ⟶ (augOf 0, augStar))
    ((x, y) : (aug K).obj (augOf n) × (aug L).obj (augOf m))
  have h' := (congrArg (fun t : boolNerve _⦋0⦌ => t.obj 0) h).trans (augMap_obj_zero _ _)
  refine h'.symm.trans (Eq.trans ?_ ((leftVal_eq_rightVal α ((aug K).map (vertexZero n) x)
    l₀).trans (leftVal_eq_rightVal α k₀ l₀).symm))
  exact congrArg (fun z => ((α.app (augOf 0, augStar) z : boolNerve _⦋0⦌)).obj 0)
    (Prod.ext rfl (terminal_subsingleton.elim _ _))

/-- For nonempty `K` and `L`, a map `K ⋆ L ⟶ K(Bool)` is determined by one value. -/
theorem joinMaps_ext (k₀ : K _⦋0⦌) (l₀ : L _⦋0⦌) {α β : JoinMaps K L}
    (h : leftVal α k₀ = leftVal β k₀) : α = β := by
  ext ⟨⟨a⟩, ⟨c⟩⟩ ⟨x, y⟩
  induction a using WithInitial.recOn with
  | star =>
    induction c using WithInitial.recOn with
    | star => exact terminal_subsingleton.elim _ _
    | of c =>
      induction c using SimplexCategory.rec with | _ m => ?_
      exact composableArrows_ext (Discrete.ext (congrArg Discrete.as
        ((val_star_of α k₀ m x y).trans (h.trans (val_star_of β k₀ m x y).symm))))
  | of a =>
    induction a using SimplexCategory.rec with | _ n => ?_
    induction c using WithInitial.recOn with
    | star =>
      exact composableArrows_ext (Discrete.ext (congrArg Discrete.as
        ((val_of_star α k₀ l₀ n x y).trans (h.trans (val_of_star β k₀ l₀ n x y).symm))))
    | of c =>
      induction c using SimplexCategory.rec with | _ m => ?_
      exact composableArrows_ext (Discrete.ext (congrArg Discrete.as
        ((val_of_of α k₀ l₀ n m x y).trans (h.trans (val_of_of β k₀ l₀ n m x y).symm))))

/-- For nonempty `K` and `L`, every map `K ⋆ L ⟶ K(Bool)` is constant. -/
theorem join_const (k₀ : K _⦋0⦌) (l₀ : L _⦋0⦌) (q : Δ[0] ⟶ join.obj (K, L))
    (f : join.obj (K, L) ⟶ boolNerve) : ∃ b, f = const (boolVertex b) := by
  let v (g : join.obj (K, L) ⟶ boolNerve) : Discrete Bool :=
    leftVal (joinHomEquiv K L boolNerve g) k₀
  have key : ∀ g g' : join.obj (K, L) ⟶ boolNerve, v g = v g' → g = g' :=
    fun g g' h => (joinHomEquiv K L boolNerve).injective (joinMaps_ext k₀ l₀ h)
  have hne : v (const (boolVertex true)) ≠ v (const (boolVertex false)) := fun h => by
    have := congrArg (fun g : join.obj (K, L) ⟶ boolNerve => ((g.app _ (yonedaEquiv q)).obj 0).as)
      (key _ _ h)
    exact Bool.noConfusion this
  by_cases h1 : v f = v (const (boolVertex true))
  · exact ⟨true, key _ _ h1⟩
  · refine ⟨false, key _ _ ?_⟩
    revert h1 hne
    generalize v f = c
    generalize v (const (boolVertex true)) = a
    generalize v (const (boolVertex false)) = a'
    rcases a with ⟨_ | _⟩ <;> rcases a' with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> simp

/-- The total space `K(Bool) × N(Fin∗)` of HA Example 2.3.2.11 for `C = Disc Bool`. -/
abbrev boolTotal : SSet.{0} := boolNerve ⊗ finPointedNerve.{0}

/-- A lift `(const b, τ)` restricts to `σ` when `σ` is constant at `b` over `τ`. -/
theorem lift_ext {A X : SSet.{0}} (i : A ⟶ X) (σ : A ⟶ boolTotal) (τ : X ⟶ finPointedNerve.{0})
    (b : Bool) (hb : σ ≫ fst _ _ = const (boolVertex b)) (w : σ ≫ snd _ _ = i ≫ τ) :
    i ≫ lift (const (boolVertex b)) τ = σ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, comp_const, hb]
  · rw [Category.assoc, lift_snd, w]

/-- Every horn `Λ[n + 2, i]` in `K(Bool) × N(Fin∗)` fills over a simplex of `N(Fin∗)`. -/
theorem horn_lift {n : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ boolTotal)
    (τ : Δ[n + 2] ⟶ finPointedNerve.{0}) (sq : CommSq σ Λ[n + 2, i].ι (snd _ _) τ) :
    sq.HasLift := by
  obtain ⟨b, hb⟩ : ∃ b, σ ≫ fst _ _ = const (boolVertex b) := ⟨_, horn_const _⟩
  exact ⟨⟨⟨lift (const (boolVertex b)) τ, lift_ext _ _ _ b hb sq.w, lift_snd _ _⟩⟩⟩

/-- Every edge of `K(Bool) × N(Fin∗)` is coCartesian over `N(Fin∗)`. -/
theorem isCocartesianEdge_snd (e : boolTotal _⦋1⦌) :
    IsCocartesianEdge (snd boolNerve finPointedNerve.{0}) e :=
  fun _ _ τ _ sq => horn_lift _ τ sq

/-- `K(Bool) × N(Fin∗) → N(Fin∗)` is an inner fibration. -/
theorem innerFibrations_snd : innerFibrations (snd boolNerve finPointedNerve.{0}) := by
  intro _ _ _ hi
  obtain @⟨n, i, _, _⟩ := hi
  exact ⟨fun {_ τ} sq => horn_lift _ τ sq⟩

/-- `K(Bool) × N(Fin∗) → N(Fin∗)` is a generalized ∞-operad (HA Example 2.3.2.11): horns and
cones are filled constantly in `K(Bool)`; clause (3) uses that every map `∂Δ^{m+1} ⋆ Λ²₂ → K(Bool)`
is constant. -/
theorem boolFamily_isGeneralized :
    IsGeneralizedInfinityOperad (snd boolNerve finPointedNerve.{0}) := by
  refine ⟨innerFibrations_snd, ?_, ?_, ?_⟩
  · intro x g _ hg
    exact ⟨(boolNerve.σ 0 x.1, g), Prod.ext (composableArrows_ext rfl) hg, rfl,
      isCocartesianEdge_snd _⟩
  · intro c₀ d hd _ h
    obtain ⟨b, hb⟩ : ∃ b, c₀ ≫ fst _ _ = const (boolVertex b) := ⟨_, horn_const (n := 0) _⟩
    refine ⟨lift (const (boolVertex b)) d, lift_ext _ _ _ b hb h.symm, lift_snd _ _,
      fun e => ⟨?_, isCocartesianEdge_snd _⟩⟩
    exact (congrArg (fun φ => FinPointed.inert (φ.app _ e).down.hom)
      (lift_snd (const (boolVertex b)) d)).mpr (hd.1 e)
  · intro c _ _ m σ τ v _ _ hτ
    obtain ⟨b, hb⟩ := join_const (yonedaEquiv v) (horn.const 0 2 2 (op ⦋0⦌))
      (leftConePoint.app (Λ[2, 2] : SSet.{0}) ≫
        join.map (X := (Δ[0], (Λ[2, 2] : SSet.{0}))) (Y := (_, _)) (v, 𝟙 _)) (σ ≫ fst _ _)
    exact ⟨lift (const (boolVertex b)) τ, lift_ext _ _ _ b hb hτ.symm, lift_snd _ _⟩

/-- The generalized ∞-operad `K(Bool) × N(Fin∗) → N(Fin∗)`: HA Example 2.3.2.11 (`C × N(Fin∗)`
for a Kan complex `C`, here the discrete `C = K(Bool)` on two objects), a generalized ∞-operad
that is not an ∞-operad (`not_isInfinityOperad`). -/
def boolFamily : GeneralizedInfinityOperad.{0} :=
  ⟨boolTotal, snd _ _, boolFamily_isGeneralized⟩

open GeneralizedOperadSanity in
/-- `K(Bool) × N(Fin∗) → N(Fin∗)` is not an ∞-operad: its objects `(true, ⟨0⟩)` and `(false, ⟨0⟩)`
over `⟨0⟩` are not joined by an edge, so `(true, ⟨0⟩)` is not `p`-final. -/
theorem not_isInfinityOperad : ¬ IsInfinityOperad (snd boolNerve finPointedNerve.{0}) := by
  intro h
  let x : boolTotal _⦋0⦌ := (boolVertex true, finStarVertex 0)
  let y : boolTotal _⦋0⦌ := (boolVertex false, finStarVertex 0)
  obtain ⟨ω, hω, -⟩ := h.2.2.1 0 x Fin.elim0 rfl (fun i => i.elim0) 0 (boundaryOneDesc y x)
    Fin.elim0 (const (finStarVertex 0)) Fin.elim0
    (fun v hv => by
      rw [show v = bdVertex 1 from Subtype.ext hv]
      exact boundaryOneDesc_one _ _)
    (fun i => i.elim0) (fun i => i.elim0)
    (by
      rw [comp_const]
      refine bdVertex_hom_ext fun i => ?_
      fin_cases i
      · exact (ULift.ext _ _ (ComposableArrows.ext₀ rfl)).trans
          (congrArg Prod.snd (boundaryOneDesc_zero y x)).symm
      · exact (ULift.ext _ _ (ComposableArrows.ext₀ rfl)).trans
          (congrArg Prod.snd (boundaryOneDesc_one y x)).symm)
    (fun i => i.elim0) (fun i => i.elim0)
  have h0 : boolTotal.δ 1 (yonedaEquiv ω) = y := by
    rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 0)) hω).trans (boundaryOneDesc_zero y x)
  have h1 : boolTotal.δ 0 (yonedaEquiv ω) = x := by
    rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 1)) hω).trans (boundaryOneDesc_one y x)
  have := edge_obj (fst boolNerve finPointedNerve.{0}) (yonedaEquiv ω)
  rw [h0, h1] at this
  exact Bool.noConfusion (congrArg Discrete.as this)

/-- Maps of `Fin∗` out of `⟨0⟩` are equal. -/
theorem homZero_subsingleton {A B : FinPointed} (hA : A = FinPointed.of 0) (f g : A ⟶ B) :
    f = g := by
  subst hA
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · exact (f.hom.map_point).trans (g.hom.map_point).symm
  · exact x.elim0

/-- The `i`-th object of a simplex of `N(Fin∗)` is read at its `i`-th vertex. -/
theorem obj_vertex {K : SSet.{0}} (g : K ⟶ finPointedNerve.{0}) {n : ℕ} (s : K _⦋n⦌)
    (i : Fin (n + 1)) : (g.app _ s).down.obj i =
      (g.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s)).down.obj 0 := by
  rw [NatTrans.naturality_apply g]
  rfl

/-- A map into `N(Fin∗)` taking every vertex to `⟨0⟩` is constant at `⟨0⟩`. -/
theorem const_of_vertices {K : SSet.{0}} (g : K ⟶ finPointedNerve.{0})
    (h : ∀ x : K _⦋0⦌, g.app _ x = finStarVertex 0) : g = const (finStarVertex 0) := by
  ext ⟨n⟩ s
  induction n using SimplexCategory.rec with | _ n => ?_
  have hobj : ∀ i, (g.app _ s).down.obj i = FinPointed.of 0 := fun i => by
    rw [obj_vertex, h]; rfl
  apply ULift.ext
  refine ComposableArrows.ext (fun i => (hobj i).trans rfl) (fun i hi => ?_)
  exact homZero_subsingleton (hobj _) _ _

/-- A simplex of `N(Fin∗)` constant at `⟨0⟩` on a subcomplex with every vertex is
constant. -/
theorem const_of_sub {m : ℕ} (A : (Δ[m] : SSet.{0}).Subcomplex)
    (hA : ∀ x : (Δ[m] : SSet.{0}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (τ : Δ[m] ⟶ finPointedNerve.{0})
    (h : A.ι ≫ τ = const (finStarVertex 0)) : τ = const (finStarVertex 0) :=
  const_of_vertices τ fun x => congrArg (fun φ => φ.app (op ⦋0⦌) ⟨x, hA x⟩) h

/-- `Λ[n + 2, i]` contains every vertex of `Δ[n + 2]`. -/
theorem horn_mem {n : ℕ} (i : Fin (n + 3)) (x : (Δ[n + 2] : SSet.{0}) _⦋0⦌) :
    x ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
  have := (horn.const n i (stdSimplex.obj₀Equiv x) (op ⦋0⦌)).2
  convert this
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- `∂Δ[k + 1]` contains every vertex of `Δ[k + 1]`. -/
theorem boundary_mem {k : ℕ} (x : (Δ[k + 1] : SSet.{0}) _⦋0⦌) :
    x ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
  rw [boundary_obj_eq_univ 0 (k + 1) (by omega)]
  trivial

/-- The vertex `⟨0⟩`, as a map `Δ⁰ ⟶ N(Fin∗)`. -/
abbrev zeroPt : (Δ[0] : SSet.{0}) ⟶ finPointedNerve.{0} := const (finStarVertex 0)

/-- Maps into `Δ⁰` are equal. -/
theorem pt_ext' {X : SSet.{0}} (f g : X ⟶ Δ[0]) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Simplices of `Δ⁰` are equal. -/
theorem pt_ext {n : ℕ} (a b : (Δ[0] : SSet.{0}) _⦋n⦌) : a = b :=
  SSet.yonedaEquiv.symm.injective (pt_ext' _ _)

/-- Maps into `Δ⁰` are equal (the form used for lifts). -/
theorem terminal_ext {X : SSet.{0}} (f g : X ⟶ Δ[0]) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Horns in `{⟨0⟩} ⊆ N(Fin∗)` fill over `N(Fin∗)`. -/
theorem horn_hasLift_zeroPt {n : ℕ} {i : Fin (n + 3)} (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ Δ[0])
    (τ : Δ[n + 2] ⟶ finPointedNerve.{0}) (sq : CommSq σ Λ[n + 2, i].ι zeroPt τ) :
    sq.HasLift := by
  have hτ : τ = const (finStarVertex 0) :=
    const_of_sub _ (horn_mem i) τ (sq.w.symm.trans (comp_const _ _))
  exact ⟨⟨⟨stdSimplex.isTerminalObj₀.from _, terminal_ext _ _,
    by rw [hτ, comp_const]⟩⟩⟩

/-- The edge of `Δ⁰` is coCartesian over `⟨0⟩`. -/
theorem isCocartesianEdge_zeroPt (e : (Δ[0] : SSet.{0}) _⦋1⦌) : IsCocartesianEdge zeroPt e :=
  fun _ _ τ _ sq => horn_hasLift_zeroPt _ τ sq

/-- `⟨m⟩ = ⟨n⟩` forces `m = n`. -/
theorem finStarVertex_inj {m n : ℕ} (h : finStarVertex.{0} m = finStarVertex n) : m = n :=
  congrArg (fun v => (show ℕ from v.down.obj 0)) h

/-- An inert edge of `N(Fin∗)` out of `⟨0⟩` is the identity of `⟨0⟩`. -/
theorem edge_eq_of_src {g : finPointedNerve.{0} _⦋1⦌} (hg : FinPointed.inert g.down.hom)
    (h0 : finPointedNerve.δ 1 g = finStarVertex 0) :
    g = zeroPt.app _ ((Δ[0] : SSet.{0}).σ 0 (yonedaEquiv (𝟙 _))) := by
  have hs : g.down.obj 0 = FinPointed.of 0 := congrArg (fun v => v.down.obj 0) h0
  have ht : g.down.obj 1 = FinPointed.of 0 := by
    by_contra hne
    have hpos : 0 < (show ℕ from g.down.obj 1) := Nat.pos_of_ne_zero hne
    obtain ⟨i, hi, -⟩ := hg ⟨0, hpos⟩
    rcases i with _ | i
    · have := g.down.hom.hom.map_point.symm.trans hi
      simp at this
    · exact (Fin.cast (by exact hs) i).elim0
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun i hi => homZero_subsingleton ?_ _ _)
  · fin_cases i
    · exact hs
    · exact ht
  · obtain rfl : i = 0 := by change i < 1 at hi; omega
    exact hs

/-- The initial ∞-operad `{⟨0⟩} ⊆ N(Fin∗)` (no colours; HA Remark 2.1.3.5, the empty
∞-operad): the target of the assembly of the `Bool`-family of initial ∞-operads
`K(Bool) → {⟨0⟩}`, the first target of the `Assembly` row. -/
def initialOperad : InfinityOperad.{0} where
  toSSet := Δ[0]
  proj := zeroPt
  isInfinityOperad := by
    refine ⟨?_, fun x g hg hx => ?_, fun n x e hx _ => ?_, fun n c hc => ?_⟩
    · intro _ _ _ hi
      obtain @⟨n, i, _, _⟩ := hi
      exact ⟨fun {_ τ} sq => horn_hasLift_zeroPt _ τ sq⟩
    · refine ⟨(Δ[0] : SSet.{0}).σ 0 (yonedaEquiv (𝟙 _)), pt_ext _ _,
        (edge_eq_of_src hg hx).symm, isCocartesianEdge_zeroPt _⟩
    · obtain rfl : n = 0 := (finStarVertex_inj hx).symm
      intro k ω₀ σ τ₀ τ _ _ _ h₁ _ _
      refine ⟨stdSimplex.isTerminalObj₀.from _, terminal_ext _ _, ?_, fun i => i.elim0⟩
      rw [const_of_sub _ boundary_mem τ₀ (h₁.trans (comp_const _ _)), comp_const]
    · rcases n with _ | n
      · exact ⟨yonedaEquiv (𝟙 _), Fin.elim0, rfl, fun i => i.elim0⟩
      · exact absurd (finStarVertex_inj (m := 0) (n := 1) (hc 0)) (by omega)

/-- `∂Δ[n]` is glued from its faces along the faces of codimension two. -/
lemma boundary_multicoequalizerDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (ι := Fin (n + 1)) (fun j ↦ stdSimplex.face {j}ᶜ)
      (fun j k ↦ stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

/-- `∂Δ[n]` is the multicoequalizer of its faces. -/
noncomputable def boundaryIsColimit (n : ℕ) :
    IsColimit ((boundary_multicoequalizerDiagram.{u} n).multicofork.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  (boundary_multicoequalizerDiagram n).isColimit'

/-- Faces `f j : Δ[n + 1] ⟶ X` that agree on common faces. -/
def BoundaryCompatible {X : SSet.{u}} {n : ℕ} (f : Fin (n + 3) → (Δ[n + 1] ⟶ X)) : Prop :=
  ∀ (j k : Fin (n + 3)) (hjk : j < k),
    stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k

open stdSimplex in
/-- The multicofork of compatible faces. -/
def boundaryMulticofork {X : SSet.{u}} {n : ℕ} {f : Fin (n + 3) → (Δ[n + 1] ⟶ X)}
    (hf : BoundaryCompatible f) :
    Multicofork ((boundary_multicoequalizerDiagram.{u} (n + 2)).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
    rintro ⟨⟨a, b⟩, hab : a < b⟩
    change Subcomplex.homOfLE (show face {a, b}ᶜ ≤ face {a}ᶜ by simp [face_le_face_iff]) ≫
        (faceSingletonComplIso a).inv ≫ f a =
      Subcomplex.homOfLE (show face {a, b}ᶜ ≤ face {b}ᶜ by simp [face_le_face_iff]) ≫
        (faceSingletonComplIso b).inv ≫ f b
    rw [homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
      homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
      hf a b hab])

/-- Compatible faces glue to a map out of `∂Δ[n + 2]`. -/
theorem boundary_exists_desc {X : SSet.{u}} {n : ℕ} {f : Fin (n + 3) → (Δ[n + 1] ⟶ X)}
    (hf : BoundaryCompatible f) :
    ∃ φ : (∂Δ[n + 2] : SSet.{u}) ⟶ X, ∀ j, boundary.ι j ≫ φ = f j :=
  ⟨(boundaryIsColimit (n + 2)).desc (boundaryMulticofork hf), fun j ↦ by
    rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv]
    exact (boundary.faceSingletonComplIso_inv_ι_assoc j _).trans
      ((boundaryIsColimit.{u} (n + 2)).fac (boundaryMulticofork hf) (.right j))⟩

/-- Every map `∂Δ[n] ⟶ W` extends over `Δ[n]` (`W ⟶ Δ⁰` is a trivial fibration). -/
def BoundaryFilling (W : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ W), ∃ b : Δ[n] ⟶ W, ∂Δ[n].ι ≫ b = a

open GeneralizedOperadSanity in
/-- Any two vertices of such a `W` are joined by an edge. -/
theorem BoundaryFilling.edge {W : SSet.{u}} (hW : BoundaryFilling W) (x y : W _⦋0⦌) :
    Nonempty (Edge x y) := by
  obtain ⟨ω, hω⟩ := hW 1 (boundaryOneDesc x y)
  refine ⟨Edge.mk (yonedaEquiv ω) ?_ ?_⟩
  · rw [← GeneralizedOperadSanity.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 0)) hω).trans (boundaryOneDesc_zero x y)
  · rw [← GeneralizedOperadSanity.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 1)) hω).trans (boundaryOneDesc_one x y)

/-- In such a `W` three edges with matching ends bound a `2`-simplex. -/
theorem BoundaryFilling.compStruct {W : SSet.{u}} (hW : BoundaryFilling W)
    {x₀ x₁ x₂ : W _⦋0⦌} (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) (e₀₂ : Edge x₀ x₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  let f : Fin 3 → (Δ[1] ⟶ W) := ![yonedaEquiv.symm e₁₂.edge, yonedaEquiv.symm e₀₂.edge,
    yonedaEquiv.symm e₀₁.edge]
  have hf : BoundaryCompatible f := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
    · change stdSimplex.δ 0 ≫ yonedaEquiv.symm e₁₂.edge =
        stdSimplex.δ 0 ≫ yonedaEquiv.symm e₀₂.edge
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₁₂.tgt_eq,
        e₀₂.tgt_eq]
    · change stdSimplex.δ 1 ≫ yonedaEquiv.symm e₁₂.edge =
        stdSimplex.δ 0 ≫ yonedaEquiv.symm e₀₁.edge
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₁₂.src_eq,
        e₀₁.tgt_eq]
    · change stdSimplex.δ 1 ≫ yonedaEquiv.symm e₀₂.edge =
        stdSimplex.δ 1 ≫ yonedaEquiv.symm e₀₁.edge
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₀₂.src_eq,
        e₀₁.src_eq]
  obtain ⟨φ, hφ⟩ := boundary_exists_desc hf
  obtain ⟨b, hb⟩ := hW 2 φ
  have face (j : Fin 3) : W.δ j (yonedaEquiv b) = yonedaEquiv (f j) := by
    rw [← hφ j, ← hb, ← Category.assoc, boundary.ι_ι]
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨Edge.CompStruct.mk (yonedaEquiv b)
    ((face 2).trans (Equiv.apply_symm_apply _ _))
    ((face 0).trans (Equiv.apply_symm_apply _ _))
    ((face 1).trans (Equiv.apply_symm_apply _ _))⟩

/-- The homotopy category of such a `W` is chaotic. -/
theorem BoundaryFilling.ho_hom {W : SSet.{u}} (hW : BoundaryFilling W)
    (a b : ((truncation 2).obj W).HomotopyCategory) :
    Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) := by
  classical
  let c : ∀ x y : W _⦋0⦌, Edge x y := fun x y => (hW.edge x y).some
  let chosen : ∀ a b : ((truncation 2).obj W).HomotopyCategory, a ⟶ b := fun a b =>
    Truncated.HomotopyCategory.homMk (c a.as.as b.as.as).toTruncated
  have key : ∀ {x y : W _⦋0⦌} (e : ((truncation 2).obj W).Edge x y),
      Truncated.HomotopyCategory.homMk e = chosen (.mk x) (.mk y) := by
    intro x y e
    obtain ⟨h⟩ := hW.compStruct (Edge.id x) (Edge.ofTruncated e) (c x y)
    have := Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated
    erw [Truncated.HomotopyCategory.homMk_id, Category.id_comp] at this
    exact this
  let P : MorphismProperty ((truncation 2).obj W).HomotopyCategory := fun a b f => f = chosen a b
  have hP : P.IsMultiplicative :=
    { id_mem := fun a => by
        obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
        exact (Truncated.HomotopyCategory.homMk_id x).symm.trans (key _)
      comp_mem := fun {a b d} f g hf hg => by
        obtain ⟨h⟩ := hW.compStruct (c a.as.as b.as.as) (c b.as.as d.as.as) (c a.as.as d.as.as)
        exact (congrArg₂ (· ≫ ·) hf hg).trans
          (Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated) }
  have htop := Truncated.HomotopyCategory.morphismProperty_eq_top (W := P) (fun e => key e)
  have hall : ∀ {a b} (f : a ⟶ b), f = chosen a b := fun f => by
    have : (⊤ : MorphismProperty _) f := trivial
    rw [← htop] at this
    exact this
  exact ⟨⟨chosen a b⟩, ⟨fun f g => (hall f).trans (hall g).symm⟩⟩

/-- Such a `W` admits extensions along monomorphisms: every map `a : X ⟶ W` extends
along a mono `i : X ⟶ Y` to some `b : Y ⟶ W` with `i ≫ b = a`. -/
theorem BoundaryFilling.exists_ext {W : SSet.{u}} (hW : BoundaryFilling W) {X Y : SSet.{u}}
    (i : X ⟶ Y) [Mono i] (a : X ⟶ W) : ∃ b : Y ⟶ W, i ≫ b = a := by
  have hI : modelCategoryQuillen.I.rlp (stdSimplex.isTerminalObj₀.from W) := by
    intro _ _ _ hi
    obtain ⟨n⟩ := hi
    exact ⟨fun {f g} sq => ⟨⟨⟨(hW n f).choose, (hW n f).choose_spec,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  rw [← rlp_monomorphisms] at hI
  have := hI i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq a i (stdSimplex.isTerminalObj₀.from W) (stdSimplex.isTerminalObj₀.from Y) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- `A ◁ i` is a monomorphism with `i`. -/
instance mono_whiskerLeft (A : SSet.{u}) {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Mono (A ◁ i) :=
  ⟨fun g h w => by
    apply CartesianMonoidalCategory.hom_ext
    · simpa using w =≫ fst _ _
    · apply (cancel_mono i).1
      simpa using w =≫ snd _ _⟩

/-- `W^A` inherits the boundary fillings of `W`. -/
theorem BoundaryFilling.ihom {W : SSet.{u}} (hW : BoundaryFilling W) (A : SSet.{u}) :
    BoundaryFilling ((ihom A).obj W) := by
  intro n a
  obtain ⟨b, hb⟩ := hW.exists_ext (A ◁ ∂Δ[n].ι) (MonoidalClosed.uncurry a)
  refine ⟨MonoidalClosed.curry b, ?_⟩
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hb]

/-- Such a `W` has a vertex. -/
theorem BoundaryFilling.vertex {W : SSet.{u}} (hW : BoundaryFilling W) : Nonempty (W _⦋0⦌) :=
  ⟨yonedaEquiv (hW 0 (GeneralizedOperadSanity.homOfNoVertex
    (fun x => x.2 (fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)))).choose⟩

/-- A functor between chaotic categories, the source nonempty, is an equivalence. -/
theorem isEquivalence_of_chaotic {C D : Type*} [Category C] [Category D]
    (hC : ∀ a b : C, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b))
    (hD : ∀ a b : D, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b)) (c : C) (F : C ⥤ D) :
    F.IsEquivalence := by
  have : F.Faithful := ⟨fun {a b} _ _ _ => (hC a b).2.elim _ _⟩
  have : F.Full := ⟨fun {a b} _ => ⟨(hC a b).1.some, (hD _ _).2.elim _ _⟩⟩
  have : F.EssSurj := ⟨fun d => ⟨c, ⟨⟨(hD _ _).1.some, (hD _ _).1.some,
    (hD _ _).2.elim _ _, (hD _ _).2.elim _ _⟩⟩⟩⟩
  exact { }

/-- A map between simplicial sets with every boundary filled is a categorical
equivalence. -/
theorem BoundaryFilling.isCategoricalEquivalence {X Y : SSet.{u}} (hX : BoundaryFilling X)
    (hY : BoundaryFilling Y) (f : X ⟶ Y) : IsCategoricalEquivalence f := fun A =>
  isEquivalence_of_chaotic (C := hoFunctor.obj (SimplicialCategory.sHom A X))
    (D := hoFunctor.obj (SimplicialCategory.sHom A Y))
    (fun a b => (hX.ihom A).ho_hom a b) (fun a b => (hY.ihom A).ho_hom a b)
    ((hoFunctor.obj.equiv _).symm (hX.ihom A).vertex.some) _

/-- The fibre `O^⊗_⟨0⟩` of an ∞-operad. -/
abbrev zeroFiber (O : InfinityOperad.{0}) : SSet.{0} := pullback O.proj zeroPt

/-- The last vertex of `∂Δ[k + 1]`. -/
def bdLast (k : ℕ) : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)), boundary_mem _⟩

/-- `O^⊗_⟨0⟩` fills every boundary: it has an object (clause (3) for `n = 0`) and
every object over `⟨0⟩` is final over `N(Fin∗)` (clause (2) for `n = 0`). -/
theorem zeroFiber_boundaryFilling (O : InfinityOperad.{0}) : BoundaryFilling (zeroFiber O) := by
  obtain ⟨-, -, hlim, hex⟩ := O.isInfinityOperad
  intro n a
  rcases n with _ | k
  · obtain ⟨x, e, hx, -⟩ := hex 0 Fin.elim0 (fun i => i.elim0)
    refine ⟨pullback.lift (yonedaEquiv.symm x) (𝟙 _) ?_, boundary.hom_ext₀⟩
    rw [SSet.yonedaEquiv_symm_comp, hx, Category.id_comp, SSet.yonedaEquiv_symm_zero]
  · let ω₀ := a ≫ pullback.fst _ _
    have hbd : ω₀ ≫ O.proj = const (finStarVertex 0) := by
      simp only [ω₀, Category.assoc, pullback.condition, comp_const]
    have hx : O.proj.app _ (ω₀.app _ (bdLast k)) = finStarVertex 0 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) (bdLast k)) hbd
    obtain ⟨ω, hω, hωp, -⟩ := hlim 0 (ω₀.app _ (bdLast k)) Fin.elim0 hx (fun i => i.elim0) k ω₀
      Fin.elim0 (const (finStarVertex 0)) Fin.elim0
      (fun v hv => by rw [show v = bdLast k from Subtype.ext hv])
      (fun i => i.elim0) (fun i => i.elim0) (by rw [comp_const, hbd]) (fun i => i.elim0)
      (fun i => i.elim0)
    refine ⟨pullback.lift ω (stdSimplex.isTerminalObj₀.from _) (by rw [hωp, comp_const]), ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hω]
    · exact terminal_ext _ _

/-- The constant map `A ⟶ N(Fin∗)` at `⟨0⟩`. -/
abbrev zeroConst (A : SSet.{0}) : A ⟶ finPointedNerve.{0} := const (finStarVertex 0)

/-- The base point of `Fun(A, N(Fin∗))` uncurries to the constant map at `⟨0⟩`. -/
theorem uncurry_const_pt (A Y : SSet.{0}) :
    MonoidalClosed.uncurry (const (X := Y) (yonedaEquiv (MonoidalClosed.curry
      (fst A Δ[0] ≫ zeroConst A)))) = zeroConst _ := by
  rw [← comp_const (stdSimplex.isTerminalObj₀.from Y), ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    comp_const, comp_const]

/-- `Fun_{N(Fin∗)}(A, O^⊗)` over the constant `⟨0⟩` fills every boundary. -/
theorem relativeFunctorSpace_boundaryFilling (A : SSet.{0}) (O : InfinityOperad.{0}) :
    BoundaryFilling (relativeFunctorSpace (zeroConst A) O.proj) := by
  intro n a
  let a₁ := a ≫ pullback.fst _ _
  have hu : MonoidalClosed.uncurry a₁ ≫ O.proj = zeroConst _ := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
      ← Category.assoc, comp_const]
    exact uncurry_const_pt A _
  obtain ⟨b', hb'⟩ := (zeroFiber_boundaryFilling O).exists_ext (A ◁ ∂Δ[n].ι)
    (pullback.lift (MonoidalClosed.uncurry a₁) (stdSimplex.isTerminalObj₀.from _)
      (by rw [hu, comp_const]))
  let b := b' ≫ pullback.fst _ _
  have hb : b ≫ O.proj = zeroConst _ := by
    simp only [b, Category.assoc, pullback.condition, comp_const]
  refine ⟨pullback.lift (MonoidalClosed.curry b) (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hb, comp_const,
      uncurry_const_pt]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      simp only [b, ← Category.assoc, hb', pullback.lift_fst, a₁]
    · exact terminal_ext _ _

/-- A vertex of `largestWith X 0 R` satisfies `R`. -/
theorem prop_of_mem_largestWith {X : SSet.{0}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R x := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- `Alg_A(O)` over the constant `⟨0⟩`, once it has a vertex, fills every boundary. -/
theorem operadAlgebras_boundaryFilling (A : SSet.{0}) (O : InfinityOperad.{0})
    (v₀ : (operadAlgebras (zeroConst A) O.proj : SSet.{0}) _⦋0⦌) :
    BoundaryFilling (operadAlgebras (zeroConst A) O.proj : SSet.{0}) := by
  intro n a
  rcases n with _ | k
  · exact ⟨yonedaEquiv.symm v₀, boundary.hom_ext₀⟩
  obtain ⟨b, hb⟩ := relativeFunctorSpace_boundaryFilling A O (k + 1) (a ≫ Subcomplex.ι _)
  have hle : Subcomplex.range b ≤ operadAlgebras (zeroConst A) O.proj := by
    refine le_sSup fun s hs => ?_
    obtain ⟨t, rfl⟩ := hs
    have ht : b.app _ t = (a.app _ ⟨t, boundary_mem t⟩).1 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) ⟨t, boundary_mem t⟩) hb
    rw [ht]
    exact prop_of_mem_largestWith (a.app _ ⟨t, boundary_mem t⟩).2
  exact ⟨Subcomplex.lift b hle, by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hb]⟩

/-- Restriction along `g` precomposes the named functor with `g`. -/
theorem toHom_precomp {A A' S C : SSet.{0}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst ((ihom A').map q) _).app _
        ((relativeFunctorSpace.precomp g h q).app _ v) =
      ((MonoidalClosed.pre g).app C).app _ ((pullback.fst ((ihom A).map q) _).app _ v) :=
    congrArg (fun φ : relativeFunctorSpace f q ⟶ (ihom A').obj C => φ.app (op ⦋0⦌) v)
      (pullback.lift_fst _ _ _)
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- Isomorphisms of simplicial sets are categorical equivalences. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨eHomWhiskerLeft SSet A (inv f),
      by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

/-- A map of `Fin∗` indexed by a `0`-simplex of `N(Fin∗)` is inert. -/
theorem inert_map_zero (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
    FinPointed.inert (a.map φ) := by
  obtain rfl : i = j := Subsingleton.elim _ _
  rw [show φ = 𝟙 i from rfl, a.map_id]
  exact fun k => ⟨some k, rfl, fun _ h => h⟩

/-- The edge of `Δ[0]` is inert over `⟨0⟩`. -/
theorem isInertOver_zeroPt (e : (Δ[0] : SSet.{0}) _⦋1⦌) : IsInertOver zeroPt e :=
  ⟨fun k => k.elim0, isCocartesianEdge_zeroPt e⟩

/-- `K ⟶ Δ⁰`, for a generalized ∞-operad `K` over the constant `⟨0⟩` with a vertex whose
identity is inert, exhibits the initial ∞-operad `{⟨0⟩}` as its assembly: both algebra spaces
are empty or fill every boundary. -/
theorem isAssembly_toInitial {K : SSet.{0}} (hK : IsGeneralizedInfinityOperad (zeroConst K))
    (k₀ : K _⦋0⦌) (hk₀ : IsInertOver (zeroConst K) (K.σ 0 k₀)) :
    GeneralizedInfinityOperad.IsAssembly (O := ⟨K, zeroConst K, hK⟩) (O' := initialOperad)
      (stdSimplex.isTerminalObj₀.from K) := by
  have hγ : IsOperadMap (zeroConst K) zeroPt (stdSimplex.isTerminalObj₀.from K) :=
    ⟨comp_const _ _, fun e _ => isInertOver_zeroPt _⟩
  refine ⟨hγ, fun O'' => ?_⟩
  have hle : Subcomplex.range ((operadAlgebras zeroPt O''.proj).ι ≫
      relativeFunctorSpace.precomp (stdSimplex.isTerminalObj₀.from K) hγ.1 O''.proj) ≤
      operadAlgebras (zeroConst K) O''.proj := by
    refine le_sSup fun s hs => ?_
    obtain ⟨v, rfl⟩ := hs
    intro e _
    change IsInertOver O''.proj ((relativeFunctorSpace.toHom
      ((relativeFunctorSpace.precomp _ hγ.1 O''.proj).app _ v.1)).app _ e)
    rw [toHom_precomp]
    exact prop_of_mem_largestWith v.2 _ (isInertOver_zeroPt _)
  refine ⟨Subcomplex.lift _ hle, Subcomplex.lift_ι _ _, ?_⟩
  by_cases hv : Nonempty ((operadAlgebras zeroPt O''.proj : SSet.{0}) _⦋0⦌)
  · obtain ⟨v₀⟩ := hv
    exact (operadAlgebras_boundaryFilling Δ[0] O'' v₀).isCategoricalEquivalence
      (operadAlgebras_boundaryFilling K O'' ((Subcomplex.lift _ hle).app _ v₀)) _
  · have hX : (operadAlgebras zeroPt O''.proj : SSet.{0}) _⦋0⦌ → False := fun v => hv ⟨v⟩
    have hY : (operadAlgebras (zeroConst K) O''.proj : SSet.{0}) _⦋0⦌ → False := by
      intro w
      have hke : ∀ e : (Δ[0] : SSet.{0}) _⦋1⦌, (SSet.yonedaEquiv.symm k₀).app _ e = K.σ 0 k₀ := by
        intro e
        rw [show e = (Δ[0] : SSet.{0}).σ 0 (yonedaEquiv (𝟙 _)) from pt_ext _ _,
          SSet.σ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
          Equiv.apply_symm_apply]
      refine hv ⟨⟨(relativeFunctorSpace.precomp (SSet.yonedaEquiv.symm k₀) (comp_const _ _)
        O''.proj).app _ w.1, GeneralizedOperadSanity.mem_largestWith_zero _ ?_⟩⟩
      intro e _
      rw [toHom_precomp]
      change IsInertOver O''.proj
        ((relativeFunctorSpace.toHom w.1).app _ ((SSet.yonedaEquiv.symm k₀).app _ e))
      rw [hke]
      exact prop_of_mem_largestWith w.2 _ hk₀
    exact @isCategoricalEquivalence_of_isIso _ _ (Subcomplex.lift _ hle)
      ⟨⟨GeneralizedOperadSanity.homOfNoVertex hY,
        GeneralizedOperadSanity.hom_ext_of_noVertex hX _ _,
        GeneralizedOperadSanity.hom_ext_of_noVertex hY _ _⟩⟩

/-- Horns `Λ[n + 2, i]` in `K(Bool)` fill over `⟨0⟩`. -/
theorem horn_hasLift_boolZero {n : ℕ} {i : Fin (n + 3)}
    (σ : (Λ[n + 2, i] : SSet.{0}) ⟶ boolNerve) (τ : Δ[n + 2] ⟶ finPointedNerve.{0})
    (sq : CommSq σ Λ[n + 2, i].ι (zeroConst boolNerve) τ) : sq.HasLift := by
  have hτ : τ = const (finStarVertex 0) :=
    const_of_sub _ (horn_mem i) τ (sq.w.symm.trans (comp_const _ _))
  exact ⟨⟨⟨const (boolVertex ((σ.app _ (horn.const n i i (op ⦋0⦌))).obj 0).as),
    (comp_const _ _).trans (horn_const σ).symm, by rw [hτ, comp_const]⟩⟩⟩

/-- Every edge of `K(Bool)` is inert over the constant `⟨0⟩`. -/
theorem isInertOver_boolZero (e : boolNerve _⦋1⦌) : IsInertOver (zeroConst boolNerve) e :=
  ⟨fun k => k.elim0, fun _ _ τ _ sq => horn_hasLift_boolZero _ τ sq⟩

/-- `K(Bool) → N(Fin∗)`, constant at `⟨0⟩`, is an inner fibration. -/
theorem innerFibrations_boolZero : innerFibrations (zeroConst boolNerve) := by
  intro _ _ _ hi
  obtain @⟨n, i, _, _⟩ := hi
  exact ⟨fun {_ τ} sq => horn_hasLift_boolZero _ τ sq⟩

/-- A vertex of `a ⊕ c` lies in `a` or in `c`. -/
theorem vertex_factor {a c : AugmentedSimplexCategory} (f : WithInitial.of ⦋0⦌ ⟶ a ⊗ c) :
    (∃ g : WithInitial.of ⦋0⦌ ⟶ a, f = g ≫ inl a c) ∨
      ∃ g : WithInitial.of ⦋0⦌ ⟶ c, f = g ≫ inr a c := by
  induction a using WithInitial.recOn with
  | star =>
    induction c using WithInitial.recOn with
    | star => exact f.elim
    | of c =>
      right
      refine ⟨f, ?_⟩
      rw [show inr WithInitial.star (WithInitial.of c) = 𝟙 _ from rfl]
      exact (Category.comp_id (show WithInitial.of ⦋0⦌ ⟶ WithInitial.of c from f)).symm
  | of a =>
    induction c using WithInitial.recOn with
    | star =>
      left
      refine ⟨f, ?_⟩
      rw [show inl (WithInitial.of a) WithInitial.star = 𝟙 _ from rfl]
      exact (Category.comp_id (show WithInitial.of ⦋0⦌ ⟶ WithInitial.of a from f)).symm
    | of c =>
      change ⦋0⦌ ⟶ tensorObjOf a c at f
      by_cases hi : (f.toOrderHom 0).val < a.len + 1
      · left
        refine ⟨(SimplexCategory.const ⦋0⦌ a ⟨_, hi⟩ : ⦋0⦌ ⟶ a), ?_⟩
        change f = SimplexCategory.const _ _ _ ≫ inl' a c
        ext j : 3
        fin_cases j
        rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_eval]
        ext
        simp
      · right
        have hi' : (f.toOrderHom 0).val - (a.len + 1) < c.len + 1 := by
          have := (f.toOrderHom 0).isLt
          simp only [SimplexCategory.len_mk] at this
          omega
        refine ⟨(SimplexCategory.const ⦋0⦌ c ⟨_, hi'⟩ : ⦋0⦌ ⟶ c), ?_⟩
        change f = SimplexCategory.const _ _ _ ≫ inr' a c
        ext j : 3
        fin_cases j
        rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inr'_eval]
        ext
        simp
        omega

open Augmented

/-- The face of a join simplex `(x, y)` opposite the right part lies in the left factor
(as in `…Algebra.ModuleOperad.Sanity`). -/
lemma presheafJoin_map_inl (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (presheafJoin.obj (X, Y)).map (inl a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (presheafJoinInl X Y (Y.map (WithInitial.starInitial.to b).op y)).app (op a) x := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    ((𝟙 (op a), (WithInitial.starInitial.to b).op) : (op a, op b) ⟶ (op a, 𝟙_ _))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [presheafJoinInl] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- The face of a join simplex `(x, y)` opposite the left part lies in the right factor
(as in `…Algebra.ModuleOperad.Sanity`). -/
lemma presheafJoin_map_inr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (presheafJoin.obj (X, Y)).map (inr a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (presheafJoinInr X Y (X.map (WithInitial.starInitial.to a).op x)).app (op b) y := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    (((WithInitial.starInitial.to a).op, 𝟙 (op b)) : (op a, op b) ⟶ (𝟙_ _, op b))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [presheafJoinInr] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- The vertex `(x, ∗)` of `K ⋆ L`. -/
noncomputable def joinInl (K L : SSet.{0}) (x : K _⦋0⦌) : (join.obj (K, L)) _⦋0⦌ :=
  (presheafJoinInl (trivAugmentationPresheaf K) (trivAugmentationPresheaf L)
    (trivAugmentationPt L)).app (op (WithInitial.of ⦋0⦌)) x

/-- The vertex `(∗, y)` of `K ⋆ L`. -/
noncomputable def joinInr (K L : SSet.{0}) (y : L _⦋0⦌) : (join.obj (K, L)) _⦋0⦌ :=
  (presheafJoinInr (trivAugmentationPresheaf K) (trivAugmentationPresheaf L)
    (trivAugmentationPt K)).app (op (WithInitial.of ⦋0⦌)) y

/-- Every vertex of `K ⋆ L` is a vertex `(x, ∗)` or `(∗, y)`: the join is a pointwise
left Kan extension, and a vertex of `a ⊕ c` lies in `a` or in `c`. -/
theorem join_vertex (K L : SSet.{0}) (v : (join.obj (K, L)) _⦋0⦌) :
    (∃ x, v = joinInl K L x) ∨ ∃ y, v = joinInr K L y := by
  let X := trivAugmentationPresheaf K
  let Y := trivAugmentationPresheaf L
  let F := (externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ
    Type).obj (X, Y)
  have hpw := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F := F) _
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app F)
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective _ (hpw (op (WithInitial.of ⦋0⦌))) v
  obtain ⟨⟨⟨a⟩, ⟨c⟩⟩, ⟨⟨⟩⟩, f⟩ := j
  obtain ⟨x, y⟩ := z
  change (presheafJoin.obj (X, Y)).map f (((tensor _).lanUnit.app F).app (op a, op c)
    ((x, y) : X.obj (op a) × Y.obj (op c))) = v at hz
  rcases vertex_factor f.unop with ⟨g, hg⟩ | ⟨g, hg⟩
  · left
    refine ⟨X.map g.op x, ?_⟩
    rw [← hz, show f = (inl a c).op ≫ g.op from Quiver.Hom.unop_inj hg]
    erw [Functor.map_comp_apply, presheafJoin_map_inl, ← NatTrans.naturality_apply]
    have hp : Y.map (WithInitial.starInitial.to c).op y = trivAugmentationPt L :=
      (inferInstance : Subsingleton ((trivAugmentationPresheaf L).obj (𝟙_ _))).elim _ _
    erw [hp]
    rfl
  · right
    refine ⟨Y.map g.op y, ?_⟩
    rw [← hz, show f = (inr a c).op ≫ g.op from Quiver.Hom.unop_inj hg]
    erw [Functor.map_comp_apply, presheafJoin_map_inr, ← NatTrans.naturality_apply]
    have hp : X.map (WithInitial.starInitial.to a).op x = trivAugmentationPt K :=
      (inferInstance : Subsingleton ((trivAugmentationPresheaf K).obj (𝟙_ _))).elim _ _
    erw [hp]
    rfl

/-- `(x, ∗)` is natural in the factors (as `leftConeIncl` is, in `…SimplicialSet.Cone`). -/
theorem presheafJoinInl_naturality {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type} (φ : X ⟶ X')
    (ψ : Y ⟶ Y') (y : Y.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
    (y' : Y'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (hy : ψ.app _ y = y') :
    φ ≫ presheafJoinInl X' Y' y' =
      presheafJoinInl X Y y ≫ presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
  subst hy
  ext a x
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
      ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (a, 𝟙_ _)))
  dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
    externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
    Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    TypeCat.Fun.toFun_apply] at h ⊢
  erw [NatTrans.naturality_apply]
  exact congrArg _ h

/-- `(∗, y)` is natural in the factors. -/
theorem presheafJoinInr_naturality {X X' Y Y' : AugmentedSimplexCategoryᵒᵖ ⥤ Type} (φ : X ⟶ X')
    (ψ : Y ⟶ Y') (x : X.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ))
    (x' : X'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ)) (hx : φ.app _ x = x') :
    ψ ≫ presheafJoinInr X' Y' x' =
      presheafJoinInr X Y x ≫ presheafJoin.map ((φ, ψ) : (X, Y) ⟶ (X', Y')) := by
  subst hx
  ext b y
  have h := congrArg (fun t ↦ t (x, y)) (congrArg ConcreteCategory.hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality
      ((externalProductBifunctor _ _ _).map ((φ, ψ) : (X, Y) ⟶ (X', Y')))) (𝟙_ _, b)))
  dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, tensor_obj, Functor.id_obj,
    externalProductBifunctor_obj_obj, Functor.id_map, NatTrans.comp_app, types_comp_apply,
    Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
    TypeCat.Fun.toFun_apply] at h ⊢
  erw [NatTrans.naturality_apply]
  exact congrArg _ h

/-- `f ⋆ g` takes `(x, ∗)` to `(f x, ∗)`. -/
theorem join_map_joinInl {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (x : K _⦋0⦌) :
    (join.map ((f, g) : (K, L) ⟶ (K', L'))).app _ (joinInl K L x) =
      joinInl K' L' (f.app _ x) :=
  (congrArg (fun φ => φ.app (op (WithInitial.of ⦋0⦌)) x)
    (presheafJoinInl_naturality (trivAugmentationPresheafMap f) (trivAugmentationPresheafMap g)
      (trivAugmentationPt L) (trivAugmentationPt L') (Subsingleton.elim _ _))).symm

/-- `f ⋆ g` takes `(∗, y)` to `(∗, g y)`. -/
theorem join_map_joinInr {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (y : L _⦋0⦌) :
    (join.map ((f, g) : (K, L) ⟶ (K', L'))).app _ (joinInr K L y) =
      joinInr K' L' (g.app _ y) :=
  (congrArg (fun φ => φ.app (op (WithInitial.of ⦋0⦌)) y)
    (presheafJoinInr_naturality (trivAugmentationPresheafMap f) (trivAugmentationPresheafMap g)
      (trivAugmentationPt K) (trivAugmentationPt K') (Subsingleton.elim _ _))).symm

/-- `d¹ : Δ⁰ → Δ¹` is the left summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_one_eq_inl : inclusion.map (SimplexCategory.δ (1 : Fin 2)) =
    inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inl' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inl'_eval]
  rfl

/-- `d⁰ : Δ⁰ → Δ¹` is the right summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_zero_eq_inr : inclusion.map (SimplexCategory.δ (0 : Fin 2)) =
    inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inr' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inr'_eval]
  rfl

/-- The cone point of `K^◁` is joined to every vertex of `K` by an edge (as in
`…Algebra.ModuleOperad.Sanity`). -/
theorem leftCone_edge_from_point (K : SSet.{0}) (v : K _⦋0⦌) :
    ∃ ε : (leftCone K) _⦋1⦌, (leftCone K).δ 1 ε = yonedaEquiv (leftConePoint.app K) ∧
      (leftCone K).δ 0 ε = (leftConeIncl.app K).app _ v := by
  refine ⟨((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
    (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf K))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌))
      ((yonedaEquiv (𝟙 _), v) : Δ[0] _⦋0⦌ × K _⦋0⦌), ?_, ?_⟩
  · change (presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 1)).op _ = _
    rw [δ_one_eq_inl]
    refine (presheafJoin_map_inl (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (presheafJoinInl (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPresheaf K) p).app (op (WithInitial.of ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0])))
      (Subsingleton.elim _ _)
  · change (presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 0)).op _ = _
    rw [δ_zero_eq_inr]
    refine (presheafJoin_map_inr (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (presheafJoinInr (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPresheaf K) p).app (op (WithInitial.of ⦋0⦌)) v)
      (Subsingleton.elim _ _)

/-- An inert pullback square whose horn lies over `⟨0⟩` is constant at `⟨0⟩`: an `i` in
`⟨m⟩°` at the cone point would survive to some `⟨0⟩°`. -/
theorem inertSquare_const (d : leftCone (Λ[2, 2] : SSet.{0}) ⟶ finPointedNerve.{0})
    (hd : IsInertPullbackSquare d)
    (hv : ∀ v : (Λ[2, 2] : SSet.{0}) _⦋0⦌,
      d.app _ ((leftConeIncl.app (Λ[2, 2] : SSet.{0})).app _ v) = finStarVertex 0) :
    d = const (finStarVertex 0) := by
  have hpt : d.app _ (yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{0}))) =
      finStarVertex 0 := by
    let w : Fin 3 → (Λ[2, 2] : SSet.{0}) _⦋0⦌ := fun k => horn.const 0 2 k (op ⦋0⦌)
    have hw : ∀ k, (w k).1 = stdSimplex.obj₀Equiv.symm k := fun k =>
      stdSimplex.obj₀Equiv.{0}.injective (stdSimplex.obj₀Equiv.{0}.apply_symm_apply k).symm
    choose e he1 he0 using fun k => leftCone_edge_from_point (Λ[2, 2] : SSet.{0}) (w k)
    have hr : ∀ k, (show ℕ from (d.app _ (e k)).down.right) = 0 := fun k =>
      congrArg (fun x => (show ℕ from x.down.left))
        ((δ_naturality_apply d 0 (e k)).symm.trans ((he0 k) ▸ hv (w k)))
    have hl : ∀ k, (d.app _ (e k)).down.left =
        (d.app _ (yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{0})))).down.left := fun k =>
      congrArg (fun x => x.down.left)
        ((δ_naturality_apply d 1 (e k)).symm.trans (congrArg _ (he1 k)))
    apply ULift.ext
    apply ComposableArrows.ext₀
    by_contra hne
    have hpos : 0 < (show ℕ from (d.app _ (e 0)).down.left) := by
      rw [hl 0]
      exact Nat.pos_of_ne_zero hne
    have key : ∀ k, ¬ ∃ h : 0 < (show ℕ from (d.app _ (e k)).down.left),
        ((d.app _ (e k)).down.hom.hom.toFun (some ⟨0, h⟩)).isSome := by
      rintro k ⟨_, hs⟩
      obtain ⟨j, -⟩ := Option.isSome_iff_exists.1 hs
      exact (Fin.cast (hr k) j).elim0
    exact ((hd.2 w e (fun k => ⟨hw k, he1 k, he0 k⟩) 0 hpos).1).elim (key 0) (key 1)
  refine const_of_vertices d fun v => ?_
  rcases join_vertex Δ[0] (Λ[2, 2] : SSet.{0}) v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [show x = SSet.yonedaEquiv (𝟙 Δ[0]) from pt_ext _ _]
    exact hpt
  · exact hv y

/-- `K(Bool) → N(Fin∗)` constant at `⟨0⟩` (two objects over `⟨0⟩`, no edge between them, empty
over every `⟨n⟩`, `n > 0`) is a generalized ∞-operad: inert squares over it are constant at
`⟨0⟩` (`inertSquare_const`), and so is every `Δ^{m+1} ⋆ Λ²₂ → N(Fin∗)` below one
(`join_vertex`). -/
theorem boolZero_isGeneralized : IsGeneralizedInfinityOperad (zeroConst boolNerve) := by
  refine ⟨innerFibrations_boolZero, ?_, ?_, ?_⟩
  · intro x g hg hx
    exact ⟨boolNerve.σ 0 x, composableArrows_ext rfl, (edge_eq_of_src hg hx).symm,
      (isInertOver_boolZero _).2⟩
  · intro c₀ d hd _ h
    have hd0 := inertSquare_const d hd fun v =>
      (congrArg (fun φ => φ.app _ v) (h.trans (comp_const _ _)) :)
    obtain ⟨b, hb⟩ : ∃ b, c₀ = const (boolVertex b) := ⟨_, horn_const (n := 0) c₀⟩
    exact ⟨const (boolVertex b), (comp_const _ _).trans hb.symm,
      (comp_const _ _).trans hd0.symm,
      fun _ => isInertOver_boolZero _⟩
  · intro c _ _ m σ τ v _ _ hτ
    obtain ⟨b, hb⟩ := join_const (yonedaEquiv v) (horn.const 0 2 2 (op ⦋0⦌))
      (leftConePoint.app (Λ[2, 2] : SSet.{0}) ≫
        join.map (X := (Δ[0], (Λ[2, 2] : SSet.{0}))) (Y := (_, _)) (v, 𝟙 _)) σ
    have hj : ∀ u, τ.app _ ((join.map (X := (_, (Λ[2, 2] : SSet.{0}))) (Y := (Δ[m + 1], _))
        (∂Δ[m + 1].ι, 𝟙 _)).app _ u) = finStarVertex 0 :=
      fun u => congrArg (fun φ => φ.app (op ⦋0⦌) u) (hτ.trans (comp_const _ _))
    have hτ0 : τ = const (finStarVertex 0) := const_of_vertices τ fun w => by
      rcases join_vertex _ _ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact (congrArg (fun u => τ.app _ u)
          (join_map_joinInl (∂Δ[m + 1].ι) (𝟙 _) ⟨x, boundary_mem x⟩)).symm.trans (hj _)
      · exact (congrArg (fun u => τ.app _ u)
          (join_map_joinInr (∂Δ[m + 1].ι) (𝟙 _) y)).symm.trans (hj _)
    exact ⟨const (boolVertex b), (comp_const _ _).trans hb.symm, (comp_const _ _).trans hτ0.symm⟩

/-- The generalized ∞-operad `K(Bool) → N(Fin∗)`, constant at `⟨0⟩`: the `Disc Bool`-family of
initial ∞-operads (HA Example 2.3.2.11 with `O^⊗ = {⟨0⟩}`), not an ∞-operad. -/
def boolZero : GeneralizedInfinityOperad.{0} :=
  ⟨boolNerve, zeroConst boolNerve, boolZero_isGeneralized⟩

open GeneralizedOperadSanity in
/-- `K(Bool) → N(Fin∗)`, constant at `⟨0⟩`, is not an ∞-operad: its objects `true` and `false`
over `⟨0⟩` are not joined by an edge, so `true` is not `p`-final. -/
theorem boolZero_not_isInfinityOperad : ¬ IsInfinityOperad (zeroConst boolNerve) := by
  intro h
  let x : boolNerve _⦋0⦌ := boolVertex true
  let y : boolNerve _⦋0⦌ := boolVertex false
  obtain ⟨ω, hω, -⟩ := h.2.2.1 0 x Fin.elim0 rfl (fun i => i.elim0) 0 (boundaryOneDesc y x)
    Fin.elim0 (const (finStarVertex 0)) Fin.elim0
    (fun v hv => by
      rw [show v = bdVertex 1 from Subtype.ext hv]
      exact boundaryOneDesc_one _ _)
    (fun i => i.elim0) (fun i => i.elim0)
    ((comp_const _ _).trans (comp_const _ _).symm)
    (fun i => i.elim0) (fun i => i.elim0)
  have h0 : boolNerve.δ 1 (yonedaEquiv ω) = y := by
    rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 0)) hω).trans (boundaryOneDesc_zero y x)
  have h1 : boolNerve.δ 0 (yonedaEquiv ω) = x := by
    rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (congrArg (fun φ => φ.app _ (bdVertex 1)) hω).trans (boundaryOneDesc_one y x)
  have := edge_obj (𝟙 boolNerve) (yonedaEquiv ω)
  erw [h0, h1] at this
  exact Bool.noConfusion (congrArg Discrete.as this)

/-- The assembly `K(Bool) → {⟨0⟩}` of the `Disc Bool`-family of initial ∞-operads (HA Definition
2.3.3.1): the initial ∞-operad `{⟨0⟩}` (`initialOperad`) and the map collapsing the two objects,
restriction along which is an equivalence `Alg_{{⟨0⟩}}(O'') → Alg_{boolZero}(O'')` for every
∞-operad `O''^⊗` (both sides are empty or have every boundary filled, `isAssembly_toInitial`).
The source is a generalized ∞-operad that is not an ∞-operad (`boolZero_not_isInfinityOperad`).
-/
def boolAssembly : GeneralizedInfinityOperad.Assembly boolZero where
  target := initialOperad
  map := stdSimplex.isTerminalObj₀.from boolNerve
  isAssembly :=
    isAssembly_toInitial boolZero_isGeneralized (boolVertex true) (isInertOver_boolZero _)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Generalized
