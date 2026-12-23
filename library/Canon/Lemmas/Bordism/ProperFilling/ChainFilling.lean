/-
Fillings of closed bordisms that represent a given chain, and their gluing.
-/
import Canon.Lemmas.Bordism.PieceFundamentalCycle
import Canon.Lemmas.Supplements.FilledBordism.GluedBounding

/-!
# Fillings that represent a chain

Let a closed manifold, glued from bordisms, be mapped to a space in which its fundamental cycle
bounds a chain.  A filling is a manifold with this boundary to which the map extends and whose
fundamental chain represents the given chain.  Fillings of two closed manifolds with a common piece
are glued along this piece.

## Main definitions

* `BordismB.ChainFilling K φ y b`: the fillings.

## Main results

* `BordismB.ChainFilling.exists_glue`: the gluing.
-/

open Set Function AlgebraicTopology
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}

/-- The inclusion of the boundary of a bounding manifold. -/
def Bounding.boundaryMap (A : Bounding I P o) : C(P, A.carrier) :=
  ⟨fun x => A.collar (halfLineMk 0, x),
    A.isLocalDiffeomorph_collar.contMDiff.continuous.comp (Continuous.prodMk_right _)⟩

end Bounding

section Desc

variable {A B Z T : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
  [CompactSpace B] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace T]

/-- Maps of two compact parts that cover a space are glued if they agree on the common points. -/
theorem exists_continuousMap_of_cover (j₁ : C(A, Z)) (j₂ : C(B, Z))
    (hj₁ : Injective j₁) (hj₂ : Injective j₂) (hcov : range j₁ ∪ range j₂ = univ) (f : C(A, T))
    (g : C(B, T)) (hfg : ∀ a b, j₁ a = j₂ b → f a = g b) :
    ∃ F : C(Z, T), (∀ a, F (j₁ a) = f a) ∧ ∀ b, F (j₂ b) = g b := by
  let q : C(A ⊕ B, Z) := ⟨Sum.elim j₁ j₂, j₁.continuous.sumElim j₂.continuous⟩
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    fun z => by
      rcases hcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩]
  let p : C(A ⊕ B, T) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have hp : FactorsThrough p q := by
    rintro (a | b) (a' | b') h
    · exact congrArg f (hj₁ h)
    · exact hfg a b' h
    · exact (hfg a' b h.symm).symm
    · exact congrArg g (hj₂ h)
  have hF : ∀ x, hq.lift p hp (q x) = p x := DFunLike.congr_fun (hq.lift_comp p hp)
  exact ⟨hq.lift p hp, fun a => hF (.inl a), fun b => hF (.inr b)⟩

end Desc

variable {m : ℕ} {T : Type} [TopologicalSpace T] {L M N Q : ClosedOrientedManifold m}

/-- A **filling** of the closed bordism `K` with the map `φ` to `T`: a manifold with the boundary
`K` to which the map extends.  It has a fundamental chain `cycle` with boundary `y`, whose image
represents the chain `b`. -/
structure ChainFilling (K : BordismB L N) (φ : C(K.carrier, T))
    (y : singularChain K.carrier (m + 1)) (b : singularChain T (m + 2)) where
  /-- The manifold. -/
  bounding : Bounding (𝓡∂ (m + 1)) K.carrier K.orientation
  /-- The extension of the map. -/
  map : C(bounding.carrier, T)
  map_boundaryMap : ∀ x, map (bounding.boundaryMap x) = φ x
  /-- The fundamental chain. -/
  cycle : singularChain bounding.carrier (m + 2)
  isFundamentalCycle_cycle : Manifold.IsFundamentalCycle bounding.orientation cycle
  boundary_cycle : singularChainBoundary bounding.carrier (m + 2) cycle =
    singularChainPush (m + 1) bounding.boundaryMap y
  /-- The chain whose boundary is the difference between the image and the given chain. -/
  error : singularChain T (m + 3)
  boundary_error : singularChainBoundary T (m + 3) error = singularChainPush (m + 2) map cycle - b

namespace ChainFilling

variable [IsEmpty L.carrier] [IsEmpty N.carrier] [IsEmpty Q.carrier] {X : BordismB L M}
  {Y : BordismB N M} {X' : BordismB M Q} {K : BordismB L N} {K' : BordismB N Q} {P : BordismB L Q}
  {a : C(X.carrier, K.carrier)} {b : C(Y.carrier, K.carrier)} {b' : C(Y.carrier, K'.carrier)}
  {a' : C(X'.carrier, K'.carrier)} {u : C(X.carrier, P.carrier)} {v : C(X'.carrier, P.carrier)}
  {φ : C(K.carrier, T)} {φ' : C(K'.carrier, T)} {ψ : C(P.carrier, T)}

/-- **Fillings are glued along a common piece.** -/
theorem exists_glue (h : IsGluing X Y.reverse K a b) (h' : IsGluing Y X' K' b' a')
    (hP : IsGluing X X' P u v) (hu : ∀ x, ψ (u x) = φ (a x)) (hv : ∀ x, ψ (v x) = φ' (a' x))
    (hφ : ∀ y, φ (b y) = φ' (b' y)) {x : singularChain X.carrier (m + 1)}
    {y : singularChain Y.carrier (m + 1)} {x' : singularChain X'.carrier (m + 1)}
    {z : singularChain P.carrier (m + 1)}
    (hz : singularChainPush (m + 1) u x + singularChainPush (m + 1) v x' = z)
    {β β' γ : singularChain T (m + 2)} (hγ : β + β' = γ)
    (A : ChainFilling K φ (singularChainPush (m + 1) a x - singularChainPush (m + 1) b y) β)
    (B : ChainFilling K' φ' (singularChainPush (m + 1) b' y + singularChainPush (m + 1) a' x') β') :
    ∃ (Z : ChainFilling P ψ z γ) (k : C(A.bounding.carrier, Z.bounding.carrier))
      (k' : C(B.bounding.carrier, Z.bounding.carrier)),
      IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) (A.bounding.collar ∘ Prod.map id b)
        (B.bounding.collar ∘ Prod.map id b') A.bounding.orientation B.bounding.orientation
        Z.bounding.orientation k k' ∧
      (∀ x, Z.bounding.boundaryMap (u x) = k (A.bounding.boundaryMap (a x))) ∧
      (∀ x, Z.bounding.boundaryMap (v x) = k' (B.bounding.boundaryMap (a' x))) ∧
      (∀ p, Z.map (k p) = A.map p) ∧ (∀ p, Z.map (k' p) = B.map p) ∧
      Z.cycle = singularChainPush (m + 2) k A.cycle + singularChainPush (m + 2) k' B.cycle ∧
      Z.error = A.error + B.error := by
  subst hz hγ
  obtain ⟨Z, k, k', hk, hZu, hZv⟩ :=
    Supplements.exists_glued_bounding h h' hP A.bounding B.bounding
  let k₁ : C(A.bounding.carrier, Z.carrier) := ⟨k, hk.1.1⟩
  let k₂ : C(B.bounding.carrier, Z.carrier) := ⟨k', hk.1.2⟩
  have hseam : ∀ y, k₁ (A.bounding.boundaryMap (b y)) = k₂ (B.bounding.boundaryMap (b' y)) :=
    fun y => (hk.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
  -- the map
  obtain ⟨F, hFA, hFB⟩ := exists_continuousMap_of_cover k₁ k₂ hk.2.1.1 hk.2.1.2 hk.2.2.1.1
    A.map B.map fun p q hpq => by
      obtain ⟨y, rfl, rfl⟩ := (hk.2.2.1.2 p q).1 hpq
      exact (A.map_boundaryMap _).trans ((hφ y).trans (B.map_boundaryMap _).symm)
  -- the boundary of the chain
  have hbd : singularChainBoundary Z.carrier (m + 2) (singularChainPush (m + 2) k₁ A.cycle +
      singularChainPush (m + 2) k₂ B.cycle) = singularChainPush (m + 1) Z.boundaryMap
        (singularChainPush (m + 1) u x + singularChainPush (m + 1) v x') := by
    have hu' : k₁.comp (A.bounding.boundaryMap.comp a) = Z.boundaryMap.comp u :=
      ContinuousMap.ext fun x => (hZu x).symm
    have hv' : k₂.comp (B.bounding.boundaryMap.comp a') = Z.boundaryMap.comp v :=
      ContinuousMap.ext fun x => (hZv x).symm
    have hb' : k₁.comp (A.bounding.boundaryMap.comp b) = k₂.comp (B.bounding.boundaryMap.comp b') :=
      ContinuousMap.ext hseam
    have e₁ := (singularChainBoundary_singularChainPush (m + 2) k₁ A.cycle).trans
      (congrArg (singularChainPush (m + 1) k₁) A.boundary_cycle)
    have e₂ := (singularChainBoundary_singularChainPush (m + 2) k₂ B.cycle).trans
      (congrArg (singularChainPush (m + 1) k₂) B.boundary_cycle)
    rw [map_add, e₁, e₂]
    simp only [map_add, map_sub, ← singularChainPush_comp, hu', hv', hb']
    abel
  refine ⟨⟨Z, F, ?_, singularChainPush (m + 2) k₁ A.cycle + singularChainPush (m + 2) k₂ B.cycle,
    ?_, hbd, A.error + B.error, ?_⟩, k₁, k₂, hk, hZu, hZv, hFA, hFB, rfl, rfl⟩
  · intro p
    rcases hP.range_union.ge (mem_univ p) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (congrArg F (hZu x)).trans ((hFA _).trans ((A.map_boundaryMap _).trans (hu x).symm))
    · exact (congrArg F (hZv x)).trans ((hFB _).trans ((B.map_boundaryMap _).trans (hv x).symm))
  · refine hk.isFundamentalCycle ?_ ?_ A.isFundamentalCycle_cycle B.isFundamentalCycle_cycle ?_
    · exact A.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
        (continuous_id.prodMap b.continuous)
    · exact A.bounding.injective_collar.comp (injective_id.prodMap h.injective_right)
    · refine hbd.symm ▸ singularChainPush_mem_singularChainsIn_of_forall (m + 1) _ (fun p => ?_) _
      rw [Z.boundary_eq]
      exact ⟨(halfLineMk 0, p), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  · have e₁ : F.comp k₁ = A.map := ContinuousMap.ext hFA
    have e₂ : F.comp k₂ = B.map := ContinuousMap.ext hFB
    rw [map_add, map_add, A.boundary_error, B.boundary_error, ← singularChainPush_comp,
      ← singularChainPush_comp, e₁, e₂]
    abel

end ChainFilling

end BordismB
