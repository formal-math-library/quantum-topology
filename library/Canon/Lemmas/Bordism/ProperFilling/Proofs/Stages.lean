/-
Compact stages of a filling of a manifold that need not be compact.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.ProperFilling.ChainFilling
import Canon.Lemmas.Bordism.ProperFilling.Exhaustion
import Canon.Lemmas.Bordism.ProperFilling.Proofs.SubsetFilling
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains

/-!
# Stages of a proper filling

Let `f` be a proper map of an oriented manifold, exhausted by compact parts, and let the image of
its fundamental cycle bound a locally finite chain `b` of the target.  The boundary of every part is
closed by a wall, which the map sends off a large compact set.  The closed manifolds have fillings
that represent larger and larger parts of `b`, and each filling is contained in the next.

## Main definitions

* `BordismB.Exhaustion.Wall`: the walls.
* `BordismB.Exhaustion.Wall.Stage`: the fillings of the closed parts.
* `BordismB.Exhaustion.Wall.IsNext`: one filling continues another.

## Main results

* `BordismB.Exhaustion.nonempty_wall`, `BordismB.Exhaustion.Wall.exists_stages`.
-/

open Set Function AlgebraicTopology
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.Exhaustion

variable {m : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) N] [IsManifold (𝓡 (m + 1 + 1)) ∞ N]
  {o : Manifold.Orientation (𝓡 (m + 1 + 1)) N} {X : Type} [TopologicalSpace X] {f : C(N, X)}
  {K : ℕ → Set X} (D : Exhaustion o fun n => f ⁻¹' K n) (B : ℕ → singularChain X (m + 1 + 2))

/-- A **wall** at the `n`-th level of the exhaustion: a manifold that bounds the level, with an
extension of the map to the complement of `K n`.  There it represents, with a fundamental chain,
the part of the boundary of the chain `B n` that the `n`-th part of the manifold leaves out. -/
structure Wall (n : ℕ) where
  /-- The manifold. -/
  bordism : BordismB (ClosedOrientedManifold.empty (m + 1)) (D.level n)
  /-- The extension of the map. -/
  map : C(bordism.carrier, X)
  map_notMem : ∀ p, map p ∉ K n
  map_outEnd : ∀ y, map (bordism.outEnd y) = f (D.incl n ((D.part n).outEnd y))
  /-- The fundamental chain. -/
  cycle : singularChain bordism.carrier (m + 1 + 1)
  isFundamentalCycle_cycle : Manifold.IsFundamentalCycle bordism.orientation cycle
  boundary_cycle : singularChainBoundary bordism.carrier (m + 1 + 1) cycle =
    singularChainPush (m + 1) bordism.outEnd (D.levelCycle n)
  /-- The chain by which `B n` is changed. -/
  error : singularChain X (m + 1 + 2)
  error_mem : error ∈ singularChainsIn X (K n)ᶜ (m + 1 + 2)
  boundary_error : singularChainBoundary X (m + 1 + 2) (B n - error) =
    singularChainPush (m + 1 + 1) (f.comp (D.incl n)) (D.partCycle n) -
      singularChainPush (m + 1 + 1) map cycle

/-- **Walls exist.** -/
theorem nonempty_wall (hm : m + 1 ≤ 3) {n : ℕ}
    (hB : succBoundary X (m + 1 + 1) (B n) - singularChainPush (m + 1 + 1) (f.comp (D.incl n))
      (D.partCycle n) ∈ singularChainsIn X (K n)ᶜ (m + 1 + 1)) : Nonempty (D.Wall B n) := by
  obtain ⟨W, F, w, e, hF, hFS, hw, hwb, he, heb⟩ := exists_bordism_mem hm
    ((f.comp (D.incl n)).comp (D.part n).outEnd) (U := (K n)ᶜ)
    (fun y => D.incl_outEnd_notMem n y) (D.isFundamentalCycle_level n) (neg_mem hB) (by
      have h1 : singularChainBoundary X (m + 1 + 1) (singularChainPush (m + 1 + 1)
          (f.comp (D.incl n)) (D.partCycle n)) = singularChainPush (m + 1)
            ((f.comp (D.incl n)).comp (D.part n).outEnd) (D.levelCycle n) :=
        (singularChainBoundary_singularChainPush (m + 1 + 1) (f.comp (D.incl n))
          (D.partCycle n)).trans ((congrArg _ (D.boundary_part n)).trans
            (singularChainPush_comp (m + 1) _ _ _).symm)
      have h2 : singularChainBoundary X (m + 1 + 1) (succBoundary X (m + 1 + 1) (B n)) = 0 :=
        singularChainBoundary_singularChainBoundary (m + 1) (B n)
      rw [map_neg, map_sub, h1, h2, zero_sub, neg_neg])
  refine ⟨⟨W, F, hF, fun y => DFunLike.congr_fun hFS y, w, hw, hwb, e, he, ?_⟩⟩
  rw [map_sub, heb]
  show succBoundary X (m + 1 + 1) (B n) - _ = _
  abel

variable {D B} {n : ℕ}

namespace Wall

section Closed

variable (V : D.Wall B n)

/-- The `n`-th part of the exhaustion, closed by the wall. -/
def closed :
    BordismB (ClosedOrientedManifold.empty (m + 1)) (ClosedOrientedManifold.empty (m + 1)) :=
  glue (D.part n) V.bordism.reverse

/-- The inclusion of the part. -/
def partIncl : C((D.part n).carrier, V.closed.carrier) :=
  ⟨_, continuous_glueInl (D.part n) V.bordism.reverse⟩

/-- The inclusion of the wall. -/
def wallIncl : C(V.bordism.carrier, V.closed.carrier) :=
  ⟨_, continuous_glueInr (D.part n) V.bordism.reverse⟩

theorem isGluing_closed :
    IsGluing (D.part n) V.bordism.reverse V.closed V.partIncl V.wallIncl :=
  isGluing_glue _ _

theorem outEnd_compat (y : (D.level n).carrier) :
    (f ∘ D.incl n) ((D.part n).outCollar (halfLineMk 0, y)) =
      V.map (V.bordism.reverse.inCollar (halfLineMk 0, y)) :=
  (V.map_outEnd y).symm

/-- The map of the closed manifold. -/
def closedMap : C(V.closed.carrier, X) :=
  ⟨V.isGluing_closed.desc (f ∘ D.incl n) V.map, V.isGluing_closed.continuous_desc V.outEnd_compat
    (f.continuous.comp (D.incl n).continuous) V.map.continuous⟩

theorem closedMap_partIncl (w : (D.part n).carrier) :
    V.closedMap (V.partIncl w) = f (D.incl n w) :=
  V.isGluing_closed.desc_left _ _ w

theorem closedMap_wallIncl (w : V.bordism.carrier) : V.closedMap (V.wallIncl w) = V.map w :=
  V.isGluing_closed.desc_right V.outEnd_compat w

/-- The **stages**: the fillings of the parts closed by the walls. -/
abbrev Stage : Type _ :=
  ChainFilling V.closed V.closedMap (singularChainPush (m + 1 + 1) V.partIncl (D.partCycle n) -
    singularChainPush (m + 1 + 1) V.wallIncl V.cycle) (B n - V.error)

end Closed

/-- **The added part is filled off `K n`.**  The bordism between two levels, closed by the walls at
both, has a filling that represents the difference of the chains. -/
theorem exists_slabFilling (hm : m + 1 + 1 ≤ 3) (V : D.Wall B n) (V' : D.Wall B (n + 1))
    (hK : K n ⊆ K (n + 1)) (hB : B (n + 1) - B n ∈ singularChainsIn X (K n)ᶜ (m + 1 + 2)) :
    ∃ (T : BordismB (D.level n) (ClosedOrientedManifold.empty (m + 1)))
      (l : C((D.slab n).carrier, T.carrier)) (l' : C(V'.bordism.carrier, T.carrier))
      (L : BordismB (ClosedOrientedManifold.empty (m + 1)) (ClosedOrientedManifold.empty (m + 1)))
      (b : C(V.bordism.carrier, L.carrier)) (a : C(T.carrier, L.carrier)) (φ : C(L.carrier, X))
      (G : ChainFilling L φ (singularChainPush (m + 1 + 1) b V.cycle +
        singularChainPush (m + 1 + 1) a (singularChainPush (m + 1 + 1) l (D.slabCycle n) -
          singularChainPush (m + 1 + 1) l' V'.cycle)) (B (n + 1) - V'.error - (B n - V.error))),
      IsGluing (D.slab n) V'.bordism.reverse T l l' ∧ IsGluing V.bordism T L b a ∧
      (∀ w, φ (b w) = V.map w) ∧ (∀ w, φ (a (l w)) = f (D.incl (n + 1) (D.right n w))) ∧
      (∀ w, φ (a (l' w)) = V'.map w) ∧ (∀ p, G.map p ∉ K n) ∧
      G.error ∈ singularChainsIn X (K n)ᶜ (m + 1 + 3) := by
  have hl := isGluing_glue (D.slab n) V'.bordism.reverse
  set T := glue (D.slab n) V'.bordism.reverse
  have hg := isGluing_glue V.bordism T
  set L := glue V.bordism T
  let l : C((D.slab n).carrier, T.carrier) := ⟨_, hl.continuous_left⟩
  let l' : C(V'.bordism.carrier, T.carrier) := ⟨_, hl.continuous_right⟩
  let b : C(V.bordism.carrier, L.carrier) := ⟨_, hg.continuous_left⟩
  let a : C(T.carrier, L.carrier) := ⟨_, hg.continuous_right⟩
  have h1 : ∀ y, (f ∘ D.incl (n + 1) ∘ D.right n) ((D.slab n).outCollar (halfLineMk 0, y)) =
      V'.map (V'.bordism.reverse.inCollar (halfLineMk 0, y)) := fun y =>
    (congrArg (f ∘ D.incl (n + 1)) ((D.isGluing n).outCollar_zero y)).trans (V'.map_outEnd y).symm
  let τ : C(T.carrier, X) := ⟨hl.desc (f ∘ D.incl (n + 1) ∘ D.right n) V'.map,
    hl.continuous_desc h1 (f.continuous.comp ((D.incl (n + 1)).continuous.comp
      (D.right n).continuous)) V'.map.continuous⟩
  have hτl : ∀ w, τ (l w) = f (D.incl (n + 1) (D.right n w)) := hl.desc_left _ _
  have hτl' : ∀ w, τ (l' w) = V'.map w := hl.desc_right h1
  have h2 : ∀ y, V.map (V.bordism.outCollar (halfLineMk 0, y)) =
      τ (T.inCollar (halfLineMk 0, y)) := fun y => by
    rw [← hl.inCollar_zero y]
    refine (V.map_outEnd y).trans (Eq.trans ?_ (hτl _).symm)
    rw [← D.incl_left]
    exact congrArg (f ∘ D.incl (n + 1)) ((D.isGluing n).seam y)
  let φ : C(L.carrier, X) := ⟨hg.desc V.map τ, hg.continuous_desc h2 V.map.continuous τ.continuous⟩
  have hφb : ∀ w, φ (b w) = V.map w := hg.desc_left _ _
  have hφa : ∀ w, φ (a w) = τ w := hg.desc_right h2
  have hφ : ∀ p, φ p ∈ (K n)ᶜ := fun p => by
    rcases hg.range_union.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact fun h => V.map_notMem w (hφb w ▸ h)
    · rcases hl.range_union.ge (mem_univ w) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact fun h => D.incl_right_notMem n w
          (show f _ ∈ K n from ((hφa _).trans (hτl w)) ▸ h)
      · exact fun h => V'.map_notMem w (hK (((hφa _).trans (hτl' w)) ▸ h))
  -- the fundamental cycles
  have hV' : singularChainBoundary V'.bordism.reverse.carrier (m + 1 + 1) (-V'.cycle) =
      singularChainPush (m + 1) V'.bordism.reverse.outEnd 0 -
        singularChainPush (m + 1) V'.bordism.reverse.inEnd (D.levelCycle (n + 1)) :=
    ((map_neg (singularChainBoundary V'.bordism.carrier (m + 1 + 1)) V'.cycle).trans
      (congrArg Neg.neg V'.boundary_cycle)).trans (by rw [map_zero, zero_sub]; rfl)
  have ht := hl.isFundamentalCycle (D.isFundamentalCycle_slab n)
    (V'.bordism.isFundamentalCycle_reverse_neg V'.isFundamentalCycle_cycle) (D.boundary_slab n) hV'
  have hk := hg.isFundamentalCycle (y := 0) V.isFundamentalCycle_cycle ht.1
    (by rw [map_zero, sub_zero]; exact V.boundary_cycle) ht.2
  let t : singularChain T.carrier (m + 1 + 1) :=
    singularChainPush (m + 1 + 1) l (D.slabCycle n) - singularChainPush (m + 1 + 1) l' V'.cycle
  have ht' : singularChainPush (m + 1 + 1) l (D.slabCycle n) +
      singularChainPush (m + 1 + 1) l' (-V'.cycle) = t := by
    rw [map_neg, ← sub_eq_add_neg]
  have hy : Manifold.IsFundamentalCycle L.orientation (singularChainPush (m + 1 + 1) b V.cycle +
      singularChainPush (m + 1 + 1) a t) := ht' ▸ hk.1
  -- the boundary of the difference of the chains
  have hd : singularChainBoundary X (m + 1 + 2) (B (n + 1) - V'.error - (B n - V.error)) =
      singularChainPush (m + 1 + 1) φ (singularChainPush (m + 1 + 1) b V.cycle +
        singularChainPush (m + 1 + 1) a t) := by
    have e1 : φ.comp b = V.map := ContinuousMap.ext hφb
    have e2 : (φ.comp a).comp l = (f.comp (D.incl (n + 1))).comp (D.right n) :=
      ContinuousMap.ext fun w => (hφa _).trans (hτl w)
    have e3 : (φ.comp a).comp l' = V'.map := ContinuousMap.ext fun w => (hφa _).trans (hτl' w)
    have e4 : (f.comp (D.incl (n + 1))).comp (D.left n) = f.comp (D.incl n) :=
      ContinuousMap.ext fun w => congrArg f (D.incl_left n w)
    rw [map_sub, V'.boundary_error, V.boundary_error, D.partCycle_succ, map_add, map_add, map_sub,
      map_sub, ← singularChainPush_comp, ← singularChainPush_comp, ← singularChainPush_comp,
      ← singularChainPush_comp, ← singularChainPush_comp, ← singularChainPush_comp,
      ← singularChainPush_comp, e1, e2, e3, e4]
    abel
  obtain ⟨G, F, w, e, hF, hFL, hw, hwb, he, heb⟩ := exists_bounding_mem hm φ hφ hy
    (by
      rw [show B (n + 1) - V'.error - (B n - V.error) =
        B (n + 1) - B n - V'.error + V.error by abel]
      exact add_mem (sub_mem hB (singularChainsIn_mono (compl_subset_compl.2 hK) _ V'.error_mem))
        V.error_mem) hd
  exact ⟨T, l, l', L, b, a, φ, ⟨G, F, hFL, w, hw, hwb, e, heb⟩, hl, hg, hφb,
    fun w => (hφa _).trans (hτl w), fun w => (hφa _).trans (hτl' w), hF, he⟩

/-- The stage `A'` continues the stage `A`: it contains `A` by `κ`, off the walls as an open part,
and what is added lies off `K n`. -/
structure IsNext {V : D.Wall B n} {V' : D.Wall B (n + 1)} (A : V.Stage) (A' : V'.Stage)
    (κ : C(A.bounding.carrier, A'.bounding.carrier)) : Prop where
  injective : Injective κ
  isLocalDiffeomorphAt : ∀ p ∉ range (A.bounding.boundaryMap ∘ V.wallIncl),
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1 + 1))) ∞ κ p ∧
      A.bounding.orientation.PreservesAt A'.bounding.orientation κ p
  notMem_wall : ∀ p, κ p ∉ range (A'.bounding.boundaryMap ∘ V'.wallIncl)
  map_eq : ∀ p, A'.map (κ p) = A.map p
  mem_range : ∀ p, A'.map p ∈ K n → p ∈ range κ
  boundaryMap_eq : ∀ w, κ (A.bounding.boundaryMap (V.partIncl w)) =
    A'.bounding.boundaryMap (V'.partIncl (D.left n w))
  cycle_sub_mem : A'.cycle - singularChainPush (m + 1 + 2) κ A.cycle ∈
    singularChainsIn A'.bounding.carrier (A'.map ⁻¹' (K n)ᶜ) (m + 1 + 2)
  error_sub_mem : A'.error - A.error ∈ singularChainsIn X (K n)ᶜ (m + 1 + 3)

/-- **Every stage is continued.** -/
theorem Stage.exists_isNext (hm : m + 1 + 1 ≤ 3) {V : D.Wall B n} (V' : D.Wall B (n + 1))
    (hK : K n ⊆ K (n + 1)) (hB : B (n + 1) - B n ∈ singularChainsIn X (K n)ᶜ (m + 1 + 2))
    (A : V.Stage) :
    ∃ (A' : V'.Stage) (κ : C(A.bounding.carrier, A'.bounding.carrier)), IsNext A A' κ := by
  obtain ⟨T, l, l', L, b, a, φ, G, hl, hg, hφb, hφl, hφl', hG, hGe⟩ :=
    exists_slabFilling hm V V' hK hB
  have hP := (D.isGluing n).assoc hl V'.isGluing_closed
  let v : C(T.carrier, V'.closed.carrier) := ⟨_, hP.continuous_right⟩
  have hvl : ∀ w, v (l w) = V'.partIncl (D.right n w) :=
    (D.isGluing n).assocMap_left hl V'.isGluing_closed
  have hvl' : ∀ w, v (l' w) = V'.wallIncl w := (D.isGluing n).assocMap_right hl V'.isGluing_closed
  obtain ⟨A', κ, κ', hκ, hu, hv, hA, hA', hc, he⟩ := ChainFilling.exists_glue V.isGluing_closed hg
    (u := V'.partIncl.comp (D.left n)) (v := v) (ψ := V'.closedMap) (φ := V.closedMap) (φ' := φ)
    (z := singularChainPush (m + 1 + 1) V'.partIncl (D.partCycle (n + 1)) -
      singularChainPush (m + 1 + 1) V'.wallIncl V'.cycle) (γ := B (n + 1) - V'.error)
    hP
    (fun x => (V'.closedMap_partIncl _).trans
      ((congrArg f (D.incl_left n x)).trans (V.closedMap_partIncl x).symm))
    (fun x => by
      rcases hl.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (congrArg V'.closedMap (hvl w)).trans ((V'.closedMap_partIncl _).trans (hφl w).symm)
      · exact (congrArg V'.closedMap (hvl' w)).trans
          ((V'.closedMap_wallIncl _).trans (hφl' w).symm))
    (fun y => (V.closedMap_wallIncl y).trans (hφb y).symm)
    (by
      have e1 : v.comp l = V'.partIncl.comp (D.right n) := ContinuousMap.ext hvl
      have e2 : v.comp l' = V'.wallIncl := ContinuousMap.ext hvl'
      rw [D.partCycle_succ, map_add, map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
        ← singularChainPush_comp, ← singularChainPush_comp, e1, e2]
      abel)
    (by abel) A G
  have hzero : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t =>
    (halfLine_coord_eq_zero_iff t).1
  refine ⟨A', κ, ⟨hκ.2.1.1, fun p hp => hκ.2.2.2.1 p ?_, ?_, hA, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨⟨t, w⟩, ht, rfl⟩
    exact hp ⟨w, by rw [hzero t ht]; rfl⟩
  · rintro p ⟨w, hw⟩
    have h1 : κ p = κ' (G.bounding.boundaryMap (a (l' w))) :=
      hw.symm.trans ((congrArg A'.bounding.boundaryMap (hvl' w).symm).trans (hv (l' w)))
    obtain ⟨y, -, hy⟩ := (hκ.2.2.1.2 _ _).1 h1
    obtain ⟨z, -, hz⟩ := (hg.eq_iff y (l' w)).1
      (Prod.ext_iff.1 (G.bounding.injective_collar hy)).2.symm
    exact hl.right_not_mem_inSeam w ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, hz.symm⟩
  · intro p hp
    rcases hκ.2.2.1.1.ge (mem_univ p) with h | ⟨q, rfl⟩
    · exact h
    · exact absurd (hA' q ▸ hp) (hG q)
  · exact fun w => (hu w).symm
  · rw [hc, add_sub_cancel_left]
    exact singularChainPush_mem_singularChainsIn_of_forall _ _
      (fun q => show A'.map _ ∉ K n from hA' q ▸ hG q) _
  · rw [he, add_sub_cancel_left]
    exact hGe

/-- **Every closed part has a filling.** -/
theorem nonempty_stage (hm : m + 1 + 1 ≤ 3) (V : D.Wall B n) : Nonempty V.Stage := by
  have hV : singularChainBoundary V.bordism.reverse.carrier (m + 1 + 1) (-V.cycle) =
      singularChainPush (m + 1) V.bordism.reverse.outEnd 0 -
        singularChainPush (m + 1) V.bordism.reverse.inEnd (D.levelCycle n) :=
    ((map_neg (singularChainBoundary V.bordism.carrier (m + 1 + 1)) V.cycle).trans
      (congrArg Neg.neg V.boundary_cycle)).trans (by rw [map_zero, zero_sub]; rfl)
  have h := (V.isGluing_closed.isFundamentalCycle (y := 0) (D.isFundamentalCycle_part n)
    (V.bordism.isFundamentalCycle_reverse_neg V.isFundamentalCycle_cycle)
    (by rw [map_zero, sub_zero]; exact D.boundary_part n) hV).1
  have hy : Manifold.IsFundamentalCycle V.closed.orientation (singularChainPush (m + 1 + 1)
      V.partIncl (D.partCycle n) - singularChainPush (m + 1 + 1) V.wallIncl V.cycle) := by
    rw [sub_eq_add_neg, ← map_neg]
    exact h
  have hb : singularChainBoundary X (m + 1 + 2) (B n - V.error) = singularChainPush (m + 1 + 1)
      V.closedMap (singularChainPush (m + 1 + 1) V.partIncl (D.partCycle n) -
        singularChainPush (m + 1 + 1) V.wallIncl V.cycle) := by
    have e1 : V.closedMap.comp V.partIncl = f.comp (D.incl n) :=
      ContinuousMap.ext V.closedMap_partIncl
    have e2 : V.closedMap.comp V.wallIncl = V.map := ContinuousMap.ext V.closedMap_wallIncl
    rw [V.boundary_error, map_sub, ← singularChainPush_comp, ← singularChainPush_comp, e1, e2]
  obtain ⟨G, F, w, e, -, hF, hw, hwb, -, heb⟩ := exists_bounding_mem hm V.closedMap
    (U := univ) (fun _ => mem_univ _) hy ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hb
  exact ⟨⟨G, F, hF, w, hw, hwb, e, heb⟩⟩

/-- **A sequence of stages**, each continued by the next. -/
theorem exists_stages (hm : m + 1 + 1 ≤ 3) (V : ∀ n, D.Wall B n) (hK : ∀ n, K n ⊆ K (n + 1))
    (hB : ∀ n, B (n + 1) - B n ∈ singularChainsIn X (K n)ᶜ (m + 1 + 2)) :
    ∃ (A : ∀ n, (V n).Stage)
      (κ : ∀ n, C((A n).bounding.carrier, (A (n + 1)).bounding.carrier)),
      ∀ n, IsNext (A n) (A (n + 1)) (κ n) := by
  choose S hS using fun n (A : (V n).Stage) => Stage.exists_isNext hm (V (n + 1)) (hK n) (hB n) A
  choose κ hκ using hS
  let A : ∀ n, (V n).Stage := fun n => Nat.rec (Classical.choice (nonempty_stage hm (V 0))) S n
  exact ⟨A, fun n => κ n (A n), fun n => hκ n (A n)⟩

end Wall

end BordismB.Exhaustion
