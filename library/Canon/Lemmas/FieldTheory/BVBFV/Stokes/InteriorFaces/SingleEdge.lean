/-
Two vertices joined by one edge at a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.ClusterTotal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.HiddenIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdgeSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Two vertices joined by at most one edge

Two vertices without an edge have no face where they meet: the limit of their product does not see
the direction.  With one edge the fibre integral is the product of the two coefficient forms times
a number that depends on which vertex has the head alone, and the signs are those of the bracket
of the master equation, so in total these faces vanish by that equation.

## Main definitions

* `BVBFV.edgeJoins`: the joins of one edge.
* `BVBFV.bracketTerm`: a summand of the bracket.

## Main results

* `BVBFV.hiddenFaceIntegral_eq_edgeForms`: the fibre integral of two vertices.
* `BVBFV.clusterTerm_edge_zero`, `BVBFV.clusterTerm_edge_one`: the faces of one edge by the bracket.
* `BVBFV.sum_singleEdge_eq_zero`: **these faces vanish in total.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A product of forms of the first components and others, on vectors of each component. -/
theorem wedgeValue_fst_append {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (A : List (HomForm X)) (B : List (HomForm (X × U)))
    {q N : ℕ} (hB : degreeSum B = N) (v : Fin q → X) (f : Fin N → U) :
    wedgeValue (A.map (·.comp (ContinuousLinearMap.fst ℝ X U)) ++ B)
        (Fin.append (fun i => (v i, (0 : U))) fun i => ((0 : X), f i)) =
      wedgeValue A v * wedgeValue B fun i => ((0 : X), f i) := by
  set L := A.map (·.comp (ContinuousLinearMap.fst ℝ X U))
  have hL : degreeSum L = degreeSum A := by simp [L, degreeSum_map_comp]
  by_cases hA : degreeSum A = q
  swap
  · rw [wedgeValue_of_degreeSum_ne hA, zero_mul, wedgeValue_of_degreeSum_ne]
    rw [degreeSum_append, hL, hB]
    omega
  set x : Fin q → X × U := fun i => (v i, 0)
  set g : Fin N → X × U := fun i => (0, f i)
  have hx : wedgeForm q L x = wedgeValue A v := by
    rw [wedgeForm_apply, wedgeValue_map_comp]
    rfl
  have hkill : ∀ k (z : Fin q → X × U) (a : Fin q), z a = g k → wedgeForm q L z = 0 := by
    intro k z a hz
    rw [wedgeForm_apply, wedgeValue_map_comp, ← wedgeForm_apply]
    exact (wedgeForm q A).toAlternatingMap.map_coord_zero a (by simp [hz, g])
  refine ((wedgeForm_apply _ _).symm.trans ?_ : wedgeValue (L ++ B) (Fin.append x g) = _)
  rw [wedgeForm_append L B (hL.trans hA) hB]
  have h := wedgeAt_append_frame (p := q) (q := 0) (wedgeForm q L) (wedgeForm (0 + N) B) x g hkill
  have e : Manifold.wedgeAt (wedgeForm q L) (wedgeForm N B) (Fin.append x g) =
      Manifold.wedgeAt (wedgeForm q L) (wedgeForm (0 + N) B)
        (Fin.append x g ∘ Fin.cast (Nat.add_assoc q 0 N).symm) := by
    rw [← wedgeForm_append L B (hL.trans hA) hB,
      ← wedgeForm_append L B (hL.trans hA) (hB.trans (Nat.zero_add N).symm), wedgeForm_apply,
      wedgeForm_apply, wedgeValue_congr_cast (L ++ B) (show q + (0 + N) = q + N by omega) (Fin.append x g)]
  rw [e, h, Manifold.WedgeAlgebra.wedgeAt_comm]
  refine (congrArg (_ • ·) (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _)).trans ?_
  simp only [Nat.mul_zero, pow_zero, one_smul, frameContraction_apply]
  rw [show ((x ∘ ⇑(finCongr _)) ∘ ⇑(finCongr _)) = x from funext fun k => by simp, hx, mul_comm,
    wedgeForm_apply, wedgeValue_congr_cast B (Nat.zero_add N) g]
  congr 2
  funext k
  exact Fin.addCases (fun b => b.elim0) (fun b => by
    simp
    exact (congrArg _ (Fin.ext (by simp))).trans (Fin.append_right ![] g b)) k

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- Two points with different first coordinates are distinct. -/
theorem interiorDomain_two_eq_univ {ε : ℝ} (hε : ε ≠ 0) :
    interiorDomain (n := n) (j := 0) ε = univ := by
  refine eq_univ_of_forall fun u a b hab => ?_
  obtain ⟨h0, h1⟩ := interiorRelative_zero_one ε u
  fin_cases a <;> fin_cases b <;> first | rfl | skip
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0) hab)
      (by simp [h0, h1, hε.symm])
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0) hab)
      (by simp [h0, h1, hε])

/-- The limit of the propagator at an edge of a collapse of two points at `p`. -/
def IsEdgeLimit (G : GaugeData n P.M P.N) (p : P.M)
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ) : Prop :=
  ∀ (ε : ℝ) (u : ConfigurationVector n 0 1) (a b : Fin (0 + 2)),
    interiorRelative ε u a ≠ interiorRelative ε u b →
    Tendsto (fun t =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from G.eta (interiorPoints p ε t (0, u) a, interiorPoints p ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 0) (𝓡∂ (n + 1)) (fun z => interiorPoints p ε t z a)
            (0, u)).prod
        (show InteriorSpace n 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 0) (𝓡∂ (n + 1)) (fun z => interiorPoints p ε t z b)
            (0, u))))
      (𝓝[>] 0)
      (𝓝 ((α (interiorRelative ε u b - interiorRelative ε u a)).compContinuousLinearMap
        (interiorEdgeDeriv a b)))

open Classical in
/-- **The fibre integral of two vertices** by the limits of their edges, each with the vertices of
head and tail. -/
theorem hiddenFaceIntegral_eq_edgeForms {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsEdgeLimit G p α) {τ'' : Fin (0 + 2) → V.Monomial}
    {Q : HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point))}
    (ends : HalfEdge V G τ'' ([] : List (G.variables ι).Point) → Fin (0 + 2) × Fin (0 + 2))
    (hends : ∀ g ∈ (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
      (isInternalHead Q), (ends g).1 ≠ (ends g).2 ∧ ∃ a b, g = Sum.inl ⟨(ends g).1, a⟩ ∧
        Q g = some (Sum.inl ⟨(ends g).2, b⟩))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ'' Q p v =
      (∫ u, wedgeValue ([V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p].map
          (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          ((insertionList V G τ'' ([] : List (G.variables ι).Point)).filter (isInternalHead Q)).map
            fun g => interiorEdgeForm α 1 u (ends g))
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i))) -
      ∫ u, wedgeValue ([V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p].map
          (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          ((insertionList V G τ'' ([] : List (G.variables ι).Point)).filter (isInternalHead Q)).map
            fun g => interiorEdgeForm α (-1) u (ends g))
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) := by
  let σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin (0 + 2) := Equiv.sumEmpty (Fin (0 + 2)) (Fin 0)
  set heads := (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter (isInternalHead Q)
  have hslots : innerFactorSlots σ (τ := τ'') Q =
      Sum.inl (Sum.inl (0 : Fin (0 + 2))) :: Sum.inl (Sum.inl (1 : Fin (0 + 2))) ::
        heads.map Sum.inr := rfl
  have hlim : ∀ ε : ℝ, ε ≠ 0 → ∀ u, (limUnder (𝓝[>] 0) fun t =>
      hiddenFaceIntegrand V G τ'' Q p ε v t u) =
      wedgeValue ([V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p].map
          (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          heads.map fun g => interiorEdgeForm α ε u (ends g))
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) := by
    intro ε hε u
    have hu : u ∈ interiorDomain (n := n) (j := 0) ε :=
      interiorDomain_two_eq_univ hε ▸ mem_univ u
    let H : GraphSlot V G (fun i => τ'' (σ (Sum.inl i))) ([] : List (G.variables ι).Point) →
        HomForm (InteriorSpace n 0) := fun a => match a with
      | Sum.inl (Sum.inl i) => (V.coeffAt (τ'' i) p).comp (ContinuousLinearMap.fst ℝ _ _)
      | Sum.inl (Sum.inr b) => b.elim0
      | Sum.inr g => interiorEdgeForm α ε u (ends g)
    have h := tendsto_wedgeValue_map (innerFactorSlots σ (τ := τ'') Q) (l := 𝓝[>] (0 : ℝ))
      (f := fun t a => (⟨slotDegree (innerTarget σ (τ := τ'') Q) a,
        innerFormAt σ Q (interiorPoints p ε t (0, u)) (interiorPointsDeriv p ε t u) a⟩ :
          HomForm (InteriorSpace n 0))) (H := H) ?_
      (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i))
    · refine (h.congr fun t => (hiddenFaceIntegrand_eq σ (τ := τ'') (Q := Q) p ε v t u).symm
        ).limUnder_eq.trans ?_
      refine (congrArg (fun L => wedgeValue (L.map H) _) hslots).trans (congrArg (wedgeValue · _) ?_)
      exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (List.map_map.trans rfl))
    intro a ha
    rw [hslots] at ha
    rcases a with (i | b) | g
    · exact tendstoFactor_mk (((tendstoWithDeriv_interiorPoints hp ε u i).tendsto_pullback
        (((V.isSmooth _ p).continuousOn _ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin p))).congr fun t =>
            ContinuousAlternatingMap.ext fun _ => rfl)
    · exact b.elim0
    · have hg : g ∈ heads := by
        rcases List.mem_cons.1 ha with h | ha
        · cases h
        rcases List.mem_cons.1 ha with h | ha
        · cases h
        obtain ⟨g', hg', he⟩ := List.mem_map.1 ha
        exact Sum.inr.inj he ▸ hg'
      have key : ∀ (g : HalfEdge V G (fun i => τ'' (σ (Sum.inl i)))
          ([] : List (G.variables ι).Point)) (d d' : Fin (0 + 2))
          (a : Fin (V.arity (τ'' d))) (b : Fin (V.arity (τ'' d'))), d ≠ d' →
          g = Sum.inl ⟨d, a⟩ → Q g = some (Sum.inl ⟨d', b⟩) →
          TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => (⟨slotDegree (innerTarget σ (τ := τ'') Q) (Sum.inr g),
            innerFormAt σ Q (interiorPoints p ε t (0, u)) (interiorPointsDeriv p ε t u) (Sum.inr g)⟩ :
              HomForm (InteriorSpace n 0))) (interiorEdgeForm α ε u (d, d')) := by
        rintro g d d' a b hne rfl hQg
        have hgd : (Q (Sum.inl ⟨d, a⟩)).getD (Sum.inl ⟨d, a⟩) = Sum.inl ⟨d', b⟩ := by
          exact congrArg (fun z => z.getD (Sum.inl ⟨d, a⟩)) hQg
        have ht : innerTarget σ (τ := τ'') Q (Sum.inl ⟨d, a⟩) = Sum.inl (Sum.inl ⟨d', b⟩) :=
          congrArg Sum.inl hgd
        refine ⟨n, fun t =>
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
            from G.eta (interiorPoints p ε t (0, u) d, interiorPoints p ε t (0, u) d')
            ).compContinuousLinearMap
            ((show InteriorSpace n 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n 0) (𝓡∂ (n + 1)) (fun z => interiorPoints p ε t z d)
                (0, u)).prod
            (show InteriorSpace n 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n 0) (𝓡∂ (n + 1)) (fun z => interiorPoints p ε t z d')
                (0, u))), _, hα ε u d d' (hu.ne hne), rfl, Eventually.of_forall fun t => ?_⟩
        show (⟨insertionDegree (innerTarget σ (τ := τ'') Q (Sum.inl ⟨d, a⟩)),
          (insertionFormAt (interiorPoints p ε t (0, u))
            (fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0)
            (Sum.inl ⟨d, a⟩) (innerTarget σ (τ := τ'') Q (Sum.inl ⟨d, a⟩))).compContinuousLinearMap
              (interiorPointsDeriv p ε t u)⟩ : HomForm (InteriorSpace n 0)) = _
        rw [ht]
        rfl
      obtain ⟨hne, a, b, hga, hQg⟩ := hends g hg
      exact key g _ _ a b hne hga hQg
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h2 : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [hiddenFaceIntegral, interiorDomain_two_eq_univ h1, interiorDomain_two_eq_univ h2,
    setIntegral_univ, hlim 1 h1, hlim (-1) h2]

section Joins

variable {k : ℕ} {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}

open Classical in
/-- The joins of one edge from `h` to `h'`. -/
def edgeJoins (h h' : HalfEdge V G τ S) (g : HalfEdge V G τ S) : Option (HalfEdge V G τ S) :=
  if g = h then some h' else if g = h' then some h else none

variable {h h' : HalfEdge V G τ S}

/-- The ends are the insertions that are joined. -/
theorem edgeJoins_eq_none_iff {g : HalfEdge V G τ S} :
    edgeJoins h h' g = none ↔ g ≠ h ∧ g ≠ h' := by
  unfold edgeJoins
  split_ifs <;> simp_all

/-- One edge between insertions that may be joined is a joining. -/
theorem isJoining_edgeJoins (hj : h.CanJoin h') : IsJoining V G τ S (edgeJoins h h') := by
  have hne : h ≠ h' := by
    rintro rfl
    rcases hj.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2
  intro g g' hg
  simp only [edgeJoins] at hg
  split_ifs at hg with h1 h2
  · subst h1
    obtain rfl := Option.some.inj hg
    exact ⟨by simp [edgeJoins, hne.symm], hj⟩
  · subst h2
    obtain rfl := Option.some.inj hg
    refine ⟨by simp [edgeJoins], hj.1.symm.imp (fun ⟨i, a, b⟩ => ⟨i, b, a⟩)
      (fun ⟨i, a, b⟩ => ⟨i, b, a⟩), fun u u' hu hu' e => hj.2 u' u hu' hu e.symm⟩

/-- The head is the end with the `A`-field. -/
theorem heads_edgeJoins (hh : h.field.isLeft = true) (hh' : h'.field.isLeft = false) :
    (insertionList V G τ S).filter (isInternalHead (edgeJoins h h')) = [h] := by
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_insertionList.filter _)
    (List.nodup_singleton h)).2 fun g => ?_)
  simp only [List.mem_filter, mem_insertionList, true_and, List.mem_singleton, isInternalHead,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hg, hl⟩
    by_contra hne
    rcases eq_or_ne g h' with rfl | hne'
    · simp [hh'] at hl
    · simp [edgeJoins_eq_none_iff.2 ⟨hne, hne'⟩] at hg
  · rintro rfl
    exact ⟨by simp [edgeJoins], hh⟩

end Joins

section TwoVertices

variable {τ'' : Fin (0 + 2) → V.Monomial}

/-- The places of the other fields of two vertices joined by one edge. -/
def externalPlace {d d' : Fin (0 + 2)} (hd : d ≠ d') (a : Fin (V.arity (τ'' d)))
    (b : Fin (V.arity (τ'' d'))) : {p // p ≠ a} ⊕ {p // p ≠ b} →
      {g : HalfEdge V G τ'' ([] : List (G.variables ι).Point) //
        edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩) g = none} :=
  Sum.elim
    (fun p => ⟨Sum.inl ⟨d, p.1⟩, edgeJoins_eq_none_iff.2
      ⟨fun h => p.2 (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2),
        fun h => hd (Sigma.mk.inj (Sum.inl.inj h)).1⟩⟩)
    (fun p => ⟨Sum.inl ⟨d', p.1⟩, edgeJoins_eq_none_iff.2
      ⟨fun h => hd.symm (Sigma.mk.inj (Sum.inl.inj h)).1,
        fun h => p.2 (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)⟩⟩)

/-- They are all external insertions, once each. -/
theorem bijective_externalPlace {d d' : Fin (0 + 2)} (hd : d ≠ d') (a : Fin (V.arity (τ'' d)))
    (b : Fin (V.arity (τ'' d'))) :
    Function.Bijective (externalPlace (G := G) hd a b) := by
  refine ⟨Function.Injective.sumElim (fun p p' h => ?_) (fun p p' h => ?_) fun p p' h => ?_,
    fun g => ?_⟩
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2)
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2)
  · exact hd (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).1
  obtain ⟨(⟨u, p⟩ | g), hg⟩ := g
  swap
  · exact g.1.elim0
  obtain ⟨h1, h2⟩ := edgeJoins_eq_none_iff.1 hg
  obtain rfl | rfl : u = d ∨ u = d' := by
    have := Fin.val_ne_of_ne hd
    simp only [Fin.ext_iff]
    omega
  · exact ⟨Sum.inl ⟨p, fun h => h1 (h ▸ rfl)⟩, rfl⟩
  · exact ⟨Sum.inr ⟨p, fun h => h2 (h ▸ rfl)⟩, rfl⟩

/-- The external insertions of two vertices joined by one edge. -/
def externalSplitEquiv {d d' : Fin (0 + 2)} (hd : d ≠ d') (a : Fin (V.arity (τ'' d)))
    (b : Fin (V.arity (τ'' d'))) : {p // p ≠ a} ⊕ {p // p ≠ b} ≃
      {g : HalfEdge V G τ'' ([] : List (G.variables ι).Point) //
        edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩) g = none} :=
  Equiv.ofBijective _ (bijective_externalPlace hd a b)

/-- The action of two vertices. -/
theorem actionOrder_two (rank : HalfEdge V G τ'' ([] : List (G.variables ι).Point) → ℕ) :
    actionOrder V G τ'' [] rank =
      (((V.coeffDegree (τ'' 0) : ℤ), 0) :: (List.finRange (V.arity (τ'' 0))).map fun p =>
        (fieldDegree n (V.field (τ'' 0) p), rank (Sum.inl ⟨0, p⟩))) ++
      (((V.coeffDegree (τ'' 1) : ℤ), 1) :: (List.finRange (V.arity (τ'' 1))).map fun p =>
        (fieldDegree n (V.field (τ'' 1) p), rank (Sum.inl ⟨1, p⟩))) := by
  have h0 : List.finRange (boundaryCount G ([] : List (G.variables ι).Point)) = [] := rfl
  rw [actionOrder, h0]
  simp only [List.flatMap_nil, List.append_nil, bulkInsertions, List.map_map]
  rw [show List.finRange (0 + 2) = [0, 1] from rfl]
  simp [Function.comp_def, HalfEdge.field]

/-- The head of the edge of two vertices. -/
theorem heads_edgeJoins_two {d d' : Fin (0 + 2)} {a : Fin (V.arity (τ'' d))}
    {b : Fin (V.arity (τ'' d'))} {c : ι} (ha : V.field (τ'' d) a = Sum.inl c)
    (hb : V.field (τ'' d') b = Sum.inr c) :
    (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
      (isInternalHead (edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩))) = [Sum.inl ⟨d, a⟩] :=
  heads_edgeJoins (by simp [HalfEdge.field, ha]) (by simp [HalfEdge.field, hb])

end TwoVertices

variable (V) in
/-- The summand of the bracket of the master equation with these derivatives and places. -/
def bracketTerm (s t : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity t)) {N : ℕ}
    (σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin N) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ((sortingSign (V.termList s 1 fun p => if p = a then 0 else 1) *
      sortingSign (V.termList t 1 fun p => if p = b then 0 else 1) *
      sortingSign (α := WithBot (Fin N))
        (((V.coeffDegree s : ℤ), ⊥) ::
          (List.finRange (V.arity s)).filterMap (fun p => if h : p ≠ a then
              some (fieldDegree n (V.field s p),
                ((σ (Sum.inl ⟨p, h⟩) : Fin N) : WithBot (Fin N))) else none) ++
          ((V.coeffDegree t : ℤ), ⊥) ::
          (List.finRange (V.arity t)).filterMap (fun p => if h : p ≠ b then
              some (fieldDegree n (V.field t p),
                ((σ (Sum.inr ⟨p, h⟩) : Fin N) : WithBot (Fin N))) else none)) :
      ℤˣ) : ℤ) * wedgeValue [V.coeffAt s x, V.coeffAt t x] v

/-- The integral of an edge over one piece of the sphere. -/
def edgePiece
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (e : Fin (0 + 2) × Fin (0 + 2)) (ε : ℝ) : ℝ :=
  ∫ u, wedgeValue [interiorEdgeForm α ε u e] fun i =>
    ((0 : EuclideanSpace ℝ (Fin (n + 1))), interiorFrame n 0 i)

/-- The degree of the fields of a monomial. -/
theorem coeffDegree_add_sum_fieldDegree (s : V.Monomial) :
    (V.coeffDegree s : ℤ) +
      ((List.finRange (V.arity s)).map fun p => fieldDegree n (V.field s p)).sum = (n : ℤ) + 1 := by
  rw [← Fin.sum_univ_def]
  exact V.degree_eq s

section Term

variable {p : P.M} {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {τ'' : Fin (0 + 2) → V.Monomial}

/-- **The fibre integral of two vertices joined by one edge.** -/
theorem hiddenFaceIntegral_edgeJoins (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    (hα : IsEdgeLimit G p α) {d d' : Fin (0 + 2)} (hd : d ≠ d') (a : Fin (V.arity (τ'' d)))
    (b : Fin (V.arity (τ'' d'))) {c : ι} (ha : V.field (τ'' d) a = Sum.inl c)
    (hb : V.field (τ'' d') b = Sum.inr c) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ''
        (edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩) :
          HalfEdge V G τ'' ([] : List (G.variables ι).Point) → _) p v =
      wedgeValue [V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p] v *
        (edgePiece α (d, d') 1 - edgePiece α (d, d') (-1)) := by
  have hheads := heads_edgeJoins_two (G := G) ha hb
  rw [hiddenFaceIntegral_eq_edgeForms hp hα (fun _ => (d, d'))
    (fun g hg => by
      rw [hheads, List.mem_singleton] at hg
      subst hg
      exact ⟨hd, a, b, rfl, by simp [edgeJoins]⟩) v, hheads]
  simp only [List.map_singleton]
  have hsplit : ∀ (ε : ℝ) (u : ConfigurationVector n 0 1), wedgeValue
      ([V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p].map
          (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
        [interiorEdgeForm α ε u (d, d')])
        (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) =
      wedgeValue [V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p] v *
        wedgeValue [interiorEdgeForm α ε u (d, d')] fun i => (0, interiorFrame n 0 i) :=
    fun ε u => wedgeValue_fst_append _ _ (by simp [degreeSum, interiorEdgeForm]) v _
  simp only [hsplit, integral_const_mul, edgePiece]
  ring

/-- The ranks of two vertices joined by one edge. -/
theorem collapsedRank_edgeJoins {d d' : Fin (0 + 2)} (hd : d ≠ d') (a : Fin (V.arity (τ'' d)))
    (b : Fin (V.arity (τ'' d'))) {c : ι} (ha : V.field (τ'' d) a = Sum.inl c)
    (hb : V.field (τ'' d') b = Sum.inr c) {N : ℕ}
    (σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin N)
    (rank : HalfEdge V G τ'' ([] : List (G.variables ι).Point) → ℕ)
    (hrank : rank = collapsedRank V G τ'' [] (edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩))
      fun h => if hh : edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩) h = none then
        (σ ((externalSplitEquiv hd a b).symm ⟨h, hh⟩)).1 else 0) :
    ∃ A B, 2 ≤ A ∧ A + 1 < B ∧ rank (Sum.inl ⟨d, a⟩) = A ∧ rank (Sum.inl ⟨d', b⟩) = A + 1 ∧
      (∀ x, rank (externalPlace (G := G) hd a b x).1 = B + (σ x).1) := by
  subst hrank
  refine ⟨2 + 2 * HalfEdge.position
      (Sum.inl ⟨d, a⟩ : HalfEdge V G τ'' ([] : List (G.variables ι).Point)),
    2 + 2 * ∑ u : Fin (0 + 2), V.arity (τ'' u), by omega, ?_, ?_, ?_, fun x => ?_⟩
  · simp only [HalfEdge.position]
    have := a.isLt
    fin_cases d <;> simp [Fin.sum_univ_two] at this ⊢ <;> omega
  · have h1 : edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩)
        (Sum.inl ⟨d, a⟩ : HalfEdge V G τ'' ([] : List (G.variables ι).Point)) =
        some (Sum.inl ⟨d', b⟩) := by simp [edgeJoins]
    simp only [collapsedRank, h1, HalfEdge.field, ha]
    rfl
  · have hne : (Sum.inl ⟨d', b⟩ : HalfEdge V G τ'' ([] : List (G.variables ι).Point)) ≠
        Sum.inl ⟨d, a⟩ := fun h => hd.symm (Sigma.mk.inj (Sum.inl.inj h)).1
    have h1 : edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d', b⟩)
        (Sum.inl ⟨d', b⟩ : HalfEdge V G τ'' ([] : List (G.variables ι).Point)) =
        some (Sum.inl ⟨d, a⟩) := by simp [edgeJoins, hne]
    simp only [collapsedRank, h1, HalfEdge.field, hb]
    rfl
  · have h1 := (externalPlace (G := G) hd a b x).2
    have h2 : (externalSplitEquiv hd a b).symm (externalPlace (G := G) hd a b x) = x :=
      (externalSplitEquiv hd a b).symm_apply_apply x
    simp only [collapsedRank, h1, dite_true, Subtype.coe_eta, h2]
    show (0 + 2) + 0 + (2 * ((∑ u, V.arity (τ'' u)) + 0) + _) = _
    omega

/-- A sum of signs with an even exponent. -/
theorem negOnePow_add_mul_pred (e : ℤ) (m : ℤ) :
    (e + (m - 1) * m).negOnePow = e.negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_even ((m - 1) * m)
    (by rw [mul_comm]; exact Int.even_mul_pred_self m), mul_one]

open Classical in
/-- **The face of an edge with its head at the first vertex.** -/
theorem clusterTerm_edge_zero (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (hα : IsEdgeLimit G p α)
    (a : Fin (V.arity (τ'' 0))) (b : Fin (V.arity (τ'' 1))) {c : ι}
    (ha : V.field (τ'' 0) a = Sum.inl c) (hb : V.field (τ'' 1) b = Sum.inr c) {N : ℕ}
    (σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin N) {q : ℕ} (i : Fin q → Fin (n + 1)) :
    clusterTerm V G τ''
        (edgeJoins (Sum.inl ⟨0, a⟩) (Sum.inl ⟨1, b⟩))
        (σ ∘ (externalSplitEquiv (G := G) Fin.zero_ne_one a b).symm) p i =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) *
        ((signValue ((n : ℤ) * q).negOnePow * (edgePiece α (0, 1) 1 - edgePiece α (0, 1) (-1)) *
          bracketTerm V (τ'' 0) (τ'' 1) a b σ p
            (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) : ℝ) : ℂ)) 1 := by
  have hE : internalEdgeCount V G τ'' [] (edgeJoins (Sum.inl ⟨0, a⟩) (Sum.inl ⟨1, b⟩)) = 1 := by
    rw [internalEdgeCount_eq_countP (isJoining_edgeJoins (h := Sum.inl ⟨0, a⟩)
        (h' := Sum.inl ⟨1, b⟩) ⟨Or.inl ⟨c, ha, hb⟩, ?_⟩),
      heads_edgeJoins_two ha hb, List.length_singleton]
    rintro _ _ ⟨⟩ ⟨⟩ h
    exact Fin.zero_ne_one h
  rw [clusterTerm, hiddenFaceIntegral_edgeJoins hp hα Fin.zero_ne_one a b ha hb]
  rw [hE, pow_one, Nat.cast_one]
  refine congrArg₂ hbarMonomial ?_ rfl
  obtain ⟨A, B, hA, hAB, hka, hkb, hkey⟩ :=
    collapsedRank_edgeJoins Fin.zero_ne_one a b ha hb σ _ rfl
  simp only [Function.comp_apply]
  rw [actionOrder_two, sortingSign_singleEdge (fun p => fieldDegree n (V.field (τ'' 0) p))
    (fun p => fieldDegree n (V.field (τ'' 1) p)) _ _ a b σ Nat.zero_lt_two Nat.one_lt_two hA hAB
    hka hkb (fun p h => hkey (Sum.inl ⟨p, h⟩)) (fun p h => hkey (Sum.inr ⟨p, h⟩))]
  simp only [bracketTerm, Interaction.termList]
  set v := fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)
  by_cases hq : V.coeffDegree (τ'' 0) + V.coeffDegree (τ'' 1) = q
  · have hpar : ((fieldDegree n (V.field (τ'' 0) a) + fieldDegree n (V.field (τ'' 1) b)) *
          ((V.coeffDegree (τ'' 0) : ℤ) + V.coeffDegree (τ'' 1)) +
        fieldDegree n (V.field (τ'' 1) b) * ((V.coeffDegree (τ'' 0) : ℤ) +
          ((List.finRange (V.arity (τ'' 0))).map fun p => fieldDegree n (V.field (τ'' 0) p)).sum -
            fieldDegree n (V.field (τ'' 0) a)) +
        if 1 < 0 then (V.coeffDegree (τ'' 0) : ℤ) * V.coeffDegree (τ'' 1) else 0).negOnePow =
        ((n : ℤ) * q).negOnePow := by
      rw [coeffDegree_add_sum_fieldDegree, ha, hb, if_neg (by omega), ← hq,
        ← negOnePow_add_mul_pred ((n : ℤ) * _) n]
      congr 1
      simp only [fieldDegree]
      push_cast
      ring
    rw [hpar]
    simp only [Units.val_mul, Int.cast_mul, signValue]
    push_cast
    ring
  · rw [show wedgeValue [V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p] v = 0 from
      wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Interaction.coeffAt] using hq) v]
    simp

open Classical in
/-- **The face of an edge with its head at the second vertex.** -/
theorem clusterTerm_edge_one (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (hα : IsEdgeLimit G p α)
    (a : Fin (V.arity (τ'' 1))) (b : Fin (V.arity (τ'' 0))) {c : ι}
    (ha : V.field (τ'' 1) a = Sum.inl c) (hb : V.field (τ'' 0) b = Sum.inr c) {N : ℕ}
    {σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin N} (hσ : Function.Injective σ) {q : ℕ}
    (i : Fin q → Fin (n + 1)) :
    clusterTerm V G τ''
        (edgeJoins (Sum.inl ⟨1, a⟩) (Sum.inl ⟨0, b⟩))
        (σ ∘ (externalSplitEquiv (G := G) Fin.zero_ne_one.symm a b).symm) p i =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) *
        ((signValue (((n : ℤ) + 1) * ((n : ℤ) + 1) + (n : ℤ) * q).negOnePow *
          (edgePiece α (1, 0) 1 - edgePiece α (1, 0) (-1)) *
          bracketTerm V (τ'' 1) (τ'' 0) a b σ p
            (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) : ℝ) : ℂ)) 1 := by
  have hE : internalEdgeCount V G τ'' [] (edgeJoins (Sum.inl ⟨1, a⟩) (Sum.inl ⟨0, b⟩)) = 1 := by
    rw [internalEdgeCount_eq_countP (isJoining_edgeJoins (h := Sum.inl ⟨1, a⟩)
        (h' := Sum.inl ⟨0, b⟩) ⟨Or.inl ⟨c, ha, hb⟩, ?_⟩),
      heads_edgeJoins_two ha hb, List.length_singleton]
    rintro _ _ ⟨⟩ ⟨⟩ h
    exact Fin.zero_ne_one h.symm
  rw [clusterTerm, hiddenFaceIntegral_edgeJoins hp hα Fin.zero_ne_one.symm a b ha hb]
  rw [hE, pow_one, Nat.cast_one]
  refine congrArg₂ hbarMonomial ?_ rfl
  obtain ⟨A, B, hA, hAB, hka, hkb, hkey⟩ :=
    collapsedRank_edgeJoins Fin.zero_ne_one.symm a b ha hb σ _ rfl
  simp only [Function.comp_apply]
  set rank := collapsedRank V G τ'' [] (edgeJoins (Sum.inl ⟨1, a⟩) (Sum.inl ⟨0, b⟩))
    (fun h => if hh : edgeJoins (Sum.inl ⟨1, a⟩) (Sum.inl ⟨0, b⟩) h = none then
      (σ ((externalSplitEquiv (G := G) Fin.zero_ne_one.symm a b).symm ⟨h, hh⟩)).1 else 0)
  have hswap : ∀ (pa : Fin (V.arity (τ'' 0))) (pb : Fin (V.arity (τ'' 1))),
      rank (Sum.inl ⟨0, pa⟩) ≠ rank (Sum.inl ⟨1, pb⟩) := by
    intro pa pb
    by_cases h0 : pa = b <;> by_cases h1 : pb = a
    · rw [h0, h1, hkb, hka]; omega
    · rw [h0, hkb, show rank (Sum.inl ⟨1, pb⟩) = _ from hkey (Sum.inl ⟨pb, h1⟩)]; omega
    · rw [h1, hka, show rank (Sum.inl ⟨0, pa⟩) = _ from hkey (Sum.inr ⟨pa, h0⟩)]; omega
    · rw [show rank (Sum.inl ⟨0, pa⟩) = _ from hkey (Sum.inr ⟨pa, h0⟩),
        show rank (Sum.inl ⟨1, pb⟩) = _ from hkey (Sum.inl ⟨pb, h1⟩)]
      intro h
      exact Sum.inr_ne_inl (hσ (Fin.ext (Nat.add_left_cancel h)))
  have hrank : ∀ (d : Fin (0 + 2)) (p : Fin (V.arity (τ'' d))), 2 ≤ rank (Sum.inl ⟨d, p⟩) :=
    fun d p => Nat.le_trans (show 2 ≤ (0 + 2) + 0 from le_rfl) (Nat.le_add_right _ _)
  have hdeg : ∀ d : Fin (0 + 2), ∀ k : ℕ, degreeTotal (((V.coeffDegree (τ'' d) : ℤ), k) ::
      (List.finRange (V.arity (τ'' d))).map fun p =>
        (fieldDegree n (V.field (τ'' d) p), rank (Sum.inl ⟨d, p⟩))) = (n : ℤ) + 1 := fun d k => by
    rw [← coeffDegree_add_sum_fieldDegree (τ'' d)]
    simp [degreeTotal, Function.comp_def]
  rw [actionOrder_two, sortingSign_append_swap (fun x hx y hy => ?_), hdeg, hdeg,
    sortingSign_singleEdge (fun p => fieldDegree n (V.field (τ'' 1) p))
      (fun p => fieldDegree n (V.field (τ'' 0) p)) _ _ a b σ Nat.one_lt_two Nat.zero_lt_two hA hAB
      hka hkb (fun p h => hkey (Sum.inl ⟨p, h⟩)) (fun p h => hkey (Sum.inr ⟨p, h⟩))]
  swap
  · simp only [List.mem_cons, List.mem_map] at hx hy
    rcases hx with rfl | ⟨pa, -, rfl⟩ <;> rcases hy with rfl | ⟨pb, -, rfl⟩
    · exact Nat.zero_ne_one
    · have := hrank 1 pb; show 0 ≠ rank _; omega
    · have := hrank 0 pa; show rank _ ≠ 1; omega
    · exact hswap pa pb
  simp only [bracketTerm, Interaction.termList]
  set v := fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)
  by_cases hq : V.coeffDegree (τ'' 1) + V.coeffDegree (τ'' 0) = q
  · have hpar : ((fieldDegree n (V.field (τ'' 1) a) + fieldDegree n (V.field (τ'' 0) b)) *
          ((V.coeffDegree (τ'' 1) : ℤ) + V.coeffDegree (τ'' 0)) +
        fieldDegree n (V.field (τ'' 0) b) * ((V.coeffDegree (τ'' 1) : ℤ) +
          ((List.finRange (V.arity (τ'' 1))).map fun p => fieldDegree n (V.field (τ'' 1) p)).sum -
            fieldDegree n (V.field (τ'' 1) a)) +
        if 0 < 1 then (V.coeffDegree (τ'' 1) : ℤ) * V.coeffDegree (τ'' 0) else 0).negOnePow =
        ((n : ℤ) * q).negOnePow *
          Int.negOnePow (V.coeffDegree (τ'' 0) * V.coeffDegree (τ'' 1) : ℕ) := by
      rw [coeffDegree_add_sum_fieldDegree, ha, hb, if_pos Nat.zero_lt_one, ← hq,
        ← negOnePow_add_mul_pred ((n : ℤ) * _) n, ← Int.negOnePow_add]
      congr 1
      simp only [fieldDegree]
      push_cast
      ring
    rw [hpar, show wedgeValue [V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p] v =
      signValue (Int.negOnePow (V.coeffDegree (τ'' 0) * V.coeffDegree (τ'' 1) : ℕ)) *
        wedgeValue [V.coeffAt (τ'' 1) p, V.coeffAt (τ'' 0) p] v by
      rw [signValue_negOnePow]; exact wedgeValue_swap _ _ [] v, Int.negOnePow_add]
    generalize Int.negOnePow (V.coeffDegree (τ'' 0) * V.coeffDegree (τ'' 1) : ℕ) = s
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      (simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one, signValue]; push_cast; ring)
  · rw [show wedgeValue [V.coeffAt (τ'' 1) p, V.coeffAt (τ'' 0) p] v = 0 from
      wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Interaction.coeffAt] using hq) v,
      show wedgeValue [V.coeffAt (τ'' 0) p, V.coeffAt (τ'' 1) p] v = 0 from
      wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Interaction.coeffAt, add_comm] using hq) v]
    simp

end Term

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Two vertices joined by at most one edge have no face in total**, by the master equation. -/
theorem sum_singleEdge_eq_zero (heta : IsSmoothOnTwoPoints P G.eta) (hcme : V.SatisfiesCME)
    {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {q : ℕ} (i : Fin q → Fin (n + 1))
    (w : List (ι ⊕ ι)) :
    (∑ τ'' : Fin (0 + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ'' ([] : List (G.variables ι).Point) Q ∧
          internalEdgeCount V G τ'' [] Q < 2),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            clusterTerm V G τ'' Q σ p i
          else 0) = 0 := by
  obtain ⟨α, -, hlim⟩ := exists_interiorEdgeLimit P heta hp
  have hα : IsEdgeLimit G p α := hlim 0
  set v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)
  let F : ∀ τ'' : Fin (0 + 2) → V.Monomial, (HalfEdge V G τ'' ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ'' ([] : List (G.variables ι).Point))) → LaurentPolynomial ℂ :=
    fun τ'' Q => ∑ σ : {h // Q h = none} → Fin w.length,
      if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
        clusterTerm V G τ'' Q σ p i
      else 0
  let K : Fin (0 + 2) → ℝ := ![signValue ((n : ℤ) * q).negOnePow *
      (edgePiece α (0, 1) 1 - edgePiece α (0, 1) (-1)),
    signValue (((n : ℤ) + 1) * ((n : ℤ) + 1) + (n : ℤ) * q).negOnePow *
      (edgePiece α (1, 0) 1 - edgePiece α (1, 0) (-1))]
  let B : ∀ s t : V.Monomial, Fin (V.arity s) → Fin (V.arity t) → ι → ℝ := fun s t a b c =>
    ∑ σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin w.length,
      if V.field s a = Sum.inl c ∧ V.field t b = Sum.inr c ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ (Sum.inl p)) = V.field s p.1) ∧
          (∀ p, w.get (σ (Sum.inr p)) = V.field t p.1) then
        bracketTerm V s t a b σ p v
      else 0
  have hterm : ∀ (τ'' : Fin (0 + 2) → V.Monomial) (d : Fin (0 + 2))
      (a : Fin (V.arity (τ'' d))) (b : Fin (V.arity (τ'' d.rev))) (c : ι),
      (if V.field (τ'' d) a = Sum.inl c ∧ V.field (τ'' d.rev) b = Sum.inr c then
        F τ'' (edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d.rev, b⟩)) else 0) =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) *
        ((K d * B (τ'' d) (τ'' d.rev) a b c : ℝ) : ℂ)) 1 := by
    intro τ'' d a b c
    by_cases hf : V.field (τ'' d) a = Sum.inl c ∧ V.field (τ'' d.rev) b = Sum.inr c
    swap
    · rw [if_neg hf, show B (τ'' d) (τ'' d.rev) a b c = 0 from
        Finset.sum_eq_zero fun σ _ => if_neg fun h => hf ⟨h.1, h.2.1⟩]
      simp [hbarMonomial_zero]
    have hd : d ≠ d.rev := fun h => by simp [Fin.ext_iff, Fin.val_rev] at h; omega
    rw [if_pos hf]
    simp only [F, B, Finset.mul_sum, Complex.ofReal_sum, hbarMonomial_sum]
    refine (Fintype.sum_equiv
      (Equiv.arrowCongr (externalSplitEquiv (G := G) hd a b) (Equiv.refl _)) _ _ fun σ => ?_).symm
    have hcond : (Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = V.field (τ'' d) p.1) ∧
        ∀ p, w.get (σ (Sum.inr p)) = V.field (τ'' d.rev) p.1) ↔
        (Function.Bijective (Equiv.arrowCongr (externalSplitEquiv (G := G) hd a b) (Equiv.refl _) σ)
          ∧ ∀ h, w.get (Equiv.arrowCongr (externalSplitEquiv (G := G) hd a b) (Equiv.refl _) σ h) =
            h.1.field) := by
      show _ ↔ (Function.Bijective (σ ∘ ⇑(externalSplitEquiv (G := G) hd a b).symm) ∧
        ∀ h, w.get (σ ((externalSplitEquiv (G := G) hd a b).symm h)) = h.1.field)
      refine and_congr (Function.Bijective.of_comp_iff _ (Equiv.bijective _)).symm ⟨fun h g => ?_,
        fun h => ⟨fun p => ?_, fun p => ?_⟩⟩
      · obtain ⟨x | x, rfl⟩ := (externalSplitEquiv (G := G) hd a b).surjective g
        · rw [Equiv.symm_apply_apply]; exact h.1 x
        · rw [Equiv.symm_apply_apply]; exact h.2 x
      · have := h ((externalSplitEquiv (G := G) hd a b) (Sum.inl p))
        rwa [Equiv.symm_apply_apply] at this
      · have := h ((externalSplitEquiv (G := G) hd a b) (Sum.inr p))
        rwa [Equiv.symm_apply_apply] at this
    by_cases hσ : Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = V.field (τ'' d) p.1) ∧
        ∀ p, w.get (σ (Sum.inr p)) = V.field (τ'' d.rev) p.1
    swap
    · rw [if_neg fun h => hσ h.2.2, if_neg fun h => hσ (hcond.2 h)]
      simp [hbarMonomial_zero]
    rw [if_pos ⟨hf.1, hf.2, hσ⟩, if_pos (hcond.1 hσ)]
    fin_cases d
    · exact (clusterTerm_edge_zero hp hα a b hf.1 hf.2 σ i).symm
    · exact (clusterTerm_edge_one hp hα a b hf.1 hf.2 hσ.1.1 i).symm
  have hQsum : ∀ τ'' : Fin (0 + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ'' ([] : List (G.variables ι).Point) Q ∧
          internalEdgeCount V G τ'' [] Q < 2), F τ'' Q =
      ∑ d : Fin (0 + 2), ∑ a : Fin (V.arity (τ'' d)), ∑ b : Fin (V.arity (τ'' d.rev)), ∑ c : ι,
        if V.field (τ'' d) a = Sum.inl c ∧ V.field (τ'' d.rev) b = Sum.inr c then
          F τ'' (edgeJoins (Sum.inl ⟨d, a⟩) (Sum.inl ⟨d.rev, b⟩)) else 0 := by
    intro τ''
    rw [← Finset.sum_filter_add_sum_filter_not _
      fun Q => internalEdgeCount V G τ'' [] Q = 0]
    rw [Finset.sum_eq_zero fun Q hQ => ?_, zero_add]
    swap
    · simp only [Finset.mem_filter] at hQ
      have hheads : (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
          (isInternalHead Q) = [] := List.eq_nil_of_length_eq_zero
        ((internalEdgeCount_eq_countP hQ.1.2.1).symm.trans hQ.2)
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs
      · rw [clusterTerm, hiddenFaceIntegral_eq_edgeForms hp hα (fun _ => (0, 1))
          (fun g hg => by rw [hheads] at hg; simp at hg) v, hheads]
        simp [hbarMonomial_zero]
      · rfl
    simp_rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_sigma' (f := fun d (x : Fin (V.arity (τ'' d)) × Fin (V.arity (τ'' d.rev)) × ι)
      => if V.field (τ'' d) x.1 = Sum.inl x.2.2 ∧ V.field (τ'' d.rev) x.2.1 = Sum.inr x.2.2 then
          F τ'' (edgeJoins (Sum.inl ⟨d, x.1⟩) (Sum.inl ⟨d.rev, x.2.1⟩)) else 0),
      ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => edgeJoins (Sum.inl ⟨x.1, x.2.1⟩)
      (Sum.inl ⟨x.1.rev, x.2.2.1⟩)) (fun x hx => ?_) (fun x hx x' hx' he => ?_) (fun Q hQ => ?_)
      fun x _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hj : IsJoining V G τ'' [] (edgeJoins (Sum.inl ⟨x.1, x.2.1⟩)
          (Sum.inl ⟨x.1.rev, x.2.2.1⟩)) := isJoining_edgeJoins ⟨Or.inl ⟨_, hx.1, hx.2⟩,
        by rintro _ _ ⟨⟩ ⟨⟩ h; simp [Fin.ext_iff, Fin.val_rev] at h; omega⟩
      rw [internalEdgeCount_eq_countP hj,
        heads_edgeJoins_two hx.1 hx.2]
      exact ⟨⟨hj, by simp⟩, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      obtain ⟨d, a, b, c⟩ := x
      obtain ⟨d', a', b', c'⟩ := x'
      have hh := congrArg (fun Q => (insertionList V G τ''
        ([] : List (G.variables ι).Point)).filter (isInternalHead Q)) he
      simp only [heads_edgeJoins_two hx.1 hx.2,
        heads_edgeJoins_two hx'.1 hx'.2,
        List.cons.injEq, Sum.inl.injEq, and_true] at hh
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj hh
      obtain rfl := eq_of_heq h2
      obtain rfl : c = c' := Sum.inl.inj (hx.1.symm.trans hx'.1)
      have h3 := congrFun he (Sum.inl ⟨d, a⟩)
      simp only [edgeJoins, if_true, Option.some.injEq, Sum.inl.injEq] at h3
      obtain rfl := eq_of_heq (Sigma.mk.inj h3).2
      rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      obtain ⟨⟨hQj, hlt⟩, hne⟩ := hQ
      obtain ⟨h, hheads⟩ := List.length_eq_one_iff.1 (show ((insertionList V G τ''
          ([] : List (G.variables ι).Point)).filter (isInternalHead Q)).length = 1 by
        rw [← internalEdgeCount_eq_countP hQj]; omega)
      have hmem : ∀ g, isInternalHead Q g → g = h := fun g hg => by
        have : g ∈ (insertionList V G τ'' ([] : List (G.variables ι).Point)).filter
            (isInternalHead Q) := List.mem_filter.2 ⟨mem_insertionList g, hg⟩
        simpa [hheads] using this
      have hh : isInternalHead Q h = true :=
        (List.mem_filter.1 (hheads ▸ List.mem_singleton_self h :)).2
      simp only [isInternalHead, Bool.and_eq_true] at hh hmem
      obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 hh.1
      obtain ⟨hback, hfields, hvert⟩ := hQj h h' hh'
      have hQ_eq : edgeJoins h h' = Q := by
        funext g
        by_cases g1 : g = h
        · subst g1; simp [edgeJoins, hh']
        by_cases g2 : g = h'
        · subst g2; simp [edgeJoins, g1, hback]
        rw [edgeJoins_eq_none_iff.2 ⟨g1, g2⟩]
        cases hg : Q g with
        | none => rfl
        | some g' =>
          exfalso
          obtain ⟨hb', hf', -⟩ := hQj g g' hg
          rcases hf' with ⟨c, e1, e2⟩ | ⟨c, e1, e2⟩
          · exact g1 (hmem g ⟨by simp [hg], by simp [e1]⟩)
          · have := hmem g' ⟨by simp [hb'], by simp [e2]⟩
            subst this
            rw [hh', Option.some.injEq] at hb'
            exact g2 hb'.symm
      rcases h with ⟨d, a⟩ | h
      swap
      · exact h.1.elim0
      rcases h' with ⟨d', b⟩ | h'
      swap
      · exact h'.1.elim0
      obtain rfl : d' = d.rev := by
        have := Fin.val_ne_of_ne (hvert _ _ rfl rfl)
        simp only [Fin.ext_iff, Fin.val_rev]
        simp only at this
        omega
      rcases hfields with ⟨c, e1, e2⟩ | ⟨c, e1, e2⟩
      · exact ⟨⟨d, a, b, c⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, e1, e2⟩, hQ_eq⟩
      · have := hh.2
        simp [e1] at this
  have hdir : ∀ d : Fin (0 + 2), ∑ τ'' : Fin (0 + 2) → V.Monomial,
      ∑ a : Fin (V.arity (τ'' d)), ∑ b : Fin (V.arity (τ'' d.rev)), ∑ c : ι,
        B (τ'' d) (τ'' d.rev) a b c = 0 := by
    intro d
    let e : (Fin (0 + 2) → V.Monomial) ≃ V.Monomial × V.Monomial :=
      { toFun := fun τ'' => (τ'' d, τ'' d.rev)
        invFun := fun z u => if u = d then z.1 else z.2
        left_inv := fun τ'' => funext fun u => by
          by_cases h : u = d
          · simp [h]
          · have : u = d.rev := by
              have := Fin.val_ne_of_ne h
              simp only [Fin.ext_iff, Fin.val_rev]
              omega
            show (if u = d then τ'' d else τ'' d.rev) = τ'' u
            rw [if_neg h, this]
        right_inv := fun z => by
          have : d.rev ≠ d := fun h => by simp [Fin.ext_iff, Fin.val_rev] at h; omega
          simp [this] }
    rw [Fintype.sum_equiv e (fun τ'' => ∑ a : Fin (V.arity (τ'' d)),
        ∑ b : Fin (V.arity (τ'' d.rev)), ∑ c : ι, B (τ'' d) (τ'' d.rev) a b c)
      (fun z => ∑ a, ∑ b, ∑ c, B z.1 z.2 a b c) fun τ'' => rfl, Fintype.sum_prod_type]
    refine Eq.trans ?_ (hcme w p q v)
    rw [Interaction.bracketCoefficient]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm.trans rfl
  show ∑ τ'', ∑ Q ∈ _, F τ'' Q = 0
  simp only [hQsum, hterm, ← hbarMonomial_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hdir, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
    hbarMonomial_zero]

end BVBFV
