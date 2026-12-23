/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Ideal
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Vertical
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.FanInput
import Canon.Lemmas.Skein.Wall.CutFamily

/-!
# A positively ordered simple diagram as an input of fans

A stated tangle of a glued space of ideal triangles which stands over a simple diagram and is
positively ordered is isotopic to vertical bands over smooth curves and arcs with straight ends,
which are an input for closing up in the fans of the pattern with the numbers of its ends.  The
components of the diagram are the curves and, up to homotopy with fixed ends, the arcs; the
states are those of the tangle; no closed curve is null-homotopic and no arc is homotopic with
fixed ends into a boundary side.

## Main definitions

* `Skein.MullerSmoothing.IsStraightDiagram`: the bands and their relation to the tangle.

## Main statements

* `Skein.MullerSmoothing.exists_isStraightDiagram`: the bands exist.
* `Skein.MullerSmoothing.IsStraightDiagram.not_homotopic_sideSet`,
  `Skein.MullerSmoothing.IsStraightDiagram.not_loopHomotopic_const`: they are non-trivial.
-/

open Set Function Surface Surface.IdealRealization
open scoped Topology ContDiff Manifold

universe u t

noncomputable section

namespace Skein.MullerSmoothing

/-! ### Ends over one point -/

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S]

/-- **Over a point of the boundary lies one end** when the fibres of the bands are intervals and
the projection is a relative multicurve: two ends over one point have one state. -/
theorem eq_of_mem_ends_of_fst_eq {T : StatedTangle I (I.boundary S) ℤˣ} {P : Set S}
    (hD : IsRelMulticurve I P (Prod.fst '' T.1.1))
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) {l l' : ℤˣ} {p q : S × ℝ}
    (hp : p ∈ T.1.2 l) (hq : q ∈ T.1.2 l') (hpq : p.1 = q.1) : l = l' := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB] at hD hf
  rw [he] at hp hq
  have hmem : ∀ j : Fin m, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ bandRect := by
    rintro j t (rfl | rfl) s hs <;> exact ⟨by norm_num, hs⟩
  have key : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j' (t', s')).1 → j = j' ∧ t = t' := by
    intro j j' t ht t' ht' s hs s' hs' e
    by_cases hjj : j = j'
    · subst hjj
      obtain ⟨δ, x, -, -, hinj, -, -, -, hx, hx0, hx1, hax, -⟩ := exists_arc_model h hf hD j
      have hval : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, x (t, s) = t := by
        rintro t (rfl | ht) s hs
        · exact (hx0 _ (hmem j 0 (Or.inl rfl) s hs)).2 rfl
        · obtain rfl : t = 1 := ht
          exact (hx1 _ (hmem j 1 (Or.inr rfl) s hs)).2 rfl
      rw [hax _ (hmem j t ht s hs), hax _ (hmem j t' ht' s' hs'), hval t ht s hs,
        hval t' ht' s' hs'] at e
      exact ⟨rfl, hinj (hval t ht s hs ▸ hx (hmem j t ht s hs))
        (hval t' ht' s' hs' ▸ hx (hmem j t' ht' s' hs')) e⟩
    · exact absurd ⟨_, ⟨_, hmem j' t' ht' s' hs', rfl⟩, e.symm⟩
        (Set.disjoint_left.1 (disjoint_fst_bandPiece h hf (Sum.inr_injective.ne hjj))
          ⟨a j (t, s), ⟨(t, s), hmem j t ht s hs, rfl⟩, rfl⟩)
  obtain ⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩ := hp <;>
    obtain ⟨j', s', hs', ⟨hl', rfl⟩ | ⟨hl', rfl⟩⟩ := hq
  · obtain ⟨rfl, -⟩ := key j j' 0 (Or.inl rfl) 0 (Or.inl rfl) s hs s' hs' hpq
    exact hl.symm.trans hl'
  · obtain ⟨-, h01⟩ := key j j' 0 (Or.inl rfl) 1 (Or.inr rfl) s hs s' hs' hpq
    exact absurd h01 zero_ne_one
  · obtain ⟨-, h01⟩ := key j j' 1 (Or.inr rfl) 0 (Or.inl rfl) s hs s' hs' hpq
    exact absurd h01 one_ne_zero
  · obtain ⟨rfl, -⟩ := key j j' 1 (Or.inr rfl) 1 (Or.inr rfl) s hs s' hs' hpq
    exact hl.symm.trans hl'

end Ends

/-! ### Straight diagrams -/

variable {F : Type u} {E : Type t} [Finite F] {side₀ : F → Fin 3 → E}
  [hs₀ : Fact (SideLeTwo side₀)]

/-- The vertical bands over the closed curves `c` and the arcs `γ`, with the heights `ζ`, `η` and
the half-width `ρ` and with the states `σ`, are a *straight position* of the stated tangle `T`:
they are isotopic to it, the arcs are an input of fans for `P` with the ends numbered by
decreasing height, the components of the projection of `T` are the curves `c` and the arcs `γ₀`,
which are homotopic to the arcs `γ` with fixed ends, and the states are those of `T`. -/
structure IsStraightDiagram (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (P : ClosurePattern side₀)
    {n m : ℕ} (c : Fin n → ℝ → IdealRealization side₀)
    (γ₀ γ : Fin m → ℝ → IdealRealization side₀) (ζ : Fin n → ℝ → ℝ) (η : Fin m → ℝ → ℝ) (ρ : ℝ)
    (σ : Fin m → Bool → ℤˣ) (e : Fin m × Bool ≃ P.End) : Prop where
  /-- The curves and arcs are an input of fans. -/
  isFanInput : P.IsFanInput hsurj c γ e
  /-- The half-width is positive. -/
  pos : 0 < ρ
  /-- The heights of the closed curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (ζ i)
  /-- The heights of the closed curves are periodic. -/
  periodic : ∀ i, Periodic (ζ i) 1
  /-- The heights of the arcs are smooth. -/
  contDiffOn : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)
  /-- The bands form a tangle. -/
  isTangleParam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
    (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ)
  /-- The ends are numbered by decreasing height. -/
  lt_of_num_lt : ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
    η q'.1 (endParam q'.2) < η q.1 (endParam q.2)
  /-- The arcs end transversally. -/
  isTransverseEnd : ∀ q, IsTransverseEnd (orientation (side := side₀)) γ q
  /-- The heights of the ends increase along the boundary. -/
  lt_of_precedes : ∀ q q' : Fin m × Bool, BoundaryPrecedes (orientation (side := side₀))
    (γ q.1 (endParam q.2)) (γ q'.1 (endParam q'.2)) →
    η q.1 (endParam q.2) < η q'.1 (endParam q'.2)
  /-- The bands have the class of the tangle. -/
  mk_eq : Quot.mk StatedTangle.IsotopicB T =
    Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam isTangleParam σ)
  /-- The arcs of the diagram are embedded. -/
  injOn : ∀ k, InjOn (γ₀ k) (Icc 0 1)
  /-- The arcs of the diagram are continuous. -/
  continuousOn : ∀ k, ContinuousOn (γ₀ k) (Icc 0 1)
  /-- The arcs of the diagram meet the boundary exactly at their ends. -/
  mem_boundary_iff : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
    (γ₀ k x ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ x = 0 ∨ x = 1)
  /-- The arcs have the ends of the arcs of the diagram. -/
  endPoint : ∀ q : Fin m × Bool, γ q.1 (endParam q.2) = γ₀ q.1 (endParam q.2)
  /-- The arcs are homotopic to the arcs of the diagram with fixed ends. -/
  homotopicRelEnds : ∀ k, HomotopicRelEnds (γ₀ k) (γ k)
  /-- The curves and arcs sweep out the diagram. -/
  iUnion_eq : (⋃ i, range (c i)) ∪ (⋃ k, γ₀ k '' Icc 0 1) = Prod.fst '' T.1.1
  /-- The arcs are components of the diagram. -/
  component_arc : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
    connectedComponentIn (Prod.fst '' T.1.1) (γ₀ k x) = γ₀ k '' Icc 0 1
  /-- The closed curves are components of the diagram. -/
  component_curve : ∀ i x, connectedComponentIn (Prod.fst '' T.1.1) (c i x) = range (c i)
  /-- The states are those of the ends of the tangle over the same points. -/
  state_eq : ∀ l, ∀ p ∈ T.1.2 l, ∀ q : Fin m × Bool,
    p.1 = γ q.1 (endParam q.2) → σ q.1 q.2 = l

/-- **A positively ordered tangle over a simple diagram has a straight position** for a pattern
of closures with the numbers of its ends. -/
theorem exists_isStraightDiagram (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀))
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : IdealRealization side₀, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    (hT : T.IsPositivelyOrdered (orientation (side := side₀))) :
    ∃ (n m : ℕ) (c : Fin n → ℝ → IdealRealization side₀)
      (γ₀ γ : Fin m → ℝ → IdealRealization side₀) (ζ : Fin n → ℝ → ℝ) (η : Fin m → ℝ → ℝ) (ρ : ℝ)
      (σ : Fin m → Bool → ℤˣ) (num : BoundarySide side₀ → ℕ)
      (hev : Even (Nat.card (Σ b, Fin (num b))))
      (e : Fin m × Bool ≃ (ClosurePattern.ofNum num hev).End),
      IsStraightDiagram hsurj T (ClosurePattern.ofNum num hev) c γ₀ γ ζ η ρ σ e := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  obtain ⟨n, m, c, γ₀, ζ, η, ρ, σ, h, hρ, hc, hsm, hd, hbd, hinj, hne, hζ, hη, hU, hmk, hsub⟩ :=
    exists_vertical_of_ordConnected T hD hf
  obtain ⟨γ, h', hends, hhom, htr, hmk', hfan⟩ := exists_isFanInput hsurj hc hsm hd hbd hinj hne
    hρ hη h
    (lt_of_boundaryPrecedes_of_subset h hT hsub)
  obtain ⟨num, hev, e, hside, hlt⟩ := exists_numbering_verticalBand h'
  have hendq : ∀ q : Fin m × Bool, γ q.1 (endParam q.2) = γ₀ q.1 (endParam q.2) := by
    rintro ⟨k, b⟩
    cases b <;> simp [endParam, hends k]
  -- the components
  let piece : Fin n ⊕ Fin m → Set (IdealRealization side₀) :=
    Sum.elim (fun i => range (c i)) fun k => γ₀ k '' Icc 0 1
  have hpU : ⋃ k, piece k = Prod.fst '' T.1.1 := by
    rw [← hU, iUnion_sum]
    rfl
  have hcl : ∀ k, IsClosed (piece k) := by
    rintro (i | k)
    · rw [show piece (Sum.inl i) = c i '' Icc 0 (0 + 1) from
        ((hc.periodic i).image_Icc one_pos 0).symm]
      exact (isCompact_Icc.image (hc.contMDiff i).continuous).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hsm k).continuousOn).isClosed
  have hdis : Pairwise (Function.onFun Disjoint piece) := by
    rintro (i | k) (i' | k') hkk <;> refine Set.disjoint_left.2 ?_
    · rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
      exact hkk (congrArg Sum.inl (hc.eq_imp i i' x x' hx'.symm).1)
    · rintro _ ⟨x, rfl⟩ ⟨x', hx', e'⟩
      exact hne k' i x x' hx' e'
    · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx'⟩
      exact hne k i' x' x hx hx'.symm
    · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e'⟩
      exact hkk (congrArg Sum.inr (hinj k k' x hx x' hx' e'.symm).1)
  have hconn : ∀ k, IsPreconnected (piece k) := by
    rintro (i | k)
    · exact (isConnected_range (hc.contMDiff i).continuous).isPreconnected
    · exact isPreconnected_Icc.image _ (hsm k).continuousOn
  refine ⟨n, m, c, γ₀, γ, ζ, η, ρ, σ, num, hev, e,
    { isFanInput := hfan _ e hside hlt
      pos := hρ
      contDiff := fun i => (hζ i).1
      periodic := fun i => (hζ i).2
      contDiffOn := hη
      isTangleParam := h'
      lt_of_num_lt := hlt
      isTransverseEnd := htr
      lt_of_precedes := fun q q' hpr =>
        lt_of_boundaryPrecedes_of_subset h hT hsub q q' (hendq q ▸ hendq q' ▸ hpr)
      mk_eq := hmk.trans (hmk' σ)
      injOn := fun k x hx x' hx' e' => (hinj k k x hx x' hx' e').2
      continuousOn := fun k => (hsm k).continuousOn
      mem_boundary_iff := hbd
      endPoint := hendq
      homotopicRelEnds := hhom
      iUnion_eq := hU
      component_arc := fun k x hx => ?_
      component_curve := fun i x => ?_
      state_eq := fun l p hp q hpq => ?_ }⟩
  · rw [← hpU]
    exact connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn
      (k := Sum.inr k) ⟨x, hx, rfl⟩
  · rw [← hpU]
    exact connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn
      (k := Sum.inl i) (mem_range_self x)
  · refine eq_of_mem_ends_of_fst_eq hD.1 hf
      (p := verticalBand (γ₀ q.1) (η q.1) ρ (endParam q.2, 0)) (hsub _ ?_) hp ?_
    · obtain ⟨k, b⟩ := q
      refine ⟨k, 0, by norm_num, ?_⟩
      cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [hpq, hendq]
      rfl

namespace IsStraightDiagram

variable {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {P : ClosurePattern side₀} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ₀ γ : Fin m → ℝ → IdealRealization side₀}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End}

/-- A tangle without the state `-` has the states `+` in its straight position. -/
theorem state_eq_one (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) (hneg : T.1.2 (-1) = ∅) :
    σ = fun _ _ => 1 := by
  funext k b
  have hI : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
  obtain ⟨p, hp, hpz⟩ : γ₀ k (endParam b) ∈ Prod.fst '' T.1.1 :=
    h.iUnion_eq.subset (Or.inr (mem_iUnion.2 ⟨k, _, hI, rfl⟩))
  have hb : γ₀ k (endParam b) ∈ (𝓡∂ 2).boundary (IdealRealization side₀) :=
    (h.mem_boundary_iff k _ hI).2 (by cases b <;> simp [endParam])
  obtain ⟨n', m', c', a', τ, h', hB, he⟩ := T.2
  rw [hB] at hp
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h'.exists_end_of_mem_boundary hp
    (TangleStack.mem_boundary_prod_real_iff.2 (hpz ▸ hb))
  obtain ⟨l, hl⟩ : ∃ l, a' j (t, s) ∈ T.1.2 l := by
    rcases ht with rfl | rfl
    · exact ⟨τ j false, by rw [he]; exact ⟨j, s, hs, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨τ j true, by rw [he]; exact ⟨j, s, hs, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [h.state_eq l _ hl (k, b) (by rw [hpz, h.endPoint (k, b)])]
  rcases Int.units_eq_one_or l with rfl | rfl
  · rfl
  · rw [hneg] at hl
    exact absurd hl (notMem_empty _)

/-- **No arc is homotopic with fixed ends into a boundary side**, the diagram having no trivial
arc. -/
theorem not_homotopic_sideSet (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) :
    ¬ ∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ ClosurePattern.sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1 := by
  rintro ⟨k, b, G, hG, hG0, hG1, hGe⟩
  obtain ⟨G₀, hG₀, h00, h01, h0e⟩ := h.homotopicRelEnds k
  have he0 : γ k 0 = γ₀ k 0 := h.endPoint (k, false)
  have he1 : γ k 1 = γ₀ k 1 := h.endPoint (k, true)
  set H : ℝ × ℝ → IdealRealization side₀ :=
    fun q => if q.1 ≤ 1 / 2 then G₀ (2 * q.1, q.2) else G (2 * q.1 - 1, q.2) with hH
  have hsplit : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 =
      Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (hG₀.comp (f := fun q : ℝ × ℝ => (2 * q.1, q.2)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2⟩).congr fun q hq => ?_
      simp only [hH, if_pos hq.1.2, comp_apply]
    · refine (hG.comp (f := fun q : ℝ × ℝ => (2 * q.1 - 1, q.2)) (by fun_prop)
        fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩).congr fun q hq => ?_
      simp only [hH, comp_apply]
      split_ifs with hle
      · have e : q.1 = 1 / 2 := le_antisymm hle hq.1.1
        rw [e]
        norm_num
        rw [h01 _ hq.2, hG0 _ hq.2]
      · rfl
  have htriv := IdealRealization.isTrivialArc_image_of_homotopy_boundary hsurj (h.continuousOn k)
    (h.injOn k) (h.mem_boundary_iff k) hHc
    (fun x hx => by simp only [hH]; rw [if_pos (by norm_num), mul_zero, h00 x hx])
    (fun x hx => by
      simp only [hH]
      rw [if_neg (by norm_num)]
      norm_num
      exact ClosurePattern.boundary_eq_iUnion_sideSet.superset (mem_iUnion.2 ⟨b, hG1 x hx⟩))
    (fun u hu => by
      simp only [hH]
      split_ifs with hle
      · exact h0e _
      · have := hGe (2 * u - 1) ⟨by linarith [not_le.1 hle], by linarith [hu.2]⟩
        exact ⟨this.1.trans he0, this.2.trans he1⟩)
  exact hD.2 _ (h.component_arc k 0 ⟨le_rfl, zero_le_one⟩ ▸ htriv)

/-- Every closed curve is a loop of the diagram: a simple closed curve off the boundary which
bounds no disc. -/
theorem isSimpleClosedCurve_and_not_boundsDisk (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) (i : Fin n) :
    IsSimpleClosedCurve (range (c i)) ∧ ¬ BoundsDisk (range (c i)) := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have hc := h.isFanInput.isCurveSystem
  obtain ⟨n', m', C, A, hC, hA, hCd, hAd, hCA, hU, -⟩ := hD.1
  let piece : Fin n' ⊕ Fin m' → Set (IdealRealization side₀) :=
    Sum.elim C fun j => range (A j)
  have hpU : ⋃ k, piece k = Prod.fst '' T.1.1 := by
    rw [hU, iUnion_sum]
    rfl
  have hcl : ∀ k, IsClosed (piece k) := by
    rintro (j | j)
    · obtain ⟨g, hg, hgr⟩ := (hC j).1
      rw [show piece (Sum.inl j) = range g from hgr.symm]
      exact (isCompact_range hg.continuous).isClosed
    · exact (isCompact_range (hA j).1.continuous).isClosed
  have hdis : Pairwise (Function.onFun Disjoint piece) := by
    rintro (j | j) (j' | j') hjj
    exacts [hCd fun e' => hjj (congrArg Sum.inl e'), hCA j j', (hCA j' j).symm,
      hAd fun e' => hjj (congrArg Sum.inr e')]
  have hconn : ∀ k, IsPreconnected (piece k) := by
    rintro (j | j)
    · obtain ⟨g, hg, hgr⟩ := (hC j).1
      rw [show piece (Sum.inl j) = range g from hgr.symm]
      exact (isConnected_range hg.continuous).isPreconnected
    · exact (isConnected_range (hA j).1.continuous).isPreconnected
  have hx : c i 0 ∈ ⋃ k, piece k := by
    rw [hpU, ← h.iUnion_eq]
    exact Or.inl (mem_iUnion.2 ⟨i, mem_range_self 0⟩)
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have heq : range (c i) = piece k := by
    rw [← h.component_curve i 0, ← hpU]
    exact connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hk
  rcases k with j | j
  · rw [heq]
    exact ⟨(hC j).1, (hC j).2.1⟩
  · obtain ⟨t, ht⟩ := heq.ge (mem_range_self (0 : unitInterval))
    exact absurd (ht ▸ ((hA j).2 0).2 (Or.inl rfl))
      (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (hc.isInteriorPoint i t))

/-- **No closed curve is null-homotopic**, no loop of the diagram bounding a disc. -/
theorem not_loopHomotopic_const (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) :
    ¬ ∃ (i : Fin n) (x : IdealRealization side₀), LoopHomotopic (c i) fun _ => x := by
  rintro ⟨i, x, hix⟩
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).secondCountableTopology
  exact (h.isSimpleClosedCurve_and_not_boundsDisk hD i).2
    (boundsDisk_range_of_loopHomotopic_const
      (fun t t' e' => (h.isFanInput.isCurveSystem.eq_imp i i t t' e').2) hix)

end IsStraightDiagram

end Skein.MullerSmoothing
