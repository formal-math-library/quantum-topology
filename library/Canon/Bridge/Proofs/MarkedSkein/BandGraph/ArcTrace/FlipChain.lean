/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace.QuadLift
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Lemmas.FareySet.BoundaryLabels
import Canon.Lemmas.FareySet.CompatibleFamily
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Quad
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ClusterBounds
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipRelation

/-!
# Flips inside a smooth model

A function of pairs of cusps that is invariant under the deck group and satisfies the Ptolemy
relation is carried along the flips of the triangulations on the Farey set: every such
triangulation has a triangulation of the model with the same pairs of cusps, and the classes of
its edges in the algebra of links at `v = 1` have these values.

## Main definitions

* `Canon.MarkedSurface.IsPtolemyFunction`: invariant functions with the Ptolemy relation.
* `Canon.IdealTriangulation.IsArcModel`: a triangulation of the model with the pairs and the values
  of a triangulation on the Farey set.

## Main results

* `Canon.IdealTriangulation.IsArcModel.exists_flip`: one flip.
* `Canon.IdealTriangulation.IsArcModel.exists_of_reflTransGen`: a chain of flips.
-/

noncomputable section

open Set Filter FareySet
open scoped Topology Manifold

namespace Canon

namespace MarkedSurface

/-- A function of pairs of cusps with the properties of lengths: invariant under deck
transformations, not zero, and with the Ptolemy relation in every quadrilateral. -/
structure IsPtolemyFunction (G : Type*) {C K : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [Field K] (lam : Sym2 C → K) : Prop where
  /-- The function is invariant. -/
  map_smul : ∀ (g : G) {s : Sym2 C}, ¬ s.IsDiag → lam (Sym2.map (fun x => g • x) s) = lam s
  /-- The function has no zero at pairs of different cusps. -/
  ne_zero : ∀ {s : Sym2 C}, ¬ s.IsDiag → lam s ≠ 0
  /-- The Ptolemy relation. -/
  ptolemy : ∀ {a b c d : C}, sbtw a b c → sbtw c d a →
    lam s(a, c) * lam s(b, d) = lam s(a, b) * lam s(c, d) + lam s(a, d) * lam s(b, c)

end MarkedSurface

namespace IdealTriangulation

open Canon.MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Finset S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {X : MarkedSurface} {h : X.carrier ≃ₜ S} {K : Type*} [Field K]
  {Θ : MullerAlgebra X ℤ 1 →+* K} {lam : Sym2 C → K}

/-- The edges of the triangulation `U` of the model, labelled by `τ`, have the pairs of cusps of
the edges of `V`, are interior where these are inner, and their classes have the values of
`lam` at these pairs. -/
def IsArcModel (h : X.carrier ≃ₜ S) (Θ : MullerAlgebra X ℤ 1 →+* K) (lam : Sym2 C → K)
    (V : FareySet.IdealTriangulation G p cusp ι) (U : IdealTriangulation X)
    (τ : ι ≃ Fin U.numEdges) : Prop :=
  ∀ j, (V.IsInnerEdge j → (U.edge (τ j)).IsInterior) ∧
    ∃ u a b, IsLiftedArc p cusp (fun t : unitInterval => h (U.edge (τ j) t)) u a b ∧
      V.label s(a, b) = some j ∧
      ∀ L, U.IsEdgeLink (τ j) L → Θ (MullerAlgebra.mk ℤ 1 L) = lam s(a, b)

namespace IsArcModel

variable {V : FareySet.IdealTriangulation G p cusp ι} {U : IdealTriangulation X}
  {τ : ι ≃ Fin U.numEdges}

/-- A lifted parametrisation of an edge of the model has the label and the value of that edge. -/
theorem label_and_value [T2Space S] [CompactSpace S] (hU : IsArcModel h Θ lam V U τ)
    (hlam : IsPtolemyFunction G lam) (hM : h '' (X.marked : Set X.carrier) = ↑M)
    (k : Fin U.numEdges) {ψ : ℝ → X.carrier} (hψ : ContinuousOn ψ (Icc 0 1))
    (h0 : ψ 0 ∈ X.marked) (h1 : ψ 1 ∈ X.marked) (hinj : InjOn ψ (Ioo 0 1))
    (himg : ψ '' Ioo (0 : ℝ) 1 = (U.edge k).inner) {u : Ioo (0 : ℝ) 1 → E} {a b : C}
    (hu : IsLiftedArc p cusp (fun t : unitInterval => h (ψ t)) u a b) :
    V.label s(a, b) = some (τ.symm k) ∧
      ∀ L, U.IsEdgeLink k L → Θ (MullerAlgebra.mk ℤ 1 L) = lam s(a, b) := by
  obtain ⟨j, rfl⟩ := τ.surjective k
  rw [τ.symm_apply_apply]
  obtain ⟨-, u', a', b', hu', hlab, hval⟩ := hU j
  obtain ⟨g, hg⟩ := (U.edge (τ j)).exists_smul_pair_eq hM V hψ h0 h1 hinj himg hu' hu
  have hd : ¬ (s(a', b') : Sym2 C).IsDiag := fun hd => by
    rw [V.label_eq_none_of_isDiag _ hd] at hlab
    exact Option.some_ne_none j hlab.symm
  rw [← hg, V.label_smul, hlam.map_smul g hd]
  exact ⟨hlab, hval⟩

end IsArcModel

/-- The paths on the sides of the quadrilateral in coordinates. -/
def quarterPath (a b t : ℝ) : ℝ × ℝ := (a * √(1 - t), b * √t)

/-- The open quarter arcs are parametrised by the open interval. -/
lemma bijOn_quarterPath {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    BijOn (quarterPath a b) (Ioo 0 1) (quarterArc a b) := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb' : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  refine ⟨fun t ht => ⟨?_, ?_, ?_⟩, fun t ht t' ht' e => ?_, fun q hq => ⟨q.2 ^ 2, ?_, ?_⟩⟩
  · simp only [quarterPath, ← mul_assoc, ha', one_mul]
    exact Real.sqrt_pos.2 (by linarith [ht.2])
  · simp only [quarterPath, ← mul_assoc, hb', one_mul]
    exact Real.sqrt_pos.2 ht.1
  · simp only [quarterPath, mul_pow, Real.sq_sqrt ht.1.le,
      Real.sq_sqrt (sub_nonneg.2 ht.2.le)]
    linear_combination (1 - t) * ha' + t * hb'
  · have e' := congrArg (fun q : ℝ × ℝ => q.2 ^ 2) e
    simp only [quarterPath, mul_pow, Real.sq_sqrt ht.1.le, Real.sq_sqrt ht'.1.le] at e'
    exact mul_left_cancel₀ (fun hz => by simp [pow_two, hb'] at hz) e'
  · obtain ⟨h1, h2, h3⟩ := hq
    have h1' : q.1 ≠ 0 := fun e => by simp [e] at h1
    have h2' : q.2 ≠ 0 := fun e => by simp [e] at h2
    constructor <;> nlinarith [sq_pos_of_ne_zero h1', sq_pos_of_ne_zero h2']
  · obtain ⟨h1, h2, h3⟩ := hq
    refine Prod.ext ?_ ?_ <;>
      simp only [quarterPath, show 1 - q.2 ^ 2 = q.1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    · rcases ha with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [abs_of_neg (by linarith)]; ring
    · rcases hb with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [abs_of_neg (by linarith)]; ring

/-- The horizontal diameter is parametrised by the open interval. -/
lemma bijOn_equatorPath :
    BijOn (fun t : ℝ => ((2 * t - 1, 0) : ℝ × ℝ)) (Ioo 0 1) seamEquator := by
  refine ⟨fun t ht => ⟨rfl, by constructor <;> linarith [ht.1, ht.2]⟩, fun t _ t' _ e => ?_,
    fun q hq => ⟨(q.1 + 1) / 2, by constructor <;> linarith [hq.2.1, hq.2.2],
      Prod.ext (by simp; ring) hq.1.symm⟩⟩
  have := congrArg Prod.fst e
  simp only at this
  linarith

namespace IsArcModel

variable {V V' : FareySet.IdealTriangulation G p cusp ι} {U : IdealTriangulation X}
  {τ : ι ≃ Fin U.numEdges}

/-- **One flip.**  If a triangulation of the model has the pairs and values of a triangulation on
the Farey set, then so has a triangulation of the model for each of its flips. -/
theorem exists_flip [T2Space S] [CompactSpace S] (hU : IsArcModel h Θ lam V U τ)
    (hlam : IsPtolemyFunction G lam) (hb : X.BoundaryMarked)
    (hM : h '' (X.marked : Set X.carrier) = ↑M) {i : ι} (hf : V.IsFlip V' i) :
    ∃ (U' : IdealTriangulation X) (τ' : ι ≃ Fin U'.numEdges), IsArcModel h Θ lam V' U' τ' := by
  have := V.isFareyAction
  have hint : τ i ∈ U.gluing.interiorEdges := by
    have := (hU i).1 (FareySet.IdealTriangulation.isInnerEdge_of_isFlip hf)
    simpa [TriangleGluing.interiorEdges, TriangleGluing.IsInteriorEdge, TriangleGluing.incidences,
      gluing] using U.ncard_interior (τ i) this
  obtain ⟨f₁, k₁, f₂, k₂, hne, h₁, h₂⟩ := U.exists_side_eq_side hb hint
  have hside : U.side f₁ k₁ = U.side f₂ k₂ := h₁.trans h₂.symm
  obtain ⟨Φ, hQ⟩ := U.exists_isSmoothQuad hne hside
  obtain ⟨U', hn, -, hdiag, hedge⟩ := hQ.exists_isFlip hne hside
  obtain ⟨lX, lY, lA, lB, lC, lD, m, m₁, m₂, hE, hY⟩ := hQ.exists_exchange_links hne hside hb
  have hrel := (hE.relations ℤ 1).1
  simp only [one_zpow, Units.val_one] at hrel
  simp only [Algebra.smul_def, map_one, one_mul] at hrel
  obtain ⟨cu, hcu⟩ := hQ.exists_cusp_of_corner hM V
  -- the six paths
  have hquarter : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ {k : Fin U.numEdges},
      BijOn Φ (quarterArc a b) (U.edge k).inner →
      V.label s(cu (a, 0), cu (0, b)) = some (τ.symm k) ∧
        ∀ L, U.IsEdgeLink k L →
          Θ (MullerAlgebra.mk ℤ 1 L) = lam s(cu (a, 0), cu (0, b)) := by
    intro a b ha hb' k hk
    have hc : Continuous (quarterPath a b) := by unfold quarterPath; fun_prop
    have e0 : quarterPath a b 0 = (a, 0) := by simp [quarterPath]
    have e1 : quarterPath a b 1 = (0, b) := by simp [quarterPath]
    have hcorner : ((a, 0) : ℝ × ℝ) ∈ quadCorners ∧ ((0, b) : ℝ × ℝ) ∈ quadCorners := by
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [quadCorners]
    obtain ⟨u, hu⟩ := hcu _ hc (e0 ▸ hcorner.1) (e1 ▸ hcorner.2)
      ((bijOn_quarterPath ha hb').mapsTo.mono_right (quarterArc_subset_quadBody a b))
    rw [e0, e1] at hu
    refine hU.label_and_value hlam hM k (ψ := fun t => Φ (quarterPath a b t))
      (hQ.continuousOn.comp hc.continuousOn fun t ht => ?_) ?_ ?_
      (hk.injOn.comp (bijOn_quarterPath ha hb').injOn (bijOn_quarterPath ha hb').mapsTo) ?_ hu
    · show (quarterPath a b t).1 ^ 2 + (quarterPath a b t).2 ^ 2 ≤ 1
      simp only [quarterPath, mul_pow, Real.sq_sqrt ht.1, Real.sq_sqrt (sub_nonneg.2 ht.2)]
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num
    · simp only [e0]
      exact hQ.apply_mem_marked_of_mem_quadCorners hcorner.1
    · simp only [e1]
      exact hQ.apply_mem_marked_of_mem_quadCorners hcorner.2
    · rw [← image_image Φ, (bijOn_quarterPath ha hb').image_eq, hk.image_eq]
  obtain ⟨hen, vA⟩ := hquarter (.inl rfl) (.inl rfl) hQ.northEast
  obtain ⟨hnw, vB⟩ := hquarter (.inr rfl) (.inl rfl) hQ.northWest
  obtain ⟨hws, vC⟩ := hquarter (.inr rfl) (.inr rfl) hQ.southWest
  obtain ⟨hse, vD⟩ := hquarter (.inl rfl) (.inr rfl) hQ.southEast
  set e := cu (1, 0)
  set n := cu (0, 1)
  set w := cu (-1, 0)
  set s := cu (0, -1)
  obtain ⟨hew, vX⟩ : V.label s(w, e) = some i ∧
      ∀ L, U.IsEdgeLink (τ i) L → Θ (MullerAlgebra.mk ℤ 1 L) = lam s(w, e) := by
    obtain ⟨u, hu⟩ := hcu (fun t : ℝ => (2 * t - 1, 0)) (by fun_prop)
      (by norm_num [quadCorners]) (by norm_num [quadCorners])
      fun t ht => seamDisc_subset_quadBody (show (2 * t - 1) ^ 2 + (0 : ℝ) ^ 2 < 1 by
        nlinarith [ht.1, ht.2])
    norm_num at hu
    have hk := hQ.equator
    rw [h₁] at hk
    have := hU.label_and_value hlam hM (τ i) (ψ := fun t : ℝ => Φ (2 * t - 1, 0))
      (hQ.continuousOn.comp (by fun_prop) fun t ht =>
        show (2 * t - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 by nlinarith [ht.1, ht.2])
      (by norm_num; exact hQ.apply_mem_marked_of_mem_quadCorners (by simp [quadCorners]))
      (by norm_num; exact hQ.apply_mem_marked_of_mem_quadCorners (by simp [quadCorners]))
      (hk.injOn.comp bijOn_equatorPath.injOn bijOn_equatorPath.mapsTo)
      (by rw [← image_image Φ, bijOn_equatorPath.image_eq, hk.image_eq]) hu
    rwa [τ.symm_apply_apply] at this
  have een : V.IsEdge s(e, n) := V.isEdge_of_label_eq_some hen
  have enw : V.IsEdge s(w, n) := V.isEdge_of_label_eq_some hnw
  have ews : V.IsEdge s(w, s) := V.isEdge_of_label_eq_some hws
  have ese : V.IsEdge s(e, s) := V.isEdge_of_label_eq_some hse
  have ewe : V.IsEdge s(w, e) := V.isEdge_of_label_eq_some hew
  -- the top and the bottom differ
  have hns : n ≠ s := by
    intro hns
    have hsq := U.isSquare_of_side_eq hne hside
    obtain ⟨-, -, -, hlm⟩ := hsq.sides_ne (U.not_transGen_nextCorner hb)
    rw [← hns, hen] at hse
    exact hlm (τ.symm.injective (Option.some.inj hse))
  -- the four cusps in cyclic order
  have hsq : (V.IsLiftedSquare n e s w ∨ V.IsLiftedSquare n w s e) := by
    have hopp : (sbtw e n w ∧ sbtw w s e) ∨ (sbtw e s w ∧ sbtw w n e) := by
      rcases sbtw_or_sbtw een.ne ewe.ne.symm enw.ne.symm with h3 | h3 <;>
        rcases sbtw_or_sbtw ese.ne ewe.ne.symm ews.ne.symm with h4 | h4
      · exact absurd (V.face_unique h3 h4 een (V.isEdge_comm.1 enw) ese (V.isEdge_comm.1 ews)) hns
      · exact .inl ⟨h3, h4.cyclic_left⟩
      · exact .inr ⟨h4, h3.cyclic_left⟩
      · exact absurd (V.face_unique h3.cyclic_left h4.cyclic_left enw (V.isEdge_comm.1 een) ews
          (V.isEdge_comm.1 ese)) hns
    have key : ∀ {a b : C}, sbtw e a w → sbtw w b e → sbtw a w b ∧ sbtw b e a := by
      intro a b ha hb'
      obtain ⟨L', hbot, hL⟩ := exists_linearOrder_sbtw e
      have := hbot a
      have := hbot b
      have := hbot w
      simp only [hL] at *
      grind
    rcases hopp with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain ⟨k3, k4⟩ := key h3 h4
      exact .inr ⟨k3, k4, V.isEdge_comm.1 enw, ews, V.isEdge_comm.1 ese, een, ewe⟩
    · obtain ⟨k3, k4⟩ := key h3 h4
      exact .inl ⟨k4, k3, V.isEdge_comm.1 een, ese, V.isEdge_comm.1 ews, enw,
        V.isEdge_comm.1 ewe⟩
  have hnew : V'.label s(s, n) = some i := by
    rw [Sym2.eq_swap]
    rcases hsq with hs | hs
    · exact hf.label_diagonal hs (by rwa [Sym2.eq_swap])
    · exact hf.label_diagonal hs hew
  -- the relation
  have hpt : lam s(s, n) * lam s(w, e) =
      lam s(w, n) * lam s(e, s) + lam s(e, n) * lam s(w, s) := by
    rcases hsq with hs | hs
    · have := hlam.ptolemy hs.1 hs.2.1
      rw [Sym2.eq_swap (a := n) (b := s), Sym2.eq_swap (a := e) (b := w),
        Sym2.eq_swap (a := n) (b := e), Sym2.eq_swap (a := s) (b := w),
        Sym2.eq_swap (a := n) (b := w)] at this
      linear_combination this
    · have := hlam.ptolemy hs.1 hs.2.1
      rw [Sym2.eq_swap (a := n) (b := s), Sym2.eq_swap (a := n) (b := w),
        Sym2.eq_swap (a := s) (b := e), Sym2.eq_swap (a := n) (b := e)] at this
      linear_combination this
  have vY : Θ (MullerAlgebra.mk ℤ 1 lY) = lam s(s, n) := by
    have hrel' := congrArg Θ hrel
    simp only [map_mul, map_add] at hrel'
    rw [vX lX (h₁ ▸ hE.isEdgeLink_diagonal), vA lA hE.isEdgeLink_northEast,
      vB lB hE.isEdgeLink_northWest, vC lC hE.isEdgeLink_southWest,
      vD lD hE.isEdgeLink_southEast] at hrel'
    refine mul_left_cancel₀ (hlam.ne_zero (s := s(w, e)) (Sym2.mk_isDiag_iff.not.2 ewe.ne)) ?_
    rw [hrel']
    linear_combination -hpt
  refine ⟨U', τ.trans (finCongr hn), fun j => ⟨fun hj => ?_, ?_⟩⟩ <;>
    rcases eq_or_ne j i with rfl | hji
  · show (U'.edge (Fin.cast hn (τ j))).IsInterior
    rw [← h₁, hdiag]
    rintro _ ⟨t, ht, rfl⟩
    exact hQ.mem_interior hne hside (seamDiameter_subset ⟨rfl, by
      constructor <;> linarith [ht.1, ht.2]⟩)
  · show (U'.edge (Fin.cast hn (τ j))).IsInterior
    rw [hedge (τ j) (fun e' => hji (τ.injective (e'.trans h₁)))]
    exact (hU j).1 ((V.isInnerEdge_iff_of_isFlip hf j).1 hj)
  · show ∃ u a b, IsLiftedArc p cusp
      (fun t : unitInterval => h (U'.edge (Fin.cast hn (τ j)) t)) u a b ∧
      V'.label s(a, b) = some j ∧
      ∀ L, U'.IsEdgeLink (Fin.cast hn (τ j)) L → Θ (MullerAlgebra.mk ℤ 1 L) = lam s(a, b)
    have hd : U'.edge (Fin.cast hn (τ j)) = hQ.diagonal hne hside := by rw [← h₁]; exact hdiag
    obtain ⟨u, hu⟩ := hcu (fun t : ℝ => (0, 2 * t - 1)) (by fun_prop)
      (by norm_num [quadCorners]) (by norm_num [quadCorners])
      fun t ht => seamDisc_subset_quadBody (show (0 : ℝ) ^ 2 + (2 * t - 1) ^ 2 < 1 by
        nlinarith [ht.1, ht.2])
    norm_num at hu
    refine ⟨u, s, n, ?_, hnew, fun L hL => ?_⟩
    · rw [hd]
      exact hu
    · rw [hL.mk_eq_mk (hY U' _ hd) hb]
      exact vY
  · show ∃ u a b, IsLiftedArc p cusp
      (fun t : unitInterval => h (U'.edge (Fin.cast hn (τ j)) t)) u a b ∧
      V'.label s(a, b) = some j ∧
      ∀ L, U'.IsEdgeLink (Fin.cast hn (τ j)) L → Θ (MullerAlgebra.mk ℤ 1 L) = lam s(a, b)
    have he := hedge (τ j) (fun e' => hji (τ.injective (e'.trans h₁)))
    obtain ⟨-, u, a, b, hu, hlab, hval⟩ := hU j
    refine ⟨u, a, b, by rw [he]; exact hu, (hf.2 _ j hji).1 hlab, fun L hL => hval L ?_⟩
    unfold IsEdgeLink at hL ⊢
    rwa [he] at hL

/-- **A chain of flips.** -/
theorem exists_of_reflTransGen [T2Space S] [CompactSpace S] (hU : IsArcModel h Θ lam V U τ)
    (hlam : IsPtolemyFunction G lam) (hb : X.BoundaryMarked)
    (hM : h '' (X.marked : Set X.carrier) = ↑M)
    (hV : Relation.ReflTransGen
      (fun A B : FareySet.IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i) V V') :
    ∃ (U' : IdealTriangulation X) (τ' : ι ≃ Fin U'.numEdges), IsArcModel h Θ lam V' U' τ' := by
  induction hV with
  | refl => exact ⟨U, τ, hU⟩
  | tail _ hstep ih =>
    obtain ⟨U', τ', hU'⟩ := ih
    obtain ⟨i, hi⟩ := hstep
    exact hU'.exists_flip hlam hb hM hi

end IsArcModel

end IdealTriangulation

end Canon

end
