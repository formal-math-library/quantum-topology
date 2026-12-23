import Canon.Bridge.Proofs.MullerBasisProof.Normal.PlusDiagram
import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Trivial
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# The class of an edge in a reduced stated skein algebra is not zero

Let `V` be an open subset of a triangulated marked surface which contains the interior, the marked
points and the landing pieces, misses a point of every boundary edge, has no two marked points on
one boundary component and no compact boundary component.  With suitable heights the lift of a
link on an edge has as plus lift in `V` a tangle isotopic to a diagram of Müller's basis: the
vertical band over the slid edge, in the positive order.  So the class of this plus lift in the
reduced stated skein algebra is not zero when `V` has a smooth ideal triangulation, and a
homomorphism which factors over the plus lift does not kill the value of the link.

## Main results

* `Canon.IdealTriangulation.IsEdgeLink.exists_reduced_plusLift_ne_zero`;
* `Canon.IdealTriangulation.IsEdgeLink.apply_liftValue_ne_zero`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {B : ShiftBoxes S}
  {V : TopologicalSpace.Opens S.carrier}

/-- Two boundary points of which one comes before the other are in one boundary component. -/
private lemma connectedComponentIn_eq_of_boundaryPrecedes
    {o : _root_.Manifold.Orientation (𝓡∂ 2) V} {x y : V}
    (h : _root_.Skein.BoundaryPrecedes o x y) :
    connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y := by
  obtain ⟨ψ, hψ, a, -, b, -, ha, hb, -, rfl, rfl⟩ := h
  refine connectedComponentIn_eq ?_
  refine (isPreconnected_range (hψ.1.continuous.comp
    _root_.Skein.HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn ?_ ?_ ?_
  · exact ⟨a.1 1, by rw [Function.comp_apply, ← _root_.Skein.HalfPlaneBoundary.eq_bpt ha]⟩
  · rintro _ ⟨s, rfl⟩
    exact (hψ.2.2.2 _).2 (_root_.Skein.HalfPlaneBoundary.bpt_val_zero s)
  · exact ⟨b.1 1, by rw [Function.comp_apply, ← _root_.Skein.HalfPlaneBoundary.eq_bpt hb]⟩

/-- **The class of an edge is not zero.**  With suitable heights the plus lift of the lift of an
edge link has a nonzero class in the reduced stated skein algebra. -/
theorem IsEdgeLink.exists_reduced_plusLift_ne_zero (hS : S.BoundaryMarked)
    (hV : ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (hcomp : ∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        x = y)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary V, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary V) x))
    (o' : _root_.Manifold.Orientation (𝓡∂ 2) V) {F' E' : Type}
    {lam : _root_.Surface.IdealTriangulation V F' E'} (hlam : lam.IsSmooth (𝓡∂ 2) o')
    (R : Type*) [CommRing R] [Nontrivial R] (c : Rˣ)
    {i : Fin T.numEdges} {L : Link S} (hL : T.IsEdgeLink i L) :
    ∃ (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
      ∀ U, (liftTangle hS H).IsPlusLift V U →
        _root_.Skein.ReducedStatedSkein.ofStatedSkein o' R c
          (_root_.Skein.StatedSkein.mk o' R c U) ≠ 0 := by
  classical
  obtain ⟨⟨hn, hirr, harc⟩, -⟩ := hL
  have : Subsingleton (Fin L.numCurves) := hn ▸ inferInstance
  let j : Fin L.numCurves := ⟨0, hn ▸ zero_lt_one⟩
  have hj : L.isArc j = true := (harc j).1
  have hpd : paramDomain (L.isArc j) = Icc 0 1 := by rw [hj]; rfl
  have hendV : ∀ b, B.slideCurve L.toCurveDiagram j (endParam b) ∈ V := fun b => by
    rw [B.slideCurve_end L.toCurveDiagram hj]
    exact htail _ _ ⟨(Skein.Shift.shiftAngle_mem _).1.le,
      (Skein.Shift.shiftAngle_mem _).2.le⟩
  let x : Bool → V := fun b => ⟨_, hendV b⟩
  have hxb : ∀ b, x b ∈ (𝓡∂ 2).boundary V := fun b => by
    rw [mem_boundary_opens]
    show B.slideCurve L.toCurveDiagram j (endParam b) ∈ S.boundary
    rw [B.slideCurve_end L.toCurveDiagram hj]
    exact B.edgePlace_mem_boundary _ _
  have hxc : ∀ b, connectedComponentIn ((𝓡∂ 2).boundary V) (x b) =
      connectedComponentIn ((𝓡∂ 2).boundary V)
        ⟨L.curve j (endParam b), hPV (L.isTransverse.end_mem_marked hj b)⟩ := fun b =>
    B.connectedComponentIn_tailPath htail ⟨_, L.isTransverse.end_mem_marked hj b⟩ _
      ⟨(Skein.Shift.shiftAngle_mem _).1.le,
        (Skein.Shift.shiftAngle_mem _).2.le⟩
      (by simp only [x]; rw [B.slideCurve_end L.toCurveDiagram hj]; rfl)
  -- heights in the positive order of the slid ends
  let fwd : Prop := _root_.Skein.BoundaryPrecedes o' (x false) (x true)
  let e : Fin L.numCurves → Bool → ℝ := fun _ b =>
    if fwd then (if b then 1 else 0) else (if b then 0 else 1)
  obtain ⟨G, hG, he⟩ := exists_heightField hS L e
  have hne : ∀ i, L.isArc i = true → ∀ a k, L.isArc k = true → ∀ b,
      L.curve i (endParam a) = L.curve k (endParam b) → ¬(i = k ∧ a = b) →
      fieldHeight G L i (endParam a) ≠ fieldHeight G L k (endParam b) := by
    intro i hi a k hk b _ hne
    rw [he i hi a, he k hk b]
    have hab : a ≠ b := fun h => hne ⟨Subsingleton.elim i k, h⟩
    simp only [e]
    cases a <;> cases b <;> first | exact absurd rfl hab | (split_ifs <;> simp_all)
  obtain ⟨r, H⟩ := (hG.isLinkHeight hne).exists_isLiftHeight hS
  refine ⟨_, r, H, fun U hU => ?_⟩
  obtain ⟨γ, U', hiso, hγ, hinj, hcont, hset, hneg⟩ :=
    H.exists_slidTangle hS B hV hPV hcomp htail hn hirr.1 hj hU
  rw [_root_.Skein.StatedSkein.mk_eq_of_isotopic hiso]
  refine _root_.Skein.StatedTangle.IsMullerDiagram.ofStatedSkein_mk_ne_zero hlam c ?_ hneg
  have hr : 0 < r := H.width_pos
  have hproj : Prod.fst '' U'.1.1 = γ '' Icc 0 1 := by
    rw [hset, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(t, 0), ⟨ht, by norm_num⟩, rfl⟩
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary V ↔ t = 0 ∨ t = 1 := by
    intro t ht
    rw [mem_boundary_opens, hγ t ht, ← B.unslideSegment_zero L.toCurveDiagram hj ht,
      B.unslideSegment_mem_boundary_iff L.toCurveDiagram hj ⟨le_rfl, zero_le_one⟩ ht]
  refine ⟨⟨?_, fun z hz => ?_⟩, fun z => ?_, ?_, ?_, ?_⟩
  -- a single arc
  · rw [hproj]
    let γI : unitInterval → V := fun t => γ t
    have hγI : IsEmbedding γI :=
        ((continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
      fun s t h => Subtype.ext (hinj s.2 t.2 h)).isEmbedding
    have hrange : range γI = γ '' Icc 0 1 := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
    refine ⟨0, 1, Fin.elim0, fun _ => γI, fun i => i.elim0, fun _ => ⟨hγI, fun t => ?_⟩,
      fun i => i.elim0, fun i k hik => absurd (Subsingleton.elim i k) hik, fun i => i.elim0,
      ?_, ?_⟩
    · rw [hγb t t.2, Subtype.ext_iff, Subtype.ext_iff]
      rfl
    · rw [iUnion_of_empty, empty_union, iUnion_const, hrange]
    · ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hzb⟩
        rcases (hγb t ht).1 hzb with rfl | rfl
        exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩]
      · rintro ⟨-, rfl | rfl⟩
        · exact ⟨⟨0, by norm_num, rfl⟩, (hγb 0 (by norm_num)).2 (.inl rfl)⟩
        · exact ⟨⟨1, by norm_num, rfl⟩, (hγb 1 (by norm_num)).2 (.inr rfl)⟩
  -- no trivial component
  · rw [hproj] at hz
    by_cases hzD : z ∈ γ '' Icc 0 1
    · rw [(isPreconnected_Icc.image γ hcont).connectedComponentIn hzD] at hz
      exact B.not_isTrivialArc_slideCurve T hPV hcomp htail hgap hirr hj hγ hz
    · rw [connectedComponentIn_eq_empty hzD] at hz
      exact absurd hz.nonempty not_nonempty_empty
  -- without crossings
  · rw [hset]
    refine ⟨fun a ha b hb y hy => ?_⟩
    obtain ⟨⟨t, s⟩, hp, hpa⟩ := ha
    obtain ⟨⟨t', s'⟩, hp', hpb⟩ := hb
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpa
    obtain ⟨h1', h2'⟩ := Prod.mk.inj hpb
    obtain rfl : t = t' := hinj hp.1 hp'.1 (h1.trans h1'.symm)
    refine ⟨(t, (y - fieldHeight G L j t) / r), ⟨hp.1, ?_⟩, Prod.ext h1 ?_⟩
    · rw [← h2, ← h2'] at hy
      constructor
      · rw [le_div_iff₀ hr]
        nlinarith [hy.1, hp.2.1]
      · rw [div_le_iff₀ hr]
        nlinarith [hy.2, hp'.2.2]
    · show fieldHeight G L j t + r * ((y - fieldHeight G L j t) / r) = y
      field_simp
      ring
  -- the positive order
  · intro p hp q hq hpq
    rw [hset] at hp hq
    obtain ⟨⟨t, s⟩, hp, rfl⟩ := hp
    obtain ⟨⟨t', s'⟩, hq, rfl⟩ := hq
    obtain ⟨ψ, hψ, a', -, b', -, ha', hb', -, hea, heb⟩ := id hpq
    obtain ⟨a, rfl⟩ : ∃ a, endParam a = t := by
      rcases (hγb t hp.1).1 ((congrArg (· ∈ (𝓡∂ 2).boundary V) hea).mp ((hψ.2.2.2 _).2 ha')) with
          rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨b, rfl⟩ : ∃ b, endParam b = t' := by
      rcases (hγb t' hq.1).1 ((congrArg (· ∈ (𝓡∂ 2).boundary V) heb).mp ((hψ.2.2.2 _).2 hb')) with
          rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have hγx : ∀ d, γ (endParam d) = x d := fun d =>
      Subtype.ext (hγ _ (by cases d <;> simp [endParam]))
    replace hpq : _root_.Skein.BoundaryPrecedes o' (x a) (x b) := by
      simpa only [_root_.Skein.verticalBand, hγx] using hpq
    have hnot : ¬ _root_.Skein.BoundaryPrecedes o' (x b) (x a) :=
      _root_.Skein.BoundaryDirection.not_boundaryPrecedes_symm (hnc _ (hxb a)) hpq
    have hab : a ≠ b := fun h => hnot (h ▸ hpq)
    have hsame : L.curve j (endParam a) = L.curve j (endParam b) :=
      congrArg Subtype.val (hcomp ⟨_, hPV (L.isTransverse.end_mem_marked hj a)⟩
        ⟨_, hPV (L.isTransverse.end_mem_marked hj b)⟩ (L.isTransverse.end_mem_marked hj a)
        (L.isTransverse.end_mem_marked hj b)
        ((hxc a).symm.trans ((connectedComponentIn_eq_of_boundaryPrecedes hpq).trans (hxc b))))
    have hgap' := H.end_gap j hj a j hj b hsame fun h => hab h.2
    show fieldHeight G L j (endParam a) + r * s < fieldHeight G L j (endParam b) + r * s'
    rw [he j hj a, he j hj b] at hgap' ⊢
    have hs : -1 ≤ s ∧ s ≤ 1 := hp.2
    have hs' : -1 ≤ s' ∧ s' ≤ 1 := hq.2
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [e, fwd, if_pos hpq, Bool.false_eq_true, if_false, if_true] at hgap' ⊢
      rw [show |(0 : ℝ) - 1| = 1 by norm_num] at hgap'
      nlinarith
    · simp only [e, fwd, if_neg hnot, Bool.false_eq_true, if_false, if_true] at hgap' ⊢
      rw [show |(0 : ℝ) - 1| = 1 by norm_num] at hgap'
      nlinarith
    · exact absurd rfl hab
  -- all states are `+`
  · intro _ _ l p hp _
    rcases Int.units_eq_one_or l with rfl | rfl
    · rfl
    · rw [hneg] at hp
      exact absurd hp (notMem_empty p)
  · refine fun ψ _ => ⟨1, fun _ _ l p hp _ => ?_⟩
    rcases Int.units_eq_one_or l with rfl | rfl
    · rfl
    · rw [hneg] at hp
      exact absurd hp (notMem_empty p)

/-- A linear map which gives the classes of the plus lifts does not kill the value of an edge
link. -/
theorem IsEdgeLink.apply_liftValue_ne_zero (hS : S.BoundaryMarked)
    (hV : ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (hcomp : ∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        x = y)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary V, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary V) x))
    (o' : _root_.Manifold.Orientation (𝓡∂ 2) V) {F' E' : Type}
    {lam : _root_.Surface.IdealTriangulation V F' E'} (hlam : lam.IsSmooth (𝓡∂ 2) o')
    {R : Type*} [CommRing R] [Nontrivial R] (c : Rˣ)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) {v : Rˣ}
    (hex : HasLiftExchange hS o v) {A : Type*} [AddCommGroup A] [Module R A]
    (F : _root_.Skein.MullerSkein o (S.marked : Set S.carrier) R (v ^ 2) →ₗ[R] A)
    (ι : _root_.Skein.ReducedStatedSkein o' R c →ₗ[R] A) (hι : Function.Injective ι)
    (hF : ∀ W U, W.IsPlusLift V U →
      F (_root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R (v ^ 2) W) =
        ι (_root_.Skein.ReducedStatedSkein.ofStatedSkein o' R c
          (_root_.Skein.StatedSkein.mk o' R c U)))
    {i : Fin T.numEdges} {L : Link S} (hL : T.IsEdgeLink i L) :
    F (liftValue hS o v L) ≠ 0 := by
  obtain ⟨h, r, H, hne⟩ :=
    hL.exists_reduced_plusLift_ne_zero hS hV hPV hcomp htail hgap hnc o' hlam R c
  obtain ⟨U, hU⟩ := _root_.Skein.StatedTangle.exists_isPlusLift (V := V) hV hPV
    (fun _ hp => hS hp) (fun a b ha hb hab => by rw [hcomp a b ha hb hab]) (liftTangle hS H)
  rw [hex.liftValue_eq_smul_mk H, map_smul, hF _ U hU]
  intro h0
  have h1 : ι (_root_.Skein.ReducedStatedSkein.ofStatedSkein o' R c
      (_root_.Skein.StatedSkein.mk o' R c U)) = 0 := by
    have h2 := congrArg (((v ^ liftExponent L h : Rˣ)⁻¹ : Rˣ).val • ·) h0
    simpa [smul_smul] using h2
  exact hne U hU (hι (h1.trans (map_zero ι).symm))

end Canon.IdealTriangulation

end
