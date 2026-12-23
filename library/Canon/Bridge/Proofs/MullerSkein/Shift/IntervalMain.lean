/-
The trivial arc over an interval of marked points goes to zero under the plus lift.
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcMain
import Canon.Bridge.Proofs.MullerSkein.Shift.CollarZero
import Canon.Bridge.Proofs.MullerSkein.Shift.EdgeCollar
import Canon.Bridge.Proofs.MullerSkein.Shift.EdgeStripChart
import Canon.Bridge.Proofs.MullerSkein.Shift.IntervalMainCut
import Canon.Bridge.Proofs.MullerSkein.Shift.IntervalMainThin
import Canon.Bridge.Proofs.MullerSkein.Shift.IntervalMainTilt
import Canon.Bridge.Proofs.MullerSkein.Shift.IntervalSpan
import Canon.Lemmas.Skein.BigonTriangleSqueeze
import Canon.Lemmas.Skein.MarkedLinkMap

/-!
# A contractible arc over an interval goes to zero in the stated skein algebra

Let `T'` be a tangle of the marked surface `(S, P)` with a trivial arc and `V` an open subset
which is a punctured bordered surface, contains the interior and `P`, and separates the
components of `P` by its boundary components.  The bottom of the disc lies over one boundary edge
of `V`; take a collar of this edge.  The other bands are made thin and their ends on the edge
transverse to it, off the disc.  An interior diffeotopy which fixes them draws the arc inside a
line `x = c` which the other ends cross once each.  So the edge carries two more ends `+` than
the line has crossings, and the class of the plus lift is zero.

## Main statements

* `Skein.MullerSkein.mk_plusLift_eq_zero_of_isContractibleArcUnion_of_isPuncturedBordered`.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.KRel

noncomputable section

namespace Skein

/-- Strip coordinates of an open subset of a surface are strip coordinates of the surface. -/
theorem IsStripChart.exists_map_val {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {V : TopologicalSpace.Opens S} {O : Set V} {k : V → ℝ × ℝ} {e : ℝ × ℝ → V}
    (h : IsStripChart O k e) :
    ∃ k' : S → ℝ × ℝ, IsStripChart (Subtype.val '' O) k' (Subtype.val ∘ e) := by
  classical
  set k' : S → ℝ × ℝ := fun x => if hx : x ∈ V then k ⟨x, hx⟩ else 0 with hk'
  have hcomp : k' ∘ (Subtype.val : V → S) = k := funext fun x => by simp [hk', x.2]
  refine ⟨k',
    { isOpen := V.2.isOpenMap_subtype_val _ h.isOpen
      contMDiffOn_toCoord := ?_
      contMDiffOn_ofCoord := contMDiff_subtype_val.comp_contMDiffOn h.contMDiffOn_ofCoord
      ofCoord_mem := fun q hq => ⟨⟨e q, (h.ofCoord_mem q hq).1, rfl⟩,
        (congrFun hcomp (e q)).trans (h.ofCoord_mem q hq).2⟩
      toCoord_mem := ?_
      boundary_iff := fun q hq => ?_ }⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ((contMDiffAt_subtype_iff (U := V)).1 ?_).contMDiffWithinAt
    rw [show (fun y : V => k' y) = k from hcomp]
    exact (h.contMDiffOn_toCoord x hx).contMDiffAt (h.isOpen.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [show k' x = k x from congrFun hcomp x, Function.comp_apply, (h.toCoord_mem x hx).2]
    exact ⟨(h.toCoord_mem x hx).1, rfl⟩
  · rw [Function.comp_apply, ← h.boundary_iff q hq, ModelWithCorners.boundary_open]
    rfl

namespace IntervalMain

variable {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 2) V]
  [IsManifold (𝓡∂ 2) ∞ V] [T2Space V] {o : Manifold.Orientation (𝓡∂ 2) V}
  {n m : ℕ} {c c₃ : Fin n → ℝ × ℝ → V × ℝ} {a a₃ : Fin m → ℝ × ℝ → V × ℝ}
  {κ : Icc (0 : ℝ) 1 × ℝ → V}

/-- **The count.**  If the bands `(c₃, a₃)` agree with `(c, a)` except on the band `j`, these
cross the line `x = c₁` of a collar once for each end of `P`, the band `j` stays off the line and
has an end over the edge `x = 0`, and all states are `+`, then the class is zero. -/
theorem mk_eq_zero_of_crossings {c₁ : ℝ} {R : Type*} [CommRing R] {r : Rˣ}
    (hzero : ∀ T : StatedSurfaceTangle (𝓡∂ 2) V,
      T.IsVerticallyTransverse (κ '' {z | (z.1 : ℝ) = c₁}) →
      ∀ {k : ℕ} (Y : Fin k → Set (V × ℝ)), (∀ i, IsPreconnected (Y i)) →
        (∀ i, Y i ⊆ {p | p ∈ T.1.1 ∧ p.1 ∈ κ '' {z | (z.1 : ℝ) = c₁}}) →
        (∀ p ∈ T.1.1, p.1 ∈ κ '' {z | (z.1 : ℝ) = c₁} → ∃ i, p ∈ Y i) →
        (k : ℤ) < T.stateSum (κ '' {z | (z.1 : ℝ) = 0}) → StatedSkein.mk o R r T = 0)
    (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary V) c₃ a₃) (j : Fin m)
    (hca : ∀ i p, p.2 ∈ Icc (-1 : ℝ) 1 → c₃ i p = c i p)
    (haa : ∀ i, i ≠ j → ∀ p ∈ bandRect, a₃ i p = a i p)
    (hj : ∀ p ∈ bandRect, (a₃ j p).1 ∉ κ '' {z | (z.1 : ℝ) = c₁})
    (hjE : (a₃ j (fromEnd false 0, 0)).1 ∈ κ '' {z | (z.1 : ℝ) = 0})
    (P : Set (Fin m × Bool))
    (hP : ∀ q, q ∈ P ↔ q.1 ≠ j ∧ (a q.1 (fromEnd q.2 0, 0)).1 ∈ κ '' {z | (z.1 : ℝ) = 0})
    {τ : Fin m × Bool → ℝ}
    (hc : ∀ i p, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∉ κ '' {z | (z.1 : ℝ) = c₁})
    (hτ : ∀ q ∈ P, τ q ∈ Ioo (0 : ℝ) (1 / 4) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (a q.1 (fromEnd q.2 (τ q), s)).1 ∈ κ '' {z | (z.1 : ℝ) = c₁} ∧
      IsVerticalCrossing (𝓡∂ 2) (κ '' {z | (z.1 : ℝ) = c₁}) (a q.1) (fromEnd q.2 (τ q), s))
    (hcov : ∀ i, i ≠ j → ∀ p ∈ bandRect, (a i p).1 ∈ κ '' {z | (z.1 : ℝ) = c₁} →
      ∃ e, (i, e) ∈ P ∧ p.1 = fromEnd e (τ (i, e)))
    (hht : ∀ q ∈ P, ∀ q' ∈ P, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      (a q.1 (fromEnd q.2 (τ q), s)).2 = (a q'.1 (fromEnd q'.2 (τ q'), s')).2 → q = q' ∧ s = s') :
    StatedSkein.mk o R r (StatedTangle.ofParam h₃ fun _ _ => (1 : ℤˣ)) = 0 := by
  classical
  set L : Set V := κ '' {z | (z.1 : ℝ) = c₁}
  have hτI : ∀ q ∈ P, fromEnd q.2 (τ q) ∈ Icc (0 : ℝ) 1 := fun q hq =>
    fromEnd_mem_Icc _ ⟨(hτ q hq).1.1.le, by linarith [(hτ q hq).1.2]⟩
  -- the points over the line
  have hclass : ∀ p ∈ bandSystemSet c₃ a₃, p.1 ∈ L →
      ∃ q ∈ P, ∃ s ∈ Icc (-1 : ℝ) 1, a q.1 (fromEnd q.2 (τ q), s) = p := by
    rintro p (⟨i, t, s, hs, rfl⟩ | hp) hpL
    · rw [hca i (t, s) (abs_le.1 hs)] at hpL
      exact absurd hpL (hc i (t, s) (abs_le.1 hs))
    · obtain ⟨i, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hp
      by_cases hij : i = j
      · exact absurd hpL (hij ▸ hj (t, s) hts)
      rw [haa i hij _ hts] at hpL ⊢
      obtain ⟨e, he, rfl⟩ := hcov i hij _ hts hpL
      exact ⟨(i, e), he, s, hts.2, rfl⟩
  set F : Finset (Fin m × Bool) := Finset.univ.filter (· ∈ P) with hF
  let Y : Fin F.card → Set (V × ℝ) := fun i =>
    (fun s => a (F.equivFin.symm i).1.1 (fromEnd (F.equivFin.symm i).1.2
      (τ (F.equivFin.symm i).1), s)) '' Icc (-1) 1
  have hmemF : ∀ i : Fin F.card, ((F.equivFin.symm i).1) ∈ P := fun i =>
    (Finset.mem_filter.1 (F.equivFin.symm i).2).2
  have hmem₃ : ∀ q ∈ P, ∀ s ∈ Icc (-1 : ℝ) 1,
      a₃ q.1 (fromEnd q.2 (τ q), s) = a q.1 (fromEnd q.2 (τ q), s) := fun q hq s hs =>
    haa q.1 ((hP q).1 hq).1 _ ⟨hτI q hq, hs⟩
  refine hzero _ ⟨n, m, c₃, a₃, fun _ _ => 1, h₃, rfl, ?_, ?_, ?_⟩ Y ?_ ?_ ?_ ?_
  · intro i p hp hpL
    rw [hca i p hp] at hpL
    exact absurd hpL (hc i p hp)
  · rintro i ⟨t, s⟩ hts hpL
    by_cases hij : i = j
    · exact absurd hpL (hij ▸ hj (t, s) hts)
    rw [haa i hij _ hts] at hpL
    obtain ⟨e, he, rfl⟩ := hcov i hij _ hts hpL
    obtain ⟨hτe, hcross⟩ := hτ (i, e) he
    obtain ⟨-, hv, hmono, U, hU, φ, hφ, hUφ, d, hd, hder⟩ := hcross s hts.2
    have hsl : ∀ s' ∈ Icc (-1 : ℝ) 1,
        a₃ i (fromEnd e (τ (i, e)), s') = a i (fromEnd e (τ (i, e)), s') := hmem₃ (i, e) he
    refine ⟨fun s' hs' => ?_, fun s₁ h1 s₂ h2 hlt => ?_, U, ?_, φ, hφ, hUφ, d, hd,
      hder.congr_of_eventuallyEq ?_⟩
    · rw [hsl s' hs', hsl s hts.2]
      exact hv s' hs'
    · show (a₃ i (_, s₁)).2 < (a₃ i (_, s₂)).2
      rw [hsl s₁ h1, hsl s₂ h2]
      exact hmono h1 h2 hlt
    · show U ∈ 𝓝 (a₃ i (fromEnd e (τ (i, e)), s)).1
      rw [hsl s hts.2]
      exact hU
    · have hI : fromEnd e (τ (i, e)) ∈ Ioo (0 : ℝ) 1 := by
        cases e <;> simp only [fromEnd_false, fromEnd_true] <;>
          constructor <;> linarith [hτe.1, hτe.2]
      filter_upwards [isOpen_Ioo.mem_nhds hI] with t ht
      show φ (a₃ i (t, s)).1 = φ (a i (t, s)).1
      rw [haa i hij (t, s) ⟨Ioo_subset_Icc_self ht, hts.2⟩]
  · intro p hp p' hp' hpL hpL' he
    obtain ⟨q, hq, s, hs, rfl⟩ := hclass p hp hpL
    obtain ⟨q', hq', s', hs', rfl⟩ := hclass p' hp' hpL'
    obtain ⟨rfl, rfl⟩ := hht q hq q' hq' s hs s' hs' he
    rfl
  · intro i
    refine isPreconnected_Icc.image _ ((continuousOn_congr fun s hs =>
      (hmem₃ _ (hmemF i) s hs).symm).2 ?_)
    exact (h₃.1.2.1 _).continuousOn.comp (by fun_prop) fun s hs => ⟨hτI _ (hmemF i), hs⟩
  · rintro i _ ⟨s, hs, rfl⟩
    refine ⟨Or.inr (mem_iUnion.2 ⟨_, _, ⟨hτI _ (hmemF i), hs⟩, hmem₃ _ (hmemF i) s hs⟩),
      ((hτ _ (hmemF i)).2 s hs).1⟩
  · intro p hp hpL
    obtain ⟨q, hq, s, hs, rfl⟩ := hclass p hp hpL
    refine ⟨F.equivFin ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩, s, hs, ?_⟩
    simp only [Equiv.symm_apply_apply]
  · rw [StatedTangle.stateSum_eq _ h₃ (σ := fun _ _ => 1) rfl, paramStateSum]
    simp only [Units.val_one]
    rw [Finset.sum_boole]
    refine Nat.cast_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
      ⟨(j, false), ?_, fun h => ((hP _).1 (Finset.mem_filter.1 h).2).1 rfl⟩))
    · have hqP := (hP q).1 (Finset.mem_filter.1 hq).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← fromEnd_zero, haa _ hqP.1 _ ⟨fromEnd_mem_Icc _ ⟨le_rfl, zero_le_one⟩,
        by norm_num, by norm_num⟩]
      exact hqP.2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← fromEnd_zero]; exact hjE⟩

end IntervalMain

namespace MullerSkein

open IntervalMain

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SecondCountableTopology S]

/-- **A contractible arc over an interval goes to zero.**  The plus lift to `V` of the union of a
tangle with a trivial arc has class zero, when `V` is a punctured bordered surface which contains
the interior and the marked points and two marked points of one boundary component of `V` lie in
one component of the set of marked points. -/
theorem mk_plusLift_eq_zero_of_isContractibleArcUnion_of_isPuncturedBordered
    (o : Manifold.Orientation (𝓡∂ 2) S) {V : TopologicalSpace.Opens S} {P : Set S}
    (hV : ∀ x : S, (𝓡∂ 2).IsInteriorPoint x → x ∈ V) (hPV : P ⊆ V)
    (hPb : P ⊆ (𝓡∂ 2).boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    (hVb : Surface.IsPuncturedBordered (o.restrictOpens V))
    (R : Type*) [CommRing R] (r : Rˣ) (T T' : StatedTangle (𝓡∂ 2) P Unit)
    (U' : StatedSurfaceTangle (𝓡∂ 2) V) (h : T.IsContractibleArcUnion T')
    (hU' : T'.IsPlusLift V U') :
    StatedSkein.mk (o.restrictOpens V) R r U' = 0 := by
  classical
  obtain ⟨n, m, c, a, σ, j, D, hc, hT', hT, hD, htop, hside, hDinj, hdisj⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  set v : V × ℝ → S × ℝ := Prod.map Subtype.val id with hv
  have hvinj : Injective v := injective_prodMap_val
  have hvc : Continuous v := continuous_subtype_val.prodMap continuous_id
  -- the lift
  obtain ⟨c₀, a₀, hl, hlc, hla⟩ := hc.exists_lift_opens hV hPV
  have h₀ := hl.of_preimage_val hPV hPb hcomp
  set one : Fin m → Bool → ℤˣ := fun _ _ => 1 with hone
  have hU₀ : T'.IsPlusLift V (StatedTangle.ofParam h₀ one) := by
    refine ⟨?_, ?_, bandEnds_const_one_neg a₀⟩
    · rw [hT']
      exact (image_bandSystemSet_of_eqOn hlc hla).symm
    · show T'.1.2 () = Prod.map Subtype.val id '' bandEnds a₀ (fun _ _ => 1) 1
      rw [hT', bandEnds_const_one a₀ σ, image_bandEnds_of_eqOn hla]
  rw [hU'.unique hU₀]
  have hrect0 : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, h0I⟩
  have hla' : ∀ k, ∀ p ∈ bandRect, v (a₀ k p) = a k p := fun k p hp => hla k p hp
  -- the edge under the bottom and its collar
  set Dsq : Set (S × ℝ) := D '' (Icc 0 1 ×ˢ Icc 0 1) with hDsq
  have hDc : IsCompact Dsq := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hD
  let B : Icc (0 : ℝ) 1 → V := fun t => ⟨(D ((t : ℝ), 0)).1, hPV (htop t t.2).2⟩
  have hBc : Continuous B := Continuous.subtype_mk (continuous_fst.comp (hD.comp_continuous
    (by fun_prop) fun t => ⟨t.2, h00⟩)) _
  have hBb : ∀ t, B t ∈ (𝓡∂ 2).boundary V := fun t => by
    rw [ModelWithCorners.boundary_open]
    exact hPb (htop t t.2).2
  obtain ⟨κ, hκ, hinj, hclosed, hopen, hpres, hbd, hE⟩ :=
    exists_edgeCollar hVb (hBb ⟨0, h00⟩)
  set E : Set V := κ '' {z | (z.1 : ℝ) = 0} with hEdef
  have hEconn : IsPreconnected E := hE ▸ isPreconnected_connectedComponentIn
  have hBE : ∀ t, B t ∈ E := by
    intro t
    rw [hE]
    exact (isPreconnected_range hBc).subset_connectedComponentIn ⟨_, rfl⟩
      (by rintro _ ⟨u, rfl⟩; exact hBb u) ⟨t, rfl⟩
  have hjE : ∀ b : Bool, (a₀ j (fromEnd b 0, 0)).1 ∈ E := by
    intro b
    have ht : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc b ⟨le_rfl, zero_le_one⟩
    have he : (a₀ j (fromEnd b 0, 0)).1 = B ⟨fromEnd b 0, ht⟩ := by
      refine Subtype.ext ?_
      show ((a₀ j (fromEnd b 0, 0)).1 : S) = (D (fromEnd b 0, 0)).1
      have hv0 : D (fromEnd b 0, 0) = a j (fromEnd b 0, 0) := by
        cases b <;> simp [(hside 0 h00).1, (hside 0 h00).2]
      rw [hv0, ← hla' j _ (hrect0 _ ht)]
      rfl
    rw [he]
    exact hBE _
  -- the other bands thin and transverse to the edge, off the disc
  set K : Set (V × ℝ) := v ⁻¹' Dsq with hK
  have hKc : IsClosed K := hDc.isClosed.preimage hvc
  have hrest : ∀ y ∈ bandSystemSet c a, y ∉ a j '' bandRect → y ∉ Dsq := fun y hy hyj hyD =>
    disjoint_left.1 hdisj hyD (by rw [hT]; exact ⟨hy, hyj⟩)
  obtain ⟨c₁, a₁, h₁, ρ, w, hρ, hw, hw4, hiso₁, hcore₁, hrib₁, hcK₁, haK₁⟩ :=
    h₀.exists_isotopicB_verticalEnds_disjoint {j} hKc (fun i t _ hK' => by
      have he : v (c₀ i (t, 0)) = c i (t, 0) := hlc i t 0 (by norm_num)
      have hm : c i (t, 0) ∈ bandSet c := ⟨i, t, 0, by norm_num, rfl⟩
      refine hrest _ (Or.inl hm) (fun ⟨p, hp, he'⟩ => disjoint_left.1 hc.1.2.2.2.2.2 hm
        (mem_iUnion.2 ⟨j, p, hp, he'⟩)) ?_
      rw [← he]
      exact hK') (fun k hk t ht hK' => by
      refine hrest _ (Or.inr (mem_iUnion.2 ⟨k, _, hrect0 t ht, rfl⟩))
        (fun ⟨p, hp, he'⟩ => hk (hc.1.2.2.2.1 j k p hp _ (hrect0 t ht) he').1.symm) ?_
      rw [← hla' k _ (hrect0 t ht)]
      exact hK')
  set Q : Set (Fin m × Bool) := {q | q.1 ≠ j ∧ (a₀ q.1 (fromEnd q.2 0, 0)).1 ∈ E} with hQ
  obtain ⟨a₂, h₂, hiso₂, hfix₂, hK₂, hend₂, hnew⟩ := exists_isotopicB_tiltEnds hκ hinj hpres hbd
    h₁ Q (fun q hq => by rw [hcore₁]; exact hq.2) hw hw4 hρ (fun q _ => hrib₁ q.1 q.2) hKc
    fun q hq => haK₁ q.1 hq.1
  have hj₂ : a₂ j = a₁ j := hfix₂ j fun e he => he.1 rfl
  have haK₂ : ∀ k, k ≠ j → Disjoint (a₂ k '' bandRect) K := by
    intro k hk
    by_cases hkQ : ∃ e, (k, e) ∈ Q
    · obtain ⟨e, he⟩ := hkQ
      exact hK₂ (k, e) he
    · rw [hfix₂ k fun e he => hkQ ⟨e, he⟩]
      exact haK₁ k hk
  have hend : ∀ k b, a₂ k (fromEnd b 0, 0) = a₀ k (fromEnd b 0, 0) := fun k b => by
    rw [hend₂, hcore₁]
  have hQ₂ : ∀ q, q ∈ Q ↔ q.1 ≠ j ∧ (a₂ q.1 (fromEnd q.2 0, 0)).1 ∈ E := fun q => by
    rw [hend]
    rfl
  -- the line
  obtain ⟨kk, ke, hk, hke⟩ := exists_isStripChart_collar hκ hinj hclosed hopen hpres hbd
  obtain ⟨cz, hcz, hcz1, hzero⟩ := StatedSkein.exists_pos_forall_mk_eq_zero_of_collar
  obtain ⟨cc, hcc, τ, hcL, hτ, hcov, hht⟩ := exists_cut hinj hκ.continuous hclosed hk
    (fun z _ => hke z) hbd hEconn h₂ j Q hQ₂ hρ hnew hcz
  -- the disc and the bands in the surface
  set b : ℝ × ℝ → S × ℝ := v ∘ a₂ j with hb
  have hvsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i => v ∘ c₁ i) (fun k => v ∘ a₂ k) :=
    h₂.1.prodMap_id contMDiff_subtype_val Subtype.val_injective
      (fun x => by rw [Manifold.mfderiv_opens_subtype_val]; exact injective_id)
      fun x => by rw [ModelWithCorners.boundary_open]; rfl
  have hbcore : ∀ t ∈ Icc (0 : ℝ) 1, b (t, 0) = a j (t, 0) := fun t ht => by
    show v (a₂ j (t, 0)) = _
    rw [hj₂, hcore₁, hla' j _ (hrect0 t ht)]
  set Z : Set (V × ℝ) :=
    bandSet c₁ ∪ ⋃ (k : Fin m) (_ : k ≠ j), a₂ k '' bandRect with hZ
  have hZc : IsCompact (v '' Z) := by
    refine (IsCompact.union ?_ (isCompact_iUnion fun k => ?_)).image hvc
    · rw [bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => h₂.1.1.isCompact_band i
    · by_cases hk : k = j
      · simp [hk]
      · simp only [ne_eq, hk, not_false_eq_true, iUnion_true]
        exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h₂.1.2.1 k).continuousOn
  have hDZ : Disjoint Dsq (v '' Z) := by
    rw [disjoint_left]
    rintro _ hy ⟨y, hyZ | hyZ, rfl⟩
    · obtain ⟨i, t, s, hs, rfl⟩ := hyZ
      exact disjoint_left.1 (hcK₁ i) ⟨(t, s), ⟨mem_univ _, abs_le.1 hs⟩, rfl⟩ hy
    · obtain ⟨k, hk', p, hp, rfl⟩ := mem_iUnion₂.1 hyZ
      exact disjoint_left.1 (haK₂ k hk') ⟨_, hp, rfl⟩ hy
  have hbZ : Disjoint (b '' bandRect) (v '' Z) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hyZ, he⟩
    rw [show y = a₂ j p from hvinj he] at hyZ
    rcases hyZ with hyZ | hyZ
    · exact disjoint_left.1 h₂.1.2.2.2.2.2 hyZ (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    · obtain ⟨k, hk', p', hp', he'⟩ := mem_iUnion₂.1 hyZ
      exact hk' (h₂.1.2.2.2.1 k j p' hp' p hp he').1
  have hbvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = (b (t, 0)).1 :=
    fun t ht s hs => congrArg Subtype.val (h₂.2.1 j t ht s hs).2
  set W : Set V := κ '' {z | (z.1 : ℝ) < cc} with hW
  have hcc1 : cc < 1 := lt_of_le_of_lt hcc.2 hcz1
  have hWo : IsOpen W := by
    have he : W = κ '' {z | (z.1 : ℝ) < 1} \ κ '' {z | cc ≤ (z.1 : ℝ)} := by
      rw [hW, ← image_sdiff hinj]
      refine congrArg (κ '' ·) (Set.ext fun z => ?_)
      exact ⟨fun hz => ⟨lt_trans hz hcc1, not_le.2 (show (z.1 : ℝ) < cc from hz)⟩,
        fun hz => not_le.1 (show ¬cc ≤ (z.1 : ℝ) from hz.2)⟩
    rw [he]
    exact hopen.sdiff
      (hclosed _ (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)))
  have hEW : E ⊆ W := image_mono fun z (hz : (z.1 : ℝ) = 0) => by
    show (z.1 : ℝ) < cc
    rw [hz]
    exact hcc.1
  have hEO : E ⊆ κ '' {z | (z.1 : ℝ) < 1} :=
    hEW.trans (image_mono fun z (hz : (z.1 : ℝ) < cc) => lt_trans hz hcc1)
  set U : Set (S × ℝ) := (Subtype.val '' W) ×ˢ (univ : Set ℝ) with hU
  have hUo : IsOpen U := (V.2.isOpenMap_subtype_val _ hWo).prod isOpen_univ
  obtain ⟨kS, hkS⟩ := hk.exists_map_val
  obtain ⟨Φ, hΦ, hΦZ, hΦU⟩ := exists_isInteriorDiffeotopy_core_mem_strip o hkS
    (b := b) (hvsys.2.1 j)
    (hvsys.2.2.1 j) (fun p hp q hq e => (hvsys.2.2.2.1 j j p hp q hq e).2) (hvsys.2.2.2.2.1 j)
    hbvert hD (fun t ht => ⟨by rw [hbcore t ht]; exact (htop t ht).1,
      ⟨_, hEO (hBE ⟨t, ht⟩), rfl⟩, hPb (htop t ht).2⟩)
    (fun u hu => ⟨by rw [hbcore 0 h00]; exact (hside u hu).1,
      by rw [hbcore 1 h11]; exact (hside u hu).2⟩)
    hDinj hZc.isClosed hDZ hbZ hUo
    (fun t ht => ⟨⟨_, hEW (hBE ⟨t, ht⟩), rfl⟩, mem_univ _⟩)
  -- the band follows the core
  have hbfix : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      Φ 1 (v (a₂ j (t, s))) = v (a₂ j (t, s)) := fun t ht s hs => by
    refine hΦ.apply_of_mem_boundary h11 (TangleStack.mem_boundary_prod_real_iff.2 ?_)
    have := (h₂.2.1 j t ht s hs).1
    rw [ModelWithCorners.boundary_open] at this
    exact this
  obtain ⟨w₀, hw₀, hw₀01, hw₀0, hw₀1, hw₀U⟩ := exists_thinning_mapsTo (g := fun p => Φ 1 (b p))
    ((hΦ.contMDiff_apply 1).continuous.comp_continuousOn (hvsys.2.1 j).continuousOn) hUo hΦU
    (fun t ht s hs => by
      show Φ 1 (b (t, s)) ∈ U
      rw [show Φ 1 (b (t, s)) = v (a₂ j (t, s)) from hbfix t ht s hs]
      refine ⟨⟨_, hEW ?_, rfl⟩, mem_univ _⟩
      rw [(h₂.2.1 j t ht s hs).2]
      rcases ht with rfl | rfl
      · have h := hjE false
        rw [← hend, fromEnd_false] at h
        exact h
      · have h := hjE true
        rw [← hend, fromEnd_true, sub_zero] at h
        exact h)
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_thickened_opens (V := V) fun x hx => by
    by_contra hb'
    exact hx (hV x ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb'))
  let ρa : Fin m → ℝ → ℝ := fun k => if k = j then w₀ else fun _ => 1
  have hρa : ∀ k, ContDiff ℝ ∞ (ρa k) := fun k => by
    simp only [ρa]; split_ifs
    exacts [hw₀, contDiff_const]
  have hρa01 : ∀ k t, ρa k t ∈ Ioc (0 : ℝ) 1 := fun k t => by
    simp only [ρa]; split_ifs
    exacts [hw₀01 t, ⟨one_pos, le_rfl⟩]
  have hρa0 : ∀ k, ρa k 0 = 1 := fun k => by
    simp only [ρa]; split_ifs
    exacts [hw₀0, rfl]
  have hρa1 : ∀ k, ρa k 1 = 1 := fun k => by
    simp only [ρa]; split_ifs
    exacts [hw₀1, rfl]
  let ρc : Fin n → ℝ → ℝ := fun _ _ => 1
  let c₃ : Fin n → ℝ × ℝ → V × ℝ := fun i => Ψ 1 ∘ c₁ i ∘ thinMap (ρc i)
  let a₃ : Fin m → ℝ × ℝ → V × ℝ := fun k => Ψ 1 ∘ a₂ k ∘ thinMap (ρa k)
  have h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary V) c₃ a₃ :=
    (h₂.thin (ρc := ρc) (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => ⟨one_pos, le_rfl⟩) hρa hρa01 hρa0 hρa1).comp_diffeotopy hΨ h11
  rw [StatedSkein.mk_eq_of_isotopic (T' := StatedTangle.ofParam h₃ one)
    (((hiso₁ one).trans (hiso₂ one)).trans
      (StatedTangle.isotopicB_thin_comp_diffeotopy h₂ one (ρc := ρc) (fun _ => contDiff_const)
        (fun _ _ => rfl) (fun _ _ => ⟨one_pos, le_rfl⟩) hρa hρa01 hρa0 hρa1 hΨ rfl rfl))]
  -- the count
  have hΨfix : ∀ y : V × ℝ, y ∈ Z → Ψ 1 y = y := fun y hy => hvinj (by
    show v (Ψ 1 y) = v y
    exact (hΨΦ y).trans (hΦZ 1 _ ⟨y, hy, rfl⟩))
  refine mk_eq_zero_of_crossings (o := o.restrictOpens V) (c := c₁) (a := a₂) (κ := κ)
    (hzero cc hcc hVb hκ hinj hclosed hopen hpres hbd R r) h₃ j
    (fun i p hp => ?_) (fun k hk' p hp => ?_) (fun p hp => ?_) ?_ Q hQ₂ hcL hτ hcov hht
  · show Ψ 1 (c₁ i (p.1, 1 * p.2)) = c₁ i p
    rw [one_mul]
    exact hΨfix _ (Or.inl ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩)
  · show Ψ 1 (a₂ k (p.1, ρa k p.1 * p.2)) = a₂ k p
    simp only [ρa, if_neg hk', one_mul]
    exact hΨfix _ (Or.inr (mem_iUnion₂.2 ⟨k, hk', p, hp, rfl⟩))
  · rintro ⟨z, hz, hze⟩
    have hm : v (a₃ j p) ∈ U := by
      show v (Ψ 1 (a₂ j (p.1, ρa j p.1 * p.2))) ∈ U
      rw [show v (Ψ 1 _) = Φ 1 (v (a₂ j (p.1, ρa j p.1 * p.2))) from hΨΦ _]
      simp only [ρa, if_pos rfl]
      exact hw₀U p hp
    obtain ⟨⟨x, ⟨z', hz', rfl⟩, hx⟩, -⟩ := hm
    have hzz : z' = z := hinj ((Subtype.ext hx).trans hze.symm)
    rw [hzz] at hz'
    exact absurd (show (z.1 : ℝ) = cc from hz) (show (z.1 : ℝ) < cc from hz').ne
  · have he : a₃ j (fromEnd false 0, 0) = a₂ j (fromEnd false 0, 0) := by
      show Ψ 1 (a₂ j (fromEnd false 0, ρa j (fromEnd false 0) * 0)) = _
      rw [mul_zero, fromEnd_false]
      refine hvinj ?_
      show v (Ψ 1 _) = _
      rw [show v (Ψ 1 _) = Φ 1 (v (a₂ j (0, 0))) from hΨΦ _]
      exact hbfix 0 (Or.inl rfl) 0 h0I
    rw [he, hend]
    exact hjE false

end MullerSkein

end Skein
