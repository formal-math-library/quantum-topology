/-
The connected pieces of a drawn code and the winding numbers next to their arcs.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.WindingNumber
import Canon.Lemmas.PlaneMap.PieceFamily
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The pieces of a drawing

Let `π` send the crossings of a drawn code to their connected pieces.  A piece is drawn as a
compact connected set, and different pieces are disjoint.  The winding numbers of the flows
carried by a piece take at each point off it the values that they take on the right of one of its
darts, and they tell its faces apart.

## Main definitions and results

* `Diagram.RawPD.IsPieceMap`: a map to the connected pieces.
* `Diagram.RawPD.ComplexDrawing.pieceSet`, `Diagram.RawPD.ComplexDrawing.pieceWinding`.
* `Diagram.RawPD.ComplexDrawing.rightWinding`: the winding numbers on the right of a dart, with
  `Diagram.RawPD.ComplexDrawing.exists_rightWinding_eq` and
  `Diagram.RawPD.ComplexDrawing.sameCycle_of_rightWinding_eq`.
-/

open Set Bornology Filter ComplexCurve
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Diagram.RawPD

variable {P : RawPD} {ι : Type*}

/-- A map from the crossings of a code to its connected pieces: it is constant along the arcs and
identifies only crossings that are joined by arcs. -/
def IsPieceMap (P : RawPD) (π : P.Crossing → ι) : Prop :=
  (∀ d : P.Dart, π (P.edge d).1 = π d.1) ∧
    ∀ c c', π c = π c' →
      Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) c c'

/-- The two ends of an arc are on one piece. -/
theorem IsPieceMap.edge {π : P.Crossing → ι} (h : P.IsPieceMap π) (d : P.Dart) :
    π (P.edge d).1 = π d.1 :=
  h.1 d

/-- Crossings on one piece are joined by arcs. -/
theorem IsPieceMap.joined {π : P.Crossing → ι} (h : P.IsPieceMap π) (c c' : P.Crossing)
    (hc : π c = π c') :
    Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) c c' :=
  h.2 c c' hc

/-- An integer flow carried by one piece. -/
def IsFlowOn (P : RawPD) (π : P.Crossing → ι) (i : ι) (z : P.Dart → ℤ) : Prop :=
  (∀ d, z (P.edge d) = -z d) ∧ (∀ c, ∑ s : ZMod 4, z (c, s) = 0) ∧
    ∀ d, z d ≠ 0 → π d.1 = i

namespace ComplexDrawing

variable {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k) (π : P.Crossing → ι)

/-- The union of the arcs of a piece. -/
def pieceSet (i : ι) : Set ℂ :=
  ⋃ d ∈ {d : P.Dart | o.out d = true ∧ π d.1 = i}, A.arcSet d

open Classical in
/-- The winding numbers of the flows carried by a piece. -/
def pieceWinding (i : ι) (q : ℂ) : (P.Dart → ℤ) → ℤ :=
  fun z => if P.IsFlowOn π i z then A.windingNumber z q else 0

open Classical in
/-- The winding numbers of the flows carried by the piece of a dart on the right of its arc, seen
in the direction in which the dart leaves its crossing. -/
def rightWinding (d : P.Dart) : (P.Dart → ℤ) → ℤ := fun z =>
  if h : P.IsFlowOn π (π d.1) z then
    round ((A.exists_rightPotential z h.1 h.2.1).choose d / (2 * Real.pi * Complex.I)).re
  else 0

variable {A π}

theorem arcSet_subset_pieceSet {d : P.Dart} (hd : o.out d = true) {i : ι} (hi : π d.1 = i) :
    A.arcSet d ⊆ A.pieceSet π i :=
  subset_biUnion_of_mem (u := fun d => A.arcSet d)
    (show d ∈ {d : P.Dart | o.out d = true ∧ π d.1 = i} from ⟨hd, hi⟩)

theorem isCompact_pieceSet (i : ι) : IsCompact (A.pieceSet π i) :=
  (toFinite _).isCompact_biUnion fun d _ => isCompact_uIcc.image (A.continuous_curve (A.comp d))

theorem disjoint_arcSet_of_isFlowOn {i : ι} {z : P.Dart → ℤ} (hz : P.IsFlowOn π i z) {S : Set ℂ}
    (hS : Disjoint S (A.pieceSet π i)) :
    ∀ (d : P.Dart) (_ : o.out d = true) (_ : z d ≠ 0), Disjoint S (A.arcSet d) :=
  fun _ hd hzd => hS.mono_right (arcSet_subset_pieceSet hd (hz.2.2 _ hzd))

/-- The winding numbers of a piece are constant on preconnected sets missing it. -/
theorem pieceWinding_eq_of_isPreconnected (i : ι) (S : Set ℂ) (hS : IsPreconnected S)
    (hdisj : Disjoint S (A.pieceSet π i)) : ∀ x ∈ S, ∀ y ∈ S,
      A.pieceWinding π i x = A.pieceWinding π i y := by
  intro x hx y hy
  funext z
  unfold pieceWinding
  split_ifs with hz
  · exact windingNumber_eq_of_isPreconnected hz.1 hz.2.1 hS
      (disjoint_arcSet_of_isFlowOn hz hdisj) hx hy
  · rfl

/-- The winding numbers of a piece vanish far away. -/
theorem eventually_pieceWinding_eq_zero (i : ι) :
    ∀ᶠ q in cobounded ℂ, A.pieceWinding π i q = 0 := by
  filter_upwards [A.eventually_windingNumber_eq_zero] with q hq
  funext z
  unfold pieceWinding
  split_ifs with hz
  · exact hq z hz.1 hz.2.1
  · rfl

theorem point_mem_arcSet {d : P.Dart} (hd : o.out d = true) :
    A.point d ∈ A.arcSet d ∧ A.point (P.edge d) ∈ A.arcSet d := by
  refine ⟨?_, A.curve_add_step hd ▸ curve_mem_arcSet ⟨(A.step_pos d hd).le, le_rfl⟩⟩
  simpa [point] using curve_mem_arcSet (A := A) (d := d) (θ := 0)
    ⟨le_rfl, (A.step_pos d hd).le⟩

variable (hπ : P.IsPieceMap π)
include hπ

/-- The crossing of a dart and the first stretch along it lie on its piece. -/
theorem curve_mem_pieceSet (d : P.Dart) {τ : ℝ} (hτ : τ ∈ Icc 0 (A.len d)) :
    A.curve (A.comp d) (A.par d + o.sgn d * τ) ∈ A.pieceSet π (π d.1) := by
  by_cases hd : o.out d = true
  · refine arcSet_subset_pieceSet hd rfl ?_
    rw [o.sgn_of_out hd, one_mul]
    exact curve_mem_arcSet ⟨hτ.1, hτ.2.trans_eq (if_pos hd)⟩
  · have he := out_edge_of_not_out (o := o) hd
    refine arcSet_subset_pieceSet he (hπ.edge d) ?_
    rw [A.curve_eq_of_sameParam (A.sameParam_arc d τ), o.sgn_of_out he, one_mul]
    refine curve_mem_arcSet ⟨sub_nonneg.2 hτ.2, ?_⟩
    have hl : A.len d = A.step (P.edge d) := if_neg hd
    linarith [hτ.1]

/-- The points of the crossings of a piece lie on it. -/
theorem point_mem_pieceSet (d : P.Dart) : A.point d ∈ A.pieceSet π (π d.1) := by
  simpa [point] using curve_mem_pieceSet hπ d (τ := 0) ⟨le_rfl, (A.len_pos d).le⟩

/-- A piece is connected. -/
theorem isConnected_pieceSet (c₀ : P.Crossing) : IsConnected (A.pieceSet π (π c₀)) := by
  set B := A.pieceSet π (π c₀)
  have hmem := point_mem_pieceSet (A := A) hπ (c₀, 0)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hcross : ∀ c, π c₀ = π c → A.point (c, 0) ∈ connectedComponentIn B (A.point (c₀, 0)) := by
    intro c hc
    have hjoin := hπ.joined c₀ c hc
    clear hc
    suffices h : π c₀ = π c ∧ A.point (c, 0) ∈ connectedComponentIn B (A.point (c₀, 0)) from h.2
    induction hjoin with
    | refl => exact ⟨rfl, mem_connectedComponentIn hmem⟩
    | @tail a b _ hab ih =>
      obtain ⟨s, rfl⟩ := hab
      refine ⟨ih.1.trans (hπ.edge (a, s)).symm, ?_⟩
      rw [← A.point_eq (P.edge (a, s)).1 (P.edge (a, s)).2]
      suffices ∀ e : P.Dart, o.out e = true → π c₀ = π e.1 →
          (A.point e ∈ connectedComponentIn B (A.point (c₀, 0)) ↔
            A.point (P.edge e) ∈ connectedComponentIn B (A.point (c₀, 0))) by
        have hp : A.point (a, s) ∈ connectedComponentIn B (A.point (c₀, 0)) :=
          (A.point_eq a s).symm ▸ ih.2
        by_cases hd : o.out (a, s) = true
        · exact (this _ hd ih.1).1 hp
        · exact (this _ (out_edge_of_not_out hd) (ih.1.trans (hπ.edge (a, s)).symm)).2
            (by rwa [P.edge_edge])
      intro e he hec
      have hpre : IsPreconnected (A.arcSet e) :=
        isPreconnected_uIcc.image _ (A.continuous_curve (A.comp e)).continuousOn
      have hsub : A.arcSet e ⊆ B := arcSet_subset_pieceSet he hec.symm
      obtain ⟨h0, h1⟩ := point_mem_arcSet (A := A) he
      constructor <;> intro h <;> rw [connectedComponentIn_eq h]
      · exact hpre.subset_connectedComponentIn h0 hsub h1
      · exact hpre.subset_connectedComponentIn h1 hsub h0
  refine isPreconnected_of_forall (A.point (c₀, 0)) fun y hy => ?_
  refine ⟨connectedComponentIn B (A.point (c₀, 0)), connectedComponentIn_subset _ _,
    mem_connectedComponentIn hmem, ?_, isPreconnected_connectedComponentIn⟩
  obtain ⟨e, ⟨he, hec⟩, hye⟩ := mem_iUnion₂.1 hy
  have h0 : A.point e ∈ connectedComponentIn B (A.point (c₀, 0)) :=
    (A.point_eq e.1 e.2).symm ▸ hcross e.1 hec.symm
  rw [connectedComponentIn_eq h0]
  exact (isPreconnected_uIcc.image _ (A.continuous_curve (A.comp e)).continuousOn)
    |>.subset_connectedComponentIn (point_mem_arcSet he).1 (arcSet_subset_pieceSet he hec) hye

omit hπ

/-- The point of a dart is a crossing of that dart alone among the points of crossings. -/
theorem fst_eq_of_point_eq {d d' : P.Dart} (h : A.point d' = A.point d) : d'.1 = d.1 := by
  have key : ∀ a b : P.Dart, SameParam (A.comp a) (A.comp b) (A.par a) (A.par b) → a.1 = b.1 := by
    intro a b hs
    have hout : ∀ e : P.Dart, ∃ e', o.out e' = true ∧ e'.1 = e.1 ∧ A.comp e' = A.comp e ∧
        A.par e' = A.par e := fun e => by
      by_cases he : o.out e = true
      · exact ⟨e, he, rfl, rfl, rfl⟩
      · exact ⟨P.opp e, by rw [o.out_opp]; simpa using he, rfl, A.comp_opp e, A.par_opp e⟩
    obtain ⟨a', ha, ha1, hac, hap⟩ := hout a
    obtain ⟨b', hb, hb1, hbc, hbp⟩ := hout b
    rw [← ha1, ← hb1, A.eq_of_sameParam a' b' ha hb (by rw [hac, hap, hbc, hbp]; exact hs)]
  rcases A.sameParam_of_curve_eq d _ _ h with hs | hs
  · exact key d' d hs
  · exact key d' (P.rot d) hs

/-- Different pieces are disjoint. -/
theorem disjoint_pieceSet (hπ : P.IsPieceMap π) {i j : ι} (hij : i ≠ j) :
    Disjoint (A.pieceSet π i) (A.pieceSet π j) := by
  refine disjoint_left.2 fun y hi hj => hij ?_
  obtain ⟨d, ⟨hd, hdi⟩, t, ht, rfl⟩ := mem_iUnion₂.1 hi
  obtain ⟨d', ⟨hd', hdj⟩, t', ht', he⟩ := mem_iUnion₂.1 hj
  rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d hd).le)] at ht
  rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d' hd').le)] at ht'
  have hend : ∀ (e : P.Dart), o.out e = true → ∀ u ∈ Icc (A.par e) (A.par e + A.step e),
      u ∈ Ioo (A.par e) (A.par e + A.step e) ∨
        ∃ f, π f.1 = π e.1 ∧ A.curve (A.comp e) u = A.point f := by
    intro e he u hu
    rcases hu.1.eq_or_lt with rfl | h1
    · exact .inr ⟨e, rfl, rfl⟩
    rcases hu.2.eq_or_lt with rfl | h2
    · exact .inr ⟨P.edge e, hπ.edge e, A.curve_add_step he⟩
    exact .inl ⟨h1, h2⟩
  rcases hend d hd t ht with h | ⟨f, hf, hft⟩
  · obtain ⟨rfl, -⟩ := A.eq_of_curve_eq_of_mem hd hd' h ht' he
    exact hdi.symm.trans hdj
  rcases hend d' hd' t' ht' with h | ⟨f', hf', hft'⟩
  · obtain ⟨rfl, -⟩ := A.eq_of_curve_eq_of_mem hd' hd h ht he.symm
    exact hdi.symm.trans hdj
  have hff := fst_eq_of_point_eq (d := f) (d' := f') (hft'.symm.trans (he.trans hft))
  rw [← hdi, ← hdj, ← hf, ← hf', hff]

/-- The winding numbers on the right of a dart, at points next to its arc. -/
theorem eventually_pieceWinding_eq_rightWinding {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    {w : ℂ} (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0)
    (z : P.Dart → ℤ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.pieceWinding π (π d.1) (A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w) z =
        A.rightWinding π d z := by
  by_cases h : P.IsFlowOn π (π d.1) z
  · obtain ⟨hr, -, -⟩ := (A.exists_rightPotential z h.1 h.2.1).choose_spec
    filter_upwards [hr d θ hθ w hw] with ε hε
    simp only [pieceWinding, rightWinding, if_pos h, dif_pos h, windingNumber]
    rw [hε.2]
  · simp [pieceWinding, rightWinding, h]

/-- The winding number on the right of a dart jumps by the flow across the arc and is the same at
the two darts of a corner. -/
theorem rightWinding_spec {i : ι} {z : P.Dart → ℤ} (hz : P.IsFlowOn π i z) (hπ : P.IsPieceMap π)
    {d : P.Dart} (hd : π d.1 = i) :
    A.rightWinding π (P.edge d) z - A.rightWinding π d z = z d ∧
      A.rightWinding π (P.rot d) z = A.rightWinding π (P.edge d) z := by
  subst hd
  have hval : ∀ e : P.Dart, π e.1 = π d.1 →
      ((A.rightWinding π e z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (A.exists_rightPotential z hz.1 hz.2.1).choose e := by
    intro e he
    have h' : P.IsFlowOn π (π e.1) z := he.symm ▸ hz
    obtain ⟨n, hn⟩ := A.exists_int_of_rightValue hz.1 hz.2.1
      (A.exists_rightPotential z hz.1 hz.2.1).choose_spec.1 e
    simp only [rightWinding, dif_pos h', hn]
    rw [mul_div_assoc, div_self (by simp [Real.pi_ne_zero]), mul_one, Complex.intCast_re,
      round_intCast]
  obtain ⟨-, hjump, hcorner⟩ := (A.exists_rightPotential z hz.1 hz.2.1).choose_spec
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e1 := hval (P.edge d) (hπ.edge d)
  have e2 := hval d rfl
  have e3 := hval (P.rot d) rfl
  constructor
  · have h1 := hjump d
    rw [← e1, ← e2, ← sub_mul] at h1
    exact_mod_cast mul_right_cancel₀ hpi h1
  · have h1 := hcorner d
    rw [← e1, ← e3] at h1
    exact_mod_cast mul_right_cancel₀ hpi h1

/-- Around a face the winding numbers on the right do not change. -/
theorem rightWinding_rot_edge (hπ : P.IsPieceMap π) (d : P.Dart) :
    A.rightWinding π (P.rot (P.edge d)) = A.rightWinding π d := by
  funext z
  by_cases h : P.IsFlowOn π (π d.1) z
  · rw [(rightWinding_spec h hπ (hπ.edge d)).2, P.edge_edge]
  · have he : π (P.rot (P.edge d)).1 = π d.1 := hπ.edge d
    simp [rightWinding, h, he]

/-- Two darts with the same face on their right have the same winding numbers there. -/
theorem rightWinding_eq_of_sameCycle (hπ : P.IsPieceMap π) {d d' : P.Dart}
    (h : (P.rotPerm * P.edgePerm).SameCycle d d') :
    A.rightWinding π d = A.rightWinding π d' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, RawPD.rotPerm_apply,
      RawPD.edgePerm_apply, rightWinding_rot_edge hπ, ih]

open Classical in
/-- The winding numbers on the right tell the faces of a piece apart. -/
theorem sameCycle_of_rightWinding_eq (hπ : P.IsPieceMap π) {d d' : P.Dart}
    (hdd : π d.1 = π d'.1) (h : A.rightWinding π d = A.rightWinding π d') :
    (P.rotPerm * P.edgePerm).SameCycle d d' := by
  set φ : P.Dart → ℤ := fun e => if (P.rotPerm * P.edgePerm).SameCycle d e then 1 else 0 with hφ
  have hface : ∀ e, φ (P.rot (P.edge e)) = φ e := fun e => by
    exact if_congr (Equiv.Perm.sameCycle_apply_right (f := P.rotPerm * P.edgePerm)) rfl rfl
  have hφπ : ∀ e, φ e ≠ 0 → π e.1 = π d.1 := by
    intro e he
    have hs : (P.rotPerm * P.edgePerm).SameCycle d e := by
      by_contra hs; simp [hφ, hs] at he
    obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
    clear hs he
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact (hπ.edge _).trans ih
  set z : P.Dart → ℤ := fun e => φ (P.edge e) - φ e with hzdef
  have hz : P.IsFlowOn π (π d.1) z := by
    refine ⟨fun e => by simp [hzdef, P.edge_edge], fun c => ?_, fun e he => ?_⟩
    · simp only [hzdef, Finset.sum_sub_distrib]
      rw [sub_eq_zero, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun s => φ (c, s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := hface (P.edge (c, s))
      rw [P.edge_edge] at h1
      exact h1.symm
    · by_contra hne
      refine he ?_
      have h1 : φ e = 0 := by_contra fun h1 => hne (hφπ e h1)
      have h2 : φ (P.edge e) = 0 := by_contra fun h2 => hne ((hπ.edge e).symm.trans (hφπ _ h2))
      simp [hzdef, h1, h2]
  -- the difference with the indicator does not change on the piece
  set u : P.Dart → ℤ := fun e => A.rightWinding π e z - φ e with hu
  have hedge : ∀ e, π e.1 = π d.1 → u (P.edge e) = u e := fun e he => by
    have := (rightWinding_spec (A := A) hz hπ he).1
    simp only [hu, hzdef] at this ⊢
    linarith
  have hrot : ∀ e, π e.1 = π d.1 → u (P.rot e) = u e := fun e he => by
    refine Eq.trans ?_ (hedge e he)
    have h1 := hface (P.edge e)
    rw [P.edge_edge] at h1
    simp only [hu, (rightWinding_spec (A := A) hz hπ he).2, h1]
  have hsame : ∀ e : P.Dart, π e.1 = π d.1 → ∀ s : ZMod 4, u (e.1, e.2 + s) = u e := by
    intro e he s
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod 4) = s := ⟨s.val, ZMod.natCast_rightInverse s⟩
    induction n with
    | zero => exact congrArg u (Prod.ext rfl (by simp))
    | succ n ih =>
      have hn : ((e.1, e.2 + ((n + 1 : ℕ) : ZMod 4)) : P.Dart) = P.rot (e.1, e.2 + (n : ZMod 4)) :=
        Prod.ext rfl (by change e.2 + _ = e.2 + _ + 1; push_cast; ring)
      rw [hn]
      exact (hrot (e.1, e.2 + (n : ZMod 4)) he).trans ih
  have hconn : u d' = u d := by
    have hjoin := hπ.joined d.1 d'.1 hdd
    suffices ∀ c, Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) d.1 c →
        π c = π d.1 ∧ u (c, 0) = u d by
      obtain ⟨hc, hu'⟩ := this d'.1 hjoin
      exact (show u d' = u (d'.1, 0) by
        simpa using hsame (d'.1, 0) hc d'.2).trans hu'
    intro c hc
    induction hc with
    | refl => exact ⟨rfl, by simpa using (hsame (d.1, 0) rfl d.2).symm⟩
    | @tail a b _ hab ih =>
      obtain ⟨s, rfl⟩ := hab
      have he := (hπ.edge (a, s)).trans ih.1
      refine ⟨he, ?_⟩
      calc u ((P.edge (a, s)).1, 0)
          = u ((P.edge (a, s)).1, 0 + (P.edge (a, s)).2) :=
            (hsame ((P.edge (a, s)).1, 0) he (P.edge (a, s)).2).symm
        _ = u (P.edge (a, s)) := by rw [zero_add]
        _ = u (a, s) := hedge (a, s) ih.1
        _ = u (a, 0) := by simpa using hsame (a, 0) ih.1 s
        _ = u d := ih.2
  by_contra hne
  have h1 : φ d = 1 := by simp only [hφ, Equiv.Perm.SameCycle.rfl, if_true]
  have h2 : φ d' = 0 := by simp only [hφ, hne, if_false]
  have h3 := congrFun h z
  simp only [hu, h1, h2] at hconn
  omega

/-- Leaving a crossing of a piece along a dart does not at first bring one closer to a nearest
point. -/
theorem inner_dir_nonneg (hπ : P.IsPieceMap π) {y : ℂ} (d : P.Dart)
    (hmin : ∀ q ∈ A.pieceSet π (π d.1), ‖A.point d - y‖ ≤ ‖q - y‖) :
    0 ≤ ⟪A.point d - y, A.dir d⟫ := by
  set g : ℝ → ℂ := fun τ => A.curve (A.comp d) (A.par d + o.sgn d * τ) - y with hg
  have h0 : g 0 = A.point d - y := by simp [hg, point]
  have hd : HasDerivAt (fun τ => ‖g τ‖ ^ 2) (2 * ⟪A.point d - y, A.dir d⟫) 0 := by
    have := ((A.hasDerivAt_branch d).sub_const y).norm_sq
    rw [← h0]
    exact this
  have hlim := hd.tendsto_slope_zero_right
  refine le_of_mul_le_mul_left ?_ (two_pos : (0 : ℝ) < 2)
  rw [mul_zero]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (A.len_pos d)] with t ht
  rw [zero_add, smul_eq_mul, h0]
  refine mul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (curve_mem_pieceSet hπ d ⟨ht.1.le, ht.2.le⟩)) 2

/-- **Seen from any point off a piece, the winding numbers are those on the right of one of its
darts.** -/
theorem exists_rightWinding_eq (hπ : P.IsPieceMap π) (c₀ : P.Crossing) {y : ℂ}
    (hy : y ∉ A.pieceSet π (π c₀)) :
    ∃ d : P.Dart, π d.1 = π c₀ ∧ A.pieceWinding π (π c₀) y = A.rightWinding π d := by
  obtain ⟨p, hp, hmin⟩ := (isCompact_pieceSet (A := A) (π (c₀))).exists_isMinOn
    (isConnected_pieceSet hπ c₀).nonempty
    (f := fun q => ‖q - y‖) (continuous_id.sub continuous_const).norm.continuousOn
  have hpy : p - y ≠ 0 := sub_ne_zero.2 fun h => hy (h ▸ hp)
  obtain ⟨e, ⟨he, hei⟩, t, ht, rfl⟩ := mem_iUnion₂.1 hp
  rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos e he).le)] at ht
  -- the nearest point is not a crossing
  have hnot : ∀ f : P.Dart, π f.1 = π c₀ → A.curve (A.comp e) t ≠ A.point f := by
    intro f hf hpf
    rw [hpf] at hpy
    have key : ∀ g : P.Dart, g.1 = f.1 → A.point g = A.point f →
        0 ≤ ⟪A.point f - y, A.dir g⟫ := fun g hg hgp => by
      have hg' : π g.1 = π c₀ := (congrArg π hg).trans hf
      rw [← hgp]
      refine inner_dir_nonneg hπ g fun q hq => ?_
      rw [hgp, ← hpf]
      exact hmin (show q ∈ A.pieceSet π (π c₀) from hg' ▸ hq)
    have hopp : ∀ g : P.Dart, A.dir (P.opp g) = -A.dir g := fun g => by
      simp [dir, o.sgn_opp, A.comp_opp, A.par_opp]
    have horth : ∀ g : P.Dart, g.1 = f.1 → A.point g = A.point f →
        ⟪A.point f - y, A.dir g⟫ = 0 := fun g hg hgp => by
      have h1 := key (P.opp g) hg (by simpa [point, A.comp_opp, A.par_opp] using hgp)
      rw [hopp, inner_neg_right] at h1
      exact le_antisymm (neg_nonneg.1 h1) (key g hg hgp)
    have e1 := horth f rfl rfl
    have e2 := horth (P.rot f) rfl (A.point_rot f)
    have hcr := A.cross_dir_pos f
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, cross] at e1 e2 hcr
    refine hpy (Complex.ext ?_ ?_)
    · refine (mul_eq_zero.1 ?_).resolve_right hcr.ne'
      linear_combination (A.dir (P.rot f)).im * e1 - (A.dir f).im * e2
    · refine (mul_eq_zero.1 ?_).resolve_right hcr.ne'
      linear_combination (A.dir f).re * e2 - (A.dir (P.rot f)).re * e1
  have htI : t ∈ Ioo (A.par e) (A.par e + A.step e) := by
    refine ⟨ht.1.lt_of_ne fun h => hnot e hei ?_, ht.2.lt_of_ne fun h => hnot (P.edge e)
      ((hπ.edge e).trans hei) ?_⟩
    · rw [← h]; rfl
    · rw [h, A.curve_add_step he]
  -- there the direction to the point is orthogonal to the arc
  set p := A.curve (A.comp e) t with hpdef
  set v := A.velocity (A.comp e) t with hvdef
  have horth : ⟪p - y, v⟫ = 0 := by
    have hlocal : IsLocalMin (fun u => ‖A.curve (A.comp e) u - y‖ ^ 2) t := by
      filter_upwards [Ioo_mem_nhds htI.1 htI.2] with u hu
      refine pow_le_pow_left₀ (norm_nonneg _) (hmin ?_) 2
      refine arcSet_subset_pieceSet he hei (mem_image_of_mem _ ?_)
      rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos e he).le)]
      exact Ioo_subset_Icc_self hu
    have := hlocal.hasDerivAt_eq_zero ((A.hasDerivAt (A.comp e) t).sub_const y).norm_sq
    rw [← hpdef, ← hvdef] at this
    linarith
  have hcross : cross v (y - p) ≠ 0 := by
    intro h0
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, cross,
      Complex.sub_re, Complex.sub_im] at horth h0
    have hv := A.velocity_ne_zero (A.comp e) t
    have hn : 0 < v.re * v.re + v.im * v.im := Complex.normSq_pos.2 hv
    refine hpy (Complex.ext ?_ ?_)
    · refine (mul_eq_zero.1 ?_).resolve_right hn.ne'
      rw [Complex.sub_re]
      linear_combination v.re * horth + v.im * h0
    · refine (mul_eq_zero.1 ?_).resolve_right hn.ne'
      rw [Complex.sub_im]
      linear_combination v.im * horth - v.re * h0
  -- the dart on whose right the point lies
  obtain ⟨d, θ, hd, hθ, hcurve, hside⟩ : ∃ (d : P.Dart) (θ : ℝ), π d.1 = π c₀ ∧
      θ ∈ Ioo 0 (A.len d) ∧ A.curve (A.comp d) (A.par d + o.sgn d * θ) = p ∧
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) (y - p) < 0 := by
    have hlen : A.len e = A.step e := if_pos he
    have hθ : t - A.par e ∈ Ioo 0 (A.len e) := ⟨sub_pos.2 htI.1,
        (sub_lt_iff_lt_add'.2 htI.2).trans_eq hlen.symm⟩
    have hpar : A.par e + o.sgn e * (t - A.par e) = t := by rw [o.sgn_of_out he]; ring
    rcases hcross.lt_or_gt with h | h
    · refine ⟨e, _, hei, hθ, by rw [hpar], ?_⟩
      rw [hpar, o.sgn_of_out he, Complex.ofReal_one, one_mul]
      exact h
    · have hsame := A.sameParam_arc e (t - A.par e)
      rw [hpar] at hsame
      refine ⟨P.edge e, A.len e - (t - A.par e), (hπ.edge e).trans hei, ?_,
        (A.curve_eq_of_sameParam hsame).symm, ?_⟩
      · rw [A.len_edge]
        exact ⟨sub_pos.2 hθ.2, sub_lt_self _ hθ.1⟩
      · rw [← A.velocity_eq_of_sameParam hsame, o.sgn_edge, o.sgn_of_out he]
        rw [cross_real_mul_left]
        exact mul_neg_of_neg_of_pos (by norm_num) h
  refine ⟨d, hd, funext fun z => ?_⟩
  have hev := eventually_pieceWinding_eq_rightWinding (A := A) (π := π) hθ hside z
  rw [hcurve, hd] at hev
  obtain ⟨ε, hε, hεI⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  rw [← hε]
  refine congrFun (pieceWinding_eq_of_isPreconnected (A := A) (π c₀)
    ((fun s : ℝ => p + s * (y - p)) '' Icc ε 1)
    (isPreconnected_Icc.image _ (by fun_prop)) (disjoint_left.2 ?_) y ⟨1, ⟨hεI.2.le, le_rfl⟩,
      by simp⟩ _ ⟨ε, ⟨le_rfl, hεI.2.le⟩, rfl⟩) z
  rintro q ⟨s, hs, rfl⟩ hq
  have h1 : ‖p - y‖ ≤ ‖p + s * (y - p) - y‖ := hmin hq
  have h2 : p + (s : ℂ) * (y - p) - y = ((1 - s : ℝ) : ℂ) * (p - y) := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hs.2)] at h1
  nlinarith [norm_pos_iff.2 hpy, hεI.1, hs.1]

end ComplexDrawing

end Diagram.RawPD

end
