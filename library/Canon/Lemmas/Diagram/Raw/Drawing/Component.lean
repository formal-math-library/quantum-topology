/-
Points of the plane with the same winding numbers about all parts of a drawn code.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Regions
import Canon.Lemmas.Jordan.Eilenberg

/-!
# The regions of a drawing are connected

Two points off a drawn code that have the same winding numbers about every piece and every free
curve lie in one component of the complement of the drawing.  For one piece, a graph, this is
Eilenberg's criterion: the function `w ↦ (w - a) / (w - b)` has a continuous logarithm along the
piece, as its integrals along the arcs vanish on every flow and so come from a potential on the
crossings.  The parts are disjoint, so Janiszewski's theorem gives the union.

## Main results

* `Diagram.RawPD.IsPieceMap.exists_potential`: a cochain orthogonal to the flows of a piece is the
  difference of a potential.
* `Diagram.RawPD.ComplexDrawing.PartData.mem_connectedComponentIn_of_partWinding_eq`: equal
  winding numbers give one component.
-/

open Set Filter ComplexCurve ContinuousLog

noncomputable section

namespace Diagram.RawPD

variable {P : RawPD} {ι : Type*} {π : P.Crossing → ι}

/-- A cochain on the darts of a piece that is orthogonal to its flows is the difference of a
potential with any given value at one crossing. -/
theorem IsPieceMap.exists_potential (hπ : P.IsPieceMap π) (c₀ : P.Crossing) (v₀ : ℂ)
    (c : P.Dart → ℂ) (hc : ∀ d, c (P.edge d) = -c d)
    (h : ∀ z : P.Dart → ℤ, P.IsFlowOn π (π c₀) z → ∑ d, (z d : ℂ) * c d = 0) :
    ∃ Φ : P.Crossing → ℂ, Φ c₀ = v₀ ∧
      ∀ d, π d.1 = π c₀ → Φ (P.edge d).1 - Φ d.1 = c d := by
  classical
  let Ch : P.Crossing → (P.Dart → ℤ) → Prop := fun x z =>
    (∀ d, z (P.edge d) = -z d) ∧ (∀ d, z d ≠ 0 → π d.1 = π c₀) ∧
      ∀ y, ∑ s : ZMod 4, z (y, s) = (if y = c₀ then 1 else 0) - if y = x then 1 else 0
  let δ : P.Dart → P.Dart → ℤ := fun d e =>
    (if e = d then 1 else 0) - if e = P.edge d then 1 else 0
  have hδsum : ∀ (d : P.Dart) (y : P.Crossing), ∑ s : ZMod 4, δ d (y, s) =
      (if y = d.1 then 1 else 0) - if y = (P.edge d).1 then 1 else 0 := by
    intro d y
    have key : ∀ a : P.Dart, ∑ s : ZMod 4, (if (y, s) = a then (1 : ℤ) else 0) =
        if y = a.1 then 1 else 0 := by
      rintro ⟨a, i⟩
      by_cases hy : y = a
      · subst hy
        rw [if_pos rfl, Finset.sum_eq_single i (fun s _ hs => if_neg fun he =>
          hs (congrArg Prod.snd he)) fun hi => absurd (Finset.mem_univ i) hi, if_pos rfl]
      · rw [if_neg hy]
        exact Finset.sum_eq_zero fun s _ => if_neg fun he => hy (congrArg Prod.fst he)
    simp only [δ, Finset.sum_sub_distrib, key]
  have step : ∀ d, π d.1 = π c₀ → ∀ z, Ch d.1 z → Ch (P.edge d).1 (z + δ d) := by
    rintro d hd z ⟨h1, h2, h3⟩
    have hflip : ∀ e, δ d (P.edge e) = -δ d e := by
      intro e
      have e1 : P.edge e = d ↔ e = P.edge d := ⟨fun he => by rw [← he, P.edge_edge],
        fun he => by rw [he, P.edge_edge]⟩
      have e2 : P.edge e = P.edge d ↔ e = d := P.edgePerm.injective.eq_iff
      simp only [δ, e1, e2]
      ring
    refine ⟨fun e => by simp only [Pi.add_apply, h1, hflip]; ring, fun e he => ?_, fun y => ?_⟩
    · by_contra hne
      have hz0 : z e = 0 := by_contra fun hz => hne (h2 e hz)
      refine he ?_
      have e1 : e ≠ d := fun he' => hne (he' ▸ hd)
      have e2 : e ≠ P.edge d := fun he' => hne (he' ▸ (hπ.edge d).trans hd)
      simp [δ, hz0, e1, e2]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h3, hδsum]
      exact sub_add_sub_cancel _ _ _
  have hzero : Ch c₀ 0 := ⟨fun d => by simp, fun d hd => absurd rfl hd, fun y => by simp⟩
  have hex : ∀ x, π x = π c₀ → ∃ z, Ch x z := by
    intro x hx
    suffices ∀ y, Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) c₀ y →
        π y = π c₀ ∧ ∃ z, Ch y z from (this x (hπ.joined c₀ x hx.symm)).2
    intro y hy
    induction hy with
    | refl => exact ⟨rfl, 0, hzero⟩
    | @tail a b _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      obtain ⟨ha, z, hz⟩ := ih
      exact ⟨(hπ.edge (a, i)).trans ha, _, step (a, i) ha z hz⟩
  let val : (P.Dart → ℤ) → ℂ := fun z => (∑ d, (z d : ℂ) * c d) / 2
  have huniq : ∀ x z z', Ch x z → Ch x z' → val z = val z' := by
    rintro x z z' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    have hflow : P.IsFlowOn π (π c₀) (z - z') := by
      refine ⟨fun d => by simp only [Pi.sub_apply, h1, h1']; ring, fun y => ?_, fun d hd => ?_⟩
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, h3, h3', sub_self]
      · by_contra hne
        exact hd (by simp [show z d = 0 from by_contra fun hz => hne (h2 d hz),
          show z' d = 0 from by_contra fun hz => hne (h2' d hz)])
    have h0 := h _ hflow
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h0
    simp only [val, h0]
  let Φ : P.Crossing → ℂ := fun x => if hx : π x = π c₀ then v₀ + val (hex x hx).choose else 0
  refine ⟨Φ, ?_, fun d hd => ?_⟩
  · simp only [Φ, dif_pos]
    rw [huniq c₀ _ 0 (hex c₀ rfl).choose_spec hzero]
    simp [val]
  · have hd' : π (P.edge d).1 = π c₀ := (hπ.edge d).trans hd
    simp only [Φ, dif_pos hd, dif_pos hd']
    rw [huniq _ _ _ (hex _ hd').choose_spec (step d hd _ (hex _ hd).choose_spec)]
    have hδc : ∑ e, (δ d e : ℂ) * c e = c d - c (P.edge d) := by
      simp [δ, sub_mul, Finset.sum_sub_distrib]
    simp only [val, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hδc, hc]
    ring

namespace ComplexDrawing

variable {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- Two points with the same winding numbers about a piece are not separated by it. -/
theorem mem_connectedComponentIn_of_pieceWinding_eq (hπ : P.IsPieceMap π) (c₀ : P.Crossing)
    {a b : ℂ} (ha : a ∉ A.pieceSet π (π c₀)) (hb : b ∉ A.pieceSet π (π c₀))
    (hw : A.pieceWinding π (π c₀) a = A.pieceWinding π (π c₀) b) :
    b ∈ connectedComponentIn (A.pieceSet π (π c₀))ᶜ a := by
  classical
  refine Jordan.mem_connectedComponentIn_of_hasLogOn (isCompact_pieceSet _) ha hb ?_
  set B := A.pieceSet π (π c₀) with hB
  set f : ℂ → ℂ := fun q => (q - a) / (q - b) with hf
  have harc : ∀ d, o.out d = true → π d.1 = π c₀ → A.arcSet d ⊆ B :=
    fun d hd hi => arcSet_subset_pieceSet hd hi
  -- the increments of a logarithm along the arcs
  let g : P.Dart → ℝ → ℂ := fun d t =>
    (∫ u in A.par d..t, A.velocity (A.comp d) u / (A.curve (A.comp d) u - a)) -
      ∫ u in A.par d..t, A.velocity (A.comp d) u / (A.curve (A.comp d) u - b)
  have hoff : ∀ d, o.out d = true → π d.1 = π c₀ → ∀ q, q ∉ B →
      ∀ u ∈ uIcc (A.par d) (A.par d + A.step d), A.curve (A.comp d) u ≠ q :=
    fun d hd hi q hq u hu h => hq (h ▸ harc d hd hi (mem_image_of_mem _ hu))
  have hgexp : ∀ d, o.out d = true → π d.1 = π c₀ →
      ∀ t ∈ uIcc (A.par d) (A.par d + A.step d),
        Complex.exp (g d t) * f (A.point d) = f (A.curve (A.comp d) t) := by
    intro d hd hi t ht
    have hsub : uIcc (A.par d) t ⊆ uIcc (A.par d) (A.par d + A.step d) :=
      uIcc_subset_uIcc left_mem_uIcc ht
    have h1 := LogIntegral.exp_integral_mul (A.hasDerivAt (A.comp d))
      (A.continuous_velocity (A.comp d)) fun u hu => hoff d hd hi a ha u (hsub hu)
    have h2 := LogIntegral.exp_integral_mul (A.hasDerivAt (A.comp d))
      (A.continuous_velocity (A.comp d)) fun u hu => hoff d hd hi b hb u (hsub hu)
    have h3 : A.point d - b ≠ 0 := sub_ne_zero.2 (hoff d hd hi b hb _ left_mem_uIcc)
    simp only [hf, g, Complex.exp_sub, ← h1, ← h2, point]
    field_simp
  have hgcont : ∀ d, o.out d = true → π d.1 = π c₀ →
      ContinuousOn (g d) (uIcc (A.par d) (A.par d + A.step d)) := by
    intro d hd hi
    refine ContinuousOn.sub ?_ ?_
    · exact intervalIntegral.continuousOn_primitive_interval'
        (LogIntegral.intervalIntegrable_integrand (A.continuous_curve _) (A.continuous_velocity _)
          (hoff d hd hi a ha)) left_mem_uIcc
    · exact intervalIntegral.continuousOn_primitive_interval'
        (LogIntegral.intervalIntegrable_integrand (A.continuous_curve _) (A.continuous_velocity _)
          (hoff d hd hi b hb)) left_mem_uIcc
  -- they come from a potential on the crossings
  let J : P.Dart → ℂ := fun d => A.arcIntegral d a - A.arcIntegral d b
  let c : P.Dart → ℂ := fun d => if o.out d = true then J d else -J (P.edge d)
  have hc : ∀ d, c (P.edge d) = -c d := by
    intro d
    simp only [c, o.out_edge, P.edge_edge]
    cases o.out d <;> simp
  have hsum : ∀ z : P.Dart → ℤ, P.IsFlowOn π (π c₀) z → ∑ d, (z d : ℂ) * c d = 0 := by
    intro z hz
    have heq : A.windingSum z a = A.windingSum z b := by
      have hn := congrFun hw z
      simp only [pieceWinding, if_pos hz] at hn
      rw [windingSum_eq_windingNumber hz.1 hz.2.1 fun d hd hzd h =>
          ha (harc d hd (hz.2.2 d hzd) h),
        windingSum_eq_windingNumber hz.1 hz.2.1 fun d hd hzd h =>
          hb (harc d hd (hz.2.2 d hzd) h), hn]
    have hs : ∑ d, (if o.out d = true then (z d : ℂ) * J d else 0) = 0 := by
      refine Eq.trans ?_ (sub_eq_zero.2 heq)
      rw [windingSum, windingSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [J, mul_sub]
    have hs' : ∑ d, (if o.out d = true then 0 else (z d : ℂ) * -J (P.edge d)) =
        ∑ d, (if o.out d = true then (z d : ℂ) * J d else 0) := by
      rw [← Equiv.sum_comp P.edgePerm]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (if o.out (P.edge d) = true then 0 else
        (z (P.edge d) : ℂ) * -J (P.edge (P.edge d))) = _
      rw [o.out_edge, P.edge_edge, hz.1]
      cases o.out d <;> simp
    calc ∑ d, (z d : ℂ) * c d
        = ∑ d, ((if o.out d = true then (z d : ℂ) * J d else 0) +
            if o.out d = true then 0 else (z d : ℂ) * -J (P.edge d)) :=
          Finset.sum_congr rfl fun d _ => by simp only [c]; split_ifs <;> ring
      _ = 0 := by rw [Finset.sum_add_distrib, hs', hs, add_zero]
  have hne : ∀ q ∈ B, f q ≠ 0 := fun q hq =>
    div_ne_zero (sub_ne_zero.2 fun h => ha (h ▸ hq)) (sub_ne_zero.2 fun h => hb (h ▸ hq))
  obtain ⟨Φ, hΦ₀, hΦ⟩ := hπ.exists_potential c₀ (Complex.log (f (A.point (c₀, 0)))) c hc hsum
  have hΦd : ∀ d, o.out d = true → π d.1 = π c₀ → Φ (P.edge d).1 = Φ d.1 +
      g d (A.par d + A.step d) :=
    fun d hd hi => by
      have := hΦ d hi
      simp only [c, if_pos hd] at this
      exact sub_eq_iff_eq_add'.1 this
  have hΦexp : ∀ x, π x = π c₀ → Complex.exp (Φ x) = f (A.point (x, 0)) := by
    intro x hx
    suffices ∀ y, Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) c₀ y →
        π y = π c₀ ∧ Complex.exp (Φ y) = f (A.point (y, 0)) from
      (this x (hπ.joined c₀ x hx.symm)).2
    intro y hy
    induction hy with
    | refl => exact ⟨rfl, by rw [hΦ₀, Complex.exp_log (hne _ (point_mem_pieceSet hπ (c₀, 0)))]⟩
    | @tail x y _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      obtain ⟨hx, he⟩ := ih
      refine ⟨(hπ.edge (x, i)).trans hx, ?_⟩
      rw [← A.point_eq x i] at he
      rw [← A.point_eq (P.edge (x, i)).1 (P.edge (x, i)).2]
      have key : ∀ d, o.out d = true → π d.1 = π c₀ →
          (Complex.exp (Φ (P.edge d).1) = f (A.point (P.edge d)) ↔
            Complex.exp (Φ d.1) = f (A.point d)) := by
        intro d hd hi
        have h1 := hgexp d hd hi _ right_mem_uIcc
        rw [A.curve_add_step hd] at h1
        rw [hΦd d hd hi, Complex.exp_add, ← h1, mul_comm (Complex.exp (Φ d.1))]
        exact mul_right_inj' (Complex.exp_ne_zero _)
      by_cases hd : o.out (x, i) = true
      · exact (key _ hd hx).2 he
      · have h2 := key (P.edge (x, i)) (out_edge_of_not_out hd) ((hπ.edge (x, i)).trans hx)
        rw [P.edge_edge] at h2
        exact h2.1 he
  -- the logarithm on the piece
  have hpoint : ∀ d, A.point d = A.point (d.1, 0) := fun d => A.point_eq d.1 d.2
  let par : ℂ → P.Dart × ℝ := fun q => if h : ∃ x : P.Dart × ℝ, o.out x.1 = true ∧
    π x.1.1 = π c₀ ∧ x.2 ∈ uIcc (A.par x.1) (A.par x.1 + A.step x.1) ∧
      A.curve (A.comp x.1) x.2 = q then h.choose else ((c₀, 0), 0)
  let φ : ℂ → ℂ := fun q => Φ (par q).1.1 + g (par q).1 (par q).2
  have hφ : ∀ d, o.out d = true → π d.1 = π c₀ →
      ∀ t ∈ uIcc (A.par d) (A.par d + A.step d),
        φ (A.curve (A.comp d) t) = Φ d.1 + g d t := by
    intro d hd hi t ht
    have hx : ∃ x : P.Dart × ℝ, o.out x.1 = true ∧ π x.1.1 = π c₀ ∧
        x.2 ∈ uIcc (A.par x.1) (A.par x.1 + A.step x.1) ∧
        A.curve (A.comp x.1) x.2 = A.curve (A.comp d) t := ⟨(d, t), hd, hi, ht, rfl⟩
    have hspec := hx.choose_spec
    simp only [φ, par, dif_pos hx]
    obtain ⟨hd', hi', ht', he⟩ := hspec
    generalize hx.choose.1 = d', hx.choose.2 = t' at hd' hi' ht' he ⊢
    rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d' hd').le)] at ht'
    rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d hd).le)] at ht
    have hends : ∀ e : P.Dart, o.out e = true → π e.1 = π c₀ →
        ∀ u ∈ Icc (A.par e) (A.par e + A.step e), u ∈ Ioo (A.par e) (A.par e + A.step e) ∨
          ∃ x : P.Crossing, A.curve (A.comp e) u = A.point (x, 0) ∧ Φ e.1 + g e u = Φ x := by
      intro e he hei u hu
      rcases hu.1.eq_or_lt with rfl | h1
      · exact .inr ⟨e.1, hpoint e, by simp [g]⟩
      rcases hu.2.eq_or_lt with rfl | h2
      · exact .inr ⟨(P.edge e).1, (A.curve_add_step he).trans (hpoint _), (hΦd e he hei).symm⟩
      exact .inl ⟨h1, h2⟩
    rcases hends d hd hi t ht with h | ⟨x, hx1, hx2⟩
    · obtain ⟨rfl, rfl⟩ := A.eq_of_curve_eq_of_mem hd hd' h ht' he
      rfl
    rcases hends d' hd' hi' t' ht' with h | ⟨x', hx1', hx2'⟩
    · obtain ⟨rfl, rfl⟩ := A.eq_of_curve_eq_of_mem hd' hd h ht he.symm
      rfl
    rw [hx2, hx2']
    exact congrArg Φ (fst_eq_of_point_eq (d := (x, 0)) (d' := (x', 0))
      (hx1'.symm.trans (he.trans hx1)))
  refine ⟨φ, ?_, ?_⟩
  · have hBu : B = ⋃ d : P.Dart, if o.out d = true ∧ π d.1 = π c₀ then A.arcSet d else ∅ := by
      ext q
      simp only [hB, pieceSet, mem_iUnion]
      constructor
      · rintro ⟨d, hd, hq⟩
        exact ⟨d, by rw [if_pos (show o.out d = true ∧ π d.1 = π c₀ from hd)]; exact hq⟩
      · rintro ⟨d, hq⟩
        split_ifs at hq with hd
        · exact ⟨d, hd, hq⟩
        · exact hq.elim
    rw [hBu]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun d => ?_) fun d => ?_
    · split_ifs
      exacts [(isCompact_uIcc.image (A.continuous_curve _)).isClosed, isClosed_empty]
    · split_ifs with hd
      swap
      · exact continuousOn_empty _
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨A.curve (A.comp d) '' (uIcc (A.par d) (A.par d + A.step d) ∩
        (fun t => Φ d.1 + g d t) ⁻¹' C), IsCompact.isClosed ?_, ?_⟩
      · refine IsCompact.image ?_ (A.continuous_curve _)
        exact IsCompact.of_isClosed_subset isCompact_uIcc
          ((continuousOn_const.add (hgcont d hd.1 hd.2)).preimage_isClosed_of_isClosed isClosed_Icc
            hC) inter_subset_left
      · ext q
        constructor
        · rintro ⟨hq, t, ht, rfl⟩
          exact ⟨⟨t, ⟨ht, by simpa [hφ d hd.1 hd.2 t ht] using hq⟩, rfl⟩, t, ht, rfl⟩
        · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, -⟩
          exact ⟨by simpa [hφ d hd.1 hd.2 t ht] using htC, t, ht, rfl⟩
  · intro q hq
    obtain ⟨d, ⟨hd, hi⟩, t, ht, rfl⟩ := mem_iUnion₂.1 hq
    rw [hφ d hd hi t ht, Complex.exp_add, hΦexp d.1 hi, ← A.point_eq d.1 d.2, mul_comm]
    exact (hgexp d hd hi t ht).symm

namespace PartData

variable {ι : Type} {L : ℕ} (M : A.PartData ι L)

/-- Two points with the same winding numbers about one part are not separated by it. -/
theorem mem_connectedComponentIn_partSet (i : ι ⊕ Fin L) {a b : ℂ} (ha : a ∉ M.partSet i)
    (hb : b ∉ M.partSet i) (hw : M.partWinding i a = M.partWinding i b) :
    b ∈ connectedComponentIn (M.partSet i)ᶜ a := by
  rcases i with i | j
  · obtain ⟨c₀, rfl⟩ := M.piece_surjective i
    exact mem_connectedComponentIn_of_pieceWinding_eq M.isPieceMap c₀ ha hb hw
  · obtain ⟨γ, hγ, hinj, hrange⟩ := M.exists_loop j
    change a ∉ M.loopSet j at ha
    change b ∉ M.loopSet j at hb
    change b ∈ connectedComponentIn (M.loopSet j)ᶜ a
    classical
    change (if a ∈ Jordan.inside (M.loopSet j) then (1 : (P.Dart → ℤ) → ℤ) else 0) =
      if b ∈ Jordan.inside (M.loopSet j) then 1 else 0 at hw
    have hiff : a ∈ Jordan.inside (M.loopSet j) ↔ b ∈ Jordan.inside (M.loopSet j) := by
      constructor <;> intro h <;> by_contra h'
      · rw [if_pos h, if_neg h'] at hw
        exact one_ne_zero (congrFun hw 0 : (1 : ℤ) = 0)
      · rw [if_pos h, if_neg h'] at hw
        exact zero_ne_one (congrFun hw 0 : (0 : ℤ) = 1)
    rw [← hrange] at ha hb hiff ⊢
    rcases Jordan.mem_inside_or_mem_outside ha with h | h
    · exact (Jordan.isConnected_inside_range hγ hinj).isPreconnected.subset_connectedComponentIn
        h Jordan.inside_subset_compl (hiff.1 h)
    · have hb' : b ∈ Jordan.outside (range γ) :=
        (Jordan.mem_inside_or_mem_outside hb).resolve_left fun h' =>
          (Jordan.disjoint_inside_outside _).le_bot ⟨hiff.2 h', h⟩
      exact (Jordan.isConnected_outside_range hγ).isPreconnected.subset_connectedComponentIn
        h (fun x hx => hx.1) hb'

/-- **The regions of a drawing are connected**: points off the drawing with the same winding
numbers about all parts lie in one component of its complement. -/
theorem mem_connectedComponentIn_of_partWinding_eq [Finite ι] {a b : ℂ}
    (ha : ∀ i, a ∉ M.partSet i) (hb : ∀ i, b ∉ M.partSet i)
    (hw : ∀ i, M.partWinding i a = M.partWinding i b) :
    b ∈ connectedComponentIn (⋃ i, M.partSet i)ᶜ a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset (ι ⊕ Fin L), b ∈ connectedComponentIn (⋃ i ∈ s, M.partSet i)ᶜ a by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    refine Jordan.mem_connectedComponentIn_union (M.isPieceFamily.isCompact i)
      (s.isCompact_biUnion fun j _ => M.isPieceFamily.isCompact j) ?_
      (M.mem_connectedComponentIn_partSet i (ha i) (hb i) (hw i)) ih
    rw [show M.partSet i ∩ ⋃ j ∈ s, M.partSet j = ∅ from disjoint_iff_inter_eq_empty.1 <|
      disjoint_iUnion₂_right.2 fun j hj => M.isPieceFamily.disjoint i j fun h => hi (h ▸ hj)]
    exact isPreconnected_empty

end PartData

end ComplexDrawing

end Diagram.RawPD

end
