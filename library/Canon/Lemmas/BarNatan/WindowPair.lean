/-
Regions and free curves of two drawings with a common window.
-/
import Canon.Lemmas.BarNatan.WindowSeams
import Canon.Lemmas.Diagram.Raw.Drawing.Component

/-!
# Two drawings with a common window

Two drawings that follow one another outside a window have the same regions and free curves
there: a region outside is known by the values of the two drawings at its points, and unless it
touches the window it is known by the value of the first alone.  A free curve that avoids the
window is one of the other drawing; one through the window is not.

## Main definitions and results

* `BarNatan.pairValues`, `BarNatan.mem_pairValues`, `BarNatan.eq_of_fst_eq`;
* `BarNatan.exists_free_of_follows`;
* `BarNatan.inter_image_nonempty_iff`, `BarNatan.range_ne_of_port`.
-/

open Set Filter ComplexCurve Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing
open scoped Topology

noncomputable section

namespace BarNatan

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} {ι ι' : Type} {L L' : ℕ}
  (N : A.PartData ι L) (N' : B.PartData ι' L')

/-- The winding numbers about the parts of two drawings at a point. -/
def pairValue (x : ℂ) :
    (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) × (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ) :=
  (fun i => N.partWinding i x, fun i => N'.partWinding i x)

/-- The pairs of values at the points off two drawings and a window and at the points `w q`. -/
def pairValues (K : Set ℂ) (w : Fin 4 → ℂ) :
    Set ((ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) × (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ)) :=
  pairValue N N' '' {x | x ∉ K ∧ (∀ i, x ∉ N.partSet i) ∧ ∀ i, x ∉ N'.partSet i} ∪
    range fun q => pairValue N N' (w q)

variable {K : Set ℂ} {w : Fin 4 → ℂ}

/-- The two values next to a common stretch of the two drawings are those of a point outside. -/
theorem mem_pairValues (hK : IsClosed K) {i : Fin k} {j : Fin k'} {t u a b : ℝ}
    (hi : A.IsSimple i t) (hj : ∀ u' ∈ Ioo a b, B.IsSimple j u') (hu : u ∈ Ioo a b)
    (hKt : A.curve i t ∉ K) (he : B.curve j u = A.curve i t) {c : ℝ} (hc : 0 < c)
    (hv : B.velocity j u = c * A.velocity i t) {s : ℝ} (hs : s ≠ 0) :
    (N.rightValue i t s, N'.rightValue j u s) ∈ pairValues N N' K w := by
  set v := -((s : ℂ) * A.velocity i t * Complex.I) with hvdef
  have hw : cross (s * B.velocity j u) v < 0 := by
    rw [hv, hvdef, show (s : ℂ) * ((c : ℂ) * A.velocity i t) =
        ((c : ℝ) : ℂ) * ((s : ℂ) * A.velocity i t) from mul_left_comm _ _ _, cross_real_mul_left,
            cross_neg_right,
      cross_mul_self_left, Complex.I_im, mul_one]
    nlinarith [mul_pos hc (Complex.normSq_pos.2
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hs) (A.velocity_ne_zero i t)))]
  obtain ⟨ε, ⟨h1, h1'⟩, ⟨h2, h2'⟩, hεK⟩ := ((N.eventually_rightValue hi hs).and
    ((N'.eventually_eq_rightValue hj hu hu hs hw).and
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * v ∉ K from
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
        (f := fun ε : ℝ => A.curve i t + ε * v) (by fun_prop) 0 (A.curve i t) (by simp))
        ).eventually (hK.isOpen_compl.mem_nhds hKt)))).exists
  rw [he] at h2 h2'
  refine .inl ⟨_, ⟨hεK, h1, h2⟩, Prod.ext ?_ ?_⟩
  · exact h1'
  · exact h2'

/-- Near a point off two drawings their values are constant. -/
theorem eventually_pairValue_eq [Finite ι] [Finite ι'] {x : ℂ} (hx : ∀ i, x ∉ N.partSet i)
    (hx' : ∀ i, x ∉ N'.partSet i) :
    ∀ᶠ y in 𝓝 x, pairValue N N' y = pairValue N N' x := by
  have key : ∀ {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {ι : Type}
      [Finite ι] {L : ℕ} (N : A.PartData ι L) {x : ℂ}, (∀ i, x ∉ N.partSet i) →
      ∀ᶠ y in 𝓝 x, (fun i => N.partWinding i y) = fun i => N.partWinding i x := by
    intro P o k A ι _ L N x hx
    refine (eventually_all.2 fun i => ?_).mono fun y hy => funext hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (N.isPieceFamily.isCompact i).isClosed.isOpen_compl
      x (hx i)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact N.isPieceFamily.eq_of_isPreconnected i _ (convex_ball x r).isPreconnected
      (disjoint_left.2 fun z hz => hball hz) y hy x (Metric.mem_ball_self hr)
  filter_upwards [key N hx, key N' hx'] with y h1 h2
  exact Prod.ext h1 h2

/-- **A region that does not touch the window is known by the first drawing.** -/
theorem eq_of_fst_eq [DecidableEq ι] [Finite ι] [Finite ι'] {p : Fin 4 → ℂ} (hK : IsClosed K)
    (hp : ∀ q, p q ∈ A.support)
    (hcov : ∀ x ∈ frontier K, (∀ q, x ≠ p q) → ∃ q, ∃ S : Set ℂ, IsPreconnected S ∧
      S ⊆ frontier K ∧ (∀ q', p q' ∉ S) ∧ x ∈ S ∧ w q ∈ S)
    (hoff : ∀ x ∈ frontier K, (∀ q, x ≠ p q) → x ∉ A.support ∧ x ∉ B.support)
    (hw : ∀ q, w q ∈ frontier K ∧ ∀ q', w q ≠ p q')
    (hsup : ∀ x ∈ A.support, ∃ i, x ∈ N.partSet i)
    (hBA : ∀ x ∈ B.support, x ∉ K → x ∈ A.support)
    {v v' : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) × (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ)}
    (hv : v ∈ pairValues N N' K w) (hv' : v' ∈ pairValues N N' K w)
    (hne : ∀ q, v ≠ pairValue N N' (w q)) (h : v.1 = v'.1) : v = v' := by
  obtain ⟨x, ⟨hxK, hx, hx'⟩, rfl⟩ | ⟨q, rfl⟩ := hv
  swap
  · exact absurd rfl (hne q)
  set U := (⋃ i, N.partSet i) ∪ K with hU
  have hUc : IsClosed U :=
    (isClosed_iUnion_of_finite fun i => (N.isPieceFamily.isCompact i).isClosed).union hK
  have hxU : x ∈ Uᶜ := fun hm => hm.elim (fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hx i hi) hxK
  set C := connectedComponentIn Uᶜ x
  have hCU : C ⊆ Uᶜ := connectedComponentIn_subset _ _
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hxU
  have hCA : ∀ i, Disjoint C (N.partSet i) := fun i =>
    disjoint_left.2 fun y hy hy' => hCU hy (.inl (mem_iUnion.2 ⟨i, hy'⟩))
  have hCB : ∀ i, Disjoint C (N'.partSet i) := fun i => disjoint_left.2 fun y hy hy' => by
    obtain ⟨i', hi'⟩ := hsup y (hBA y (N'.partSet_subset_support i hy') fun hm => hCU hy (.inr hm))
    exact hCU hy (.inl (mem_iUnion.2 ⟨i', hi'⟩))
  have hconst : ∀ y ∈ C, pairValue N N' y = pairValue N N' x := fun y hy =>
    Prod.ext (N.partWinding_eq_of_isPreconnected hC hCA hy hxC)
      (N'.partWinding_eq_of_isPreconnected hC hCB hy hxC)
  -- the region does not touch the window away from the ends
  have htouch : ∀ y ∈ closure C, y ∈ K → y ∈ A.support := by
    intro y hy hyK
    by_contra hyA
    have hfr : y ∈ frontier K := ⟨subset_closure hyK, fun hi => by
      obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hy _ (isOpen_interior.mem_nhds hi)
      exact hCU hzC (.inr (interior_subset hz))⟩
    have hyp : ∀ q, y ≠ p q := fun q hq => hyA (hq ▸ hp q)
    obtain ⟨q, S, hS, hSK, hSp, hyS, hwS⟩ := hcov y hfr hyp
    have hSoff : ∀ z ∈ S, z ∉ A.support ∧ z ∉ B.support := fun z hz =>
      hoff z (hSK hz) fun q' hq' => hSp q' (hq' ▸ hz)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hy _ (eventually_pairValue_eq N N'
      (fun i hi => (hSoff y hyS).1 (N.partSet_subset_support i hi))
      (fun i hi => (hSoff y hyS).2 (N'.partSet_subset_support i hi)))
    refine hne q ((hconst z hzC).symm.trans (hz.trans (Prod.ext ?_ ?_)))
    · exact N.partWinding_eq_of_isPreconnected hS (fun i => disjoint_left.2 fun z hz hz' =>
        (hSoff z hz).1 (N.partSet_subset_support i hz')) hyS hwS
    · exact N'.partWinding_eq_of_isPreconnected hS (fun i => disjoint_left.2 fun z hz hz' =>
        (hSoff z hz).2 (N'.partSet_subset_support i hz')) hyS hwS
  -- so it is a whole region of the first drawing
  set W' := (⋃ i, N.partSet i)ᶜ
  have hCW : connectedComponentIn W' x ⊆ C := by
    have hopen : IsOpen C := hUc.isOpen_compl.connectedComponentIn
    refine (isPreconnected_connectedComponentIn).subset_of_closure_inter_subset hopen
      ⟨x, mem_connectedComponentIn (fun hm => hxU (.inl hm)), hxC⟩ ?_
    rintro y ⟨hy, hyW⟩
    have hyU : y ∈ Uᶜ := by
      rintro (hm | hm)
      · exact connectedComponentIn_subset W' x hyW hm
      · obtain ⟨i, hi⟩ := hsup y (htouch y hy hm)
        exact connectedComponentIn_subset W' x hyW (mem_iUnion.2 ⟨i, hi⟩)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl y hyU
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hy _ (Metric.ball_mem_nhds y hr)
    have hsub := (hC.union z hzC hz (convex_ball y r).isPreconnected).subset_connectedComponentIn
      (Or.inl hxC) (union_subset hCU hball)
    exact hsub (Or.inr (Metric.mem_ball_self hr))
  have key : ∀ y, (∀ i, y ∉ N.partSet i) →
      (fun i => N.partWinding i x) = (fun i => N.partWinding i y) → y ∈ C := fun y hy he =>
    hCW (N.mem_connectedComponentIn_of_partWinding_eq hx hy fun i => congrFun he i)
  obtain ⟨y, ⟨-, hy, -⟩, rfl⟩ | ⟨q, rfl⟩ := hv'
  · exact (hconst y (key y hy h)).symm
  · exact absurd (Or.inr (hK.frontier_subset (hw q).1)) (hCU (key (w q) (fun i hi =>
      (hoff _ (hw q).1 (hw q).2).1 (N.partSet_subset_support i hi)) h))

/-- **A free curve that avoids the window is one of the other drawing.** -/
theorem exists_free_of_follows (hf : A.Follows B K)
    (hdart : ∀ d', ∃ d, A.point d = B.point d')
    (hns : ∀ i t, ¬ B.IsSimple i t → ∃ d', SameParam (B.comp d') i (B.par d') t)
    (hfree : ∀ i, (∀ d, B.comp d ≠ i) → ∃ j, N'.free j = i) {j : Fin L}
    (hj : ∀ t, A.curve (N.free j) t ∉ K) :
    ∃ j' u, range (B.curve (N'.free j')) = range (A.curve (N.free j)) ∧
      B.curve (N'.free j') u = A.curve (N.free j) 0 ∧
        ∃ c : ℝ, 0 < c ∧ B.velocity (N'.free j') u = c * A.velocity (N.free j) 0 := by
  obtain ⟨i, ψ, hψc, hψm, hψ⟩ := hf (N.free j) 0 (2 * Real.pi) Real.two_pi_pos.le
    fun t _ hm => hj t (interior_subset hm)
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h1 : 2 * Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hsim : ∀ t ∈ Icc 0 (2 * Real.pi), B.IsSimple i (ψ t) := fun t ht => by
    by_contra hn
    obtain ⟨d', hd'⟩ := hns _ _ hn
    obtain ⟨d, hd⟩ := hdart d'
    refine A.not_isSimple_par d ((N.isSimple_free j t).of_sameParam (N.isSimple_free j t _ _ ?_))
    exact hd.trans ((B.curve_eq_of_sameParam hd').trans (hψ t ht).1)
  obtain ⟨-, m, hm⟩ := hsim _ h1 i (ψ 0) <| by
    rw [(hψ 0 h0).1, (hψ _ h1).1]
    exact ((A.periodic _).eq).symm
  have hlt := hψm h0 h1 Real.two_pi_pos
  have hm1 : m ≤ -1 := by
    by_contra hcon
    have : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
    nlinarith [Real.two_pi_pos]
  -- every point of the curve is one of the stretch
  have hall : ∀ u, ∃ t ∈ Icc 0 (2 * Real.pi), SameParam i i u (ψ t) := by
    intro u
    have hper : toIcoMod Real.two_pi_pos (ψ 0) u ∈ Icc (ψ 0) (ψ (2 * Real.pi)) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos (ψ 0) u
      refine ⟨this.1, ?_⟩
      have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
      nlinarith [this.2, Real.two_pi_pos]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc Real.two_pi_pos.le hψc hper
    refine ⟨t, ht, rfl, toIcoDiv Real.two_pi_pos (ψ 0) u, ?_⟩
    have h2 := self_sub_toIcoMod Real.two_pi_pos (ψ 0) u
    rw [zsmul_eq_mul] at h2
    rw [he, h2]
  obtain ⟨j', rfl⟩ := hfree i fun d hd => by
    obtain ⟨t, ht, hs⟩ := hall (B.par d)
    exact B.not_isSimple_par d (hd ▸ (hsim t ht).of_sameParam hs)
  refine ⟨j', ψ 0, Subset.antisymm ?_ ?_, (hψ 0 h0).1, (hψ 0 h0).2⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht, hs⟩ := hall u
    exact ⟨t, ((B.curve_eq_of_sameParam hs).trans (hψ t ht).1).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨ψ (toIcoMod Real.two_pi_pos 0 t), (hψ _ ?_).1.trans ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨this.1, sub_nonpos.1 (sub_le_iff_le_add.2 this.2.le)⟩
    · rw [← self_sub_toIcoDiv_zsmul]
      exact (A.periodic _).sub_zsmul_eq _

/-- A free curve is known by its range. -/
theorem free_eq_of_range_eq {j j₁ : Fin L}
    (h : range (A.curve (N.free j)) = range (A.curve (N.free j₁))) : j = j₁ := by
  obtain ⟨t, ht⟩ : A.curve (N.free j) 0 ∈ range (A.curve (N.free j₁)) := h ▸ mem_range_self 0
  exact N.free_injective (N.isSimple_free j 0 _ _ ht).1.symm

section Markers

variable {p w' : Fin 4 → ℂ} {out : Fin 4 → Bool} {τ τ' : Fin 4 → Fin 4} {D : Type*} [Finite D]
  (S : A.ArcsIn K p w out τ) (e : D ≃ P.Dart) (S' : B.ArcsIn K p w' out τ') (e' : D ≃ P'.Dart)
  {next : Fin 4 ⊕ D → Fin 4 ⊕ D} {dist dist' : Fin 4 ⊕ D → ℝ}
  (h : ∀ z, IsNext S e z (next z) (dist z)) (h' : ∀ z, IsNext S' e' z (next z) (dist' z))
  (hK : IsClosed K) (hp : ∀ q, p q ∈ frontier K) (hinj : Function.Injective p)
  (hτ : Function.Involutive τ) (hτ' : Function.Involutive τ')

/-- **A free curve of the first drawing meets an arc of the second** exactly when an end on it
lies on the curve of markers of the arc. -/
theorem inter_image_nonempty_iff (hout : ∀ d, o'.out (e' d) = o.out (e d))
    (hpoint : ∀ d, B.point (e' d) = A.point (e d))
    (hmid : ∀ z, ∀ θ ∈ Ioo 0 (dist' z), ∃ θ₀ ∈ Ioo 0 (dist z),
      B.curve (markComp S' e' z) (markPar S' e' z + dirSgn (markOut out o e z) * θ) =
        A.curve (markComp S e z) (markPar S e z + dirSgn (markOut out o e z) * θ₀))
    (hshare : ∀ q q' : Fin 4, ∃ r, (r = q ∨ r = τ q) ∧ (r = q' ∨ r = τ' q')) (j : Fin L) (d : D) :
    (range (A.curve (N.free j)) ∩ (fun θ => B.curve (B.comp (e' d))
        (B.par (e' d) + o'.sgn (e' d) * θ)) '' Icc 0 (B.len (e' d))).Nonempty ↔
      ∃ q, S.comp q = N.free j ∧
        (IsNext.markers S' e' h' hK hp hinj hτ').Rel (Sum.inl q) (Sum.inr d) := by
  classical
  have := Fintype.ofFinite D
  let sB := curveSetoid (IsNext.markers S' e' h' hK hp hinj hτ').involutive_arc
      (IsNext.markers S' e' h' hK hp hinj hτ').involutive_seam
  have hMd : (IsNext.markers S' e' h' hK hp hinj hτ').dart (e' d) = Sum.inr d :=
    congrArg Sum.inr (e'.symm_apply_apply d)
  constructor
  · rintro ⟨x, ⟨t, ht⟩, θ, hθ, hθx⟩
    dsimp only at hθx
    -- not at an end of the arc, as the free curve is simple
    have hend : ∀ d', B.point (e' d') ≠ x := fun d' hd' => by
      rw [hpoint, ← ht] at hd'
      exact A.not_isSimple_par _ ((N.isSimple_free j t).of_sameParam (N.isSimple_free j t _ _ hd'))
    have hθ' : θ ∈ Ioo 0 (B.len (e' d)) := by
      refine ⟨hθ.1.lt_of_ne fun he => hend d ?_, hθ.2.lt_of_ne fun he => ?_⟩
      · rw [← hθx, ← he, mul_zero, add_zero]
        rfl
      · obtain ⟨d'', hd''⟩ := e'.surjective (P'.edge (e' d))
        refine hend d'' ?_
        rw [hd'', ← hθx, he]
        have h1 := B.sameParam_arc (e' d) (B.len (e' d))
        rw [sub_self, mul_zero, add_zero] at h1
        exact (B.curve_eq_of_sameParam h1).symm
    have hxsimB := B.isSimple_arc (e' d) hθ'
    -- an end on the free curve at a port on the strand
    have hport : ∀ q, p q = x → S.comp q = N.free j := fun q hq =>
      (N.isSimple_free j t _ _ ((S.point q).trans (hq.trans ht.symm))).1
    have hK' : x ∈ K → ∀ q',
        (IsNext.markers S' e' h' hK hp hinj hτ').Rel (Sum.inl q') (Sum.inr d) →
        (∃ θ' ∈ Icc 0 (S'.len q'), B.curve (S'.comp q') (S'.par q' - dirSgn (out q') * θ') = x) →
        ∃ q, S.comp q = N.free j ∧
          (IsNext.markers S' e' h' hK hp hinj hτ').Rel (Sum.inl q) (Sum.inr d) := by
      intro hxK q' hrel _
      obtain ⟨q, θ₁, -, hs₁⟩ := S.covers _ t (ht ▸ hxK)
      obtain ⟨r, hr, hr'⟩ := hshare q q'
      refine ⟨r, ?_, ?_⟩
      · rcases hr with rfl | rfl
        exacts [hs₁.1.symm, (S.sameParam_pair q).1.trans hs₁.1.symm]
      · rcases hr' with rfl | rfl
        exacts [hrel, sB.trans
          (sB.symm ((IsNext.markers S' e' h' hK hp hinj hτ').rel_seam (Sum.inl q'))) hrel]
    obtain ⟨z', hrel, ⟨θ', hθ'', hs⟩ | ⟨hb, θ', hθ'', hs⟩⟩ | ⟨d', -, Θ', hΘ', hd'⟩ :=
      (IsNext.markers S' e' h' hK hp hinj hτ').exists_cover_or_dart (Sum.inr d) hθ'.1.le
    · change SameParam (B.comp (e' d)) _ (B.par (e' d) + dirSgn (o'.out (e' d)) * θ) _ at hs
      have hx : B.curve (markComp S' e' z')
          (markPar S' e' z' + dirSgn (markOut out o' e' z') * θ') = x :=
        (B.curve_eq_of_sameParam hs).symm.trans hθx
      rcases hθ''.1.eq_or_lt with rfl | hpos
      · rw [mul_zero, add_zero] at hx
        rcases z' with q | d'
        · exact ⟨q, hport q ((S'.point q).symm.trans hx), sB.symm hrel⟩
        · exact absurd hx (hend d')
      rcases hθ''.2.eq_or_lt with rfl | hlt
      · have hx' : B.curve (markComp S' e' (next z')) (markPar S' e' (next z')) = x :=
          (B.curve_eq_of_sameParam (h' z').sameParam).trans hx
        have hrel' : (IsNext.markers S' e' h' hK hp hinj hτ').Rel (next z') (Sum.inr d) :=
          sB.trans (sB.symm ((IsNext.markers S' e' h' hK hp hinj hτ').rel_arc z')) (sB.symm hrel)
        rcases hn : next z' with q | d' <;> rw [hn] at hx' hrel'
        · exact ⟨q, hport q ((S'.point q).symm.trans hx'), hrel'⟩
        · exact absurd hx' (hend d')
      · have hso : markOut out o' e' z' = markOut out o e z' := by
          rcases z' with q | d'
          exacts [rfl, hout d']
        obtain ⟨θ₀, hθ₀, he⟩ := hmid z' θ' ⟨hpos, hlt⟩
        rw [hso] at hx
        have hcomp : markComp S e z' = N.free j :=
          (N.isSimple_free j t _ _ ((he.symm.trans hx).trans ht.symm)).1
        rcases z' with q | d'
        · exact ⟨q, hcomp, sB.symm hrel⟩
        · exact absurd hcomp (N.comp_ne_free _ j)
    · rcases z' with q' | d'
      swap
      · exact absurd rfl hb
      change SameParam (B.comp (e' d)) _ (B.par (e' d) + dirSgn (o'.out (e' d)) * θ) _ at hs
      have hx : B.curve (S'.comp q') (S'.par q' - dirSgn (out q') * θ') = x :=
        (B.curve_eq_of_sameParam hs).symm.trans hθx
      refine hK' ?_ q' (sB.symm hrel) ⟨θ', hθ'', hx⟩
      rw [← hx]
      rcases hθ''.1.eq_or_lt with rfl | hpos
      · rw [mul_zero, sub_zero]
        exact S'.point q' ▸ hK.frontier_subset (hp q')
      rcases hθ''.2.eq_or_lt with rfl | hlt
      · show B.curve _ (S'.par q' - dirSgn (out q') * S'.len q') ∈ K
        rw [← B.curve_eq_of_sameParam (S'.sameParam_pair q'), S'.point]
        exact hK.frontier_subset (hp _)
      · exact interior_subset (S'.mem_interior q' θ' ⟨hpos, hlt⟩)
    · refine absurd ((B.isSimple_arc (e' d) (θ := Θ') ⟨hΘ'.1, lt_trans hΘ'.2 hθ'.2⟩).of_sameParam
        ?_) (B.not_isSimple_par d')
      exact hd'
  · rintro ⟨q, hq, hrel⟩
    obtain ⟨Θ, hΘ, hs⟩ :=
      (IsNext.markers S' e' h' hK hp hinj hτ').mem_Ioo_of_rel_dart (d := e' d) (y := Sum.inl q)
      (hMd ▸ sB.symm hrel) (seam_port_ne S' q)
    refine ⟨p q, ⟨S.par q, by rw [← hq]; exact S.point q⟩, Θ, Ioo_subset_Icc_self hΘ, ?_⟩
    exact (B.curve_eq_of_sameParam hs).symm.trans (S'.point q)

include S' h h' hK hp hinj hτ hτ' in
/-- **A free curve through the window is no curve of the other drawing.** -/
theorem range_ne_of_port (hτA : τ = ![3, 2, 1, 0])
    (hτB : τ' = ![1, 0, 3, 2]) (hout' : out 1 = !out 0 ∧ out 2 = out 0) {j : Fin L} {j' : Fin L'}
    {q₀ : Fin 4} (hq₀ : S.comp q₀ = N.free j) :
    range (B.curve (N'.free j')) ≠ range (A.curve (N.free j)) := by
  intro he
  classical
  have := Fintype.ofFinite D
  have hA : ∀ q, S.comp q = N.free j ↔ S'.comp q = N'.free j' := fun q => by
    constructor
    · intro hq
      obtain ⟨t, ht⟩ : p q ∈ range (B.curve (N'.free j')) :=
        he ▸ ⟨S.par q, by rw [← hq]; exact S.point q⟩
      exact (N'.isSimple_free j' t _ _ ((S'.point q).trans ht.symm)).1
    · intro hq
      obtain ⟨t, ht⟩ : p q ∈ range (A.curve (N.free j)) :=
        he.symm ▸ ⟨S'.par q, by rw [← hq]; exact S'.point q⟩
      exact (N.isSimple_free j t _ _ ((S.point q).trans ht.symm)).1
  have hstep : ∀ q, S.comp q = N.free j →
      S.comp (τ q) = N.free j ∧ S.comp (τ' q) = N.free j := fun q hq =>
    ⟨(S.sameParam_pair q).1.trans hq,
      (hA _).2 ((S'.sameParam_pair q).1.trans ((hA q).1 hq))⟩
  have hall : ∀ q, S.comp q = N.free j := by
    subst hτA hτB
    have h0 := hstep q₀ hq₀
    have h1 := hstep _ h0.1
    have h2 := hstep _ h0.2
    intro q
    fin_cases q₀ <;> fin_cases q <;>
      first | exact hq₀ | exact h0.1 | exact h0.2 | exact h1.2
  -- the arc at an end leads to an end
  have hnext : ∀ q, ∃ q', next (Sum.inl q) = Sum.inl q' := fun q => by
    rcases hn : next (Sum.inl q) with q' | d
    · exact ⟨q', rfl⟩
    · refine absurd ?_ (N.comp_ne_free (e d) j)
      have := (h (Sum.inl q)).sameParam.1
      rw [hn] at this
      exact this.trans (hall q)
  choose f hf using hnext
  have hff : ∀ q, f (f q) = q := fun q => by
    have h1 := (IsNext.markers S e h hK hp hinj hτ).involutive_arc (Sum.inl q)
    rw [hf, hf] at h1
    exact Sum.inl_injective h1
  have hfo : ∀ q, out (f q) = !out q := fun q => by
    have h1 := (h (Sum.inl q)).out_eq
    rw [hf] at h1
    exact h1
  let φ : Fin 4 ⊕ D → Bool := Sum.elim (fun q => decide (q = 0 ∨ q = f 0)) fun _ => false
  have hφf : ∀ z, φ (next z) = φ z := by
    rintro (q | d)
    · rw [hf]
      show decide (f q = 0 ∨ f q = f 0) = decide (q = 0 ∨ q = f 0)
      refine decide_eq_decide.2 ⟨?_, ?_⟩
      · rintro (h1 | h1)
        · exact .inr (by rw [← h1, hff])
        · exact .inl (by rw [← hff q, h1, hff])
      · rintro (rfl | rfl)
        exacts [.inr rfl, .inl (hff 0)]
    · rcases hn : next (Sum.inr d) with q | d'
      · have h1 := (IsNext.markers S e h hK hp hinj hτ).involutive_arc (Sum.inr d)
        rw [hn, hf] at h1
        exact absurd h1 Sum.inl_ne_inr
      · rfl
  have hcases : f 0 = 1 ∨ f 0 = 3 := by
    have h1 := hfo 0
    revert h1
    generalize f 0 = r
    fin_cases r <;> simp [hout'.1, hout'.2]
  rcases hcases with hf0 | hf0
  · have hb : ∀ z, φ (Sum.map τ' id z) = φ z := by
      subst hτB
      rintro (q | d)
      · show decide (![1, 0, 3, 2] q = 0 ∨ ![1, 0, 3, 2] q = f 0) = decide (q = 0 ∨ q = f 0)
        rw [hf0]
        revert q
        decide
      · rfl
    have h1 : φ (Sum.inl 0) = φ (Sum.inl 2) :=
      BarNatan.Markers.apply_eq_of_rel (IsNext.markers S' e' h' hK hp hinj hτ') hφf hb
        (rel_of_free S' e' h' hK hp hinj hτ' N'
        ((hA 0).1 (hall 0)) ((hA 2).1 (hall 2)))
    simp [φ, hf0] at h1
  · have hb : ∀ z, φ (Sum.map τ id z) = φ z := by
      subst hτA
      rintro (q | d)
      · show decide (![3, 2, 1, 0] q = 0 ∨ ![3, 2, 1, 0] q = f 0) = decide (q = 0 ∨ q = f 0)
        rw [hf0]
        revert q
        decide
      · rfl
    have h1 : φ (Sum.inl 0) = φ (Sum.inl 1) :=
      BarNatan.Markers.apply_eq_of_rel (IsNext.markers S e h hK hp hinj hτ) hφf hb
        (rel_of_free S e h hK hp hinj hτ N
        (hall 0) (hall 1))
    simp [φ, hf0] at h1

end Markers

end BarNatan

end
