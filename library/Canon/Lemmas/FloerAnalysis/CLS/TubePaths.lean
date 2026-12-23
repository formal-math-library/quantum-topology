/-
Paths off the divisor of a point are homotopic into a tube about it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.FloerAnalysis.CLS.DivisorTube
import Canon.Lemmas.FloerAnalysis.CLS.LoopLift

/-!
# Paths in a tube about a divisor

In a symmetric product of a connected surface with at least two entries, a path off the divisor
of a point `p` with ends in a tube about it is homotopic, off the divisor and relative to its
ends, to a path in the tube.  The punctured tube is path connected; and a loop at one of its
tuples comes from a loop of the second entry in the punctured surface, which is pushed out of
the small disc about `p` while the first entry stays near `p`.

## Main results

* `FloerAnalysis.DivisorAvoid.exists_push`: the radial push out of a disc.
* `FloerAnalysis.DivisorAvoid.exists_homotopy_into_tube`: the homotopy into the tube.
-/

noncomputable section

namespace FloerAnalysis.DivisorAvoid

open Set Metric Topology HeegaardFloer HeegaardFloer.DivisorLift
open SymmetricProductSpace
open scoped unitInterval

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S} {ρ : ℝ}

section Push

variable [T2Space S]

/-- A radial push of the punctured surface out of the disc of radius `ρ` about the puncture,
fixing two given points outside it. -/
theorem exists_push (hρ0 : 0 < ρ) (hρ : ρ < radius p) {a b : puncture p}
    (ha : (a : S) ∈ far p ρ) (hb : (b : S) ∈ far p ρ) :
    ∃ R : C(I × puncture p, puncture p), (∀ y, R (0, y) = y) ∧
      (∀ y, (R (1, y) : S) ∈ far p ρ) ∧ ∀ r, R (r, a) = a ∧ R (r, b) = b := by
  classical
  obtain ⟨η, hηρ, hη, hηa, hηb⟩ : ∃ η, ρ < η ∧ η ≤ radius p ∧
      ((a : S) ∈ (chartAt ℂ p).source → η ≤ ‖offset p a‖) ∧
      ((b : S) ∈ (chartAt ℂ p).source → η ≤ ‖offset p b‖) := by
    set m : puncture p → ℝ := fun y =>
      if (y : S) ∈ (chartAt ℂ p).source then ‖offset p y‖ else radius p with hm
    have hlt : ∀ y : puncture p, (y : S) ∈ far p ρ → ρ < m y := fun y hy => by
      simp only [hm]
      split_ifs with h
      · exact (mem_far_iff hρ.le).1 hy h
      · exact hρ
    refine ⟨min (radius p) (min (m a) (m b)), lt_min hρ (lt_min (hlt a ha) (hlt b hb)),
      min_le_left _ _, fun h => ?_, fun h => ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (if_pos h)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (if_pos h)
  have hη0 : 0 < η := hρ0.trans hηρ
  set F : I × puncture p → ℂ := fun q =>
    (max 1 ((q.1 : ℝ) * η / ‖offset p q.2‖) : ℝ) • offset p q.2 with hF
  set f : I × puncture p → S := fun q =>
    if (q.2 : S) ∈ near p η then point p (F q) else q.2 with hf
  have hoff : ∀ y : puncture p, (y : S) ∈ (chartAt ℂ p).source → 0 < ‖offset p y‖ := fun y hy =>
    norm_pos_iff.2 fun h => y.2 ((offset_eq_zero_iff hy).1 h)
  have hFnorm : ∀ q : I × puncture p, (q.2 : S) ∈ (chartAt ℂ p).source →
      ‖F q‖ = max ‖offset p q.2‖ ((q.1 : ℝ) * η) := fun q hq => by
    have h := hoff q.2 hq
    rw [hF, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_left one_pos),
      max_mul_of_nonneg _ _ h.le, one_mul, div_mul_cancel₀ _ h.ne']
  have hrη : ∀ r : I, (r : ℝ) * η ≤ η := fun r => mul_le_of_le_one_left hη0.le r.2.2
  -- away from the inner disc the formula is the identity
  have hout : ∀ q : I × puncture p, (q.2 : S) ∈ (chartAt ℂ p).source → η ≤ ‖offset p q.2‖ →
      F q = offset p q.2 := fun q hq h => by
    have h1 : (q.1 : ℝ) * η / ‖offset p q.2‖ ≤ 1 :=
      (div_le_one (hoff _ hq)).2 ((hrη q.1).trans h)
    rw [hF]
    simp only [max_eq_left h1, one_smul]
  have hfeq : ∀ q : I × puncture p, (q.2 : S) ∈ (chartAt ℂ p).source → f q = point p (F q) :=
    fun q hq => by
      simp only [hf]
      split_ifs with h
      · rfl
      · rw [hout q hq (not_lt.1 fun hlt => h ⟨hq, hlt⟩), point_offset hq]
  have hfne : ∀ q, f q ≠ p := fun q => by
    simp only [hf]
    split_ifs with h
    · have hle : ‖F q‖ ≤ radius p := (hFnorm q h.1).trans_le
        (max_le (h.2.le.trans hη) ((hrη q.1).trans hη))
      intro he
      have h0 := (point_spec hle).2
      rw [he, offset, sub_self] at h0
      have := (hFnorm q h.1)
      rw [← h0, norm_zero] at this
      exact absurd (this ▸ le_max_left _ _) (hoff q.2 h.1).not_ge
    · exact q.2.2
  have hval : Continuous fun q : I × puncture p => (q.2 : S) :=
    continuous_subtype_val.comp continuous_snd
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : (q.2 : S) ∈ (chartAt ℂ p).source
    · have hsrc := hval.continuousAt.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hq)
      have hchart : ContinuousAt (fun q : I × puncture p => offset p q.2) q :=
        ((ContinuousAt.comp (f := fun q : I × puncture p => (q.2 : S))
          ((chartAt ℂ p).continuousAt hq)
          hval.continuousAt).sub continuousAt_const :)
      have hFc : ContinuousAt F q := (continuousAt_const.max
        (((continuous_subtype_val.comp continuous_fst).continuousAt.mul continuousAt_const).div
          hchart.norm (hoff q.2 hq).ne')).smul hchart
      refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem hsrc fun x hx => (hfeq x hx).symm)
      refine ((chartAt ℂ p).continuousAt_symm ?_).comp (continuousAt_const.add hFc)
      by_cases hn : ‖offset p q.2‖ < η
      · exact add_mem_target ((hFnorm q hq).trans_le
          (max_le (hn.le.trans hη) ((hrη q.1).trans hη)))
      · rw [hout q hq (not_lt.1 hn), offset, add_sub_cancel]
        exact (chartAt ℂ p).map_source hq
    · refine hval.continuousAt.congr ?_
      filter_upwards [hval.continuousAt.preimage_mem_nhds ((isOpen_far hη).mem_nhds
        ((mem_far_iff hη).2 fun h => absurd h hq))] with x hx
      exact (if_neg (notMem_near_of_mem_far hη hx)).symm
  refine ⟨⟨fun q => ⟨f q, hfne q⟩, hfc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => ?_,
    fun r => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · show f (0, y) = y
    simp only [hf]
    split_ifs with h
    · rw [show F (0, y) = offset p y by simp [hF], point_offset h.1]
    · rfl
  · show f (1, y) ∈ far p ρ
    simp only [hf]
    split_ifs with h
    · have hn : ‖F (1, y)‖ = max ‖offset p y‖ η := by simpa using hFnorm (1, y) h.1
      rw [max_eq_right h.2.le] at hn
      exact (mem_far_iff hρ.le).2 fun _ => by rwa [(point_spec (hn.trans_le hη)).2, hn]
    · exact (mem_far_iff hρ.le).2 fun hy => hηρ.trans_le (not_lt.1 fun hlt => h ⟨hy, hlt⟩)
  · exact if_neg fun h => (hηa h.1).not_gt h.2
  · exact if_neg fun h => (hηb h.1).not_gt h.2

/-- The far part of the punctured surface is path connected: two of its points are joined in
it. -/
theorem joinedIn_far [ConnectedSpace S] (hρ0 : 0 < ρ) (hρ : ρ < radius p) {a b : puncture p}
    (ha : (a : S) ∈ far p ρ) (hb : (b : S) ∈ far p ρ) :
    JoinedIn {y : puncture p | (y : S) ∈ far p ρ} a b := by
  obtain ⟨R, -, hR1, hR⟩ := exists_push hρ0 hρ ha hb
  have := pathConnectedSpace_puncture p
  obtain ⟨g⟩ := PathConnectedSpace.joined a b
  exact ⟨{ toFun := fun t => R (1, g t)
           continuous_toFun := R.continuous.comp (by fun_prop)
           source' := by simp [(hR 1).1]
           target' := by simp [(hR 1).2] }, fun t => hR1 _⟩

/-- The punctured disc about `p` is path connected: two of its points are joined in it. -/
theorem joinedIn_near (hρ : ρ ≤ radius p) {a b : puncture p}
    (ha : (a : S) ∈ near p ρ) (hb : (b : S) ∈ near p ρ) :
    JoinedIn {y : puncture p | (y : S) ∈ near p ρ} a b := by
  set wa := offset p (a : S) with hwa
  set wb := offset p (b : S) with hwb
  have hpa : 0 < ‖wa‖ := norm_pos_iff.2 fun h => a.2 ((offset_eq_zero_iff ha.1).1 h)
  have hpb : 0 < ‖wb‖ := norm_pos_iff.2 fun h => b.2 ((offset_eq_zero_iff hb.1).1 h)
  set w : I → ℂ := fun t => (((1 - (t : ℝ)) * ‖wa‖ + t * ‖wb‖ : ℝ) : ℂ) *
    Complex.exp ((((1 - (t : ℝ)) * wa.arg + t * wb.arg : ℝ) : ℂ) * Complex.I) with hw
  have hwn : ∀ t, 0 < ‖w t‖ ∧ ‖w t‖ < ρ := fun t => by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 < (1 - (t : ℝ)) * ‖wa‖ + t * ‖wb‖ := by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · rw [← h]; simpa using hpa
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hpa.le) (mul_pos h hpb)
    refine ⟨abs_pos.2 h1.ne', (abs_of_pos h1).trans_lt ?_⟩
    rcases le_total ‖wa‖ ‖wb‖ with h | h
    · nlinarith [ha.2, hb.2, t.2.1, t.2.2]
    · nlinarith [ha.2, hb.2, t.2.1, t.2.2]
  have hne : ∀ t, point p (w t) ≠ p := fun t he => by
    have h0 := (point_spec ((hwn t).2.le.trans hρ)).2
    rw [he, offset, sub_self] at h0
    have := (hwn t).1
    rw [← h0, norm_zero] at this
    exact lt_irrefl _ this
  have hwc : Continuous w := by fun_prop
  have hc : Continuous fun t => point p (w t) :=
    (chartAt ℂ p).continuousOn_symm.comp_continuous (continuous_const.add hwc)
      fun t => add_mem_target ((hwn t).2.le.trans hρ)
  refine ⟨{ toFun := fun t => ⟨point p (w t), hne t⟩
            continuous_toFun := hc.subtype_mk _
            source' := Subtype.ext ?_
            target' := Subtype.ext ?_ }, fun t => ?_⟩
  · show point p (w 0) = a
    rw [show w 0 = wa by simp [hw, Complex.norm_mul_exp_arg_mul_I], hwa, point_offset ha.1]
  · show point p (w 1) = b
    rw [show w 1 = wb by simp [hw, Complex.norm_mul_exp_arg_mul_I], hwb, point_offset hb.1]
  · obtain ⟨h1, h2⟩ := point_spec ((hwn t).2.le.trans hρ)
    exact ⟨h1, by show ‖offset p (point p (w t))‖ < ρ; rw [h2]; exact (hwn t).2⟩

end Push

variable {d : ℕ}

omit [ChartedSpace ℂ S] in
/-- The symmetric product of the punctured surface is the complement of the divisor. -/
theorem isEmbedding_map_val [T2Space S] : IsEmbedding
    (SymmetricProductSpace.map (d := d) ((↑) : puncture p → S)) := by
  have hc := continuous_map_subtype (d := d) (puncture p)
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap hc ?_ ?_).isEmbedding
  · intro s t h
    refine SymmetricProductSpace.ext (Multiset.map_injective Subtype.val_injective ?_)
    simpa [points_map] using congrArg points h
  · intro U hU
    have hpre : IsOpen ((mk : (Fin d → puncture p) → _) ⁻¹' U) :=
      hU.preimage (mk (S := puncture p)).continuous
    have hincl : IsOpenEmbedding fun (P : Fin d → puncture p) k => (P k : S) :=
      IsOpenEmbedding.piMap fun _ => (puncture p).isOpen.isOpenEmbedding_subtypeVal
    have : SymmetricProductSpace.map ((↑) : puncture p → S) '' U =
        mk '' ((fun (P : Fin d → puncture p) k => (P k : S)) '' (mk ⁻¹' U)) := by
      conv_lhs => rw [← image_preimage_eq U (mk_surjective (S := puncture p))]
      rw [← image_comp, ← image_comp]
      exact image_congr fun P _ => map_mk _ P
    rw [this]
    exact isOpenMap_mk _ (hincl.isOpenMap _ hpre)

variable [RiemannSurface S] [ConnectedSpace S] [NeZero d]

/-- The tuples with the first entry in the small punctured disc and the others far. -/
def goodTuples (p : S) (ρ : ℝ) (d : ℕ) [NeZero d] : Set (Fin d → puncture p) :=
  {P | (P 0 : S) ∈ near p ρ ∧ ∀ k, k ≠ 0 → (P k : S) ∈ far p ρ}

/-- Good tuples are joined by good tuples. -/
theorem joinedIn_goodTuples (hρ0 : 0 < ρ) (hρ : ρ < radius p) {P Q : Fin d → puncture p}
    (hP : P ∈ goodTuples p ρ d) (hQ : Q ∈ goodTuples p ρ d) :
    JoinedIn (goodTuples p ρ d) P Q := by
  have h : ∀ k, JoinedIn {y : puncture p | (k = 0 → (y : S) ∈ near p ρ) ∧
      (k ≠ 0 → (y : S) ∈ far p ρ)} (P k) (Q k) := fun k => by
    by_cases hk : k = 0
    · exact (joinedIn_near hρ.le (hk ▸ hP.1) (hk ▸ hQ.1)).mono fun y hy =>
        ⟨fun _ => hy, fun h => absurd hk h⟩
    · exact (joinedIn_far hρ0 hρ (hP.2 k hk) (hQ.2 k hk)).mono fun y hy =>
        ⟨fun h => absurd h hk, fun _ => hy⟩
  choose γ hγ using h
  exact ⟨Path.pi γ, fun t => ⟨(hγ 0 t).1 rfl, fun k hk => (hγ k t).2 hk⟩⟩

/-- A loop of the punctured symmetric product at a good tuple is homotopic to the image of a
path of good tuples. -/
theorem exists_homotopic_goodLoop (hd : 2 ≤ d) (hρ0 : 0 < ρ) (hρ : ρ < radius p)
    {P : Fin d → puncture p} (hP : P ∈ goodTuples p ρ d)
    (γ : Path (mk P) (mk P)) :
    ∃ L : Path P P, (∀ t, L t ∈ goodTuples p ρ d) ∧
      γ.Homotopic (L.map (mk (S := puncture p)).continuous) := by
  classical
  set one : Fin d := ⟨1, hd⟩ with hone
  have hone0 : one ≠ 0 := fun h => by simpa [hone] using congrArg Fin.val h
  set o := P one with ho
  have := pathConnectedSpace_puncture p
  have : Nonempty (puncture p) := this.nonempty
  let M : C(Fin d → puncture p, SymmetricProductSpace (puncture p) d) := mk
  -- the tuple of paths from the entries to the second one
  let R : ∀ k, Path.Homotopic.Quotient (P k) o := fun k =>
    if h : k = one then (Path.Homotopic.Quotient.refl o).cast (congrArg P h) rfl
    else .mk (PathConnectedSpace.somePath (P k) o)
  have hR1 : R one = Path.Homotopic.Quotient.refl o := by
    simp only [R, dif_pos rfl]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  set A := (Path.Homotopic.pi R).map M
  set A' := (Path.Homotopic.pi fun k => (R k).symm).map M
  have hmap : ∀ {a b c : Fin d → puncture p} (u : Path.Homotopic.Quotient a b)
      (v : Path.Homotopic.Quotient b c), (u.trans v).map M = (u.map M).trans (v.map M) := by
    intro a b c u v
    induction u using Path.Homotopic.Quotient.ind with | mk u =>
    induction v using Path.Homotopic.Quotient.ind with | mk v =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
    rfl
  have hAA' : A.trans A' = Path.Homotopic.Quotient.refl (M P) := by
    rw [← hmap, Path.Homotopic.comp_pi_eq_pi_comp]
    simp only [Path.Homotopic.Quotient.trans_symm]
    rw [show (Path.Homotopic.pi fun k => Path.Homotopic.Quotient.refl (P k)) =
      Path.Homotopic.Quotient.refl P from Path.Homotopic.pi_lift fun k => Path.refl (P k)]
    rfl
  obtain ⟨g, hg⟩ := LoopLift.surjective_entryHom (d := d) o
    (FundamentalGroup.fromPath ((A'.trans (.mk γ)).trans A))
  rw [← LoopLift.tupleHom_mulSingle o one] at hg
  set s : ∀ _ : Fin d, Path.Homotopic.Quotient o o :=
    fun k => FundamentalGroup.toPath ((Pi.mulSingle one g : Fin d → FundamentalGroup _ o) k)
    with hs
  replace hg : (Path.Homotopic.pi s).map M = (A'.trans (.mk γ)).trans A := hg
  have hγ : Path.Homotopic.Quotient.mk γ =
      (Path.Homotopic.pi fun k => ((R k).trans (s k)).trans (R k).symm).map M := by
    rw [← Path.Homotopic.comp_pi_eq_pi_comp, ← Path.Homotopic.comp_pi_eq_pi_comp, hmap, hmap, hg]
    show _ = (A.trans ((A'.trans (.mk γ)).trans A)).trans A'
    rw [Path.Homotopic.Quotient.trans_assoc A, Path.Homotopic.Quotient.trans_assoc _ A A', hAA',
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc, hAA',
      Path.Homotopic.Quotient.refl_trans]
  -- push the loop of the second entry out of the disc
  obtain ⟨g', rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hfar : ((o : puncture p) : S) ∈ far p ρ := hP.2 one hone0
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := exists_push hρ0 hρ hfar hfar
  let h : Path o o :=
    { toFun := fun t => Q (1, g' t)
      continuous_toFun := Q.continuous.comp (by fun_prop)
      source' := by simp [(hQ 1).1]
      target' := by simp [(hQ 1).1] }
  have hgh : g'.Homotopic h := ⟨
    { toFun := fun x => Q (x.1, g' x.2)
      continuous_toFun := Q.continuous.comp (by fun_prop)
      map_zero_left := fun t => hQ0 (g' t)
      map_one_left := fun t => rfl
      prop' := fun r t ht => by
        rcases ht with rfl | rfl <;> simp [(hQ r).1] }⟩
  let L : ∀ k, Path (P k) (P k) := fun k =>
    if hk : k = one then h.cast (congrArg P hk) (congrArg P hk) else Path.refl (P k)
  refine ⟨Path.pi L, fun t => ⟨?_, fun k hk => ?_⟩, Path.Homotopic.Quotient.eq.1 ?_⟩
  · simpa [L, Ne.symm hone0] using hP.1
  · by_cases hk1 : k = one
    · subst hk1
      simp only [L, Path.pi_coe, dif_pos rfl, Path.cast_rfl_rfl]
      exact hQ1 (g' t)
    · simpa [L, hk1] using hP.2 k hk
  rw [hγ, Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.pi_lift L]
  refine congrArg (fun q => Path.Homotopic.Quotient.map q M)
    (congrArg Path.Homotopic.pi (funext fun k => ?_))
  by_cases hk : k = one
  · subst hk
    rw [hR1, show s one = Path.Homotopic.Quotient.mk g' by simp [hs]]
    simp only [L, dif_pos rfl, Path.cast_rfl_rfl]
    rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
      ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    exact Path.Homotopic.Quotient.eq.2 hgh
  · rw [show s k = Path.Homotopic.Quotient.refl o by
        simp [hs, Pi.mulSingle_eq_of_ne hk]; rfl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
    simp only [L, dif_neg hk, Path.Homotopic.Quotient.mk_refl]

/-- **Paths off the divisor are homotopic into the tube.** -/
theorem exists_homotopy_into_tube (hd : 2 ≤ d) (hρ0 : 0 < ρ) (hρ : ρ < radius p)
    {x y : SymmetricProductSpace S d} (γ : Path x y) (hx : x ∈ tube p ρ) (hy : y ∈ tube p ρ)
    (hγ : ∀ t, p ∉ points (γ t)) :
    ∃ G : C(I × I, SymmetricProductSpace S d), (∀ t, G (0, t) = γ t) ∧
      (∀ r, G (r, 0) = x ∧ G (r, 1) = y) ∧ (∀ q, p ∉ points (G q)) ∧
      ∀ t, G (1, t) ∈ tube p ρ := by
  let ι : C(SymmetricProductSpace (puncture p) d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map Subtype.val, continuous_map_subtype _⟩
  have hι : ∀ P : Fin d → puncture p, ι (mk P) = mk fun k => (P k : S) := fun P => map_mk _ P
  have hιp : ∀ s, p ∉ points (ι s) := fun s h => by
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
    exact a.2 ha
  have hlift : ∀ s : SymmetricProductSpace S d, p ∉ points s → ∃ s', ι s' = s := fun s hs => by
    obtain ⟨P, rfl⟩ := mk_surjective s
    exact ⟨mk fun k => ⟨P k, fun h => hs (mem_points_mk.2 ⟨k, h⟩)⟩, hι _⟩
  have hgood : ∀ s, ι s ∈ tube p ρ → ∃ P ∈ goodTuples p ρ d, mk P = s := fun s hs => by
    obtain ⟨P, rfl⟩ := mk_surjective s
    rw [hι] at hs
    obtain ⟨i, hi, hk⟩ := mk_mem_tube.1 hs
    refine ⟨P ∘ Equiv.swap 0 i, ⟨by simpa using hi, fun k hk0 => hk _ fun h => hk0 ?_⟩,
      ((mk_eq_mk_iff P _).2 ⟨_, rfl⟩).symm⟩
    simpa using congrArg (Equiv.swap 0 i) h
  have htube : ∀ P ∈ goodTuples p ρ d, ι (mk P) ∈ tube p ρ := fun P hP => by
    rw [hι]
    exact mk_mem_tube.2 ⟨0, hP.1, hP.2⟩
  choose f hf using fun t => hlift (γ t) (hγ t)
  have hfc : Continuous f := (isEmbedding_map_val (p := p) (d := d)).isInducing.continuous_iff.2
    (γ.continuous.congr fun t => (hf t).symm)
  obtain ⟨P, hP, hP0⟩ := hgood (f 0) (by rw [hf, γ.source]; exact hx)
  obtain ⟨Q, hQ, hQ1⟩ := hgood (f 1) (by rw [hf, γ.target]; exact hy)
  obtain ⟨K, hK⟩ := joinedIn_goodTuples hρ0 hρ hP hQ
  let γ' : Path (mk P) (mk Q) :=
    { toFun := f, continuous_toFun := hfc, source' := hP0.symm, target' := hQ1.symm }
  let κ := K.map (mk (S := puncture p)).continuous
  obtain ⟨L, hL, hhom⟩ := exists_homotopic_goodLoop hd hρ0 hρ hP (γ'.trans κ.symm)
  have hfinal : γ'.Homotopic ((L.map (mk (S := puncture p)).continuous).trans κ) := by
    apply Path.Homotopic.Quotient.eq.1
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.2 hhom,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain ⟨H⟩ := hfinal
  refine ⟨ι.comp H.toContinuousMap, fun t => ?_, fun r => ⟨?_, ?_⟩, fun q => hιp _, fun t => ?_⟩
  · show ι (H (0, t)) = γ t
    rw [H.apply_zero]
    exact hf t
  · show ι (H (r, 0)) = x
    rw [H.source, hP0, hf, γ.source]
  · show ι (H (r, 1)) = y
    rw [H.target, hQ1, hf, γ.target]
  · show ι (H (1, t)) ∈ tube p ρ
    rw [H.apply_one, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs with h
    · exact htube _ (hL _)
    · exact htube _ (hK _)

end FloerAnalysis.DivisorAvoid
