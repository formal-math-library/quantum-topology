/-
Every picture of a planar arc diagram shows a record.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.FlowPotential
import Canon.Lemmas.BarNatan.ArcDrawing.LoopPotential
import Canon.Lemmas.BarNatan.ArcDrawing.StrandComponents
import Canon.Lemmas.BarNatan.RegionCriterion

/-!
# The record of a picture

Every picture of a planar arc diagram is described by a record.  Its regions are the values of
finitely many locally constant functions on the field, one for each function that is constant along
the faces of the wiring diagram, and one for each closed strand.  Since every cycle with values in
`ZMod 2` and every function on the closed strands comes from these functions, the count of regions
holds.

## Main results

* `RefinedNotions.ArcPicture.exists_shows`: the record.
-/

open Set Metric BarNatan ArcDiagram Underlying
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- A point of the unit circle is not reached before a whole turn. -/
theorem exp_mul_I_ne {m : ℂ} {t : ℝ} (h1 : m.arg - 2 * Real.pi < t) (h2 : t < m.arg) :
    Complex.exp (t * Complex.I) ≠ m := by
  intro h
  have h3 := congrArg Complex.arg h
  rw [Complex.arg_exp_mul_I, toIocMod_eq_iff] at h3
  obtain ⟨-, n, rfl⟩ := h3
  rw [zsmul_eq_mul] at h1 h2
  have hpi := Real.pi_pos
  have h4 : (-1 : ℝ) < n := by nlinarith
  have h5 : (n : ℝ) < 0 := by nlinarith
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n < 0 := by exact_mod_cast h5
  omega

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The piece of the unit circle after its last marked point. -/
theorem exists_baseArc : ∃ A ⊆ P.field, IsPreconnected A ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, -Complex.exp (ε * Complex.I) ∈ A) ∧
      ∀ q : Fin k, (q : ℕ) + 1 = k → ∀ᶠ ε : ℝ in 𝓝[>] 0, P.nextTo ε (Sum.inl q) ∈ A := by
  have hpi := Real.pi_pos
  have hmem {a : ℝ} (ha : ∀ l, (p l).arg ≤ a ∧ a < (p l).arg + 2 * Real.pi) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l, (p l).arg < a + ε ∧ a + ε < (p l).arg + 2 * Real.pi := by
    refine Filter.eventually_all.2 fun l => ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (ha l).2)] with ε hε
    exact ⟨by linarith [(ha l).1, hε.1], by linarith [hε.2]⟩
  refine ⟨(fun t : ℝ => Complex.exp (t * Complex.I)) ''
    {t | ∀ l, (p l).arg < t ∧ t < (p l).arg + 2 * Real.pi}, ?_, ?_, ?_, fun q hq => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    refine ⟨mem_closedBall_zero_iff.2 h1.le, ?_⟩
    rintro (h2 | h2)
    · obtain ⟨l, hl⟩ := P.strands_inter_sphere.subset ⟨h2, mem_sphere_zero_iff_norm.2 h1⟩
      refine exp_mul_I_ne (t := t - 2 * Real.pi) (by linarith [(ht l).1]) (by linarith [(ht l).2])
        (Eq.trans ?_ hl.symm)
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    · obtain ⟨i, w, hw, hwe⟩ := mem_iUnion.1 h2
      exact (P.norm_hole_lt_one i (by linarith [mem_ball_zero_iff.1 hw])).ne
        ((congrArg norm hwe).trans h1)
  · have hA : IsPreconnected
        {t : ℝ | ∀ l, (p l).arg < t ∧ t < (p l).arg + 2 * Real.pi} :=
      OrdConnected.isPreconnected ⟨fun s hs t ht u hu l =>
        ⟨(hs l).1.trans_le hu.1, hu.2.trans_lt (ht l).2⟩⟩
    exact hA.image _ (by fun_prop)
  · filter_upwards [hmem fun l => ⟨Complex.arg_le_pi (p l),
      by linarith [Complex.neg_pi_lt_arg (p l)]⟩] with ε hε
    refine ⟨Real.pi + ε, hε, ?_⟩
    simp [add_mul, Complex.exp_add]
  · have h1 (l : Fin k) : (p l).arg ≤ (p q).arg :=
      P.strictMono_arg.monotone (Fin.le_def.2 (by have := l.2; omega))
    filter_upwards [hmem fun l => ⟨h1 l, by
      linarith [Complex.neg_pi_lt_arg (p l), Complex.arg_le_pi (p q)]⟩] with ε hε
    refine ⟨(p q).arg + ε, hε, ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (p q)
    rw [P.norm_mark, Complex.ofReal_one, one_mul] at h2
    simp [add_mul, Complex.exp_add, h2, nextTo]

/-- The piece of the circle around a hole before its first marked point. -/
theorem exists_holeBaseArc (i : Fin d) : ∃ A ⊆ P.field, IsPreconnected A ∧ P.hole i (-2) ∈ A ∧
    ∀ q : Fin (ks i), (q : ℕ) = 0 → ∀ᶠ ε : ℝ in 𝓝[>] 0, P.nextTo ε (Sum.inr ⟨i, q⟩) ∈ A := by
  have hpi := Real.pi_pos
  set a : Fin (ks i) → ℝ := fun l => (markedPoint (ks i) l).arg with ha
  have ha' (l) : -Real.pi < a l ∧ a l < Real.pi := by
    refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
    have h1 : (0 : ℝ) < ks i := Nat.cast_pos.2 l.pos
    have h2 : ((l : ℕ) : ℝ) + 1 ≤ ks i := by exact_mod_cast l.2
    have h3 : (2 * l + 1 : ℝ) / ks i < 2 := (div_lt_iff₀ h1).2 (by linarith)
    simp only [ha, arg_markedPoint]
    nlinarith
  refine ⟨(fun t : ℝ => P.hole i (2 * Complex.exp (t * Complex.I))) ''
    {t | ∀ l, a l - 2 * Real.pi < t ∧ t < a l}, ?_, ?_, ⟨-Real.pi, fun l => ?_, ?_⟩, fun q hq => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : ‖2 * Complex.exp (t * Complex.I)‖ = 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_ofNat]
    refine (P.mem_field_iff_of_coord (i := i) (by rw [coord_hole, h1]; norm_num)).2
      ⟨by rw [coord_hole, h1], fun h2 => ?_⟩
    rw [P.hole_mem_strands_iff i (by linarith), mem_spokes_iff h1.ge, shrink_of_ge h1.ge, h1] at h2
    obtain ⟨l, hl⟩ := h2
    exact exp_mul_I_ne (ht l).1 (ht l).2 (by simpa using hl.symm)
  · have hA : IsPreconnected {t : ℝ | ∀ l, a l - 2 * Real.pi < t ∧ t < a l} :=
      OrdConnected.isPreconnected ⟨fun s hs t ht u hu l =>
        ⟨(hs l).1.trans_le hu.1, hu.2.trans_lt (ht l).2⟩⟩
    exact hA.image _ (by unfold hole; fun_prop)
  · constructor <;> linarith [ha' l]
  · simp
  · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l, a l - 2 * Real.pi < a q - ε ∧ a q - ε < a l := by
      refine Filter.eventually_all.2 fun l => ?_
      have h2 : a q ≤ a l := (strictMono_arg_markedPoint (ks i)).monotone (Fin.le_def.2 (by omega))
      filter_upwards [Ioo_mem_nhdsGT (show 0 < a q - a l + 2 * Real.pi by
        linarith [(ha' q).1, (ha' l).2])] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    filter_upwards [h1] with ε hε
    refine ⟨a q - ε, hε, ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (markedPoint (ks i) q)
    rw [norm_markedPoint, Complex.ofReal_one, one_mul] at h2
    simp only [ha, nextTo, Sum.elim_inr, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h2, neg_mul,
      Complex.exp_neg, div_eq_mul_inv, mul_assoc]

/-- Near each point of the strands a locally constant function takes the values at two points. -/
theorem exists_valuesAt_eq {z : ℂ} (hz : z ∈ P.strands) : ∃ a ∈ P.field, ∃ b ∈ P.field,
    ∀ {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] {f : ℂ → Y}, ContinuousOn f P.field →
      valuesAt P.field f z = {f a, f b} := by
  obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides hz
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hV.nonempty hz
  exact ⟨a, hV.subset_left ha, b, hV.subset_right hb,
    fun hf => (hV.eventually_valuesAt hf ha hb).self_of_nhds hz⟩

/-- **Every picture shows a record.** -/
theorem exists_shows : ∃ D : PlanarArcCode (Fin d) ks k, P.Shows D := by
  classical
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  obtain ⟨G, hG⟩ := P.exists_isPictureOf
  have hpair {Y : Type} {e : ArcEnd (Fin d) ks k → Y} (he : ∀ x, e (rotPerm _ _ _ (G.pair x)) = e x)
      (x) : e (rotPerm _ _ _ x) = e (G.pair x) := by
    simpa only [G.pair_pair] using he (G.pair x)
  have hd : G.IsDrawable := isDrawable_of_forall_exists_potential fun z hz _ hi => by
    obtain ⟨f, e, -, -, h1, h2, -⟩ := P.exists_flowPotential hG z hz hi
    refine ⟨fun x => e x, fun x => congrArg _ (h2 x), fun x => ?_⟩
    rw [← h1, hpair h2]
    push_cast
    rfl
  -- the closed strands
  set L : Fin G.loops → Set ℂ := fun l => hG.nonempty_equiv.some l with hL
  have hLm (l) := (hG.nonempty_equiv.some l).2
  have hLi : L.Injective := Subtype.val_injective.comp hG.nonempty_equiv.some.injective
  have hLr : range L = {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K} := by
    rw [hL, ← Function.comp_def, hG.nonempty_equiv.some.surjective.range_comp, Subtype.range_coe]
    rfl
  have hLs (l) : L l ⊆ P.strands := FurtherNotions.subset_of_mem_pieces (hLm l).1
  choose φ hφ hφ1 hφ2 using fun l => P.exists_loopPotential (hLm l).1 (hLm l).2
  -- the functions that are constant along the faces
  have hT (g : {g : ArcEnd (Fin d) ks k → ZMod 2 // ∀ x, g (rotPerm _ _ _ (G.pair x)) = g x}) :
      ∃ (f : ℂ → ZMod 2) (e : ArcEnd (Fin d) ks k → ZMod 2), ContinuousOn f P.field ∧
        (∀ x, ∀ᶠ ε : ℝ in 𝓝[>] 0, f (P.nextTo ε x) = e x) ∧
        (∀ x, e (rotPerm _ _ _ (G.pair x)) = e x) ∧
        (∀ x, e x + e (G.pair x) = g.1 x + g.1 (G.pair x)) ∧
        ∀ l, ∀ w ∈ L l, ∃ c, valuesAt P.field f w = {c} := by
    obtain ⟨f, e, hf, hfe, he, he', hfL⟩ := P.exists_flowPotential hG
      (fun x => (g.1 x).val - (g.1 (G.pair x)).val) (fun x => by rw [G.pair_pair, neg_sub])
      fun i => by
        rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (finRotate (ks i))]
        exact Finset.sum_congr rfl fun j _ =>
          congrArg (fun c : ZMod 2 => (c.val : ℤ)) (hpair g.2 (Sum.inr ⟨i, j⟩))
    have hc : ContinuousOn (fun w => (f w : ZMod 2)) P.field :=
      (continuous_of_discreteTopology (f := fun n : ℤ => (n : ZMod 2))).comp_continuousOn hf
    refine ⟨fun w => (f w : ZMod 2), fun x => (e x : ZMod 2), hc,
      fun x => (hfe x).mono fun ε h => congrArg _ h, fun x => congrArg _ (he' x), fun x => ?_,
      fun l w hw => ?_⟩
    · have h1 := congrArg (Int.cast : ℤ → ZMod 2) (he x)
      rw [hpair he'] at h1
      push_cast at h1
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
      rw [← CharTwo.sub_eq_add, h1, CharTwo.sub_eq_add]
    · obtain ⟨a, -, b, -, hab⟩ := P.exists_valuesAt_eq (hLs l hw)
      obtain ⟨c, h1⟩ := hfL w (hLs l hw) fun x hx => by
        obtain ⟨u, hu, h2⟩ := (hLm l).1
        have h3 : connectedComponentIn P.strands w = L l :=
          (connectedComponentIn_eq (h2 ▸ hw)).symm.trans h2
        exact (hLm l).2 x (h3.subset hx)
      rw [hab hf] at h1
      have h2 : f a = c := h1.subset (Or.inl rfl)
      have h3 : f b = c := h1.subset (Or.inr rfl)
      exact ⟨_, by rw [hab hc, h2, h3, pair_eq_singleton]⟩
  choose f e hf hfe he heg hfL using hT
  -- the number of a region tells the values of all functions
  set Φ := fun w => (fun g => f g w, fun l => φ l w) with hΦ
  have hΦc : ContinuousOn Φ P.field :=
    (continuousOn_pi.2 fun g => hf g).prodMk (continuousOn_pi.2 fun l => hφ l)
  obtain ⟨A, hA, hAc, hA0, hA1⟩ := P.exists_baseArc
  obtain ⟨w₀, hw₀⟩ : A.Nonempty := hA0.exists.imp' _ fun _ => id
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin (Φ '' P.field)
  have : Nonempty (Fin n) := ⟨E ⟨_, mem_image_of_mem Φ (hA hw₀)⟩⟩
  set ψ : Fin n → _ := fun r => (E.symm r).1 with hψ
  have hψi : ψ.Injective := Subtype.val_injective.comp E.symm.injective
  set F : ℂ → Fin n := fun w => Function.invFun ψ (Φ w) with hF
  have hψF {w : ℂ} (hw : w ∈ P.field) : ψ (F w) = Φ w :=
    Function.invFun_eq ⟨E ⟨_, mem_image_of_mem Φ hw⟩, by rw [hψ]; simp⟩
  have hFc : ContinuousOn F P.field :=
    (continuous_of_discreteTopology (f := Function.invFun ψ)).comp_continuousOn hΦc
  -- the regions at the marked points
  obtain ⟨region, hx, hv⟩ := exists_corner hFc
  choose c hc hcv using fun l => exists_corner (hφ l)
  have hnext (x) : ∀ᶠ ε : ℝ in 𝓝[>] 0, P.nextTo ε x ∈ P.field := by
    obtain ⟨V₁, V₂, hV, hε⟩ := P.exists_areSides_point x
    exact hε.mono fun ε h => hV.subset_left h.1
  have hψr (x) : ψ (region x) = (fun g => e g x, fun l => c l x) := by
    obtain ⟨ε, h1, h2, h3, h4⟩ := ((hnext x).and ((hx x).and ((Filter.eventually_all.2
      fun g => hfe g x).and (Filter.eventually_all.2 fun l => hc l x)))).exists
    rw [← h2, hψF h1]
    exact Prod.ext (funext h3) (funext h4)
  have hcp (l x) : c l (rotPerm _ _ _ (G.pair x)) = c l x ∧ c l (G.pair x) = c l x := by
    have key (x) : ∃ v, valuesAt P.field (φ l) (P.point x) = {v} ∧ c l x = v ∧
        c l (rotPerm _ _ _ x) = v := by
      obtain ⟨v, hv⟩ := hφ2 l (P.point x) ⟨point_mem x, (hLm l).2 x⟩
      have h1 := (hcv l x).symm.trans hv
      exact ⟨v, hv, h1.subset (Or.inl rfl), h1.subset (Or.inr rfl)⟩
    obtain ⟨v, h1, h2, -⟩ := key x
    obtain ⟨v', h3, h4, h5⟩ := key (G.pair x)
    have h6 := valuesAt_eq (hφ l) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset P.strands (P.point x))
      ((hG.mem_iff x (G.pair x)).2 (Or.inr rfl)) (mem_connectedComponentIn (point_mem x))
    rw [h1, h3, singleton_eq_singleton_iff] at h6
    exact ⟨(h5.trans h6).trans h2.symm, (h4.trans h6).trans h2.symm⟩
  have hface (x) : region (rotPerm _ _ _ (G.pair x)) = region x := hψi (by
    rw [hψr, hψr]
    exact Prod.ext (funext fun g => he g x) (funext fun l => (hcp l x).1))
  -- the regions at the base points
  choose B hB hBc hB0 hB1 using P.exists_holeBaseArc
  -- the sides of the closed strands
  have hw (l) : ∃ w, w ∈ L l := by
    obtain ⟨u, hu, h⟩ := (hLm l).1
    exact ⟨u, h.subset (mem_connectedComponentIn hu)⟩
  choose w hw using hw
  choose a ha b hb hab using fun l => P.exists_valuesAt_eq (hLs l (hw l))
  have hreg : G.IsRegions n region (fun i => i.elim (F w₀) fun i => F (P.hole i (-2)))
      fun l => s(F (a l), F (b l)) := by
    refine isRegions_of_forall_exists_regionCoboundary_eq hface ⟨fun q hq => ?_, fun i q hq => ?_⟩
      (fun f' h1 h2 r r' => ?_) fun z hz m => ?_
    · obtain ⟨ε, h1, h2⟩ := ((hx (Sum.inl q)).and (hA1 q hq)).exists
      exact h1.symm.trans (hAc.constant (hFc.mono hA) h2 hw₀)
    · obtain ⟨ε, h1, h2⟩ := ((hx (Sum.inr ⟨i, q⟩)).and (hB1 i q hq)).exists
      exact h1.symm.trans ((hBc i).constant (hFc.mono (hB i)) h2 (hB0 i))
    · -- the disc without the holes is connected
      have hFs (r) : ∃ w ∈ P.field, F w = r := by
        obtain ⟨w, hw, h3⟩ := (E.symm r).2
        exact ⟨w, hw, hψi ((hψF hw).trans h3)⟩
      obtain ⟨u, hu, rfl⟩ := hFs r
      obtain ⟨u', hu', rfl⟩ := hFs r'
      have hc' : ContinuousOn (fun w => f' (F w)) P.field :=
        (continuous_of_discreteTopology (f := f')).comp_continuousOn hFc
      refine eq_of_forall_valuesAt hc' (fun v hv' => ?_) hu hu'
      have key {y : ℂ} (hy : y ∈ connectedComponentIn P.strands v) :
          valuesAt P.field (fun w => f' (F w)) v = valuesAt P.field (fun w => f' (F w)) y :=
        valuesAt_eq hc' isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
          (mem_connectedComponentIn hv') hy
      by_cases hvx : ∃ x, P.point x ∈ connectedComponentIn P.strands v
      · obtain ⟨x, hxv⟩ := hvx
        obtain ⟨a', -, b', -, h3⟩ := P.exists_valuesAt_eq (point_mem (P := P) x)
        have h4 := (h3 hFc).symm.trans (hv x)
        have h5 {y : ℂ} (hy : F y ∈ ({F a', F b'} : Set (Fin n))) : f' (F y) = f' (region x) := by
          rcases h4.subset hy with h | h
          · rw [h]
          · rw [h, hpair hface, h1]
        exact ⟨f' (region x), by
          rw [key hxv, h3 hc', h5 (Or.inl rfl), h5 (Or.inr rfl), pair_eq_singleton]⟩
      · obtain ⟨l, hl⟩ := hLr.symm.subset ⟨⟨v, hv', rfl⟩, not_exists.1 hvx⟩
        have h3 : f' (F (a l)) = f' (F (b l)) := h2 l
        exact ⟨_, by rw [key (hl ▸ hw l), hab l hc', h3, pair_eq_singleton]⟩
    · -- cycles bound
      obtain ⟨g, hg, hg'⟩ := CombinatorialMapB.exists_face_potential (K := ZMod 2)
        (rotPerm (Fin d) ks k) G.pairPerm G.pair_pair G.pair_ne ((isDrawable_iff_euler G).1 hd) z
        (CombinatorialMapB.apply_of_mem_oneCycles G.pair_pair G.pair_ne hz)
        (CombinatorialMapB.sum_mul_eq_zero_of_mem_oneCycles hz)
      set β : Bool → ZMod 2 := fun v => if v then 1 else 0 with hβ
      refine ⟨fun r => (ψ r).1 ⟨g, hg⟩ + ∑ l, m l * β ((ψ r).2 l), Prod.ext (funext fun x => ?_)
        (funext fun l => ?_)⟩
      · rw [regionCoboundary_fst, hψr, hψr]
        simp only [hcp]
        have h1 : z x = g x - g (G.pair x) := hg' x
        linear_combination heg ⟨g, hg⟩ x - h1 +
          (∑ l, m l * β (c l x) + g (G.pair x)) * CharTwo.two_eq_zero (R := ZMod 2)
      · rw [regionCoboundary_snd, sideSum_mk, hψF (ha l), hψF (hb l)]
        have h1 : f ⟨g, hg⟩ (a l) = f ⟨g, hg⟩ (b l) := by
          obtain ⟨v, hv⟩ := hfL ⟨g, hg⟩ l (w l) (hw l)
          rw [hab l (hf _)] at hv
          exact (hv.subset (Or.inl rfl)).trans (hv.subset (Or.inr rfl)).symm
        have h2 : ∑ l', m l' * (β (φ l' (a l)) + β (φ l' (b l))) = m l := by
          rw [Finset.sum_eq_single l (fun l' _ hl => ?_) fun h => absurd (Finset.mem_univ l) h]
          · have h3 := (hab l (hφ l)).symm.trans (hφ1 l (w l) (hw l))
            have h4 : φ l (a l) ≠ φ l (b l) := fun h4 => by
              rw [h4, pair_eq_singleton] at h3
              exact absurd (h3.ge (mem_univ (!φ l (b l)))) (by simp)
            have h5 : ∀ u v : Bool, u ≠ v → β u + β v = 1 := by decide
            rw [h5 _ _ h4, mul_one]
          · obtain ⟨v, hv⟩ := hφ2 l' (w l) ⟨hLs l (hw l), fun h =>
              hl (hLi (eq_of_mem_pieces (hLm l').1 (hLm l).1 h (hw l)))⟩
            rw [hab l (hφ l')] at hv
            rw [show φ l' (a l) = v from hv.subset (Or.inl rfl),
              show φ l' (b l) = v from hv.subset (Or.inr rfl), CharTwo.add_self_eq_zero, mul_zero]
        simp only [mul_add, Finset.sum_add_distrib] at h2
        linear_combination h1 + h2 + f ⟨g, hg⟩ (b l) * CharTwo.two_eq_zero (R := ZMod 2)
  refine ⟨PlanarArcCode.mk G n region _ _ hreg, shows_of_continuousOn hG hFc hx hLr
    (fun l => ⟨w l, hw l, ?_⟩) hLi ?_ fun i => rfl⟩
  · exact (hab l hFc).trans (Set.ext fun r => Sym2.mem_iff.symm)
  · exact hA0.mono fun ε h => hAc.constant (hFc.mono hA) h hw₀

end ArcPicture

end RefinedNotions
