import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.HeegaardLagrangian
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistHeight
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Transport
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The classes of the two sides of a separating band

In a frame whose first handles are the loops above the height `1 / 6` of a band and whose last
handles generate the classes below, a loop below the middle has no class in the first handles, a
loop above the middle none in the last, and the classes of the first handles are carried by loops
above the middle, which form a path connected set.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_classTransport_sides`: these facts, on the transport of
  the classes.
-/

open Set Topology Function unitInterval FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.BandTwist

open MoritaCore Regluing

variable {S : Type} [TopologicalSpace S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ} {n m : ℕ}
  {x : S}

/-- The first of `n + m` handles among all. -/
abbrev firstIndex (n m : ℕ) : Fin n ⊕ Fin n → Fin (n + m) ⊕ Fin (n + m) :=
  Sum.map (Fin.castAdd m) (Fin.castAdd m)

/-- The last of `n + m` handles among all. -/
abbrev lastIndex (n m : ℕ) : Fin m ⊕ Fin m → Fin (n + m) ⊕ Fin (n + m) :=
  Sum.map (Fin.natAdd n) (Fin.natAdd n)

/-- The class of a word in the last handles has no coordinate in the first. -/
theorem cl_map_lastIndex_apply_first (a : FreeGroup (Fin m ⊕ Fin m)) (i : Fin n ⊕ Fin n) :
    cl (FreeGroup.map (lastIndex n m) a) (firstIndex n m i) = 0 := by
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of a =>
    rw [FreeGroup.map.of, cl_of, Pi.single_apply, if_neg]
    rcases i with i | i <;> rcases a with a | a <;>
      simp [Fin.ext_iff] <;> omega
  | inv_of a ha => rw [map_inv, cl_inv, Pi.neg_apply, ha, neg_zero]
  | mul a c ha hc => simp [ha, hc]

/-- The class of a word in the first handles has no coordinate in the last. -/
theorem cl_map_firstIndex_apply_last (a : FreeGroup (Fin n ⊕ Fin n)) (i : Fin m ⊕ Fin m) :
    cl (FreeGroup.map (firstIndex n m) a) (lastIndex n m i) = 0 := by
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of a =>
    rw [FreeGroup.map.of, cl_of, Pi.single_apply, if_neg]
    rcases i with i | i <;> rcases a with a | a <;>
      simp [Fin.ext_iff] <;> omega
  | inv_of a ha => rw [map_inv, cl_inv, Pi.neg_apply, ha, neg_zero]
  | mul a c ha hc => simp [ha, hc]

/-- The motion of the heights below the middle to those below the core. -/
theorem lowering : let φ : ℝ → ℝ := fun t => min t (max (1 / 6) (1 / 6 + 5 / 3 * (t - 1 / 2)))
    Continuous φ ∧ (∀ t ∉ Ioo (0 : ℝ) 1, φ t = t) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      ∀ t < 1 / 2, φ t ≤ 1 / 6 := by
  intro φ
  refine ⟨by fun_prop, fun t ht => ?_, fun t ht => ⟨le_min ht.1 (le_max_of_le_left (by norm_num)),
    (min_le_left _ _).trans ht.2⟩, fun t ht => ?_⟩
  · simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · exact min_eq_left (le_max_of_le_left (by linarith))
    · exact min_eq_left (le_max_of_le_right (by linarith))
  · refine (min_le_right _ _).trans (max_le le_rfl ?_)
    linarith

/-- The motion of the heights above the core to those above the middle. -/
theorem raising : let φ : ℝ → ℝ := fun t => max t (min (3 / 4) (9 / 2 * t))
    Continuous φ ∧ (∀ t ∉ Ioo (0 : ℝ) 1, φ t = t) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (∀ t, t ≤ φ t) ∧ ∀ t, 1 / 6 ≤ t → 1 / 2 < φ t := by
  intro φ
  refine ⟨by fun_prop, fun t ht => ?_, fun t ht => ⟨le_max_of_le_left ht.1,
    max_le ht.2 ((min_le_left _ _).trans (by norm_num))⟩, fun t => le_max_left _ _,
    fun t ht => lt_max_of_lt_right (lt_min (by norm_num) (by linarith))⟩
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))

/-- **The classes of the two sides.** -/
theorem exists_classTransport_sides [PathConnectedSpace S] (hb : IsHeight b h)
    (E : FundamentalGroup S x ≃* FreeGroup (Fin (n + m) ⊕ Fin (n + m))) (hx : h x ≤ 1 / 6)
    [PathConnectedSpace {y | h y ≤ 1 / 6}] [PathConnectedSpace {y | 1 / 6 ≤ h y}]
    (q₀ : {y | 1 / 6 ≤ h y}) (P : Path (q₀ : S) x)
    (hlow : ∀ (H : Type) [CommGroup H] (χ : FundamentalGroup S x →* H),
      (∀ a, χ (E.symm (FreeGroup.map (lastIndex n m) a)) = 1) →
        ∀ y : FundamentalGroup {y | h y ≤ 1 / 6} ⟨x, hx⟩,
          χ (map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, hx⟩ y) = 1)
    (hup : ∀ a, ∃ y : FundamentalGroup {y | 1 / 6 ≤ h y} q₀,
      E.symm (FreeGroup.map (firstIndex n m) a) = fundamentalGroupMulEquivOfPath P
        (map ⟨Subtype.val, continuous_subtype_val⟩ _ y))
    (hup' : ∀ y : FundamentalGroup {y | 1 / 6 ≤ h y} q₀, ∃ a,
      fundamentalGroupMulEquivOfPath P (map ⟨Subtype.val, continuous_subtype_val⟩ _ y) =
        E.symm (FreeGroup.map (firstIndex n m) a)) :
    ∃ T : PathTransport S (Multiplicative (Vec (n + m))),
      (∀ p : Path x x,
        T.toFun p = Multiplicative.ofAdd (cl (E (fromPath (Path.Homotopic.Quotient.mk p))))) ∧
      (∀ (y : S) (p : Path y y), (∀ t, h (p t) < 1 / 2) →
        ∀ i, Multiplicative.toAdd (T.toFun p) (firstIndex n m i) = 0) ∧
      (∀ (y : S) (p : Path y y), (∀ t, 1 / 2 < h (p t)) →
        ∀ i, Multiplicative.toAdd (T.toFun p) (lastIndex n m i) = 0) ∧
      (∀ i, ∃ (y : S) (p : Path y y), (∀ t, 1 / 2 < h (p t)) ∧
        Multiplicative.toAdd (T.toFun p) = Pi.single (firstIndex n m i) 1) ∧
      IsPathConnected {y | 1 / 2 < h y} := by
  let χ₀ : FundamentalGroup S x →* Multiplicative (Vec (n + m)) :=
    (classMap (n + m)).comp E.toMonoidHom
  obtain ⟨T, hT⟩ := exists_transport_of_hom x (Abelianization.lift χ₀)
  have hTx : ∀ p : Path x x,
      T.toFun p = Multiplicative.ofAdd (cl (E (fromPath (Path.Homotopic.Quotient.mk p)))) :=
    fun p => (hT p).trans (Abelianization.lift_apply_of _ _)
  obtain ⟨hl, hlout, hlin, hlow'⟩ := lowering
  obtain ⟨hr, hrout, hrin, hrle, hrup⟩ := raising
  obtain ⟨Fl, hFl0, hFl⟩ := exists_homotopy_height hb hl hlout hlin
  obtain ⟨Fr, hFr0, hFr⟩ := exists_homotopy_height hb hr hrout hrin
  have moved : ∀ (F : C(I × S, S)), (∀ y, F (0, y) = y) → ∀ {y : S} (p : Path y y),
      T.toFun (p.map
          (F.comp ((ContinuousMap.const S (1 : I)).prodMk (ContinuousMap.id S))).continuous) =
        T.toFun p := by
    intro F hF y p
    refine ((sameLoops_comap_of_homotopic T (f := ContinuousMap.id S)
      ⟨⟨F, hF, fun _ => rfl⟩⟩ y p).symm).trans ?_
    exact T.toFun_congr _ _ fun _ => rfl
  -- loops at the point
  have based : ∀ {A : Set S} [PathConnectedSpace A] (a : A) {y : A} (p : Path y y),
      ∃ u : FundamentalGroup A a, ∀ (R : Path (a : S) x),
        T.toFun (p.map continuous_subtype_val) = Multiplicative.ofAdd (cl (E
          (fundamentalGroupMulEquivOfPath R (map ⟨Subtype.val, continuous_subtype_val⟩ a u)))) := by
    intro A _ a y p
    let r := PathConnectedSpace.somePath a y
    refine ⟨fromPath (Path.Homotopic.Quotient.mk ((r.trans p).trans r.symm)), fun R => ?_⟩
    let l : Path (a : S) (a : S) := ((r.trans p).trans r.symm).map continuous_subtype_val
    have e : fundamentalGroupMulEquivOfPath R (map ⟨Subtype.val, continuous_subtype_val⟩ a
        (fromPath (Path.Homotopic.Quotient.mk ((r.trans p).trans r.symm)))) =
        fromPath (Path.Homotopic.Quotient.mk (R.symm.trans (l.trans R))) := by
      simp only [fundamentalGroupMulEquivOfPath_apply]
      rfl
    rw [e, ← hTx]
    simp only [l, Path.map_trans, ← Path.map_symm, PathTransport.map_trans,
      PathTransport.toFun_symm]
    generalize T.toFun R = u
    generalize T.toFun (r.map continuous_subtype_val) = v
    rw [mul_comm v, mul_inv_cancel_right, mul_comm u⁻¹, mul_inv_cancel_right]
  refine ⟨T, hTx, fun y p hp i => ?_, fun y p hp i => ?_, fun i => ?_, ?_⟩
  · have hm : ∀ t, Fl (1, p t) ∈ {y | h y ≤ 1 / 6} := fun t => by
      rw [mem_ofPred_eq, hFl]
      simpa using hlow' _ (hp t)
    obtain ⟨u, hu⟩ := based (A := {y | h y ≤ 1 / 6}) ⟨x, hx⟩ (y := ⟨Fl (1, y), by simpa using hm 0⟩)
      ((p.map (Fl.continuous.comp (continuous_const.prodMk continuous_id))).subtypeMk hm)
    have h1 := hlow _ ((AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ => ℤ) (firstIndex n m i))).comp χ₀) (fun a => by
        change Multiplicative.ofAdd (cl (E (E.symm _)) (firstIndex n m i)) = 1
        rw [MulEquiv.apply_symm_apply, cl_map_lastIndex_apply_first, ofAdd_zero]) u
    have h2 := hu (Path.refl x)
    have h3 : T.toFun p = Multiplicative.ofAdd (cl (E (fundamentalGroupMulEquivOfPath (Path.refl x)
        (map ⟨Subtype.val, continuous_subtype_val⟩ _ u)))) := by
      rw [← moved Fl hFl0 p, ← h2]
      exact T.toFun_congr _ _ fun _ => rfl
    rw [h3]
    have h4 : ∀ z : FundamentalGroup S x, fundamentalGroupMulEquivOfPath (Path.refl x) z = z :=
      fun z => by
        obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective z
        simp only [fundamentalGroupMulEquivOfPath_apply, Path.refl_symm,
          Path.Homotopic.Quotient.mk_refl]
        simp
    rw [h4]
    exact h1
  · have hm : ∀ t, p t ∈ {y | 1 / 6 ≤ h y} := fun t => by
      have := hp t
      simp only [mem_ofPred_eq]
      linarith
    obtain ⟨u, hu⟩ := based (A := {y | 1 / 6 ≤ h y}) q₀ (y := ⟨y, by simpa using hm 0⟩)
      (p.subtypeMk hm)
    obtain ⟨a, ha⟩ := hup' u
    rw [show T.toFun p = T.toFun ((p.subtypeMk hm).map continuous_subtype_val) from
      T.toFun_congr _ _ fun _ => rfl, hu P, ha, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact cl_map_firstIndex_apply_last a i
  · obtain ⟨u, hu⟩ := hup (FreeGroup.of i)
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    let p : Path (q₀ : S) (q₀ : S) := q.map continuous_subtype_val
    refine ⟨_, p.map (Fr.continuous.comp (continuous_const (y := (1 : I)).prodMk continuous_id)),
      fun t => ?_, ?_⟩
    · show 1 / 2 < h (Fr (1, q t))
      rw [hFr]
      simpa using hrup _ (q t).2
    · have h1 : T.toFun p = Multiplicative.ofAdd (Pi.single (firstIndex n m i) 1) := by
        have h2 : T.toFun p = T.toFun (P.symm.trans (p.trans P)) := by
          simp only [PathTransport.map_trans, PathTransport.toFun_symm]
          rw [mul_comm, mul_inv_cancel_right]
        rw [h2, hTx, ← cl_of, ← FreeGroup.map.of (f := firstIndex n m)]
        refine congrArg (fun z => Multiplicative.ofAdd (cl z)) ?_
        rw [← MulEquiv.apply_symm_apply E (FreeGroup.map (firstIndex n m) (FreeGroup.of i)), hu]
        simp only [fundamentalGroupMulEquivOfPath_apply]
        rfl
      exact (congrArg Multiplicative.toAdd ((T.toFun_congr _ _ fun _ => rfl).trans
        (moved Fr hFr0 p))).trans (congrArg Multiplicative.toAdd h1)
  · have hm : ∀ y, 1 / 6 ≤ h y → 1 / 2 < h (Fr (1, y)) := fun y hy => by
      rw [hFr]
      simpa using hrup _ hy
    refine ⟨Fr (1, q₀), hm _ q₀.2, fun {y} hy => ?_⟩
    have hy' : 1 / 6 ≤ h y := by
      have hy2 : 1 / 2 < h y := hy
      linarith
    let r := PathConnectedSpace.somePath q₀ (⟨y, hy'⟩ : {y | 1 / 6 ≤ h y})
    refine JoinedIn.trans ⟨(r.map continuous_subtype_val).map (Fr.continuous.comp
      (continuous_const (y := (1 : I)).prodMk continuous_id)), fun t => hm _ (r t).2⟩ ?_
    refine JoinedIn.symm ⟨⟨⟨fun s => Fr (s, y), by fun_prop⟩, hFr0 y, rfl⟩, fun s => ?_⟩
    show 1 / 2 < h (Fr (s, y))
    rw [hFr]
    have hy2 : 1 / 2 < h y := hy
    nlinarith [mul_nonneg s.2.1 (sub_nonneg.2 (hrle (h y)))]

end FiniteTypeFoundations.BandTwist
