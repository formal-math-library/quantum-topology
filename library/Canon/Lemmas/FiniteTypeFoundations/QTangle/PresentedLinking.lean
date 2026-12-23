import Canon.Lemmas.FiniteTypeFoundations.QTangle.ArcWrithe
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ClosedWrithe
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.EndPlaces
import Canon.Lemmas.Tangle.Linking

/-!
# The writhe and the linking integrals of a presented tangle with arcs

An arc is closed behind or in front of the diagram. The linking integrals of these closed curves
and the framing numbers survive the isotopies of a presentation. In the picture they are the
writhe; for the linking integrals the ends of each arc have to be next to each other on one face.

## Main results

* `TangleB.sideCurve_ne`: the components closed on opposite sides are disjoint.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.framingNumber_eq_writhe`: the framing
  numbers.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.sideLinking_eq_writhe`: the linking integrals
  for a tangle with standard ends.
-/

open Set GaussLinking Function
open scoped ContDiff Topology

noncomputable section

namespace TangleB

variable {a c : ℕ} (T : TangleB a c)

/-- The closed curves of the components, the arcs being closed up by their translates by
`(0, d, 0)`. -/
def sideCurve (d : ℝ) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun i => closeUp d (T.arc i)) T.circle

/-- An arc stays in the slab `|y| < 1`. -/
theorem abs_arc_snd_fst_lt (i : Fin a) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |(T.arc i p).2.1| < 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hp with rfl | rfl | h
  · simp [T.arc_end_snd_fst i (Or.inl rfl)]
  · simp [T.arc_end_snd_fst i (Or.inr rfl)]
  · exact abs_lt.2 ⟨(T.arc_mem_openBox i p h).2.2.1, (T.arc_mem_openBox i p h).2.2.2.1⟩

/-- A closed curve misses an arc closed up on a side, whatever its parameter. -/
theorem closeUp_comp_arc_ne_circle (i : Fin a) {d : ℝ} (hd : 2 ≤ |d|) {r : ℝ → ℝ}
    (hr : MapsTo r (Icc (0 : ℝ) 1) (Icc 0 1)) (h0 : r 0 = 0) (h1 : r 1 = 1) (j : Fin c)
    (s t : ℝ) : closeUp d (T.arc i ∘ r) s ≠ T.circle j t := by
  intro he
  obtain ⟨-, -, hy, hy', hz, hz'⟩ := T.circle_mem_openBox j t
  have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
  have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  simp only [closeUp_snd_fst, closeUp_snd_snd, comp_apply] at e2 e3
  have ha := abs_lt.1 (T.abs_arc_snd_fst_lt i (hr (closeParam_mem_Icc s)))
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam s ≠ e := by
    intro e hse hs
    rw [hs, show r e = e by rcases hse with rfl | rfl <;> assumption] at e3
    rcases T.arc_end_snd_snd i hse with hh | hh <;> rw [hh] at e3 <;> linarith
  rcases closeOffset_or_closeParam s with h | h | h | h
  · exact T.arc_ne_circle i j _ (hr (closeParam_mem_Icc s)) t (by
      simpa [closeUp, h, Prod.mk_zero_zero] using he)
  · rw [h, mul_one] at e2
    rcases le_abs.1 hd with h' | h' <;> linarith
  · exact hend 0 (Or.inl rfl) h
  · exact hend 1 (Or.inr rfl) h

/-- **Components closed on opposite sides are disjoint**, whatever the parameters along them. -/
theorem sideCurve_comp_ne {r : Fin a → ℝ → ℝ}
    (hr : ∀ i, MapsTo (r i) (Icc (0 : ℝ) 1) (Icc 0 1) ∧ r i 0 = 0 ∧ r i 1 = 1)
    (q : Fin c → ℝ → ℝ) {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') (s t : ℝ) :
    Sum.elim (fun i => closeUp (-3) (T.arc i ∘ r i)) (fun j => T.circle j ∘ q j) κ s ≠
      Sum.elim (fun i => closeUp 3 (T.arc i ∘ r i)) (fun j => T.circle j ∘ q j) κ' t := by
  rcases κ with i | j <;> rcases κ' with i' | j' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · have hend : ∀ (l : Fin a) (e : ℝ), e = 0 ∨ e = 1 →
        ((T.arc l ∘ r l) e).2.2 = 0 ∨ ((T.arc l ∘ r l) e).2.2 = T.height := by
      rintro l e (rfl | rfl)
      · rw [comp_apply, (hr l).2.1]; exact T.arc_end_snd_snd l (Or.inl rfl)
      · rw [comp_apply, (hr l).2.2]; exact T.arc_end_snd_snd l (Or.inr rfl)
    refine closeUp_ne_closeUp (h := T.height)
      (fun p hp => T.abs_arc_snd_fst_lt i ((hr i).1 hp))
      (fun p hp => T.abs_arc_snd_fst_lt i' ((hr i').1 hp)) (hend i) (hend i')
      (fun p hp hz => (T.arc_snd_fst_of_face i ((hr i).1 hp) hz).le)
      (fun p hp hz => (T.arc_snd_fst_of_face i' ((hr i').1 hp) hz).ge)
      (fun p hp p' hp' e => hκ ?_) s t
    rw [(T.arc_injective i i' _ ((hr i).1 hp) _ ((hr i').1 hp') e).1]
  · exact T.closeUp_comp_arc_ne_circle i (by norm_num) (hr i).1 (hr i).2.1 (hr i).2.2 j' s _
  · exact fun e =>
      T.closeUp_comp_arc_ne_circle i' (by norm_num) (hr i').1 (hr i').2.1 (hr i').2.2 j t _ e.symm
  · exact fun e => hκ (by rw [(T.circle_eq_imp e).1])

/-- **Components closed on opposite sides are disjoint.** -/
theorem sideCurve_ne {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') (s t : ℝ) :
    T.sideCurve (-3) κ s ≠ T.sideCurve 3 κ' t :=
  T.sideCurve_comp_ne (r := fun _ => id) (fun _ => ⟨mapsTo_id _, rfl, rfl⟩) (fun _ => id) hκ s t

/-- The closed curves are smooth. -/
theorem contDiff_sideCurve (d : ℝ) (κ : Fin a ⊕ Fin c) : ContDiff ℝ 2 (T.sideCurve d κ) := by
  rcases κ with i | j
  · exact contDiff_closeUp (n := 2) d (contDiff_infty.1 (T.arc_contDiff i) 2)
  · exact contDiff_infty.1 (T.circle_contDiff j) 2

/-- The closed curves have period `1`. -/
theorem sideCurve_periodic (d : ℝ) (κ : Fin a ⊕ Fin c) : Periodic (T.sideCurve d κ) 1 := by
  rcases κ with i | j
  · exact closeUp_periodic d (T.arc i)
  · exact T.circle_periodic j

variable {T}

/-- A rescaling keeps the linking of the components closed on opposite sides. -/
theorem IsRescalingVia.sideLinking_eq {T' : TangleB a c} {f g : ℝ → ℝ}
    (h : T.IsRescalingVia T' f g) {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') :
    gaussLinking 1 (T'.sideCurve (-3) κ) (T'.sideCurve 3 κ') =
      gaussLinking 1 (T.sideCurve (-3) κ) (T.sideCurve 3 κ') := by
  obtain ⟨hf, hg, -, -, -, -, harc, hcirc⟩ := h
  have e : ∀ d κ, T'.sideCurve d κ = fun s => (f (T.sideCurve d κ s).1, (T.sideCurve d κ s).2.1,
      g (T.sideCurve d κ s).2.2) := by
    rintro d (i | j) <;> funext s
    · simp only [sideCurve, Sum.elim_inl]
      rw [funext (harc i), closeUp_rescale]
    · exact hcirc j s
  rw [e, e]
  exact gaussLinking_rescale (contDiff_infty.1 hf.contDiff 2) (contDiff_infty.1 hg.contDiff 2)
    hf.strictMono hg.strictMono (T.contDiff_sideCurve _ κ) (T.contDiff_sideCurve _ κ')
    (T.sideCurve_periodic _ κ) (T.sideCurve_periodic _ κ') (T.sideCurve_ne hκ)

/-- A smooth family keeps the linking of the components closed on opposite sides. -/
theorem IsSmoothFamily.sideLinking_eq {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') (u u' : ℝ) :
    gaussLinking 1 ((F u).sideCurve (-3) κ) ((F u).sideCurve 3 κ') =
      gaussLinking 1 ((F u').sideCurve (-3) κ) ((F u').sideCurve 3 κ') := by
  have h : ∀ d κ, ContDiff ℝ 2 fun p : ℝ × ℝ => (F p.1).sideCurve d κ p.2 := by
    rintro d (i | j)
    · exact contDiff_closeUp_family (n := 2) d (g := fun u s => (F u).arc i s)
        (contDiff_infty.1 (hF.2.2.1 i) 2)
    · exact contDiff_infty.1 (hF.2.2.2 j) 2
  exact gaussLinking_eq_of_smooth_family (g₁ := fun u s => (F u).sideCurve (-3) κ s)
    (g₂ := fun u t => (F u).sideCurve 3 κ' t) (h _ κ) (h _ κ')
    (fun u s => (F u).sideCurve_periodic _ κ s) (fun u t => (F u).sideCurve_periodic _ κ' t)
    (fun u => (F u).sideCurve_ne hκ) u u'

/-- A change of parametrisation that keeps the numbers keeps the linking of the components closed
on opposite sides. -/
theorem IsReparamVia.sideLinking_eq {T' : TangleB a c} {φ : Fin a → ℝ → ℝ}
    {ψ : Fin c → ℝ → ℝ} (h : T.IsReparamVia T' 1 1 φ ψ) {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') :
    gaussLinking 1 (T'.sideCurve (-3) κ) (T'.sideCurve 3 κ') =
      gaussLinking 1 (T.sideCurve (-3) κ) (T.sideCurve 3 κ') := by
  obtain ⟨-, -, hφ, hψ⟩ := h
  let P : ℝ → ℝ → Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := fun d u => Sum.elim
    (fun i => closeUp d (T.arc i ∘ fun q => q + u * (φ i q - q)))
    (fun j => T.circle j ∘ fun q => q + u * (ψ j q - q))
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
      MapsTo (fun q => q + u * (φ i q - q)) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
        0 + u * (φ i 0 - 0) = 0 ∧ 1 + u * (φ i 1 - 1) = 1 := by
    intro u hu i
    obtain ⟨hd, h0, h1, -⟩ := hφ i
    refine ⟨fun q hq => ?_, by simp [h0], by simp [h1]⟩
    have l := hd.strictMono.monotone hq.1
    have l' := hd.strictMono.monotone hq.2
    rw [h0] at l
    rw [h1] at l'
    constructor <;> nlinarith [hu.1, hu.2, hq.1, hq.2]
  have hsm : ∀ d κ, ContDiff ℝ 2 fun p : ℝ × ℝ => P d p.1 κ p.2 := by
    rintro d (i | j)
    · exact contDiff_closeUp_family (n := 2) d
        (g := fun u q => T.arc i (q + u * (φ i q - q)))
        ((contDiff_infty.1 (T.arc_contDiff i) 2).comp (contDiff_snd.add (contDiff_fst.mul
          (((contDiff_infty.1 (hφ i).1.contDiff 2).comp contDiff_snd).sub contDiff_snd))))
    · exact (contDiff_infty.1 (T.circle_contDiff j) 2).comp (contDiff_snd.add (contDiff_fst.mul
          (((contDiff_infty.1 (hψ j).1.contDiff 2).comp contDiff_snd).sub contDiff_snd)))
  have hper : ∀ d u κ s, P d u κ (s + 1) = P d u κ s := by
    rintro d u (i | j) s
    · exact closeUp_periodic d (T.arc i ∘ fun q => q + u * (φ i q - q)) s
    · simp only [P, Sum.elim_inr, comp_apply, (hψ j).2.1]
      rw [← T.circle_periodic j (s + u * (ψ j s - s))]
      congr 1
      ring
  have e1 : ∀ d κ, P d 1 κ = T'.sideCurve d κ := by
    rintro d (i | j) <;> funext s
    · simp only [P, sideCurve, Sum.elim_inl, closeUp, comp_apply]
      have := (hφ i).2.2.2 (closeParam s) (closeParam_mem_Icc s)
      simp only [Equiv.Perm.coe_one, id_eq] at this
      rw [this]
      congr 2
      ring
    · have := (hψ j).2.2 s
      simp only [Equiv.Perm.coe_one, id_eq] at this
      simp only [P, sideCurve, Sum.elim_inr, comp_apply]
      rw [this]
      congr 1
      ring
  have e0 : ∀ d κ, P d 0 κ = T.sideCurve d κ := by
    rintro d (i | j) <;> funext s <;> simp [P, sideCurve, closeUp]
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1) (c₁ := fun u => P (-3) u κ)
    (c₂ := fun u => P 3 u κ') (hsm _ κ) (hsm _ κ') (fun u => hper _ u κ) (fun u => hper _ u κ')
    (u := 1) (u' := 0) fun u hu s t => by
      rw [uIcc_comm, uIcc_of_le zero_le_one] at hu
      exact T.sideCurve_comp_ne (hr u hu) (fun j q => q + u * (ψ j q - q)) hκ s t
  rwa [e1, e1, e0, e0] at key

/-- Off the plane of the diagram a tent is between the levels of the box. -/
theorem tent_height_mem_Ioo (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (i : Fin a) {τ : ℝ}
    (hy : (T.tent i τ).2.1 ≠ 0) : (T.tent i τ).2.2 ∈ Ioo (0 : ℝ) T.height := by
  rcases closedCurve_cases hT (Sum.inl i) τ with ⟨σ, hσ, e⟩ | ⟨h, -⟩
  · rw [show T.tent i τ = T.comp (Sum.inl i) σ from e]
    exact comp_height_mem_Ioo hσ
  · exact absurd h hy

/-- A tent stays in the slab `|y| < 1`. -/
theorem abs_tent_snd_fst_lt (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (i : Fin a) (τ : ℝ) :
    |(T.tent i τ).2.1| < 1 := by
  rcases tent_cases hT i τ with ⟨hp, -, e⟩ | ⟨p, -, o, -, e⟩
  · rw [e]; exact T.abs_arc_snd_fst_lt i (Ioo_subset_Icc_self hp)
  · rw [e]; simp

/-- A tent misses another arc closed up on a side. -/
theorem tent_ne_closeUp (hP : T.HasPairedEnds) {i j : Fin a} (hij : i ≠ j) {d : ℝ}
    (hd : 2 ≤ |d|) (τ s : ℝ) : T.tent i τ ≠ closeUp d (T.arc j) s := by
  intro he
  have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
  have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  simp only [closeUp_snd_fst, closeUp_snd_snd] at e2 e3
  have hq := closeParam_mem_Icc s
  have hs : closeOffset s = 0 := by
    have hn : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam s = e → closeOffset s = 0 := by
      intro e hse hs
      rw [hs, T.arc_end_snd_fst j hse, zero_add] at e2
      rcases eq_or_ne (closeOffset s) 0 with h | h
      · exact h
      have := tent_height_mem_Ioo hP.1 i (τ := τ) (by
        rw [e2]
        exact mul_ne_zero (by rintro rfl; norm_num at hd) h)
      rw [e3, hs] at this
      rcases T.arc_end_snd_snd j hse with h' | h' <;> linarith [this.1, this.2]
    rcases closeOffset_or_closeParam s with h | h | h | h
    · exact h
    · have h1 := abs_lt.1 (abs_tent_snd_fst_lt hP.1 i τ)
      have h2 := abs_lt.1 (T.abs_arc_snd_fst_lt j hq)
      rw [h, mul_one] at e2
      rcases le_abs.1 hd with h' | h' <;> linarith
    · exact hn 0 (Or.inl rfl) h
    · exact hn 1 (Or.inr rfl) h
  have he' : T.tent i τ = T.arc j (closeParam s) := by
    simpa [closeUp, hs, Prod.mk_zero_zero] using he
  obtain ⟨τ', hτ'⟩ := exists_tent_eq hP.1 j hq
  exact closedCurve_ne hP (κ := Sum.inl i) (κ' := Sum.inl j) (fun e => hij (Sum.inl_injective e))
    τ τ' (he'.trans hτ'.symm)

/-- **In the diagram, components closed on opposite sides link as their closed curves.** -/
theorem sideLinking_eq_closedCurve (hP : T.HasPairedEnds) {κ κ' : Fin a ⊕ Fin c}
    (hκ : κ ≠ κ') :
    gaussLinking 1 (T.sideCurve (-3) κ) (T.sideCurve 3 κ') =
      gaussLinking 1 (T.closedCurve κ) (T.closedCurve κ') := by
  have hc : ∀ κ, ContDiff ℝ 1 (T.closedCurve κ) := fun κ =>
    contDiff_infty.1 (T.contDiff_closedCurve κ) 1
  have hc2 : ∀ κ, ContDiff ℝ 2 (T.closedCurve κ) := fun κ =>
    contDiff_infty.1 (T.contDiff_closedCurve κ) 2
  -- the left curve by its tent
  have hβ : ∀ t, -1 < (T.sideCurve 3 κ' t).2.1 ∧
      ((T.sideCurve 3 κ' t).2.1 < 0 → (T.sideCurve 3 κ' t).2.2 ∈ Ioo (0 : ℝ) T.height) := by
    intro t
    rcases κ' with j | d
    · simp only [sideCurve, Sum.elim_inl, closeUp_snd_fst, closeUp_snd_snd]
      have hq := closeParam_mem_Icc t
      have h := abs_lt.1 (T.abs_arc_snd_fst_lt j hq)
      have ho := (closeOffset_mem_Icc t).1
      refine ⟨by linarith, fun hneg => ?_⟩
      rcases eq_zero_or_eq_one_or_mem_Ioo hq with e | e | e
      · rw [e, T.arc_end_snd_fst j (Or.inl rfl)] at hneg; linarith
      · rw [e, T.arc_end_snd_fst j (Or.inr rfl)] at hneg; linarith
      · exact ⟨(T.arc_mem_openBox j _ e).2.2.2.2.1, (T.arc_mem_openBox j _ e).2.2.2.2.2⟩
    · obtain ⟨-, -, h, -, hz⟩ := T.circle_mem_openBox d t
      exact ⟨h, fun _ => hz⟩
  have step1 : gaussLinking 1 (T.sideCurve (-3) κ) (T.sideCurve 3 κ') =
      gaussLinking 1 (T.closedCurve κ) (T.sideCurve 3 κ') := by
    rcases κ with i | d
    · have key := gaussLinking_closeUp_eq_tent hP.1 i (σ := -1) (Or.inr rfl)
        (T.contDiff_sideCurve 3 κ') (T.sideCurve_periodic 3 κ')
        (fun s => by linarith [(hβ s).1]) (fun s hs => (hβ s).2 (by linarith)) (fun τ s => by
          rcases κ' with j | d
          · exact tent_ne_closeUp hP (fun e => hκ (by rw [e])) (by norm_num) τ s
          · exact closedCurve_ne hP (κ := Sum.inl i) (κ' := Sum.inr d) hκ τ s)
      norm_num at key
      exact key
    · rfl
  rw [step1]
  rcases κ' with j | d
  · have hne : ∀ s t, T.closedCurve κ s ≠ T.sideCurve 3 (Sum.inl j) t := by
      intro s t
      rcases κ with i | d
      · exact tent_ne_closeUp hP (fun e => hκ (by rw [e])) (by norm_num) s t
      · exact T.sideCurve_ne hκ s t
    have hy : ∀ s, 1 * (T.closedCurve κ s).2.1 < 1 ∧ (0 < 1 * (T.closedCurve κ s).2.1 →
        (T.closedCurve κ s).2.2 ∈ Ioo (0 : ℝ) T.height) := by
      intro s
      rw [one_mul]
      rcases κ with i | d
      · exact ⟨(abs_lt.1 (abs_tent_snd_fst_lt hP.1 i s)).2,
          fun h => tent_height_mem_Ioo hP.1 i h.ne'⟩
      · obtain ⟨-, -, -, h, hz⟩ := T.circle_mem_openBox d s
        exact ⟨h, fun _ => hz⟩
    rw [gaussLinking_symm zero_le_one (hc κ)
      ((T.contDiff_sideCurve _ _).of_le (by norm_num)) hne]
    have key := gaussLinking_closeUp_eq_tent hP.1 j (σ := 1) (Or.inl rfl) (hc2 κ)
      (T.closedCurve_periodic κ) (fun s => (hy s).1) (fun s => (hy s).2)
      (fun τ s => closedCurve_ne hP (κ := Sum.inl j) hκ.symm τ s)
    rw [mul_one] at key
    exact key.trans (gaussLinking_symm zero_le_one (hc (Sum.inl j)) (hc κ)
      (fun s t => closedCurve_ne hP hκ.symm s t))
  · rfl

end TangleB

namespace FiniteTypeFoundations.QTangleDecomposition

open TangleB

variable {X : Type} [DecidableEq X] {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

variable {S : FramedTangleB a c}

omit [DecidableEq X] in
/-- The picture of a presentation: the tangle with blackboard framing, with matching ends, the
same framing numbers and the same linking of components closed on opposite sides. -/
theorem Presents.exists_draws_sideLinking (hD : D.Presents e S) :
    ∃ T : FramedTangleB a c, T.IsBlackboard ∧ D.Draws e T.toTangleB ∧
      T.toTangleB.EndsMatch S.toTangleB (Equiv.refl _) ∧
      (∀ i, S.framingNumber i = T.framingNumber i) ∧
      ∀ κ κ', κ ≠ κ' →
        gaussLinking 1 (S.toTangleB.sideCurve (-3) κ) (S.toTangleB.sideCurve 3 κ') =
          gaussLinking 1 (T.toTangleB.sideCurve (-3) κ) (T.toTangleB.sideCurve 3 κ') := by
  obtain ⟨T, T₁, hTb, hdr, ⟨f, g, hfg, hframe, -⟩, F, hF, h0, h1⟩ := hD
  refine ⟨T, hTb, hdr, (((IsRescaling.endsMatch ⟨f, g, hfg⟩).trans
    (endsMatch_of_isNumberedReparam h0)).trans (hF.1.endsMatch 1)).trans
      (endsMatch_of_isNumberedReparam h1), fun i => ?_, fun κ κ' hκ => ?_⟩
  · obtain ⟨φ₀, ψ₀, hr₀, hf₀, -⟩ := h0
    obtain ⟨φ₁, ψ₁, hr₁, hf₁, -⟩ := h1
    exact ((FramedTangleB.framingNumber_eq_of_isReparamVia hr₁ hf₁ i).trans
      (FramedTangleB.framingNumber_eq_of_family F i (hF.1.2.2.1 i) (hF.2.1 i) 0 1)).trans
      ((FramedTangleB.framingNumber_eq_of_isReparamVia hr₀ hf₀ i).trans
        (FramedTangleB.framingNumber_eq_of_rescale hfg.1 hfg.2.1 i
          (fun t _ => hfg.2.2.2.2.2.2.1 i t) fun t _ => hframe i t))
  · obtain ⟨φ₀, ψ₀, hr₀, -, -⟩ := h0
    obtain ⟨φ₁, ψ₁, hr₁, -, -⟩ := h1
    exact (hr₁.sideLinking_eq hκ).trans ((hF.1.sideLinking_eq hκ 1 0).trans
      ((hr₀.sideLinking_eq hκ).trans (hfg.sideLinking_eq hκ)))

/-- **An arc of a presented tangle has its writhe as framing number.** -/
theorem Presents.framingNumber_eq_writhe (hD : D.Presents e S) (i : Fin a) :
    S.framingNumber i = D.writhe (e.symm (Sum.inl i)) (e.symm (Sum.inl i)) := by
  obtain ⟨T, hTb, hdr, -, hfr, -⟩ := hD.exists_draws_sideLinking
  rw [hfr, hdr.framingNumber_eq_writhe hTb]

end FiniteTypeFoundations.QTangleDecomposition

namespace FiniteTypeFoundations

open TangleB

variable {g f k : ℕ}

/-- The pair of a component lies left of that of a later component of the same line. -/
theorem ArcIndex.endX_lt {g f : ℕ} {x y : ArcIndex g f} (hface : x.isTop = y.isTop)
    (h : Sum.elim Fin.val Fin.val x < Sum.elim Fin.val Fin.val y) (b b' : Bool) :
    x.endX b < y.endX b' := by
  have key : ∀ {n : ℕ} {i j : Fin n} (r r' : Bool), (i : ℕ) < j →
      pairPoint n i r < pairPoint n j r' := by
    intro n i j r r' hij
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold pairPoint
    refine sub_lt_sub_right (div_lt_div_of_pos_right ?_ hn) 1
    cases r <;> cases r' <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith
  rcases x with i | i <;> rcases y with j | j
  · exact key _ _ h
  · simp [ArcIndex.isTop] at hface
  · simp [ArcIndex.isTop] at hface
  · exact key _ _ h

/-- **The arcs of a tangle whose ends match standard ones return next to themselves.** -/
theorem HasStandardEnds.hasPairedEnds {S : FramedTangleB (g + f) k} (hS : HasStandardEnds S)
    {T : TangleB (g + f) k} (hm : T.EndsMatch S.toTangleB (Equiv.refl _)) : T.HasPairedEnds := by
  have htop : ∀ (x : ArcIndex g f) b, T.IsTopEnd (finSumFinEquiv x, b) ↔ x.isTop = true :=
    fun x b => (hm.isTopEnd_iff (finSumFinEquiv x, b)).symm.trans (hS.isTopEnd_iff x b)
  have hface : ∀ (x : ArcIndex g f) (b : Bool),
      (T.endPoint (finSumFinEquiv x, b)).2.2 = if x.isTop then T.height else 0 := by
    intro x b
    have hz : (T.endPoint (finSumFinEquiv x, b)).2.2 = 0 ∨
        (T.endPoint (finSumFinEquiv x, b)).2.2 = T.height := by
      cases b
      · exact T.arc_end_snd_snd _ (Or.inl rfl)
      · exact T.arc_end_snd_snd _ (Or.inr rfl)
    split_ifs with h
    · exact (htop x b).2 h
    · exact hz.resolve_right fun e => h ((htop x b).1 e)
  have hlt : ∀ {x y : ArcIndex g f}, x.isTop = y.isTop →
      Sum.elim Fin.val Fin.val x < Sum.elim Fin.val Fin.val y → ∀ b b',
        (T.endPoint (finSumFinEquiv x, b)).1 < (T.endPoint (finSumFinEquiv y, b')).1 := by
    intro x y hxy h b b'
    refine (hm.lt_iff (e := (finSumFinEquiv x, b)) (e' := (finSumFinEquiv y, b'))
      (by rw [htop, htop, hxy])).1 ?_
    simp only [Equiv.refl_apply]
    rw [hS.endPoint_fst, hS.endPoint_fst]
    have := mul_lt_mul_of_pos_left (ArcIndex.endX_lt hxy h b b') S.width_pos
    linarith
  refine ⟨fun i => ?_, fun i j hij he p hp q hq => ?_⟩
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    exact ((hface x false).trans (hface x true).symm)
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
    have hxy : ArcIndex.isTop x = ArcIndex.isTop y := by
      have := ((hface x false).symm.trans he).trans (hface y false)
      have := T.height_pos.ne'
      cases hx : ArcIndex.isTop x <;> cases hy : ArcIndex.isTop y <;> simp_all
    have hne : Sum.elim Fin.val Fin.val x ≠ Sum.elim Fin.val Fin.val y := by
      rcases x with x | x <;> rcases y with y | y <;>
        simp_all [ArcIndex.isTop, Fin.val_inj]
    have hmix : ∀ {A₀ A₁ B₀ B₁ : ℝ}, A₀ < B₀ → A₀ < B₁ → A₁ < B₀ → A₁ < B₁ → ∀ r ∈ Icc (0 : ℝ) 1,
        ∀ r' ∈ Icc (0 : ℝ) 1, (1 - r) * A₀ + r * A₁ < (1 - r') * B₀ + r' * B₁ :=
      fun {A₀ A₁ B₀ B₁} a₁ a₂ a₃ a₄ r hr r' hr' => by
        have hA : (1 - r) * A₀ + r * A₁ ≤ max A₀ A₁ := by
          nlinarith [le_max_left A₀ A₁, le_max_right A₀ A₁, hr.1, hr.2]
        have hB : min B₀ B₁ ≤ (1 - r') * B₀ + r' * B₁ := by
          nlinarith [min_le_left B₀ B₁, min_le_right B₀ B₁, hr'.1, hr'.2]
        exact hA.trans_lt ((max_lt (lt_min a₁ a₂) (lt_min a₃ a₄)).trans_le hB)
    rcases lt_or_gt_of_ne hne with h | h
    · have h₁ := hlt hxy h false false
      have h₂ := hlt hxy h false true
      have h₃ := hlt hxy h true false
      have h₄ := hlt hxy h true true
      simp only [TangleB.endPoint, if_true, if_false, Bool.false_eq_true] at h₁ h₂ h₃ h₄
      exact (hmix h₁ h₂ h₃ h₄ p hp q hq).ne
    · have h₁ := hlt hxy.symm h false false
      have h₂ := hlt hxy.symm h false true
      have h₃ := hlt hxy.symm h true false
      have h₄ := hlt hxy.symm h true true
      simp only [TangleB.endPoint, if_true, if_false, Bool.false_eq_true] at h₁ h₂ h₃ h₄
      exact (hmix h₁ h₂ h₃ h₄ q hq p hp).ne'

namespace QTangleDecomposition

variable {S : FramedTangleB (g + f) k} {X : Type} [DecidableEq X] {D : QTangleDecomposition X}
  {e : X ≃ Fin (g + f) ⊕ Fin k}

/-- **The components of a presented tangle with standard ends link half their writhe.** -/
theorem Presents.sideLinking_eq_writhe (hD : D.Presents e S) (hS : HasStandardEnds S)
    {κ κ' : Fin (g + f) ⊕ Fin k} (hκ : κ ≠ κ') :
    gaussLinking 1 (S.toTangleB.sideCurve (-3) κ) (S.toTangleB.sideCurve 3 κ') =
      2 * Real.pi * (D.writhe (e.symm κ) (e.symm κ') : ℝ) := by
  obtain ⟨T, -, hdr, hm, -, hlink⟩ := hD.exists_draws_sideLinking
  rw [hlink κ κ' hκ, sideLinking_eq_closedCurve (hS.hasPairedEnds hm) hκ,
    hdr.gaussLinking_closedCurve_eq_writhe (hS.hasPairedEnds hm) hκ]

end QTangleDecomposition

end FiniteTypeFoundations

end
