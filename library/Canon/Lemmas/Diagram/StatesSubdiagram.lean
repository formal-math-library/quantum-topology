/-
The diagram of a sublink after some crossings have been smoothed.
-/
import Canon.Lemmas.Diagram.SublinkErase
import Canon.Lemmas.StateCircles.ArcTrans
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.ResolveStateSum

/-!
# The diagram left by fixed smoothings

Let `g` prescribe a smoothing at every crossing of a diagram outside a set `L` and let `T` be a
union of the closed curves that these smoothings and the straight passages at `L` form.  There
is a diagram without circles whose crossings are the crossings of `L` inside `T`, and in which
every arc is a path of the first diagram that follows those smoothings and passages
(`Diagram.PD.exists_subdiagram_liveWithin`).  It is obtained by smoothing the crossings outside
`L` one after the other and erasing the crossings of `L` outside `T`.
-/

namespace Diagram.PD

open StateCircles

/-- The pairing that passes straight through every crossing. -/
theorem triPairing_smooth_two (D : PD) (g : D.Crossing → Fin 3) (d : D.Dart) (hg : g d.1 = 2) :
    triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst g d = D.opp d := by
  rw [triPairing_two hg, smooth_false_smooth_true]

/-- An arc of a smoothed diagram crosses only the smoothed crossing. -/
theorem exists_iterate_resolveEdge (D : PD) (c : D.Crossing) (b : Bool) (π : D.Dart → D.Dart)
    (hπ : ∀ y, y.1 = c → π y = D.smooth (fun _ => b) y) (x : (D.resolve c b).Dart) :
    ∃ n : ℕ, D.resolveDart c b ((D.resolve c b).edge x) =
        D.edge ((fun y => π (D.edge y))^[n] (D.resolveDart c b x)) ∧
      ∀ i < n, (D.edge ((fun y => π (D.edge y))^[i] (D.resolveDart c b x))).1 = c := by
  rw [D.resolveDart_edge]
  set d := D.resolveDart c b x with hd
  have hdc : d.1 ≠ c := D.resolveDart_fst_ne c b x
  have hlast := D.resolveEdge_fst_ne c b d hdc
  unfold PD.resolveEdge at hlast ⊢
  rw [if_neg hdc] at hlast ⊢
  by_cases h1 : (D.edge d).1 ≠ c
  · exact ⟨0, by rw [if_pos h1]; rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [if_neg h1] at hlast ⊢
  have h1' : (D.edge d).1 = c := not_not.1 h1
  by_cases h2 : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 ≠ c
  · refine ⟨1, ?_, fun i hi => ?_⟩
    · rw [if_pos h2, Function.iterate_one, hπ _ h1']
    · obtain rfl : i = 0 := by omega
      exact h1'
  rw [if_neg h2] at hlast ⊢
  have h2' : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 = c := not_not.1 h2
  refine ⟨2, ?_, fun i hi => ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hπ _ h1', hπ _ h2']
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h1'
    · simp only [Function.iterate_one, hπ _ h1']
      exact h2'

/-- **Smoothing all crossings outside a set.**  The crossings outside `L` are smoothed as `g`
says, and the circles that this cuts off are dropped. -/
theorem exists_subdiagram_states (D : PD) (g : D.Crossing → Fin 3) (L : Finset D.Crossing)
    (hg : ∀ c, c ∉ L → g c = 0 ∨ g c = 1) :
    ∃ (E : PD) (f : E.Crossing → D.Crossing), E.loops = 0 ∧ Function.Injective f ∧
      (∀ c, c ∈ L ↔ ∃ x, f x = c) ∧ (∀ x i, D.isOver (f x, i) = E.isOver (x, i)) ∧
      ∀ y : E.Dart, ∃ n : ℕ, (f (E.edge y).1, (E.edge y).2) = D.edge ((fun z =>
          triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst (passOn g L)
            (D.edge z))^[n] (f y.1, y.2)) ∧
        ∀ i < n, (D.edge ((fun z => triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
          Prod.fst (passOn g L) (D.edge z))^[i] (f y.1, y.2))).1 ∉ L := by
  suffices H : ∀ (k : ℕ) (D : PD) (g : D.Crossing → Fin 3) (L : Finset D.Crossing),
      (Finset.univ \ L).card = k → (∀ c, c ∉ L → g c = 0 ∨ g c = 1) →
      ∃ (E : PD) (f : E.Crossing → D.Crossing), E.loops = 0 ∧ Function.Injective f ∧
      (∀ c, c ∈ L ↔ ∃ x, f x = c) ∧ (∀ x i, D.isOver (f x, i) = E.isOver (x, i)) ∧
      ∀ y : E.Dart, ∃ n : ℕ, (f (E.edge y).1, (E.edge y).2) = D.edge ((fun z =>
          triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst (passOn g L)
            (D.edge z))^[n] (f y.1, y.2)) ∧
        ∀ i < n, (D.edge ((fun z => triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
          Prod.fst (passOn g L) (D.edge z))^[i] (f y.1, y.2))).1 ∉ L from
    H _ D g L rfl hg
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro D g L hk hg
  by_cases hL : L = Finset.univ
  · subst hL
    exact ⟨{ D with loops := 0 }, id, rfl, Function.injective_id,
      fun c => ⟨fun _ => ⟨c, rfl⟩, fun _ => Finset.mem_univ c⟩, fun _ _ => rfl,
      fun y => ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  obtain ⟨c, hcL⟩ : ∃ c, c ∉ L := by
    by_contra hcon
    exact hL (Finset.eq_univ_iff_forall.2 fun c => by_contra fun h => hcon ⟨c, h⟩)
  obtain ⟨b, hb⟩ : ∃ b : Bool, g c = if b then 1 else 0 := by
    rcases hg c hcL with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let ι : (D.resolve c b).Crossing → D.Crossing := PD.skip c
  have hι : Function.Injective ι := PD.skip_injective c
  set L₁ : Finset (D.resolve c b).Crossing := L.preimage ι hι.injOn with hL₁
  have hmem : ∀ x, x ∈ L₁ ↔ ι x ∈ L := fun x => Finset.mem_preimage
  have hlt : (Finset.univ \ L₁).card < k := by
    rw [← hk, ← Finset.card_image_of_injective _ hι]
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      rw [Finset.mem_sdiff, hmem] at hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hx.2⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1
        (hsub (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hcL⟩))
      exact PD.skip_ne c x hx
  obtain ⟨E, f, hloops, hf, hfL, hover, hret⟩ := ih _ hlt (D.resolve c b) (g ∘ ι) L₁ rfl
    fun x hx => hg _ fun h => hx ((hmem x).2 h)
  set π := triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst (passOn g L)
    with hπdef
  set π₁ := triPairing ((D.resolve c b).smooth fun _ => false)
    ((D.resolve c b).smooth fun _ => true)
    Prod.fst (passOn (g ∘ ι) L₁) with hπ₁def
  have hφπ : ∀ z, D.resolveDart c b (π₁ z) = π (D.resolveDart c b z) := by
    intro z
    have e : passOn (g ∘ ι) L₁ z.1 = passOn g L (D.resolveDart c b z).1 := by
      unfold passOn
      by_cases hz : ι z.1 ∈ L
      · exact (if_pos ((hmem _).2 hz)).trans (if_pos hz).symm
      · exact (if_neg fun h => hz ((hmem _).1 h)).trans (if_neg hz).symm
    rw [hπdef, hπ₁def]
    unfold triPairing
    rw [e]
    split_ifs
    · exact D.resolveDart_smooth c b (fun _ => false) z
    · exact D.resolveDart_smooth c b (fun _ => true) z
    · exact (D.resolveDart_smooth c b (fun _ => false) _).trans
        (congrArg _ (D.resolveDart_smooth c b (fun _ => true) z))
  have hπc : ∀ y : D.Dart, y.1 = c → π y = D.smooth (fun _ => b) y := by
    intro y hy
    have e : passOn g L y.1 = if b then 1 else 0 := by
      rw [hy]
      exact (if_neg hcL).trans hb
    cases b
    · exact triPairing_zero e
    · exact triPairing_one e
  have hrange : ∀ d : E.Dart → D.Dart, (∀ y, d y = (PD.skip c (f y.1), y.2)) → ∀ w : D.Dart,
      w ∈ Set.range d ↔ w.1 ∈ L := by
    intro d hd w
    constructor
    · rintro ⟨y, rfl⟩
      rw [hd]
      exact (hmem _).1 ((hfL _).2 ⟨y.1, rfl⟩)
    · intro hw
      obtain ⟨j, hj⟩ := PD.exists_skip_eq c w.1 fun e => hcL (e ▸ hw)
      obtain ⟨x, hx⟩ := (hfL j).1 ((hmem j).2 (show PD.skip c j ∈ L by rw [hj]; exact hw))
      exact ⟨(x, w.2), (hd _).trans (Prod.ext (by rw [hx, hj]) rfl)⟩
  refine ⟨E, fun x => PD.skip c (f x), hloops, (PD.skip_injective c).comp hf,
    fun i => ⟨fun hi => ?_, ?_⟩, fun x i => hover x i, fun y => ?_⟩
  · obtain ⟨⟨x, j⟩, e⟩ := (hrange (fun y => (PD.skip c (f y.1), y.2)) (fun _ => rfl) (i, 0)).2 hi
    exact ⟨x, congrArg Prod.fst e⟩
  · rintro ⟨x, rfl⟩
    exact (hmem _).1 ((hfL _).2 ⟨x, rfl⟩)
  · obtain ⟨n, e, hn⟩ := exists_iterate_trans (D.resolveDart_injective c b) hφπ
      (ψ := fun y : E.Dart => ((f y.1, y.2) : (D.resolve c b).Dart)) (α₂ := E.edge)
      (fun z => by
        obtain ⟨n, e, hn⟩ := D.exists_iterate_resolveEdge c b π hπc z
        exact ⟨n, e, fun i hi ⟨w, hw⟩ => D.resolveDart_fst_ne c b w (hw ▸ hn i hi)⟩)
      (fun z => by
        obtain ⟨n, e, hn⟩ := hret z
        refine ⟨n, e, fun i hi ⟨w, hw⟩ => hn i hi ?_⟩
        rw [← hw]
        exact (hfL _).2 ⟨w.1, rfl⟩) y
    refine ⟨n, e, fun i hi h => hn i hi ?_⟩
    exact (hrange _ (fun _ => rfl) _).2 h

open Classical in
/-- **The diagram of a sublink after smoothing.**  For smoothings `g` outside a set `L` of
crossings and a union `T` of the closed curves that they form with the straight passages at `L`,
there is a diagram without circles on the crossings of `L` inside `T`. -/
theorem exists_subdiagram_liveWithin (D : PD) (g : D.Crossing → Fin 3) (L : Finset D.Crossing)
    (hg : ∀ c, c ∉ L → g c = 0 ∨ g c = 1) {T : Finset D.Dart}
    (hT : (circleSetoid D.edge (triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
      Prod.fst (passOn g L))).IsSaturated (T : Set D.Dart)) :
    ∃ (E : PD) (φ : E.Dart → D.Dart) (ι : E.Crossing → D.Crossing), E.loops = 0 ∧
      Function.Injective φ ∧ Function.Injective ι ∧ (∀ x, (φ x).1 = ι x.1) ∧
      (∀ (b : Bool) x, φ (E.smooth (fun _ => b) x) = D.smooth (fun _ => b) (φ x)) ∧
      (∀ x, D.isOver (φ x) = E.isOver x) ∧
      (∀ d, d ∈ Set.range φ ↔ d.1 ∈ liveWithin Prod.fst L T) ∧
      ∀ y, ∃ n : ℕ, φ (E.edge y) = D.edge ((fun z => triPairing (D.smooth fun _ => false)
          (D.smooth fun _ => true) Prod.fst (passOn g L) (D.edge z))^[n] (φ y)) ∧
        ∀ i < n, D.edge ((fun z => triPairing (D.smooth fun _ => false) (D.smooth fun _ => true)
          Prod.fst (passOn g L) (D.edge z))^[i] (φ y)) ∉ Set.range φ := by
  set π := triPairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst (passOn g L)
    with hπdef
  obtain ⟨E₁, f, -, hf, hfL, hover, hret₁⟩ := D.exists_subdiagram_states g L hg
  set φ₁ : E₁.Dart → D.Dart := PD.relabelDart f 0 with hφ₁
  have hφ₁def : ∀ y, φ₁ y = (f y.1, y.2) := fun y => Prod.ext rfl (add_zero y.2)
  have hrange₁ : ∀ d, d ∈ Set.range φ₁ ↔ d.1 ∈ L := by
    intro d
    constructor
    · rintro ⟨y, rfl⟩
      exact (hfL _).2 ⟨y.1, rfl⟩
    · intro hd
      obtain ⟨x, hx⟩ := (hfL _).1 hd
      exact ⟨(x, d.2), (hφ₁def _).trans (Prod.ext hx rfl)⟩
  have hsm₁ : ∀ (b : Bool) y, φ₁ (E₁.smooth (fun _ => b) y) = D.smooth (fun _ => b) (φ₁ y) := by
    intro b y
    have hov : D.isOver (f y.1, y.2) = E₁.isOver y := hover y.1 y.2
    simp only [hφ₁def, PD.smooth, hov]
    split_ifs <;> rfl
  have hπ₁ : ∀ z, φ₁ (E₁.opp z) = π (φ₁ z) := fun z => by
    rw [hπdef, triPairing_smooth_two D _ _ (if_pos ((hfL (φ₁ z).1).2 ⟨z.1, rfl⟩))]
    exact (PD.opp_relabelDart f 0 z).symm
  have hret₁' : ∀ y, ∃ n : ℕ, φ₁ (E₁.edge y) = D.edge ((fun z => π (D.edge z))^[n] (φ₁ y)) ∧
      ∀ i < n, D.edge ((fun z => π (D.edge z))^[i] (φ₁ y)) ∉ Set.range φ₁ := by
    intro y
    simp only [hφ₁def]
    obtain ⟨n, e, hn⟩ := hret₁ y
    exact ⟨n, e, fun i hi h => hn i hi ((hrange₁ _).1 h)⟩
  set T₁ := Finset.univ.filter fun y => φ₁ y ∈ T with hT₁
  have hmemT₁ : ∀ y, y ∈ T₁ ↔ φ₁ y ∈ T := fun y => by simp [hT₁]
  have hT₁sat : (circleSetoid E₁.edge E₁.opp).IsSaturated (T₁ : Set E₁.Dart) := by
    refine isSaturated_circleSetoid (fun y => ?_) fun y => ?_
    all_goals rw [Finset.mem_coe, Finset.mem_coe, hmemT₁, hmemT₁]
    · obtain ⟨n, e, -⟩ := hret₁' y
      have hn : ∀ k, circleSetoid D.edge π (φ₁ y) ((fun z => π (D.edge z))^[k] (φ₁ y)) := by
        intro k
        induction k with
        | zero => exact Setoid.refl' _ _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_apply_left D.edge π _)
            (circleSetoid_apply_right D.edge π _))
      have h : circleSetoid D.edge π (φ₁ y) (φ₁ (E₁.edge y)) :=
        e ▸ Setoid.trans' _ (hn n) (circleSetoid_apply_left D.edge π _)
      exact ⟨fun hy => hT _ _ h hy, fun hy => hT _ _ (Setoid.symm' _ h) hy⟩
    · rw [hπ₁]
      exact ⟨fun hy => hT _ _ (circleSetoid_apply_right D.edge π _) hy,
        fun hy => hT _ _ (Setoid.symm' _ (circleSetoid_apply_right D.edge π _)) hy⟩
  obtain ⟨cs, E, f₂, r, -, he, hrange₂, hsm₂, hret₂⟩ := E₁.exists_erases_sublink hT₁sat
  refine ⟨{ E with loops := 0 }, fun x => φ₁ (PD.relabelDart f₂ r x), fun c => f (f₂ c), rfl,
    (PD.relabelDart_injective hf 0).comp (PD.relabelDart_injective he.2.1 r), hf.comp he.2.1,
    fun _ => rfl, fun b x => ?_, fun x => ?_, fun d => ?_, fun x => ?_⟩
  · exact (congrArg φ₁ (hsm₂ b x)).trans (hsm₁ b _)
  · exact (congrArg D.isOver (hφ₁def _)).trans ((hover _ _).trans (he.2.2.2.2 x.1 x.2))
  · rw [show (fun x => φ₁ (PD.relabelDart f₂ r x)) = φ₁ ∘ PD.relabelDart f₂ r from rfl,
      Set.range_comp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (Finset.mem_filter.1 ((hrange₂ y).1 hy)).2
      refine Finset.mem_filter.2 ⟨(hrange₁ _).1 ⟨y, rfl⟩, fun e he' => ?_⟩
      obtain ⟨z, hz⟩ := (hrange₁ e).2 (by rw [he']; exact (hrange₁ _).1 ⟨y, rfl⟩)
      subst hz
      exact (hmemT₁ z).1 (hy' z (hf (he' : f z.1 = f y.1)))
    · intro hd
      obtain ⟨hdL, hdT⟩ := Finset.mem_filter.1 hd
      obtain ⟨y, rfl⟩ := (hrange₁ d).2 hdL
      refine ⟨y, (hrange₂ y).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => ?_⟩), rfl⟩
      exact (hmemT₁ z).2 (hdT (φ₁ z) (congrArg f hz))
  · exact exists_iterate_trans (PD.relabelDart_injective hf 0) hπ₁ hret₁' hret₂ x

end Diagram.PD
