/-
Moving the cuts of a circle in a representation of a conformal net.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleRep
import Canon.Lemmas.ConformalNet.MoveCut

/-!
# Moving cuts on the circle

A periodic increasing sequence of cuts divides the circle into arcs. Any two such sequences with
the same number of cuts are carried into each other by a unitary of the representation together
with preserving diffeomorphisms of the arcs: one cut is moved at a time by a diffeomorphism
supported between its two neighbours, which inner covariance implements, and the straight path
between two sequences of cuts stays increasing.

## Main results

* `ConformalNet.Net.CircleRep.exists_movesTo`: any cuts move to any others.
* `ConformalNet.Net.CircleRep.exists_movesTo_two`, `exists_movesTo_four`: two and four cuts.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable (C : CircleRep A)

/-- Translation by a multiple of four does not change the action. -/
theorem act_translate_int {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (k : ℤ)
    (f : Interval.Emb J K) (hf : ∀ t, (f t : ℝ) = t + 4 * (k : ℝ)) (x : (A.alg J).Elements) :
    C.act K hK (A.map f x) = C.act J hJ x := by
  induction k using Int.induction_on generalizing K with
  | zero => exact C.act_incl hJ hK f (fun t => by simpa using hf t) x
  | succ n ih =>
    let K' : Interval := ⟨K.lo - 4, K.hi - 4, by linarith [K.lt]⟩
    have hK' : K'.hi - K'.lo < 4 := by show K.hi - 4 - (K.lo - 4) < 4; linarith
    let g : Interval.Emb J K' := Interval.Emb.shift (4 * (n : ℝ))
      (by
        have h := (f ⟨J.lo, J.lo_mem⟩).2.1
        rw [hf] at h
        push_cast at h
        show K.lo - 4 ≤ _
        linarith)
      (by
        have h := (f ⟨J.hi, J.hi_mem⟩).2.2
        rw [hf] at h
        push_cast at h
        show _ ≤ K.hi - 4
        linarith)
    let s : Interval.Emb K' K := Interval.Emb.shift 4
      (by show K.lo ≤ K.lo - 4 + 4; linarith) (by show K.hi - 4 + 4 ≤ K.hi; linarith)
    rw [A.map_congr (f := f) (g := s.comp g) (fun t => by
        rw [hf]
        show _ = (t : ℝ) + 4 * (n : ℝ) + 4
        push_cast; ring) x, A.map_comp, C.act_translate hK' hK s (fun _ => rfl)]
    exact ih hK' g (fun t => by show (t : ℝ) + 4 * (n : ℝ) = _; simp)
  | pred n ih =>
    let K' : Interval := ⟨K.lo + 4, K.hi + 4, by linarith [K.lt]⟩
    have hK' : K'.hi - K'.lo < 4 := by show K.hi + 4 - (K.lo + 4) < 4; linarith
    let s : Interval.Emb K K' := Interval.Emb.shift 4 le_rfl le_rfl
    rw [← C.act_translate hK hK' s (fun _ => rfl), ← A.map_comp]
    exact ih hK' _ (fun t => by
      show (f t : ℝ) + 4 = _
      rw [hf]
      push_cast; ring)

/-- The unitary `V` carries the action of `J` to that of `J'` along a preserving diffeomorphism. -/
def MovesTo (V : unitary (C.space →L[ℂ] C.space)) (J J' : Interval) : Prop :=
  ∃ ψ : Interval.Emb J J', ψ.IsPreserving ∧ ψ.range = J'.carrier ∧
    ∀ hJ hJ' x, (V : C.space →L[ℂ] C.space) * C.act J hJ x * star (V : C.space →L[ℂ] C.space) =
      C.act J' hJ' (A.map ψ x)

/-- The identity carries an arc to itself. -/
theorem movesTo_one (J : Interval) : C.MovesTo 1 J J := by
  refine ⟨Interval.Emb.id J, Interval.Emb.isPreserving_id, ?_, fun hJ hJ' x => ?_⟩
  · exact Subtype.range_coe
  · rw [A.map_id]
    simp

variable {C}

/-- Moves compose. -/
theorem MovesTo.trans {V W : unitary (C.space →L[ℂ] C.space)} {J J' J'' : Interval}
    (hJ' : J'.hi - J'.lo < 4) (h : C.MovesTo V J J') (h' : C.MovesTo W J' J'') :
    C.MovesTo (W * V) J J'' := by
  obtain ⟨ψ, hψ, hψr, hψA⟩ := h
  obtain ⟨χ, hχ, hχr, hχA⟩ := h'
  refine ⟨χ.comp ψ, hχ.comp hψ, ?_, fun hJ hJ'' x => ?_⟩
  · refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (χ (ψ t)).2) fun y hy => ?_
    rw [← hχr] at hy
    obtain ⟨s, rfl⟩ := hy
    have hs : (s : ℝ) ∈ ψ.range := by rw [hψr]; exact s.2
    obtain ⟨t, ht⟩ := hs
    exact ⟨t, congrArg (fun u => (χ u : ℝ)) (Subtype.ext ht)⟩
  · rw [A.map_comp, ← hχA hJ' hJ'' (A.map ψ x), ← hψA hJ hJ' x, Submonoid.coe_mul, star_mul]
    simp only [mul_assoc]

/-- Moves are periodic. -/
theorem MovesTo.of_translate {V : unitary (C.space →L[ℂ] C.space)} {J J' L L' : Interval} (k : ℤ)
    (hlo : L.lo = J.lo + 4 * (k : ℝ)) (hhi : L.hi = J.hi + 4 * (k : ℝ))
    (hlo' : L'.lo = J'.lo + 4 * (k : ℝ)) (hhi' : L'.hi = J'.hi + 4 * (k : ℝ))
    (h : C.MovesTo V J J') : C.MovesTo V L L' := by
  obtain ⟨ψ, hψ, hψr, hψA⟩ := h
  let s : Interval.Emb L J := Interval.Emb.shift (-(4 * (k : ℝ))) (by linarith) (by linarith)
  let s' : Interval.Emb J' L' := Interval.Emb.shift (4 * (k : ℝ)) (by linarith) (by linarith)
  have hs : s.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
  have hs' : s'.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
  refine ⟨s'.comp (ψ.comp s), hs'.comp (hψ.comp hs), ?_, fun hL hL' x => ?_⟩
  · refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (s' (ψ (s t))).2) fun y hy => ?_
    have hy' : y - 4 * (k : ℝ) ∈ ψ.range := by
      rw [hψr]
      constructor <;> linarith [hy.1, hy.2]
    obtain ⟨t, ht⟩ := hy'
    refine ⟨⟨(t : ℝ) + 4 * (k : ℝ), ?_, ?_⟩, ?_⟩
    · linarith [t.2.1]
    · linarith [t.2.2]
    · have : s ⟨(t : ℝ) + 4 * (k : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩ = t :=
        Subtype.ext (show (t : ℝ) + 4 * (k : ℝ) + -(4 * (k : ℝ)) = t by ring)
      show (ψ (s _) : ℝ) + 4 * (k : ℝ) = y
      rw [this]
      linarith [show (ψ t : ℝ) = y - 4 * (k : ℝ) from ht]
  · have hJ : J.hi - J.lo < 4 := by linarith
    have hJ' : J'.hi - J'.lo < 4 := by linarith
    rw [A.map_comp, A.map_comp, C.act_translate_int hJ' hL' k s' (fun t => rfl),
      ← hψA hJ hJ' (A.map s x), C.act_translate_int hL hJ (-k) s (fun t => by
        show (t : ℝ) + -(4 * (k : ℝ)) = _
        push_cast; ring)]

variable (C)

/-- A diffeomorphism of a short interval that is implemented moves the arcs next to it. -/
theorem exists_unitary_move (hA : A.IsConformal) {K : Interval} (hK : K.hi - K.lo < 4) {b b' : ℝ}
    (hb : b ∈ Ioo K.lo K.hi) (hb' : b' ∈ Ioo K.lo K.hi) :
    ∃ V : unitary (C.space →L[ℂ] C.space),
      (∀ (J : Interval), K.hi ≤ J.lo → J.hi ≤ K.lo + 4 → C.MovesTo V J J) ∧
      (∀ (J J' : Interval), J.lo < K.lo → K.hi ≤ J.lo + 4 → J.hi = b → J'.lo = J.lo → J'.hi = b' →
        C.MovesTo V J J') ∧
      ∀ (J J' : Interval), K.hi < J.hi → J.hi ≤ K.lo + 4 → J.lo = b → J'.hi = J.hi → J'.lo = b' →
        C.MovesTo V J J' := by
  obtain ⟨F, φ, u, V, hF, hF', hmono, hFb, hFfix, hφF, hV, hVA⟩ :=
    hA.exists_implementing hb hb' (C.act K hK)
  have hV1 : (V : C.space →L[ℂ] C.space) * star (V : C.space →L[ℂ] C.space) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  have hfix : ∀ (L : Interval) (hL : L.hi - L.lo < 4), (L.hi ≤ K.lo ∧ K.hi ≤ L.lo + 4) ∨
      (K.hi ≤ L.lo ∧ L.hi ≤ K.lo + 4) → ∀ y,
        (V : C.space →L[ℂ] C.space) * C.act L hL y * star (V : C.space →L[ℂ] C.space) =
          C.act L hL y := by
    intro L hL h y
    have hc : Commute (V : C.space →L[ℂ] C.space) (C.act L hL y) := by
      rw [hV]
      rcases h with h | h
      · exact (C.act_comm hL hK h.1 h.2 y u).symm
      · exact C.act_comm hK hL h.1 h.2 u y
    rw [hc.eq, mul_assoc, hV1, mul_one]
  have hrange : ∀ (J J' : Interval) (ψ : Interval.Emb J J'), (∀ t, (ψ t : ℝ) = F t) →
      F J.lo = J'.lo → F J.hi = J'.hi → ψ.range = J'.carrier := by
    intro J J' ψ hψ h₁ h₂
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (ψ t).2) fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc J.lt.le hF.continuous.continuousOn
      (by rw [h₁, h₂]; exact hy)
    exact ⟨⟨t, ht⟩, hψ _⟩
  have hconj : ∀ (J : Interval) (hJ : J.hi - J.lo < 4),
      ∃ π : (A.alg J).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space), IsNormalMap (fun x => π x) ∧
        ∀ x, π x = (V : C.space →L[ℂ] C.space) * C.act J hJ x *
          star (V : C.space →L[ℂ] C.space) := fun J hJ => by
    obtain ⟨π, hn, hπ⟩ := A.exists_conjugated_rep (Interval.Emb.id J)
      Interval.Emb.isPreserving_id (C.act J hJ) (C.act_normal J hJ) (star V)
    exact ⟨π, hn, fun x => by rw [hπ, A.map_id, Unitary.coe_star, star_star]⟩
  refine ⟨V, fun J h₁ h₂ => ?_, fun J J' h₁ h₂ hJb hlo hhi => ?_,
    fun J J' h₁ h₂ hJb hhi hlo => ?_⟩
  · refine ⟨Interval.Emb.id J, Interval.Emb.isPreserving_id, Subtype.range_coe, fun hJ hJ' x => ?_⟩
    rw [A.map_id]
    exact hfix J hJ (.inr ⟨h₁, h₂⟩) x
  · have hm : ∀ t ∈ J.carrier, F t ∈ J'.carrier := fun t ht =>
      ⟨by rw [hlo, ← hFfix J.lo (.inl h₁.le)]; exact hmono.monotone ht.1,
        by rw [hhi, ← hFb]; exact hmono.monotone (hJb ▸ ht.2)⟩
    set ψ : Interval.Emb J J' := Interval.Emb.ofFun F hF (fun t _ => (hF' t).ne') hm
    refine ⟨ψ, fun s t h => hmono h, hrange J J' ψ (fun _ => rfl)
      (by rw [hFfix J.lo (.inl h₁.le), hlo]) (by rw [hJb, hFb, hhi]), fun hJ hJ' x => ?_⟩
    have hpJ : K.lo < J.hi := hJb ▸ hb.1
    let i₁ : Interval.Emb (J.initial h₁) J := Interval.Emb.incl (le_refl J.lo) hpJ.le
    let i₂ : Interval.Emb (J.final hpJ) J := Interval.Emb.incl h₁.le (le_refl J.hi)
    obtain ⟨π, hn, hπ⟩ := hconj J hJ
    rw [← hπ]
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext i₁ i₂ ?_ π
      ((C.act J' hJ').comp (A.mapHom ψ fun s t h => hmono h)) hn
      ((C.act_normal J' hJ').comp (A.normalMapHom ψ fun s t h => hmono h))
      (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le hpJ.le
    · have hL : (J.initial h₁).hi - (J.initial h₁).lo < 4 := by
        show K.lo - J.lo < 4
        linarith [K.lt]
      show π (A.map i₁ y) = C.act J' hJ' (A.map ψ (A.map i₁ y))
      rw [hπ, C.act_incl hL hJ i₁ (fun _ => rfl), hfix _ hL (.inl ⟨le_refl K.lo, h₂⟩), ← A.map_comp]
      exact (C.act_incl hL hJ' _ (fun t => hFfix t (.inl t.2.2)) y).symm
    · have hL : (J.final hpJ).hi - (J.final hpJ).lo < 4 := by
        show J.hi - K.lo < 4
        linarith
      let m : Interval.Emb (J.final hpJ) K :=
        Interval.Emb.incl (le_refl K.lo) (show J.hi ≤ K.hi from hJb ▸ hb.2.le)
      let M : Interval := ⟨K.lo, b', hb'.1⟩
      have hM : M.hi - M.lo < 4 := by show b' - K.lo < 4; linarith [hb'.2]
      have hmem : (φ.comp m).range ⊆ M.carrier := by
        rintro _ ⟨t, rfl⟩
        refine ⟨(φ (m t)).2.1, ?_⟩
        show (φ (m t) : ℝ) ≤ b'
        rw [hφF, ← hFb, ← hJb]
        exact hmono.monotone t.2.2
      let w := (φ.comp m).corestrict M hmem
      show π (A.map i₂ y) = C.act J' hJ' (A.map ψ (A.map i₂ y))
      rw [hπ, C.act_incl hL hJ i₂ (fun _ => rfl), ← C.act_incl hL hK m (fun _ => rfl), ← hVA,
        ← A.map_comp, ← A.map_comp,
        A.map_congr (f := ψ.comp i₂) (g := (Interval.Emb.incl (I := M) (J := J')
          (by rw [hlo]; exact h₁.le) (by rw [hhi])).comp w) (fun t => (hφF (m t)).symm) y,
        A.map_comp (Interval.Emb.incl _ _) w, C.act_incl hM hJ' _ (fun _ => rfl),
        ← C.act_incl hM hK (Interval.Emb.incl (I := M) (J := K) le_rfl hb'.2.le) (fun _ => rfl),
        ← A.map_comp]
      rfl
  · have hm : ∀ t ∈ J.carrier, F t ∈ J'.carrier := fun t ht =>
      ⟨by rw [hlo, ← hFb]; exact hmono.monotone (hJb ▸ ht.1),
        by rw [hhi, ← hFfix J.hi (.inr h₁.le)]; exact hmono.monotone ht.2⟩
    set ψ : Interval.Emb J J' := Interval.Emb.ofFun F hF (fun t _ => (hF' t).ne') hm
    refine ⟨ψ, fun s t h => hmono h, hrange J J' ψ (fun _ => rfl)
      (by rw [hJb, hFb, hlo]) (by rw [hFfix J.hi (.inr h₁.le), hhi]), fun hJ hJ' x => ?_⟩
    have hqJ : J.lo < K.hi := hJb ▸ hb.2
    let i₁ : Interval.Emb (J.initial hqJ) J := Interval.Emb.incl (le_refl J.lo) h₁.le
    let i₂ : Interval.Emb (J.final h₁) J := Interval.Emb.incl hqJ.le (le_refl J.hi)
    obtain ⟨π, hn, hπ⟩ := hconj J hJ
    rw [← hπ]
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext i₁ i₂ ?_ π
      ((C.act J' hJ').comp (A.mapHom ψ fun s t h => hmono h)) hn
      ((C.act_normal J' hJ').comp (A.normalMapHom ψ fun s t h => hmono h))
      (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc hqJ.le h₁.le
    · have hL : (J.initial hqJ).hi - (J.initial hqJ).lo < 4 := by
        show K.hi - J.lo < 4
        linarith
      let m : Interval.Emb (J.initial hqJ) K :=
        Interval.Emb.incl (show K.lo ≤ J.lo from hJb ▸ hb.1.le) (le_refl K.hi)
      let M : Interval := ⟨b', K.hi, hb'.2⟩
      have hM : M.hi - M.lo < 4 := by show K.hi - b' < 4; linarith [hb'.1]
      have hmem : (φ.comp m).range ⊆ M.carrier := by
        rintro _ ⟨t, rfl⟩
        refine ⟨?_, (φ (m t)).2.2⟩
        show b' ≤ (φ (m t) : ℝ)
        rw [hφF, ← hFb, ← hJb]
        exact hmono.monotone t.2.1
      let w := (φ.comp m).corestrict M hmem
      show π (A.map i₁ y) = C.act J' hJ' (A.map ψ (A.map i₁ y))
      rw [hπ, C.act_incl hL hJ i₁ (fun _ => rfl), ← C.act_incl hL hK m (fun _ => rfl), ← hVA,
        ← A.map_comp, ← A.map_comp,
        A.map_congr (f := ψ.comp i₁) (g := (Interval.Emb.incl (I := M) (J := J')
          (by rw [hlo]) (by rw [hhi]; exact h₁.le)).comp w) (fun t => (hφF (m t)).symm) y,
        A.map_comp (Interval.Emb.incl _ _) w, C.act_incl hM hJ' _ (fun _ => rfl),
        ← C.act_incl hM hK (Interval.Emb.incl (I := M) (J := K) hb'.1.le le_rfl) (fun _ => rfl),
        ← A.map_comp]
      rfl
    · have hL : (J.final h₁).hi - (J.final h₁).lo < 4 := by
        show J.hi - K.hi < 4
        linarith [K.lt]
      show π (A.map i₂ y) = C.act J' hJ' (A.map ψ (A.map i₂ y))
      rw [hπ, C.act_incl hL hJ i₂ (fun _ => rfl), hfix _ hL (.inr ⟨le_refl K.hi, h₂⟩), ← A.map_comp]
      exact (C.act_incl hL hJ' _ (fun t => hFfix t (.inr t.2.1)) y).symm

/-- The arc between two successive cuts. -/
def cutArc {c : ℤ → ℝ} (hc : StrictMono c) (i : ℤ) : Interval :=
  ⟨c i, c (i + 1), hc (lt_add_one i)⟩

/-- A periodic sequence is periodic by multiples. -/
theorem periodic_add_mul {n : ℕ} {c : ℤ → ℝ} (h : ∀ i, c (i + (n : ℤ)) = c i + 4) (i k : ℤ) :
    c (i + (n : ℤ) * k) = c i + 4 * (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + (n : ℤ) * ((k : ℤ) + 1) = i + (n : ℤ) * (k : ℤ) + (n : ℤ) by ring, h, ih]
    push_cast; ring
  | pred k ih =>
    have := h (i + (n : ℤ) * (-(k : ℤ) - 1))
    rw [show i + (n : ℤ) * (-(k : ℤ) - 1) + (n : ℤ) = i + (n : ℤ) * -(k : ℤ) by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- The arcs of at least two cuts are shorter than the circle. -/
theorem cutArc_length {n : ℕ} (hn : 2 ≤ n) {c : ℤ → ℝ} (hc : StrictMono c)
    (hp : ∀ i, c (i + (n : ℤ)) = c i + 4) (i : ℤ) :
    (cutArc hc i).hi - (cutArc hc i).lo < 4 := by
  show c (i + 1) - c i < 4
  linarith [hp i, hc (show i + 1 < i + (n : ℤ) by omega)]

/-- One cut moves between its two neighbours. -/
theorem exists_movesTo_step (hA : A.IsConformal) {n : ℕ} (hn : 2 ≤ n) {c c' : ℤ → ℝ}
    (hc : StrictMono c) (hc' : StrictMono c') (hp : ∀ i, c (i + (n : ℤ)) = c i + 4)
    (hp' : ∀ i, c' (i + (n : ℤ)) = c' i + 4) (r : ℤ)
    (heq : ∀ i, ¬ (n : ℤ) ∣ i - r → c' i = c i) :
    ∃ V : unitary (C.space →L[ℂ] C.space), ∀ i, C.MovesTo V (cutArc hc i) (cutArc hc' i) := by
  have hnd : ∀ z : ℤ, 0 < z → z < (n : ℤ) → ¬ (n : ℤ) ∣ z := fun z h₀ h₁ hdvd =>
    not_lt.2 (Int.le_of_dvd h₀ hdvd) h₁
  have e₁ : c' (r + 1) = c (r + 1) := heq _ (hnd _ (by omega) (by omega))
  have e₂ : c' (r - 1) = c (r - 1) := heq _ fun h => hnd 1 one_pos (by omega) (by
    rwa [show r - 1 - r = -1 by ring, Int.dvd_neg] at h)
  have hl : c (r - 1) < min (c r) (c' r) :=
    lt_min (hc (by omega)) (e₂ ▸ hc' (show r - 1 < r by omega))
  have hh : max (c r) (c' r) < c (r + 1) :=
    max_lt (hc (by omega)) (e₁ ▸ hc' (show r < r + 1 by omega))
  obtain ⟨p, hp₁, hp₂⟩ := exists_between hl
  obtain ⟨q, hq₁, hq₂⟩ := exists_between hh
  have hwin : c (r + 1) ≤ c (r - 1) + 4 := by
    rw [← hp]
    exact hc.monotone (by omega)
  let K : Interval := ⟨p, q, by linarith [min_le_left (c r) (c' r), le_max_left (c r) (c' r)]⟩
  have hK : K.hi - K.lo < 4 := by show q - p < 4; linarith
  obtain ⟨V, hfix, hright, hleft⟩ := C.exists_unitary_move hA hK (b := c r) (b' := c' r)
    ⟨hp₂.trans_le (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hq₁⟩
    ⟨hp₂.trans_le (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hq₁⟩
  refine ⟨V, fun i => ?_⟩
  obtain ⟨k, j, hj₀, hj₁, rfl⟩ : ∃ k j : ℤ, r - 1 ≤ j ∧ j < r - 1 + (n : ℤ) ∧
      i = j + (n : ℤ) * k := by
    refine ⟨(i - (r - 1)) / (n : ℤ), r - 1 + (i - (r - 1)) % (n : ℤ), ?_, ?_, ?_⟩
    · linarith [Int.emod_nonneg (i - (r - 1)) (show (n : ℤ) ≠ 0 by omega)]
    · linarith [Int.emod_lt_of_pos (i - (r - 1)) (show (0 : ℤ) < n by omega)]
    · linarith [Int.mul_ediv_add_emod (i - (r - 1)) (n : ℤ)]
  refine MovesTo.of_translate (J := cutArc hc j) (J' := cutArc hc' j) k
    (periodic_add_mul hp j k) ?_ (periodic_add_mul hp' j k) ?_ ?_
  · show c (j + (n : ℤ) * k + 1) = c (j + 1) + 4 * (k : ℝ)
    rw [← periodic_add_mul hp (j + 1) k]; congr 1; ring
  · show c' (j + (n : ℤ) * k + 1) = c' (j + 1) + 4 * (k : ℝ)
    rw [← periodic_add_mul hp' (j + 1) k]; congr 1; ring
  rcases (show j = r - 1 ∨ j = r ∨ r + 1 ≤ j by omega) with h | h | h
  · subst h
    refine hright _ _ hp₁ ?_ ?_ e₂ ?_
    · show q ≤ c (r - 1) + 4
      linarith
    · exact congrArg c (sub_add_cancel r 1)
    · exact congrArg c' (sub_add_cancel r 1)
  · subst h
    refine hleft _ _ hq₂ ?_ rfl e₁ rfl
    show c (j + 1) ≤ p + 4
    linarith
  · have a₁ : c' j = c j := heq _ (hnd _ (by omega) (by omega))
    have a₂ : c' (j + 1) = c (j + 1) := heq _ (hnd _ (by omega) (by omega))
    rw [show cutArc hc' j = cutArc hc j from Interval.ext a₁ a₂]
    refine hfix _ (hq₂.le.trans (hc.monotone h)) ?_
    show c (j + 1) ≤ p + 4
    have := hc.monotone (show j + 1 ≤ r - 1 + (n : ℤ) by omega)
    linarith [hp (r - 1)]

/-- Cuts that are closer than their gaps move to each other. -/
theorem exists_movesTo_near (hA : A.IsConformal) {n : ℕ} (hn : 2 ≤ n) {c c' : ℤ → ℝ}
    (hc : StrictMono c) (hc' : StrictMono c') (hp : ∀ i, c (i + (n : ℤ)) = c i + 4)
    (hp' : ∀ i, c' (i + (n : ℤ)) = c' i + 4) (h₁ : ∀ i, c' i < c (i + 1))
    (h₂ : ∀ i, c i < c' (i + 1)) :
    ∃ V : unitary (C.space →L[ℂ] C.space), ∀ i, C.MovesTo V (cutArc hc i) (cutArc hc' i) := by
  let d : ℕ → ℤ → ℝ := fun m i => if i % (n : ℤ) < (m : ℤ) then c' i else c i
  have hd : ∀ m, StrictMono (d m) := fun m => strictMono_int_of_lt_succ fun i => by
    simp only [d]
    split_ifs
    · exact hc' (lt_add_one i)
    · exact h₁ i
    · exact h₂ i
    · exact hc (lt_add_one i)
  have hdp : ∀ m i, d m (i + (n : ℤ)) = d m i + 4 := fun m i => by
    simp only [d, Int.add_emod_right]
    split_ifs
    · exact hp' i
    · exact hp i
  have hd0 : d 0 = c := funext fun i => if_neg (not_lt.2 (Int.emod_nonneg i (by omega)))
  have hdn : d n = c' := funext fun i => if_pos (Int.emod_lt_of_pos i (by omega))
  suffices key : ∀ m ≤ n, ∃ V : unitary (C.space →L[ℂ] C.space),
      ∀ i, C.MovesTo V (cutArc hc i) (cutArc (hd m) i) by
    obtain ⟨V, hV⟩ := key n le_rfl
    refine ⟨V, fun i => ?_⟩
    rw [show cutArc hc' i = cutArc (hd n) i from Interval.ext (congrFun hdn i).symm
      (congrFun hdn (i + 1)).symm]
    exact hV i
  intro m
  induction m with
  | zero =>
    refine fun _ => ⟨1, fun i => ?_⟩
    rw [show cutArc (hd 0) i = cutArc hc i from Interval.ext (congrFun hd0 i)
      (congrFun hd0 (i + 1))]
    exact C.movesTo_one _
  | succ m ih =>
    intro hm
    obtain ⟨V, hV⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨W, hW⟩ := C.exists_movesTo_step hA hn (hd m) (hd (m + 1)) (hdp m) (hdp (m + 1))
      (m : ℤ) fun i hi => by
        have hne : i % (n : ℤ) ≠ (m : ℤ) := fun h => hi
          ⟨i / (n : ℤ), by linarith [Int.mul_ediv_add_emod i (n : ℤ)]⟩
        simp only [d]
        push_cast
        split_ifs <;> first | rfl | omega
    exact ⟨W * V, fun i => (hV i).trans (cutArc_length hn (hd m) (hdp m) i) (hW i)⟩

/-- A positive gap and a bound for the distance of two periodic sequences. -/
theorem exists_gap_bound {n : ℕ} (hn : 2 ≤ n) {c c' : ℤ → ℝ} (hc : StrictMono c)
    (hc' : StrictMono c') (hp : ∀ i, c (i + (n : ℤ)) = c i + 4)
    (hp' : ∀ i, c' (i + (n : ℤ)) = c' i + 4) :
    ∃ δ > (0 : ℝ), ∃ D : ℝ, ∀ i, δ ≤ c (i + 1) - c i ∧ δ ≤ c' (i + 1) - c' i ∧
      |c' i - c i| ≤ D := by
  let g : ℕ → ℝ := fun l =>
    min (c ((l : ℤ) + 1) - c (l : ℤ)) (c' ((l : ℤ) + 1) - c' (l : ℤ))
  obtain ⟨l₀, hl₀, hmin⟩ := (Finset.range n).exists_min_image g ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨l₁, hl₁, hmax⟩ := (Finset.range n).exists_max_image
    (fun l : ℕ => |c' (l : ℤ) - c (l : ℤ)|) ⟨0, Finset.mem_range.2 (by omega)⟩
  refine ⟨g l₀, lt_min (sub_pos.2 (hc (lt_add_one _))) (sub_pos.2 (hc' (lt_add_one _))),
    |c' (l₁ : ℤ) - c (l₁ : ℤ)|,
    fun i => ?_⟩
  obtain ⟨k, l, hl, rfl⟩ : ∃ (k : ℤ) (l : ℕ), l < n ∧ i = (l : ℤ) + (n : ℤ) * k := by
    have h₀ := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
    have h₁ := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
    refine ⟨i / (n : ℤ), (i % (n : ℤ)).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h₀, Int.emod_add_mul_ediv]
  rw [show (l : ℤ) + (n : ℤ) * k + 1 = (l : ℤ) + 1 + (n : ℤ) * k by ring,
    periodic_add_mul hp, periodic_add_mul hp', periodic_add_mul hp, periodic_add_mul hp']
  refine ⟨?_, ?_, ?_⟩
  · linarith [hmin l (Finset.mem_range.2 hl),
      min_le_left (c ((l : ℤ) + 1) - c (l : ℤ)) (c' ((l : ℤ) + 1) - c' (l : ℤ))]
  · linarith [hmin l (Finset.mem_range.2 hl),
      min_le_right (c ((l : ℤ) + 1) - c (l : ℤ)) (c' ((l : ℤ) + 1) - c' (l : ℤ))]
  · rw [add_sub_add_right_eq_sub]
    exact hmax l (Finset.mem_range.2 hl)

/-- **Any two periodic sequences of equally many cuts move to each other.** -/
theorem exists_movesTo (hA : A.IsConformal) {n : ℕ} (hn : 2 ≤ n) {c c' : ℤ → ℝ}
    (hc : StrictMono c) (hc' : StrictMono c') (hp : ∀ i, c (i + (n : ℤ)) = c i + 4)
    (hp' : ∀ i, c' (i + (n : ℤ)) = c' i + 4) :
    ∃ V : unitary (C.space →L[ℂ] C.space), ∀ i, C.MovesTo V (cutArc hc i) (cutArc hc' i) := by
  obtain ⟨δ, hδ, D, hbound⟩ := exists_gap_bound hn hc hc' hp hp'
  obtain ⟨N, hN⟩ := exists_nat_gt (D / δ)
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hD : D / ((N : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hN']
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  let e : ℕ → ℤ → ℝ := fun m i => c i + (m : ℝ) / ((N : ℝ) + 1) * (c' i - c i)
  have hgap : ∀ m, m ≤ N + 1 → ∀ i, δ ≤ e m (i + 1) - e m i := fun m hm i => by
    have ht₀ : (0 : ℝ) ≤ (m : ℝ) / ((N : ℝ) + 1) := by positivity
    have ht₁ : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN']
      exact_mod_cast hm
    simp only [e]
    nlinarith [(hbound i).1, (hbound i).2.1]
  have hmono : ∀ m, m ≤ N + 1 → StrictMono (e m) := fun m hm =>
    strictMono_int_of_lt_succ fun i => by linarith [hgap m hm i]
  have hper : ∀ m i, e m (i + (n : ℤ)) = e m i + 4 := fun m i => by
    simp only [e, hp, hp']; ring
  suffices key : ∀ m, ∀ hm : m ≤ N + 1, ∃ V : unitary (C.space →L[ℂ] C.space),
      ∀ i, C.MovesTo V (cutArc hc i) (cutArc (hmono m hm) i) by
    obtain ⟨V, hV⟩ := key (N + 1) le_rfl
    refine ⟨V, fun i => ?_⟩
    have he : ∀ i, c' i = e (N + 1) i := fun i => by
      simp only [e]
      push_cast
      rw [div_self hN'.ne']; ring
    rw [show cutArc hc' i = cutArc (hmono (N + 1) le_rfl) i from Interval.ext (he i) (he (i + 1))]
    exact hV i
  intro m
  induction m with
  | zero =>
    refine fun hm => ⟨1, fun i => ?_⟩
    rw [show cutArc (hmono 0 hm) i = cutArc hc i from
      Interval.ext (by simp [cutArc, e]) (by simp [cutArc, e])]
    exact C.movesTo_one _
  | succ m ih =>
    intro hm
    obtain ⟨V, hV⟩ := ih (Nat.le_of_succ_le hm)
    have hstep : ∀ i, |e (m + 1) i - e m i| < δ := fun i => by
      have he : e (m + 1) i - e m i = (c' i - c i) / ((N : ℝ) + 1) := by
        simp only [e]; push_cast; field_simp; ring
      rw [he, abs_div, abs_of_pos hN']
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hbound i).2.2 hN'.le) hD
    obtain ⟨W, hW⟩ := C.exists_movesTo_near hA hn (hmono m (Nat.le_of_succ_le hm)) (hmono (m + 1) hm)
      (hper m) (hper (m + 1))
      (fun i => by linarith [hgap m (Nat.le_of_succ_le hm) i, (abs_lt.1 (hstep i)).2])
      (fun i => by linarith [hgap (m + 1) hm i, (abs_lt.1 (hstep i)).1])
    exact ⟨W * V, fun i => (hV i).trans (cutArc_length hn _ (hper m) i) (hW i)⟩

/-- The periodic sequence through given cuts. -/
def periodicCuts {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : ℤ) : ℝ :=
  v ⟨(i % (n : ℤ)).toNat, by
      have := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
      omega⟩ +
    4 * ((i / (n : ℤ) : ℤ) : ℝ)

/-- The sequence through given cuts is periodic. -/
theorem periodicCuts_add {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : ℤ) :
    periodicCuts hn v (i + (n : ℤ)) = periodicCuts hn v i + 4 := by
  simp only [periodicCuts, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (n : ℤ)),
    Int.ediv_self (show (n : ℤ) ≠ 0 by omega)]
  push_cast; ring

/-- The sequence through two cuts increases. -/
theorem strictMono_periodicCuts_two {a b : ℝ} (hab : a < b) (hba : b < a + 4) :
    StrictMono (periodicCuts two_pos ![a, b]) := strictMono_int_of_lt_succ fun i => by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · simp only [periodicCuts, Nat.cast_ofNat, show (2 * k : ℤ) % 2 = 0 by omega,
      show (2 * k + 1 : ℤ) % 2 = 1 by omega, show (2 * k : ℤ) / 2 = k by omega,
      show (2 * k + 1 : ℤ) / 2 = k by omega]
    simpa using hab
  · simp only [periodicCuts, Nat.cast_ofNat, show (2 * k + 1 : ℤ) % 2 = 1 by omega,
      show (2 * k + 1 + 1 : ℤ) % 2 = 0 by omega, show (2 * k + 1 : ℤ) / 2 = k by omega,
      show (2 * k + 1 + 1 : ℤ) / 2 = k + 1 by omega]
    push_cast
    simp
    linarith

/-- The sequence through four cuts increases. -/
theorem strictMono_periodicCuts_four {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 4) : StrictMono (periodicCuts four_pos ![a, b, c, d]) :=
  strictMono_int_of_lt_succ fun i => by
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
        ∃ k : ℤ, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 :=
      ⟨i / 4, by omega⟩
    · simp only [periodicCuts, Nat.cast_ofNat, show (4 * k : ℤ) % 4 = 0 by omega,
        show (4 * k + 1 : ℤ) % 4 = 1 by omega, show (4 * k : ℤ) / 4 = k by omega,
        show (4 * k + 1 : ℤ) / 4 = k by omega]
      simpa using hab
    · simp only [periodicCuts, Nat.cast_ofNat, show (4 * k + 1 : ℤ) % 4 = 1 by omega,
        show (4 * k + 1 + 1 : ℤ) % 4 = 2 by omega, show (4 * k + 1 : ℤ) / 4 = k by omega,
        show (4 * k + 1 + 1 : ℤ) / 4 = k by omega]
      simpa using hbc
    · simp only [periodicCuts, Nat.cast_ofNat, show (4 * k + 2 : ℤ) % 4 = 2 by omega,
        show (4 * k + 2 + 1 : ℤ) % 4 = 3 by omega, show (4 * k + 2 : ℤ) / 4 = k by omega,
        show (4 * k + 2 + 1 : ℤ) / 4 = k by omega]
      simpa using hcd
    · simp only [periodicCuts, Nat.cast_ofNat, show (4 * k + 3 : ℤ) % 4 = 3 by omega,
        show (4 * k + 3 + 1 : ℤ) % 4 = 0 by omega, show (4 * k + 3 : ℤ) / 4 = k by omega,
        show (4 * k + 3 + 1 : ℤ) / 4 = k + 1 by omega]
      push_cast
      simp
      linarith

/-- Two arcs that cover the circle are carried to any other two. -/
theorem exists_movesTo_two (hA : A.IsConformal) {a b a' b' : ℝ} (hab : a < b) (hba : b < a + 4)
    (hab' : a' < b') (hba' : b' < a' + 4) :
    ∃ V : unitary (C.space →L[ℂ] C.space), C.MovesTo V ⟨a, b, hab⟩ ⟨a', b', hab'⟩ ∧
      C.MovesTo V ⟨b, a + 4, hba⟩ ⟨b', a' + 4, hba'⟩ := by
  obtain ⟨V, hV⟩ := C.exists_movesTo hA le_rfl (strictMono_periodicCuts_two hab hba)
    (strictMono_periodicCuts_two hab' hba') (periodicCuts_add _ _) (periodicCuts_add _ _)
  refine ⟨V, ?_, ?_⟩
  · convert hV 0 using 1 <;> ext <;> norm_num [cutArc, periodicCuts]
  · convert hV 1 using 1 <;> ext <;> norm_num [cutArc, periodicCuts]

/-- Four arcs that cover the circle are carried to any other four. -/
theorem exists_movesTo_four (hA : A.IsConformal) {a b c d a' b' c' d' : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hda : d < a + 4) (hab' : a' < b') (hbc' : b' < c')
    (hcd' : c' < d') (hda' : d' < a' + 4) :
    ∃ V : unitary (C.space →L[ℂ] C.space), C.MovesTo V ⟨a, b, hab⟩ ⟨a', b', hab'⟩ ∧
      C.MovesTo V ⟨b, c, hbc⟩ ⟨b', c', hbc'⟩ ∧ C.MovesTo V ⟨c, d, hcd⟩ ⟨c', d', hcd'⟩ ∧
      C.MovesTo V ⟨d, a + 4, hda⟩ ⟨d', a' + 4, hda'⟩ := by
  obtain ⟨V, hV⟩ := C.exists_movesTo hA (show 2 ≤ 4 by norm_num)
    (strictMono_periodicCuts_four hab hbc hcd hda)
    (strictMono_periodicCuts_four hab' hbc' hcd' hda') (periodicCuts_add _ _) (periodicCuts_add _ _)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · convert hV 0 using 1 <;> ext <;> norm_num [cutArc, periodicCuts]
  · convert hV 1 using 1 <;> ext <;> norm_num [cutArc, periodicCuts] <;> rfl
  · convert hV 2 using 1 <;> ext <;> norm_num [cutArc, periodicCuts] <;> rfl
  · convert hV 3 using 1 <;> ext <;> norm_num [cutArc, periodicCuts] <;> rfl

end CircleRep

end Net

end ConformalNet
