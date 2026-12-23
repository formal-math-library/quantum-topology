/-
The twist along a band which an involution turns over has a symmetric representative.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TwoEndedCylinder

/-!
# Twists along bands turned over by an involution

Let `τ` be an involution of a compact surface that maps a band to itself, exchanges its two sides,
fixes the point `0` of the core and moves the point `1 / 4`.  In a parameter of the core in which
`τ` is a reflection, the map that turns the core by half a turn and each side by the remaining
half, conjugate under `τ`, is a homeomorphism that commutes with `τ` and is homotopic to the twist.

## Main results

* `Canon.IsAnnularBand.continuous_extend`: maps of the annulus that are the identity near its ends.
* `Canon.IsAnnularBand.exists_commute_homotopic_twist`: the symmetric representative.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.IsAnnularBand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- A band has the period `(m, 0)`. -/
theorem apply_add_fst (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) (m : ℤ) :
    e (q + ((m : ℝ), 0)) = e q := by
  obtain ⟨x, s⟩ := q
  rw [Prod.mk_add_mk, add_zero, he.apply_add_int]

/-- A map of the strip that commutes with the translation acts on the band. -/
theorem extend_apply_self (he : IsAnnularBand (𝓡 2) e) {Φ : ℝ × ℝ → ℝ × ℝ}
    (hper : ∀ (q : ℝ × ℝ) (m : ℤ), Φ (q + ((m : ℝ), 0)) = Φ q + ((m : ℝ), 0)) (q : ℝ × ℝ) :
    extend e (e ∘ Φ) id (e q) = e (Φ q) :=
  (he.factorsThrough (g := e ∘ Φ) fun x s m => by
    show e (Φ (x + m, s)) = e (Φ (x, s))
    rw [show ((x + m, s) : ℝ × ℝ) = (x, s) + ((m : ℝ), 0) by simp, hper,
      he.apply_add_fst]).extend_apply _ q

variable [T2Space M]

/-- A continuous family of maps of the strip that commute with the translation and are
translations by integers far from the core gives a continuous family of maps of the surface. -/
theorem continuous_extend (he : IsAnnularBand (𝓡 2) e) {P : Type*} [TopologicalSpace P]
    {Φ : P → ℝ × ℝ → ℝ × ℝ} (hc : Continuous fun z : P × (ℝ × ℝ) => Φ z.1 z.2)
    (hper : ∀ r (q : ℝ × ℝ) (m : ℤ), Φ r (q + ((m : ℝ), 0)) = Φ r q + ((m : ℝ), 0)) {R : ℝ}
    (hfar : ∀ r (q : ℝ × ℝ), R < |q.2| → ∃ m : ℤ, Φ r q = q + ((m : ℝ), 0)) :
    Continuous fun z : P × M => extend e (e ∘ Φ z.1) id z.2 := by
  have hK : IsCompact (e '' (univ ×ˢ Icc (-R) R)) := by
    have : e '' (univ ×ˢ Icc (-R) R) = e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
      rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hs⟩, ?_⟩
      rw [← he.apply_add_int (Int.fract x) s ⌊x⌋, Int.fract_add_floor]
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
  refine continuous_iff_continuousAt.2 fun ⟨r, x⟩ => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have hopen : IsOpenMap (Prod.map id e : P × (ℝ × ℝ) → P × M) :=
      IsOpenMap.id.prodMap he.isLocalDiffeomorph.isOpenMap
    have h1 : Continuous fun z : P × (ℝ × ℝ) => extend e (e ∘ Φ z.1) id (e z.2) := by
      rw [show (fun z : P × (ℝ × ℝ) => extend e (e ∘ Φ z.1) id (e z.2)) =
        e ∘ fun z => Φ z.1 z.2 from funext fun z => he.extend_apply_self (hper z.1) z.2]
      exact he.contMDiff.continuous.comp hc
    intro W hW
    have h3 := hopen.image_mem_nhds ((h1.continuousAt (x := (r, q))).preimage_mem_nhds hW)
    refine mem_map.2 (mem_of_superset h3 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  · have hnhds : (univ ×ˢ (e '' (univ ×ˢ Icc (-R) R))ᶜ : Set (P × M)) ∈ 𝓝 (r, x) :=
      (isOpen_univ.prod hK.isClosed.isOpen_compl).mem_nhds
        ⟨trivial, fun h => hx (image_subset_range _ _ h)⟩
    refine continuousAt_snd.congr (mem_of_superset hnhds ?_)
    rintro ⟨r', y⟩ ⟨-, hy⟩
    by_cases hyr : y ∈ range e
    · obtain ⟨q, rfl⟩ := hyr
      have hq : R < |q.2| := not_le.1 fun h => hy ⟨q, ⟨trivial, abs_le.1 h⟩, rfl⟩
      obtain ⟨m, hm⟩ := hfar r' q hq
      show e q = extend e (e ∘ Φ r') id (e q)
      rw [he.extend_apply_self (hper r'), hm, he.apply_add_fst]
    · show y = extend e (e ∘ Φ r') id y
      rw [extend_apply' _ _ _ hyr]
      rfl

omit [T2Space M] in
/-- Two continuous maps into the strip with one image in the band differ by one translation. -/
theorem exists_int_eq_add (he : IsAnnularBand (𝓡 2) e) {f g : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ q, e (f q) = e (g q)) :
    ∃ m : ℤ, ∀ q, f q = g q + ((m : ℝ), 0) := by
  choose hsnd m hm using fun q => he.injective_mod (g q) (f q) (h q).symm
  have hcast : Continuous fun q => (m q : ℝ) := by
    have e1 : (fun q => (m q : ℝ)) = fun q => (f q).1 - (g q).1 := funext fun q => by
      rw [hm q]; ring
    rw [e1]
    fun_prop
  have hmc : Continuous m := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hcast
  refine ⟨m 0, fun q => Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add, hm q, PreconnectedSpace.constant inferInstance hmc (x := q) (y := 0)]
  · rw [Prod.snd_add, add_zero, hsnd q]

omit [T2Space M] in
/-- An involution that maps a band to itself, exchanges its sides, fixes the point `0` of the core
and moves the point `1 / 4` lifts to an involution of the strip that reverses the translation. -/
theorem exists_lift_involution (he : IsAnnularBand (𝓡 2) e) (τ : M ≃ₜ M)
    (hτ : ∀ x, τ (τ x) = x) (hrange : ∀ x ∈ range e, τ x ∈ range e)
    (hside : ∀ q q', τ (e q) = e q' → SignType.sign q'.2 = -SignType.sign q.2)
    (h0 : τ (e (0, 0)) = e (0, 0)) (hquarter : τ (e (1 / 4, 0)) ≠ e (1 / 4, 0)) :
    ∃ A : ℝ × ℝ → ℝ × ℝ, Continuous A ∧ (∀ q, e (A q) = τ (e q)) ∧ (∀ q, A (A q) = q) ∧
      (∀ (q : ℝ × ℝ) (m : ℤ), A (q + ((m : ℝ), 0)) = A q - ((m : ℝ), 0)) ∧
        ∀ q, SignType.sign (A q).2 = -SignType.sign q.2 := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hbr : ∀ q, τ (e q) ∈ range b := fun q => by
    obtain ⟨q', hq'⟩ := hrange _ ⟨q, rfl⟩
    exact ⟨_, (hbe q'.1 q'.2).trans hq'⟩
  let β : ℝ × ℝ → Circle × ℝ := fun q => hb.isEmbedding.toHomeomorph.symm ⟨τ (e q), hbr q⟩
  have hβ : ∀ q, b (β q) = τ (e q) := fun q =>
    congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply ⟨τ (e q), hbr q⟩)
  have hβc : Continuous β := hb.isEmbedding.toHomeomorph.symm.continuous.comp
    ((τ.continuous.comp he.contMDiff.continuous).subtype_mk _)
  obtain ⟨L, hL, hLβ⟩ := exists_continuous_circleExp_lift (hβc.fst)
  let A₀ : ℝ × ℝ → ℝ × ℝ := fun q => (L q / (2 * Real.pi), (β q).2)
  have hA₀ : ∀ q, e (A₀ q) = τ (e q) := fun q => by
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', hLβ, hβ]
  obtain ⟨h00, m₀, hm₀⟩ := he.injective_mod (0, 0) (A₀ (0, 0)) (h0.symm.trans (hA₀ _).symm)
  obtain ⟨A, hAc, hA, hA0⟩ : ∃ A : ℝ × ℝ → ℝ × ℝ,
      Continuous A ∧ (∀ q, e (A q) = τ (e q)) ∧ A 0 = 0 := by
    refine ⟨fun q => A₀ q + (((-m₀ : ℤ) : ℝ), 0), ?_, fun q => ?_, Prod.ext ?_ ?_⟩
    · show Continuous fun q => (L q / (2 * Real.pi), (β q).2) + (((-m₀ : ℤ) : ℝ), (0 : ℝ))
      fun_prop
    · rw [he.apply_add_fst, hA₀]
    · show (A₀ (0, 0)).1 + ((-m₀ : ℤ) : ℝ) = 0
      rw [hm₀]
      push_cast
      ring
    · show (A₀ (0, 0)).2 + (0 : ℝ) = 0
      rw [add_zero, ← h00]
  have hsign : ∀ q, SignType.sign (A q).2 = -SignType.sign q.2 := fun q => hside q _ (hA q).symm
  obtain ⟨k, hk⟩ := he.exists_int_eq_add (hAc.comp hAc) continuous_id fun q => by
    simp only [comp_apply, id, hA, hτ]
  have hAA : ∀ q, A (A q) = q := fun q => by
    have h1 := hk 0
    simp only [comp_apply, id, hA0, zero_add] at h1
    have h2 := hk q
    simp only [comp_apply, id, ← h1, add_zero] at h2
    exact h2
  obtain ⟨n, hn⟩ := he.exists_int_eq_add (f := fun q => A (q + (((1 : ℤ) : ℝ), 0))) (g := A)
    (by fun_prop) hAc fun q => by rw [hA, hA, he.apply_add_fst]
  have hnm : ∀ (q : ℝ × ℝ) (m : ℤ), A (q + ((m : ℝ), 0)) = A q + (((n * m : ℤ) : ℝ), 0) := by
    intro q m
    induction m with
    | zero => simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    | succ j ih =>
      rw [show q + ((((j : ℤ) + 1 : ℤ) : ℝ), (0 : ℝ)) =
        q + (((j : ℤ) : ℝ), 0) + (((1 : ℤ) : ℝ), 0) by simp [add_assoc], hn, ih, add_assoc]
      simp [mul_add]
    | pred j ih =>
      have := hn (q + (((-(j : ℤ) - 1 : ℤ) : ℝ), 0))
      rw [show q + (((-(j : ℤ) - 1 : ℤ) : ℝ), (0 : ℝ)) + (((1 : ℤ) : ℝ), 0) =
        q + (((-(j : ℤ) : ℤ) : ℝ), 0) by simp [add_assoc], ih] at this
      rw [eq_add_neg_of_add_eq this.symm, add_assoc]
      refine congrArg (A q + ·) (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.fst_neg]
        push_cast
        ring
      · simp
  have hval : ∀ m : ℤ, A ((m : ℝ), 0) = (((n * m : ℤ) : ℝ), 0) := fun m => by
    simpa [hA0] using hnm 0 m
  have hn2 : n * n = 1 := by
    have h1 := congrArg Prod.fst (hAA (((1 : ℤ) : ℝ), 0))
    rw [hval, hval] at h1
    simp only [mul_one] at h1
    exact_mod_cast h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hn2 with rfl | rfl
  · refine absurd ?_ hquarter
    have hcore : ∀ s, (A (s, 0)).2 = 0 := fun s => sign_eq_zero_iff.1 (by rw [hsign]; simp)
    let f : ℝ → ℝ := fun s => (A (s, 0)).1
    have hf : ∀ s, f (f s) = s := fun s => by
      have h2 : A (s, 0) = (f s, 0) := Prod.ext rfl (hcore s)
      have h3 := hAA (s, 0)
      rw [h2] at h3
      exact congrArg Prod.fst h3
    have hfc : Continuous f := by fun_prop
    have hmono : StrictMono f := (hfc.strictMono_of_inj (LeftInverse.injective hf)).resolve_right
      fun h => by
        have h1 := congrArg Prod.fst (hnm 0 1)
        simp only [zero_add, hA0] at h1
        have h2 : f 1 < f 0 := h (by norm_num)
        simp only [f, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hA0] at h2
        norm_num at h1
        rw [h1] at h2
        norm_num at h2
    have hid : f (1 / 4) = 1 / 4 := by
      rcases lt_trichotomy (f (1 / 4)) (1 / 4) with h | h | h
      · exact absurd (hmono h) (by rw [hf]; exact h.not_gt)
      · exact h
      · exact absurd (hmono h) (by rw [hf]; exact h.not_gt)
    rw [← hA, show A (1 / 4, 0) = (1 / 4, 0) from Prod.ext hid (hcore _)]
  · exact ⟨A, hAc, hA, hAA, fun q m => by rw [hnm, sub_eq_add_neg]; simp, hsign⟩

/-- **The symmetric representative.** The twist along a band which an involution turns over is
homotopic to a homeomorphism that commutes with the involution. -/
theorem exists_commute_homotopic_twist [CompactSpace M] (he : IsAnnularBand (𝓡 2) e)
    (τ : M ≃ₜ M) (hτ : ∀ x, τ (τ x) = x) (hrange : ∀ x ∈ range e, τ x ∈ range e)
    (hside : ∀ q q', τ (e q) = e q' → SignType.sign q'.2 = -SignType.sign q.2)
    (h0 : τ (e (0, 0)) = e (0, 0)) (hquarter : τ (e (1 / 4, 0)) ≠ e (1 / 4, 0)) :
    ∃ h : M ≃ₜ M, (∀ x, h (τ x) = τ (h x)) ∧
      ∃ hc : Continuous (Band.twist e 1),
        ContinuousMap.Homotopic (h : C(M, M)) ⟨Band.twist e 1, hc⟩ := by
  obtain ⟨A, hAc, hA, hAA, hAper, hsign⟩ := he.exists_lift_involution τ hτ hrange hside h0 hquarter
  have hcore : ∀ s, (A (s, 0)).2 = 0 := fun s => sign_eq_zero_iff.1 (by rw [hsign]; simp)
  -- a parameter of the core in which the involution is the reflection
  let β : ℝ → ℝ := fun s => (A (s, 0)).1
  have hβA : ∀ s, A (s, 0) = (β s, 0) := fun s => Prod.ext rfl (hcore s)
  have hββ : ∀ s, β (β s) = s := fun s => by
    have h3 := hAA (s, 0)
    rw [hβA, hβA] at h3
    exact congrArg Prod.fst h3
  have hβc : Continuous β := by fun_prop
  have hβper : ∀ s (m : ℤ), β (s + m) = β s - m := fun s m => by
    simpa [β] using congrArg Prod.fst (hAper (s, 0) m)
  have hanti : StrictAnti β := (hβc.strictMono_of_inj (LeftInverse.injective hββ)).resolve_left
    fun h => by
      have h1 : β 0 < β 1 := h zero_lt_one
      have h2 := hβper 0 1
      norm_num at h2
      linarith
  let u₀ : ℝ → ℝ := fun s => (s - β s) / 2
  have humono : StrictMono u₀ := fun a b hab => by
    have := hanti hab
    simp only [u₀]
    linarith
  have huper : ∀ s (m : ℤ), u₀ (s + m) = u₀ s + m := fun s m => by
    simp only [u₀, hβper]; ring
  have husurj : Surjective u₀ := fun y => by
    have h1 : ContinuousOn u₀ (univ : Set ℝ) := by fun_prop
    obtain ⟨a, ha⟩ := exists_int_lt (y - u₀ 0)
    obtain ⟨c, hc⟩ := exists_int_gt (y - u₀ 0)
    have hac : ((a : ℝ) : ℝ) ≤ c := (ha.trans hc).le
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hac (h1.mono (subset_univ _))
      (show y ∈ Icc (u₀ a) (u₀ c) by
        have h2 := huper 0 a; have h3 := huper 0 c
        rw [zero_add] at h2 h3
        constructor <;> linarith)
    exact ⟨x, hx⟩
  let u : ℝ ≃ₜ ℝ := (humono.orderIsoOfSurjective u₀ husurj).toHomeomorph
  have hu : ∀ s, u s = u₀ s := fun _ => rfl
  have huβ : ∀ s, u (β s) = -u s := fun s => by
    simp only [hu, u₀, hββ]; ring
  have huper' : ∀ y (m : ℤ), u.symm (y + m) = u.symm y + m := fun y m => by
    refine u.injective ?_
    rw [u.apply_symm_apply, hu, huper, ← hu, u.apply_symm_apply]
  have hβu : ∀ y, β (u.symm y) = u.symm (-y) := fun y =>
    u.injective (by rw [huβ, u.apply_symm_apply, u.apply_symm_apply])
  -- the half turns of the two sides
  let turn : ℝ → ℝ := fun t => (1 + min t 1) / 2
  let F : ℤ → ℝ × ℝ → ℝ × ℝ := fun n q => (u.symm (u q.1 + n * turn q.2), q.2)
  let Φ : ℤ → ℝ × ℝ → ℝ × ℝ := fun n q =>
    if 0 ≤ q.2 then F n q else A (F n (A q)) + ((n : ℝ), 0)
  have hFc : ∀ n, Continuous (F n) := fun n => by
    show Continuous fun q : ℝ × ℝ => (u.symm (u q.1 + n * ((1 + min q.2 1) / 2)), q.2)
    fun_prop
  have hFper : ∀ (n : ℤ) (q : ℝ × ℝ) (m : ℤ),
      F n (q + ((m : ℝ), 0)) = F n q + ((m : ℝ), 0) := fun n q m => by
    refine Prod.ext ?_ (by simp [F])
    show u.symm (u (q.1 + m) + n * turn (q.2 + 0)) = u.symm (u q.1 + n * turn q.2) + m
    rw [add_zero, hu, huper, ← hu, add_right_comm, huper']
  have hFper' : ∀ (n : ℤ) (q : ℝ × ℝ) (m : ℤ),
      F n (q - ((m : ℝ), 0)) = F n q - ((m : ℝ), 0) := fun n q m => by
    have h1 := hFper n (q - ((m : ℝ), 0)) m
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have hAper' : ∀ (q : ℝ × ℝ) (m : ℤ), A (q - ((m : ℝ), 0)) = A q + ((m : ℝ), 0) := fun q m => by
    have h1 := hAper (q - ((m : ℝ), 0)) m
    rw [sub_add_cancel] at h1
    exact (add_eq_of_eq_sub h1).symm
  have hneg : ∀ q : ℝ × ℝ, q.2 < 0 → 0 < (A q).2 := fun q h =>
    sign_eq_one_iff.1 (by rw [hsign, sign_neg h]; rfl)
  have hpos : ∀ q : ℝ × ℝ, 0 < q.2 → (A q).2 < 0 := fun q h =>
    sign_eq_neg_one_iff.1 (by rw [hsign, sign_pos h])
  have hAnonneg : ∀ q : ℝ × ℝ, q.2 ≤ 0 → 0 ≤ (A q).2 := fun q h => by
    rcases h.lt_or_eq with h | h
    · exact (hneg q h).le
    · rw [← show (q.1, 0) = q from Prod.ext rfl h.symm, hcore]
  have hAnonpos : ∀ q : ℝ × ℝ, 0 ≤ q.2 → (A q).2 ≤ 0 := fun q h => by
    rcases h.lt_or_eq with h | h
    · exact (hpos q h).le
    · rw [← show (q.1, 0) = q from Prod.ext rfl h, hcore]
  -- on the core the two formulas agree
  have hmid : ∀ (n : ℤ) (s : ℝ), F n (s, 0) = A (F n (A (s, 0))) + ((n : ℝ), 0) := fun n s => by
    have hFs : ∀ x, F n (x, 0) = (u.symm (u x + n * (1 / 2)), 0) := fun x => by simp [F, turn]
    rw [hβA, hFs, hFs, hβA, huβ, hβu, Prod.mk_add_mk, add_zero, ← huper']
    congr 2
    ring
  have hlow : ∀ (n : ℤ) (q : ℝ × ℝ), q.2 ≤ 0 → Φ n q = A (F n (A q)) + ((n : ℝ), 0) :=
    fun n q h => by
      rcases h.lt_or_eq with h | h
      · exact if_neg h.not_ge
      · rw [← show (q.1, 0) = q from Prod.ext rfl h.symm]
        exact (if_pos le_rfl).trans (hmid n q.1)
  have hup : ∀ (n : ℤ) (q : ℝ × ℝ), 0 ≤ q.2 → Φ n q = F n q := fun n q h => if_pos h
  have hΦc : ∀ n, Continuous (Φ n) := fun n => by
    refine continuous_if_le continuous_const continuous_snd (hFc n).continuousOn
      ((hAc.comp ((hFc n).comp hAc)).add continuous_const).continuousOn fun q h => ?_
    rw [← show (q.1, 0) = q from Prod.ext rfl h]
    exact hmid n q.1
  have hΦper : ∀ (n : ℤ) (q : ℝ × ℝ) (m : ℤ), Φ n (q + ((m : ℝ), 0)) = Φ n q + ((m : ℝ), 0) := by
    intro n q m
    by_cases h : 0 ≤ q.2
    · rw [hup n q h, hup n _ (by simpa using h), hFper]
    · rw [hlow n q (le_of_not_ge h), hlow n _ (by simpa using le_of_not_ge h), hAper, hFper',
        hAper']
      abel
  have hΦadd : ∀ (m n : ℤ) (q : ℝ × ℝ), Φ m (Φ n q) = Φ (m + n) q := fun m n q => by
    have hF : ∀ x, F m (F n x) = F (m + n) x := fun x => by
      simp only [F, u.apply_symm_apply]
      refine Prod.ext (congrArg u.symm ?_) rfl
      push_cast
      ring
    by_cases h : 0 ≤ q.2
    · rw [hup n q h, hup m _ (by simpa [F] using h), hup _ q h, hF]
    · have h1 : (A (F n (A q)) + ((n : ℝ), 0)).2 ≤ 0 := by
        simpa using hAnonpos (F n (A q)) (hAnonneg q (le_of_not_ge h))
      rw [hlow n q (le_of_not_ge h), hlow m _ h1, hlow _ q (le_of_not_ge h), hAper, hAA, hFper',
        hF, hAper', add_assoc]
      refine congrArg (A (F (m + n) (A q)) + ·) (Prod.ext ?_ (by simp))
      simp only [Prod.fst_add]
      push_cast
      ring
  have hΦ0 : ∀ q, Φ 0 q = q := fun q => by
    by_cases h : 0 ≤ q.2
    · simp [hup 0 q h, F]
    · simp [hlow 0 q (le_of_not_ge h), F, hAA, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  -- far from the core it is a translation
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℝ × ℝ, R < |q.2| → 1 < |(A q).2| := by
    have hcpt : IsCompact ((fun q => |(A q).2|) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    obtain ⟨R, hR⟩ := hcpt.bddAbove
    refine ⟨max R 1, le_max_right _ _, fun q hq => not_le.1 fun h => ?_⟩
    have h1 : A (A q + (((-⌊(A q).1⌋ : ℤ) : ℝ), 0)) = q - (((-⌊(A q).1⌋ : ℤ) : ℝ), 0) := by
      rw [hAper, hAA]
    have h2 := hR ⟨A q + (((-⌊(A q).1⌋ : ℤ) : ℝ), 0), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · simp only [h1, Prod.snd_sub, sub_zero] at h2
      exact absurd ((le_max_left R 1).trans_lt hq) h2.not_gt
    · simp [Int.floor_le]
    · simp; linarith [Int.lt_floor_add_one (A q).1]
    · simpa using abs_le.1 h
  have hfar : ∀ q : ℝ × ℝ, R < |q.2| →
      Φ 1 q = Band.shear 1 q ∧ ∃ m : ℤ, Band.shear 1 q = q + ((m : ℝ), 0) := by
    intro q hq
    have hturn : ∀ x : ℝ × ℝ, 1 ≤ x.2 → F 1 x = x + (((1 : ℤ) : ℝ), 0) := fun x hx => by
      refine Prod.ext ?_ (by simp [F])
      show u.symm (u x.1 + ((1 : ℤ) : ℝ) * ((1 + min x.2 1) / 2)) = x.1 + ((1 : ℤ) : ℝ)
      rw [min_eq_right hx, show ((1 : ℤ) : ℝ) * ((1 + 1) / 2) = ((1 : ℤ) : ℝ) by norm_num, huper',
        u.symm_apply_apply]
    rcases lt_or_ge q.2 0 with h | h
    · have h1 : 1 ≤ (A q).2 := by
        have := hR q hq
        rw [abs_of_pos (hneg q h)] at this
        exact this.le
      have h2 : q.2 + 1 / 2 ≤ 0 := by rw [abs_of_neg h] at hq; linarith
      have hsh : Band.shear 1 q = q := by
        rw [Band.shear, Band.step, Real.smoothTransition.zero_of_nonpos h2]
        simp
      refine ⟨?_, 0, by rw [hsh]; simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]⟩
      rw [hlow 1 q h.le, hturn _ h1, hAper, hAA, sub_add_cancel, hsh]
    · rw [abs_of_nonneg h] at hq
      have h2 : 1 ≤ q.2 + 1 / 2 := by linarith
      have hsh : Band.shear 1 q = q + (((1 : ℤ) : ℝ), 0) := by
        refine Prod.ext ?_ (by simp [Band.shear])
        simp only [Band.shear, Band.step, Real.smoothTransition.one_of_one_le h2]
        simp
      exact ⟨by rw [hup 1 q h, hturn _ (hR1.trans hq.le), hsh], 1, hsh⟩
  have hshear : ∀ (q : ℝ × ℝ) (m : ℤ),
      Band.shear 1 (q + ((m : ℝ), 0)) = Band.shear 1 q + ((m : ℝ), 0) := fun q m => by
    refine Prod.ext ?_ (by simp [Band.shear])
    simp [Band.shear]
    ring
  -- the homeomorphism
  have hinj : ∀ n m, n + m = 0 → ∀ x,
      extend e (e ∘ Φ n) id (extend e (e ∘ Φ m) id x) = x := fun n m h x => by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [he.extend_apply_self (hΦper m), he.extend_apply_self (hΦper n), hΦadd, h, hΦ0]
    · simp only [extend_apply' _ _ _ hx, id]
  have hcont : Continuous (extend e (e ∘ Φ 1) id) := by
    have h1 := he.continuous_extend (P := Unit) (Φ := fun _ => Φ 1) (R := R)
      ((hΦc 1).comp continuous_snd) (fun _ => hΦper 1)
      (fun _ q hq => (hfar q hq).2.imp fun m hm => (hfar q hq).1.trans hm)
    exact h1.comp (Continuous.prodMk_right ())
  let h : M ≃ₜ M := hcont.homeoOfEquivCompactToT2 (f :=
    { toFun := extend e (e ∘ Φ 1) id
      invFun := extend e (e ∘ Φ (-1)) id
      left_inv := hinj (-1) 1 rfl
      right_inv := hinj 1 (-1) rfl })
  refine ⟨h, fun x => ?_, ?_⟩
  · show extend e (e ∘ Φ 1) id (τ x) = τ (extend e (e ∘ Φ 1) id x)
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [he.extend_apply_self (hΦper 1), ← hA, ← hA, he.extend_apply_self (hΦper 1)]
      by_cases h : 0 ≤ q.2
      · rw [hlow 1 (A q) (hAnonpos q h), hup 1 q h, hAA, he.apply_add_fst]
      · rw [hup 1 (A q) (hAnonneg q (le_of_not_ge h)), hlow 1 q (le_of_not_ge h), hAper, hAA,
          sub_eq_add_neg, show -(((1 : ℤ) : ℝ), (0 : ℝ)) = (((-1 : ℤ) : ℝ), 0) by simp,
          he.apply_add_fst]
    · have hx' : τ x ∉ range e := fun h => hx (hτ x ▸ hrange _ h)
      simp only [extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', id]
  have hT : Band.twist e 1 = extend e (e ∘ Band.shear 1) id := rfl
  let G : I → ℝ × ℝ → ℝ × ℝ := fun r q => (1 - (r : ℝ)) • Φ 1 q + (r : ℝ) • Band.shear 1 q
  have hGc : Continuous fun z : I × (ℝ × ℝ) => G z.1 z.2 := by
    have := hΦc 1
    have := (Band.contDiff_shear 1).continuous
    fun_prop
  have hGper : ∀ (r : I) (q : ℝ × ℝ) (m : ℤ), G r (q + ((m : ℝ), 0)) = G r q + ((m : ℝ), 0) :=
    fun r q m => by simp only [G, hΦper, hshear, smul_add, sub_smul, one_smul]; abel
  have hGfar : ∀ (r : I) (q : ℝ × ℝ), R < |q.2| → ∃ m : ℤ, G r q = q + ((m : ℝ), 0) :=
    fun r q hq => by
      obtain ⟨h1, m, h2⟩ := hfar q hq
      exact ⟨m, by simp only [G, h1, ← add_smul, sub_add_cancel, one_smul, h2]⟩
  have hH : Continuous fun z : I × M => extend e (e ∘ G z.1) id z.2 :=
    he.continuous_extend hGc hGper hGfar
  have hG1 : G 1 = Band.shear 1 := funext fun q => by simp [G]
  have hG0 : G 0 = Φ 1 := funext fun q => by simp [G]
  refine ⟨?_, ⟨{ toFun := fun z => extend e (e ∘ G z.1) id z.2
                 continuous_toFun := hH
                 map_zero_left := fun x => ?_
                 map_one_left := fun x => ?_ }⟩⟩
  · rw [hT, ← hG1]
    exact hH.comp (Continuous.prodMk_right 1)
  · show extend e (e ∘ G 0) id x = h x
    rw [hG0]
    rfl
  · show extend e (e ∘ G 1) id x = Band.twist e 1 x
    rw [hG1, hT]

end Canon.IsAnnularBand
