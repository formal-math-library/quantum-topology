/-
Frames along the punctured strip of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrames

/-!
# Frames with three boundary conditions

A smooth field of idempotents on the strip that is constant at both ends and near the origin, with
subspaces preserved along the right edge and along the two halves of the left one, has a frame on
the strip without the origin which carries the three subspaces to the real vectors, does not
depend on the time far out, and near the origin depends only on a given function that is one on
the lower and zero on the upper part of the left edge.  At one of the two ends it is prescribed.

## Main definitions

* `FloerAnalysis.IsTriangleFrame`: the properties of the frame.

## Main results

* `FloerAnalysis.exists_triangleFrame`: a frame prescribed at the upper end.
* `FloerAnalysis.exists_triangleFrame_bottom`: a frame prescribed at the lower end.
-/

open Set Filter Metric
open scoped ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A frame `Λ` on the open set `Ω` around the punctured strip for the field `N` that is `Pv` high
up, `Px` low down and `Py` near the origin: injective on the fixed vectors, also a little off the
strip at the three ends, static beyond `R + 1` and depending only on `κ` within `ε` of the origin,
and carrying the three subspaces to the real vectors along the three edges. -/
structure IsTriangleFrame (N : ℝ × ℝ → V →L[ℝ] V) (Px Py Pv : V →L[ℝ] V)
    (Wα Wβ Wγ : Submodule ℝ V) (κ : ℝ × ℝ → ℝ) (R δ ε : ℝ) (Ω : Set (ℝ × ℝ))
    (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) : Prop where
  delta_pos : 0 < δ
  eps_pos : 0 < ε
  isOpen : IsOpen Ω
  subset_domain : triangleStrip ⊆ Ω
  mem_of_far : ∀ p : ℝ × ℝ, R < |p.2| → p ∈ Ω
  contDiffOn : ContDiffOn ℝ ∞ Λ Ω
  injective : ∀ p ∈ triangleStrip, ∀ v, N p v = v → Λ p v = 0 → v = 0
  static_pos : ∀ s t t' : ℝ, R + 1 ≤ t → R + 1 ≤ t' → Λ (s, t) = Λ (s, t')
  static_neg : ∀ s t t' : ℝ, t ≤ -(R + 1) → t' ≤ -(R + 1) → Λ (s, t) = Λ (s, t')
  injective_pos : ∀ s ∈ Ioo (-δ) (1 + δ), ∀ t, R + 1 ≤ t →
    ∀ v, Pv v = v → Λ (s, t) v = 0 → v = 0
  injective_neg : ∀ s ∈ Ioo (-δ) (1 + δ), ∀ t, t ≤ -(R + 1) →
    ∀ v, Px v = v → Λ (s, t) v = 0 → v = 0
  injective_zero : ∀ p : ℝ × ℝ, ‖p‖ < ε → ∀ v, Py v = v → Λ p v = 0 → v = 0
  static_zero : ∀ p q : ℝ × ℝ, ‖p‖ < ε → ‖q‖ < ε → κ p = κ q → Λ p = Λ q
  mapsTo_one : ∀ t, MapsTo (Λ (1, t)) Wα (CR.realSubspace d)
  mapsTo_lower : ∀ t < (0 : ℝ), MapsTo (Λ (0, t)) Wβ (CR.realSubspace d)
  mapsTo_upper : ∀ t : ℝ, 0 < t → MapsTo (Λ (0, t)) Wγ (CR.realSubspace d)

/-- The reflection in `t` of a point of the punctured strip lies there. -/
theorem reflect_mem_triangleStrip {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ((p.1, -p.2) : ℝ × ℝ) ∈ triangleStrip := by
  refine ⟨⟨hp.1.1, mem_univ _⟩, fun h => hp.2 ?_⟩
  simpa [Prod.ext_iff] using h

/-- The reflection in `t` does not change the norm. -/
theorem norm_reflect (p : ℝ × ℝ) : ‖((p.1, -p.2) : ℝ × ℝ)‖ = ‖p‖ := by
  simp [Prod.norm_def]

variable {N : ℝ × ℝ → V →L[ℝ] V} {Px Py Pv : V →L[ℝ] V} {Wα Wβ Wγ : Submodule ℝ V}
  {κ : ℝ × ℝ → ℝ} {R : ℝ}

/-- A frame read with the time reversed. -/
theorem IsTriangleFrame.reflect {δ ε : ℝ} {Ω : Set (ℝ × ℝ)}
    {Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)}
    (h : IsTriangleFrame N Px Py Pv Wα Wβ Wγ κ R δ ε Ω Λ) :
    IsTriangleFrame (fun p => N (p.1, -p.2)) Pv Py Px Wα Wγ Wβ (fun p => 1 - κ (p.1, -p.2))
      R δ ε ((fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' Ω) (fun p => Λ (p.1, -p.2)) where
  delta_pos := h.delta_pos
  eps_pos := h.eps_pos
  isOpen := h.isOpen.preimage (by fun_prop)
  subset_domain := fun _ hp => h.subset_domain (reflect_mem_triangleStrip hp)
  mem_of_far := fun p hp => h.mem_of_far (p.1, -p.2) (by simpa using hp)
  contDiffOn := h.contDiffOn.comp
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun _ hp => hp
  injective := fun _ hp => h.injective _ (reflect_mem_triangleStrip hp)
  static_pos := fun s t t' ht ht' => h.static_neg s (-t) (-t') (by linarith) (by linarith)
  static_neg := fun s t t' ht ht' => h.static_pos s (-t) (-t') (by linarith) (by linarith)
  injective_pos := fun s hs t ht => h.injective_neg s hs (-t) (by linarith)
  injective_neg := fun s hs t ht => h.injective_pos s hs (-t) (by linarith)
  injective_zero := fun p hp => h.injective_zero _ (by rwa [norm_reflect])
  static_zero := fun p q hp hq he => h.static_zero _ _ (by rwa [norm_reflect])
    (by rwa [norm_reflect]) (sub_right_injective he)
  mapsTo_one := fun t => h.mapsTo_one (-t)
  mapsTo_lower := fun t ht => h.mapsTo_upper (-t) (neg_pos.2 ht)
  mapsTo_upper := fun t ht => h.mapsTo_lower (-t) (neg_lt_zero.2 ht)

variable [FiniteDimensional ℝ V]

/-- **A frame along a triangle.**  For a smooth field `N` of idempotents on the strip that is `Pv`
from `R` on, `Px` up to `-R` and `Py` near the origin, preserves `Wα` on the right edge and `Wβ`,
`Wγ` on the lower and upper half of the left one, and for `L` injective on the fixed vectors of
`Pv` carrying `Wα`, `Wγ` to the real vectors there is a frame that is `L` beyond `R + 1`.  Near
the origin `Wγ` must contain a fixed copy of `ℝ^d` and `Wβ` meet it only in zero. -/
theorem exists_triangleFrame {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOsub : triangleStrip ⊆ O)
    (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) (hR : 1 ≤ R) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ p ∈ strip, R ≤ p.2 → N p = Pv) (hneg : ∀ p ∈ strip, p.2 ≤ -R → N p = Px)
    (hzero : ∀ p ∈ strip, ‖p‖ < r → N p = Py)
    (hWα : ∀ t, MapsTo (N (1, t)) Wα Wα) (hWβ : ∀ t ≤ 0, MapsTo (N (0, t)) Wβ Wβ)
    (hWγ : ∀ t : ℝ, 0 ≤ t → MapsTo (N (0, t)) Wγ Wγ)
    {L : ℝ → V →L[ℝ] (Fin d → ℂ)} (hL : ContDiff ℝ ∞ L)
    (hLinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Pv v = v → L s v = 0 → v = 0)
    (hLα : MapsTo (L 1) Wα (CR.realSubspace d)) (hLγ : MapsTo (L 0) Wγ (CR.realSubspace d))
    {j : (Fin d → ℝ) →ₗ[ℝ] V} (hj : Function.Injective j)
    (hjγ : ∀ a, j a ∈ Wγ ∧ Py (j a) = j a)
    (hβγ : ∀ v ∈ Wβ, v ∈ Wγ → Py v = v → v = 0) :
    ∃ (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (δ ε : ℝ), ε ≤ r ∧
      IsTriangleFrame N Px Py Pv Wα Wβ Wγ κ R δ ε Ω Λ ∧
      ∀ s t : ℝ, R + 1 ≤ t → Λ (s, t) = (L s).comp Pv := by
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ strip :=
    fun hs t => ⟨hs, mem_univ _⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hR0 : 0 ≤ R := by linarith
  set cl := GLUA.clampTime R
  have c₁ : ∀ t, |t| ≤ R → cl t = t := fun t => (GLUA.clampTime_eq hR0).1
  have c₂ : ∀ t, R ≤ t → cl t ∈ Icc R (R + 1) := fun t => (GLUA.clampTime_eq hR0).2.1
  have c₄ : ∀ t, t ≤ -R → cl t ∈ Icc (-R - 1) (-R) := fun t => (GLUA.clampTime_eq hR0).2.2.2.1
  have hclN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N (s, cl t) = N (s, t) := fun s hs t => by
    rcases le_or_gt R t with h | h
    · rw [hpos (s, t) (hmem hs t) h, hpos (s, cl t) (hmem hs _) (c₂ t h).1]
    rcases le_or_gt t (-R) with h' | h'
    · rw [hneg (s, t) (hmem hs t) h', hneg (s, cl t) (hmem hs _) (c₄ t h').2]
    · rw [c₁ t (abs_le.2 ⟨h'.le, h.le⟩)]
  have hclI : ∀ t, -1 ≤ t → cl t ∈ Icc (-1 : ℝ) (R + 2) := fun t ht => by
    rcases le_total R t with h | h
    · exact ⟨by linarith [(c₂ t h).1], by linarith [(c₂ t h).2]⟩
    · rw [c₁ t (abs_le.2 ⟨by linarith, h⟩)]; exact ⟨ht, by linarith⟩
  have hcl0 : ∀ t, 0 ≤ t → 0 ≤ cl t := fun t ht => by
    rcases le_total R t with h | h
    · linarith [(c₂ t h).1]
    · rw [c₁ t (abs_le.2 ⟨by linarith, h⟩)]; exact ht
  have hclJ : ∀ t ≤ 0, cl t ∈ Icc (-(R + 2)) 0 := fun t ht => by
    rcases le_total t (-R) with h | h
    · exact ⟨by linarith [(c₄ t h).1], by linarith [(c₄ t h).2]⟩
    · rw [c₁ t (abs_le.2 ⟨h, by linarith⟩)]; exact ⟨by linarith, ht⟩
  -- the upper part
  obtain ⟨U, hUs, hUpos, -, hUinj', hUmaps, hUN, hUfix⟩ :=
    exists_static_frame hN hid hR0 hclN (a := -1) (b := R + 2) hL fun s hs v hv =>
      hLinj s hs v (by rwa [hpos (s, R + 2) (hmem hs _) (show R ≤ R + 2 by linarith)] at hv)
  have hUinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, -1 ≤ t → ∀ v, N (s, t) v = v → U (s, t) v = 0 → v = 0 :=
    fun s hs t ht => hUinj' s hs t (hclI t ht)
  have hUα : ∀ t, MapsTo (U (1, t)) Wα (CR.realSubspace d) := fun t =>
    hUmaps 1 h1 t (Wα : Set V) (CR.realSubspace d : Set (Fin d → ℂ)) (fun t' _ => hWα t') hLα
  have hUγ : ∀ t, 0 ≤ t → MapsTo (U (0, t)) Wγ (CR.realSubspace d) := fun t ht =>
    hUmaps 0 h0 t (Wγ : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
      (fun t' ht' => hWγ t' ((le_min (hcl0 t ht) (by linarith)).trans ht'.1)) hLγ
  -- the switch
  have hN0 : N (0, 0) = Py :=
    hzero _ (hmem h0 0) (by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, norm_zero]; exact hr)
  set U₀ := U (0, 0) with hU₀
  have hU₀inj : ∀ v, Py v = v → U₀ v = 0 → v = 0 := fun v hv =>
    hUinj 0 h0 0 (by norm_num) v (by rw [hN0]; exact hv)
  have hY : Disjoint (Wβ.map (U₀ : V →ₗ[ℝ] (Fin d → ℂ))) (CR.realSubspace d) := by
    rw [Submodule.disjoint_def]
    rintro w ⟨v, hv, rfl⟩ hw
    have hPv : Py (Py v) = Py v := by rw [← hN0]; exact hid _ (hmem h0 0) v
    have hUP : U₀ (Py v) = U₀ v := by rw [hU₀, ← hN0]; exact (hUN 0 h0 0 v).symm
    have hvβ : Py v ∈ Wβ := by rw [← hN0]; exact hWβ 0 le_rfl hv
    set re' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) :=
      LinearMap.pi fun k => Complex.reLm.comp (LinearMap.proj k)
    have hreal : ∀ a, U₀ (j a) ∈ CR.realSubspace d := fun a => hUγ 0 le_rfl (hjγ a).1
    have hext : ∀ x ∈ CR.realSubspace d, ∀ y ∈ CR.realSubspace d, re' x = re' y → x = y :=
      fun x hx y hy h => funext fun k => Complex.ext (by simpa [re'] using congrFun h k)
        ((hx k).trans (hy k).symm)
    have hbi : Function.Surjective (re' ∘ₗ (U₀ : V →ₗ[ℝ] (Fin d → ℂ)) ∘ₗ j) := by
      refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      refine hj ((hU₀inj _ (hjγ a).2 (hext _ (hreal a) _ (CR.realSubspace d).zero_mem ?_)).trans
        (map_zero j).symm)
      exact ha.trans (map_zero re').symm
    obtain ⟨a, ha⟩ := hbi (re' (U₀ v))
    have he : U₀ (Py v) = U₀ (j a) := hUP.trans (hext _ hw _ (hreal a) ha.symm)
    have hja : Py v = j a := sub_eq_zero.1 (hU₀inj _ (by simp [hPv, (hjγ a).2]) (by simp [he]))
    show U₀ v = 0
    rw [← hUP, hβγ _ hvβ (hja ▸ (hjγ a).1) hPv, map_zero]
  obtain ⟨γ, hγs, hγi, hγ0, hγ1⟩ := exists_switch hY
  have hswitch : ∀ v ∈ Wβ, γ 1 (U₀ v) ∈ CR.realSubspace d := fun v hv => hγ1 _ ⟨v, hv, rfl⟩
  have hγz : ∀ τ x, γ τ x = 0 → x = 0 := fun τ x h => hγi τ (h.trans (map_zero _).symm)
  -- the upper part made constant near the origin
  obtain ⟨U', χ, r₁, hr₁, hr₁r, hU's, hU'eq, hχ1, hχ0, hU'inj'⟩ :=
    exists_constant_near hUs (P := Py) hU₀inj (lt_min hr one_pos)
  have hU'inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, -1 ≤ t → ∀ v, N (s, t) v = v → U' (s, t) v = 0 → v = 0 :=
    fun s hs t ht v hv => hU'inj' (s, t) v (hUinj s hs t ht v hv) fun h => by
      rwa [← hzero _ (hmem hs t) (h.trans_le (min_le_left _ _))]
  have hU'zero : ∀ p : ℝ × ℝ, ‖p‖ ≤ r₁ → U' p = U₀ := fun p hp =>
    ContinuousLinearMap.ext fun v => by
    simp [hU'eq, hχ1 p hp, hU₀, show ((0, 0) : ℝ × ℝ) = 0 from rfl]
  have hU'far : ∀ p : ℝ × ℝ, 1 ≤ ‖p‖ → U' p = U p := fun p hp =>
    ContinuousLinearMap.ext fun v => by simp [hU'eq, hχ0 p ((min_le_right _ _).trans hp)]
  have hU'α : ∀ t, MapsTo (U' (1, t)) Wα (CR.realSubspace d) := fun t => by
    rw [hU'far (1, t) (le_trans (by simp) (norm_fst_le ((1 : ℝ), t)))]
    exact hUα t
  have hU'γ : ∀ t, 0 ≤ t → MapsTo (U' (0, t)) Wγ (CR.realSubspace d) := fun t ht => by
    rw [hU'eq]
    exact mapsTo_mix (fun _ => hUγ 0 le_rfl) fun _ => hUγ t ht
  -- the lower part
  set σ : ℝ → ℝ := profile (1 / 3) (2 / 3)
  set D' : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p => (γ (σ p.1)).comp (U' p)
  have hD's : ContDiff ℝ ∞ D' :=
    (hγs.comp ((contDiff_profile _ _).comp contDiff_fst)).clm_comp hU's
  have hD'inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, 0) v = v → D' (s, 0) v = 0 → v = 0 :=
    fun s hs v hv h => hU'inj s hs 0 (by norm_num) v hv (hγz _ _ h)
  obtain ⟨D, hDs, -, hDneg, hDinj', hDmaps, -, hD0⟩ :=
    exists_static_frame hN hid hR0 hclN (a := -(R + 2)) (b := 0) (L₀ := fun s => D' (s, 0))
      (hD's.comp (contDiff_id.prodMk contDiff_const)) hD'inj
  have hDinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ 0, ∀ v, N (s, t) v = v → D (s, t) v = 0 → v = 0 :=
    fun s hs t ht => hDinj' s hs t (hclJ t ht)
  obtain ⟨η₀, hη₀, hseam⟩ := exists_seam hDs.continuous hD's.continuous hN
    (fun s hs v hv => hD0 s hs 0 v fun t' ht' => by
      rw [show GLUA.clampTime R 0 = 0 from c₁ 0 (by simpa using hR0), uIcc_self,
        mem_singleton_iff] at ht'
      rwa [ht']) hD'inj
  set η := min (η₀ / 3) (min (1 / 4) (r₁ / 2))
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη₃ : η ≤ η₀ / 3 := min_le_left _ _
  -- the switched frame
  obtain ⟨τ, Ω, hΩ, hΩsub, hΩfar, hτs, hτ1, hτlow, hτup, hτσ, hτhi, hτc⟩ :=
    exists_switchParameter hO hOsub hκ hlow hup hη hη₁
  set φ : ℝ → ℝ := profile (-(2 * η)) (-η)
  have hφ₁ : ∀ t ≤ -(2 * η), φ t = 1 := fun t ht => profile_of_le (by linarith) ht
  have hφ₀ : ∀ t, -η ≤ t → φ t = 0 := fun t ht => profile_of_ge (by linarith) ht
  set Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p =>
    φ p.2 • D p + (1 - φ p.2) • (γ (τ p)).comp (U' p)
  have hΛv : ∀ s t v, Λ (s, t) v = φ t • D (s, t) v + (1 - φ t) • γ (τ (s, t)) (U' (s, t) v) :=
    fun s t v => rfl
  have hΛinj : ∀ p ∈ triangleStrip, ∀ v, N p v = v → Λ p v = 0 → v = 0 := by
    rintro ⟨s, t⟩ ⟨⟨hs, -⟩, -⟩ v hv h
    rw [hΛv] at h
    rcases le_or_gt t (-(2 * η)) with h₁ | h₁
    · exact hDinj s hs t (by linarith) v hv (by simpa [hφ₁ t h₁] using h)
    rcases le_or_gt (-η) t with h₂ | h₂
    · exact hU'inj s hs t (by linarith) v hv
        (hγz (τ (s, t)) _ (by simpa [hφ₀ t h₂] using h))
    · have hI : φ t ∈ Icc (0 : ℝ) 1 := by
        show 1 - Real.smoothTransition _ ∈ Icc (0 : ℝ) 1
        constructor <;> linarith [Real.smoothTransition.nonneg ((t - -(2 * η)) / (-η - -(2 * η))),
          Real.smoothTransition.le_one ((t - -(2 * η)) / (-η - -(2 * η)))]
      rw [hτσ s t h₂.le] at h
      exact hseam t (abs_lt.2 ⟨by linarith, by linarith⟩) s hs _ hI v hv h
  have htop : ∀ s t : ℝ, R + 1 ≤ t → ∀ v, Λ (s, t) v = γ 0 (U (s, R + 1) v) := fun s t ht v => by
    rw [hΛv, hφ₀ t (by linarith), hτhi s t (by linarith), hU'far (s, t)
      ((show 1 ≤ |t| from le_abs.2 (Or.inl (by linarith))).trans (norm_snd_le ((s, t) : ℝ × ℝ))),
      hUpos s t (R + 1) ht le_rfl]
    simp
  have hbot : ∀ s t : ℝ, t ≤ -(R + 1) → ∀ v, Λ (s, t) v = D (s, -(R + 1)) v := fun s t ht v => by
    rw [hΛv, hφ₁ t (by linarith), hDneg s t (-(R + 1)) ht le_rfl]
    simp
  have hstrip : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ≠ 0 → ((s, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun hs ht => ⟨hmem hs _, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  -- far up the frame is the prescribed one
  set θ : ℝ → ℝ := profile R (R + 1)
  set Λ' : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p =>
    θ p.2 • Λ p + (1 - θ p.2) • (L p.1).comp Pv
  have hθ : ∀ t ≤ R, θ t = 1 := fun t ht => profile_of_le (by linarith) ht
  have hlowΛ : ∀ p : ℝ × ℝ, p.2 ≤ R → ∀ v, Λ' p v = Λ p v := fun p hp v => by
    simp [Λ', hθ p.2 hp]
  have hstripΛ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, Λ' (s, t) v = Λ (s, t) v := fun s hs t v => by
    rcases le_or_gt t R with ht | ht
    · exact hlowΛ (s, t) ht v
    · have hN' : N (s, t) = Pv := hpos (s, t) (hmem hs t) ht.le
      have hPP : Pv (Pv v) = Pv v := by rw [← hN']; exact hid _ (hmem hs t) v
      have h : Λ (s, t) v = L s (Pv v) := by
        rw [hΛv, hφ₀ t (by linarith), hτhi s t (by linarith), hU'far (s, t)
          ((show 1 ≤ |t| from le_abs.2 (Or.inl (by linarith))).trans
            (norm_snd_le ((s, t) : ℝ × ℝ))), hUN s hs, hN', hUfix s hs t (Pv v) fun t' ht' => ?_]
        · simp [hγ0]
        · have hle : R ≤ t' := (le_min (c₂ t ht.le).1 (by linarith)).trans ht'.1
          rw [hpos (s, t') (hmem hs t') hle, hPP]
      show θ t • Λ (s, t) v + (1 - θ t) • L s (Pv v) = Λ (s, t) v
      rw [← h, ← add_smul, add_sub_cancel, one_smul]
  have htop' : ∀ s t : ℝ, R + 1 ≤ t → Λ' (s, t) = (L s).comp Pv := fun s t ht =>
    ContinuousLinearMap.ext fun v => by simp [Λ', θ, profile_of_ge (lt_add_one R) ht]
  obtain ⟨δt, hδt, hδti⟩ := exists_injective_nearby (Λ := fun p => (L p.1).comp Pv)
    (t₀ := R + 1) (P := Pv) (hL.continuous.clm_comp continuous_const)
    fun s hs v hv h => hLinj s hs v hv (by simpa [hv] using h)
  obtain ⟨δb, hδb, hδbi⟩ := exists_injective_nearby (Λ := D) (t₀ := -(R + 1)) (P := Px)
    (hDs.continuous.comp (Continuous.prodMk_left (-(R + 1))))
    fun s hs v hv h => hΛinj (s, -(R + 1)) (hstrip hs (by linarith)) v
      (by rw [hneg (s, -(R + 1)) (hmem hs _) (show -(R + 1) ≤ -R by linarith)]; exact hv)
      ((hbot s _ le_rfl v).trans h)
  have hcorner : ∀ p : ℝ × ℝ, ‖p‖ < η / 4 → ∀ v, Λ p v = γ (τ p) (U₀ v) := fun p hp v => by
    have ht := abs_lt.1 ((norm_snd_le p).trans_lt hp)
    rw [hΛv p.1 p.2, hφ₀ p.2 (by linarith), hU'zero p (by linarith)]
    simp
  have hbot' : ∀ s t : ℝ, t ≤ -(R + 1) → ∀ v, Λ' (s, t) v = D (s, -(R + 1)) v := fun s t ht v =>
    (hlowΛ (s, t) (show t ≤ R by linarith) v).trans (hbot s t ht v)
  have hcorner' : ∀ p : ℝ × ℝ, ‖p‖ < η / 4 → ∀ v, Λ' p v = γ (κ p) (U₀ v) := fun p hp v => by
    rw [hlowΛ p (by linarith [(abs_lt.1 ((norm_snd_le p).trans_lt hp)).2]) v, hcorner p hp,
      hτc p hp]
  refine ⟨Λ', Ω, min δt δb, η / 4, by linarith [min_le_left r 1],
    { delta_pos := lt_min hδt hδb
      eps_pos := by linarith
      isOpen := hΩ
      subset_domain := hΩsub
      mem_of_far := fun p hp => hΩfar p (by linarith)
      contDiffOn := ?_
      injective := fun p hp v hv h =>
        hΛinj p hp v hv ((hstripΛ p.1 hp.1.1 p.2 v).symm.trans h)
      static_pos := fun s t t' ht ht' => by rw [htop' s t ht, htop' s t' ht']
      static_neg := fun s t t' ht ht' =>
        ContinuousLinearMap.ext fun v => by rw [hbot' s t ht, hbot' s t' ht']
      injective_pos := fun s hs t ht v hv h => ?_
      injective_neg := fun s hs t ht v hv h => ?_
      injective_zero := fun p hp v hv h => ?_
      static_zero := fun p q hpn hqn he =>
        ContinuousLinearMap.ext fun v => by rw [hcorner' p hpn, hcorner' q hqn, he]
      mapsTo_one := fun t v hv => ?_
      mapsTo_lower := fun t ht v hv => ?_
      mapsTo_upper := fun t ht v hv => ?_ }, htop'⟩
  · have hθs : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.2 :=
      (contDiff_profile _ _).comp contDiff_snd
    have hφs : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.2 :=
      (contDiff_profile _ _).comp contDiff_snd
    exact (hθs.contDiffOn.smul ((hφs.smul hDs).contDiffOn.add
      ((contDiff_const.sub hφs).contDiffOn.smul
        ((hγs.comp_contDiffOn hτs).clm_comp hU's.contDiffOn)))).add
      (((contDiff_const.sub hθs).smul
        ((hL.comp contDiff_fst).clm_comp contDiff_const)).contDiffOn)
  · rw [htop' s t ht] at h
    refine hδti s ⟨?_, ?_⟩ v hv h <;> linarith [hs.1, hs.2, min_le_left δt δb]
  · refine hδbi s ⟨?_, ?_⟩ v hv ((hbot' s t ht v).symm.trans h) <;>
      linarith [hs.1, hs.2, min_le_right δt δb]
  · rw [hcorner' p hp] at h
    exact hU₀inj v hv (hγz _ _ h)
  · -- the right edge
    rw [hstripΛ 1 h1 t v]
    refine mapsTo_mix (A := D (1, t)) (fun _ => ?_) (fun _ w hw => ?_) hv
    · refine hDmaps 1 h1 t (Wα : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
        (fun t' _ => hWα t') fun w hw => ?_
      show γ (σ 1) (U' (1, 0) w) ∈ CR.realSubspace d
      rw [show σ 1 = 0 from profile_of_ge (by norm_num) (by norm_num), hγ0]
      exact hU'α 0 hw
    · show γ (τ (1, t)) (U' (1, t) w) ∈ CR.realSubspace d
      rw [hτ1, hγ0]
      exact hU'α t hw
  · -- the lower half of the left edge
    rw [hstripΛ 0 h0 t v]
    refine mapsTo_mix (A := D (0, t)) (fun _ => ?_) (fun hne w hw => ?_) hv
    · refine hDmaps 0 h0 t (Wβ : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
        (fun t' ht' => hWβ t' (ht'.2.trans (max_le (hclJ t ht.le).2 le_rfl))) fun w hw => ?_
      show γ (σ 0) (U' (0, 0) w) ∈ CR.realSubspace d
      rw [show σ 0 = 1 from profile_of_le (by norm_num) (by norm_num),
        hU'zero (0, 0) (by simp; linarith)]
      exact hswitch w hw
    · have h₁ : -(2 * η) < t := not_le.1 fun h => hne (hφ₁ t h)
      show γ (τ (0, t)) (U' (0, t) w) ∈ CR.realSubspace d
      rw [hτlow t ht, hU'zero (0, t) (by
        simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff, abs_le]
        exact ⟨by linarith, by linarith, by linarith⟩)]
      exact hswitch w hw
  · -- the upper half of the left edge
    rw [hstripΛ 0 h0 t v]
    refine mapsTo_mix (A := D (0, t)) (fun h => absurd (hφ₀ t (by linarith)) h)
      (fun _ w hw => ?_) hv
    show γ (τ (0, t)) (U' (0, t) w) ∈ CR.realSubspace d
    rw [hτup t ht, hγ0]
    exact hU'γ t ht.le hw

/-- A frame prescribed at the lower end: `L` is injective on the fixed vectors of `Px` and
carries `Wα`, `Wβ` to the real vectors, and near the origin it is `Wβ` that contains a fixed copy
of `ℝ^d`. -/
theorem exists_triangleFrame_bottom {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOsub : triangleStrip ⊆ O) (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) (hR : 1 ≤ R) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ p ∈ strip, R ≤ p.2 → N p = Pv) (hneg : ∀ p ∈ strip, p.2 ≤ -R → N p = Px)
    (hzero : ∀ p ∈ strip, ‖p‖ < r → N p = Py)
    (hWα : ∀ t, MapsTo (N (1, t)) Wα Wα) (hWβ : ∀ t ≤ 0, MapsTo (N (0, t)) Wβ Wβ)
    (hWγ : ∀ t : ℝ, 0 ≤ t → MapsTo (N (0, t)) Wγ Wγ)
    {L : ℝ → V →L[ℝ] (Fin d → ℂ)} (hL : ContDiff ℝ ∞ L)
    (hLinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Px v = v → L s v = 0 → v = 0)
    (hLα : MapsTo (L 1) Wα (CR.realSubspace d)) (hLβ : MapsTo (L 0) Wβ (CR.realSubspace d))
    {j : (Fin d → ℝ) →ₗ[ℝ] V} (hj : Function.Injective j)
    (hjβ : ∀ a, j a ∈ Wβ ∧ Py (j a) = j a)
    (hβγ : ∀ v ∈ Wβ, v ∈ Wγ → Py v = v → v = 0) :
    ∃ (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (δ ε : ℝ), ε ≤ r ∧
      IsTriangleFrame N Px Py Pv Wα Wβ Wγ κ R δ ε Ω Λ ∧
      ∀ s t : ℝ, t ≤ -(R + 1) → Λ (s, t) = (L s).comp Px := by
  have hrefl : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, -p.2) := contDiff_fst.prodMk contDiff_snd.neg
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) strip strip := fun p hp => ⟨hp.1, mem_univ _⟩
  obtain ⟨Λ, Ω, δ, ε, hεr, hΛ, htop⟩ := exists_triangleFrame
    (O := (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' O) (κ := fun p => 1 - κ (p.1, -p.2))
    (N := fun p => N (p.1, -p.2)) (Px := Pv) (Py := Py) (Pv := Px)
    (Wβ := Wγ) (Wγ := Wβ) (hO.preimage hrefl.continuous)
    (fun p hp => hOsub (reflect_mem_triangleStrip hp))
    (contDiffOn_const.sub (hκ.comp hrefl.contDiffOn fun _ hp => hp))
    (fun t ht => by simp [hup (-t) (neg_pos.2 ht)])
    (fun t ht => by simp [hlow (-t) (neg_lt_zero.2 ht)])
    (hN.comp hrefl.contDiffOn hm) (fun p hp => hid _ (hm hp)) hR hr
    (fun p hp hpR => hneg _ (hm hp) (neg_le_neg hpR))
    (fun p hp hpR => hpos _ (hm hp) (show R ≤ -p.2 by linarith))
    (fun p hp hpn => hzero _ (hm hp) (by rwa [norm_reflect]))
    (fun t => hWα (-t)) (fun t ht => hWγ (-t) (neg_nonneg.2 ht))
    (fun t ht => hWβ (-t) (neg_nonpos.2 ht)) hL hLinj hLα hLβ hj hjβ
    fun v hγ hβ => hβγ v hβ hγ
  have h := hΛ.reflect
  simp only [neg_neg, sub_sub_cancel] at h
  exact ⟨_, _, δ, ε, hεr, h, fun s t ht => htop s (-t) (by linarith)⟩

end FloerAnalysis
