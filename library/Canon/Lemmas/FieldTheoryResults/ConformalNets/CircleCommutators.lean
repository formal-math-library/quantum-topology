/-
Diffeomorphisms of the circle as products of commutators away from an arc.
-/
import Canon.Lemmas.ConformalNet.MoveCut
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Collapse

/-!
# Products of commutators on the circle

On any proper arc a diffeomorphism of the circle agrees with a product of commutators: a fragment
`G` fixing an arc is, on an arc `Z`, the commutator of `G` with any diffeomorphism that carries
the fixed arc over `Z`, and every diffeomorphism is made of fragments.

## Main definitions

* `FieldTheoryResults.ConformalNets.wordFun`: the product of the commutators of a list of pairs.

## Main results

* `FieldTheoryResults.ConformalNets.exists_word_eqOn`: agreement on a proper arc.
-/

open Set ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The product of the commutators of a list of pairs of maps, the last one first. -/
def wordFun : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ
  | [] => fun t => t
  | p :: l => p.1 ∘ p.2 ∘ Function.invFun p.1 ∘ Function.invFun p.2 ∘ wordFun l

/-- The pairs of a list are diffeomorphisms of the circle. -/
def IsCircleWord (l : List ((ℝ → ℝ) × (ℝ → ℝ))) : Prop :=
  ∀ p ∈ l, IsCircleDiffeo p.1 ∧ IsCircleDiffeo p.2

/-- The inverse of a diffeomorphism of the circle is one, and is two sided. -/
theorem isCircleDiffeo_invFun {Φ : ℝ → ℝ} (h : IsCircleDiffeo Φ) :
    IsCircleDiffeo (Function.invFun Φ) ∧ (∀ t, Function.invFun Φ (Φ t) = t) ∧
      ∀ t, Φ (Function.invFun Φ t) = t := by
  obtain ⟨Ψ, hΨ, hl, hr⟩ := h.exists_inverse
  have e : Function.invFun Φ = Ψ := funext fun t => h.strictMono.injective
    ((Function.invFun_eq ⟨Ψ t, hr t⟩).trans (hr t).symm)
  rw [e]
  exact ⟨hΨ, hl, hr⟩

/-- A product of commutators of diffeomorphisms of the circle is one. -/
theorem isCircleDiffeo_wordFun {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l) :
    IsCircleDiffeo (wordFun l) := by
  induction l with
  | nil => exact IsCircleDiffeo.refl
  | cons p l ih =>
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    exact h₁.comp (h₂.comp ((isCircleDiffeo_invFun h₁).1.comp ((isCircleDiffeo_invFun h₂).1.comp
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))))

/-- A diffeomorphism of the circle carries any proper arc into any arc. -/
theorem exists_circleDiffeo_into {p q c d : ℝ} (hpq : q - p < 4) (hcd : c < d) :
    ∃ k, IsCircleDiffeo k ∧ ∀ t ∈ Icc p q, k t ∈ Icc c d := by
  rcases lt_or_ge q p with h | h
  · exact ⟨_, IsCircleDiffeo.refl, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 h)⟩
  have hL : ∃ L, 0 < L ∧ q - p ≤ L ∧ L < 4 :=
    ⟨(q - p + 4) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨L, hL₀, hL₁, hL₄⟩ := hL
  obtain ⟨F, hF, hF', hFp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun (a := c) (b := c + 4)
    (p := c + L) (q := min d (c + 2)) ⟨by linarith, by linarith⟩
    ⟨lt_min hcd (by linarith), by linarith [min_le_right d (c + 2)]⟩
  obtain ⟨G, hG, hGeq⟩ := exists_circleDiffeo_of_arc hF hF' (a := c) hε fun x hx => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    rw [hfix x (.inl (by linarith)), hfix (x + 4) (.inr (by linarith))]
  have hτ : IsCircleDiffeo fun t => t + (c - p) :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  refine ⟨_, hG.comp hτ, fun t ht => ?_⟩
  have hm : t + (c - p) ∈ Icc c (c + 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  show G (t + (c - p)) ∈ _
  rw [hGeq _ hm]
  have hmono := (strictMono_of_deriv_pos hF').monotone
  refine ⟨?_, ?_⟩
  · exact (hfix c (.inl (by linarith))).symm.le.trans (hmono hm.1)
  · exact (hmono (show t + (c - p) ≤ c + L by linarith [ht.2])).trans
      (hFp.le.trans (min_le_left _ _))

/-- A diffeomorphism that fixes an arc is, on any proper arc, a commutator. -/
theorem exists_commutator_eqOn {G : ℝ → ℝ} (hG : IsCircleDiffeo G) {c d : ℝ} (hcd : c < d)
    (hfix : ∀ t ∈ Icc c d, G t = t) {p q : ℝ} (hpq : q - p < 4) :
    ∃ h, IsCircleDiffeo h ∧ ∀ t ∈ Icc p q, wordFun [(G, h)] t = G t := by
  obtain ⟨k, hk, hkm⟩ := exists_circleDiffeo_into hpq hcd
  obtain ⟨hh, hl, hr⟩ := isCircleDiffeo_invFun hk
  refine ⟨Function.invFun k, hh, fun t ht => ?_⟩
  have e₁ : Function.invFun (Function.invFun k) t = k t :=
    hh.strictMono.injective (((isCircleDiffeo_invFun hh).2.2 t).trans (hl t).symm)
  have e₂ : Function.invFun G (k t) = k t :=
    hG.strictMono.injective (((isCircleDiffeo_invFun hG).2.2 _).trans (hfix _ (hkm t ht)).symm)
  show G (Function.invFun k (Function.invFun G (Function.invFun (Function.invFun k) t))) = G t
  rw [e₁, e₂, hl]

/-- Products of commutators multiply. -/
theorem wordFun_append (l l' : List ((ℝ → ℝ) × (ℝ → ℝ))) :
    wordFun (l ++ l') = wordFun l ∘ wordFun l' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append, wordFun, ih]
    rfl

/-- **On a proper arc every diffeomorphism of the circle is a product of commutators.** -/
theorem exists_word_eqOn {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) :
    ∀ a b : ℝ, b - a < 4 → ∃ l, IsCircleWord l ∧ ∀ t ∈ Icc a b, wordFun l t = Φ t := by
  obtain ⟨η, hη, hfrag⟩ := IsCircleDiffeo.exists_fragments
  refine (hΦ.induction_small (P := fun F => IsCircleDiffeo F ∧ ∀ a b : ℝ, b - a < 4 →
    ∃ l, IsCircleWord l ∧ ∀ t ∈ Icc a b, wordFun l t = F t) hη
    ⟨IsCircleDiffeo.refl, fun a b _ => ⟨[], by simp [IsCircleWord], fun _ _ => rfl⟩⟩
    fun F G hF hG h₁ h₂ hP => ⟨hG.comp hF, fun a b hab => ?_⟩).2
  obtain ⟨l, hl, hle⟩ := hP.2 a b hab
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl, hfix₁, hfix₂⟩ := hfrag G hG h₁ h₂
  have hlen : ∀ {K : ℝ → ℝ}, IsCircleDiffeo K → ∀ {p q : ℝ}, q - p < 4 → K q - K p < 4 :=
    fun hK p q h => by linarith [hK.strictMono (show q < p + 4 by linarith), hK.map_add_four p]
  have hmem : ∀ {K : ℝ → ℝ}, IsCircleDiffeo K → ∀ {p q t : ℝ}, t ∈ Icc p q →
      K t ∈ Icc (K p) (K q) :=
    fun hK _ _ _ h => ⟨hK.strictMono.monotone h.1, hK.strictMono.monotone h.2⟩
  obtain ⟨k₁, hk₁, he₁⟩ := exists_commutator_eqOn hG₁ (c := 4 / 3) (d := 8 / 3) (by norm_num)
    (fun t ht => hfix₁ t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (hlen hF hab)
  obtain ⟨k₂, hk₂, he₂⟩ := exists_commutator_eqOn hG₂ (c := -(1 / 3)) (d := 1 / 3) (by norm_num)
    (fun t ht => hfix₂ t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (hlen (hG₁.comp hF) hab)
  refine ⟨[(G₂, k₂)] ++ ([(G₁, k₁)] ++ l), fun r hr => ?_, fun t ht => ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨hG₂, hk₂⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨hG₁, hk₁⟩
    exact hl r hr
  · rw [wordFun_append, wordFun_append]
    show wordFun [(G₂, k₂)] (wordFun [(G₁, k₁)] (wordFun l t)) = G₂ (G₁ (F t))
    rw [hle t ht, he₁ _ (hmem hF ht)]
    exact he₂ _ (hmem (hG₁.comp hF) ht)

end FieldTheoryResults.ConformalNets
