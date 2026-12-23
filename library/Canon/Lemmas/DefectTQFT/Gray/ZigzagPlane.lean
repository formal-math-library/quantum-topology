import Canon.Lemmas.DefectTQFT.Gray.ZigzagHeight

/-!
# The straightening of a zigzag in the plane

A straightening of the height of a zigzag moves only the middle and the last coordinate, so one
of its slices is a homeomorphism of the plane that carries slanted straight lines to the level
curves of the zigzag and fixes the outside of the rectangle. Along a level it runs against the
lines on the outer legs and with them on the middle leg.

## Main result

* `DefectTQFT.exists_zigzag_plane`.
-/

open Set Function

namespace DefectTQFT

/-- A homeomorphism of the plane carries the slanted lines, away from margins of their levels, to
the levels of a zigzag; it fixes the outside of the rectangle, and along a level the last
coordinate of the lines rises on the outer legs and falls on the middle one; on a window in the
middle leg it is affine. -/
theorem exists_zigzag_plane {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 ≤ w) :
    ∃ P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine P ∧ IsPiecewiseAffine P.symm ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 3 ∨ p.2 ∉ Ioo 0 (2 + w) → P p = p) ∧
      MapsTo P.symm (Icc 0 3 ×ˢ Icc 0 (2 + w)) (Icc 0 3 ×ˢ Icc 0 (2 + w)) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) →
        max δ (min (1 - δ) (zigzagHeight w (P p).1 (P p).2)) =
          max δ (min (1 - δ) (p.1 - 2 + 2 / (2 + w) * p.2))) ∧
      (δ < 1 / 4 → ∀ y ∈ Icc (1 + 2 * δ) (2 - 2 * δ), ∀ z ∈ Icc 1 (1 + w),
        P (y - δ / 16 * (1 - z / (2 + w)),
          (2 + w) / 2 * (4 - 2 * y + δ / 16 * (1 - z / (2 + w)))) = (y, z)) ∧
      ∀ p p' : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) → p'.2 ∈ Icc 0 (2 + w) →
        ∀ r ∈ Ioo δ (1 - δ), p.1 - 2 + 2 / (2 + w) * p.2 = r →
          p'.1 - 2 + 2 / (2 + w) * p'.2 = r → (P p).2 < (P p').2 →
          ((P p).1 ≤ 1 ∧ (P p').1 ≤ 1 ∨ 2 ≤ (P p).1 ∧ 2 ≤ (P p').1 → p.2 < p'.2) ∧
            ((P p).1 ∈ Icc 1 2 → (P p').1 ∈ Icc 1 2 → p'.2 < p.2) := by
  obtain ⟨T, ψ, hT, hT', hψ, hψ', eT, hrest, -, hmem, hout, heq⟩ :=
    exists_zigzag_straighten hδ hδ' hw
  let Φ := ψ.trans T
  let emb : ℝ × ℝ → Fin 3 → ℝ := fun p => ![0, p.1, p.2]
  let proj : (Fin 3 → ℝ) → ℝ × ℝ := fun q => (q 1, q 2)
  have keep : ∀ q, Φ q 0 = q 0 := fun q => by
    show T (ψ q) 0 = q 0
    rw [eT, update_of_ne (by decide), hrest q 0 (by decide)]
  have keep' : ∀ q, Φ.symm q 0 = q 0 := fun q => by
    rw [← keep (Φ.symm q), Φ.apply_symm_apply]
  have hemb : ∀ q : Fin 3 → ℝ, q 0 = 0 → emb (proj q) = q := fun q hq => by
    funext j
    fin_cases j <;> simp [emb, proj, hq]
  have pe : IsPiecewiseAffine emb := IsPiecewiseAffine.pi fun j => by
    fin_cases j
    · exact IsPiecewiseAffine.const 0
    · exact IsPiecewiseAffine.fst
    · exact IsPiecewiseAffine.snd
  have pp : IsPiecewiseAffine proj :=
    (IsPiecewiseAffine.id.apply 1).prodMk (IsPiecewiseAffine.id.apply 2)
  have hPA : IsPiecewiseAffine fun p => proj (Φ (emb p)) := pp.comp ((hT.comp hψ).comp pe)
  have hPA' : IsPiecewiseAffine fun p => proj (Φ.symm (emb p)) :=
    pp.comp ((hψ'.comp hT').comp pe)
  let P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => proj (Φ (emb p))
      invFun := fun p => proj (Φ.symm (emb p))
      left_inv := fun p => by
        show proj (Φ.symm (emb (proj (Φ (emb p))))) = p
        rw [hemb _ (keep _), Φ.symm_apply_apply]
        rfl
      right_inv := fun p => by
        show proj (Φ (emb (proj (Φ.symm (emb p))))) = p
        rw [hemb _ (keep' _), Φ.apply_symm_apply]
        rfl
      continuous_toFun := hPA.continuous
      continuous_invFun := hPA'.continuous }
  have fixed : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 3 ∨ p.2 ∉ Ioo 0 (2 + w) → P p = p := fun p hp => by
    show proj (T (ψ (emb p))) = p
    rw [hout (emb p) hp]
    rfl
  have tilt : ∀ p : ℝ × ℝ, (P p).1 = tiltMap δ w p.1 (P p).2 := fun p => by
    show T (ψ (emb p)) 1 = tiltMap δ w p.1 (T (ψ (emb p)) 2)
    rw [eT, update_self, update_of_ne (by decide), hrest _ 1 (by decide)]
    rfl
  have inside : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (2 + w) → (P p).2 ∈ Icc 0 (2 + w) := fun p hp => by
    show T (ψ (emb p)) 2 ∈ _
    rw [eT, update_of_ne (by decide)]
    exact hmem (emb p) hp
  refine ⟨P, hPA, hPA', fixed, fun p hp => ?_, fun p hp => heq (emb p) hp,
    fun hδ₄ y hy z hz => ?_, ?_⟩
  · by_contra h
    have h' : P (P.symm p) = P.symm p := fixed _ (by
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
      simp only [mem_Ioo, not_and_or, not_lt]
      exact h.imp (Or.imp (·.le) (·.le)) (Or.imp (·.le) (·.le)))
    rw [P.apply_symm_apply] at h'
    exact h (h' ▸ hp)
  · show proj (T (ψ (emb _))) = _
    rw [straighten_middle hδ hδ₄ hw eT hrest hmem heq (x := 0) hy hz]
    rfl
  intro p p' hp hp' r hr e e' hlt
  have hr₁ := hr.1
  have hr₂ := hr.2
  have level : ∀ q : ℝ × ℝ, q.2 ∈ Icc 0 (2 + w) → q.1 - 2 + 2 / (2 + w) * q.2 = r →
      zigzagHeight w (tiltMap δ w q.1 (P q).2) (P q).2 = r := fun q hq e => by
    have h := heq (emb q) hq
    rw [show emb q 1 - 2 + 2 / (2 + w) * emb q 2 = r from e] at h
    rw [← tilt q]
    change max δ (min (1 - δ) (zigzagHeight w (P q).1 (P q).2)) = _ at h
    grind
  have hpos : (0 : ℝ) < 2 / (2 + w) := by positivity
  have side : ∀ (q : ℝ × ℝ) (m : ℝ), (∀ z, tiltMap δ w m z = m) →
      ((P q).1 ≤ m ↔ q.1 ≤ m) ∧ (m ≤ (P q).1 ↔ m ≤ q.1) := fun q m hm => by
    rw [tilt q]
    constructor <;> conv_lhs => rw [← hm (P q).2]
    · exact (strictMono_tiltMap δ w _).le_iff_le
    · exact (strictMono_tiltMap δ w _).le_iff_le
  have m₁ : ∀ z, tiltMap δ w 1 z = 1 := fun z => by
    rw [tiltMap_of_le_one δ w z le_rfl]
    exact pull_eq_self one_le_two (by norm_num) (by norm_num) (Or.inr le_rfl)
  have m₂ : ∀ z, tiltMap δ w 2 z = 2 := fun z => by
    rw [tiltMap_of_two_le δ w z le_rfl]
    exact push_eq_self one_le_two (by norm_num) (Or.inl le_rfl)
  refine ⟨?_, fun h₁ h₂ => ?_⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · have := tilt_lt_of_left hδ hδ' hw hr (inside p hp) (inside p' hp') hlt (level p hp e)
        (level p' hp' e') ((side p' 1 m₁).1.1 h₂)
      by_contra hn
      nlinarith
    · have := tilt_lt_of_right hδ hδ' hw hr (inside p hp) (inside p' hp') hlt (level p hp e)
        (level p' hp' e') ((side p 2 m₂).2.1 h₁)
      by_contra hn
      nlinarith
  · have := tilt_lt_of_middle hδ hδ' hw hr (inside p hp) (inside p' hp') hlt (level p hp e)
      (level p' hp' e') ⟨(side p 1 m₁).2.1 h₁.1, (side p 2 m₂).1.1 h₁.2⟩
      ⟨(side p' 1 m₁).2.1 h₂.1, (side p' 2 m₂).1.1 h₂.2⟩
    by_contra hn
    nlinarith

end DefectTQFT
