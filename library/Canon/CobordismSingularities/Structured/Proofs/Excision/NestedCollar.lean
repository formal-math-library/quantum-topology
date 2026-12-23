import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWallValues
import Canon.CobordismSingularities.Structured.Proofs.Excision.NestedTranslations

/-!
# Collars inside links are collars

A point of a link which lies in the collar of a deeper stratum of that link is a point of a
nested link, moved out along the radial coordinate.  Where the walls into which the link is put
move with that coordinate, the value over such a point is the value over the point of the nested
link, put over the value over the deeper point with its radial vector.

## Main results

* `CobordismSingularities.Structured.Excision.IsOver.boxComb_mem`: combinations over a point.
* `CobordismSingularities.Structured.Excision.IsOver.nested`: products in products.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Excision (radialCoord_notMem)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : ConfigShape n k}

/-- The combinations of the box vectors over a point of a link are on the walls. -/
theorem IsOver.boxComb_mem {i : Fin k} {β : StratumRep X i.succ} (hβ : IsWalls i β) {Q : Type}
    {j : ℕ} {e pt : ℕ → ℝ} {r r' : Rep Q n j} (h : IsOver β e r pt r') (a : Fin n → ℝ) :
    ∃ V, ((e, boxComb j r.vec a), (pt, V)) ∈ β.walls j ∧
      boxComb j r'.vec a = (V, 0) + boxComb i.succ β.vec (boxComb j r.vec a).2 := by
  refine hβ.exists_sum h.offset Finset.univ a fun d _ ↦ ?_
  unfold boxFrame
  by_cases hd : j ≤ (d : ℕ)
  · rw [if_pos hd, if_pos hd]
    exact h.vec _
  · rw [if_neg hd, if_neg hd]
    split_ifs
    · exact h.vec _
    · refine ⟨0, h.offset, ?_⟩
      show (0 : Ambient n) = 0 + boxCombₗ i.succ β.vec 0
      rw [map_zero, add_zero]

variable {I : Fin k} {w : StratumRep X I.succ} {i : Fin (I : ℕ)} {j : Fin ((i : ℕ) + 1)}
  {e₀ pt₀ e' q pt : ℕ → ℝ} {r₀ : StratumRep (X.cutLength I) i.succ}
  {r₁ : StratumRep X (i.castLE I.isLt.le).succ}
  {rI rL : StratumRep (X.cutLength I) (j.castLE (Nat.succ_le_succ i.isLt.le))}
  {r' : StratumRep X ((j.castLE (Nat.succ_le_succ i.isLt.le)).castLE (Nat.succ_le_succ I.isLt.le))}

/-- **Products in products.** A value over a point in the collar of a stratum of a link is the
value over the point of the nested link, put over the deeper point with its radial vector. -/
theorem IsOver.nested (hX : IsLinkData X) (hL : IsLinkFamily X) (hw : IsWalls I w) {c : ℝ}
    (hwt : IsTranslated I i c w) (hr₀ : (e₀, r₀) ∈ X.link I w.frame i.succ)
    (h₀ : IsOver w e₀ r₀ pt₀ r₁) (hr₁ : IsWalls (i.castLE I.isLt.le) r₁)
    (hin : IsOver (r₀.addRadial I) e' rI q rL) {a : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (h : IsOver w (q + Pi.single (radialCoord I i) a + e₀) rL pt r') :
    IsOver (r₁.addRadial k) e' rI (pt - Pi.single (radialCoord k i) a - pt₀) r' := by
  set S : ℕ → ℝ := Pi.single (radialCoord (I : ℕ) i) a with hS
  set S' : ℕ → ℝ := Pi.single (radialCoord k i) a with hS'
  have hwr := hL.walls I w.frame i e₀ r₀ hr₀
  have hwe := hL.wall_zero I w.frame i e₀ r₀ hr₀
  -- the radial parts of combinations
  have hv₀ : ∀ d : Fin n, n - ((i : ℕ) + 1) ≤ d → r₀.vec d = 0 :=
    fun d hd ↦ hX.vec_eq_zero I w.frame i.succ e₀ r₀ hr₀ d hd
  have hv₁ : ∀ d : Fin n, n - ((i : ℕ) + 1) ≤ d → r₁.vec d = 0 := fun d hd ↦ by
    obtain ⟨V, hV, he⟩ := h₀.vec d
    rw [hv₀ d hd] at hV he
    rw [he, hw.snd_eq_zero hV]
    show ((0 : ℕ → ℝ), (0 : Fin n → ℝ)) + boxCombₗ _ w.vec 0 = 0
    rw [map_zero]
    exact add_zero _
  let B : (Fin n → ℝ) → Ambient n := fun b ↦ boxComb ((i : ℕ) + 1) r₀.vec b
  -- a point of the nested link goes into the two walls
  have hstep : ∀ (l : ℕ) (x : (ℕ → ℝ) × Ambient n) (C' : (ℕ → ℝ) × (ℕ → ℝ)),
      (x, C') ∈ r₁.walls l → ∃ C Z C₁, (x, C) ∈ r₀.walls l ∧
        ((e₀, B x.2.2), Z) ∈ w.walls ((i : ℕ) + 1) ∧ Z.1 = pt₀ ∧
        C' = (C₁.1 - Z.1, C₁.2 - Z.2) ∧ ((e₀ + C.1, (C.2, 0) + B x.2.2), C₁) ∈ w.walls l ∧
        ∀ b : ℝ, ((S + (e₀ + C.1),
          (Pi.single (radialCoord (I : ℕ) i) b, 0) + ((C.2, 0) + B x.2.2)),
            (S' + C₁.1, Pi.single (radialCoord k i) b + C₁.2)) ∈ w.walls l := by
    intro l x C' hx
    rw [h₀.walls] at hx
    obtain ⟨p, u, z, Z, c₁, C₁, h₁, h₂, h₃, h₄⟩ := hx
    refine ⟨(p, u), (z, Z), (c₁, C₁), h₁, h₂, hw.point_eq _ e₀ _ _ _ _ _ _ h₂ h₀.offset, h₄, h₃,
      fun b ↦ ?_⟩
    have hl : l ≤ (i : ℕ) := not_lt.1 fun hlt ↦ by
      rw [hwr.empty l hlt] at h₁
      exact h₁
    refine hwt l hl _ _ c₁ C₁ h₃ ?_ a b ha hac
    have hp : p (radialCoord (I : ℕ) i) = 0 := (hwr.support l _ h₁ _
      fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
    rw [Pi.add_apply, hwe, hp, zero_add]
  have hdom : ∀ (l : ℕ) (x : (ℕ → ℝ) × Ambient n) (C : (ℕ → ℝ) × (ℕ → ℝ)),
      (x, C) ∈ r₀.walls l → ∃ C', (x, C') ∈ r₁.walls l := by
    intro l x C hx
    have hl : l ≤ (i : ℕ) := not_lt.1 fun hlt ↦ by
      rw [hwr.empty l hlt] at hx
      exact hx
    obtain ⟨r, hr, hU⟩ := (hwr.domain ⟨l, Nat.lt_succ_of_le hl⟩ x.1 x.2).1 ⟨C, hx⟩
    exact (hr₁.domain ⟨l, Nat.lt_succ_of_le hl⟩ x.1 x.2).2 ⟨r, h₀.frame.symm ▸ hr, hU⟩
  -- combinations in the collar of the link
  have hcomb : ∀ (b : Fin n → ℝ) (C : (ℕ → ℝ) × (ℕ → ℝ)),
      ((e', boxComb (j : ℕ) rI.vec b), C) ∈ r₀.walls j → C.1 = q ∧
        ∃ t : ℝ, boxComb (j : ℕ) rL.vec b = (Pi.single (radialCoord (I : ℕ) i) t, 0) +
          ((C.2, 0) + B (boxComb (j : ℕ) rI.vec b).2) := by
    intro b C hC
    obtain ⟨V, hV, he⟩ := hin.boxComb_mem (hwr.addRadial (I : ℕ)) b
    obtain rfl : C = (q, V) := hwr.unique (j : ℕ) _ hC _ hV rfl
    refine ⟨rfl, radialPart ((i : ℕ) + 1) (boxComb (j : ℕ) rI.vec b).2, ?_⟩
    simp only [Fin.val_castLE] at he
    rw [he]
    show _ + boxComb ((i : ℕ) + 1) (withRadial (I : ℕ) ((i : ℕ) + 1) r₀.vec) _ = _
    rw [boxComb_withRadial hv₀]
    simp only [Nat.add_sub_cancel, B]
    rw [show ((Pi.single (radialCoord (I : ℕ) i)
      (radialPart ((i : ℕ) + 1) (boxComb (j : ℕ) rI.vec b).2), 0) : Ambient n) =
        radialPart ((i : ℕ) + 1) (boxComb (j : ℕ) rI.vec b).2 •
          ((Pi.single (radialCoord (I : ℕ) i) 1, 0) : Ambient n) from
      Prod.ext (by simp [← Pi.single_smul]) (smul_zero _).symm]
    abel
  -- the point
  have hpt : ∀ C' : (ℕ → ℝ) × (ℕ → ℝ), ((e', 0), C') ∈ r₁.walls j →
      C' = (pt - S' - pt₀, 0) := fun C' hC' ↦ by
    obtain ⟨C, Z, C₁, h₁, -, hZ, rfl, -, h₄⟩ := hstep _ _ _ hC'
    have hC₁ := hr₁.snd_eq_zero hC'
    obtain rfl : C.1 = q := hwr.point_eq _ e' _ _ _ _ _ _ h₁ hin.offset
    have hp : S' + C₁.1 = pt := hw.point_eq _ _ _ _ _ _ _ _ (h₄ 0) (by
      rw [show S + (e₀ + C.1) = C.1 + S + e₀ by abel]
      exact h.offset)
    exact Prod.ext (show C₁.1 - Z.1 = pt - S' - pt₀ by rw [hZ, ← hp]; abel) hC₁
  obtain ⟨C'₀, hC'₀⟩ := hdom _ _ _ hin.offset
  refine ⟨(hpt _ hC'₀) ▸ hC'₀, h.frame.trans hin.frame, fun d ↦ ?_, ?_⟩
  · obtain ⟨Vi, hVi, hrL⟩ := hin.vec d
    obtain ⟨C', hC'⟩ := hdom _ _ _ hVi
    obtain ⟨C, Z, C₁, h₁, h₂, hZ, rfl, -, h₄⟩ := hstep _ _ _ hC'
    obtain rfl : C = (q, Vi) := hwr.unique _ _ h₁ _ hVi rfl
    set U := rI.vec d
    set t := radialPart ((i : ℕ) + 1) U.2
    obtain ⟨V, hV, hr'⟩ := h.vec d
    have hrL' : rL.vec d = (Pi.single (radialCoord (I : ℕ) i) t, 0) + ((Vi, 0) + B U.2) := by
      rw [hrL]
      show _ + boxComb ((i : ℕ) + 1) (withRadial (I : ℕ) ((i : ℕ) + 1) r₀.vec) _ = _
      rw [boxComb_withRadial hv₀]
      simp only [Nat.add_sub_cancel, B]
      rw [show radialPart ((i : ℕ) + 1) U.2 •
          ((Pi.single (radialCoord (I : ℕ) i) 1, 0) : Ambient n) =
            ((Pi.single (radialCoord (I : ℕ) i) t, 0) : Ambient n) from
        Prod.ext (by simp [t, ← Pi.single_smul]) (smul_zero _)]
      abel
    have hV' : ((pt, V) : (ℕ → ℝ) × (ℕ → ℝ)) = (S' + C₁.1, Pi.single (radialCoord k i) t + C₁.2) :=
      hw.unique _ _ hV _ (h₄ t) (Prod.ext (by
        show q + S + e₀ = S + (e₀ + q)
        abel) hrL')
    obtain ⟨hpt', hV''⟩ := Prod.ext_iff.1 hV'
    obtain ⟨V₁, hV₁, hr₁b⟩ := h₀.boxComb_mem hw U.2
    obtain rfl : Z = (pt₀, V₁) := hw.unique _ _ h₂ _ hV₁ rfl
    refine ⟨C₁.2 - V₁, ?_, ?_⟩
    · have hfst : C₁.1 - pt₀ = pt - S' - pt₀ := by
        dsimp only at hpt'
        rw [hpt']
        abel
      rw [← hfst]
      exact hC'
    · rw [hr', hrL']
      show _ = _ + boxComb ((i : ℕ) + 1) (withRadial k ((i : ℕ) + 1) r₁.vec) U.2
      simp only [Fin.val_succ] at hr₁b
      rw [boxComb_withRadial hv₁, hr₁b]
      simp only [Nat.add_sub_cancel]
      dsimp only at hV''
      rw [hV'']
      refine Prod.ext ?_ ?_
      · simp [t, B, ← Pi.single_smul]
        abel
      · simp [B]
  · funext l
    ext ⟨⟨e'', U⟩, o⟩
    rw [h.walls]
    constructor
    · rintro ⟨p, u, a₁, A, b₁, B₁, hp, hA, hB, ho⟩
      rw [hin.walls] at hp
      obtain ⟨P, U', d₁, D₁, d₂, D₂, hP, hC, hD, hpu⟩ := hp
      obtain ⟨C', hC'⟩ := hdom _ _ _ hC
      obtain ⟨D', hD'⟩ := hdom _ _ _ hD
      refine ⟨P, U', C'.1, C'.2, D'.1, D'.2, hP, hC', hD', ?_⟩
      obtain ⟨C, Z, C₁, h₁, h₂, -, rfl, -, h₄⟩ := hstep _ _ _ hC'
      obtain ⟨D, Z', E₁, g₁, g₂, -, rfl, -, g₄⟩ := hstep _ _ _ hD'
      obtain rfl : C = (d₁, D₁) := hwr.unique _ _ h₁ _ hC rfl
      obtain rfl : D = (d₂, D₂) := hwr.unique _ _ g₁ _ hD rfl
      obtain ⟨hq, t, hcL⟩ := hcomb _ _ hC
      dsimp only at hq hcL hA hB g₂ g₄ h₄
      simp only [Fin.val_castLE] at hA hB g₂ g₄ h₄
      subst hq
      rw [show ((U', 0) + boxComb (j : ℕ) rI.vec U.2 : Ambient n).2 =
        (boxComb (j : ℕ) rI.vec U.2).2 from zero_add _] at g₂ g₄
      obtain rfl : Z = Z' := hw.unique _ _ h₂ _ g₂ rfl
      obtain ⟨hpu₁, hpu₂⟩ := Prod.ext_iff.1 hpu
      dsimp only at hpu₁ hpu₂
      have hA' := hw.unique _ _ hA _ (h₄ t) (Prod.ext (by abel_nf) hcL)
      have hB' := hw.unique _ _ hB _ (g₄ t) (Prod.ext (by rw [hpu₁]; abel_nf) (by
        rw [hcL, hpu₂]
        refine Prod.ext ?_ ?_
        · simp
          abel
        · simp))
      obtain ⟨ha₁, hA₂⟩ := Prod.ext_iff.1 hA'
      obtain ⟨hb₁, hB₂⟩ := Prod.ext_iff.1 hB'
      dsimp only at ha₁ hA₂ hb₁ hB₂ ho ⊢
      rw [ho]
      refine Prod.ext ?_ ?_
      · show b₁ - a₁ = _
        rw [ha₁, hb₁]
        abel_nf
      · show B₁ - A = _
        rw [hA₂, hB₂]
        abel_nf
    · rintro ⟨P, U', c', C', d', D', hP, hC', hD', ho⟩
      obtain ⟨C, Z, C₁, h₁, h₂, -, hCe, -, h₄⟩ := hstep _ _ _ hC'
      obtain ⟨D, Z', E₁, g₁, g₂, -, hDe, -, g₄⟩ := hstep _ _ _ hD'
      obtain ⟨hq, t, hcL⟩ := hcomb _ _ h₁
      dsimp only at hq hcL g₂ g₄ h₄ hCe hDe
      simp only [Fin.val_castLE] at g₂ g₄ h₄
      rw [show ((U', 0) + boxComb (j : ℕ) rI.vec U.2 : Ambient n).2 =
        (boxComb (j : ℕ) rI.vec U.2).2 from zero_add _] at g₂ g₄
      obtain rfl : Z = Z' := hw.unique _ _ h₂ _ g₂ rfl
      refine ⟨D.1 - C.1, D.2 - C.2, S' + C₁.1, Pi.single (radialCoord k i) t + C₁.2, S' + E₁.1,
        Pi.single (radialCoord k i) t + E₁.2, ?_, ?_, ?_, ?_⟩
      · rw [hin.walls]
        exact ⟨P, U', C.1, C.2, D.1, D.2, hP, h₁, g₁, rfl⟩
      · dsimp only
        simp only [Fin.val_castLE]
        rw [hcL, ← hq, show C.1 + S + e₀ = S + (e₀ + C.1) by abel]
        exact h₄ t
      · dsimp only
        simp only [Fin.val_castLE]
        rw [hcL, ← hq, show C.1 + S + e₀ + (D.1 - C.1) = S + (e₀ + D.1) by abel,
          show ((D.2 - C.2, 0) : Ambient n) + ((Pi.single (radialCoord (I : ℕ) i) t, 0) +
            ((C.2, 0) + B (boxComb (j : ℕ) rI.vec U.2).2)) =
              (Pi.single (radialCoord (I : ℕ) i) t, 0) +
                ((D.2, 0) + B (boxComb (j : ℕ) rI.vec U.2).2) by
            refine Prod.ext ?_ ?_
            · simp
              abel
            · simp]
        exact g₄ t
      · dsimp only at ho ⊢
        rw [ho]
        obtain ⟨hc', hC₂⟩ := Prod.ext_iff.1 hCe
        obtain ⟨hd', hD₂⟩ := Prod.ext_iff.1 hDe
        dsimp only at hc' hC₂ hd' hD₂
        refine Prod.ext ?_ ?_
        · show d' - c' = _
          rw [hc', hd']
          abel_nf
        · show D' - C' = _
          rw [hC₂, hD₂]
          abel_nf

end CobordismSingularities.Structured.Excision
