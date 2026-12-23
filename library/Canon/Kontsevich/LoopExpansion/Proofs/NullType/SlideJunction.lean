import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideAlgebra
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideBand

/-!
# The algebra of a band slide, relatively

The junction of a band and the algebra of a slide, for a function of glued series that does not
see the doubling of the first circle.

## Main results

* `SkeinStructure.NullType.IsDoublingInvariant.glue_junction`.
* `SkeinStructure.NullType.IsDoublingInvariant.glue_slide`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon Canon.FiniteType Canon.FiniteType.LMO Canon.FiniteType.Gluing
  Canon.FiniteType.StrandBlocks GradedCompletion Canon.FiniteType.ChordSeries

variable {R : Type} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {k m m' : ℕ} {α : Type*}
  {F : (∀ d, FramedChordSpace R (Skeleton.circles (k + 2)) d) → α}
  {p : Fin (k + 2) → List (Fin m × Bool)} {p' : Fin (k + 2) → List (Fin m' × Bool)}

/-- A band with the crossing on a zigzag, above and below it the inverse zigzag on the doubled
strand, against the crossing with the copy between the regroupings at the turns. -/
theorem IsDoublingInvariant.glue_junction (hF : IsDoublingInvariant F)
    (hΦ : IsDrinfeldSeries Φ) (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)]) (ιc ιi : Fin 1 ↪ Fin m) (hιc : ιc 0 = c) (hιi : ιi 0 = i)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    {ν : ChordSeries R 1} (hν : ν * zigzagSeries Φ = 1) (e : ℤ) (T Z : ChordSeries R m) :
    F (fun d => FramedChordSpace.glue hp (component R m d
        (T * extendStrands ιc (ν * ν) * extendStrands ιi (join isGluing_zigzagPath
          (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
          Z))) =
      F fun d => FramedChordSpace.glue hp' (component R m' d
        (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
            toChordSeries (blockCrossing {2} {0} {1} e Φ) *
            extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (cupTurn Φ) *
            extendStrands ⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ (ν * ν)) *
          pullStrands f Z)) := by
  have hc0 : (c, true) ∈ p 0 := by simp [hc]
  have hi1 : (i, true) ∈ p 1 := by simp [hi]
  have hin : i ∉ (p 0).map Prod.fst := fun h => by
    obtain ⟨⟨_, b⟩, hz, rfl⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz hi1) (by simp)
  have hic : i ≠ c := fun h => hin (List.mem_map.2 ⟨_, hc0, h.symm⟩)
  have fκi : f (κ i) = i := (hsingle i hin _).2 rfl
  have hfib : ∀ x, f x = c ↔ x = κ c ∨ x = μ c := (hdouble _ hc0).2
  let ι₂ : Fin 2 ↪ Fin m := ⟨![i, c], fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hic, hic.symm]⟩
  let κ₂ : Fin 2 ↪ Fin m' := ⟨![κ c, μ c], fun a b => by
    fin_cases a <;> fin_cases b <;> simp [(hdouble _ hc0).1, (hdouble _ hc0).1.symm]⟩
  -- the band
  set Δ := pullStrands (R := R) (fun _ : Fin 2 => (0 : Fin 1)) with hΔ
  set ι₀₂ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  set ι₁₂ : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
  have hband := hF.glue_band hp hp' hdouble hsingle h0 h1 h2 hc hi ι₂
    ⟨rfl, rfl⟩ ι₃ hι₃ (T * extendStrands ιc ν) (extendStrands ιc ν * Z)
    (toChordSeries (assoc {1} {2} {0} Φ)) (toChordSeries (bandLower Φ e))
  have hA : T * extendStrands ιc (ν * ν) * extendStrands ιi (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) * Z =
      T * extendStrands ιc ν * extendStrands ι₂ (join (isGluing_zigzagPieces 0)
        (toChordSeries (assoc {1} {2} {0} Φ) * toChordSeries (bandLower Φ e))) *
        (extendStrands ιc ν * Z) := by
    rw [join_band_kink hΦ isGluing_zigzagPath, extendStrands_extendStrands _ ι₂ ιi fun s => by
      rw [Subsingleton.elim s 0, hιi]; rfl, map_mul]
    simp only [mul_assoc]
    refine congrArg (T * ·) (congrArg (_ * ·) ?_)
    rw [← mul_assoc, (commute_extendStrands_one ιc _ _).eq, mul_assoc]
  -- the doubled inverse zigzag
  have hpull : pullStrands f (extendStrands ιc ν) = extendStrands κ₂ (Δ ν) := by
    refine pullStrands_extendStrands_of_fibres _ _ _ _ (fun a => ?_) (fun x s hx => ?_) _
    · fin_cases a
      · exact ((hfib _).2 (.inl rfl)).trans hιc.symm
      · exact ((hfib _).2 (.inr rfl)).trans hιc.symm
    · rw [Subsingleton.elim s 0, hιc, hfib] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsym : Δ ν = extendStrands (Equiv.swap (0 : Fin 2) 1).toEmbedding (Δ ν) := by
    rw [hΔ, ← permuteStrands, permuteStrands_eq_pullStrands,
      pullStrands_pullStrands _ _ _ fun _ => rfl]
  have hlo : extendStrands κ₂ (Δ ν) = extendStrands ι₃ (extendStrands ι₁₂ (Δ ν)) := by
    rw [extendStrands_extendStrands ι₁₂ ι₃ (ι₁₂.trans ι₃) fun _ => rfl]
    conv_lhs => rw [hsym]
    rw [extendStrands_extendStrands _ κ₂ (ι₁₂.trans ι₃) fun s => ?_]
    fin_cases s
    · exact hι₃.2.1.symm
    · exact hι₃.2.2.symm
  have hup : extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (extendStrands κ₂ (Δ ν)) =
      extendStrands ι₃ (extendStrands ι₀₂ (Δ ν)) := by
    rw [extendStrands_extendStrands ι₀₂ ι₃ (ι₀₂.trans ι₃) fun _ => rfl]
    conv_lhs => rw [hsym]
    rw [extendStrands_extendStrands _ κ₂ ((Equiv.swap (0 : Fin 2) 1).toEmbedding.trans κ₂)
      fun _ => rfl, extendStrands_extendStrands _ _ (ι₀₂.trans ι₃) fun s => ?_]
    have h1 : κ c ≠ κ i := fun h => hic (by
      rw [← fκi, ← h]; exact (hfib _).2 (.inl rfl))
    fin_cases s
    · exact (Equiv.swap_apply_right _ _).trans hι₃.1.symm
    · exact (Equiv.swap_apply_of_ne_of_ne h1 (hdouble _ hc0).1).trans hι₃.2.2.symm
  rw [hA, hband]
  refine congrArg _ (funext fun d => congrArg _ (congrArg _ ?_))
  rw [map_mul (pullStrands f), map_mul (pullStrands f), hpull,
    map_mul (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding), hup, hlo]
  have key' := congrArg (fun x => extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding
    (pullStrands f T) * extendStrands ι₃ x * pullStrands f Z) (band_junction hΦ hν e)
  simp only [map_mul, mul_assoc] at key' ⊢
  exact key'

/-- Gluing a series is, as far as `ι_n` sees, gluing its slide: doubled, with the regroupings at
the turns of the doubled strands and the crossing at the band, and balancing inverse zigzags. -/
theorem IsDoublingInvariant.glue_slide (hF : IsDoublingInvariant F)
    (hΦ : IsDrinfeldSeries Φ) (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)])
    (one : Fin m → Fin 1 ↪ Fin m) (hone : ∀ q, one q 0 = q)
    (one' : Fin m' → Fin 1 ↪ Fin m') (hone' : ∀ x, one' x 0 = x)
    (P : Fin m → Fin 2 ↪ Fin m') (hP : ∀ q, q ∈ (p 0).map Prod.fst → P q 0 = μ q ∧ P q 1 = κ q)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    (L : List (Fin m)) (hL : L.Nodup) (hLc : c ∉ L) (hLC : ∀ q ∈ L, q ∈ (p 0).map Prod.fst)
    {ν : ChordSeries R 1} (hν : ν * zigzagSeries Φ = 1) (e : ℤ) {E T : ChordSeries R m}
    (hTF : T * E = 1) (W V : ChordSeries R m) :
    F (fun d => FramedChordSpace.glue hp' (component R m' d
        (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
            toChordSeries (blockCrossing {2} {0} {1} e Φ)) *
          pullStrands f E * (L.map fun q => extendStrands (P q) (capTurn Φ)).prod *
          pullStrands f W * (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod *
          extendStrands (P c) (cupTurn Φ) *
          (L.map fun q => extendStrands (one' (μ q)) ν * extendStrands (one' (κ q)) ν).prod *
          extendStrands (one' (κ c)) (ν * ν) * pullStrands f V))) =
      F fun d => FramedChordSpace.glue hp (component R m d
        (W * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
          (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
          (L.map fun q => extendStrands (one q) ν).prod * V)) := by
  have hc0 : c ∈ (p 0).map Prod.fst := by simp [hc]
  have hfib : ∀ q ∈ (p 0).map Prod.fst, ∀ x, f x = q ↔ ∃ s, P q s = x := fun q hq x => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    rw [(hdouble z hz).2, Fin.exists_fin_two, (hP _ hq).1, (hP _ hq).2]
    tauto
  have hlist : (L.map fun q => extendStrands (one' (μ q)) ν * extendStrands (one' (κ q)) ν) =
      L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν :=
    List.map_congr_left fun q hq => by rw [(hP q (hLC q hq)).1, (hP q (hLC q hq)).2]
  have key := hF.glue_junction hΦ hp hp' hdouble hsingle h0 h1 h2 hc hi (one c)
    (one i) (hone c) (hone i) ι₃ hι₃ hν e T
    (E * W * (L.map fun q => extendStrands (one q) ν).prod * V)
  rw [show W * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
      (L.map fun q => extendStrands (one q) ν).prod * V =
      T * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
      (E * W * (L.map fun q => extendStrands (one q) ν).prod * V) by
        have h := ((commute_extendStrands_one (one c) (ν * ν) T).mul_left
          (commute_extendStrands_one (one i) (join isGluing_zigzagPath (toChordSeries
            (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) T)).eq
        have h' := ((commute_extendStrands_one (one c) (ν * ν) W).mul_left
          (commute_extendStrands_one (one i) (join isGluing_zigzagPath (toChordSeries
            (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) W)).eq
        rw [mul_assoc T, ← h, mul_assoc W, ← h', mul_assoc _ T, ← mul_assoc T, ← mul_assoc T,
          ← mul_assoc T, hTF, one_mul]
        simp only [mul_assoc], key]
  refine congrArg _ (funext fun d => congrArg _ (congrArg _ ?_))
  set B := (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod
  set A := (L.map fun q => extendStrands (P q) (capTurn Φ)).prod
  rw [hlist]
  set N := (L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν).prod
  have hcap : A * pullStrands f W * B * N =
      pullStrands f (W * (L.map fun q => extendStrands (one q) ν).prod) :=
    capTurns_mul_cupTurns hΦ hν f P one hone one' hone' L hL (fun q hq => hfib q (hLC q hq)) W
  have hcu : extendStrands ι₃ (extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (cupTurn Φ)) =
      extendStrands (P c) (cupTurn Φ) :=
    extendStrands_extendStrands _ _ _ (fun s => by
      fin_cases s
      · exact hι₃.2.1.trans (hP c hc0).1.symm
      · exact hι₃.2.2.trans (hP c hc0).2.symm) _
  have hν2 : extendStrands ι₃ (extendStrands ⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ (ν * ν)) =
      extendStrands (one' (κ c)) (ν * ν) :=
    extendStrands_extendStrands _ _ _ (fun s => by
      rw [Subsingleton.elim s 0, hone']; exact hι₃.2.2) _
  have hcX : ∀ X, Commute (extendStrands (P c) (cupTurn Φ)) (pullStrands f X) := fun X =>
    commute_extendStrands_pullStrands f _ c (fun a => (hfib c hc0 _).2 ⟨a, rfl⟩) _ _
  have hcP : ∀ y, Commute (extendStrands (P c) (cupTurn Φ))
      ((L.map fun q => extendStrands (P q) y).prod) := fun y =>
    Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
      refine commute_extendStrands_of_disjoint _ _ (fun a b h => hLc ?_) _ _
      rw [← (hfib c hc0 _).2 ⟨a, rfl⟩, (hfib r (hLC r hr) _).2 ⟨b, h.symm⟩]
      exact hr
  set Q := (L.map fun q => extendStrands (one q) ν).prod
  simp only [map_mul (pullStrands f), map_mul (extendStrands ι₃), hcu, hν2]
  rw [mul_assoc (pullStrands f E), ← map_mul (pullStrands (R := R) f) W, ← hcap]
  set E₃ := extendStrands (R := R) ι₃
  set C := extendStrands (P c) (cupTurn Φ)
  set M := extendStrands (one' (κ c)) (ν * ν)
  calc _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ))) *
        ((pullStrands f E * A * pullStrands f W * B * C) * N * M) * pullStrands f V := by
        simp only [mul_assoc]
    _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ))) *
        ((C * (pullStrands f E * A * pullStrands f W * B)) * N * M) * pullStrands f V := by
        rw [((((hcX E).mul_right (hcP _)).mul_right (hcX W)).mul_right (hcP _)).eq]
    _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ)) * C) *
        (pullStrands f E * A * pullStrands f W * B * N * M) * pullStrands f V := by
        simp only [mul_assoc]
    _ = _ := by
        have hM : ∀ x, Commute M x := commute_extendStrands_one _ _
        rw [← (hM (pullStrands f E * A * pullStrands f W * B * N)).eq]
        simp only [mul_assoc]

end SkeinStructure.NullType

end
