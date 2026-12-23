import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableWordValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideClosure
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideJunction

/-!
# The series of a band slide, relatively

A closed word and the closure of its cable with a letter on top have the same value under any
function of glued series that does not see the doubling of the first circle.

## Main results

* `SkeinStructure.NullType.IsDoublingInvariant.glue_slide_beads`.
* `SkeinStructure.NullType.IsDoublingInvariant.glue_slide_closure`.
* `SkeinStructure.NullType.IsDoublingInvariant.glue_slide_word`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon Canon.FiniteType Canon.FiniteType.LMO Canon.FiniteType.Gluing
  Canon.FiniteType.CupTree Canon.BraidWord Canon.CableFormula Function Canon.FiniteType.StrandBlocks
  Canon.Kontsevich Canon.FiniteType.ChordSeries

variable {k : ℕ} {α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}

section Beads

variable {m m' : ℕ} {p : Fin (k + 2) → List (Fin m × Bool)}
  {p' : Fin (k + 2) → List (Fin m' × Bool)}

/-- The algebra of a band slide with the beads closed up: powers of the correction by the hump,
and a change of framing on the circle that takes up the slid one. -/
theorem IsDoublingInvariant.glue_slide_beads (hF : IsDoublingInvariant F)
    (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)])
    (P : Fin m → Fin 2 ↪ Fin m') (hP : ∀ q, q ∈ (p 0).map Prod.fst → P q 0 = μ q ∧ P q 1 = κ q)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    (L : List (Fin m)) (hL : L.Nodup) (hLc : c ∉ L) (hLC : ∀ q ∈ L, (q, true) ∈ p 0)
    (s : Fin k → Fin m) (hs : ∀ d, (s d, true) ∈ p d.succ.succ) (b : ℕ) (r : Fin k → ℕ)
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) {E T W : ChordSeries ℂ m} (hTF : T * E = 1)
    {W' : ChordSeries ℂ m'}
    (hW' : ∀ Y : ChordSeries ℂ m', (∀ x, Commute Y x) → ∀ d,
      FramedChordSpace.glue hp' (component ℂ m' d (W' * Y)) =
        FramedChordSpace.glue hp' (component ℂ m' d
          (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
            extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
                (capTurn kzSeries) * toChordSeries (blockCrossing {2} {0} {1} e kzSeries)) *
            pullStrands f E * (L.map fun q => extendStrands (P q) (capTurn kzSeries)).prod *
            pullStrands f W * (L.map fun q => extendStrands (P q) (cupTurn kzSeries)).prod *
            extendStrands (P c) (cupTurn kzSeries) * Y))) :
    F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (b + 1) r) j : ℕ)))
        fun d => FramedChordSpace.glue hp (component ℂ m d W)) =
      F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (L.length + b + 2) r) j : ℕ) *
          framingFactor (Fin.cases 0 (Fin.cases (-e) fun _ => 0) j)))
        fun d => FramedChordSpace.glue hp' (component ℂ m' d W')) := by
  obtain ⟨ν₁, hν₁⟩ := exists_mul_zigzagSeries_eq_one isDrinfeldSeries_kzSeries
  have hclose := glueCircle_eq_deframe_of_mul_zigzagSeries hH hν hν₁
  have h0e : GradedCompletion.component 0
      ((((-e : ℤ) : ℂ) / 2) • singleChord (R := ℂ) (0 : Fin 1) 0) = 0 := by
    simp [component_zero_singleChord]
  set X := GradedCompletion.exp _ h0e
  set K := join isGluing_zigzagPath (toChordSeries (assoc {2} {0} {1} kzSeries *
    halfBraid {0} {2} e * assoc {1} {2} {0} kzSeries)) with hKdef
  let one : Fin m → Fin 1 ↪ Fin m := fun q => ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩
  let one' : Fin m' → Fin 1 ↪ Fin m' := fun q => ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩
  -- the series further on the circles
  set V : ChordSeries ℂ m := extendStrands (one i) (ν₁ ^ (b + 2) * X) *
    ((List.finRange k).map fun d => extendStrands (one (s d)) (ν₁ ^ r d)).prod with hV
  have hfst : ∀ q ∈ L, q ∈ (p 0).map Prod.fst := fun q hq => List.mem_map_of_mem (hLC q hq)
  have key := hF.glue_slide isDrinfeldSeries_kzSeries hp hp' hdouble hsingle h0
    h1 h2 hc hi one (fun _ => rfl) one' (fun _ => rfl) P hP ι₃ hι₃ L hL hLc hfst hν₁ e hTF W V
  have hc0 : (c, true) ∈ p 0 := by simp [hc]
  have hi1 : (i, true) ∈ p 1 := by simp [hi]
  have hin : i ∉ (p 0).map Prod.fst := fun h => by
    obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz hi1) (by simp)
  have hsn : ∀ d, s d ∉ (p 0).map Prod.fst := fun d h => by
    obtain ⟨⟨q, o⟩, hz, rfl : q = s d⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz (hs d)) (Fin.succ_ne_zero _).symm
  -- the closures
  have hK : glueCircle (isGluing_single true) K * glueCircle (isGluing_single true)
      (ν₁ ^ (b + 2) * X) = ν.deframe ^ (b + 1) := by
    have h := deframe_mul_glueCircle_join_kink hH hν he
    rw [← hKdef] at h
    rw [glueCircle_single_mul, glueCircle_single_pow, hclose, glueCircle_exp_kink,
      show glueCircle (isGluing_single true) K * (ν.deframe ^ (b + 2) * framingFactor (-e)) =
        ν.deframe ^ (b + 1) * (ν.deframe * glueCircle (isGluing_single true) K *
          framingFactor (-e)) by ring,
      h, ← framingFactor_add, add_neg_cancel, framingFactor_zero, mul_one]
  have hAeq := glue_component_beads hp one (fun _ : Unit ⊕ Unit => one i)
    (fun d => one (s d)) (c :: c :: L) [.inl (), .inr ()]
    (by simpa [one] using ⟨hc0, hLC⟩) (fun _ _ => hi1) hs (fun _ => ν₁)
    (Sum.elim (fun _ => K) fun _ => ν₁ ^ (b + 2) * X) (fun d => ν₁ ^ r d) W
  have hA : (fun d => FramedChordSpace.glue hp (component ℂ m d
      (W * extendStrands (one c) (ν₁ * ν₁) * extendStrands (one i) K *
        (L.map fun q => extendStrands (one q) ν₁).prod * V))) =
      (List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (b + 1) r) j : ℕ)))
        fun d => FramedChordSpace.glue hp (component ℂ m d W) := by
    refine Eq.trans ?_ (hAeq.trans (List.foldr_ext _ _ _ fun j _ Y => ?_))
    · have hKQ := (commute_extendStrands_one (one i) K
        (L.map fun q => extendStrands (one q) ν₁).prod).eq
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inl,
        Sum.elim_inr, mul_one, hV, map_mul, mul_assoc]
      rw [← mul_assoc (extendStrands (one i) K)
        (L.map fun q => extendStrands (one q) ν₁).prod, hKQ, mul_assoc]
    · congr 1
      induction j using Fin.cases with
      | zero => simp [hclose, List.prod_replicate, pow_succ', mul_assoc]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_succ, Fin.cases_zero, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr, hK]
        | succ d => simp [glueCircle_single_pow, hclose]
  have hVpull : pullStrands f V = extendStrands (one' (κ i)) (ν₁ ^ (b + 2) * X) *
      ((List.finRange k).map fun d => extendStrands (one' (κ (s d))) (ν₁ ^ r d)).prod := by
    have hpull : ∀ a, a ∉ (p 0).map Prod.fst → ∀ y : ChordSeries ℂ 1,
        pullStrands f (extendStrands (one a) y) =
        extendStrands (one' (κ a)) y := fun a ha y => by
      rw [pullStrands_extendStrands_of_fibres f (one a) (one' (κ a)) id
        (fun t => (hsingle a ha _).2 rfl)
        (fun x t hx => ⟨0, ((hsingle a ha x).1 hx).symm⟩), pullStrands_id]
    rw [hV, map_mul, hpull i hin, map_list_prod, List.map_map]
    exact congrArg (_ * List.prod ·) (List.map_congr_left fun d _ => hpull _ (hsn d) _)
  have hBeq := glue_component_beads hp' (fun q => one' (κ q))
    (Sum.elim (fun q => one' (μ q)) fun _ : Unit => one' (κ i)) (fun d => one' (κ (s d)))
    (c :: c :: L) (.inr () :: L.map .inl) (fun q hq => by
      rw [h0]
      exact List.mem_map.2 ⟨(q, true), by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hc0
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hc0
        · exact hLC q hq, rfl⟩) (fun q hq => by
      rw [h1]
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_append_right _ (List.mem_map.2 ⟨(i, true), hi1, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
        exact List.mem_append_left _ (List.mem_map.2 ⟨(a, true), hLC a ha, rfl⟩))
    (fun d => by rw [h2]; exact List.mem_map.2 ⟨(s d, true), hs d, rfl⟩) (fun _ => ν₁)
    (Sum.elim (fun _ => ν₁) fun _ => ν₁ ^ (b + 2) * X) (fun d => ν₁ ^ r d) W'
  set Y := (L.map fun q => extendStrands (one' (μ q)) ν₁ * extendStrands (one' (κ q)) ν₁).prod *
    extendStrands (one' (κ c)) (ν₁ * ν₁) * pullStrands f V with hY
  have hYeq : Y = ((c :: c :: L).map fun q => extendStrands (one' (κ q)) ν₁).prod *
      ((Sum.inr () :: L.map Sum.inl).map fun q : Fin m ⊕ Unit => extendStrands
        (Sum.elim (fun q => one' (μ q)) (fun _ : Unit => one' (κ i)) q)
        (Sum.elim (fun _ => ν₁) (fun _ => ν₁ ^ (b + 2) * X) q)).prod *
      ((List.finRange k).map fun d => extendStrands (one' (κ (s d))) (ν₁ ^ r d)).prod := by
    have hsplit : ∀ l : List (Fin m),
        (l.map fun q => extendStrands (one' (μ q)) ν₁ * extendStrands (one' (κ q)) ν₁).prod =
        (l.map fun q => extendStrands (one' (κ q)) ν₁).prod *
          (l.map fun q => extendStrands (one' (μ q)) ν₁).prod := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [(commute_extendStrands_one (one' (μ a)) ν₁ (extendStrands (one' (κ a)) ν₁)).eq]
        exact (commute_extendStrands_one (one' (μ a)) ν₁ _).mul_mul_mul_comm _ _
    rw [hY, hVpull, hsplit]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.prod_cons, Sum.elim_inl,
      Sum.elim_inr, map_mul, mul_assoc]
    set C := extendStrands (one' (κ c)) ν₁
    set A := (L.map fun q => extendStrands (one' (μ q)) ν₁).prod
    set B := (L.map fun q => extendStrands (one' (κ q)) ν₁).prod
    have hC : ∀ x, Commute C x := commute_extendStrands_one _ _
    have hI : ∀ (y : ChordSeries ℂ 1) x, Commute (extendStrands (one' (κ i)) y) x :=
      commute_extendStrands_one _
    rw [← mul_assoc B A, ← mul_assoc C C, ← mul_assoc (B * A) (C * C),
      ← (((hC (B * A)).mul_left (hC (B * A)))).eq]
    simp only [mul_assoc]
    rw [← mul_assoc A (extendStrands (one' (κ i)) (ν₁ ^ (b + 2))), ← (hI _ A).eq, mul_assoc,
      ← mul_assoc A (extendStrands (one' (κ i)) X), ← (hI _ A).eq, mul_assoc]
  have hB : (fun d => FramedChordSpace.glue hp' (component ℂ m' d (W' * Y))) =
      (List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (Fin.cases (L.length + 2) (Fin.cases (L.length + b + 2) r) j : ℕ) *
          framingFactor (Fin.cases 0 (Fin.cases (-e) fun _ => 0) j)))
        fun d => FramedChordSpace.glue hp' (component ℂ m' d W') := by
    rw [hYeq]
    refine hBeq.trans (List.foldr_ext _ _ _ fun j _ Z => ?_)
    congr 1
    induction j using Fin.cases with
    | zero =>
      simp [hclose, List.prod_replicate, pow_succ', mul_assoc, framingFactor_zero]
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_succ, Fin.cases_zero, List.map_cons, List.map_map, Function.comp_def,
          Sum.elim_inl, Sum.elim_inr, List.prod_cons, glueCircle_single_mul, glueCircle_single_pow,
          hclose, X, glueCircle_exp_kink, List.map_const', List.prod_replicate]
        ring
      | succ d => simp [glueCircle_single_pow, hclose, framingFactor_zero]
  have hcen : ∀ x, Commute Y x := fun x => by
    have h : ∀ {β : Type} (ι : β → Fin 1 ↪ Fin m') (z : β → ChordSeries ℂ 1) (l : List β) y,
        Commute (l.map fun s => extendStrands (ι s) (z s)).prod y := fun ι z l y =>
      Commute.list_prod_left _ _ fun u hu => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
        exact commute_extendStrands_one _ _ _
    rw [hYeq]
    exact ((h _ _ _ x).mul_left (h _ _ _ x)).mul_left (h _ _ _ x)
  rw [← hA, ← hB, ← key]
  refine congrArg _ (funext fun d => ?_)
  rw [hW' _ hcen]
  simp only [hY, mul_assoc]

end Beads

section Closure

variable {n N : ℕ} {s : Fin (n + 2) → ℕ} {w : BraidWord (n + 2)} {x : Fin (k + 2) → Fin (n + 2)}

/-- A band slide on closed braids: `ι_n` of a closed word, with the correction by the hump once
more than the strands of each circle, is that of the closure of its cable with a letter on top,
with the framing of the joined circle changed, once the value of the cable has the shape of the
algebra of a slide. -/
theorem IsDoublingInvariant.glue_slide_closure (hF : IsDoublingInvariant F)
    (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
    (hs2 : ∀ q, s q =
      if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
    (hx0 : x 0 = 0) (hx1 : x 1 = 1) (g : Fin (N - 1)) (hg : (g : ℕ) = 1) (b : Bool)
    {f : Fin (N + N) → Fin ((n + 2) + (n + 2))} (hf : ∀ a, cablePlaces N s a = some (f a))
    (P : Fin ((n + 2) + (n + 2)) → Fin 2 ↪ Fin (N + N))
    (hP : ∀ q, q ∈ (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0).map Prod.fst →
      P q 0 = bothSides (lastPlace hs hN) q ∧ P q 1 = bothSides (firstPlace hs hN) q)
    (ι₃ : Fin 3 ↪ Fin (N + N))
    (hι₃ : ι₃ 0 = bothSides (firstPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 1)) ∧
      ι₃ 1 = bothSides (lastPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)) ∧
      ι₃ 2 = bothSides (firstPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) {E T W : ChordSeries ℂ ((n + 2) + (n + 2))} (hTF : T * E = 1)
    {W' : ChordSeries ℂ (N + N)}
    (hW' : ∀ Y : ChordSeries ℂ (N + N), (∀ y, Commute Y y) → ∀ d,
      FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d (W' * Y)) =
        FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d
          (extendStrands (Equiv.swap
              (bothSides (firstPlace hs hN)
                (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 1)))
              (bothSides (lastPlace hs hN)
                (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))).toEmbedding
              (pullStrands f T) *
            extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
                (capTurn kzSeries) * toChordSeries (blockCrossing {2} {0} {1} e kzSeries)) *
            pullStrands f E *
            ((innerBraided (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ 0).map fun q =>
              extendStrands (P q) (capTurn kzSeries)).prod *
            pullStrands f W *
            ((innerBraided (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ 0).map fun q =>
              extendStrands (P q) (cupTurn kzSeries)).prod *
            extendStrands (P (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))
              (cupTurn kzSeries) * Y))) :
    F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ :
          Equiv.Perm (Fin (n + 2))) (x j) + 1)))
        fun d => FramedChordSpace.glue hp (component ℂ ((n + 2) + (n + 2)) d W)) =
      F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
              (cableStart hs hN x j) + 1) * framingFactor (if j = 1 then -e else 0)))
        fun d => FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d W')) := by
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w)
  set π : Equiv.Perm (Fin (n + 2)) := σ⁻¹
  have hπ : ∀ y, π.symm y = σ y := fun y => rfl
  obtain ⟨P₀, hc⟩ := exists_closureGluing_eq_append π x 0
  obtain ⟨P₁, hi⟩ := exists_closureGluing_eq_append π x 1
  rw [hx0, hπ] at hc
  rw [hx1, hπ] at hi
  obtain ⟨hnd, hnc, hlen, hmem⟩ := innerBraided_spec π x 0
  rw [hx0] at hnd hnc hlen hmem
  rw [hπ] at hnc
  have hh := hF.glue_slide_beads hp
    (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
    (f := f) (κ := bothSides (firstPlace hs hN)) (μ := bothSides (lastPlace hs hN))
    (fun z hz => cable_double hs hN hs2 hx0 hf hz)
    (fun z hz => cable_single hs hN hs2 hx0 hf hz)
    (closureGluing_cable_of_ne_one hs hN hs2 hp hx1 g hg b zero_ne_one)
    (closureGluing_cable_one hs hN hs2 hx0 hx1 g hg b)
    (fun e => closureGluing_cable_of_ne_one hs hN hs2 hp hx1 g hg b
      (succ_succ_ne_zero_one e).2)
    hc hi P hP ι₃ hι₃ _ hnd hnc hmem (fun d => rightStrand (x d.succ.succ))
    (fun d => by
      rw [closureGluing_eq]
      exact List.mem_flatMap.2 ⟨x d.succ.succ, List.mem_map.2 ⟨0, List.mem_range.2
        (minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)), rfl⟩, by simp⟩)
    (minimalPeriod π (x 1)) (fun d => minimalPeriod π (x d.succ.succ) + 1) hH hν he hTF hW'
  refine Eq.trans (congrArg _ (List.foldr_ext _ _ _ fun j _ Y => ?_))
    (hh.trans (congrArg _ (List.foldr_ext _ _ _ fun j _ Y => ?_))) <;> congr 1
  · induction j using Fin.cases with
    | zero => rw [hx0, Fin.cases_zero]; congr 1; simp only [π, σ] at hlen ⊢; omega
    | succ j =>
      induction j using Fin.cases with
      | zero => rw [Fin.cases_succ, Fin.cases_zero]; rfl
      | succ d => rfl
  · induction j using Fin.cases with
    | zero =>
      rw [cableStart, if_neg zero_ne_one, (period_firstPlace hs hN hs2 hp hx1 g hg b zero_ne_one).1,
        if_neg zero_ne_one, hx0]
      simp only [Fin.cases_zero]
      congr 2
      simp only [π, σ] at hlen ⊢
      omega
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_succ, Fin.cases_zero]
        simp only [Fin.succ_zero_eq_one, if_true, cableStart]
        rw [(period_lastPlace hs hN hs2 hx0 hx1 g hg b).1, hx0]
        congr 2
        simp only [π, σ] at hlen ⊢
        omega
      | succ d =>
        rw [cableStart, if_neg (succ_succ_ne_zero_one d).2, if_neg (succ_succ_ne_zero_one d).2,
          (period_firstPlace hs hN hs2 hp hx1 g hg b (succ_succ_ne_zero_one d).2).1]
        rfl

/-- The value of a closed word against the value of its cable with a letter on top. -/
theorem IsDoublingInvariant.glue_slide_word (hF : IsDoublingInvariant F)
    (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
    (hs2 : ∀ q, s q =
      if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
    (g : Fin (N - 1)) (hg : (g : ℕ) = 1) (b : Bool)
    (hp' : IsGluing (closureGluing
      (BraidGroup.toPerm (BraidGroup.ofWord
        (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ (cableStart hs hN x)))
    (hx0 : x 0 = 0) (hx1 : x 1 = 1)
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1) :
    F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ :
          Equiv.Perm (Fin (n + 2))) (x j) + 1)))
        fun d => FramedChordSpace.glue hp (component ℂ ((n + 2) + (n + 2)) d
          (braidValue kzAssociator w))) =
      F ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
              (cableStart hs hN x j) + 1) *
          framingFactor (if j = 1 then -(if b then 1 else -1) else 0)))
        fun d => FramedChordSpace.glue hp' (component ℂ (N + N) d
          (braidValue kzAssociator (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))) := by
  choose f hf using fun a => exists_cablePlaces (s := s) hN a
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w)
  set κ := bothSides (firstPlace hs hN)
  set μ := bothSides (lastPlace hs hN)
  have hσs : ∀ q, s (σ q) = s q := congrFun (comp_toPerm_of_sameCycle hs2)
  have h0 : s 0 = 2 := by simpa using size_iterate_zero hs2 0
  have hne : ∀ q, s q = 2 → μ (rightStrand q) ≠ κ (rightStrand q) := fun q hq h => by
    simp only [μ, κ, bothSides_rightStrand, rightStrand_inj] at h
    have := (eq_of_firstPlace_eq_lastPlace hs hN h.symm).2
    omega
  have hne' : ∀ z, z ∈ (closureGluing σ⁻¹ x 0).map Prod.fst → μ z ≠ κ z := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact (cable_double hs hN hs2 hx0 hf hy).1.symm
  let dflt : Fin 2 ↪ Fin (N + N) := ⟨![μ (rightStrand 0), κ (rightStrand 0)], fun a a' h => by
    fin_cases a <;> fin_cases a' <;>
      first | rfl | exact absurd h (hne 0 h0) | exact absurd h.symm (hne 0 h0)⟩
  let P : Fin ((n + 2) + (n + 2)) → Fin 2 ↪ Fin (N + N) := fun z =>
    if h : μ z = κ z then dflt else ⟨![μ z, κ z], fun a a' e => by
      fin_cases a <;> fin_cases a' <;> first | rfl | exact absurd e h | exact absurd e.symm h⟩
  have hP : ∀ z, μ z ≠ κ z → P z 0 = μ z ∧ P z 1 = κ z := fun z h => by
    simp only [P, dif_neg h]
    exact ⟨rfl, rfl⟩
  have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by simp)
  let ι₃ : Fin 3 ↪ Fin (N + N) :=
    ⟨![κ (rightStrand (σ 1)), μ (rightStrand (σ 0)), κ (rightStrand (σ 0))], fun a a' h => by
      have hc := hne (σ 0) ((hσs 0).trans h0)
      have h₁ : κ (rightStrand (σ 1)) ≠ μ (rightStrand (σ 0)) := fun e => h10 <|
        (eq_of_firstPlace_eq_lastPlace hs hN
          (by simpa [κ, μ, bothSides_rightStrand, rightStrand_inj] using e)).1
      have h₂ : κ (rightStrand (σ 1)) ≠ κ (rightStrand (σ 0)) := fun e => h10 <|
        firstPlace_injective hs hN (by simpa [κ, bothSides_rightStrand, rightStrand_inj] using e)
      fin_cases a <;> fin_cases a' <;>
        first | rfl | exact absurd h h₁ | exact absurd h.symm h₁ | exact absurd h h₂ |
          exact absurd h.symm h₂ | exact absurd h hc | exact absurd h.symm hc⟩
  obtain ⟨u, hu⟩ := ((isUnit_combFactor isDrinfeldSeries_kzSeries (1 : Fin (n + 2))).map
    toChordSeries).map (permuteStrands (R := ℂ) (rightPerm σ))
  obtain ⟨hnd, hnc, -⟩ := innerBraided_spec σ⁻¹ x 0
  rw [hx0] at hnd hnc
  have hmem : ∀ z, z ∈ innerBraided σ⁻¹ 0 ↔
      z ≠ rightStrand (σ 0) ∧ ∃ q, s q = 2 ∧ rightStrand q = z := fun z => by
    constructor
    · intro hz
      refine ⟨fun h => hnc (show rightStrand (σ⁻¹.symm 0) ∈ _ from h ▸ hz), ?_⟩
      simp only [innerBraided, List.map_map, List.mem_map, comp_apply] at hz
      obtain ⟨j, -, rfl⟩ := hz
      exact ⟨_, size_iterate_zero hs2 j, rfl⟩
    · rintro ⟨hz, q, hq, rfl⟩
      obtain ⟨e, he⟩ := (Equiv.Perm.sameCycle_inv.2 (sameCycle_of_eq_two hs2 hq)).exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at he
      simp only [innerBraided, List.map_map, List.mem_map, comp_apply]
      refine ⟨_, List.mem_range.2 ?_, congrArg rightStrand he⟩
      have hpos := minimalPeriod_pos_of_mem_periodicPts
        ((σ⁻¹ : Equiv.Perm _).injective.mem_periodicPts (0 : Fin (n + 2)))
      refine lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos)) fun hlast =>
        hz (congrArg rightStrand ?_)
      rw [hlast] at he
      refine ((Equiv.eq_symm_apply (σ⁻¹ : Equiv.Perm _)).2 ?_ : q = (σ⁻¹).symm 0)
      rw [← he, ← iterate_succ_apply' (⇑(σ⁻¹ : Equiv.Perm (Fin (n + 2)))),
        Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, iterate_minimalPeriod]
  rw [kzAssociator_eq]
  refine hF.glue_slide_closure hs hN hs2 hp hx0 hx1 g hg b hf P
    (fun z hz => hP z (hne' z hz)) ι₃ ⟨rfl, rfl, rfl⟩ hH hν (e := if b then 1 else -1)
    (by cases b <;> simp) (T := ↑u⁻¹) (E := (u : ChordSeries ℂ ((n + 2) + (n + 2))))
    (Units.inv_mul u) fun Y hY d => ?_
  rw [hu]
  exact glue_cableWordValue hs hN hs2 hp hx0 hx1 isDrinfeldSeries_kzSeries g hg b hf _ P
    (fun q hq => hP _ (hne q hq)) rfl rfl ι₃ ⟨rfl, rfl, rfl⟩ _ hnd hmem
    (by rw [← hu, Units.inv_mul]) Y hY d

end Closure

end SkeinStructure.NullType

end
