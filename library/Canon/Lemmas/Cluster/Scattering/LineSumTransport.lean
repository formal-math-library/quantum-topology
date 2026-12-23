import Canon.Lemmas.Cluster.Scattering.LineSum

/-!
# The sum over broken lines as a transported coefficient

Let `U z ν` be a family of coefficients that depends only on the signs at `z` of the covectors of
the degrees `≤ ν`, is `1` for `ν = 0` and `0` otherwise when these are the signs of
`r = m₀ + p*(ν)`, and changes at a generic point of a hyperplane by the bends of the diagram there.
Then `U` is the sum over broken lines `Cluster.ScatteringDiagram.lineSum`: along the line to an
arrival point with the exponent `r` the changes add up to the recursion on the last bend.

## Main results

* `Cluster.ScatteringDiagram.map_lineSum_eq`;
* `Cluster.IsGenericOn.isBehind_self`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The point `z` is just behind `y` on the line of exponent `r`, as seen by the degrees `≤ ν`:
their covectors have at `z` the signs that they have at `y`, and those of `r` where they vanish
at `y`. -/
def IsBehind (z y : ι → ℝ) (r : ι → ℤ) (ν : ex →₀ ℕ) : Prop :=
  ∀ k ≤ ν, k ≠ 0 →
    (intPairing (wallNormal k) y ≠ 0 →
      0 < intPairing (wallNormal k) y * intPairing (wallNormal k) z) ∧
    (intPairing (wallNormal k) y = 0 →
      0 < (wallHeight k r : ℝ) * intPairing (wallNormal k) z)

/-- The covector of a degree at the points of a line. -/
theorem intPairing_wallNormal_add_smul (n : ex →₀ ℕ) (y : ι → ℝ) (t : ℝ) (r : ι → ℤ) :
    intPairing (wallNormal n) (y + t • fun i => (r i : ℝ)) =
      intPairing (wallNormal n) y + t * wallHeight n r := by
  rw [intPairing_add_right, intPairing_smul_right, intPairing_intCast, dotProduct_comm,
    wallHeight]

/-- The covector of a multiple at a point. -/
theorem intPairing_wallNormal_nsmul (g : ℕ) (n : ex →₀ ℕ) (y : ι → ℝ) :
    intPairing (wallNormal (g • n)) y = g * intPairing (wallNormal n) y := by
  rw [wallNormal_nsmul, intPairing_zsmul_left, Int.cast_natCast]

/-- The height over a multiple. -/
theorem wallHeight_nsmul_left (g : ℕ) (n : ex →₀ ℕ) (r : ι → ℤ) :
    wallHeight (g • n) r = g * wallHeight n r := by
  rw [wallHeight, wallHeight, wallNormal_nsmul, dotProduct_smul, smul_eq_mul]

namespace ScatteringDiagram

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
  {𝔇 : ScatteringDiagram B k} {q : kˣ} {m₀ : ι → ℤ}

open Classical in
/-- A family that is constant between the hyperplanes, trivial at infinity on the line and changes
by the bends at generic points is the sum over broken lines. -/
theorem map_lineSum_eq (hB : ∀ i j : ex, B i j = -B j i) {K : Type*} [CommRing K] (φ : k →+* K)
    (U : (ι → ℝ) → (ex →₀ ℕ) → K)
    (hsign : ∀ (ν : ex →₀ ℕ) (z z' : ι → ℝ),
      (∀ n ≤ ν, n ≠ 0 → 0 < intPairing (wallNormal n) z * intPairing (wallNormal n) z') →
      U z ν = U z' ν)
    (hinf : ∀ (ν : ex →₀ ℕ) (z : ι → ℝ),
      (∀ n ≤ ν, n ≠ 0 → intPairing (wallNormal n) z ≠ 0 ∧
        0 ≤ (wallHeight n (m₀ + wallExponent B ν) : ℝ) * intPairing (wallNormal n) z) →
      U z ν = if ν = 0 then 1 else 0)
    (hcross : ∀ (ν n : ex →₀ ℕ), Finset.univ.gcd n = 1 → n ≤ ν →
      wallHeight n (m₀ + wallExponent B ν) ≠ 0 →
      ∀ x z₀ z₁ : ι → ℝ, IsGenericOn (wallNormal n) x →
        IsBehind z₀ x (-(m₀ + wallExponent B ν)) ν →
        IsBehind z₁ x (m₀ + wallExponent B ν) ν →
        U z₀ ν = U z₁ ν + ∑ p ∈ (bendDegrees ν).filter (fun p => p.1 = n),
          U z₁ (ν - p.2 • p.1) *
            φ (𝔇.bendCoeff q x p.1 (m₀ + wallExponent B (ν - p.2 • p.1)) p.2)) :
    ∀ (ν : ex →₀ ℕ) (y z : ι → ℝ), IsArrivalPoint y (m₀ + wallExponent B ν) →
      IsBehind z y (m₀ + wallExponent B ν) ν → φ (𝔇.lineSum q m₀ y ν) = U z ν := by
  intro ν
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro y z hy hz
    set r := m₀ + wallExponent B ν with hr
    let a : (ex →₀ ℕ) → ℝ := fun n => intPairing (wallNormal n) y
    let h : (ex →₀ ℕ) → ℝ := fun n => (wallHeight n r : ℝ)
    let s : (ex →₀ ℕ) → ℝ := fun n => -a n / h n
    let pt : ℝ → ι → ℝ := fun t => y + t • fun i => (r i : ℝ)
    have hpt : ∀ n t, intPairing (wallNormal n) (pt t) = a n + t * h n :=
      fun n t => intPairing_wallNormal_add_smul n y t r
    have hptg : ∀ (g : ℕ) n t,
        intPairing (wallNormal (g • n)) (pt t) = g * (a n + t * h n) :=
      fun g n t => by rw [intPairing_wallNormal_nsmul, hpt]
    -- the times at which the line meets a hyperplane of a degree `≤ ν`
    let T : Finset (ex →₀ ℕ) := (Finset.Iic ν).filter fun n =>
      Finset.univ.gcd n = 1 ∧ wallHeight n r ≠ 0
    have hTmem : ∀ n, n ∈ T ↔ n ≤ ν ∧ Finset.univ.gcd n = 1 ∧ wallHeight n r ≠ 0 := fun n =>
      Finset.mem_filter.trans (by rw [Finset.mem_Iic])
    have hzero : ∀ (t : ℝ), ∀ n ≤ ν, Finset.univ.gcd n = 1 → a n + t * h n = 0 →
        n ∈ T ∧ t = s n := by
      intro t n hle hn h0
      have hn0 : n ≠ 0 := fun h => (degree_pos_of_gcd_eq_one hn).ne' (by rw [h, map_zero])
      obtain ⟨h1, h2⟩ := bend_point_spec hy hn0 (s := t) (by rw [← h0, ← hpt])
      exact ⟨(hTmem n).2 ⟨hle, hn, h1⟩, h2⟩
    have hns : ∀ n ∈ T, ∀ t, a n + t * h n = (t - s n) * h n := by
      intro n hn t
      have hne : h n ≠ 0 := Int.cast_ne_zero.2 ((hTmem n).1 hn).2.2
      simp only [s]
      field_simp
      ring
    -- two points of the line with no such time between them have the same signs
    have hseg : ∀ (t t' : ℝ), t ≤ t' → ∀ n ≤ ν, Finset.univ.gcd n = 1 →
        (n ∈ T → s n < t ∨ t' < s n) → 0 < (a n + t * h n) * (a n + t' * h n) := by
      intro t t' htt n hle hn hout
      by_cases hnT : n ∈ T
      · rw [hns n hnT, hns n hnT]
        have h2 : 0 < h n * h n := mul_self_pos.2 (Int.cast_ne_zero.2 ((hTmem n).1 hnT).2.2)
        rcases hout hnT with h1 | h1
        · nlinarith [mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 (h1.trans_le htt))) h2]
        · nlinarith [mul_pos (mul_pos (sub_pos.2 (htt.trans_lt h1)) (sub_pos.2 h1)) h2]
      · have h0 : h n = 0 := by
          by_contra hne
          exact hnT ((hTmem n).2 ⟨hle, hn, fun h' => hne (by simp [h, h'])⟩)
        have ha : a n ≠ 0 := fun ha => hnT (hzero 0 n hle hn (by simp [ha])).1
        simpa [h0] using mul_self_pos.2 ha
    have hprim : ∀ n ≤ ν, n ≠ 0 → ∃ (g : ℕ) (p : ex →₀ ℕ), 0 < (g : ℝ) ∧ p ≤ ν ∧
        Finset.univ.gcd p = 1 ∧ n = g • p := by
      intro n hle hn
      obtain ⟨g, p, hg, hp, rfl, hpn⟩ := exists_eq_nsmul_primitive hn
      exact ⟨g, p, Nat.cast_pos.2 hg, hpn.trans hle, hp, rfl⟩
    let Term : (ex →₀ ℕ) × ℕ → K := fun p =>
      φ (𝔇.lineSum q m₀ (bendPoint y r p.1) (ν - p.2 • p.1)) *
        φ (𝔇.bendCoeff q (bendPoint y r p.1) p.1 (m₀ + wallExponent B (ν - p.2 • p.1)) p.2)
    let C : ℝ → Finset ((ex →₀ ℕ) × ℕ) := fun t =>
      (bendDegrees ν).filter fun p => wallHeight p.1 r ≠ 0 ∧ t < s p.1
    have hle_of_mem : ∀ p ∈ bendDegrees ν, p.1 ≤ ν := fun p hp => by
      obtain ⟨hj, -, hle⟩ := mem_bendDegrees.1 hp
      exact le_trans (Finsupp.le_def.2 fun i => by
        simpa using Nat.le_mul_of_pos_left (p.1 i) hj) hle
    -- the value along the line
    have main : ∀ (t : ℝ), 0 < t → (∀ n ∈ T, t ≠ s n) →
        U (pt t) ν = (if ν = 0 then 1 else 0) + ∑ p ∈ C t, Term p := by
      intro t
      induction hM : (T.filter fun n => t < s n).card using Nat.strong_induction_on
        generalizing t with
      | _ M ihM =>
      subst hM
      intro ht0 ht
      by_cases hne : (T.filter fun n => t < s n).Nonempty
      · obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image _ s hne
        obtain ⟨hn₀T, hts⟩ := Finset.mem_filter.1 hn₀
        obtain ⟨hle₀, hprim₀, hh₀⟩ := (hTmem n₀).1 hn₀T
        have hn₀0 : n₀ ≠ 0 := fun h => (degree_pos_of_gcd_eq_one hprim₀).ne' (by rw [h, map_zero])
        set s₀ := s n₀ with hs₀
        have hx0 : intPairing (wallNormal n₀) (pt s₀) = 0 := by
          rw [hpt, hns n₀ hn₀T, sub_self, zero_mul]
        have hx : IsGenericOn (wallNormal n₀) (pt s₀) := by
          obtain ⟨c, hc, hca⟩ := hy
          exact hc.add_smul hca (wallNormal_ne_zero hn₀0) hx0
        have huniq : ∀ n ∈ T, s n = s₀ → n = n₀ := by
          intro n hn hsn
          refine hx.normal_eq hprim₀ ((hTmem n).1 hn).2.1 ?_
          rw [hpt, hns n hn, hsn, sub_self, zero_mul]
        obtain ⟨t', ht', ht'min⟩ : ∃ t', s₀ < t' ∧ ∀ n ∈ T, s₀ < s n → t' < s n := by
          by_cases hne' : (T.filter fun n => s₀ < s n).Nonempty
          · obtain ⟨n₁, hn₁, hmin₁⟩ := Finset.exists_min_image _ s hne'
            have h₁ := (Finset.mem_filter.1 hn₁).2
            refine ⟨(s₀ + s n₁) / 2, by linarith, fun n hn hn' => ?_⟩
            linarith [hmin₁ n (Finset.mem_filter.2 ⟨hn, hn'⟩)]
          · exact ⟨s₀ + 1, by linarith, fun n hn hn' =>
              absurd ⟨n, Finset.mem_filter.2 ⟨hn, hn'⟩⟩ hne'⟩
        have hsplit : ∀ n ∈ T, s n < t ∨ s n = s₀ ∨ t' < s n := by
          intro n hn
          rcases lt_or_gt_of_ne (ht n hn) with hlt | hlt
          · rcases (hmin n (Finset.mem_filter.2 ⟨hn, hlt⟩)).eq_or_lt with h' | h'
            · exact Or.inr (Or.inl h'.symm)
            · exact Or.inr (Or.inr (ht'min n hn h'))
          · exact Or.inl hlt
        have ht0' : 0 < t' := by linarith
        have hlt : ∀ n ∈ T, t' < s n ↔ t < s n ∧ n ≠ n₀ := by
          intro n hn
          rcases hsplit n hn with h' | h' | h'
          · exact ⟨fun h1 => by linarith, fun h1 => by linarith [h1.1]⟩
          · obtain rfl := huniq n hn h'
            exact ⟨fun h1 => absurd h1 (not_lt.2 ht'.le), fun h1 => absurd rfl h1.2⟩
          · refine ⟨fun _ => ⟨by linarith, fun he => ?_⟩, fun _ => h'⟩
            subst he
            linarith
        have ht'ne : ∀ n ∈ T, t' ≠ s n := by
          intro n hn he
          rcases hsplit n hn with h' | h' | h' <;> linarith
        have hcard : (T.filter fun n => t' < s n).card < (T.filter fun n => t < s n).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun n hn => ?_) |>.2
            ⟨n₀, hn₀, fun hn => ?_⟩)
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
            exact Finset.mem_filter.2 ⟨h1, ((hlt n h1).1 h2).1⟩
          · linarith [(Finset.mem_filter.1 hn).2]
        have hbehind : IsBehind (pt t) (pt s₀) (-r) ν ∧ IsBehind (pt t') (pt s₀) r ν := by
          refine ⟨fun n hn hn0 => ?_, fun n hn hn0 => ?_⟩ <;>
          · obtain ⟨g, p, hg, hp, hpp, rfl⟩ := hprim n hn hn0
            simp only [hptg, wallHeight_nsmul_left, Int.cast_mul, Int.cast_natCast]
            refine ⟨fun hne0 => ?_, fun h0 => ?_⟩
            · have hnot : p ∈ T → s p ≠ s₀ := fun hpT he => hne0 (by
                rw [hns p hpT, he, sub_self, zero_mul, mul_zero])
              first
                | have := hseg t s₀ hts.le p hp hpp fun hpT => (hsplit p hpT).imp id fun h' =>
                    ht'.trans (h'.resolve_left (hnot hpT))
                  nlinarith [mul_pos (mul_pos hg hg) this]
                | have := hseg s₀ t' ht'.le p hp hpp fun hpT => (hsplit p hpT).imp
                    (fun h' => h'.trans hts) fun h' => h'.resolve_left (hnot hpT)
                  nlinarith [mul_pos (mul_pos hg hg) this]
            · obtain ⟨hpT, hsp⟩ := hzero s₀ p hp hpp ((mul_eq_zero.1 h0).resolve_left hg.ne')
              have h2 : 0 < h p * h p :=
                mul_self_pos.2 (Int.cast_ne_zero.2 ((hTmem p).1 hpT).2.2)
              have hneg : ((wallHeight p (-r) : ℤ) : ℝ) = -h p := by
                simp [wallHeight, h, neg_dotProduct]
              rw [hns p hpT, ← hsp]
              first
                | rw [hneg]
                  nlinarith [mul_pos (mul_pos (mul_pos hg hg) h2) (sub_pos.2 hts)]
                | nlinarith [mul_pos (mul_pos (mul_pos hg hg) h2) (sub_pos.2 ht')]
        rw [hcross ν n₀ hprim₀ hle₀ hh₀ (pt s₀) (pt t) (pt t') hx hbehind.1 hbehind.2,
          ihM _ hcard t' rfl ht0' ht'ne, add_assoc]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (C t) (fun p => p.1 = n₀), add_comm]
        have hCT : ∀ p ∈ bendDegrees ν, wallHeight p.1 r ≠ 0 → p.1 ∈ T := fun p hp hh =>
          (hTmem _).2 ⟨hle_of_mem p hp, (mem_bendDegrees.1 hp).2.1, hh⟩
        congr 1
        · have hfil : (bendDegrees ν).filter (fun p => p.1 = n₀) =
              (C t).filter fun p => p.1 = n₀ := by
            ext p
            simp only [C, Finset.mem_filter]
            exact ⟨fun hp => ⟨⟨hp.1, hp.2 ▸ hh₀, hp.2 ▸ hts⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
          rw [hfil]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpC, hp₀⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpd, -, -⟩ := Finset.mem_filter.1 hpC
          obtain ⟨hj, -, hple⟩ := mem_bendDegrees.1 hpd
          have hbp : bendPoint y r p.1 = pt s₀ := by rw [hp₀]; rfl
          simp only [Term, hbp]
          congr 1
          set μ := ν - p.2 • p.1
          have hμ : μ + p.2 • p.1 = ν := tsub_add_cancel_of_le hple
          have hh : wallHeight n₀ (m₀ + wallExponent B μ) = wallHeight n₀ r := by
            rw [hr, ← hμ, wallExponent_add, ← add_assoc, hp₀, wallHeight_add_nsmul hB]
          have harr : IsArrivalPoint (pt s₀) (m₀ + wallExponent B μ) :=
            ⟨_, hx, Or.inr (by rw [dotProduct_comm, ← wallHeight, hh]; exact hh₀)⟩
          refine (ih _ (degree_sub_lt_of_mem_bendDegrees hpd) μ rfl _ _ harr ?_).symm
          intro n hn hn0
          have hnν : n ≤ ν := hn.trans tsub_le_self
          obtain ⟨h1, h2⟩ := hbehind.2 n hnν hn0
          refine ⟨h1, fun h0 => ?_⟩
          obtain ⟨g, p', hg, hp', hpp', rfl⟩ := hprim n hnν hn0
          rw [intPairing_wallNormal_nsmul] at h0
          have hp'eq : p' = n₀ :=
            hx.normal_eq hprim₀ hpp' ((mul_eq_zero.1 h0).resolve_left hg.ne')
          have h3 := h2 (by rw [intPairing_wallNormal_nsmul]; exact h0)
          rw [wallHeight_nsmul_left, hp'eq] at h3 ⊢
          rwa [hh]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [C, Finset.mem_filter]
          refine ⟨fun hp => ?_, fun hp => ?_⟩
          · have := (hlt p.1 (hCT p hp.1 hp.2.1)).1 hp.2.2
            exact ⟨⟨hp.1, hp.2.1, this.1⟩, this.2⟩
          · exact ⟨hp.1.1, hp.1.2.1, (hlt p.1 (hCT p hp.1.1 hp.1.2.1)).2 ⟨hp.1.2.2, hp.2⟩⟩
      · have hempty : C t = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun p hp => hne ⟨p.1, ?_⟩
          obtain ⟨hpd, hh, hlt⟩ := Finset.mem_filter.1 hp
          exact Finset.mem_filter.2
            ⟨(hTmem _).2 ⟨hle_of_mem p hpd, (mem_bendDegrees.1 hpd).2.1, hh⟩, hlt⟩
        rw [hempty, Finset.sum_empty, add_zero]
        refine hinf ν _ fun n hn hn0 => ?_
        obtain ⟨g, p, hg, hp, hpp, rfl⟩ := hprim n hn hn0
        simp only [hptg, wallHeight_nsmul_left, ← hr, Int.cast_mul, Int.cast_natCast]
        by_cases hpT : p ∈ T
        · have hlt : s p < t :=
            lt_of_le_of_ne (not_lt.1 fun h' => hne ⟨p, Finset.mem_filter.2 ⟨hpT, h'⟩⟩)
              (ht p hpT).symm
          have hh : h p ≠ 0 := Int.cast_ne_zero.2 ((hTmem p).1 hpT).2.2
          rw [hns p hpT]
          refine ⟨mul_ne_zero hg.ne' (mul_ne_zero (sub_pos.2 hlt).ne' hh), ?_⟩
          nlinarith [mul_pos (mul_pos (mul_pos hg hg) (mul_self_pos.2 hh)) (sub_pos.2 hlt)]
        · have := hseg t t le_rfl p hp hpp fun h' => absurd h' hpT
          have h0 : h p = 0 := by
            by_contra hne'
            exact hpT ((hTmem p).2 ⟨hp, hpp, fun h' => hne' (by simp [h, h'])⟩)
          refine ⟨mul_ne_zero hg.ne' fun h' => ?_, ?_⟩
          · rw [h'] at this
            simp at this
          · rw [show (wallHeight p r : ℝ) = 0 from h0]
            simp
    -- a time before all the positive ones
    obtain ⟨t₀, ht₀, ht₀min⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ n ∈ T, 0 < s n → t₀ < s n := by
      by_cases hne : (T.filter fun n => 0 < s n).Nonempty
      · obtain ⟨n₁, hn₁, hmin₁⟩ := Finset.exists_min_image _ s hne
        have h₁ := (Finset.mem_filter.1 hn₁).2
        refine ⟨s n₁ / 2, by linarith, fun n hn hn' => ?_⟩
        linarith [hmin₁ n (Finset.mem_filter.2 ⟨hn, hn'⟩)]
      · exact ⟨1, one_pos, fun n hn hn' => absurd ⟨n, Finset.mem_filter.2 ⟨hn, hn'⟩⟩ hne⟩
    have hgood : ∀ n ∈ T, s n ≤ 0 ∨ t₀ < s n := fun n hn =>
      (le_or_gt (s n) 0).imp id (ht₀min n hn)
    have hUz : U z ν = U (pt t₀) ν := by
      refine hsign ν z _ fun n hn hn0 => ?_
      obtain ⟨h1, h2⟩ := hz n hn hn0
      obtain ⟨g, p, hg, hp, hpp, rfl⟩ := hprim n hn hn0
      simp only [hptg, intPairing_wallNormal_nsmul, wallHeight_nsmul_left, Int.cast_mul,
        Int.cast_natCast] at h1 h2 ⊢
      by_cases ha : intPairing (wallNormal p) y = 0
      · have h3 := h2 (by rw [ha, mul_zero])
        rw [show a p = 0 from ha, zero_add]
        nlinarith [mul_pos ht₀ h3]
      · have h3 := h1 (mul_ne_zero hg.ne' ha)
        have h4 : p ∈ T → s p < 0 ∨ t₀ < s p := fun hpT => (hgood p hpT).imp
          (fun h' => h'.lt_of_ne fun he => ha ((show intPairing (wallNormal p) y = a p + 0 * h p by
            simp [a]).trans (by rw [hns p hpT, he, sub_self, zero_mul]))) id
        have h5 := hseg 0 t₀ ht₀.le p hp hpp h4
        simp only [zero_mul, add_zero] at h5
        have h6 : 0 < (g : ℝ) * g * (a p * intPairing (wallNormal p) z) := by
          simp only [a]
          linarith
        have h7 := mul_pos h6 h5
        refine pos_of_mul_pos_left (b := a p * a p) ?_ (mul_self_nonneg _)
        linarith
    rw [hUz, main t₀ ht₀ fun n hn he => by rcases hgood n hn with h' | h' <;> linarith, lineSum,
      map_add, apply_ite φ, map_one, map_zero, map_sum]
    congr 1
    rw [Finset.sum_attach (bendDegrees ν) fun p => φ (if wallHeight p.1 r ≠ 0 ∧ 0 < s p.1 then
        𝔇.lineSum q m₀ (bendPoint y r p.1) (ν - p.2 • p.1) *
          𝔇.bendCoeff q (bendPoint y r p.1) p.1 (m₀ + wallExponent B (ν - p.2 • p.1)) p.2
      else 0)]
    simp only [C, Term, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hh : wallHeight p.1 r = 0
    · simp [hh]
    · have hpT : p.1 ∈ T := (hTmem _).2 ⟨hle_of_mem p hp, (mem_bendDegrees.1 hp).2.1, hh⟩
      have hiff : t₀ < s p.1 ↔ 0 < s p.1 := ⟨ht₀.trans, ht₀min _ hpT⟩
      by_cases hs : 0 < s p.1
      · rw [if_pos ⟨hh, hs⟩, if_pos ⟨hh, hiff.2 hs⟩, map_mul]
      · rw [if_neg fun h' => hs h'.2, if_neg fun h' => hs (hiff.1 h'.2), map_zero]

omit [DecidableEq ι] in
/-- A point on no rational hyperplane is behind itself. -/
theorem _root_.Cluster.IsGenericOn.isBehind_self {Q : ι → ℝ} (h : IsGenericOn 0 Q) (r : ι → ℤ)
    (ν : ex →₀ ℕ) : IsBehind Q Q r ν :=
  fun _ _ hn0 => ⟨fun hne => mul_self_pos.2 hne,
    fun h0 => absurd (h.eq_zero h0) (wallNormal_ne_zero hn0)⟩

end ScatteringDiagram

end Cluster
