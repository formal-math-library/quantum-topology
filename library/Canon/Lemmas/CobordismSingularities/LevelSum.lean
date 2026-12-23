import Canon.Lemmas.CobordismSingularities.LoopedLevel
import Canon.Lemmas.CobordismSingularities.ParametrisedSum

/-!
# Products of families of bordisms with level sets

A family of bordisms that does not use certain coordinates of `ℝ^∞` has a product with a compact
regular level set in these coordinates: a point is the sum of a point of the family and a point
of the level set.

## Main results

* `CobordismSingularities.exists_pBordSimplex_levelSum`: the product, with its vertical tangent
  spaces.
-/

open Function HigherBord
open scoped ContDiff

namespace CobordismSingularities

variable {r q c e m d l : ℕ} {K : Fin d → ℕ}

/-- The vertical vectors of a family on which a coordinate vanishes have this coordinate zero. -/
theorem extendZero_apply_eq_zero_of_mem_verticalSpace (σ : PBordSimplex r e d K l) {p : ℕ}
    (hσ : ∀ x ∈ σ.M, extendZero r x.1 p = 0) {x : Total r d l} (hx : x ∈ σ.M)
    {w : (Fin r → ℝ) × (Fin d → ℝ)} (hw : w ∈ verticalSpace σ.M x) :
    extendZero r w.1 p = 0 := by
  by_cases hp : p < r
  · obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x hx
    have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
    simp only [extendZero, hp, dif_pos] at hσ ⊢
    have hw' : fderiv ℝ F x.toAmbient (w.1, w.2, 0) = 0 := by
      change (w.1, w.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace _ _ at hw
      rwa [tangentSpace_eq_ker hF hx'] at hw
    exact hF.clm_apply_eq_zero_of_subset_level hx'
      ((ContinuousLinearMap.proj (⟨p, hp⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _)) 0
      (by rintro _ ⟨y, hy, rfl⟩; exact hσ y hy) hw'
  · simp [extendZero, hp]

/-- **The product with a level set.**  Let the family `σ` not use the coordinates selected by `L`,
and let `H` have a bounded regular zero set.  The sums of the points of `σ` and the zeros of `H`
in these coordinates form a family with the intervals of `σ`; its vertical vectors are the sums
of those of `σ` and the tangent vectors of the zero set. -/
theorem exists_pBordSimplex_levelSum [NeZero d] (σ : PBordSimplex r e d K l)
    {H : (Fin q → ℝ) → Fin c → ℝ} (hH : ContDiff ℝ ∞ H)
    (hd : ∀ v, H v = 0 → Surjective (fderiv ℝ H v)) (hb : Bornology.IsBounded (H ⁻¹' {0}))
    {L : Fin q → ℕ} (hL : Injective L) (hσ : ∀ x ∈ σ.M, ∀ j, extendZero r x.1 (L j) = 0)
    (hc : c ≤ q) (hm : m + c = e + q) :
    ∃ B ≥ r, (∀ j, L j < B) ∧ ∀ N ≥ B, ∃ ρ : PBordSimplex N m d K l, ρ.I = σ.I ∧
      ρ.M = {x | ∃ a ∈ σ.M, a.2 = x.2 ∧ ∃ s, H s = 0 ∧
        extendZero N x.1 = extendZero r a.1 + extend L s 0} ∧
      ∀ x ∈ ρ.M, ∀ a ∈ σ.M, a.2 = x.2 → ∀ s, H s = 0 →
        extendZero N x.1 = extendZero r a.1 + extend L s 0 →
        ∀ v, v ∈ verticalSpace ρ.M x ↔ ∃ w ∈ verticalSpace σ.M a, ∃ u, fderiv ℝ H s u = 0 ∧
          extendZero N v.1 = extendZero r w.1 + extend L u 0 ∧ v.2 = w.2 := by
  classical
  -- the level set at all times
  let J : ∀ i : Fin d, IntSimplex ((fun _ => 0 : Fin d → ℕ) i) 0 := fun _ =>
    IntSimplex.unitFamily 0 0
  obtain ⟨τ₀, hτ₀I, hτ₀M⟩ := exists_loopedLevel (0 : Fin d) hH hd hb (I := J)
    (fun i hi => absurd hi (by simp)) (N := q - c + d) (by simp; omega)
  let f : Fin (l + 1) → Fin (0 + 1) := fun _ => 0
  let τ := τ₀.spatial f
  have hτM : ∀ b : Total q d l, b ∈ τ.M ↔ (∀ i, 0 < b.2.1 i ∧ b.2.1 i < 1) ∧ H b.1 = 0 := by
    intro b
    change Total.map f b ∈ τ₀.M ↔ _
    rw [hτ₀M]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun i hi => absurd hi (by simp)⟩
  have hτI : ∀ b : (Fin d → ℝ) × ExtSimplex l, b ∈ boxFamily τ.I ↔ ∀ i, 0 < b.1 i ∧ b.1 i < 1 := by
    intro b
    change ((b.1, ExtSimplex.map f b.2) : (Fin d → ℝ) × ExtSimplex 0) ∈ boxFamily τ₀.I ↔ _
    rw [hτ₀I]
    exact Iff.rfl
  have hτV : ∀ b ∈ τ.M, ∀ u : Fin q → ℝ,
      ((u, 0) : (Fin q → ℝ) × (Fin d → ℝ)) ∈ verticalSpace τ.M b ↔ fderiv ℝ H b.1 u = 0 := by
    intro b hb' u
    have hb0 : Total.map f b ∈ τ₀.M := hb'
    change _ ∈ verticalSpace (Total.map f ⁻¹' τ₀.M) b ↔ _
    rw [τ₀.verticalSpace_spatial f b hb0]
    rw [hτ₀M] at hb0 ⊢
    rw [mem_verticalSpace_loopedLevel 0 hH hd hb0]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => rfl⟩⟩
  -- the coordinates
  let R : ℕ := r + (∑ j, L j) + 1
  have hLR : ∀ j, L j < R := fun j => by
    have := Finset.single_le_sum (f := L) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let ι : ℕ → ℕ := fun p => if p < R then if p ∈ Set.range L then R + p else p else 2 * p
  let L' : ℕ → ℕ := fun p => if h : p < q then L ⟨p, h⟩ else 2 * (R + p) + 1
  have hι1 : ∀ p, p < R → p ∈ Set.range L → ι p = R + p := fun p h1 h2 => by
    simp only [ι, h1, h2, if_true]
  have hι2 : ∀ p, p < R → p ∉ Set.range L → ι p = p := fun p h1 h2 => by
    simp only [ι, h1, h2, if_true, if_false]
  have hι3 : ∀ p, ¬ p < R → ι p = 2 * p := fun p h1 => by simp only [ι, h1, if_false]
  have hL1 : ∀ p (h : p < q), L' p = L ⟨p, h⟩ := fun p h => dif_pos h
  have hL2 : ∀ p, ¬ p < q → L' p = 2 * (R + p) + 1 := fun p h => dif_neg h
  have hι : Injective ι := by
    intro a b hab
    by_cases ha : a < R <;> by_cases hb : b < R
    · by_cases ha' : a ∈ Set.range L <;> by_cases hb' : b ∈ Set.range L
      · rw [hι1 a ha ha', hι1 b hb hb'] at hab; omega
      · rw [hι1 a ha ha', hι2 b hb hb'] at hab; omega
      · rw [hι2 a ha ha', hι1 b hb hb'] at hab; omega
      · rwa [hι2 a ha ha', hι2 b hb hb'] at hab
    · by_cases ha' : a ∈ Set.range L
      · rw [hι1 a ha ha', hι3 b hb] at hab; omega
      · rw [hι2 a ha ha', hι3 b hb] at hab; omega
    · by_cases hb' : b ∈ Set.range L
      · rw [hι3 a ha, hι1 b hb hb'] at hab; omega
      · rw [hι3 a ha, hι2 b hb hb'] at hab; omega
    · rw [hι3 a ha, hι3 b hb] at hab; omega
  have hL' : Injective L' := by
    intro a b hab
    by_cases ha : a < q <;> by_cases hb : b < q
    · rw [hL1 a ha, hL1 b hb] at hab
      exact congrArg Fin.val (hL hab)
    · rw [hL1 a ha, hL2 b hb] at hab
      have := hLR ⟨a, ha⟩; omega
    · rw [hL2 a ha, hL1 b hb] at hab
      have := hLR ⟨b, hb⟩; omega
    · rw [hL2 a ha, hL2 b hb] at hab; omega
  have hdis : Disjoint (Set.range ι) (Set.range L') := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
    by_cases hb : b < q
    · rw [hL1 b hb] at hab
      have hbR := hLR ⟨b, hb⟩
      by_cases ha : a < R
      · by_cases ha' : a ∈ Set.range L
        · rw [hι1 a ha ha'] at hab; omega
        · rw [hι2 a ha ha'] at hab
          exact ha' ⟨_, hab⟩
      · rw [hι3 a ha] at hab; omega
    · rw [hL2 b hb] at hab
      by_cases ha : a < R
      · by_cases ha' : a ∈ Set.range L
        · rw [hι1 a ha ha'] at hab; omega
        · rw [hι2 a ha ha'] at hab; omega
      · rw [hι3 a ha] at hab; omega
  have hιe : ∀ a : Fin r → ℝ, (∀ j, extendZero r a (L j) = 0) →
      extend ι (extendZero r a) 0 = extendZero r a := by
    intro a ha
    have h0 : ∀ p, r ≤ p → extendZero r a p = 0 := fun p hp => dif_neg (by omega)
    funext p
    by_cases hp : ∃ p', ι p' = p
    · obtain ⟨p', rfl⟩ := hp
      rw [hι.extend_apply]
      by_cases h1 : p' < R
      · by_cases h2 : p' ∈ Set.range L
        · rw [hι1 p' h1 h2, h0 (R + p') (by omega)]
          obtain ⟨j, rfl⟩ := h2
          exact ha j
        · rw [hι2 p' h1 h2]
      · rw [hι3 p' h1, h0 p' (by omega), h0 (2 * p') (by omega)]
    · rw [extend_apply' _ _ _ hp]
      by_cases h1 : p < r
      · have h2 : p ∈ Set.range L := by
          by_contra h2
          exact hp ⟨p, hι2 p (by omega) h2⟩
        obtain ⟨j, rfl⟩ := h2
        exact (ha j).symm
      · exact (h0 p (by omega)).symm
  have hLe : ∀ s : Fin q → ℝ, extend L' (extendZero q s) 0 = extend L s 0 := by
    intro s
    funext p
    by_cases hp : ∃ p', L' p' = p
    · obtain ⟨p', rfl⟩ := hp
      rw [hL'.extend_apply]
      by_cases h1 : p' < q
      · rw [hL1 p' h1, hL.extend_apply]
        exact dif_pos h1
      · rw [hL2 p' h1, extend_apply']
        · exact dif_neg h1
        · rintro ⟨j, hj⟩
          have := hLR j
          omega
    · rw [extend_apply' _ _ _ hp, extend_apply']
      rintro ⟨j, rfl⟩
      exact hp ⟨j, hL1 j j.2⟩
  refine ⟨2 * R + 1, by omega, fun j => by have := hLR j; omega, fun N hN => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have htimes : ∀ t : Fin d → ℝ, (fun i : Fin d => t ⟨0 + i, by omega⟩) = t := fun t =>
    funext fun i => congrArg t (Fin.ext (Nat.zero_add _))
  have hint : ∀ (i i' : Fin d) (_ : i' = i) (j : Fin (K i' + 1)) (s : ExtSimplex l) (t : ℝ),
      (σ.I i').a j s ≤ t → t ≤ (σ.I i').b j s → ∃ j', (σ.I i).a j' s ≤ t ∧ t ≤ (σ.I i).b j' s := by
    rintro i _ rfl j s t h1 h2
    exact ⟨j, h1, h2⟩
  obtain ⟨ρ, hρI, hρM, hρV⟩ := exists_pBordSimplex_fibreSum (k := 0) (n := d) (m := m) (N := N)
    (Nat.zero_add d) (by omega) σ τ σ.I hι hL' hdis
    (fun p hp => by
      by_cases h : p ∈ Set.range L
      · rw [hι1 p (by omega) h]; omega
      · rw [hι2 p (by omega) h]; omega)
    (fun p hp => by
      rw [hL1 p hp]
      have := hLR ⟨p, hp⟩
      omega)
    (fun b _ i hi => absurd hi (Nat.not_lt_zero _)) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun b hb' t _ ht => (hτM _).2 ⟨(hτI _).1 ht, ((hτM b).1 hb').2⟩)
    (fun p hp => by rw [htimes]; exact hp)
    (fun i => hint i _ (Fin.ext (Nat.zero_add _)))
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  simp only [htimes, Nat.not_lt_zero, false_implies, implies_true, true_and] at hρM hρV
  have hw : ∀ a ∈ σ.M, ∀ w ∈ verticalSpace σ.M a, ∀ j, extendZero r w.1 (L j) = 0 :=
    fun a ha w hw j => extendZero_apply_eq_zero_of_mem_verticalSpace σ (fun x hx => hσ x hx j) ha hw
  let b : (Fin q → ℝ) → ExtSimplex l → Total q d l := fun s t => (s, fun _ => 1 / 2, t)
  have hbM : ∀ s t, H s = 0 → b s t ∈ τ.M := fun s t hs =>
    (hτM _).2 ⟨fun _ => ⟨by norm_num [b], by norm_num [b]⟩, hs⟩
  refine ⟨ρ, hρI, ?_, fun x hx a ha hax s hs hxs v => ?_⟩
  · rw [hρM]
    ext x
    constructor
    · rintro ⟨-, a, ha, hax, b, hb', -, h⟩
      refine ⟨a, ha, hax, b.1, ((hτM b).1 hb').2, ?_⟩
      rw [h, hιe _ fun j => hσ a ha j, hLe]
    · rintro ⟨a, ha, hax, s, hs, h⟩
      refine ⟨hax ▸ σ.subset_box a ha, a, ha, hax, b s x.2.2, hbM s _ hs, rfl, ?_⟩
      rw [h, hιe _ fun j => hσ a ha j, hLe]
  · have hx' : extendZero (N + 1) x.1 =
        extend ι (extendZero r a.1) 0 + extend L' (extendZero q (b s x.2.2).1) 0 := by
      rw [hxs, hιe _ fun j => hσ a ha j, hLe]
    rw [hρV x hx a ha hax (b s x.2.2) (hbM s _ hs) rfl hx' v]
    refine exists_congr fun w => and_congr_right fun hwV => exists_congr fun u => ?_
    rw [hτV _ (hbM s _ hs), hιe _ (hw a ha w hwV), hLe]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => funext fun i => ?_, ?_⟩
    · exact (congrArg v.2 (Fin.ext (Nat.zero_add _).symm)).trans (h i)
    · rintro h i
      exact (congrArg v.2 (Fin.ext (Nat.zero_add _))).trans (congrFun h i)

end CobordismSingularities
