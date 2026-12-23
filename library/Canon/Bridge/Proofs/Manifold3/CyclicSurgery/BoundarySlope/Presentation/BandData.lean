/-
The surface and the strands in the group of a band side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Injective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.BandSide

/-!
# The data of a band side

An injective homomorphism of the free product of the capped tubed surface and the letters into
the first piece, as the compression gives it, lifts the surface and the strands.  Forgetting the
letters the lifted surface is the capped one, the strands correspond to the tube and the letters,
each circle at the lower end of a strand is conjugate to its letter or the inverse, and the
surface and any one strand generate.  These are the hypotheses of `exists_bandSide`.

## Main results

* `CyclicSurgery.Split.range_tubedHomOne_le`: the surface and its strand give a tubed surface.
* `CyclicSurgery.Split.exists_bandData`: the data.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

/-- A subgroup with the surface and a strand of the first piece has the image of the group of the
surface tubed along that strand. -/
theorem range_tubedHomOne_le {M : Type} [TopologicalSpace M] [T2Space M] (S : Split M)
    [PathConnectedSpace S.surface] (x₀ : S.surface) (i : ℕ)
    (H : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)))
    (hd : ∀ d, S.surfaceHomOne x₀ d ∈ H) (hs : S.strandOne x₀ i ∈ H) :
    (S.tubedHomOne x₀ i).range ≤ H := by
  set A : Set M := S.surface ∪ ⋃ l ∈ ({2 * i + 1} : Finset ℕ), S.annulus l
  have hT : S.tubedAt (2 * i + 1) ⊆ A := union_subset subset_union_left
    fun y hy => Or.inr (mem_iUnion₂.2 ⟨_, Finset.mem_singleton_self _, hy⟩)
  have hA : A ⊆ S.pieceOne := union_subset inter_subset_left (iUnion₂_subset fun l hl => by
    obtain rfl := Finset.mem_singleton.1 hl
    exact S.annulus_subset_pieceOne (odd_two_mul_add_one i))
  let ρ : FundamentalGroup A (Set.inclusion subset_union_left x₀) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) :=
    FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ _
  have htop : ⊤ ≤ H.comap ρ := by
    rw [← S.closure_surface_strands_eq_top x₀ {2 * i + 1}, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨d, rfl⟩
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
      show _ ∈ H
      exact hd (fromPath (Path.Homotopic.Quotient.mk p))
    · rintro _ ⟨⟨l, hl⟩, rfl⟩
      obtain rfl := Finset.mem_singleton.1 hl
      show _ ∈ H
      convert hs using 1
      refine congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => Subtype.ext ?_)))
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
  rintro _ ⟨g, rfl⟩
  have h := htop (Subgroup.mem_top
    (FundamentalGroup.map (⟨Set.inclusion hT, continuous_inclusion hT⟩ : C(_, A)) _ g))
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact h

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
  (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1)

include hor hbd h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo in
/-- **The data of a band side.**  Let `h` be as `exists_bandHom` gives it and injective.  The
surface and the strands lift by `h`; the lifted surface is the capped tubed one when the letters
are forgotten; the strand `i` stands for the tube and the others for the letters, up to which
their lower circles are conjugate; and surface and any one strand generate. -/
theorem exists_bandData {i : ℕ} (hi : i < S.num) {U : Type}
    (idx : S.otherCircles (2 * i + 1) → U) (hidx : Surjective idx)
    (hmod : ∀ k k' : S.otherCircles (2 * i + 1), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num])
    (h : Monoid.Coprod (FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀) ⧸
        S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1))) (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hdef : ∀ g, ∃ k ∈ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1)),
      h (.inl (QuotientGroup.mk g)) = S.tubedHomOne x₀ i (g * k))
    (hrange : h.range = (S.tubedHomOne x₀ i).range)
    (hcirc : ∀ (k : S.otherCircles (2 * i + 1)) (f : C(Circle, S.tubedAt (2 * i + 1))),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ c ∈ (S.tubedHomOne x₀ i).range,
          S.tubedHomOne x₀ i y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
            S.tubedHomOne x₀ i y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹)
    (hh : Injective h) :
    ∃ (ip : FundamentalGroup S.surface x₀ →* Monoid.Coprod (FundamentalGroup (S.tubedAt (2 * i + 1))
        (S.intoTubed (2 * i + 1) x₀) ⧸ S.circleKernel (S.intoTubed (2 * i + 1) x₀)
          (S.otherCircles (2 * i + 1))) (FreeGroup U))
      (str : ℕ → Monoid.Coprod (FundamentalGroup (S.tubedAt (2 * i + 1))
        (S.intoTubed (2 * i + 1) x₀) ⧸ S.circleKernel (S.intoTubed (2 * i + 1) x₀)
          (S.otherCircles (2 * i + 1))) (FreeGroup U))
      (σ : Fin S.num → Option U),
      (∀ d, h (ip d) = S.surfaceHomOne x₀ d) ∧ (∀ j, h (str j) = S.strandOne x₀ j) ∧
      (∀ d, Monoid.Coprod.lift (MonoidHom.id _) (1 : FreeGroup U →* _) (ip d) =
        S.toBand (2 * i + 1) x₀ d) ∧
      Bijective σ ∧ σ ⟨i, hi⟩ = none ∧
      (∀ j, σ j = none →
        RepresentsLoop (S.loop x₀ (2 * j)) (S.surfaceCircle (2 * i + 1))) ∧
      (∀ j u, σ j = some u → ∃ (z : Monoid.Coprod (FundamentalGroup (S.tubedAt (2 * i + 1))
          (S.intoTubed (2 * i + 1) x₀) ⧸ S.circleKernel (S.intoTubed (2 * i + 1) x₀)
            (S.otherCircles (2 * i + 1))) (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
        ip (S.loop x₀ (2 * j)) = z * Monoid.Coprod.inr (FreeGroup.of u) ^ ε * z⁻¹) ∧
      ∀ j, Subgroup.closure (insert (str j) (range ip)) = ⊤ := by
  classical
  set B := FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀) ⧸
    S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1))
  set κ := S.tubedHomOne x₀ i
  have hM : TopManifold.IsTopologicalManifold 3 M := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  have := isPathConnected_iff_pathConnectedSpace.1 (S.isPathConnected_tubedAt hsurf (2 * i + 1))
  have hκ : ∀ d, κ (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ d) = S.surfaceHomOne x₀ d :=
    fun d => DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) d
  have hsd : ∀ d, S.surfaceHomOne x₀ d ∈ h.range := fun d => hrange ▸ ⟨_, hκ d⟩
  have hreach : ∀ p q, S.strandOne x₀ q ∈ (S.tubedHomOne x₀ p).range := fun p q =>
    S.strand_mem_range_tubedAt hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo
      (odd_two_mul_add_one p) (odd_two_mul_add_one q)
  obtain ⟨ip, str, hip, hstr⟩ :=
    S.exists_lift_surface_strands x₀ h hh hsd fun j => hrange ▸ hreach i j
  -- a circle is conjugate to its letter or the inverse
  have hconj : ∀ (k : S.otherCircles (2 * i + 1)) (p : ℕ), (k : ℕ) ≡ p + 1 [MOD 2 * S.num] →
      ∃ (z : Monoid.Coprod B (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
        ip (S.loop x₀ p) = z * Monoid.Coprod.inr (FreeGroup.of (idx k)) ^ ε * z⁻¹ := by
    intro k p hp
    obtain ⟨c, hc, hy⟩ := hcirc k ((S.intoTubed (2 * i + 1)).comp (S.circleMap p))
      (fun u => DFunLike.congr_fun (S.circle_eq_of_modEq hp.symm) u) _
      ((S.representsLoop_loop x₀ p).map (S.intoTubed (2 * i + 1)))
    rw [← hrange] at hc
    obtain ⟨z, rfl⟩ := hc
    rw [hκ, ← hip] at hy
    rcases hy with hy | hy
    exacts [⟨z, 1, .inl rfl, hh (by simpa using hy)⟩, ⟨z, -1, .inr rfl, hh (by simpa using hy)⟩]
  -- two circles with one letter are the ends of one strand
  have hends : ∀ (k k' : S.otherCircles (2 * i + 1)) (p q : ℕ), idx k = idx k' →
      p < 2 * S.num → q < 2 * S.num → (k : ℕ) ≡ p + 1 [MOD 2 * S.num] →
      (k' : ℕ) ≡ q + 1 [MOD 2 * S.num] → q = p ∨ (Even p ∧ Odd q) ∨ (Odd p ∧ Even q) := by
    intro k k' p q hkk hp hq hkp hkq
    obtain ⟨z, ε, hε, hz⟩ := hconj k p hkp
    obtain ⟨z', ε', hε', hz'⟩ := hconj k' q hkq
    rw [← hkk] at hz'
    have hee : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have he : z' * z⁻¹ * ip (S.loop x₀ p) * (z' * z⁻¹)⁻¹ =
        ip (S.loop x₀ q) ^ (ε' * ε) := by
      have hee' : ε' * (ε' * ε) = ε := by
        rw [← mul_assoc, show ε' * ε' = 1 by rcases hε' with rfl | rfl <;> rfl, one_mul]
      rw [hz, hz', conj_zpow, ← zpow_mul, hee']
      group
    have he' := congrArg h he
    simp only [map_mul h, map_inv h, map_zpow h, hip] at he'
    obtain ⟨-, m, ⟨rfl, -⟩ | ⟨j, rfl, rfl, -⟩ | ⟨j, rfl, rfl, -⟩⟩ :=
      S.exists_strandOne_of_conj x₀ hM h₁ h₂ hflat hinj hs hmal htwo _ hp hq
        (by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp) he'
    exacts [.inl rfl, .inr (.inl ⟨even_two_mul j, odd_two_mul_add_one j⟩),
      .inr (.inr ⟨odd_two_mul_add_one j, even_two_mul j⟩)]
  -- the strands and the letters
  have hlow : ∀ j : Fin S.num, (j : ℕ) ≠ i → 2 * (j : ℕ) + 1 ∈ S.otherCircles (2 * i + 1) :=
    fun j hj => S.filledCircles_erase_subset hi
      ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_range.2 j.2⟩, .inl rfl⟩
  let σ : Fin S.num → Option U := fun j =>
    if hj : (j : ℕ) = i then none else some (idx ⟨_, hlow j hj⟩)
  have hnone : ∀ {j}, σ j = none → (j : ℕ) = i := fun {j} hj => by_contra fun hne => by
    simp [σ, hne] at hj
  have hσi : Injective σ := fun j j' hjj => by
    refine Fin.ext ?_
    by_cases hj : (j : ℕ) = i
    · rw [hj, hnone (j := j') (hjj ▸ by simp [σ, hj])]
    by_cases hj' : (j' : ℕ) = i
    · exact absurd (hnone (j := j) (hjj.symm ▸ by simp [σ, hj'])) hj
    simp only [σ, dif_neg hj, dif_neg hj', Option.some.injEq] at hjj
    rcases hends _ _ (2 * j) (2 * j') hjj (by omega) (by omega) (Nat.ModEq.refl _)
      (Nat.ModEq.refl _) with e | ⟨-, e⟩ | ⟨e, -⟩
    · omega
    all_goals exact absurd (even_two_mul _) (Nat.not_even_iff_odd.2 e)
  have hsome : ∀ (k : S.otherCircles (2 * i + 1)) (m : ℕ) (hm : m < S.num), m ≠ i →
      (k : ℕ) ≡ 2 * m + 1 [MOD 2 * S.num] → σ ⟨m, hm⟩ = some (idx k) := fun k m hm hne hk => by
    simp only [σ, dif_neg hne, Option.some.injEq]
    exact (hmod _ _ hk).symm
  have hσs : Surjective σ := by
    rintro (_ | u)
    · exact ⟨⟨i, hi⟩, dif_pos rfl⟩
    obtain ⟨k, rfl⟩ := hidx u
    obtain ⟨k', hkk, hne⟩ := hpair k
    obtain ⟨_, ⟨m, hm, rfl | rfl⟩, hk⟩ := S.exists_filledCircles_erase_modEq k.2
    · obtain ⟨hmi, hm⟩ := Finset.mem_erase.1 hm
      exact ⟨⟨m, Finset.mem_range.1 hm⟩, hsome k m _ hmi hk⟩
    obtain ⟨_, ⟨m', hm', rfl | rfl⟩, hk'⟩ := S.exists_filledCircles_erase_modEq k'.2
    · obtain ⟨hmi, hm'⟩ := Finset.mem_erase.1 hm'
      exact ⟨⟨m', Finset.mem_range.1 hm'⟩, (hsome k' m' _ hmi hk').trans (congrArg some hkk)⟩
    have hm₁ := Finset.mem_range.1 (Finset.mem_erase.1 hm).2
    have hm₂ := Finset.mem_range.1 (Finset.mem_erase.1 hm').2
    exfalso
    rcases hends k k' (2 * m + 1) (2 * m' + 1) hkk.symm (by omega) (by omega) hk hk' with
      e | ⟨e, -⟩ | ⟨-, e⟩
    · obtain rfl : m' = m := by omega
      exact hne (hk'.trans hk.symm)
    all_goals exact absurd (odd_two_mul_add_one _) (Nat.not_odd_iff_even.2 e)
  -- what the circles kill comes from forgetting the letters
  set kill := Monoid.Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B)
  let N := (kill.ker.map h).comap κ
  have hNn : N.Normal := ⟨fun n hn g => by
    obtain ⟨w, hw⟩ : κ g ∈ h.range := hrange ▸ ⟨g, rfl⟩
    obtain ⟨v, hv, hv'⟩ := Subgroup.mem_comap.1 hn
    refine Subgroup.mem_comap.2 ⟨w * v * w⁻¹, (MonoidHom.normal_ker kill).conj_mem v hv w, ?_⟩
    simp only [map_mul, map_inv, hw, hv']⟩
  have hK : S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1)) ≤ N := by
    refine le_of_le_of_eq (S.circleKernel_le_of_representsLoop (QuotientGroup.mk' N)
      fun k hk f hf => ?_) (QuotientGroup.ker_mk' N)
    obtain ⟨y, hy⟩ := exists_representsLoop (S.intoTubed (2 * i + 1) x₀) f
    obtain ⟨c, hc, hcy⟩ := hcirc ⟨k, hk⟩ f hf y hy
    rw [← hrange] at hc
    obtain ⟨w, rfl⟩ := hc
    have hu : ∀ v : FreeGroup U, w * .inr v * w⁻¹ ∈ kill.ker := fun v => by simp [kill]
    refine ⟨y, hy, (QuotientGroup.eq_one_iff y).2 (Subgroup.mem_comap.2 ?_)⟩
    rcases hcy with hcy | hcy
    exacts [⟨_, hu (.of (idx ⟨k, hk⟩)), by rw [hcy]; simp⟩,
      ⟨_, hu (.of (idx ⟨k, hk⟩))⁻¹, by rw [hcy]; simp⟩]
  refine ⟨ip, str, σ, hip, hstr, fun d => ?_, ⟨hσi, hσs⟩, dif_pos rfl, fun j hj => ?_,
    fun j u hj => ?_, fun j => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := hdef (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ d)
    obtain ⟨v, hv, hv'⟩ := Subgroup.mem_comap.1 (hK hk)
    rw [map_mul, hκ, ← hip, ← hv', ← map_mul h] at hk'
    have e := congrArg kill (hh hk')
    rw [map_mul, MonoidHom.mem_ker.1 hv, mul_one, Monoid.Coprod.lift_apply_inl] at e
    exact e.symm
  · rw [hnone hj]
    exact S.representsLoop_loop x₀ (2 * i)
  · by_cases hji : (j : ℕ) = i
    · simp [σ, hji] at hj
    simp only [σ, dif_neg hji, Option.some.injEq] at hj
    exact hj ▸ hconj ⟨_, hlow j hji⟩ (2 * j) (Nat.ModEq.refl _)
  · set H := (Subgroup.closure (insert (str j) (range ip))).map h
    have hsH : ∀ d, S.surfaceHomOne x₀ d ∈ H := fun d =>
      ⟨ip d, Subgroup.subset_closure (mem_insert_of_mem _ (mem_range_self d)), hip d⟩
    have hjH := S.range_tubedHomOne_le x₀ j H hsH
      ⟨str j, Subgroup.subset_closure (mem_insert _ _), hstr j⟩
    have hiH := S.range_tubedHomOne_le x₀ i H hsH (hjH (hreach j i))
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨w', hw', hww⟩ := hiH (hrange ▸ ⟨w, rfl⟩ : h w ∈ _)
    exact hh hww ▸ hw'

end CyclicSurgery.Split

end
