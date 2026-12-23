/-
An isotopy of the end of a collar is realised by a homeomorphism of the space.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.UnitInterval

/-!
# An isotopy of an end, spread along a collar

An isotopy from the identity of the compact end of a collar, done on the levels of the collar
below a given one, is a homeomorphism of the whole space which fixes all other points and is the
end of the isotopy on the end.

## Main results

* `BordismPresentation.Generation.exists_homeomorph_of_end_isotopy`: the homeomorphism.
-/

open Set Function Filter Topology Manifold
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace F]
  [CompactSpace F] {c : EuclideanHalfSpace 1 × F → X}

/-- A level-preserving homeomorphism of `[0, 1] × F` which is the identity at time `0`, spread
along a collar of `F` below the level `a`, gives a homeomorphism of the space which is its end at
time `1` on the end and fixes all points from the level `a` on and outside the collar. -/
theorem exists_homeomorph_of_end_isotopy (hc : IsOpenEmbedding c) (Φ : I × F ≃ₜ I × F)
    (hΦ : ∀ p, (Φ p).1 = p.1) (hΦ0 : ∀ y, Φ (0, y) = (0, y)) {a : ℝ} (ha : 0 < a) :
    ∃ G : X ≃ₜ X, (∀ y, G (c (halfLineMk 0, y)) = c (halfLineMk 0, (Φ (1, y)).2)) ∧
      ∀ x, (∀ p, c p = x → a ≤ halfLineCoord p.1) → G x = x := by
  let u : EuclideanHalfSpace 1 → I := fun t => projIcc 0 1 zero_le_one (1 - halfLineCoord t / a)
  have huc : Continuous u :=
    continuous_projIcc.comp (continuous_const.sub (continuous_halfLineCoord.div_const a))
  let A : EuclideanHalfSpace 1 × F → EuclideanHalfSpace 1 × F := fun q =>
    (q.1, (Φ (u q.1, q.2)).2)
  have hAc : Continuous A :=
    continuous_fst.prodMk (continuous_snd.comp (Φ.continuous.comp
      ((huc.comp continuous_fst).prodMk continuous_snd)))
  have hΦs : ∀ s y, Φ (s, y) = (s, (Φ (s, y)).2) := fun s y => Prod.ext (hΦ _) rfl
  have hA : Bijective A := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁' : p.1 = q.1 := h₁
      have h₂' : (Φ (u p.1, p.2)).2 = (Φ (u q.1, q.2)).2 := h₂
      have h' : Φ (u p.1, p.2) = Φ (u q.1, q.2) :=
        Prod.ext (by rw [hΦ, hΦ, h₁']) h₂'
      exact Prod.ext h₁' (congrArg Prod.snd (Φ.injective h') :)
    · obtain ⟨⟨s, y⟩, hy⟩ := Φ.surjective (u q.1, q.2)
      obtain rfl : s = u q.1 := (hΦ (s, y)).symm.trans (congrArg Prod.fst hy)
      refine ⟨(q.1, y), Prod.ext rfl ?_⟩
      show (Φ (u q.1, y)).2 = q.2
      rw [hy]
  let g : X → X := extend c (c ∘ A) id
  have hgc : ∀ q, g (c q) = c (A q) := fun q => hc.injective.extend_apply _ _ q
  have hgout : ∀ x ∉ range c, g x = x := fun x hx => extend_apply' _ _ _ hx
  have hfix : ∀ q : EuclideanHalfSpace 1 × F, a ≤ halfLineCoord q.1 → A q = q := fun q hq => by
    have h0 : u q.1 = 0 :=
      projIcc_of_le_left _ (by rw [sub_nonpos, one_le_div ha]; exact hq)
    show (q.1, (Φ (u q.1, q.2)).2) = q
    rw [h0, hΦ0]
  set K := c '' {q | halfLineCoord q.1 ≤ a}
  have hK : IsClosed K := by
    have h : {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a} =
        (halfLineMk '' Icc 0 a) ×ˢ univ := by
      ext q
      refine ⟨fun h => ⟨⟨halfLineCoord q.1, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩,
        mem_univ _⟩, ?_⟩
      rintro ⟨⟨t, ht, htq⟩, -⟩
      show halfLineCoord q.1 ≤ a
      rw [← htq, halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2
    exact ((h ▸ (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ :
      IsCompact {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a}).image
        hc.continuous).isClosed
  have hgK : ∀ x ∉ K, g x = x := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hgc, hfix q (le_of_lt (not_le.1 fun h => hx ⟨q, h, rfl⟩))]
    · exact hgout x h
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun x => by
    by_cases h : x ∈ K
    · obtain ⟨q, -, rfl⟩ := h
      rw [hc.continuousAt_iff.symm]
      exact (hc.continuous.comp hAc).continuousAt.congr (Eventually.of_forall fun p => (hgc p).symm)
    · exact continuousAt_id.congr (eventually_of_mem (hK.isOpen_compl.mem_nhds h)
        fun y hy => (hgK y hy).symm)
  have hgb : Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [hgc, hgc] at hxy
        rw [hA.1 (hc.injective hxy)]
      · obtain ⟨a, rfl⟩ := hx
        rw [hgc, hgout y hy] at hxy
        exact absurd (mem_range_self _) (hxy ▸ hy)
      · obtain ⟨b, rfl⟩ := hy
        rw [hgc, hgout x hx] at hxy
        exact absurd (mem_range_self _) (hxy ▸ hx)
      · rwa [hgout x hx, hgout y hy] at hxy
    · by_cases hy : y ∈ range c
      · obtain ⟨b, rfl⟩ := hy
        obtain ⟨a, rfl⟩ := hA.2 b
        exact ⟨c a, hgc a⟩
      · exact ⟨y, hgout y hy⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgcont, fun y => ?_,
    fun x hx => ?_⟩
  swap
  · show g x = x
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hgc, hfix q (hx q rfl)]
    · exact hgout x h
  show g (c (halfLineMk 0, y)) = _
  rw [hgc]
  refine congrArg c (Prod.ext rfl ?_)
  show (Φ (u (halfLineMk 0), y)).2 = _
  rw [show u (halfLineMk 0) = 1 from by
    show projIcc 0 1 zero_le_one (1 - halfLineCoord (halfLineMk 0) / a) = 1
    rw [halfLineCoord_mk_of_nonneg le_rfl, zero_div, sub_zero]
    exact projIcc_of_right_le _ le_rfl]

end BordismPresentation.Generation
