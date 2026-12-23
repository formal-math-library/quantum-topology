/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Path
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Space
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyUnion

/-!
# Isotopies of straight space in space

Straight space within one turn is space cut along a half-plane, by the upright copy of the straight
page at the angle of the time.  So a family of straight space supported off the ends of the turn
moves space with compact support, moving times and points of the page together.  Families given
near compact sets in windows that are apart from each other extend to one such isotopy.

## Main definitions

* `Coordinates.straightSpot`: the point of space of a point of straight space.
* `Coordinates.upright`: straight space within one turn, off the axis.

## Main results

* `Coordinates.exists_spaceFamily`: a supported family of straight space in space.
* `Coordinates.exists_windowFamily`: germs in separate windows extend.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Cell (straightPoint)

variable {n : ℕ}

/-- The point of space of a point of straight space: its upright copy at its time. -/
def straightSpot (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  spot n (straightPos n (straightPoint p)) p.2.2

/-- Straight space inside one turn and off the axis. -/
def upright (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ∈ Ioo (0 : ℝ) 1 ∧ (straightPos n (straightPoint p)).re < n}

theorem straightSpot_toSpace (z : ℂ) (t : ℝ) :
    straightSpot n (Cell.toSpace z t) = spot n (straightPos n z) t :=
  rfl

theorem contDiff_straightPoint : ContDiff ℝ ∞ straightPoint :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

theorem contDiff_straightSpot (n : ℕ) : ContDiff ℝ ∞ (straightSpot n) :=
  (contDiff_spot n).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.2, straightPos n (straightPoint p)))
    ((contDiff_snd.comp contDiff_snd).prodMk
      ((contDiff_straightPos n).comp contDiff_straightPoint))

theorem isOpen_upright (n : ℕ) : IsOpen (upright n) :=
  (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).inter
    (isOpen_lt (Complex.continuous_re.comp
      ((contDiff_straightPos n).continuous.comp contDiff_straightPoint.continuous))
        continuous_const)

/-- A point inside the turn is the only point of the closed turn over its point of space. -/
theorem straightSpot_inj {p q : ℝ × ℝ × ℝ} (hq : q ∈ upright n) (ht : p.2.2 ∈ Icc (0 : ℝ) 1)
    (hp : (straightPos n (straightPoint p)).re ≤ n) (h : straightSpot n p = straightSpot n q) :
    p = q := by
  have hz := congrArg (pageAt n) h
  rw [straightSpot, straightSpot, pageAt_spot hp, pageAt_spot hq.2.le] at hz
  have hlt : (straightPos n (straightPoint p)).re < n := hz ▸ hq.2
  obtain ⟨j, hj⟩ := exists_timeAt_spot hlt p.2.2
  obtain ⟨k, hk⟩ := exists_timeAt_spot hq.2 q.2.2
  have he := congrArg timeAt h
  rw [straightSpot, straightSpot, hj, hk] at he
  have hjk : ((j - k : ℤ) : ℝ) = q.2.2 - p.2.2 := by push_cast; linarith
  have h₁ : (-1 : ℝ) < (j - k : ℤ) ∧ ((j - k : ℤ) : ℝ) < 1 := by
    rw [hjk]
    constructor <;> linarith [ht.1, ht.2, hq.1.1, hq.1.2]
  have h₀ : j - k = 0 := by
    have : (-1 : ℤ) < j - k ∧ j - k < 1 := ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
    omega
  rw [h₀, Int.cast_zero] at hjk
  have hz' := congrArg (straightInv n) hz
  rw [straightInv_straightPos, straightInv_straightPos] at hz'
  obtain ⟨ha, hb⟩ := Complex.ext_iff.1 hz'
  exact Prod.ext ha (Prod.ext hb (by linarith))

theorem injOn_straightSpot (n : ℕ) : InjOn (straightSpot n) (upright n) :=
  fun _ hp _ hq h => straightSpot_inj hq (Ioo_subset_Icc_self hp.1) hp.2.le h

theorem bijective_fderiv_straightSpot {p : ℝ × ℝ × ℝ} (hp : p ∈ upright n) :
    Bijective (fderiv ℝ (straightSpot n) p) := by
  set A : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.2.2, straightPos n (straightPoint q))
  have hA : ContDiff ℝ ∞ A := (contDiff_snd.comp contDiff_snd).prodMk
    ((contDiff_straightPos n).comp contDiff_straightPoint)
  have hs : straightSpot n = (fun y : ℝ × ℂ => spot n y.2 y.1) ∘ A := rfl
  rw [hs, fderiv_comp p ((contDiff_spot n).differentiable (by simp) _)
    (hA.differentiable (by simp) _)]
  have hAinj : Injective (fderiv ℝ A p) := fun v v' e => by
    have hline : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ A p v =
        (v.2.2, straightScale n • straightPoint v) := fun v => by
      refine ((hA.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v).unique ?_
      show HasDerivAt (fun s : ℝ => A (p + s • v)) _ 0
      have e : ∀ s : ℝ, A (p + s • v) = A p + s • (v.2.2, straightScale n • straightPoint v) :=
        fun s => by
          refine Prod.ext (by simp [A]) (Complex.ext ?_ ?_) <;>
            simp [A, straightPos, straightPoint] <;> ring
      simp only [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((v.2.2, straightScale n • straightPoint v) : ℝ × ℂ)).const_add (A p)
    simp only [hline, Prod.mk.injEq] at e
    obtain ⟨ha, hb⟩ := Complex.ext_iff.1 (smul_right_injective ℂ (straightScale_pos n).ne' e.2)
    exact Prod.ext ha (Prod.ext hb e.1)
  have hinj := (injective_fderiv_spot (n := n) (y := A p) hp.2).comp hAinj
  have hinj' : Injective ((fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) (A p)).comp
      (fderiv ℝ A p)) := hinj
  exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩

/-- **A family of straight space supported inside a turn moves space.** -/
theorem exists_spaceFamily {O : Set (ℝ × ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily O Θ) (hO : IsOpen O) (hOu : O ⊆ upright n) :
    ∃ Ξ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (straightSpot n '' O) Ξ ∧
      ∀ r p, p.2.2 ∈ Icc (0 : ℝ) 1 → (straightPos n (straightPoint p)).re ≤ n →
        Ξ r (straightSpot n p) = straightSpot n (Θ r p) := by
  obtain ⟨Ξ, hΞ, hconj⟩ := hΘ.exists_conj hO (contDiff_straightSpot n).contDiffOn
    ((injOn_straightSpot n).mono hOu) fun p hp => bijective_fderiv_straightSpot (hOu hp)
  refine ⟨Ξ, hΞ, fun r p ht hp => ?_⟩
  by_cases hpO : p ∈ O
  · exact hconj r p hpO
  · rw [hΘ.eq_of_notMem r hpO, hΞ.eq_of_notMem r]
    rintro ⟨q, hq, e⟩
    exact hpO (straightSpot_inj (hOu hq) ht hp e.symm ▸ hq)

/-- **Germs in separate windows extend to one isotopy of space.**  In each window `R a` the maps
`f a r` carry `K a` into `O a` or stand still on `V a`. -/
theorem exists_windowFamily {α : Type*} [Finite α] {R O W V K : α → Set (ℝ × ℝ × ℝ)}
    {f : α → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Pairwise (Disjoint on R))
    (hRo : ∀ a, IsOpen (R a)) (hRu : ∀ a, R a ⊆ upright n)
    (hO : ∀ a, IsOpen (O a)) (hOR : ∀ a, O a ⊆ R a) (hK : ∀ a, IsCompact (K a))
    (hKR : ∀ a, K a ⊆ R a) (hW : ∀ a, IsOpen (W a)) (hKW : ∀ a, K a ⊆ W a)
    (hV : ∀ a, IsOpen (V a)) (hf : ∀ a, ContDiffOn ℝ ∞ (uncurry (f a)) (univ ×ˢ W a))
    (h0 : ∀ a, ∀ p ∈ W a, f a 0 p = p) (hfix : ∀ a s, ∀ p ∈ V a ∩ W a, f a s p = p)
    (hinj : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f a s) (K a))
    (hder : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K a, Bijective (fderiv ℝ (f a s) p))
    (hmaps : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K a, f a s p ∈ O a ∨ p ∈ V a) :
    ∃ Ξ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (straightSpot n '' ⋃ a, O a) Ξ ∧
      (∀ a, ∀ p ∈ K a, ∀ᶠ q in 𝓝 p,
        Ξ 1 (straightSpot n q) = straightSpot n (f a 1 q)) ∧
      ∀ r p, p.2.2 ∈ Icc (0 : ℝ) 1 → (straightPos n (straightPoint p)).re ≤ n →
        (∀ a, p ∉ O a) → Ξ r (straightSpot n p) = straightSpot n p := by
  have h : ∀ a, ∃ Θ, IsSupportedFamily (O a) Θ ∧ ∀ᶠ p in 𝓝ˢ (K a), Θ 1 p = f a 1 p := fun a => by
    obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending (hK a) (hW a)
      (hKW a) (hf a) (h0 a) (hO a) (hV a) (hfix a) (hinj a) (hder a) (hmaps a)
    exact ⟨Θ, hΘ, hev.mono fun p hp => by rw [hp 1, hτ]⟩
  choose Θ hΘ hev using h
  obtain ⟨Θ', hΘ', heq⟩ := exists_supportedFamily_iUnion
    (fun a b hab => (hR hab).mono (hOR a) (hOR b)) hΘ
  obtain ⟨Ξ, hΞ, hconj⟩ := exists_spaceFamily hΘ' (isOpen_iUnion hO)
    (iUnion_subset fun a => (hOR a).trans (hRu a))
  refine ⟨Ξ, hΞ, fun a p hp => ?_, fun r p ht hre hout => ?_⟩
  · filter_upwards [eventually_nhdsSet_iff_forall.1 (hev a) p hp,
      (hRo a).mem_nhds (hKR a hp)] with q hq hqR
    rw [hconj 1 q (Ioo_subset_Icc_self (hRu a hqR).1) (hRu a hqR).2.le, ← hq]
    congr 1
    by_cases hqO : q ∈ O a
    · exact heq a 1 q hqO
    · rw [(hΘ a).eq_of_notMem 1 hqO, hΘ'.eq_of_notMem 1]
      intro hmem
      obtain ⟨b, hb⟩ := mem_iUnion.1 hmem
      rcases eq_or_ne a b with rfl | hab
      · exact hqO hb
      · exact disjoint_left.1 (hR hab) hqR (hOR b hb)
  · rw [hconj r p ht hre, hΘ'.eq_of_notMem r (by simpa using hout)]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
