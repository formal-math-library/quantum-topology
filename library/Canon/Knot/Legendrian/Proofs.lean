/-
Ng's Khovanov bound on the Thurston–Bennequin number: proof.
-/
import Canon.Knot.Legendrian.Statements
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Khovanov.FrontBound.Legendrian
import Canon.Lemmas.Khovanov.HomologyNontrivial
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.Legendrian.CuspParity
import Canon.Lemmas.Legendrian.GenericFront

/-!
# Ng's bound on the Thurston–Bennequin number: proof

A Legendrian link is Legendrian isotopic to one with a generic front; such a front has an even
number of cusps, and the code of its desingularisation has no homology in the diagonals below
the writhe of the front minus half the number of cusps.
-/

open scoped Manifold
open Diagram (SameParam)
open Set

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- The writhe of a generic front is the sum of the signs of its double points in the plane. -/
theorem frontWrithe_eq_finsum {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.HasGenericFront) {ζ : EuclideanSpace ℝ (Fin 2) → ℤ}
    (hζ : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
      ζ !₂[L i s 0, L i s 2] = if 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1) :
    L.frontWrithe = ∑ᶠ p ∈ {p | ∃ i j s t, !₂[L i s 0, L i s 2] = p ∧ !₂[L j t 0, L j t 2] = p ∧
      ¬ SameParam i j s t}, ζ p := by
  have hne : ∀ {i j : Fin n} {s t : ℝ}, L i s 1 < L j t 1 → ¬ SameParam i j s t := by
    rintro i j s t h ⟨rfl, k, hk⟩
    rw [show s = t + k * (2 * Real.pi) by linarith,
      show L i (t + k * (2 * Real.pi)) = L i t from (L.periodic i).int_mul k t] at h
    exact lt_irrefl _ h
  refine finsum_mem_eq_of_bijOn (fun q => !₂[L q.1.1 q.1.2 0, L q.1.1 q.1.2 2]) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨⟨i, s⟩, j, t⟩ ⟨-, -, hx, hz, hy⟩
    exact ⟨i, j, s, t, rfl, by simp only at hx hz ⊢; rw [hx, hz], hne hy⟩
  · rintro ⟨⟨i, s⟩, j, t⟩ ⟨hs, ht, hx, hz, hy⟩ ⟨⟨i', s'⟩, j', t'⟩ ⟨hs', ht', hx', hz', hy'⟩ he
    simp only at hs ht hx hz hy hs' ht' hx' hz' hy'
    have e0 : L i s 0 = L i' s' 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    have e1 : L i s 2 = L i' s' 2 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
    have heq : ∀ {a b : Fin n} {v w : ℝ}, v ∈ Ico 0 (2 * Real.pi) → w ∈ Ico 0 (2 * Real.pi) →
        SameParam a b v w → ((a, v) : Fin n × ℝ) = (b, w) := by
      rintro a b v w hv hw ⟨rfl, k, hk⟩
      have h1 : (k : ℝ) < 1 := by
        by_contra hcon
        nlinarith [hv.2, hw.1, mul_le_mul_of_nonneg_right (not_lt.1 hcon) Real.two_pi_pos.le]
      have h2 : (-1 : ℝ) < k := by
        by_contra hcon
        nlinarith [hw.2, hv.1, mul_le_mul_of_nonneg_right (not_lt.1 hcon) Real.two_pi_pos.le]
      obtain rfl : k = 0 := by
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
      rw [hk]
    have hval : ∀ {a b : Fin n} {v w : ℝ}, v ∈ Ico 0 (2 * Real.pi) → w ∈ Ico 0 (2 * Real.pi) →
        SameParam a b v w → L a v 1 = L b w 1 := fun hv hw h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq hv hw h
      rfl
    rcases hL.2.2.2 i' i j s' s t e0.symm e1.symm hx hz with h | h | h
    · rcases hL.2.2.2 j' i j t' s t (hx'.symm.trans e0.symm) (hz'.symm.trans e1.symm) hx hz
        with h' | h' | h'
      · exact absurd ((hval ht' hs h').trans (hval hs' hs h).symm).symm hy'.ne
      · exact absurd h' (hne hy)
      · exact Prod.ext (heq hs' hs h).symm (heq ht' ht h').symm
    · exact absurd h (hne hy)
    · rcases hL.2.2.2 j' i j t' s t (hx'.symm.trans e0.symm) (hz'.symm.trans e1.symm) hx hz
        with h' | h' | h'
      · have h1 := hval hs' ht h
        have h2 := hval ht' hs h'
        linarith
      · exact absurd h' (hne hy)
      · exact absurd ((hval ht' ht h').trans (hval hs' ht h).symm).symm hy'.ne
  · rintro p ⟨i, j, s, t, hi, hj, hsp⟩
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hper : ∀ (a : Fin n) v, L a (toIcoMod hp 0 v) = L a v := fun a v => by
      rw [toIcoMod, (L.periodic a).sub_zsmul_eq]
    have hx : L i s 0 = L j t 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hi.trans hj.symm)
    have hz : L i s 2 = L j t 2 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi.trans hj.symm)
    rcases lt_or_gt_of_ne (apply_one_ne_of_frontDouble hx hz hsp) with h | h
    · refine ⟨((i, toIcoMod hp 0 s), (j, toIcoMod hp 0 t)),
        ⟨by simpa using toIcoMod_mem_Ico hp 0 s, by simpa using toIcoMod_mem_Ico hp 0 t,
          ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [hper]
      exacts [hx, hz, h, hi]
    · refine ⟨((j, toIcoMod hp 0 t), (i, toIcoMod hp 0 s)),
        ⟨by simpa using toIcoMod_mem_Ico hp 0 t, by simpa using toIcoMod_mem_Ico hp 0 s,
          ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [hper]
      exacts [hx.symm, hz.symm, h, hj]
  · rintro ⟨⟨i, s⟩, j, t⟩ ⟨-, -, hx, hz, hy⟩
    exact (hζ i j s t hx hz (hne hy)).symm

/-- **Ng's Khovanov bound.**

Route: as in the source a Legendrian isotopy makes the front generic
(`Knot.Link.exists_isLegendrian_family_generic`), its desingularisation is a diagram of the link
(`Knot.Link.exists_frontDiagram`), whose code has front data
(`Diagram.PlaneDiagram.exists_presents_frontData`), and Khovanov homology does not depend on the
diagram (`KhovanovB.nonempty_khovanovCohomology_addEquiv`). The source's proposition on vanishing is
`Diagram.PD.FrontData.subsingleton_bracketHomology`, here over every ring, by the same induction on
the crossings (`KhovanovB.FrontBound.acyclicAt_fixedFrom`). For the long exact sequence of the two
resolutions stands the cube as a cone at a crossing (`KhovanovB.FrontBound.cone_fixedFrom`).
Departures: the first Reidemeister move is replaced by cancelling a small circle in the cube
(`KhovanovB.FrontBound.exists_isSplitOff_of_partner`), and the isotopy that removes two cusps by a
count of the cusps on chains of arcs (`KhovanovB.FrontBound.exists_frontChains_true`). Some group is
non-zero (`KhovanovB.exists_nontrivial_homology`, by the Euler characteristic). -/
theorem isThurstonBennequinNumber_le_khovanovCohomology_proved {n : ℕ} (_hn : 1 ≤ n)
    (Λ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hΛ : Λ.IsLegendrian) :
    {m : ℤ | ∃ i j : ℤ, j - i = m ∧ Nontrivial (Λ.khovanovCohomology i j)}.Nonempty ∧
      BddBelow {m : ℤ | ∃ i j : ℤ, j - i = m ∧ Nontrivial (Λ.khovanovCohomology i j)} ∧
      (∃ z : ℤ, Λ.IsThurstonBennequinNumber z) ∧
      ∀ z : ℤ, Λ.IsThurstonBennequinNumber z → ∀ i j : ℤ,
        Nontrivial (Λ.khovanovCohomology i j) → z ≤ j - i := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link Λ
  have hiff : ∀ i j, Nontrivial (Λ.khovanovCohomology i j) ↔
      Nontrivial (KhovanovB.homology ℤ P o i j) := fun i j => by
    obtain ⟨e⟩ := KhovanovB.nonempty_khovanovCohomology_addEquiv Λ P o hP i j
    exact e.toEquiv.nontrivial_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, j, h⟩ := KhovanovB.exists_nontrivial_homology P o
    exact ⟨j - i, i, j, rfl, (hiff i j).2 h⟩
  · refine ((KhovanovB.finite_setOf_diagonal_homology ℤ P o).subset ?_).bddBelow
    rintro m ⟨i, j, rfl, h⟩
    exact ⟨i, j, rfl, (hiff i j).1 h⟩
  · obtain ⟨F, hF, h0, hFleg, h1, h2, h3⟩ := exists_isLegendrian_family_generic hΛ
    obtain ⟨c, hc⟩ := even_frontCuspCount (F 1) h1
    refine ⟨(F 1).frontWrithe - c, hΛ, F 1, ⟨1, F, hF, by rw [h0, reindex_one], rfl, hFleg⟩,
      ⟨hFleg 1, h1, h2, h3⟩, ?_⟩
    rw [IsFrontNumber, hc]
    push_cast
    ring
  · rintro z ⟨-, L, ⟨σ, F, hF, hF0, hF1, hFleg⟩, hgen, hz⟩ i j hnt
    have hleg : L.IsLegendrian := hF1 ▸ hFleg 1
    obtain ⟨-, h1, h2, h3⟩ := hgen
    classical
    let ζ : EuclideanSpace ℝ (Fin 2) → ℤ := fun p =>
      if ∃ i j s t, !₂[L i s 0, L i s 2] = p ∧ !₂[L j t 0, L j t 2] = p ∧
        ¬ SameParam i j s t ∧ 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1
    have hζ : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
        ζ !₂[L i s 0, L i s 2] = if 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1 := by
      intro a b s t hx hz' hne
      refine if_congr ⟨?_, fun h => ⟨a, b, s, t, rfl, by rw [hx, hz'], hne, h⟩⟩ rfl rfl
      rintro ⟨a', b', s', t', e, e', hne', hpos⟩
      have hfst : ∀ {c : Fin n} {v : ℝ}, !₂[L c v 0, L c v 2] = !₂[L a s 0, L a s 2] →
          L c v 0 = L a s 0 ∧ L c v 2 = L a s 2 := fun h =>
        ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h,
          by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h⟩
      obtain ⟨x1, z1⟩ := hfst e
      obtain ⟨x2, z2⟩ := hfst e'
      have hval : ∀ {c d : Fin n} {v w : ℝ}, SameParam c d v w →
          deriv (L c) v 0 = deriv (L d) w 0 := by
        rintro c d v w ⟨rfl, m, hm⟩
        rw [show v = w + m * (2 * Real.pi) by linarith,
          show deriv (L c) (w + m * (2 * Real.pi)) = deriv (L c) w from
            (L.periodic_deriv c).int_mul m w]
      rcases h3 a' a b s' s t x1 z1 hx hz' with h | h | h
      · rcases h3 b' a b t' s t x2 z2 hx hz' with h' | h' | h'
        · exact absurd (h.trans h'.symm) hne'
        · exact absurd h' hne
        · rwa [hval h, hval h'] at hpos
      · exact absurd h hne
      · rcases h3 b' a b t' s t x2 z2 hx hz' with h' | h' | h'
        · rwa [hval h, hval h', mul_comm] at hpos
        · exact absurd h' hne
        · exact absurd (h.trans h'.symm) hne'
    obtain ⟨P', o', hP', hw, hvan⟩ :=
      exists_isDiagramOf_subsingleton_homology_of_front hleg h1 h2 h3 ζ hζ
    rw [← frontWrithe_eq_finsum ⟨hleg, h1, h2, h3⟩ hζ] at hw
    have hiso : (Λ.reindex σ).IsotopicB L := ⟨F, hF, hF0, hF1⟩
    have hPΛ : P'.IsDiagramOf o' Λ := by
      have h := (hP'.of_isotopic hiso.symm).reindex σ⁻¹
      rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h
    obtain ⟨e⟩ := KhovanovB.nonempty_khovanovCohomology_addEquiv Λ P' o' hPΛ i j
    have hnt' : Nontrivial (KhovanovB.homology ℤ P' o' i j) := e.toEquiv.nontrivial_congr.1 hnt
    by_contra hlt
    refine (not_subsingleton (KhovanovB.homology ℤ P' o' i j)) (hvan ℤ i j ?_)
    rw [IsFrontNumber, frontCuspCount] at hz
    rw [hw]
    omega

end Knot.Link
