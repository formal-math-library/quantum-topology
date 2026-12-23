/-
Finiteness of the counted curves and of the ends from that of the moduli spaces of index one.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.CountModule.EndChords
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends

/-!
# Finitely many counted curves and ends

On a provincially admissible diagram the classes of curves with given ends and chords are
finitely many, and a curve satisfies the hypotheses on its chords.  So if the moduli spaces of
index one are finite, so are all counted curves, and the ends of the four kinds.

## Main results

* `BorderedFloer.finite_counted`: the counted curves.
* `BorderedFloer.finite_ends`: the ends of the four kinds.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram HeegaardFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {V : Set H.Surface}
  (hadm : H.IsProvinciallyAdmissible) (hV : V ∈ 𝓝 H.puncture) (hJ : J ∈ H.structuresSplitOver V)
  (hfin : ∀ (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
    (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
      H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite)
include hadm hV hJ hfin

/-- The counted curves with given ends and chords are finitely many. -/
theorem finite_counted (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    {O | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ O ∈ H.imageModuliSpace J x y n ρs}.Finite := by
  obtain ⟨s, hs, hsfin, hcov⟩ := DomainCorners.finite_domains hadm hV x y ρs
  refine Finite.subset ((hsfin.sep fun n => H.embeddedIndex x y n ρs = 1).biUnion
    (t := fun n => H.imageModuliSpace J x y n ρs) fun n hn => ?_) ?_
  · obtain ⟨J', hJ', X, _, _, Pm, Pp, E, u, v, hc, -⟩ := hs hn.1
    obtain ⟨_, _⟩ := hc.source
    exact hfin x y n ρs hc.nonempty_chords (isStronglyBoundaryMonotone_of_isChordChain
      (isChordChain_of_isCurve hc hV fun s hs a ha w => (hJ'.2 s hs).2 a ha w)) hn.2
  · rintro O ⟨n, hn, hO⟩
    obtain ⟨C, ⟨X, _, _, Pm, Pp, E, u, v, hc, hd, -⟩, -⟩ := id hO
    obtain ⟨n', hn', he⟩ := hcov n ⟨J, hJ, X, inferInstance, inferInstance, Pm, Pp, E, u, v, hc, hd⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd'⟩ := hs hn'
    exact mem_biUnion ⟨hn', embeddedIndex_congr he ▸ hn⟩ (moduliSpace_congr hd'.1 he hO)

/-- **The ends of the four kinds are finitely many.** -/
theorem finite_ends (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
      (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite := by
  have := finite_generators (H := H)
  let c : H.Generator → H.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) →
      Set (Set (Set (H.Surface × ℂ))) :=
    fun a b r => {O | ∃ n, H.embeddedIndex a b n r = 1 ∧ O ∈ H.imageModuliSpace J a b n r}
  have hc : ∀ a b r, (c a b r).Finite := finite_counted hadm hV hJ hfin
  have hset : (⋃ l ∈ Iio ρs.length, ⋃ τ, (fun O => (l, τ, O)) '' c x y (ρs.set l τ)).Finite :=
    (finite_Iio _).biUnion fun l _ => finite_iUnion fun τ => (hc _ _ _).image _
  refine ⟨((finite_Iic ρs.length).biUnion fun l _ => finite_iUnion fun w : H.Generator =>
      ((hc x w (ρs.take l)).prod (hc w y (ρs.drop l))).image fun p => (w, l, p.1, p.2)).subset ?_,
    hset.subset ?_, hset.subset ?_, ((finite_Iio ρs.length).biUnion fun l _ =>
      finite_iUnion fun τ => (hc x y (ρs.take l ++ τ :: ρs.drop (l + 2))).image
        fun O => (l, O)).subset ?_⟩
  · rintro ⟨w, l, O₁, O₂⟩ ⟨hl, n₁, n₂, -, i₁, i₂, m₁, m₂⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨w, (O₁, O₂), ⟨⟨n₁, i₁, m₁⟩, n₂, i₂, m₂⟩, rfl⟩)
  · rintro ⟨l, τ, O⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨τ, O, ⟨n, i, m⟩, rfl⟩)
  · rintro ⟨l, τ, O⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨τ, O, ⟨n, i, m⟩, rfl⟩)
  · rintro ⟨l, O⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion (show l ∈ Iio ρs.length from Nat.lt_of_succ_lt hl)
      (mem_iUnion.2 ⟨_, O, ⟨n, i, m⟩, rfl⟩)

end BorderedFloer
