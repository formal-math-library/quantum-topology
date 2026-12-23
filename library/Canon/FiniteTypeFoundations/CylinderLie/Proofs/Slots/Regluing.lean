/-
Maps of spaces glued from two compact pieces, and of composites and sums along the side.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique
import Canon.Lemmas.Topology.CWComplex.WellPointed

/-!
# Gluing maps on pieces

A map given on two compact pieces of a space, with the same overlaps, is continuous and injective
on their union; two spaces presented by the same pieces with the same overlaps are homeomorphic.
A map which keeps the parametrisations of the factors of a composite, or of the summands of a sum
along the side, keeps that of the whole.

## Main results

* `FiniteTypeFoundations.exists_injMap_of_pieces`
* `FiniteTypeFoundations.exists_homeomorph_of_twoPresentations`
* `FiniteTypeFoundations.Cobordism.IsComposite.map_param`
* `FiniteTypeFoundations.Cobordism.IsTensor.map_param`
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

section Pieces

variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

variable [T2Space X] {i : A → X} {j : B → X} {SA : Set A} {SB : Set B}
  {u : A → Y} {v : B → Y}

/-- **A map given on two compact pieces with the same overlaps** is continuous and injective on
their union. -/
theorem exists_injMap_of_pieces [Nonempty Y] (hSA : IsCompact SA) (hSB : IsCompact SB)
    (hi : ContinuousOn i SA) (hj : ContinuousOn j SB) (hii : InjOn i SA) (hji : InjOn j SB)
    (hu : ContinuousOn u SA) (hv : ContinuousOn v SB) (hui : InjOn u SA) (hvi : InjOn v SB)
    (hm : ∀ a ∈ SA, ∀ b ∈ SB, i a = j b ↔ u a = v b) :
    ∃ G : X → Y, (∀ a ∈ SA, G (i a) = u a) ∧ (∀ b ∈ SB, G (j b) = v b) ∧
      ContinuousOn G (i '' SA ∪ j '' SB) ∧ InjOn G (i '' SA ∪ j '' SB) := by
  classical
  have hex : ∀ x, ∃ y, (∀ a ∈ SA, i a = x → y = u a) ∧ ∀ b ∈ SB, j b = x → y = v b := fun x => by
    by_cases hA : ∃ a ∈ SA, i a = x
    · obtain ⟨a, ha, rfl⟩ := hA
      exact ⟨u a, fun a' ha' e => by rw [hii ha' ha e],
        fun b hb e => (hm a ha b hb).1 e.symm⟩
    · by_cases hB : ∃ b ∈ SB, j b = x
      · obtain ⟨b, hb, rfl⟩ := hB
        exact ⟨v b, fun a ha e => absurd ⟨a, ha, e⟩ hA, fun b' hb' e => by rw [hji hb' hb e]⟩
      · exact ⟨Classical.arbitrary Y, fun a ha e => absurd ⟨a, ha, e⟩ hA,
          fun b hb e => absurd ⟨b, hb, e⟩ hB⟩
  choose G hGu hGv using hex
  have hGa : ∀ a ∈ SA, G (i a) = u a := fun a ha => hGu _ a ha rfl
  have hGb : ∀ b ∈ SB, G (j b) = v b := fun b hb => hGv _ b hb rfl
  refine ⟨G, hGa, hGb, ContinuousOn.union_of_isClosed
    (Topology.CWComplex.continuousOn_image_of_comp hSA hi (hu.congr hGa))
    (Topology.CWComplex.continuousOn_image_of_comp hSB hj (hv.congr hGb))
    (hSA.image_of_continuousOn hi).isClosed (hSB.image_of_continuousOn hj).isClosed, ?_⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) _ (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩) e
  · rw [hGa a ha, hGa a' ha'] at e
    rw [hui ha ha' e]
  · rw [hGa a ha, hGb b' hb'] at e
    exact (hm a ha b' hb').2 e
  · rw [hGb b hb, hGa a' ha'] at e
    exact ((hm a' ha' b hb).2 e.symm).symm
  · rw [hGb b hb, hGb b' hb'] at e
    rw [hvi hb hb' e]

/-- **Two spaces presented by the same pieces with the same overlaps** are homeomorphic. -/
theorem exists_homeomorph_of_twoPresentations [T2Space Y] [Nonempty X] [Nonempty Y] (hSA : IsCompact SA)
    (hSB : IsCompact SB) (hi : ContinuousOn i SA) (hj : ContinuousOn j SB) (hii : InjOn i SA)
    (hji : InjOn j SB) (hu : ContinuousOn u SA) (hv : ContinuousOn v SB) (hui : InjOn u SA)
    (hvi : InjOn v SB) (hm : ∀ a ∈ SA, ∀ b ∈ SB, i a = j b ↔ u a = v b)
    (hcov : ∀ x, x ∈ i '' SA ∪ j '' SB) (hcov' : ∀ y, y ∈ u '' SA ∪ v '' SB) :
    ∃ Φ : X ≃ₜ Y, ∀ a ∈ SA, Φ (i a) = u a := by
  obtain ⟨G, hGa, hGb, hGc, -⟩ := exists_injMap_of_pieces hSA hSB hi hj hii hji hu hv hui hvi hm
  obtain ⟨H, hHa, hHb, hHc, -⟩ := exists_injMap_of_pieces (i := u) (j := v) (u := i) (v := j)
    hSA hSB hu hv hui hvi hi hj hii hji fun a ha b hb => (hm a ha b hb).symm
  rw [show i '' SA ∪ j '' SB = univ from eq_univ_of_forall hcov, continuousOn_univ] at hGc
  rw [show u '' SA ∪ v '' SB = univ from eq_univ_of_forall hcov', continuousOn_univ] at hHc
  refine ⟨⟨⟨G, H, fun x => ?_, fun y => ?_⟩, hGc, hHc⟩, hGa⟩
  · rcases hcov x with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [hGa a ha, hHa a ha]
    · rw [hGb b hb, hHb b hb]
  · rcases hcov' y with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [hHa a ha, hGa a ha]
    · rw [hHb b hb, hGb b hb]

end Pieces

namespace Cobordism

/-- A map which keeps the parametrisations of the factors keeps that of a composite. -/
theorem IsComposite.map_param {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} {M' : Cobordism g h} {N' : Cobordism h f} {P' : Cobordism g f}
    {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    (ht : ∀ x, P.top x = i (M.top x)) (hb : ∀ x, P.bottom x = j (N.bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P.side p = i (M.side q))
    (hd : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (N.side q))
    {i' : C(M'.carrier, P'.carrier)} {j' : C(N'.carrier, P'.carrier)}
    (ht' : ∀ x, P'.top x = i' (M'.top x)) (hb' : ∀ x, P'.bottom x = j' (N'.bottom x))
    (hu' : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P'.side p = i' (M'.side q))
    (hd' : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P'.side p = j' (N'.side q))
    {G : P.carrier → P'.carrier} (hGi : ∀ x, G (i (M.param x)) = i' (M'.param x))
    (hGj : ∀ x, G (j (N.param x)) = j' (N'.param x)) (p : modelSurface g f) :
    G (P.param p) = P'.param p := by
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · exact (congrArg G (ht x)).trans ((hGi _).trans (ht' x).symm)
  · show G (P.side y) = P'.side y
    rcases le_total 0 ((y : Space) 2) with hy | hy
    · rw [(IsComposite.side_eq hu hd y).1 hy, (IsComposite.side_eq hu' hd' y).1 hy]
      exact hGi _
    · rw [(IsComposite.side_eq hu hd y).2 hy, (IsComposite.side_eq hu' hd' y).2 hy]
      exact hGj _
  · exact (congrArg G (hb x)).trans ((hGj _).trans (hb' x).symm)

/-- A map which keeps the parametrisations of the summands keeps that of a sum along the
side. -/
theorem IsTensor.map_param {g f h k : ℕ} {M M' : Cobordism g f} {N N' : Cobordism h k}
    {P P' : Cobordism (g + h) (f + k)} {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    (t₁ : ∀ x, P.top (sumLeft g h x) = i (M.top x))
    (t₂ : ∀ x, P.top (sumRight g h x) = j (N.top x))
    (b₁ : ∀ x, P.bottom (sumLeft f k x) = i (M.bottom x))
    (b₂ : ∀ x, P.bottom (sumRight f k x) = j (N.bottom x))
    (s₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      P.side p = i (M.side q))
    (s₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      P.side p = j (N.side q))
    {i' : C(M'.carrier, P'.carrier)} {j' : C(N'.carrier, P'.carrier)}
    (u₁ : ∀ x, P'.top (sumLeft g h x) = i' (M'.top x))
    (u₂ : ∀ x, P'.top (sumRight g h x) = j' (N'.top x))
    (c₁ : ∀ x, P'.bottom (sumLeft f k x) = i' (M'.bottom x))
    (c₂ : ∀ x, P'.bottom (sumRight f k x) = j' (N'.bottom x))
    (r₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      P'.side p = i' (M'.side q))
    (r₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      P'.side p = j' (N'.side q))
    {G : P.carrier → P'.carrier} (hGi : ∀ x, G (i (M.param x)) = i' (M'.param x))
    (hGj : ∀ x, G (j (N.param x)) = j' (N'.param x)) (p : modelSurface (g + h) (f + k)) :
    G (P.param p) = P'.param p := by
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · show G (P.top x) = P'.top x
    rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [t₁, u₁]; exact hGi _
    · rw [t₂, u₂]; exact hGj _
  · show G (P.side x) = P'.side x
    rcases exists_sideLeftCoord_or_sideRightCoord g f h k x with
      ⟨q, h0, h1, h2⟩ | ⟨q, h0, h1, h2⟩
    · rw [s₁ x q h0 h1 h2, r₁ x q h0 h1 h2]; exact hGi _
    · rw [s₂ x q h0 h1 h2, r₂ x q h0 h1 h2]; exact hGj _
  · show G (P.bottom x) = P'.bottom x
    rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [b₁, c₁]; exact hGi _
    · rw [b₂, c₂]; exact hGj _

end Cobordism

end FiniteTypeFoundations

end
