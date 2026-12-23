/-
Smoothed coordinates of isotopic triangulations are linked.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.ComplexIsotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothedIsotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Unsmoothed

/-!
# Smoothed coordinates of isotopic triangulations

When isotopies of class `C¹` that are constant near the boundary carry one triangulation to another
one, smoothed coordinates of the two that agree near the boundary are linked.

## Main result

* `TriangulationB.IsOfClass.exists_areLinked_mapHomeomorph`
-/

open Set Filter Topology Function
open Manifold (AreLinked)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {S : TriangulationB M} {ε : ℝ} {N : ℕ}
  {f : Fin S.numVertices → Fin N} {O : Set M} {Φ : M ≃ₜ M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Smoothed coordinates of one triangulation that agree near the boundary are linked. -/
theorem IsOfClass.areLinked_of_isSmoothed (hS : S.IsOfClass I 1) (hε : 0 < ε)
    (hSε : ∀ s ∈ S.complex.faces, 4 * ε * s.card ≤ 1) (hf : Injective f)
    {l l' : M → Fin S.numVertices → ℝ} (hl : S.IsSmoothed I ε l) (hl' : S.IsSmoothed I ε l')
    (h : l' =ᶠ[𝓝ˢ (I.boundary M)] l) :
    AreLinked I (I.interior M) (fun y => extend f (l y) (0 : Fin N → ℝ))
      fun y => extend f (l' y) 0 :=
  hS.areLinked_of_followsAt hSε hf.card_filter_le_two
    (fun x hx => (hS.followsAt_of_isSmoothedAt hε hx ((hl.contMDiff x).of_le (by simp))
      (hl.isSmoothedAt x)).extend hf)
    (fun x hx => (hS.followsAt_of_isSmoothedAt hε hx ((hl'.contMDiff x).of_le (by simp))
      (hl'.isSmoothedAt x)).extend hf) (h.mono fun y hy => by dsimp only; rw [hy])

/-- **Smoothed coordinates of isotopic triangulations.**  Smoothed coordinates of a triangulation
are linked to some of an isotopic one that agree with them near the boundary. -/
theorem IsOfClass.exists_areLinked_mapHomeomorph (hS : S.IsOfClass I 1) (hε : 0 < ε)
    (hSε : ∀ s ∈ S.complex.faces, 4 * ε * s.card ≤ 1) (hf : Injective f)
    {B : Set (Finset (Fin S.numVertices))} (hB : I.boundary M = ⋃ s ∈ B, S.simplex s)
    (hO : IsClosed O) (hbd : Disjoint (I.boundary M) O)
    (h : Relation.EqvGen (S.IsC1Step I O) (Homeomorph.refl M) Φ)
    {l : M → Fin S.numVertices → ℝ} (hl : S.IsSmoothed I ε l) :
    (S.mapHomeomorph Φ).IsOfClass I 1 ∧ ∃ l', (S.mapHomeomorph Φ).IsSmoothed I ε l' ∧
      l' =ᶠ[𝓝ˢ (I.boundary M)] l ∧ AreLinked I (I.interior M)
        (fun y => extend f (l y) (0 : Fin N → ℝ)) fun y => extend f (l' y) 0 := by
  let C (Q : M ≃ₜ M) : Prop := (S.mapHomeomorph Q).IsOfClass I 1 ∧ ∀ x ∉ O, Q x = x
  have hB' {Q} (hQ : C Q) : I.boundary M = ⋃ s ∈ B, (S.mapHomeomorph Q).simplex s := by
    have hfix (x) (hx : x ∈ I.boundary M) : Q x = x := hQ.2 x (disjoint_left.1 hbd hx)
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => ?_)
    · obtain ⟨s, hs, y, hy, rfl⟩ := mem_iUnion₂.1 (hB.subset hx)
      exact mem_iUnion₂.2 ⟨s, hs, y, hy, hfix _ hx⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h2 : S.toHomeomorph y ∈ I.boundary M :=
        hB.superset (mem_iUnion₂.2 ⟨s, hs, y, hy, rfl⟩)
      exact (hfix _ h2).symm ▸ h2
  have hex {Q} (hQ : C Q) : ∃ k, (S.mapHomeomorph Q).IsSmoothed I ε k ∧
      k =ᶠ[𝓝ˢ (I.boundary M)] l := by
    obtain ⟨k, hk, hkl⟩ := hQ.1.exists_isSmoothed hε (B := B) (hB' hQ).subset hO.isOpen_compl
      ((hB' hQ).superset.trans (disjoint_left.1 hbd)) (fun x _ => hl.contMDiff x) fun x hx =>
        (hl.isSmoothedAt x).mapHomeomorph ((hO.isOpen_compl.eventually_mem hx).mono hQ.2)
    exact ⟨k, hk, eventually_nhdsSet_iff_forall.2 fun x hx => hkl x ((hB' hQ).subset hx)⟩
  suffices key : ∀ Q Q', Relation.EqvGen (S.IsC1Step I O) Q Q' → (C Q ↔ C Q') ∧ (C Q →
      ∀ k k', (S.mapHomeomorph Q).IsSmoothed I ε k → (S.mapHomeomorph Q').IsSmoothed I ε k' →
        k =ᶠ[𝓝ˢ (I.boundary M)] l → k' =ᶠ[𝓝ˢ (I.boundary M)] l → AreLinked I (I.interior M)
          (fun y => extend f (k y) (0 : Fin N → ℝ)) fun y => extend f (k' y) 0) by
    have h0 : C (Homeomorph.refl M) := ⟨hS, fun _ _ => rfl⟩
    obtain ⟨k, hk, hkl⟩ := hex ((key _ _ h).1.1 h0)
    exact ⟨((key _ _ h).1.1 h0).1, k, hk, hkl, (key _ _ h).2 h0 l k hl hk .rfl hkl⟩
  intro Q Q' h
  induction h with
  | rel Q Q' h =>
    obtain ⟨P, hP, hPO, rfl⟩ := h
    have hQ : (S.mapHomeomorph Q).IsOfClass I 1 := by
      have h0 : P 0 = Homeomorph.refl M := Homeomorph.ext hP.zero_apply
      have := hP.isOfClass 0
      rwa [h0] at this
    refine ⟨⟨fun h => ⟨hP.isOfClass 1, fun x hx => ?_⟩, fun h => ⟨hQ, fun x hx => ?_⟩⟩,
      fun hQ k k' hk hk' h h' => ?_⟩
    · exact (congrArg (P 1) (h.2 x hx)).trans (hPO 1 x hx)
    · exact (P 1).injective ((h.2 x hx).trans (hPO 1 x hx).symm)
    · have h1 := hP.reflTransGen hε (hB' hQ) hk hk' (h'.trans h.symm)
      clear hk hk' h h'
      induction h1 with
      | refl => exact .refl _
      | tail _ h ih =>
        obtain ⟨⟨t, h1, h2⟩, h3⟩ := h
        exact ih.trans ((hP.isOfClass t).areLinked_of_isSmoothed hε hSε hf h1 h2 h3)
  | refl Q =>
    exact ⟨Iff.rfl, fun hQ k k' hk hk' h h' =>
      hQ.1.areLinked_of_isSmoothed hε hSε hf hk hk' (h'.trans h.symm)⟩
  | symm Q Q' _ ih =>
    exact ⟨ih.1.symm, fun hQ k k' hk hk' h h' => (ih.2 (ih.1.2 hQ) k' k hk' hk h' h).symm⟩
  | trans Q Q' Q'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hQ k k' hk hk' h h' => ?_⟩
    obtain ⟨k₀, hk₀, h₀⟩ := hex (ih.1.1 hQ)
    exact (ih.2 hQ k k₀ hk hk₀ h h₀).trans (ih'.2 (ih.1.1 hQ) k₀ k' hk₀ hk' h₀ h')

end TriangulationB
