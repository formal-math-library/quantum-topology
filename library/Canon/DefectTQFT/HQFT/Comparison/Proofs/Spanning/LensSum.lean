/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimSurjective
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CollarsSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SeamPoints

/-!
# The sum of a system with collars pushed in

With collars pinched under the incoming end, a functional of the values on that end becomes the
functional that each collar makes of it, on the values of the system before the collars were put
in.  A factor of the values on the rest of the boundary stays.

## Main definitions

* `FieldTheoryResults.RimSystem.collarKernel`: what a collar makes of a functional of its values.

## Main results

* `FieldTheoryResults.RimSystem.mem_centres_of_cell_eq`: middles of a glued system are middles of its parts.
* `FurtherProofs.HQFTComparison.exists_lens_sum`: the sum.
-/

open Set Function Manifold Topology StateSum DefectTQFT DefectTQFT.TetraSystem
  DefectTQFT.SurgeryHQFT
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
open FieldTheoryResults.Orbifold (freeFaces faceMapping cellCentre)
open scoped Classical Manifold

universe w' v'

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- **A point of a cell that is a middle or a vertex of a glued system** is one of the cell. -/
theorem mem_centres_of_cell_eq {W V : Type} [TopologicalSpace W] [TopologicalSpace V] {B : Set W}
    {B' : Set V} {U : TetraSystem W B} {T : TetraSystem V B'} (hU : U.IsGlued) {u : Fin U.card}
    {t : Fin T.card} {y : stdSimplex ℝ (Fin 4)} {w : W} {v : V} (hu : U.cell u y = w)
    (ht : T.cell t y = v) :
    (w ∈ U.edgeCentres → v ∈ T.edgeCentres) ∧ (w ∈ U.faceCentres → v ∈ T.faceCentres) ∧
      (w ∈ U.vertexPoints → v ∈ T.vertexPoints) := by
  have key : ∀ {u' : Fin U.card} {y' : stdSimplex ℝ (Fin 4)} {n : ℕ}, 0 < n →
      U.cell u' y' = w → (∃ K : Finset (Fin 4), K.card = n ∧ y' = cellCentre K) →
      ∃ K : Finset (Fin 4), K.card = n ∧ y = cellCentre K := fun {u' y' n} hn e h =>
    (exists_cellCentre_of_eqvGen (x := (u', y')) (x' := (u, y))
      (hU (u', y') (u, y) (e.trans hu.symm)) hn).1 h
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨u', a, b, hab, e⟩ := U.mem_edgeCentres.1 hw
    obtain ⟨K, hK, rfl⟩ := key two_pos e
      ⟨{a, b}, Finset.card_pair hab.ne, edgeMiddle_eq_cellCentre hab.ne⟩
    obtain ⟨a', b', hab', rfl⟩ := Finset.card_eq_two.1 hK
    rcases hab'.lt_or_gt with h | h
    · exact T.mem_edgeCentres.2 ⟨t, a', b', h, by
        rw [edgeCentre, edgeMiddle_eq_cellCentre hab', ← ht]⟩
    · exact T.mem_edgeCentres.2 ⟨t, b', a', h, by
        rw [edgeCentre, edgeMiddle_eq_cellCentre hab'.symm, Finset.pair_comm, ← ht]⟩
  · obtain ⟨u', l, e⟩ := U.mem_faceCentres.1 hw
    have hf : ∀ j : Fin 4, faceMiddle j = cellCentre (Finset.univ.map (Fin.succAboveEmb j)) :=
      fun j => by
        rw [← Orbifold.map_cellCentre _ Finset.univ_nonempty, ← barycenter_eq_cellCentre]
        rfl
    obtain ⟨K, hK, rfl⟩ := key three_pos e ⟨_, by simp, hf l⟩
    obtain ⟨j, hj⟩ : ∃ j, K = Finset.univ.map (Fin.succAboveEmb j) := by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show Kᶜ.card = 1 by simp [Finset.card_compl, hK])
      refine ⟨j, compl_injective ?_⟩
      rw [hj]
      ext i
      simp [Fin.exists_succAbove_eq_iff]
    exact T.mem_faceCentres.2 ⟨t, j, by rw [faceCentre, hf, ← hj, ← ht]⟩
  · obtain ⟨u', i, e⟩ := U.mem_vertexPoints.1 hw
    obtain ⟨K, hK, rfl⟩ := key one_pos e
      ⟨{i}, Finset.card_singleton i, (Orbifold.cellCentre_singleton i).symm⟩
    obtain ⟨i', rfl⟩ := Finset.card_eq_one.1 hK
    exact T.mem_vertexPoints.2 ⟨t, i', by rw [← Orbifold.cellCentre_singleton, ← ht]⟩

variable {V : Type} [TopologicalSpace V] {B : Set V} {G : Type w'} [Group G] {k : Type*} [Field k]
  {J I₀ : Type*}

/-- **What a collar makes of a functional of its values**: its sum over the middles off a set, with
the values on it frozen. -/
def collarKernel (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
    (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
    (q : k) (f : (V → J) → (V → I₀) → k) (κ₀ : V → J) (τ₀ : V → I₀) : k :=
  q⁻¹ ^ (T.vertexPoints.filter fun v => v ∉ inner).card *
    assignSum (fun p => col (colourDeg ρ T p)) (T.edgeCentres.filter fun v => v ∉ inner) κ₀
      fun μ => (∏ p ∈ T.edgeCentres.filter fun v => v ∉ inner, d (μ p)) *
        assignSum (stateSet T st μ) (T.faceCentres.filter fun v => v ∉ inner) τ₀ fun r =>
          f μ r * ∏ t, cellWeight T gp gn t μ r

end FieldTheoryResults.RimSystem

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2}
  {V : BordismB Y₀ Y₁} {ι : Type} [Fintype ι] {D : ι → Type} [∀ c, TopologicalSpace (D c)]
  [∀ c, T2Space (D c)] [∀ c, CompactSpace (D c)] {Pt : ∀ c, Pattern (D c)}
  {j : ∀ c, C(D c, Y₀.carrier)} [T2Space V.carrier] {Z : Set Y₀.carrier} {δ : C(Y₀.carrier, ℝ)}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **The sum with collars pushed in**: with new closing paths, the sum of a product of a factor of
the values without depth and factors of the values under the patterns is the sum before, of the
first factor times what the collars make of the others. -/
theorem exists_lens_sum (hj : IsLensCover Pt j Z) (hδ : IsLensDepth Pt j Z δ)
    (after : Bool → Bool) (hT : T.IsGlued) (hor : T.IsOriented V.orientation)
    (hfree : ∀ a, T.mate a = none → (∀ q, faceMapping T a q ∈ lensRest V δ) ∨
      ∃ c i, ∀ q, faceMapping T a q = V.inEnd (j c ((Pt c).tri i q)))
    (hrim : ∀ c i, ∃ a, T.mate a = none ∧
      (∀ q, faceMapping T a q = V.inEnd (j c ((Pt c).tri i q))) ∧
      T.outgoing a = (Pt c).positive i)
    (g : C(V.carrier, X)) (η ζ : ∀ p, Path (g p) x)
    (hζ : ∀ y, δ y = 0 → (ζ (V.inEnd y)).Homotopic (η (V.inEnd y))) :
    ∃ (U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (η' : ∀ p, Path (g p) x),
      U.IsGlued ∧ U.IsOriented V.orientation ∧ freeFaces U = freeFaces T ∧
      (∀ y, (η' (V.inEnd y)).Homotopic (ζ (V.inEnd y))) ∧
      (∀ p ∉ range V.inCollar, (η' p).Homotopic (η p)) ∧
      (∀ (c : ι) (f : C((Pt c).Space, V.carrier)), (∀ z, f z = V.inEnd (j c z.1.1)) →
        ∀ β : ∀ z, Path (g (f z)) x, (∀ z, z.1.2 = 0 → (β z).Homotopic (η (f z))) →
          (∀ z, z.1.2 = (Pt c).moved z.1.1 → (β z).Homotopic (ζ (f z))) →
            ∀ {a b : (Pt c).Space}, a ∈ (Pt c).ends → b ∈ (Pt c).ends → ∀ p : Path a b,
              (holonomyDegree φ g η').deg (p.map (lensMap V Pt j c).continuous) =
                (holonomyDegree φ (g.comp f) β).deg p) ∧
      ∀ {k : Type*} [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀]
        (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
        (d : J → k) (q : k), q ≠ 0 → (∀ a, ∀ l ∈ col a, d l ≠ 0) →
        ∀ (Φ₁ : (V.carrier → J) → (V.carrier → I₀) → k),
          IsRimFunctional (lensRest V δ) Φ₁ →
          ∀ (f : ∀ c, (D c → J) → (D c → I₀) → k),
            systemSumWith (holonomyDegree φ g η') U gp gn col st d q (fun χ s => Φ₁ χ s *
              ∏ c, f c (fun y => χ (V.inEnd (j c y))) fun y => s (V.inEnd (j c y))) =
            systemSumWith (holonomyDegree φ g η) T gp gn col st d q (fun χ s => Φ₁ χ s *
              ∏ c, collarKernel ((Pt c).collarSystem after) {z | z.1.2 = 0}
                ((holonomyDegree φ g η').comap (lensMap V Pt j c)) gp gn col st d q
                (fun μ r => f c
                  (fun y => ((Pt c).collarSystem after).edgeCentres.piecewise μ
                    (fun _ => Classical.arbitrary J) ((Pt c).outer y))
                  (fun y => ((Pt c).collarSystem after).faceCentres.piecewise r
                    (fun _ => Classical.arbitrary I₀) ((Pt c).outer y)))
                (fun z => χ (V.inEnd (j c z.1.1))) fun z => s (V.inEnd (j c z.1.1))) := by
  obtain ⟨-, U, e, h₁, h₂, hU, hUo, hUf⟩ := hj.exists_lens after hδ hT hor hfree hrim
  obtain ⟨η', hη₁, hη₂, hη₃, hη₄⟩ := exists_paths_shrink (φ := φ) hj hδ g η ζ hζ
  refine ⟨U, η', hU, hUo, hUf, hη₂, hη₃, hη₄, ?_⟩
  intro k _ J I₀ _ _ gp gn col st d q hq hd Φ₁ hΦ₁ f
  set shr := FieldTheoryResults.CollarShrink.shrink V.isOpenEmbedding_inCollar δ
  set A := fun c => (Pt c).collarSystem after
  set ρc := fun c => (holonomyDegree φ g η').comap (lensMap V Pt j c)
  -- a point of a collar in the union
  have hcell : ∀ c (v : (Pt c).Space), ∃ u t y, U.cell u y = lensMap V Pt j c v ∧
      (A c).cell t y = v := fun c v => by
    obtain ⟨t, y, hy⟩ := (A c).cell_surjective v
    exact ⟨_, t, y, (h₁.cell_eq (imageIndex A ⟨c, t⟩) y).trans
      ((hj.cell_lensSystem after c t y).trans (congrArg _ hy)), hy⟩
  -- a point of the moved system in the union
  have hcell' : ∀ w, ∃ u t y, U.cell u y = shr w ∧ T.cell t y = w := fun w => by
    obtain ⟨t, y, hy⟩ := T.cell_surjective w
    exact ⟨_, t, y, (h₂.cell_eq t y).trans (congrArg _ hy), hy⟩
  have hUE : ∀ c, ∀ v ∈ (A c).edgeCentres, lensMap V Pt j c v ∈ U.edgeCentres := fun c v hv => by
    obtain ⟨t, a, b, hab, rfl⟩ := (A c).mem_edgeCentres.1 hv
    exact U.mem_edgeCentres.2 ⟨_, a, b, hab, (h₁.cell_eq (imageIndex A ⟨c, t⟩) _).trans
      (hj.cell_lensSystem after c t _)⟩
  have hUF : ∀ c, ∀ v ∈ (A c).faceCentres, lensMap V Pt j c v ∈ U.faceCentres := fun c v hv => by
    obtain ⟨t, l, rfl⟩ := (A c).mem_faceCentres.1 hv
    exact U.mem_faceCentres.2 ⟨_, l, (h₁.cell_eq (imageIndex A ⟨c, t⟩) _).trans
      (hj.cell_lensSystem after c t _)⟩
  have hUV : ∀ c, ∀ v ∈ (A c).vertexPoints, lensMap V Pt j c v ∈ U.vertexPoints := fun c v hv => by
    obtain ⟨t, i, rfl⟩ := (A c).mem_vertexPoints.1 hv
    exact U.mem_vertexPoints.2 ⟨_, i, (h₁.cell_eq (imageIndex A ⟨c, t⟩) _).trans
      (hj.cell_lensSystem after c t _)⟩
  -- the moved system meets a collar in its inner end
  have hmeet : ∀ {w c v}, shr w = lensMap V Pt j c v →
      v.1.2 = 0 ∧ w = V.inEnd (j c v.1.1) := fun {w c v} e => by
    obtain ⟨hv, hw⟩ := hj.eq_of_shrink_eq hδ e
    exact ⟨congrArg (fun z : (Pt c).Space => z.1.2) hv, hw⟩
  have hinner : ∀ c (v : (Pt c).Space), v.1.2 = 0 →
      shr (V.inEnd (j c v.1.1)) = lensMap V Pt j c v := fun c v hv => by
    rw [← (IsLensCover.lensMap_inner_outer hδ c v.1.1).1,
      show (Pt c).inner v.1.1 = v from Subtype.ext (Prod.ext rfl hv.symm)]
  have hin : ∀ {c : ι} {v : (Pt c).Space} {S : Finset V.carrier} {P : Finset (Pt c).Space}
      {S' : Finset V.carrier}, v ∈ P → (∀ v ∈ P, lensMap V Pt j c v ∈ S') →
      (∀ {u t y w}, U.cell u y = shr w → T.cell t y = w → shr w ∈ S' → w ∈ S) →
      (lensMap V Pt j c v ∈ S.image shr ↔ v ∈ {z : (Pt c).Space | z.1.2 = 0}) := by
    intro c v S P S' hv hP hS
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      exact (hmeet hw).1
    · obtain ⟨u, t, y, hu, ht⟩ := hcell' (V.inEnd (j c v.1.1))
      exact Finset.mem_image.2 ⟨_, hS hu ht ((hinner c v h).symm ▸ hP v hv), hinner c v h⟩
  have hstay : ∀ {p}, p ∈ lensRest V δ → shr p = p := IsLensCover.shrink_eq_of_mem
  -- the values at the middles only
  let b : V.carrier → J := fun _ => Classical.arbitrary J
  let b' : V.carrier → I₀ := fun _ => Classical.arbitrary I₀
  let F : ∀ c, ((Pt c).Space → J) → ((Pt c).Space → I₀) → k := fun c μ r => f c
    (fun y => (A c).edgeCentres.piecewise μ (fun _ => Classical.arbitrary J) ((Pt c).outer y))
    (fun y => (A c).faceCentres.piecewise r (fun _ => Classical.arbitrary I₀) ((Pt c).outer y))
  let Ψ : (V.carrier → J) → (V.carrier → I₀) → k := fun χ s =>
    Φ₁ (T.edgeCentres.piecewise χ b) (T.faceCentres.piecewise s b')
  have hF : ∀ c ⦃μ μ' r r'⦄, EqOn μ μ' ↑(A c).edgeCentres → EqOn r r' ↑(A c).faceCentres →
      F c μ r = F c μ' r' := fun c μ μ' r r' he hf' => by
    refine congrArg₂ (f c) (funext fun y => ?_) (funext fun y => ?_)
    · by_cases hp : (Pt c).outer y ∈ (A c).edgeCentres <;> simp [hp]
      exact he hp
    · by_cases hp : (Pt c).outer y ∈ (A c).faceCentres <;> simp [hp]
      exact hf' hp
  have hΨ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres →
      Ψ χ s = Ψ χ' s' := fun χ χ' s s' he hf' =>
    congrArg₂ Φ₁ (Finset.piecewise_congr _ he fun _ _ => rfl)
      (Finset.piecewise_congr _ hf' fun _ _ => rfl)
  have key := systemSumWith_union_collars_mul A (lensMap V Pt j) (hj.isAlone after)
    (ρ₁ := holonomyDegree φ g η) (ρ := holonomyDegree φ g η') (ρc := ρc) gp gn col st d q
    (fun c => (Pt c).isGlued_collarSystem after) hU ((Equiv.sumComm _ _).trans e)
    (fun _ => rfl) (fun _ => rfl) h₂ h₁ hη₁ (fun _ _ _ _ => rfl) hq hd
    (fun c => {z | z.1.2 = 0})
    (fun c v c' v' hv e => (hj.eq_or_eq_zero e).resolve_right fun h => hv h.2)
    (fun c v hv => hin hv (hUV c) fun hu ht h => (mem_centres_of_cell_eq hU hu ht).2.2 h)
    (fun c v hv => hin hv (hUE c) fun hu ht h => (mem_centres_of_cell_eq hU hu ht).1 h)
    (fun c v hv => hin hv (hUF c) fun hu ht h => (mem_centres_of_cell_eq hU hu ht).2.1 h)
    (Φ₁ := Ψ) hΨ (K := Unit) (fun _ c => F c) (fun _ c => hF c)
    (fun χ c z => χ (V.inEnd (j c z.1.1))) (fun s c z => s (V.inEnd (j c z.1.1)))
    (fun χ c w _ v _ e => congrArg χ (hmeet e.symm).2.symm)
    (fun s c w _ v _ e => congrArg s (hmeet e.symm).2.symm)
  simp only [Fintype.sum_unique] at key
  refine (systemSumWith_congr_default U _ _ _ _ _ _ _
    (Ψ := fun χ s => Ψ (χ ∘ shr) (s ∘ shr) *
      ∏ c, F c (χ ∘ lensMap V Pt j c) (s ∘ lensMap V Pt j c)) fun χ s hχ hs => ?_).trans
    (key.trans (systemSumWith_congr_default T _ _ _ _ _ _ _ fun χ s hχ hs => ?_))
  · refine congrArg₂ (· * ·) (hΦ₁ (fun p hp => ?_) fun p hp => ?_)
      (Finset.prod_congr rfl fun c _ => congrArg₂ (f c) (funext fun y => ?_) (funext fun y => ?_))
    · obtain ⟨u, t, z, hu, ht⟩ := hcell' p
      have hfix := hstay hp
      by_cases hm : p ∈ T.edgeCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, comp_apply, hfix]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm]
        exact hχ p fun h => hm ((mem_centres_of_cell_eq hU (hu.trans hfix) ht).1 h)
    · obtain ⟨u, t, z, hu, ht⟩ := hcell' p
      have hfix := hstay hp
      by_cases hm : p ∈ T.faceCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, comp_apply, hfix]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm]
        exact hs p fun h => hm ((mem_centres_of_cell_eq hU (hu.trans hfix) ht).2.1 h)
    · obtain ⟨u, t, z, hu, ht⟩ := hcell c ((Pt c).outer y)
      have ho := (IsLensCover.lensMap_inner_outer (V := V) hδ c y).2
      by_cases hm : (Pt c).outer y ∈ (A c).edgeCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, comp_apply, ho]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm]
        exact hχ _ fun h => hm ((mem_centres_of_cell_eq hU (hu.trans ho) ht).1 h)
    · obtain ⟨u, t, z, hu, ht⟩ := hcell c ((Pt c).outer y)
      have ho := (IsLensCover.lensMap_inner_outer (V := V) hδ c y).2
      by_cases hm : (Pt c).outer y ∈ (A c).faceCentres
      · rw [Finset.piecewise_eq_of_mem _ _ _ hm, comp_apply, ho]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hm]
        exact hs _ fun h => hm ((mem_centres_of_cell_eq hU (hu.trans ho) ht).2.1 h)
  · simp only [Ψ, piecewise_eq_left (g := b) hχ, piecewise_eq_left (g := b') hs]
    rfl

end FurtherProofs.HQFTComparison

end
