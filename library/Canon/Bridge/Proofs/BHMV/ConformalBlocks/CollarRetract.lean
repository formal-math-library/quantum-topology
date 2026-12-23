import Canon.Other.Proofs.Lemmas.TQFT.Collar.Push
import Mathlib.Topology.UnitInterval

/-!
# Retracting a handlebody below a level of its collar

The handlebody can be moved below a level of a collar of its boundary without moving the points
already below it.

## Main results

* `Canon.IsBoundaryCollar.exists_retraction`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.IsBoundaryCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F] [CompactSpace F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (J.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A homotopy from the identity to a map below a level that fixes the points below it. -/
theorem exists_retraction [Nonempty F] (hc : IsBoundaryCollar oP oU c) (a : openUnitInterval) :
    ∃ M : C(I × U, U), (∀ y, M (0, y) = y) ∧ (∀ y, M (1, y) ∈ (c '' (univ ×ˢ Ioi a))ᶜ) ∧
      ∀ y ∈ (c '' (univ ×ˢ Ioi a))ᶜ, M (1, y) = y := by
  classical
  have : Nonempty openUnitInterval := ⟨a⟩
  let lev : I → openUnitInterval → openUnitInterval := fun s t =>
    ⟨t + s * (min (t : ℝ) a - t), by
      constructor
      · show (0 : ℝ) < _
        nlinarith [s.2.1, s.2.2, lt_min t.2.1 a.2.1, min_le_left (t : ℝ) a]
      · show _ < (1 : ℝ)
        nlinarith [s.2.1, s.2.2, t.2.2, min_le_left (t : ℝ) a]⟩
  have hlev : Continuous fun q : I × openUnitInterval => lev q.1 q.2 :=
    Continuous.subtype_mk (by fun_prop) _
  let g : I × U → U := fun q => if q.2 ∈ range c then
    c ((invFun c q.2).1, lev q.1 (invFun c q.2).2) else q.2
  have hgc : ∀ s p t, g (s, c (p, t)) = c (p, lev s t) := fun s p t => by
    simp only [g, mem_range_self, if_true, leftInverse_invFun hc.injective (p, t)]
  have hlow : ∀ s (y : U), y ∉ c '' (univ ×ˢ Ioi a) → g (s, y) = y := fun s y hy => by
    by_cases h : y ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := h
      have ht : (t : ℝ) ≤ a := not_lt.1 fun h => hy ⟨(p, t), ⟨trivial, h⟩, rfl⟩
      rw [hgc]
      congr 2
      exact Subtype.ext (show (t : ℝ) + s * (min (t : ℝ) a - t) = t by rw [min_eq_left ht]; ring)
    · exact if_neg h
  have hg : Continuous g := by
    have hlowc : ContinuousOn g (univ ×ˢ (c '' (univ ×ˢ Ioi a))ᶜ) :=
      continuousOn_snd.congr fun q hq => hlow _ _ hq.2
    have hcol : ContinuousOn g (univ ×ˢ (c '' (univ ×ˢ Ici a))) := by
      have hinv : ContinuousOn (invFun c) (range c) :=
        hc.isOpenEmbedding.isInducing.continuousOn_iff.2
          (continuousOn_id.congr fun y hy => invFun_eq hy)
      have h2 : ContinuousOn (fun q : I × U => invFun c q.2) (univ ×ˢ (c '' (univ ×ˢ Ici a))) :=
        hinv.comp continuousOn_snd fun q hq => image_subset_range _ _ hq.2
      refine (hc.isOpenEmbedding.continuous.comp_continuousOn
        (h2.fst.prodMk (hlev.comp_continuousOn (continuousOn_fst.prodMk h2.snd)))).congr ?_
      rintro q hq
      exact if_pos (image_subset_range _ _ hq.2)
    refine continuousOn_univ.1 ((hcol.union_of_isClosed hlowc
      (isClosed_univ.prod (hc.isClosed_image_Ici a))
      (isClosed_univ.prod (hc.isCompact_compl a).isClosed)).mono fun q _ => ?_)
    by_cases h : q.2 ∈ c '' (univ ×ˢ Ioi a)
    · exact .inl ⟨trivial, image_mono (prod_mono_right Ioi_subset_Ici_self) h⟩
    · exact .inr ⟨trivial, h⟩
  refine ⟨⟨g, hg⟩, fun y => ?_, fun y => ?_, fun y hy => hlow 1 y hy⟩
  · by_cases h : y ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := h
      refine (hgc 0 p t).trans ?_
      congr 2
      exact Subtype.ext (show (t : ℝ) + ((0 : I) : ℝ) * (min (t : ℝ) a - t) = t by simp)
    · exact if_neg h
  · by_cases h : y ∈ range c
    · obtain ⟨⟨p, t⟩, rfl⟩ := h
      rintro ⟨⟨p', u⟩, ⟨-, hu⟩, he⟩
      have he' := congrArg (fun q => ((q.2 : openUnitInterval) : ℝ))
        (hc.injective (he.trans (hgc 1 p t)))
      have hu' : (a : ℝ) < u := hu
      simp only [lev, Icc.coe_one, one_mul] at he'
      linarith [min_le_right (t : ℝ) a]
    · show g (1, y) ∈ _
      rw [show g (1, y) = y from if_neg h]
      exact fun h' => h (image_subset_range _ _ h')

end Canon.IsBoundaryCollar

end
