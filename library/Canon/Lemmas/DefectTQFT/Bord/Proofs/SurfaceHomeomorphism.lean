/-
Homeomorphic bordisms of dimension two are isomorphic.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceApproximation
import Canon.Lemmas.DefectTQFT.Bord.SmallMaps
import Canon.Lemmas.DefectTQFT.SmoothBord.ManifoldCharts

/-!
# Homeomorphic bordisms of dimension two

A homeomorphism of the realisations of two bordisms of dimension two that keeps labels, orientations
and the ends gives an isomorphism of bordisms: it becomes piecewise linear after a small map that
fixes the ends.

## Main results

* `DefectTQFT.DefectBordism.isoRelEnds_of_homeomorph_two`
-/

open Set

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {K : StratifiedComplex L (c + 1)} {f f' : ℕ → ℕ}

/-- The simplex of a marked point is marked. -/
theorem support_subset_image_of_markPoint {x : P.Space} {y : K.Space}
    (h : x.1 = markPoint f K.vertexFinset y.1) : P.support x.1 ⊆ (K.support y.1).image f :=
  fun p hp => by
    rw [← ne_zero_iff_mem_support, h, markPoint] at hp
    obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Finset.mem_image.2
      ⟨v, (ne_zero_iff_mem_support y v).1 hv0, (Finset.mem_filter.1 hv).2⟩

/-- A map that is the identity of a marked complex is linear on its simplices. -/
theorem exists_linearMap_of_markPoint (hf : InjOn f K.vertices)
    (hP : ∀ s ∈ K.faces, s.image f ∈ P.faces) {g : P.Space → Q.Space}
    (hg : ∀ (x : P.Space) (y : K.Space), x.1 = markPoint f K.vertexFinset y.1 →
      (g x).1 = markPoint f' K.vertexFinset y.1) {t : Finset ℕ} (ht : t ∈ K.faces) :
    ∃ a : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ, ∀ x : P.Space, P.support x.1 ⊆ t.image f → (g x).1 = a x.1 := by
  refine ⟨{ toFun := fun w => markPoint f' t fun v => w (f v)
            map_add' := fun w w' => funext fun u => Finset.sum_add_distrib
            map_smul' := fun r w => funext fun u => (Finset.mul_sum _ _ _).symm }, fun x hx => ?_⟩
  obtain ⟨hx', h1⟩ := eq_markPoint_of_support x (hP t ht) hx (hf.mono (coe_subset_vertices ht))
  let y : K.Space := ⟨fun v => if v ∈ t then x.1 (f v) else 0, mem_points_of_mem_faces ht
    (fun v => by split_ifs; exacts [x.2.1 _, le_rfl]) (fun v hv => if_neg hv)
    ((Finset.sum_congr rfl fun v hv => if_pos hv).trans h1)⟩
  have hk := Collar.markPoint_eq ht (y := y.1) (w := fun v => x.1 (f v)) (fun v hv => if_pos hv)
    fun v hv => if_neg hv
  exact (hg x y (hx'.trans (hk f).symm)).trans (hk f')

end StratifiedComplex

namespace DefectBordism

variable {D : DefectData.{u} 2} {M N : DefectObj D}

/-- **Homeomorphic bordisms of dimension two are isomorphic**: a homeomorphism that keeps labels,
orientations and the ends gives an isomorphism that is the identity of the ends. -/
theorem isoRelEnds_of_homeomorph_two (W W' : DefectBordism M N)
    (g : W.complex.Space ≃ₜ W'.complex.Space) (hg : IsTopIso g)
    (hin : ∀ (x : W.complex.Space) (y : M.complex.Space),
      x.1 = markPoint W.inMap M.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.inMap M.complex.vertexFinset y.1)
    (hout : ∀ (x : W.complex.Space) (y : N.complex.Space),
      x.1 = markPoint W.outMap N.complex.vertexFinset y.1 →
        (g x).1 = markPoint W'.outMap N.complex.vertexFinset y.1) :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  obtain ⟨U, hUo, hU, hUu⟩ := W.exists_isTopIso
  have hin' (s) (hs : s ∈ M.complex.faces) : s.image W.inMap ∈ W.complex.faces :=
    (congrArg Option.isSome (W.label_in s hs)).trans hs
  have hout' (s) (hs : s ∈ N.complex.faces) : s.image W.outMap ∈ W.complex.faces :=
    (congrArg Option.isSome (W.label_out s hs)).trans hs
  have h2 (K : StratifiedComplex D.Label 1) (f : ℕ → ℕ) (s) (hs : s ∈ K.faces) :
      (s.image f).card ≤ 2 := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    have := K.card_le hz
    have := z.1.is_le
    have := Finset.card_image_le (s := s) (f := f)
    omega
  obtain ⟨u, hPL, hl, hfix, hsmall⟩ := exists_small_isPLAt le_rfl W.frontier
    (W.isTopologicalManifold two_pos)
    (B := Finset.image W.inMap '' M.complex.faces ∪ Finset.image W.outMap '' N.complex.faces)
    (by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [hin' s hs, hout' s hs])
    (by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [h2 _ _ s hs, h2 _ _ s hs])
    (fun x hx => by
      obtain ⟨e, he⟩ := W.exists_chart (x := x) (by
        rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
        exacts [hx _ (.inl ⟨s, hs, rfl⟩) h.subset, hx _ (.inr ⟨s, hs, rfl⟩) h.subset])
      exact ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm, he⟩)
    g hg.labelAt_eq
    (by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [exists_linearMap_of_markPoint W.injOn_in hin' hin hs,
        exists_linearMap_of_markPoint W.injOn_out hout' hout hs])
    fun s _ => ⟨hUo s, hU s⟩
  have hfix' (x) (hx : x ∈ W.ends) : u x = x := by
    rcases hx with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    exacts [hfix _ (.inl ⟨s, hs, rfl⟩) x h.subset, hfix _ (.inr ⟨s, hs, rfl⟩) x h.subset]
  obtain ⟨i, hi⟩ := ((hUu u hl (fun x hx => u.injective (hfix' _ hx) ▸ hx)
    fun x => hsmall _ x.2.2.2.1 x subset_rfl).trans hg).exists_iso hPL
  obtain ⟨ι⟩ := W.nonempty_collars
  refine ⟨i, (ι.incoming.fixes_iff i (by simp)).2 fun y => ?_,
    (ι.outgoing.fixes_iff i (by simp)).2 fun y => ?_⟩
  · have hx := ι.incoming.apply_zero (y, ⟨0, by simp⟩) rfl
    rw [hi, Homeomorph.trans_apply, hfix _ (.inl ⟨_, y.2.2.2.1, rfl⟩) _
      (support_subset_image_of_markPoint hx)]
    exact hin _ y hx
  · have hx := ι.outgoing.apply_zero (y, ⟨0, by simp⟩) rfl
    rw [hi, Homeomorph.trans_apply, hfix _ (.inr ⟨_, y.2.2.2.1, rfl⟩) _
      (support_subset_image_of_markPoint hx)]
    exact hout _ y hx

end DefectBordism

end DefectTQFT
