import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreWidth

/-!
# The collars of moved fibres

Within a width of the bands a move keeps the radial coordinate and commutes with the moves along
the radial lines and with the projection to the deeper stratum, on vectors as on points, so it
carries the collars of the walls inside the fibres to collars of the walls inside the moved
fibres, with a width continuous in the parameter.

## Main results

* `mem_boxFamily_linkIntervalsOver`: the boxes of links do not depend on the parameter.
* `IsMove.exists_isCollared`: the collars of the moved fibres.
-/

open Set Filter HigherBord Bundle
open scoped Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {β : C(ExtSimplex l, X.TopFrame)} {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- The boxes of links do not depend on the parameter. -/
theorem mem_boxFamily_linkIntervalsOver {t : Fin n → ℝ} (s : ExtSimplex l)
    (s₀ : ExtSimplex 0) :
    (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) ↔
      (t, s₀) ∈ boxFamily (linkIntervals n k) :=
  (Collar.mem_linkBox_iff k t (ExtSimplex.map (fun _ ↦ 0) s)).trans
    (Collar.mem_linkBox_iff k t s₀).symm

/-- **The moved fibres are collared.** -/
theorem IsMove.exists_isCollared (h : IsMove X (fun s ↦ (β s).proj) univ N σ)
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ,
      ContinuousOn ε (boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) ∧
      (∀ q ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l), 0 < ε q) ∧
      X.below.toStructuredShape.IsCollared i j ε
        (X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) i.succ)
        (X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ)
          (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (X.smoothedWalls β (moveGraph X (fun s ↦ (β s).proj) N σ) i j) := by
  obtain ⟨εm, hεc, hεp, hband⟩ := h.exists_width
  obtain ⟨c, hc⟩ := exists_fibreWidth X
    (u := fun s ↦ (β s).proj) (OrthonormalFrameB.continuous_proj.comp β.continuous)
  set u : ExtSimplex l → X.topBundle.Base := fun s ↦ (β s).proj
  set S := moveGraph X u N σ
  set J : Fin (k + 1) := j.castLE (Nat.succ_le_succ i.isLt.le)
  have hJ : J ≤ i.castSucc := by
    rw [Fin.le_def]
    exact Nat.lt_succ_iff.1 j.isLt
  refine ⟨fun q ↦ min (εm q.2) (c q.2), ?_,
    fun q _ ↦ lt_min (hεp _ (mem_univ _)) (hc q.2).1, fun z hz ↦ ?_⟩
  · exact (((continuousOn_univ.1 hεc).comp continuous_snd).min
      (c.continuous.comp continuous_snd)).continuousOn
  set s := z.1.1.2.2
  have hlt : z.1.1.1 (radialCoord k i) < εm s := hz.trans_le (min_le_left _ _)
  have hltc : z.1.1.1 (radialCoord k i) < c s := hz.trans_le (min_le_right _ _)
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  have hcol := ((hc s).2 (β s) rfl).1 i j
  constructor
  · rintro ⟨hbox, hhalf, e, he, b', v', hw, hlink⟩
    have hb := hband s (mem_univ _) i J hJ e (z.1.1.1, z.1.2.1) he
    have her : e.1 (radialCoord k i) < εm s := lt_of_not_ge fun h' ↦ not_le.2 hlt (hb.2 h')
    obtain ⟨hy1, hy2, hind, hslide⟩ := hb.1 her
    dsimp only at hy1 hy2 hind hslide
    obtain ⟨zS₀, hzS₀, zE, hzE, p₀, hp₀, a, b, ha, hbS, hz1, hz2, hzv⟩ :=
      (hcol (((e.1, (z.1.1.2.1, s₀)), (e.2, z.1.2.2)), z.2)
        (show e.1 (radialCoord k i) < c s by rw [← hy1]; exact hltc)).1
        ⟨(mem_boxFamily_linkIntervalsOver s s₀).1 hbox, hhalf, b', v', hw, hlink⟩
    obtain ⟨hpb, hph, hpw⟩ := hp₀
    obtain ⟨hA1, hA2, hr1, hr2⟩ := linkWall_facts hpw
    obtain ⟨he1, ht⟩ := Prod.mk.inj hz1
    obtain ⟨he2, hw'⟩ := Prod.mk.inj hz2
    have hea : e.1 (radialCoord k i) = a := by rw [he1]; simpa using hr1
    have heb : e.2 (radialCoord k i) = b := by rw [he2]; simpa using hr2
    have hupd : ∀ (f g : ℕ → ℝ) (x : ℝ), f = Pi.single (radialCoord k i) x + g →
        g (radialCoord k i) = 0 → Function.update f (radialCoord k i) 0 = g := by
      intro f g x hf hg
      funext q
      rcases eq_or_ne q (radialCoord k i) with rfl | hq
      · rw [Function.update_self, hg]
      · rw [Function.update_of_ne hq, hf]
        simp [hq]
    have hadd : ∀ (f : ℕ → ℝ) (x : ℝ), f (radialCoord k i) = x →
        f = Pi.single (radialCoord k i) x + Function.update f (radialCoord k i) 0 := by
      intro f x hf
      funext q
      rcases eq_or_ne q (radialCoord k i) with rfl | hq
      · simp [hf]
      · simp [hq]
    have hnotmem : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := fun h' ↦
      absurd ((radialCoord_mem_stratumCoords_iff i.isLt i.isLt).1 h') (by omega)
    have hindA : ∀ (f g : ℕ → ℝ) (x : ℝ), f = Pi.single (radialCoord k i) x + g →
        (stratumCoords k ((i : ℕ) + 1)).indicator f =
          (stratumCoords k ((i : ℕ) + 1)).indicator g := by
      intro f g x hf
      refine funext fun q ↦ ?_
      by_cases hq : q ∈ stratumCoords k ((i : ℕ) + 1)
      · have : q ≠ radialCoord k i := fun h' ↦ hnotmem (h' ▸ hq)
        simp [Set.indicator_of_mem hq, hf, this]
      · simp [Set.indicator_of_notMem hq]
    rw [hindA e.1 p₀.1 a he1, hA1, hindA e.2 p₀.2 b he2, hA2] at hind
    have hp := hslide 0 0 le_rfl (hεp s (mem_univ _))
    rw [hupd e.1 p₀.1 a he1 hr1, hupd e.2 p₀.2 b he2 hr2] at hp
    obtain ⟨-, -, b₁, v₁, hw₁, hlink₁⟩ := hzS₀
    have ht' : zS₀.1.1.2 = (z.1.1.2.1, s₀) := ht.symm
    refine ⟨((((stratumCoords k ((i : ℕ) + 1)).indicator z.1.1.1, z.1.1.2),
      ((stratumCoords k ((i : ℕ) + 1)).indicator z.1.2.1, z.1.2.2)), zS₀.2),
      ⟨hbox, hhalf, (zS₀.1.1.1, zS₀.1.2.1), ?_, ?_⟩, zE, hzE,
      (Function.update z.1.1.1 (radialCoord k i) 0, Function.update z.1.2.1 (radialCoord k i) 0),
      ⟨hbox, fun d hd ↦ ⟨hhalf d hd, ?_⟩, (zS₀.1.1.1, zS₀.1.2.1), p₀, ?_, hpw, ?_⟩,
      a, b, ha, hbS, Prod.ext (hadd _ a (hy1.trans hea)) rfl,
      Prod.ext (hadd _ b (hy2.trans heb)) rfl, hzv⟩
    · exact hind
    · exact ⟨b₁, v₁, hw'.trans hw₁, hlink₁⟩
    · exact hw ▸ linkDirection_of_lt _ _ _ hd
    · exact hind
    · exact hp
  · rintro ⟨zS, ⟨hbox, hhalf, eS', heS', b', v', hw, hlink⟩, zE, hzE, p,
      ⟨-, -, eS, e₀, hSeS, hlw, hp⟩, a, b, ha, hb, hz1, hz2, hzv⟩
    obtain ⟨hp1, ht⟩ := Prod.mk.inj hz1
    obtain ⟨hp2, hwz⟩ := Prod.mk.inj hz2
    have hts : zS.1.1.2.2 = s := (congrArg Prod.snd ht).symm
    dsimp only at heS' hSeS hlw hp hlink
    rw [hts] at heS' hSeS hlw hp hlink
    obtain rfl : eS' = eS := h.eq_of_image_eq (mem_univ s) heS' hSeS
    obtain ⟨hA1, hA2, hr1, hr2⟩ := linkWall_facts hlw
    obtain ⟨h1, h2, -, hslide⟩ := (hband s (mem_univ _) i J hJ e₀ p hp).1
      (by rw [hr1]; exact hεp s (mem_univ _))
    rw [hr1] at h1
    rw [hr2] at h2
    have hza : z.1.1.1 (radialCoord k i) = a := by rw [hp1]; simpa using h1
    have hadd : ∀ (g : ℕ → ℝ) (x : ℝ), g (radialCoord k i) = 0 →
        Pi.single (radialCoord k i) x + g = Function.update g (radialCoord k i) x := by
      intro g x hg
      funext q
      rcases eq_or_ne q (radialCoord k i) with rfl | hq
      · simp [hg]
      · simp [hq]
    have hbox' : (zS.1.1.2.1, s₀) ∈ boxFamily (linkIntervals n k) :=
      (mem_boxFamily_linkIntervalsOver zS.1.1.2.2 s₀).1 hbox
    obtain ⟨-, -, b₂, v₂, hw₂, hlink₂⟩ := (hcol
      ((((Pi.single (radialCoord k i) a + e₀.1), (zS.1.1.2.1, s₀)),
        ((Pi.single (radialCoord k i) b + e₀.2), zS.1.2.2)), z.2) (by
          show ((Pi.single (radialCoord k i) a : ℕ → ℝ) + e₀.1) (radialCoord k i) < c s
          rw [Pi.add_apply, Pi.single_eq_same, hr1, add_zero, ← hza]
          exact hltc)).2
      ⟨(((eS'.1, (zS.1.1.2.1, s₀)), (eS'.2, zS.1.2.2)), zS.2),
        ⟨hbox', hhalf, b', v', hw, hlink⟩, zE, hzE, e₀,
        ⟨hbox', fun d hd ↦ ⟨hhalf d hd, hw ▸ linkDirection_of_lt _ _ _ hd⟩, hlw⟩,
        a, b, ha, hb, rfl, rfl, hzv⟩
    refine ⟨ht ▸ hbox, fun d hd ↦ ?_, (Pi.single (radialCoord k i) a + e₀.1,
      Pi.single (radialCoord k i) b + e₀.2), ?_, b₂, v₂, hwz.trans hw₂, hlink₂⟩
    · rw [ht]
      exact hhalf d hd
    · rw [hp1, hp2, hadd _ a h1, hadd _ b h2, hadd _ a hr1, hadd _ b hr2]
      exact hslide a b ha (hza ▸ hlt)

end CobordismSingularities.StrataSmoothing
