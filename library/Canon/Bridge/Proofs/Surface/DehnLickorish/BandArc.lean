/-
An arc from the core of a band to a parallel, read in the coordinates of the band.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# Arcs in a band

* `Canon.exists_path_of_arc`: an arc that starts on the core of a band, ends on the upper parallel
  and misses both parallels before that is the image of a path of the plane.
-/

noncomputable section

open Set Function Filter
open scoped Topology Manifold ContDiff unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M}

/-- An arc that starts at the origin of a band, ends on the parallel at height one and meets
neither parallel at height `±1` before is carried by a path of the plane. -/
theorem exists_path_of_arc (he : IsAnnularBand (𝓡 2) e) {γ : ℝ → M}
    (hc : ContinuousOn γ (Ioc 0 1)) (h0 : Tendsto γ (𝓝[>] 0) (𝓝 (e (0, 0))))
    (hoff : ∀ τ ∈ Ioo (0 : ℝ) 1,
      γ τ ∉ (range fun x => e (x, 1)) ∪ range fun x => e (x, -1))
    (h1 : γ 1 ∈ range fun x => e (x, 1)) :
    ∃ (r : ℝ) (P : Path ((0 : ℝ), (0 : ℝ)) (r, 1)), ∀ s : I,
      e (P s) = e (0, 0) ∨ ∃ τ ∈ Ioc (0 : ℝ) 1, e (P s) = γ τ := by
  classical
  have hint : ∀ τ ∈ Ioo (0 : ℝ) 1, γ τ ∈ range e := by
    -- the open strip and the outside of the closed one
    set U := e '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    have hU : IsOpen U := he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hcpt : IsCompact (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
    have hsub : ∀ x ∈ e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
        x ∉ (range fun x => e (x, 1)) ∪ range (fun x => e (x, -1)) → x ∈ U := by
      rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ hn
      refine ⟨(x, s), ⟨mem_univ _, ?_, ?_⟩, rfl⟩
      · exact hs.1.lt_of_ne fun h => hn (.inr ⟨x, congrArg (fun y => e (x, y)) h⟩)
      · exact hs.2.lt_of_ne fun h => hn (.inl ⟨x, congrArg (fun y => e (x, y)) h.symm⟩)
    have hUsub : U ⊆ e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Ioo_subset_Icc_self hs⟩, ?_⟩
      conv_rhs => rw [← Int.fract_add_floor x, he.apply_add_int]
    rcases IsPreconnected.subset_or_subset hU hcpt.isClosed.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (hUsub hy))
      (by
        rintro _ ⟨τ, hτ, rfl⟩
        exact or_iff_not_imp_right.2 fun h => hsub _ (not_not.1 h) (hoff τ hτ))
      (isPreconnected_Ioo.image γ (hc.mono Ioo_subset_Ioc_self)) with h | h
    · exact fun τ hτ => image_subset_range _ _ (h ⟨τ, hτ, rfl⟩)
    · obtain ⟨τ, hτ, hτ'⟩ := ((h0.eventually_mem (hU.mem_nhds
        ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩)).and (Ioo_mem_nhdsGT one_pos)).exists
      exact absurd (hUsub hτ) (h ⟨τ, hτ', rfl⟩)
  -- the closed arc in the band
  set η := update γ 0 (e (0, 0)) with hη
  have hηc : ContinuousOn η (Icc 0 1) := by
    refine continuousOn_update_iff.2 ⟨hc.mono fun τ hτ => ?_, fun _ => ?_⟩
    · exact ⟨lt_of_le_of_ne hτ.1.1 (Ne.symm hτ.2), hτ.1.2⟩
    · exact h0.mono_left (nhdsWithin_mono _ fun τ hτ =>
        lt_of_le_of_ne hτ.1.1 (Ne.symm hτ.2))
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, η τ ∈ range e := fun τ hτ => by
    rcases eq_or_ne τ 0 with rfl | h
    · rw [hη, update_self]
      exact mem_range_self _
    · rw [hη, update_of_ne h]
      rcases hτ.2.eq_or_lt with rfl | h'
      · obtain ⟨x, hx⟩ := h1
        exact ⟨_, hx⟩
      · exact hint τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h), h'⟩
  -- lift it to the strip
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hbr : range e ⊆ range b := by
    rintro _ ⟨⟨x, s⟩, rfl⟩
    exact ⟨_, hbe x s⟩
  let G : C(I, range b) := ⟨fun s => ⟨η s, hbr (hmem s s.2)⟩,
    (hηc.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _⟩
  let F : C(I, Circle × ℝ) :=
    ⟨fun s => hb.isEmbedding.toHomeomorph.symm (G s), by fun_prop⟩
  have hF : ∀ s, b (F s) = η s := fun s =>
    congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply (G s))
  have hF0 : F 0 = (Circle.exp (2 * Real.pi * 0), 0) := hb.injective <| by
    rw [hF, hbe]
    simp [hη]
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((ContinuousMap.fst : C(Circle × ℝ, Circle)).comp F) 0 (by simp [hF0])
  have hlift : ∀ s, e (L s / (2 * Real.pi), (F s).2) = η s := fun s => by
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hF]
    exact congrArg b (Prod.ext (congrFun hL s) rfl)
  have hend : (F 1).2 = 1 := by
    obtain ⟨x, hx⟩ := h1
    have h := (hlift 1).trans
      ((show η ((1 : I) : ℝ) = γ 1 by simp [hη]).trans hx.symm)
    exact (he.injective_mod _ _ h).1
  refine ⟨L 1 / (2 * Real.pi), ⟨⟨fun s => (L s / (2 * Real.pi), (F s).2), by fun_prop⟩,
    by simp [hL0, hF0], by simp [hend]⟩, fun s => ?_⟩
  change e (L s / (2 * Real.pi), (F s).2) = _ ∨ _
  rcases eq_or_ne (s : ℝ) 0 with h | h
  · exact .inl (by rw [hlift, h, hη, update_self])
  · refine .inr ⟨s, ⟨lt_of_le_of_ne s.2.1 (Ne.symm h), s.2.2⟩, ?_⟩
    change e (L s / (2 * Real.pi), (F s).2) = _
    rw [hlift, hη, update_of_ne h]

end Canon

end
