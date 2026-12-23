/-
Glued ends from the ends of the four kinds.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndAt

/-!
# Glued ends from the four kinds

An end at east infinity sits at the tautological map of its curve with the changed chords; such
maps of different ends are no translates of each other.  So the ends of the four kinds are glued
ends of the orbit space once each is one end, those of two stories are apart from all others, and
every sequence of orbits has a limit or runs into one of them.

## Main results

* `BorderedFloer.Strips.exists_gluedEnds_of_kinds`: the glued ends.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram HeegaardFloer FloerAnalysis

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **Glued ends from the four kinds.**  East ends are given at each map of their curve, two-story
ends by themselves, apart from each other and from the east ones. -/
theorem exists_gluedEnds_of_kinds (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (h₁ : (H.imageStoryEnds J x y n ρs).Finite) (h₂ : (H.imageJoinEnds J x y n ρs).Finite)
    (h₃ : (H.imageShuffleEnds J x y n ρs).Finite) (h₄ : (H.imageCollisionEnds J x y n ρs).Finite)
    (heast : ∀ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ),
      ((∃ l τ, ρ = ρs.set l τ ∧ ((l, τ, H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
          (l, τ, H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs) →
      ∃ N L, Orbits.IsEndAt (M := tautMaps H J x y n ρs) v.1 N L)
    (N₁ : H.imageStoryEnds J x y n ρs → ℝ → Set (Orbits.Space (tautMaps H J x y n ρs)))
    (L₁ : H.imageStoryEnds J x y n ρs → Orbits.Space (tautMaps H J x y n ρs) → ℝ)
    (htwo : ∀ e, Orbits.IsEnd (N₁ e) (L₁ e))
    (hapart : ∀ e e', e ≠ e' → ∃ ε > 0, Disjoint (N₁ e ε) (N₁ e' ε))
    (hapartEast : ∀ e (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      H.embeddedIndex x y n ρ = 1 → ∀ v : tautMaps H J x y n ρ,
        ∃ ε > 0, ∃ U ∈ 𝓝 v.1, Disjoint (N₁ e ε)
          (Orbits.mk (tautMaps H J x y n ρs) '' (Subtype.val ⁻¹' U)))
    (hbreak : ∀ w : ℕ → tautMaps H J x y n ρs,
      (∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs), StrictMono φ ∧
        Tendsto (fun j => FloerAnalysis.translate (τ j) (w (φ j)).1) atTop (𝓝 v.1)) ∨
      (∃ e, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∀ᶠ j in atTop, Orbits.mk _ (w (φ j)) ∈ N₁ e ε) ∨
      ∃ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ)
        (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ ∧
        Tendsto (fun j => FloerAnalysis.translate (τ j) (w (φ j)).1) atTop (𝓝 v.1) ∧
        ((∃ l τ', ρ = ρs.set l τ' ∧
            ((l, τ', H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
              (l, τ', H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
          ∃ (l : ℕ) (hl : l + 1 < ρs.length),
            ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
            (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs)) :
    ∃ (N : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) → ℝ →
            Set (Orbits.Space (tautMaps H J x y n ρs)))
      (L : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) →
            Orbits.Space (tautMaps H J x y n ρs) → ℝ) (ε₀ : ℝ), GluedEnds N L ε₀ := by
  classical
  have := h₁.to_subtype
  have := h₂.to_subtype
  have := h₃.to_subtype
  have := h₄.to_subtype
  -- the changed chords and the point of an end at east infinity
  let key : H.imageJoinEnds J x y n ρs ⊕ (H.imageShuffleEnds J x y n ρs ⊕
      H.imageCollisionEnds J x y n ρs) →
        List (Finset (Fin (4 * k) × Fin (4 * k))) × Set (Set (H.Surface × ℂ)) :=
    Sum.elim (fun e => (ρs.set e.1.1 e.1.2.1, e.1.2.2))
      (Sum.elim (fun e => (ρs.set e.1.1 e.1.2.1, e.1.2.2))
        fun e => (if hl : e.1.1 + 1 < ρs.length then
          ρs.take e.1.1 ++ joinChordSets ρs[e.1.1] ρs[e.1.1 + 1] :: ρs.drop (e.1.1 + 2) else [],
            e.1.2))
  have hkey : Function.Injective key := by
    rintro (⟨⟨l, τ, O⟩, hl, hs, he⟩ | ⟨⟨l, τ, O⟩, hl, hs, he⟩ | ⟨⟨l, O⟩, hl, hs, he⟩)
      (⟨⟨l', τ', O'⟩, hl', hs', he'⟩ | ⟨⟨l', τ', O'⟩, hl', hs', he'⟩ | ⟨⟨l', O'⟩, hl', hs', he'⟩) h
    all_goals simp only [key, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    all_goals obtain ⟨h, rfl⟩ := h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
        set_ne_set hl (ne_of_isWeak (.inl hs)) c h : (l, τ) = (l', τ'))
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
        set_ne_set hl (ne_of_isWeak (.inl hs)) c h : (l, τ) = (l', τ'))
      exact absurd hs' (not_isWeakShuffle_of_isWeakSplitting hs)
    · exact absurd ((dif_pos hl') ▸ h) (set_ne_collide hl')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
        set_ne_set hl (ne_of_isWeak (.inr hs)) c h : (l, τ) = (l', τ'))
      exact absurd hs (not_isWeakShuffle_of_isWeakSplitting hs')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
        set_ne_set hl (ne_of_isWeak (.inr hs)) c h : (l, τ) = (l', τ'))
      rfl
    · exact absurd ((dif_pos hl') ▸ h) (set_ne_collide hl')
    · exact absurd ((dif_pos hl) ▸ h.symm) (set_ne_collide hl)
    · exact absurd ((dif_pos hl) ▸ h.symm) (set_ne_collide hl)
    · rw [dif_pos hl, dif_pos hl'] at h
      rcases lt_trichotomy l l' with hlt | rfl | hlt
      · exact absurd h (collide_ne_collide hm hne hl hlt hs)
      · rfl
      · exact absurd h.symm (collide_ne_collide hm hne hl' hlt hs')
  have hmem : ∀ e, (key e).2 ∈ H.imageModuliSpace J x y n (key e).1 ∧
      H.embeddedIndex x y n (key e).1 = 1 := by
    rintro (⟨⟨l, τ, O⟩, hl, -, he, hO⟩ | ⟨⟨l, τ, O⟩, hl, -, he, hO⟩ | ⟨⟨l, O⟩, hl, -, he, hO⟩)
    · exact ⟨hO, he⟩
    · exact ⟨hO, he⟩
    · simp only [key, Sum.elim_inr, dif_pos hl]
      exact ⟨hO, he⟩
  have hcorner : ∀ e, ∃ v : tautMaps H J x y n (key e).1,
      H.translates (graph H v.1) = (key e).2 := fun e => by
    obtain ⟨C, hC, he⟩ := (hmem e).1
    obtain ⟨w, hw, rfl⟩ := exists_graph_eq hC
    exact ⟨⟨w, hw⟩, he⟩
  choose v hv using hcorner
  have hdata : ∀ e, ∃ N L, Orbits.IsEndAt (M := tautMaps H J x y n ρs) (v e).1 N L := fun e => by
    refine heast _ (v e) ?_
    rw [hv e]
    rcases e with ⟨⟨l, τ, O⟩, h⟩ | ⟨⟨l, τ, O⟩, h⟩ | ⟨⟨l, O⟩, h⟩
    · exact .inl ⟨l, τ, rfl, .inl h⟩
    · exact .inl ⟨l, τ, rfl, .inr h⟩
    · refine .inr ⟨l, h.1, ?_, h⟩
      simp only [key, Sum.elim_inr, dif_pos h.1]
  choose N₂ L₂ hN₂ using hdata
  have hne' : ∀ e, ∃ z z', (v e).1 z ≠ (v e).1 z' := fun e =>
    exists_ne_of_mem_tautMaps (by rw [(hmem e).2]; norm_num) (v e).2
  -- all ends
  let ι := (H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
    (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)
  let f : ι ≃ H.imageStoryEnds J x y n ρs ⊕ (H.imageJoinEnds J x y n ρs ⊕
    (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) := Equiv.sumAssoc _ _ _
  let N : ι → ℝ → Set (Orbits.Space (tautMaps H J x y n ρs)) :=
    fun i => Sum.elim N₁ N₂ (f i)
  let L : ι → Orbits.Space (tautMaps H J x y n ρs) → ℝ := fun i => Sum.elim L₁ L₂ (f i)
  have hend : ∀ i, Orbits.IsEnd (N i) (L i) := fun i => by
    show Orbits.IsEnd (Sum.elim N₁ N₂ (f i)) (Sum.elim L₁ L₂ (f i))
    rcases f i with e | e
    · exact htwo e
    · exact (hN₂ e).toIsEnd
  have happ : ∀ e e', ∃ ε > 0, Disjoint (N₁ e ε) (N₂ e' ε) := fun e e' => by
    obtain ⟨ε, hε, U, hU, hd⟩ := hapartEast e _ (hmem e').2 (v e')
    obtain ⟨ε', hε', hsub⟩ := (hN₂ e').near U hU
    exact ⟨min ε ε', lt_min hε hε', hd.mono ((htwo e).mono (lt_min hε hε') (min_le_left _ _))
      (((hN₂ e').mono (lt_min hε hε') (min_le_right _ _)).trans hsub)⟩
  refine ⟨N, L, Orbits.exists_gluedEnds (fun i => (hend i).isOpen) (fun i => (hend i).mono)
    (fun i => (hend i).continuousOn) (fun i => (hend i).large)
    (fun i => (hend i).exists_glued) (fun i => (hend i).unique) (fun i => (hend i).no_limit)
    (fun i j hij => ?_) fun a => ?_⟩
  · show ∃ ε > 0, Disjoint (Sum.elim N₁ N₂ (f i) ε) (Sum.elim N₁ N₂ (f j) ε)
    have hne_f : f i ≠ f j := f.injective.ne hij
    generalize f i = a, f j = b at hne_f ⊢
    rcases a with e | e <;> rcases b with e' | e'
    · exact hapart e e' fun h => hne_f (congrArg Sum.inl h)
    · exact happ e e'
    · obtain ⟨ε, hε, hd⟩ := happ e' e
      exact ⟨ε, hε, hd.symm⟩
    · refine (hN₂ e).exists_disjoint (hN₂ e') (hne' e) (hne' e')
        (translate_ne_of_ne (v e).2 (v e').2 ?_)
      rw [hv e, hv e']
      exact hkey.ne fun h => hne_f (congrArg Sum.inr h)
  · choose w hw using fun j => Quotient.mk_surjective (a j)
    rcases hbreak w with ⟨φ, τ, p, hφ, hp⟩ | ⟨e, φ, hφ, he⟩ | ⟨ρ, p, φ, τ, hφ, hp, hkind⟩
    · exact .inl ⟨_, φ, hφ, (Orbits.tendsto_mk_of_translates translate_mem_tautMaps hp).congr
        fun j => hw (φ j)⟩
    · refine .inr ⟨f.symm (.inl e), φ, hφ, fun ε hε => ?_⟩
      filter_upwards [he ε hε] with j hj
      show a (φ j) ∈ Sum.elim N₁ N₂ (f (f.symm (.inl e))) ε
      rw [f.apply_symm_apply, ← hw (φ j)]
      exact hj
    · obtain ⟨e, he⟩ : ∃ e, key e = (ρ, H.translates (graph H p.1)) := by
        rcases hkind with ⟨l, τ', rfl, h | h⟩ | ⟨l, hl, rfl, h⟩
        · exact ⟨.inl ⟨_, h⟩, rfl⟩
        · exact ⟨.inr (.inl ⟨_, h⟩), rfl⟩
        · exact ⟨.inr (.inr ⟨_, h⟩), by simp only [key, Sum.elim_inr, dif_pos hl]⟩
      obtain ⟨hρ, hO⟩ := Prod.ext_iff.1 he
      subst hρ
      obtain ⟨r, hr⟩ := exists_translate_eq_of_translates_eq p.2 (v e).2
        ((hO.symm).trans (hv e).symm)
      refine .inr ⟨f.symm (.inr e), φ, hφ, fun ε hε => ?_⟩
      have hlim : Tendsto (fun j => FloerAnalysis.translate (τ j + r) (w (φ j)).1) atTop
          (𝓝 (v e).1) := by
        have hc : Continuous fun u : C(closedBall (0 : ℂ) 1,
            SymmetricProductSpace H.Surface H.genus) => FloerAnalysis.translate r u :=
          (ContinuousMap.continuous_precomp (diskShift r)).congr fun u =>
            (translate_eq_comp_diskShift r u).symm
        have := (hc.tendsto p.1).comp hp
        rw [hr] at this
        exact this.congr fun j => Orbits.translate_translate r (τ j) _
      filter_upwards [(hN₂ e).eventually_mem translate_mem_tautMaps hlim hε] with j hj
      show a (φ j) ∈ Sum.elim N₁ N₂ (f (f.symm (.inr e))) ε
      rw [f.apply_symm_apply, ← hw (φ j)]
      exact hj

end BorderedFloer.Strips
