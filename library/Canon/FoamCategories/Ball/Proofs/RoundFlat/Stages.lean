/-
Stages with one critical point are shaped steps.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.CleanRims
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Drawings
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Enlarged
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shadows
import Canon.Lemmas.FloerLinks.Adapted.Fitting
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MovedLevels

/-!
# Stages over a round disc

Stacks of flat cobordisms are flat, and a product before or behind one does not change its shadow.
A stage with one critical point is, from a drawing adapted to the small disc about that point, a
Morse event whose piece, with the lines beside it, has the shape of the stage over the large disc.

## Main results

* `FloerLinks.EventValues.exists_relHomeomorph_cylinder_stack`, `_stack_cylinder`.
* `FloerLinks.EventValues.exists_criticalShaped`: **the step of one critical point**.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {o c : ℝ × ℝ} {ρ r : ℝ} {V U : Set (ℝ × ℝ)} {z₀ : ℝ}
  {n l m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {J : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Flat over a set, the last link has the points of the first off it. -/
theorem IsFlatOver.mem_last_iff {S : Knot.LinkCobordism K L} (hS : IsFlatOver S V z₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : planeProj x ∉ V) : x ∈ L.carrier ↔ x ∈ K.carrier :=
  (mem_iff_of_one_le S le_rfl x).symm.trans (hS.rest 1 ⟨zero_le_one, le_rfl⟩ x hx)

/-- The product over the first link is flat. -/
theorem IsFlatOver.cylinder_first {S : Knot.LinkCobordism K L} (hS : IsFlatOver S V z₀) :
    IsFlatOver (Knot.LinkCobordism.cylinder K) V z₀ :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ x hx hK =>
    hS.height 0 ⟨le_rfl, zero_le_one⟩ x hx ((mem_iff_of_nonpos S le_rfl x).2 hK)⟩

/-- The product over the last link is flat. -/
theorem IsFlatOver.cylinder_last {S : Knot.LinkCobordism K L} (hS : IsFlatOver S V z₀) :
    IsFlatOver (Knot.LinkCobordism.cylinder L) V z₀ :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ x hx hL =>
    hS.height 1 ⟨zero_le_one, le_rfl⟩ x hx ((mem_iff_of_one_le S le_rfl x).2 hL)⟩

/-- Stacks of flat cobordisms are flat. -/
theorem IsFlatOver.stack {S : Knot.LinkCobordism K J} {S' : Knot.LinkCobordism J L}
    (hS : IsFlatOver S V z₀) (hS' : IsFlatOver S' V z₀) : IsFlatOver (S.stack S') V z₀ := by
  refine ⟨fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · constructor
    · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
      · exact (hS.rest _ ⟨by linarith [ht.1], by linarith [show t ≤ 1 / 2 from h]⟩ x hx).1 hm
      · exact (hS.mem_last_iff hx).1 ((hS'.rest _
          ⟨by linarith [show 1 / 2 ≤ t from h], by linarith [ht.2]⟩ x hx).1 hm)
    · intro hK
      rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨h, (hS.rest _ ⟨by linarith [ht.1], by linarith⟩ x hx).2 hK⟩
      · exact Or.inr ⟨h, (hS'.rest _ ⟨by linarith, by linarith [ht.2]⟩ x hx).2
          ((hS.mem_last_iff hx).2 hK)⟩
  · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
    · exact hS.height _ ⟨by linarith [ht.1], by linarith [show t ≤ 1 / 2 from h]⟩ x hx hm
    · exact hS'.height _ ⟨by linarith [show 1 / 2 ≤ t from h], by linarith [ht.2]⟩ x hx hm

/-- Staged cobordisms are flat. -/
theorem IsStaged.isFlatOver {S : Knot.LinkCobordism K L} (hS : IsStaged V z₀ S) :
    IsFlatOver S V z₀ := by
  induction hS with
  | still h _ => exact h
  | critical h _ => exact h
  | stack _ _ _ ih₁ ih₂ => exact ih₁.stack ih₂

/-- A product put before a flat cobordism does not change its shadow, up to fixing the rim. -/
theorem exists_relHomeomorph_cylinder_stack {X Y : DrawnLink}
    {S : Knot.LinkCobordism X.link Y.link} (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hVc : V ⊆ Canon.openRoundDisc c r) (hr : r ≠ 0) {Z : Set (ℝ × ℝ)}
    (hZ : Disjoint Z (interior (Canon.roundDisc c r))) :
    ∃ f g, IsRelHomeomorph (pieceRim Z)
      (flatShadow ((Knot.LinkCobordism.cylinder X.link).stack S) (Canon.roundDisc c r))
      (flatShadow S (Canon.roundDisc c r)) f g := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  set e : ℝ := min ε 1 / 2
  have he : 0 < e := half_pos (lt_min hε one_pos)
  have heε : e < ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have he1 : e < 1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  let σ : ℝ → ℝ := fun t => max (2 * t - 1) (e / ((1 + e) / 2) * t)
  have hle : ∀ {t : ℝ}, t ≤ (1 + e) / 2 → e / ((1 + e) / 2) * t ≤ e := fun {t} ht => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hcases : ∀ t : ℝ, t ≤ 1 → σ t = 2 * t - 1 ∧ e ≤ 2 * t - 1 ∨ σ t ≤ e ∧ 2 * t - 1 ≤ e := by
    intro t _
    rcases le_total t ((1 + e) / 2) with h | h
    · exact .inr ⟨max_le (by linarith) (hle h), by linarith⟩
    · refine .inl ⟨max_eq_left ?_, by linarith⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
  refine exists_relHomeomorph_retime hV (isCompact_roundDisc c r)
    (hVc.trans (LocalMaps.interior_roundDisc_eq hr).superset) hS
    (hS.cylinder_first.stack hS) hZ (σ := σ) (by fun_prop) (fun a _ b _ hab => ?_) ?_ ?_
    fun t ht x => ?_
  · exact max_lt_max (by linarith) (by gcongr)
  · show max (2 * (0 : ℝ) - 1) _ = 0
    rw [mul_zero (e / _)]
    norm_num
  · show max (2 * (1 : ℝ) - 1) _ = 1
    rw [max_eq_left]
    · norm_num
    · rw [mul_one, div_le_iff₀ (by linarith)]
      linarith
  · refine Iff.trans (b := (x, 2 * t - 1) ∈ S.carrier) ⟨?_, fun hx => ?_⟩ ?_
    · rintro (⟨h, hx⟩ | ⟨-, hx⟩)
      · exact (mem_iff_of_nonpos S (by linarith [show t ≤ 1 / 2 from h]) x).2 hx
      · exact hx
    · rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨h, (mem_iff_of_nonpos S (by linarith) x).1 hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rcases hcases t ht.2 with ⟨h, -⟩ | ⟨h, h'⟩
      · rw [h]
      · exact ((hb _ (h'.trans_lt heε)).1 x).trans ((hb _ (h.trans_lt heε)).1 x).symm

/-- A product put behind a flat cobordism does not change its shadow, up to fixing the rim. -/
theorem exists_relHomeomorph_stack_cylinder {X Y : DrawnLink}
    {S : Knot.LinkCobordism X.link Y.link} (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hVc : V ⊆ Canon.openRoundDisc c r) (hr : r ≠ 0) {Z : Set (ℝ × ℝ)}
    (hZ : Disjoint Z (interior (Canon.roundDisc c r))) :
    ∃ f g, IsRelHomeomorph (pieceRim Z)
      (flatShadow (S.stack (Knot.LinkCobordism.cylinder Y.link)) (Canon.roundDisc c r))
      (flatShadow S (Canon.roundDisc c r)) f g := by
  obtain ⟨ε, hε, ht1⟩ := S.top'
  set e : ℝ := min ε 1 / 2
  have he : 0 < e := half_pos (lt_min hε one_pos)
  have heε : e < ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have he1 : e < 1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  let σ : ℝ → ℝ := fun t => min (2 * t) (1 - e / ((1 + e) / 2) * (1 - t))
  have hcases : ∀ t : ℝ, σ t = 2 * t ∨ 1 - e ≤ σ t ∧ 1 - e ≤ 2 * t := by
    intro t
    rcases le_total t ((1 - e) / 2) with h | h
    · refine .inl (min_eq_left ?_)
      rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · refine .inr ⟨le_min (by linarith) ?_, by linarith⟩
      rw [sub_le_sub_iff_left, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
  refine exists_relHomeomorph_retime hV (isCompact_roundDisc c r)
    (hVc.trans (LocalMaps.interior_roundDisc_eq hr).superset) hS
    (hS.stack hS.cylinder_last) hZ (σ := σ) (by fun_prop) (fun a _ b _ hab => ?_) ?_ ?_
    fun t ht x => ?_
  · exact min_lt_min (by linarith) (by gcongr)
  · show min (2 * (0 : ℝ)) _ = 0
    rw [mul_zero, sub_zero, mul_one, min_eq_left]
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  · show min (2 * (1 : ℝ)) (1 - _ * (1 - 1)) = 1
    rw [sub_self, mul_zero (e / _)]
    norm_num
  · refine Iff.trans (b := (x, 2 * t) ∈ S.carrier) ⟨?_, fun hx => ?_⟩ ?_
    · rintro (⟨-, hx⟩ | ⟨h, hx⟩)
      · exact hx
      · exact (mem_iff_of_one_le S (by linarith [show 1 / 2 ≤ t from h]) x).2 hx
    · rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, (mem_iff_of_one_le S (by linarith) x).1 hx⟩
    · rcases hcases t with h | ⟨h, h'⟩
      · rw [h]
      · exact ((ht1 _ (by linarith)).1 x).trans ((ht1 _ (by linarith)).1 x).symm


/-- Of diagrams that agree outside a disc inside, one touches a rim only at its exits if the other
does. -/
theorem touchesRimAtEnds_of_inner {D D' : DrawnDiagram} {U₀ : Set (ℝ × ℝ)} {i : ℕ}
    (hA : AgreeOutside D D' U₀ i) (hsub : U₀ ⊆ interior U) (hrim : TouchesRimAtEnds D U) :
    TouchesRimAtEnds D' U := by
  have out : ∀ {e : Fin D.numEdges}, ¬InDisc D U e → ∃ e', ¬InDisc D' U e' ∧
      D.tail e = D'.tail e' ∧ D.head e = D'.head e' := fun {e} he => by
    obtain ⟨e', -, ht, hh⟩ := hA.exists_not_inDisc fun h : InDisc D U₀ e =>
      he ⟨interior_subset (hsub h.1), interior_subset (hsub h.2)⟩
    exact ⟨e', by rwa [InDisc, ← ht, ← hh], ht, hh⟩
  intro e he
  by_cases hin : InDisc D' U₀ e
  · exact ⟨.inl (hsub hin.1), .inl (hsub hin.2)⟩
  obtain ⟨e₁, -, ht, hh⟩ := hA.symm.exists_not_inDisc hin
  obtain ⟨a, b⟩ := hrim e₁ (by rw [InDisc, ← ht, ← hh]; exact he)
  rw [ht, hh]
  refine ⟨a.imp id fun ⟨g, hg, hgh⟩ => ?_, b.imp id fun ⟨g, hg, hgh⟩ => ?_⟩
  · obtain ⟨g', hg', -, hh'⟩ := out hg
    exact ⟨g', hg', hh'.symm.trans hgh⟩
  · obtain ⟨g', hg', ht', -⟩ := out hg
    exact ⟨g', hg', ht'.symm.trans hgh⟩

/-- Off a smaller disc a flat cobordism over a disc has the upright lines over the first link's
points. -/
theorem flatShadow_eq_union {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link}
    {o' c' : ℝ × ℝ} {ρ' r' s : ℝ} (hr' : 0 < r') (hs : 0 ≤ s) (hsr : s < r')
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c' s →
      ((x, t) ∈ S.carrier ↔ x ∈ X.link.carrier))
    (hsub : Canon.roundDisc o' ρ' ⊆ U) (hconv : Convex ℝ U)
    (himg' : X.chart '' Canon.roundDisc o' ρ' = Canon.roundDisc c' r')
    (htouch : diagramSupport X.diagram ∩ U ⊆ discSupport X.diagram U) :
    flatShadow S (X.chart '' U) = flatShadow S (Canon.roundDisc c' r') ∪
      (X.chart '' (discSupport X.diagram U ∩ rimPoints X.diagram (Canon.roundDisc o' ρ'))) ×ˢ
        Icc (0 : ℝ) 1 := by
  have hsmall : Canon.roundDisc c' s ⊆ Canon.openRoundDisc c' r' := fun x hx =>
    lt_of_le_of_lt (show (x.1 - c'.1) ^ 2 + (x.2 - c'.2) ^ 2 ≤ s ^ 2 from hx)
      (pow_lt_pow_left₀ hsr hs two_ne_zero)
  ext ⟨y, t⟩
  constructor
  · rintro ⟨ht, hy, p, hp, hm⟩
    simp only at hp hm hy ht
    by_cases hy' : y ∈ Canon.roundDisc c' r'
    · exact Or.inl ⟨ht, hy', p, hp, hm⟩
    obtain ⟨q, hqU, rfl⟩ := hy
    have hK := (hrest t ht p (hp ▸ fun hh => hy' (le_of_lt (α := ℝ) (hsmall hh)))).1 hm
    have hdiag : q ∈ diagramSupport X.diagram :=
      X.chart.injective.mem_set_image.1 (Placement.image_support X.draws ▸ hp ▸
        mem_image_of_mem planeProj hK)
    refine Or.inr ⟨⟨q, ⟨htouch ⟨hdiag, hqU⟩, subset_closure ⟨hdiag, fun hq' => hy' ?_⟩⟩, rfl⟩, ht⟩
    exact himg' ▸ mem_image_of_mem _ hq'
  · rintro (⟨ht, hy, hp⟩ | ⟨⟨q, ⟨hqD, hqR⟩, hqy⟩, ht⟩)
    · refine ⟨ht, ?_, hp⟩
      exact image_mono hsub (himg' ▸ hy)
    simp only at hqy ht
    obtain ⟨x, ⟨e, he, rfl⟩, hqx⟩ := mem_iUnion₂.1 hqD
    have hdiag : q ∈ diagramSupport X.diagram := mem_iUnion.2 ⟨e, hqx⟩
    obtain ⟨p, hp, hpq⟩ : y ∈ planeProj '' X.link.carrier :=
      Placement.image_support X.draws ▸ hqy ▸ mem_image_of_mem _ hdiag
    refine ⟨ht, ⟨q, hconv.segment_subset he.1 he.2 hqx, hqy⟩, p, hpq, (hrest t ht p ?_).2 hp⟩
    intro hin
    refine rimPoints_subset hqR (X.chart.injective.mem_set_image.1 ?_)
    rw [X.chart.image_interior, himg', hqy]
    exact (LocalMaps.interior_roundDisc_eq hr'.ne').superset (hsmall (hpq ▸ hin))

/-- **A stage with one critical point is shaped** over the disc, from some drawing of its first
link agreeing outside with any adapted one. -/
theorem exists_criticalShaped (hN : 2 ≤ N) {d : ℤ} {c' : ℝ × ℝ} {r' : ℝ}
    {S : Knot.LinkCobordism K L} (hρ : 0 < ρ) (hV : IsCompact V) (hVc : V ⊆ Canon.openRoundDisc c r)
    (hr : r ≠ 0)
    (hS : IsFlatOver S V z₀) (hone : IsOneCritical V d c' r' S)
    (hslab : d = -1 → ∃ (t ε : ℝ) (w θ : ℝ → ℝ), MorseFlat.IsSaddleSlab
      (MorseFlat.translated S (MorseFlat.centring c' z₀)).toSlab t ε r' w θ)
    (D : DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D K h)
    (hA : AgreeOutside D D (Canon.roundDisc o ρ) D.numCrossings)
    (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (himg : h '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : K.toPeriodOne.HasCleanRim c r)
    (hP : ∃ P : Diagram.PlaneDiagram m, P.IsProjectionOf L) :
    ∃ (D₁ : DrawnDiagram) (hu₁ : D₁.IsUncoloured) (ha₁ : CrossingsApart D₁)
      (h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd₁ : Draws D₁ K h₁)
      (D₂ : DrawnDiagram) (hu₂ : D₂.IsUncoloured) (ha₂ : CrossingsApart D₂)
      (h₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd₂ : Draws D₂ L h₂),
      AgreeOutside D D₁ (Canon.roundDisc o ρ) D.numCrossings ∧
      D₁.numCrossings = D.numCrossings ∧ TouchesRimAtEnds D₁ (Canon.roundDisc o ρ) ∧
      EqOn h₁ h (interior (Canon.roundDisc o ρ))ᶜ ∧
      AgreeOutside D D₂ (Canon.roundDisc o ρ) D.numCrossings ∧
      D₂.numCrossings = D.numCrossings ∧ TouchesRimAtEnds D₂ (Canon.roundDisc o ρ) ∧
      EqOn h₂ h (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsShapedMovie N k (Canon.roundDisc o ρ) (Canon.roundDisc c r) ⟨D₁, hu₁, ha₁, n, K, h₁, hd₁⟩
        ⟨D₂, hu₂, ha₂, m, L, h₂, hd₂⟩ S := by
  obtain ⟨hr', hsubV, ⟨s, hs, hsr, hrest⟩, hclean', -⟩ := id hone
  let X : DrawnLink := ⟨D, hu, ha, n, K, h, hd⟩
  obtain ⟨E, huE, haE, e, hdE, o', ρ', hAE, hmE, hrimE, heqE, himgE, hρ', hsub₁, hfitE, hrimE',
    himgE', hfix, hquad⟩ := exists_adaptedDrawing (X := X) hρ hA hrim himg hclean hV hVc K hd.2.1
      hS.cylinder_first hr' hsubV hclean'
  obtain ⟨D₁, hu₁, ha₁, h₁, hd₁, D₂, hu₂, ha₂, h₂, hd₂, T, F, hAin, hmin, heqin, hF, hev, hshape⟩ :=
    exists_criticalStep (N := N) (X := ⟨E, huE, haE, n, K, e, hdE⟩) hN hρ' hfitE hrimE' hquad
      himgE' hfix hP hS hone hslab
  set U := Canon.roundDisc o ρ with hUdef
  set U₀ := Canon.roundDisc o' ρ' with hU₀def
  -- straight to the drawing that the event starts from
  have hA₁ : AgreeOutside D D₁ U D.numCrossings := hAE.trans <|
    hmE ▸ Adapted.agreeOutside_of_subset hAin (strictConvex_roundDisc o ρ)
      (isCompact_roundDisc o ρ) (hmE.symm ▸ hAE.2.2.2.2.2.2.1) (hsub₁.trans interior_subset) le_rfl
  have hm₁ : D₁.numCrossings = D.numCrossings := hmin.trans hmE
  have hrim₁ : TouchesRimAtEnds D₁ U := touchesRimAtEnds_of_inner hAin hsub₁ hrimE
  have heq₁ : EqOn h₁ h (interior U)ᶜ :=
    (heqin.mono (compl_subset_compl.2 (interior_mono (hsub₁.trans interior_subset)))).trans heqE
  have himg₁ : h₁ '' U = Canon.roundDisc c r := (LocalMaps.image_eq_of_eqOn_compl heq₁).trans himg
  have himg₁' : h₁ '' U₀ = Canon.roundDisc c' r' :=
    (LocalMaps.image_eq_of_eqOn_compl heqin).trans himgE'
  let X₁ : DrawnLink := ⟨D₁, hu₁, ha₁, n, K, h₁, hd₁⟩
  obtain ⟨i, hA₀, hi₁, hi₂, -⟩ := id hF
  have hfitU : FitsDisc D₁ U D₁.numCrossings := hm₁.symm ▸ hA₁.2.2.2.2.2.2.1
  have hA₂ : AgreeOutside D₁ D₂ U D₁.numCrossings := Adapted.agreeOutside_of_subset hA₀
    (strictConvex_roundDisc o ρ) (isCompact_roundDisc o ρ) hfitU (hsub₁.trans interior_subset)
    hi₁.le
  have hm₂ : D₂.numCrossings = D₁.numCrossings := hi₂.trans hi₁.symm
  obtain ⟨T', G, hG, hGF, f, g, hfg⟩ := exists_isFlatMap_enlarged hF hsub₁ hA₂
  obtain ⟨hTc, hTsub⟩ := isCompact_support_of_isFlatMap hF
  have heqU : EqOn h₁ h₂ (interior U)ᶜ :=
    hev.chart_eq.mono (compl_subset_compl.2 (interior_mono (hsub₁.trans interior_subset)))
  have hR : IsCompact (discSupport D₁ U ∩ rimPoints D₁ U₀) := by
    refine IsCompact.inter_right ?_ isClosed_closure
    refine (((Set.finite_range fun e => (D₁.tail e, D₁.head e)).subset ?_).isCompact_biUnion
      fun x _ => ?_)
    · rintro _ ⟨e, -, rfl⟩
      exact ⟨e, rfl⟩
    · rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hshape' := hshape.enlarge (U₀ := U₀) (Z := rimPoints D₁ U) hTc hTsub
    (fun x hx => by
      rw [himg₁']
      exact hx.2.1)
    hR inter_subset_right
    (disjoint_left.2 fun q hq hq' => rimPoints_subset hq' (hsub₁ hq))
    (hev.chart_eq.mono rimPoints_subset) hfg
  rw [← flatShadow_eq_union (U := U) hr' hs hsr hrest (hsub₁.trans interior_subset)
    (strictConvex_roundDisc o ρ).convex himg₁'
    (inter_subset_discSupport hd₁ hfitU hr himg₁ hclean)] at hshape'
  change IsShaped h₁ h₂ (rimPoints D₁ U) T' (flatShadow (X := X₁) _ (h₁ '' U)) at hshape'
  rw [himg₁] at hshape'
  have hmov₂ : IsShapedMovie N k U (Canon.roundDisc c r) X₁ ⟨D₂, hu₂, ha₂, m, L, h₂, hd₂⟩ S := by
    refine ⟨heqU.mono rimPoints_subset, T', _, G, hG, hshape', ?_⟩
    rw [homologyMap_eq_of_toFun_eq hGF]
    exact .morse hev (Knot.LinkCobordism.SameFrames.refl S).isotopicB
  exact ⟨D₁, hu₁, ha₁, h₁, hd₁, D₂, hu₂, ha₂, h₂, hd₂, hA₁, hm₁, hrim₁, heq₁, hA₁.trans (hm₁ ▸ hA₂),
    hm₂.trans hm₁, touchesRimAtEnds_of_inner hA₀ hsub₁ hrim₁, heqU.symm.trans heq₁, hmov₂⟩

end FloerLinks.EventValues

end
