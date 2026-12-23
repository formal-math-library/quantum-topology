/-
Stable equivalence of links in thickened surfaces is stable Reidemeister equivalence.
-/
import Canon.Lemmas.Checks.StableReidemeister.ClosedModel
import Canon.Lemmas.Checks.StableReidemeister.Lift
import Canon.Lemmas.Checks.StableReidemeister.Proofs.OfMap
import Canon.Lemmas.Checks.StableReidemeister.Unique

/-!
# From diagrams to links

Two diagrams on compact oriented surfaces which are stably Reidemeister equivalent are diagrams of
stably equivalent links.  A sequence of isotopies and Reidemeister moves on a common larger surface
lifts to an isotopy of curves in the thickened surface, and this isotopy takes place in a part of
the surface which also lies in a closed surface.  Links which come from the same curves have the
same Gauss diagram, so they are stably equivalent.

## Main results

* `Checks.StableReidemeister.DiagramPair.orientedStablyEquivalent_iff_stablyEquivalent`: links in
  thickened closed surfaces are stably equivalent exactly when their diagrams are stably
  Reidemeister equivalent.
* `Checks.StableReidemeister.DiagramPair.exists_related_draws`: every diagram is stably
  Reidemeister equivalent to a diagram of a link.  Every link has a diagram by
  `Checks.StableReidemeister.DiagramPair.exists_isDiagramOf`.
-/

open Set Function Skein.Fibred Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

variable {Z : CompactSurface} {n : ℕ} {c : Fin n → ℝ → Z.carrier × unitInterval}
  {P Q : Virtual.SurfaceLink}

/-- **Two closed models of curves over a marked diagram are stably equivalent.** -/
theorem IsClosedModel.orientedStablyEquivalent (hP : IsClosedModel c P) (hQ : IsClosedModel c Q)
    {D : MarkedDiagram (𝓡∂ 2) Z.carrier n} (hD : ∀ i t, (c i t).1 = D i t) :
    P.OrientedStablyEquivalent Q := by
  have hreg := hP.isRegular hD
  obtain ⟨_, _, _, e₁, b₁, -⟩ := id hP
  obtain ⟨_, _, s₂, e₂, b₂, -⟩ := id hQ
  rcases isEmpty_or_nonempty P.S with hS | hS
  · exact Virtual.SurfaceLink.orientedStablyEquivalent_of_map hreg (e₁.symm.trans e₂) isEmptyElim
      (fun i _ s => isEmptyElim (P.proj i s)) (fun i s => isEmptyElim (P.proj i s))
      fun i s => isEmptyElim (P.proj i s)
  obtain ⟨i₀, t₀, -⟩ := P.meets (Classical.arbitrary P.S, 0)
  have : Nonempty Q.S := ⟨s₂ (b₂ (e₁.symm i₀) t₀).1⟩
  obtain ⟨e, f, g, h⟩ := hP.exists_map
  obtain ⟨e', f', g', h'⟩ := hQ.exists_map
  have h1 (i : Fin n) (t : ℝ) : g' (f (P.proj (e i) t)) = Q.proj (e' i) t :=
    (congrArg g' (h i t).2.1).trans (congrArg Prod.fst (h' i t).1).symm
  refine Virtual.SurfaceLink.orientedStablyEquivalent_of_map hreg (e.symm.trans e') (g' ∘ f)
    (fun i j s t h2 => ?_) (fun i t => ?_) fun i t => ?_
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have h3 := congrArg f' ((h1 i s).symm.trans (h2.trans (h1 j t)))
    rw [(h' i s).2.1, (h' j t).2.1] at h3
    exact (congrArg Prod.fst (h i s).1).trans
      ((congrArg g h3).trans (congrArg Prod.fst (h j t).1).symm)
  · obtain ⟨i, rfl⟩ := e.surjective i
    have h3 := (h' i t).2.2.2
    rw [← (h i t).2.1] at h3
    exact h3.2.comp (h i t).2.2.1.2 h3.1 (h i t).2.2.1.1
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [Equiv.trans_apply, e.symm_apply_apply]
    refine (h' i t).1.trans (Prod.ext (congrArg g' (h i t).2.1.symm) ?_)
    exact (congrArg Prod.snd (h i t).1).symm

namespace DiagramPair

variable {X Y : DiagramPair}

/-- The link `P` in a thickened closed surface **realises** the diagram `X`: it is a closed model
of curves in the thickened surface of `X` which have the diagram as their projection. -/
def IsRealisedBy (X : DiagramPair) (P : Virtual.SurfaceLink) : Prop :=
  ∃ c : Fin X.n → ℝ → X.surface.carrier × unitInterval,
    IsCoreSystem ((𝓡∂ 2).prod (𝓡∂ 1)) (fun i s => c i (2 * Real.pi * s)) ∧
      X.diagram.IsMarkedShadow (thick X.surface.orientation) Prod.fst c ∧ IsClosedModel c P

/-- Every diagram is realised by a link. -/
theorem exists_isRealisedBy (X : DiagramPair) : ∃ P, X.IsRealisedBy P := by
  obtain ⟨c, hc, hD⟩ := exists_isCoreSystem_isMarkedShadow X.diagram
  obtain ⟨P, -, -, hP, -⟩ := exists_isClosedModel_of_joined (joined_refl hc)
  exact ⟨P, c, hc, hD, hP⟩

/-- Every diagram is related to a diagram which draws a link. -/
theorem exists_related_draws (X : DiagramPair) : ∃ Y P, X.Related Y ∧ Y.Draws P := by
  obtain ⟨P, c, hc, hD, W, j, s, e, b, hj, hs, hint, hbc, hbP⟩ := X.exists_isRealisedBy
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hb : IsCoreSystem ((𝓡∂ 2).prod (𝓡∂ 1)) fun i s => b i (2 * Real.pi * s) := by
    obtain ⟨b', h1, h2⟩ := hj.thicken.exists_isCoreSystem hc fun i t => ⟨b i (2 * Real.pi * t),
      isInteriorPoint_thick_iff.2 ⟨hint i _, (isInteriorPoint_thick_iff.1
        ((congrArg _ (hbc i _)).mpr (hc.2.2.2.2 i t))).2⟩, hbc i _⟩
    have h3 : b' = fun i s => b i (2 * Real.pi * s) := funext fun i => funext fun s =>
      hj.thicken.injective ((h2 i s).trans (hbc i _).symm)
    exact h3 ▸ h1
  obtain ⟨b', D, h1, h2⟩ := exists_joined_isMarkedShadow hE W.orientation hb
  refine ⟨⟨W, X.n, D⟩, P, ⟨X.surface, id, j, isOrientedEmbedding_id _, hj, Equiv.refl _, ?_⟩,
    s, hs, e, _, ?_, hs.isMarkedShadow hE P.finrank_eq h1.right h2⟩
  · have h3 := h1.map hj
    simp only [hbc] at h3
    exact reidemeisterRelated_of_joined X.surface h3
      ((isOrientedEmbedding_id _).isMarkedShadow hE hE hc hD) (hj.isMarkedShadow hE hE h1.right h2)
  · have h3 := h1.map hs
    simp only [hbP] at h3
    exact h3

/-- **Related diagrams are realised by stably equivalent links.** -/
theorem Related.orientedStablyEquivalent (h : X.Related Y) (hX : X.IsRealisedBy P)
    (hY : Y.IsRealisedBy Q) : P.OrientedStablyEquivalent Q := by
  obtain ⟨Z, f, g, hf, hg, e, h⟩ := h
  obtain ⟨c, hc, hD, hP⟩ := hX
  obtain ⟨c', hc', hD', hQ⟩ := hY
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h1 := hf.isMarkedShadow hE hE hc hD
  have h2 := isMarkedShadow_reindex (hg.isMarkedShadow hE hE hc' hD') e
  obtain ⟨c₁, h3, h4⟩ := exists_joined_of_reidemeisterRelated h (hf.isCoreSystem hc) h1
  have h5 := h3.trans (joined_of_isMarkedShadow hE Z.orientation h3.right
    (isCoreSystem_reindex (hg.isCoreSystem hc') e) h4 h2)
  obtain ⟨R, R', hR, hPR, hQR⟩ := exists_isClosedModel_of_joined h5
  exact .trans _ _ _ ((hP.map hf).orientedStablyEquivalent hPR h1.1) (.trans _ _ _
    (.rel _ _ (.inl hR)) (hQR.orientedStablyEquivalent ((hQ.map hg).reindex e) h2.1))

/-- Every diagram is related to itself. -/
theorem related_refl (X : DiagramPair) : X.Related X :=
  ⟨X.surface, id, id, isOrientedEmbedding_id _, isOrientedEmbedding_id _, Equiv.refl _, .refl⟩

/-- A diagram which draws a link is realised by an isotopic link. -/
theorem Draws.exists_isRealisedBy (h : X.Draws P) : ∃ Q, P.IsIsotopic Q ∧ X.IsRealisedBy Q := by
  obtain ⟨f, hf, e, c, hc, hD⟩ := h
  obtain ⟨c₀, hc₀, hD₀⟩ := exists_isCoreSystem_isMarkedShadow X.diagram
  have h1 := (hc.trans (joined_of_isMarkedShadow P.finrank_eq P.orientation hc.right
    (hf.isCoreSystem hc₀) hD (hf.isMarkedShadow finrank_euclideanSpace_fin P.finrank_eq hc₀
      hD₀))).reindex e.symm
  simp only [Equiv.apply_symm_apply] at h1
  obtain ⟨L, h₁, h₂, hL, hLc⟩ := exists_withLink_of_joined h1
  exact ⟨P.withLink L h₁ h₂, hL, c₀, hc₀, hD₀, X.surface, id, f, e, c₀,
    isOrientedEmbedding_id _, hf,
    fun i t => (isInteriorPoint_thick_iff.1 (hc₀.isInteriorPoint_of_two_pi i t)).1, fun i t => rfl,
    fun i t => ((hLc (e i) t).trans
      (congrArg (fun k => Prod.map f id (c₀ k t)) (e.symm_apply_apply i))).symm⟩

/-- **Equivalent diagrams are realised by equivalent links.** -/
theorem orientedStablyEquivalent_of_stablyEquivalent (h : StablyEquivalent X Y)
    (hX : X.IsRealisedBy P) (hY : Y.IsRealisedBy Q) : P.OrientedStablyEquivalent Q := by
  induction h generalizing P Q with
  | rel X Y h => exact h.orientedStablyEquivalent hX hY
  | refl X => exact X.related_refl.orientedStablyEquivalent hX hY
  | symm X Y _ ih => exact .symm _ _ (ih hY hX)
  | trans X Z Y _ _ ih₁ ih₂ =>
    obtain ⟨R, hR⟩ := Z.exists_isRealisedBy
    exact .trans _ _ _ (ih₁ hX hR) (ih₂ hR hY)

/-- **Stable equivalence of links is stable Reidemeister equivalence of their diagrams.** -/
theorem orientedStablyEquivalent_iff_stablyEquivalent (hX : X.Draws P) (hY : Y.Draws Q) :
    P.OrientedStablyEquivalent Q ↔ StablyEquivalent X Y := by
  refine ⟨fun h => stablyEquivalent_of_orientedStablyEquivalent h hX hY, fun h => ?_⟩
  obtain ⟨P', hP, hX'⟩ := hX.exists_isRealisedBy
  obtain ⟨Q', hQ, hY'⟩ := hY.exists_isRealisedBy
  exact .trans _ _ _ (.rel _ _ (.inl hP)) (.trans _ _ _
    (orientedStablyEquivalent_of_stablyEquivalent h hX' hY') (.symm _ _ (.rel _ _ (.inl hQ))))

end DiagramPair

end Checks.StableReidemeister
