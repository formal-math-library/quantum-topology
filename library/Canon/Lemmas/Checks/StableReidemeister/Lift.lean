/-
Reidemeister moves of diagrams on a surface lift to isotopies of links in the thickened surface.
-/
import Canon.Lemmas.Checks.StableReidemeister.Draws
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Skein.MarkedReidemeister.Carried
import Canon.Lemmas.Skein.MarkedReidemeister.DiscReplacement
import Canon.Lemmas.Skein.MarkedReidemeister.IsotopyStep

/-!
# Lifting Reidemeister moves

Every marked diagram on a compact oriented surface is a marked shadow of curves in the thickened
surface, and a sequence of isotopies and Reidemeister moves of the diagram lifts to a smooth
family of such systems of curves.
-/

open Set Function Diagram MarkedDiagram Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

variable {Z : CompactSurface} {n : ℕ} {D D' : MarkedDiagram (𝓡∂ 2) Z.carrier n}

/-- Every marked diagram is a marked shadow of curves in the thickened surface. -/
theorem exists_isCoreSystem_isMarkedShadow (D : MarkedDiagram (𝓡∂ 2) Z.carrier n) :
    ∃ c : Fin n → ℝ → Z.carrier × unitInterval,
      IsCoreSystem ((𝓡∂ 2).prod (𝓡∂ 1)) (fun i s => c i (2 * Real.pi * s)) ∧
        D.IsMarkedShadow (thick Z.orientation) Prod.fst c := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := exists_isRealizationBand (finrank_thick hE) hE (thick Z.orientation)
    (isIBundle (𝓡∂ 2) Z.carrier) D
  exact ⟨_, isCoreSystem_of_isTwistedBandFamily hb.1, hb.isMarkedShadow⟩

/-- **One move lifts to an isotopy.** -/
theorem exists_joined_of_step
    (h : D.OrientedIsotopic D' ∨ D.IsMove1 D' ∨ D.IsMove2 D' ∨ D.IsMove3 D')
    {c : Fin n → ℝ → Z.carrier × unitInterval}
    (hc : IsCoreSystem ((𝓡∂ 2).prod (𝓡∂ 1)) fun i s => c i (2 * Real.pi * s))
    (hD : D.IsMarkedShadow (thick Z.orientation) Prod.fst c) :
    ∃ c', Joined ((𝓡∂ 2).prod (𝓡∂ 1)) c c' ∧
      D'.IsMarkedShadow (thick Z.orientation) Prod.fst c' := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hps := isIBundle (𝓡∂ 2) Z.carrier
  obtain ⟨b, hb, hbc⟩ := hD.exists_isRealizationBand (finrank_thick hE) hE hps
    hc.contMDiff_of_two_pi hc.periodic_of_two_pi hc.isInteriorPoint_of_two_pi
    fun _ _ _ _ => hc.sameParam_of_eq
  obtain ⟨g, ⟨-, b', hb', hgb', -⟩, Φ, h1, h0, -, hΦ⟩ :
      ∃ g, FramedOver D' (thick Z.orientation) Prod.fst g ∧
        BandCarries ((𝓡∂ 2).prod (𝓡∂ 1)) b g := by
    rcases h with ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hmark⟩ | h
    · exact exists_framedOver_of_transport (finrank_thick hE) hE _ hps hψ hψ0 hφ
        (fun i t => (congrFun hψ1 (i, t)).symm) hmark hb.framedOver
    · exact exists_framedOver_of_isMove (finrank_thick hE) hE _ hps h hb.framedOver
  refine ⟨fun i s => g i (s, 0), ⟨fun u i s => (Φ (u, b i (s, 0))).2,
    (exists_isCoreFamily_of_diffeotopy hb.1 Φ h1).2, ?_, ?_⟩, ?_⟩
  · funext i s
    exact (congrArg Prod.snd (h0 (b i (s, 0)))).trans (hbc i s)
  · funext i s
    exact congrArg Prod.snd (hΦ (i, s, 0) (by simp [strips]))
  · have h2 : (fun i s => g i (s, 0)) = fun i s => b' i (s, 0) :=
      funext fun i => funext fun s => hgb' i s
    rw [h2]
    exact hb'.isMarkedShadow

/-- **Sequences of moves lift to isotopies.**  If a sequence of isotopies of the surface and
Reidemeister moves leads from a marked shadow of a system of curves to another diagram, then the
other diagram is a marked shadow of curves which are joined to the first ones. -/
theorem exists_joined_of_reidemeisterRelated (h : ReidemeisterRelated D D')
    {c : Fin n → ℝ → Z.carrier × unitInterval}
    (hc : IsCoreSystem ((𝓡∂ 2).prod (𝓡∂ 1)) fun i s => c i (2 * Real.pi * s))
    (hD : D.IsMarkedShadow (thick Z.orientation) Prod.fst c) :
    ∃ c', Joined ((𝓡∂ 2).prod (𝓡∂ 1)) c c' ∧
      D'.IsMarkedShadow (thick Z.orientation) Prod.fst c' := by
  induction h with
  | refl => exact ⟨c, joined_refl hc, hD⟩
  | tail _ h ih =>
    obtain ⟨c₁, h1, h2⟩ := ih
    obtain ⟨c₂, h3, h4⟩ := exists_joined_of_step h h1.right h2
    exact ⟨c₂, h1.trans h3, h4⟩

end Checks.StableReidemeister
