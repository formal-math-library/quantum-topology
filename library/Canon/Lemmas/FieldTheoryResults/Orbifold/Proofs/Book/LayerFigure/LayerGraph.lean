/-
Regular forms of the straight collar of the double with one map on each end have one graph.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Equivalence
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.CollarGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value

/-!
# The graph of a collar in another regular position

The collar of a region is one regular position of the straight collar of the double.  Every other
homeomorphism of the cylinder that makes this system regular and agrees with the collar on the two
ends gives a graph which makes a diffeomorphic decorated cobordism, and so does what such a graph
is glued to.

## Main results

* `FieldTheoryResults.Orbifold.RegionCollar.exists_layerGraph`: the graph of the other position.
* `FieldTheoryResults.Orbifold.isDiffeomorphic_joinedGraph`: graphs glued from diffeomorphic second pieces.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open DGGPR DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- Graphs glued from one first piece and second pieces that are diffeomorphic make diffeomorphic
cobordisms, whatever their common weight. -/
theorem isDiffeomorphic_joinedGraph {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' S'' : DecoratedSurface C}
    {W₁ : BordismB S.surface S'.surface} {G₁ : CobordismGraph (S := S) (S' := S') W₁}
    {W₂ : BordismB S'.surface S''.surface} {G₂ G₂' : CobordismGraph (S := S') (S' := S'') W₂}
    (h : ∀ m, (⟨W₂, G₂, m⟩ : DecoratedCobordism S' S'').IsDiffeomorphic ⟨W₂, G₂', m⟩)
    {X X' : BordismB S.surface S''.surface} {T : CobordismGraph (S := S) (S' := S'') X}
    {T' : CobordismGraph (S := S) (S' := S'') X'} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {k₁ : W₁.carrier → X'.carrier} {k₂ : W₂.carrier → X'.carrier}
    (hj : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (hsupp : T.support = j₁ '' G₁.support ∪ j₂ '' G₂.support)
    (hfig₁ : {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ W₁.outEnd)} =
      (G₁.figure.map j₁).1 ∪ (G₂.figure.map j₂).1)
    (hfig₂ : T.figure.2 = (G₁.figure.map j₁).2 ∪ (G₂.figure.map j₂).2)
    (hk : BordismB.IsGluing W₁ W₂ X' k₁ k₂)
    (hsupp' : T'.support = k₁ '' G₁.support ∪ k₂ '' G₂'.support)
    (hfig₁' : {z ∈ T'.figure.1 | z.1 ∉ range (k₁ ∘ W₁.outEnd)} =
      (G₁.figure.map k₁).1 ∪ (G₂'.figure.map k₂).1)
    (hfig₂' : T'.figure.2 = (G₁.figure.map k₁).2 ∪ (G₂'.figure.map k₂).2) (m : ℤ) :
    (⟨X, T, m⟩ : DecoratedCobordism S S'').IsDiffeomorphic ⟨X', T', m⟩ := by
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  set n : ℤ := (0 : ℤ) + 0 - β.maslovIndexB (W₁.pushLagrangian S.lagrangian) S'.lagrangian
    (W₂.pullLagrangian S''.lagrangian) with hn
  obtain ⟨ψ, hψ, hfig, -⟩ := DecoratedCobordism.IsGluing.isDiffeomorphic_congr
    (M₁ := (⟨W₁, G₁, 0⟩ : DecoratedCobordism S S'))
    (M₂ := (⟨W₂, G₂, 0⟩ : DecoratedCobordism S' S'')) (X := ⟨X, T, n⟩)
    ⟨j₁, j₂, hj, hsupp, hfig₁, hfig₂, β, hβ, hn⟩
    (DecoratedCobordism.isDiffeomorphic_refl _) (h 0) (X' := ⟨X', T', n⟩)
    ⟨k₁, k₂, hk, hsupp', hfig₁', hfig₂', β, hβ, hn⟩
  exact ⟨ψ, hψ, hfig, rfl⟩

/-- Two maps of a bordism that agree on both ends agree on the boundary. -/
theorem eq_on_boundary_of_ends {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
    {X : Type} {f f' : V.carrier → X}
    (hin : ∀ y, f (V.inEnd y) = f' (V.inEnd y)) (hout : ∀ y, f (V.outEnd y) = f' (V.outEnd y))
    {z : V.carrier} (hz : z ∈ (𝓡∂ (2 + 1)).boundary V.carrier) : f z = f' z := by
  have h0 : ∀ a : EuclideanHalfSpace 1, a.1 0 = 0 → a = Manifold.halfLineMk 0 := fun a ha => by
    rw [← Manifold.halfLineMk_coord a]
    exact congrArg _ ha
  rw [V.boundary_eq] at hz
  rcases hz with ⟨⟨a, y⟩, ha, rfl⟩ | ⟨⟨a, y⟩, ha, rfl⟩ <;> obtain rfl := h0 a ha
  exacts [hin y, hout y]

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A system carried to a regular one by a homeomorphism fixed on the boundary has a graph, and
it makes the decorated cobordism of the graph of the system. -/
theorem exists_graph_map {d : R.DualData C}
    (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d) (hR : R.IsRegular)
    (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) (hR' : (R.map e hB).IsRegular)
    {G' : CobordismGraph (S := S) (S' := S') V} (hG' : G'.figure = d.innerFigure) :
    ∃ G'' : CobordismGraph (S := S) (S' := S') V, G''.figure = (d.map e hB).innerFigure ∧
      ∀ m : ℤ, (⟨V, G', m⟩ : DecoratedCobordism S S').IsDiffeomorphic ⟨V, G'', m⟩ := by
  have hd' := ((hasSmoothEnds_map_iff d e hB hfix).2 hd).marksMatch
  obtain ⟨G'', hG'', -⟩ := ((d.map e hB).ribbons hR' hd').exists_cobordismGraph
  exact ⟨G'', hG''.trans (TetraSystem.DualData.figure_ribbons (d.map e hB) hR' hd'), fun m =>
    TetraSystem.isDiffeomorphic_of_homeomorph (M := ⟨V, G', m⟩) (M' := ⟨V, G'', m⟩) e hB hR hR'
      hd.marksMatch hd' (hG'.trans (TetraSystem.DualData.figure_ribbons d hR hd.marksMatch).symm)
      hG'' (IsEndTrack.refl S) (IsEndTrack.refl S')
      (fun y => hfix _ (BordismB.inEnd_mem_boundary V y))
      (fun y => hfix _ (BordismB.outEnd_mem_boundary V y)) rfl⟩

end Carried

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  (R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))

/-- The figure of the coloured system carried by a homeomorphism depends on the map alone. -/
theorem innerFigure_map_congr {h h' : V.carrier ≃ₜ V.carrier} (e : h = h')
    (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hB' : h' '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (w : Fin R.card → Fin 4 → Fin 4 → ℕ) :
    (datumData D (R.map h hB) w).innerFigure = (datumData D (R.map h' hB') w).innerFigure := by
  subst e
  rfl

end Congr

namespace RegionCollar

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K}
  (A : RegionCollar hδ hK)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The graph of the collar in another regular position.**  It makes the decorated cobordism of
the graph of the collar, up to diffeomorphism, when the position agrees with the collar on the
ends. -/
theorem exists_layerGraph (w : Fin A.system.card → Fin 4 → Fin 4 → ℕ)
    (e' : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier)
    (he' : e' '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)
    (hreg : ((doubleCollar hδ hK).map e' he').IsRegular)
    (hin : ∀ y, e' ((BordismB.cylinder (atomSurface g).surface).inEnd y) =
      A.map ((BordismB.cylinder (atomSurface g).surface).inEnd y))
    (hout : ∀ y, e' ((BordismB.cylinder (atomSurface g).surface).outEnd y) =
      A.map ((BordismB.cylinder (atomSurface g).surface).outEnd y))
    {G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (BordismB.cylinder (atomSurface g).surface)}
    (hG' : G'.figure = (datumData D A.system w).innerFigure) :
    ∃ G'' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
        (BordismB.cylinder (atomSurface g).surface),
      G''.figure = (datumData D ((doubleCollar hδ hK).map e' he') w).innerFigure ∧
      ∀ m : ℤ, (⟨_, G', m⟩ : DecoratedCobordism
          (halfDualSurface D (atomSurface g) A.triangulation)
          (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)).IsDiffeomorphic
        ⟨_, G'', m⟩ := by
  have hagree := fun z hz => eq_on_boundary_of_ends
    (V := BordismB.cylinder (atomSurface g).surface) (f := e') (f' := A.map) hin hout (z := z) hz
  set e := A.map.symm.trans e' with he
  have hfix : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier →
      e x = x := by
    intro x hx
    rw [← A.map_boundary] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [he, Homeomorph.trans_apply, A.map.symm_apply_apply]
    exact hagree z hz
  have hB : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier :=
    (image_congr hfix).trans (image_id' _)
  have hAe : A.map.trans e = e' :=
    Homeomorph.ext fun z => congrArg e' (A.map.symm_apply_apply z)
  have hAeB : A.map.trans e '' (𝓡∂ (2 + 1)).boundary
      (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := hAe.symm ▸ he'
  have hR' : (A.system.map e hB).IsRegular := by
    suffices h : ∀ f hf, f = e' → ((doubleCollar hδ hK).map f hf).IsRegular from h _ hAeB hAe
    intro f hf hfe
    subst hfe
    exact hreg
  obtain ⟨G'', hG'', hdiff⟩ :=
    exists_graph_map (A.hasSmoothEnds D w) A.isRegular e hB hfix hR' hG'
  exact ⟨G'', hG''.trans (innerFigure_map_congr D (doubleCollar hδ hK) hAe hAeB he' w), hdiff⟩

end RegionCollar

end FieldTheoryResults.Orbifold

end
