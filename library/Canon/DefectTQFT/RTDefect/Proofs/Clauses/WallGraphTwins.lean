/-
Wall graphs carried along equivalences of the colours.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnitWall
import Canon.Lemmas.DefectTQFT.RT.IsoGraph
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Graph
import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour

/-!
# Wall graphs along equivalences, and walls of the unit

An algebra `A` and an algebra `A'` identified with its image under a monoidal functor give every
wall graph of `A` a twin coloured by `A'`: both are images of one graph of triples, so the
comparisons of the theories on graphs with identified colours apply.  A wall of the unit algebra
has the map of every graph without figure.

## Main results

* `FieldTheoryResults.RTDefect.exists_wallGraph_twin`: the twin.
* `FieldTheoryResults.RTDefect.map_eq_of_isWallGraph_of_iso_unit`: walls of the unit algebra.
-/

open scoped Manifold ContDiff CategoryTheory.Obj
open BordismB CategoryTheory MonoidalCategory MonObj ComonObj DGGPR RibbonGraphB Set
open DefectTQFT DefectTQFT.RT DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph)
open LatticeConjectures.Skein (mapFigure)

noncomputable section

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

universe v u v' u'

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {C' : Type u'} [Category.{v'} C']
  [MonoidalCategory C']

/-- An algebra of the triples of a functor on the triple of two identified algebras. -/
abbrev tripleFrobenius (F : C ⥤ C') [F.Monoidal] (A : C) [FrobeniusObj A] (A' : C')
    (φ : F.obj A ≅ A') : FrobeniusObj (⟨A, A', φ⟩ : IsoGraph F) where
  one := (η[A] : 𝟙_ C ⟶ A)
  mul := (μ[A] : A ⊗ A ⟶ A)
  one_mul := MonObj.one_mul A
  mul_one := MonObj.mul_one A
  mul_assoc := MonObj.mul_assoc A
  counit := (ε[A] : A ⟶ 𝟙_ C)
  comul := (Δ[A] : A ⟶ A ⊗ A)
  counit_comul := ComonObj.counit_comul A
  comul_counit := ComonObj.comul_counit A
  comul_assoc := ComonObj.comul_assoc A
  mul_comul := FrobeniusObj.mul_comul A
  mul_comul' := FrobeniusObj.mul_comul' A

/-- **The twin of a wall graph**: for algebras identified by a monoidal functor a wall graph of
the first and one of the second are the two images of one graph of triples. -/
theorem exists_wallGraph_twin [RightRigidCategory C] [RightRigidCategory C'] (F : C ⥤ C')
    [F.Monoidal] (A : C) [FrobeniusObj A] (A' : C') [FrobeniusObj A'] (φ : F.obj A ≅ A')
    [IsFrobeniusHom φ.hom] {S T : BordismB.ExtendedSurface} {W : BordismB S.surface T.surface}
    {P : BordismB.ClosedOrientedManifold 2} {Φ : P.carrier × ℝ → W.carrier}
    {τ : TriangulationB P.carrier} (hτ : τ.IsOfClass (𝓡 2) 1)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W)
    (hG : IsWallGraph A W.orientation Φ τ G.figure) :
    ∃ (N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (IsoGraph F)))
        (S' := DecoratedSurface.ofExtended T) W)
      (G' : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C'))
        (S' := DecoratedSurface.ofExtended T) W),
      IsWallGraph A' W.orientation Φ τ G'.figure ∧ G.figure = mapFigure IsoGraph.fst N.figure ∧
        G'.figure = mapFigure IsoGraph.snd N.figure := by
  obtain ⟨hΦ, square, core, hdr, h₁, h₂⟩ := hG
  let B : IsoGraph F := ⟨A, A', φ⟩
  let hB : FrobeniusObj B := tripleFrobenius F A A' φ
  obtain ⟨N, hN₁, hN₂, -⟩ := exists_graph_of_drawing
    (S := (DecoratedSurface.ofExtended S : DecoratedSurface (IsoGraph F)))
    (S' := DecoratedSurface.ofExtended T) (W := W) hτ rfl rfl hΦ hdr B
  obtain ⟨G', hG'₁, hG'₂, -⟩ := exists_graph_of_drawing
    (S := (DecoratedSurface.ofExtended S : DecoratedSurface C'))
    (S' := DecoratedSurface.ofExtended T) (W := W) hτ rfl rfl hΦ hdr A'
  have hμ : IsoGraph.snd.map μ[B] = μ[A'] := by
    show ((φ.inv ⊗ₘ φ.inv) ≫ Functor.LaxMonoidal.μ F A A) ≫ F.map μ[A] ≫ φ.hom = μ[A']
    have h := IsMonHom.mul_hom φ.hom
    rw [Functor.obj.μ_def, Category.assoc] at h
    rw [Category.assoc, h, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id]
    simp
  have hΔ : IsoGraph.snd.map Δ[B] = Δ[A'] := by
    show φ.inv ≫ F.map Δ[A] ≫ Functor.OplaxMonoidal.δ F A A ≫ (φ.hom ⊗ₘ φ.hom) = Δ[A']
    have h := IsComonHom.hom_comul φ.hom
    rw [Functor.obj.Δ_def, Category.assoc] at h
    rw [← h, Iso.inv_hom_id_assoc]
  refine ⟨N, G', ⟨hΦ, square, core, hdr, hG'₁, hG'₂⟩,
    Prod.ext (h₁.trans (Set.ext fun z => ⟨?_, ?_⟩))
    (h₂.trans (Set.ext fun w => ⟨?_, ?_⟩)), Prod.ext (hG'₁.trans (Set.ext fun z => ⟨?_, ?_⟩))
    (hG'₂.trans (Set.ext fun w => ⟨?_, ?_⟩))⟩
  · rintro ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, hN₁.ge ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩ := hN₁.subset hy
    exact ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩
  · obtain ⟨w₁, w₂⟩ := w
    rintro ⟨i, j, l, σ, ht, hs, he⟩
    refine ⟨(w₁, if σ = 1 then Arrow.mk Δ[B] else Arrow.mk μ[B]),
      hN₂.ge ⟨i, j, l, σ, ht, hs, rfl⟩, Prod.ext rfl (Eq.trans ?_ he.symm)⟩
    by_cases hσ : σ = 1
    · simp only [if_pos hσ]
      rfl
    · simp only [if_neg hσ]
      rfl
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, j, l, σ, ht, hs, he⟩ := hN₂.subset hy
    refine ⟨i, j, l, σ, ht, hs, ?_⟩
    show (IsoGraph.fst : IsoGraph F ⥤ C).mapArrow.obj y.2 = _
    rw [he]
    by_cases hσ : σ = 1
    · simp only [if_pos hσ]
      rfl
    · simp only [if_neg hσ]
      rfl
  · rintro ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, hN₁.ge ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩ := hN₁.subset hy
    exact ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩
  · obtain ⟨w₁, w₂⟩ := w
    rintro ⟨i, j, l, σ, ht, hs, he⟩
    refine ⟨(w₁, if σ = 1 then Arrow.mk Δ[B] else Arrow.mk μ[B]),
      hN₂.ge ⟨i, j, l, σ, ht, hs, rfl⟩, Prod.ext rfl (Eq.trans ?_ he.symm)⟩
    by_cases hσ : σ = 1
    · simp only [if_pos hσ]
      exact congrArg Arrow.mk hΔ
    · simp only [if_neg hσ]
      exact congrArg Arrow.mk hμ
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, j, l, σ, ht, hs, he⟩ := hN₂.subset hy
    refine ⟨i, j, l, σ, ht, hs, ?_⟩
    show (IsoGraph.snd : IsoGraph F ⥤ C').mapArrow.obj y.2 = _
    rw [he]
    by_cases hσ : σ = 1
    · simp only [if_pos hσ]
      exact congrArg Arrow.mk hΔ
    · simp only [if_neg hσ]
      exact congrArg Arrow.mk hμ

section Unit

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type (w + 1)} [Category.{w} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

attribute [local instance] FrobeniusObj.instTensorUnit

/-- **A wall of the unit algebra has no effect.** -/
theorem map_eq_of_isWallGraph_of_iso_unit (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    {S T : BordismB.ExtendedSurface} (W : BordismB S.surface T.surface) (n : ℤ)
    {A : C} [FrobeniusObj A] (φ : A ≅ 𝟙_ C) [IsFrobeniusHom φ.hom]
    {P : BordismB.ClosedOrientedManifold 2} {Φ : P.carrier × ℝ → W.carrier}
    {τ : TriangulationB P.carrier} (hτ : τ.IsOfClass (𝓡 2) 1)
    (G G₀ : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W)
    (hG : IsWallGraph A W.orientation Φ τ G.figure) (hG₀ : G₀.figure = (∅, ∅)) :
    Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T) ⟨W, G, n⟩ =
      Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
        ⟨W, G₀, n⟩ := by
  have hA : Δ[A] ≫ μ[A] = 𝟙 A := by
    rw [← cancel_mono φ.hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      ← IsComonHom.hom_comul]
    simp [MonObj.mul_def]
  exact (map_eq_of_isWallGraph_unit hθ hD Z W n φ hA hτ G hG).trans
    (map_eq_of_figure_eq Z.isGraphTQFT.1
      ((CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.ofExtended S)
        (S' := DecoratedSurface.ofExtended T) rfl rfl W).trans hG₀.symm) n)

end Unit

end FieldTheoryResults.RTDefect

end
