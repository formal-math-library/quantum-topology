/-
Walls of a unit algebra have no effect.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Erasure
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Graph

/-!
# The graph of a wall of a unit algebra

Let an algebra be isomorphic to the unit and its product undo its coproduct.  Its unit is then an
isomorphism, and through it the product and the coproduct are canonical.  So the graph of a wall
coloured by it is the image of a graph of invisible parts alone, and in a bordism between surfaces
without marked points it has the map of no graph.

## Main results

* `FieldTheoryResults.RTDefect.exists_unitIso_mul`: an identification with the unit that respects the
  product.
* `FieldTheoryResults.RTDefect.map_eq_of_isWallGraph_unit`: such a wall has no effect.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory MonObj ComonObj DGGPR RibbonGraphB Set
open DefectTQFT DefectTQFT.RT DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph)
open FieldTheoryResults.RTDefect.Tagged (forget eraseFigure IsPureFigure ofInvisible)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A unit algebra is canonically the unit.**  Where endomorphisms of the unit commute, the
unit of an algebra isomorphic to the unit is an isomorphism that carries the product to the
unitor. -/
theorem exists_unitIso_mul (hcomm : ∀ f g : End (𝟙_ C), f ≫ g = g ≫ f) (A : C) [MonObj A]
    (a : A ≅ 𝟙_ C) :
    ∃ e : A ≅ 𝟙_ C, e.inv = η[A] ∧ μ[A] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ C)).hom := by
  let f : 𝟙_ C ⟶ 𝟙_ C := η[A] ≫ a.hom
  let g : 𝟙_ C ⟶ 𝟙_ C := (λ_ (𝟙_ C)).inv ≫ (a.inv ⊗ₘ a.inv) ≫ μ[A] ≫ a.hom
  have hfg : f ≫ g = 𝟙 _ := by
    have h : (λ_ (𝟙_ C)).inv ≫ ((f ≫ a.inv) ⊗ₘ a.inv) ≫ μ[A] ≫ a.hom = 𝟙 _ := by
      simp [f, MonoidalCategory.tensorHom_def']
    refine Eq.trans ?_ h
    have e : f ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C := by
      rw [unitors_inv_equal]
      simp
    simp only [g, reassoc_of% e, MonoidalCategory.tensorHom_def]
    simp
  have hiso : η[A] = f ≫ a.inv := by simp [f]
  let e : A ≅ 𝟙_ C := a ≪≫ ⟨g, f, (hcomm g f).trans hfg, hfg⟩
  have he : e.inv = η[A] := hiso.symm
  refine ⟨e, he, ?_⟩
  have h := MonObj.one_mul A
  rw [← he] at h
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← cancel_epi (e.inv ▷ A),
    reassoc_of% h, ← MonoidalCategory.leftUnitor_naturality]
  simp

/-- An algebra on an object identified with the unit, on the invisible tagged object. -/
abbrev taggedFrobenius (A : C) [FrobeniusObj A] (e : A ≅ 𝟙_ C) :
    FrobeniusObj (ofInvisible e) where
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

end Algebra

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A wall of a unit algebra has no effect.**  In a bordism between surfaces without marked
points its graph has the map of the graph without ribbons. -/
theorem map_eq_of_isWallGraph_unit (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    {S T : BordismB.ExtendedSurface} (W : BordismB S.surface T.surface) (n : ℤ)
    {A : C} [FrobeniusObj A] (a : A ≅ 𝟙_ C) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → W.carrier} {τ : TriangulationB F.carrier}
    (hτ : τ.IsOfClass (𝓡 2) 1)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W)
    (hG : IsWallGraph A W.orientation Φ τ G.figure) :
    Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T) ⟨W, G, n⟩ =
      Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
        ⟨W, CobordismGraph.withoutRibbons (S := DecoratedSurface.ofExtended S)
          (S' := DecoratedSurface.ofExtended T) rfl rfl W, n⟩ := by
  obtain ⟨hΦ, square, core, hdr, h₁, h₂⟩ := hG
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hcomm : ∀ f g : End (𝟙_ C), f ≫ g = g ≫ f := fun f g => by
    obtain ⟨c, rfl⟩ := hu.2 f
    exact (Algebra.commutes c g).symm
  obtain ⟨e, -, hμ⟩ := exists_unitIso_mul hcomm A a
  let A' : Tagged C := ofInvisible e
  let hF : FrobeniusObj A' := taggedFrobenius A e
  obtain ⟨N, hN₁, hN₂, -⟩ := exists_graph_of_drawing
    (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
    (S' := DecoratedSurface.ofExtended T) (W := W) hτ rfl rfl hΦ hdr A'
  have hΔ : Tagged.Respects Δ[A'] := fun _ _ => by
    show Δ[A] ≫ (e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ C)).hom = e.hom
    rw [← hμ, reassoc_of% hA]
  have hμ' : Tagged.Respects μ[A'] := fun _ _ => hμ
  have hv : ∀ z ∈ N.figure.1, z.2.2.2 = A' := fun z hz => by
    obtain ⟨i, j, -, -, s, -, b, -, b', -, c, rfl⟩ := hN₁.subset hz
    rfl
  have hw : ∀ w ∈ N.figure.2, w.2 = Arrow.mk Δ[A'] ∨ w.2 = Arrow.mk μ[A'] := fun w hw => by
    obtain ⟨i, j, l, σ, -, -, h⟩ := hN₂.subset hw
    rw [h]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  refine map_eq_of_erase hθ hD Z W n N ⟨fun z hz => ?_, fun w hw' => Or.inr ?_⟩ G _ ?_ ?_
  · rw [hv z hz]
    rfl
  · rcases hw w hw' with h | h <;> rw [h]
    exacts [⟨rfl, rfl, hΔ⟩, ⟨rfl, rfl, hμ'⟩]
  · refine Prod.ext (h₁.trans (Set.ext fun z => ⟨?_, ?_⟩))
      (h₂.trans (Set.ext fun w => ⟨?_, ?_⟩))
    · rintro ⟨i, j, hij, he, s, hs, b, hb, b', hb', c, rfl⟩
      exact ⟨_, hN₁.ge ⟨i, j, hij, he, s, hs, b, hb, b', hb', c, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, j, hij, he, s, hs, b, hb, b', hb', c, rfl⟩ := hN₁.subset hy
      exact ⟨i, j, hij, he, s, hs, b, hb, b', hb', c, rfl⟩
    · obtain ⟨w₁, w₂⟩ := w
      rintro ⟨i, j, l, σ, ht, hs, he⟩
      refine ⟨(w₁, if σ = 1 then Arrow.mk Δ[A'] else Arrow.mk μ[A']),
        hN₂.ge ⟨i, j, l, σ, ht, hs, rfl⟩, Prod.ext rfl ?_⟩
      refine Eq.trans ?_ he.symm
      by_cases hσ : σ = 1
      · simp only [if_pos hσ]
        rfl
      · simp only [if_neg hσ]
        rfl
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, j, l, σ, ht, hs, he⟩ := hN₂.subset hy
      refine ⟨i, j, l, σ, ht, hs, ?_⟩
      show (forget : Tagged C ⥤ C).mapArrow.obj y.2 = _
      rw [he]
      by_cases hσ : σ = 1
      · simp only [if_pos hσ]
        rfl
      · simp only [if_neg hσ]
        rfl
  · refine (CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.ofExtended S)
      (S' := DecoratedSurface.ofExtended T) rfl rfl W).trans ?_
    refine (Prod.ext (image_eq_empty.2 (eq_empty_of_forall_notMem ?_))
      (image_eq_empty.2 (eq_empty_of_forall_notMem ?_))).symm
    · rintro z ⟨hz, hvis⟩
      rw [hv z hz] at hvis
      exact Bool.false_ne_true hvis
    · rintro w ⟨hw', hk⟩
      rcases hw w hw' with h | h <;> rw [h] at hk
      exacts [Bool.noConfusion hk.1, Bool.noConfusion hk.2]

end FieldTheoryResults.RTDefect

end
