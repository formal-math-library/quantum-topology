import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel
import Canon.DGGPR.StateSpace.Proofs.Closed.Parts
import Canon.Lemmas.DGGPR.Bichrome.ClosedValue
import Canon.Lemmas.DGGPR.Bichrome.Cofillings

/-!
# The values of closed bichrome cobordisms

When connected closed manifolds with bichrome graphs have one value of the renormalised invariant,
so have all closed admissible bichrome cobordisms. It is invariant under diffeomorphisms and
multiplicative under disjoint unions.

## Main results

* `DGGPR.exists_isClosedValue_iff`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- **Closed admissible bichrome cobordisms have one value**, invariant under diffeomorphisms and
multiplicative, when closed bichrome graphs with a projective blue edge have a value in space and
at most one in each connected closed manifold. -/
theorem exists_isClosedValue_iff (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    (huniq : ∀ (N : ClosedOrientedManifold 3) (T : InManifold (BichromeColour C) N.orientation)
      (V V' : C) (z z' : k), ConnectedSpace N.carrier →
      IsRenormalizedValueAt k θ hF Λ t D δ T V z → IsRenormalizedValueAt k θ hF Λ t D δ T V' z' →
        z = z')
    (hex : ∀ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      IsBichrome i G → (∃ r V, Projective V ∧ G.colouring.ribbon r = blue V) →
        ∃ (V : C) (x : k), IsGraphValueAt k θ hF Λ t G V x) :
    ∃ Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      (∀ X, X.IsAdmissible → ∀ z, IsClosedValue k θ hF Λ t D δ X z ↔ z = Z X) ∧
      (∀ X X', X.toDecorated.IsDiffeomorphic X'.toDecorated → Z X = Z X') ∧
      ∀ M N X, M.toDecorated.IsGluing N.toDecorated X.toDecorated → Z X = Z M * Z N := by
  have hE : (DecoratedSurface.empty : DecoratedSurface C).blue = DecoratedSurface.empty :=
    DecoratedSurface.blue_empty
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).blue.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := C)
  have hδ : δ ≠ 0 := by
    obtain ⟨dp, dm, ⟨-, -, -, -, -, -, hp, hm⟩, hD, rfl⟩ := hR
    exact div_ne_zero (fun h => mul_ne_zero hp hm (by rw [← hD, h]; simp)) hm
  obtain ⟨Z, hempty, hconn, hmul, hdiffeo⟩ := ClosedInvariant.exists_partProduct hE hδ
    (R := fun X z => ∃ T V, X.HasClosedGraph T ∧ IsRenormalizedValueAt k θ hF Λ t D δ T V z) (by
      rintro X X' ψ hc ho hfig z z' ⟨T, V, hT, hz⟩ ⟨T', V', hT', hz'⟩
      obtain ⟨N, f, hf⟩ := Spanning.exists_closedModel X'.toBordismB
      obtain rfl : T.mapDiffeomorph ψ ho = T' := InManifold.ext_figure
        ((congrArg (BordismFigure.map ψ) hT).trans (hfig.trans hT'.symm))
      exact huniq N _ V V' z z' (f.surjective.connectedSpace f.continuous)
        ((hz.mapDiffeomorph ψ ho).mapDiffeomorph f hf) (hz'.mapDiffeomorph f hf))
  refine ⟨fun X => Z X.toDecorated, fun X hX z => ⟨fun h => ?_, ?_⟩, fun X X' h => hdiffeo _ _ h,
    fun M N X h => hmul _ _ _ h⟩
  · clear hX
    induction h with
    | empty X h => exact (hempty _ h).symm
    | connected X h T hT V z hz => exact (hconn _ z h ⟨T, V, hT, hz⟩).symm
    | union M N X y z _ _ h hM hN => rw [hM, hN, ← hmul _ _ _ h]
  · rintro rfl
    obtain ⟨X, hb⟩ := X
    have ind : ∀ {S : DecoratedSurface (BichromeColour C)} (_ : S = DecoratedSurface.empty)
        {p : DecoratedCobordism S S → Prop}, (∀ X, IsEmpty X.toBordismB.carrier → p X) →
        (∀ X, ConnectedSpace X.toBordismB.carrier → ∀ T, X.HasClosedGraph T → p X) →
        (∀ P Q X, P.IsGluing Q X → p P → p Q → p X) → ∀ X, p X := by
      rintro S rfl p h₁ h₂ h₃ X
      refine DecoratedCobordism.induction_on_components X h₁ (fun X h => ?_) h₃
      obtain ⟨T, hT⟩ := X.exists_hasClosedGraph
      exact h₂ X h T hT
    revert hb hX
    refine ind hE (p := fun X => ∀ hb, (⟨X, hb⟩ : BichromeCobordism i DecoratedSurface.empty
      DecoratedSurface.empty).IsAdmissible → IsClosedValue k θ hF Λ t D δ ⟨X, hb⟩ (Z X))
      (fun X h hb _ => ?_) (fun X h T hT hb hX => ?_) (fun P Q X h hP hQ hb hX => ?_) X
    · rw [hempty X h]
      exact .empty ⟨X, hb⟩ h
    · obtain ⟨n, L, Tb, φ, G, κ, hG, hκ, hGb, hcol⟩ := hb.exists_isSurgeryPresentation hE hT
      obtain ⟨z, hz, -, W, hW, e⟩ := hX (Classical.arbitrary _)
        (disjoint_right.2 fun _ ⟨y, _⟩ => isEmptyElim y)
      obtain ⟨r, hr⟩ := hcol z ((congrArg Prod.fst hT).superset hz)
      obtain ⟨V, x, hx⟩ := hex G hGb ⟨r, W, hW, hr.trans e⟩
      have hz : IsRenormalizedValueAt k θ hF Λ t D δ T V _ :=
        ⟨hR, n, L, Tb, φ, G, κ, x, hG, hκ, hx, rfl⟩
      rw [hconn X _ h ⟨T, V, hT, hz⟩]
      exact .connected ⟨X, hb⟩ h T hT V _ hz
    · rw [hmul P Q X h]
      obtain ⟨hPb, hQb⟩ := hb.of_isGluing hE h
      obtain ⟨hPa, hQa⟩ := h.exists_mem_connectedComponent hE
        (p := fun c => ∃ V : C, Projective V ∧ c = blue V) fun x => hX x
          (disjoint_right.2 fun _ ⟨y, _⟩ => isEmptyElim y)
      exact .union ⟨P, hPb⟩ ⟨Q, hQb⟩ ⟨X, hb⟩ _ _ (hP hPb fun x _ => hPa x)
        (hQ hQb fun x _ => hQa x) h

end DGGPR

end
