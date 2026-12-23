/-
Comparison through closings of vectors of connected surfaces.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.PlainRestriction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.ConnectedSpanning
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Separation

/-!
# The assembly of the comparison

The separation of points and the spanning of all surfaces follow from the closings of a family of
vectors that spans the spaces of connected surfaces.  So a state sum that respects gluings and
unions gives a theory as soon as its family has the same closings and its spaces are no bigger.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_connected`: the comparison.
-/

open scoped Manifold TensorProduct
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u' w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} {C' : Type u'} [Category.{v} C']
  [MonoidalCategory C'] [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C']
  [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} {Z' : RTTheory k θ' r'}

/-- **The comparison from connected surfaces.**  Let a family, closed under unions and reaching
the unit, have vectors in both theories with the same closings, those of the theory of `C'`
spanning the spaces of connected surfaces.  A state sum that respects gluings and unions and whose
spaces are no bigger then gives that theory: every orbifold is monoidally isomorphic to it. -/
theorem IsStateSum.isMonoidallyIsomorphic_of_connected (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (hunion : ∀ {S T S' T' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S T)
      (W' : BordismB.ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
      (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
      (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
      (σ'' : OrderedTriangulation (T.sum T').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
        (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'')
    {I : Type w} (A : I → BordismB.ExtendedSurface) (σ : ∀ i, OrderedTriangulation (A i).surface)
    (v : ∀ i, Z'.obj (DecoratedSurface.ofExtended (A i)))
    (w : ∀ i, Z.obj (D.dualSurface (A i) (σ i)))
    (hfix : ∀ i, (V (trivialCylinder (A i)) (σ i) (σ i)).hom (w i) = w i)
    (hadd : ∀ i i', ∃ (i'' : I) (P : BordismB.ExtendedBordismB (A i'') ((A i).sum (A i'))),
      (Z'.map (plainBordism P)).hom (v i'') = ((Z'.μ _ _).hom ≫
        eqToHom (congrArg Z'.obj (ofExtended_sum (A i) (A i')))).hom (v i ⊗ₜ[k] v i') ∧
      ∀ τ'', (∃ a b, OrderedTriangulation.IsSum (X := (A i).surface) (Y := (A i').surface)
          τ'' (σ i) (σ i') a b) →
        ∀ h : (D.dualSurface (A i) (σ i)).sum (D.dualSurface (A i') (σ i')) =
            D.dualSurface ((A i).sum (A i')) τ'',
          (V P (σ i'') τ'').hom (w i'') =
            ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)).hom (w i ⊗ₜ[k] w i'))
    (hempty : ∃ (i : I) (P : BordismB.ExtendedBordismB (A i) BordismB.ExtendedSurface.empty),
      (Z'.map (plainBordism P)).hom (v i) = Z'.unit.hom.hom (1 : k) ∧
      ∀ τ (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
        (V P (σ i) τ).hom (w i) = (Z.unit.hom ≫ eqToHom (congrArg Z.obj h)).hom (1 : k))
    (hclose : ∀ i (W : BordismB.ExtendedBordismB (A i) BordismB.ExtendedSurface.empty) τ
      (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom ((V W (σ i) τ).hom (w i)) =
        Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom (v i)))
    (hconn : ∀ S : BordismB.ExtendedSurface, ConnectedSpace S.surface.carrier →
      Submodule.span k (Set.range fun q : Σ i, BordismB.ExtendedBordismB (A i) S =>
        (Z'.map (plainBordism q.2)).hom (v q.1)) = ⊤)
    (hrangeFin : ∀ S τ, Module.Finite k (LinearMap.range (V (trivialCylinder S) τ τ).hom))
    (hdim : ∀ S τ, Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) ≤
      Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)))
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  have H := isPlainTheory_plainBordism Z'
  have hspan := H.span_eq_top_of_connected A v
    (fun i i' => by obtain ⟨i'', P, hv, -⟩ := hadd i i'; exact ⟨i'', P, hv⟩)
    (by obtain ⟨i, P, hv, -⟩ := hempty; exact ⟨i, P, hv⟩) hconn
  refine hV.isMonoidallyIsomorphic_of_closings hcomp hunion A σ v w hfix hadd hempty hclose hspan
    (fun S a ha => H.eq_zero_of_span A v hspan a fun i W => ha i W)
    (fun S => ?_) hrangeFin hdim O
  obtain ⟨m, hm⟩ := exists_rank_eq_number k S
  exact (hm H).1

end FieldTheoryResults.Orbifold

end
