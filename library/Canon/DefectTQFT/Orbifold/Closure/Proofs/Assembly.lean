/-
The closure theorem from dual graphs and closings of atoms.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Categorical
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Orbifold
import Canon.DefectTQFT.Orbifold.Closure.Proofs.SphereNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.PartnerComparison
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DisjointUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Exists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedOneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedPillow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedTurned
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateGluing

/-!
# The assembly of the closure theorem

The values of dual graphs form a state sum that respects gluings and disjoint unions, as the
elementary changes of triangulations have weighted balls.  So the closure theorem follows once
dual graphs have the figures of their systems, vectors of the state sum have partners with the same
closings, and the spaces of the model surfaces are no bigger than those of the state sum.

## Main definitions

* `FieldTheoryResults.Orbifold.HasFigures`: dual graphs have the figures of their systems.
* `FieldTheoryResults.Orbifold.HasPartners`: partners with the same closings.

## Main results

* `FieldTheoryResults.Orbifold.exists_values_of_inputs`: the state sum.
* `FieldTheoryResults.Orbifold.closure_of_inputs`: the conclusion of the closure theorem.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (monoidalCategory braidedCategory
  rightRigidCategory laxForget)

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **Dual graphs have the figures of their systems.** -/
def HasFigures (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ r) : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → ∃ (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ)
      (G₀ : CobordismGraph (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
        W.toBordismB), HasDualWeights t n ∧ G.figure = G₀.figure ∧
      (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
        (S' := halfDualSurface D S' τ') Z.map W.weight
        (Z.map (⟨W.toBordismB, G₀, W.weight⟩ : DecoratedCobordism (halfDualSurface D S τ)
          (halfDualSurface D S' τ')))

/-- **Partners with the same closings**: at triangulations of the model surfaces every vector
fixed by the cylinder has a partner in the theory, lists of them having the same numbers under
connected bordisms to the empty surface. -/
def HasPartners {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
    [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
    {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
    (hV : IsStateSum D Z V) (Z' : RTTheory k θ' r') : Prop :=
  ∃ (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (y : ∀ g, hV.imageSpace (atomSurface g) →
      Z'.obj (DecoratedSurface.ofExtended (atomSurface g))),
    ∀ l (W : BordismB.ExtendedBordismB
        (listSurface (fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1) l)
        BordismB.ExtendedSurface.empty), ConnectedSpace W.toBordismB.carrier →
      ∀ τ (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom
          ((V W (hV.listTriangulation
              (fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1)
              (fun a => σ a.1) l) τ).hom
            (hV.listValue (fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1)
              (fun a => σ a.1)
              (fun a => (hV.triangulationIncl (atomSurface a.1) (σ a.1)).hom a.2) l)) =
        Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom
          (listVector (fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1)
            Z' (fun a => y a.1 a.2) l))

end FieldTheoryResults.Orbifold

namespace FieldTheoryResults.Orbifold

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

/-- **The values of dual graphs form a state sum that respects gluings and unions.** -/
theorem exists_values_of_inputs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (hfig : HasFigures D Z) :
    ∃ V : StateValues D Z, IsStateSum D Z V ∧
      (∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
        (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
        ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ') ∧
      ∀ {S T S' T' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S T)
        (W' : BordismB.ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
        (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
        (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
        (σ'' : OrderedTriangulation (T.sum T').surface),
        (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
        (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
        ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
          (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
          (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
            (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'' := by
  obtain ⟨Θ, hΘ⟩ := exists_readsSystem D Z hfig
  have hfree : IsWeightFree D Z := isWeightFree hθ hr Z D
  obtain ⟨V, hV⟩ := exists_values (fun _ _ _ t _ => Dual.exists_isDualGraph D t)
    (dualGraph_independent hΘ hfree fun W τ τ' t t' =>
    stateSet_reversed_eq (hθ := hθ) hr hfree (hasWeightedPillow D hθ.1.2)
      (hasWeightedBall_zeroOne D hθ.1.2) (hasWeightedBall_oneFour D hθ.1.2)
      (hasWeightedBall_threeFour D hθ.1.2) W τ τ' t t')
  have hn : IgnoresExponents D Z := ignoresExponents_of_isWeightFree hfree
  obtain ⟨hl, hr'⟩ := value_absorbs_cylinders (fun _ _ _ t _ => Dual.exists_isDualGraph D t)
    hΘ hn V hV
  exact ⟨V, isStateSum_of_eq_value (fun _ _ _ t _ => Dual.exists_isDualGraph D t)
      (FurtherNotions.DualGraph.reducesFoams hθ hr Z) V hV hl hr',
    fun _ _ _ _ _ hg τ σ τ' => value_comp
      (fun _ _ _ t _ => Dual.exists_isDualGraph D t) hΘ hn V hV hg τ σ τ',
    fun W W' τ σ τ' σ' τ'' σ'' hτ hσ h h' =>
      value_sum V (fun _ _ _ t _ => Dual.exists_isDualGraph D t) hV
        ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
        ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩ W.weight W'.weight
        τ σ τ' σ' τ'' σ'' hτ hσ h h'⟩

/-- **The conclusion of the closure theorem** from its inputs. -/
theorem closure_of_inputs [IsIdempotentComplete C] (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple)
    (hfig : ∀ Z : RTTheory k θ r, HasFigures D Z)
    (hpartners : ∀ (Z : RTTheory k θ r) (V : StateValues D Z) (hV : IsStateSum D Z V),
      (∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
        (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
        ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ') →
      ∀ Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r), HasPartners hV Z' ∧
        (IsPlainTheory hV.imageSpace (fun {_ _} W => hV.imageMap W) hV.imageTensor hV.imageUnit →
          (∀ X, hV.imageUnit.hom ≫ hV.imageMap X ≫ hV.imageUnit.inv =
            Z'.unit.hom ≫ Z'.map (plainBordism X) ≫ Z'.unit.inv) →
          ∀ g, Module.finrank k (Z'.obj (DecoratedSurface.ofExtended (atomSurface g))) ≤
            Module.finrank k (hV.imageSpace (atomSurface g)))) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (SpecialOrbifoldDatum.CrossingObject.forget D).LaxMonoidal),
      D.IsCanonicalStructure θ' L ∧ TensorCat.IsModular k θ' ∧
      D.sqrtDim r ≠ 0 ∧ D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' ∧
      Nonempty (RTTheory k θ r) ∧ Nonempty (RTTheory k θ' (D.sqrtDim r)) ∧
      ∀ (Z : RTTheory k θ r) (Z' : RTTheory k θ' (D.sqrtDim r)),
        Nonempty (OrbifoldRTTheory D Z) ∧ ∀ O : OrbifoldRTTheory D Z,
          (∀ S, Module.Finite k (O.obj S)) ∧ O.IsMonoidallyIsomorphic Z' := by
  have := hC.1.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exists_structure hC hr hD
  refine ⟨monoidalCategory, braidedCategory, rightRigidCategory, orbifoldTwist D, laxForget,
    h1, h2, h3, h4, h5, h6, fun Z Z' => ⟨?_, fun O => ⟨fun S => finite_obj_orbifold hr O S, ?_⟩⟩⟩
  · exact nonempty_orbifoldRTTheory_of_weightedBalls hC hr D Z
      (fun _ _ _ t _ => Dual.exists_isDualGraph D t) (hfig Z)
      (hasWeightedPillow D hC.1.2) (hasWeightedBall_zeroOne D hC.1.2)
      (hasWeightedBall_oneFour D hC.1.2) (hasWeightedBall_threeFour D hC.1.2)
  · obtain ⟨V, hV, hcomp, hunion⟩ :=
      exists_values_of_inputs hC hr Z (hfig Z)
    obtain ⟨⟨σ, y, hclose⟩, hdim⟩ := hpartners Z V hV hcomp Z'
    exact hV.isMonoidallyIsomorphic_of_partners hcomp hunion
      ⟨⟨BordismB.sphere 2, 0⟩,
        FurtherProofs.Orbifold.connectedSpace_plain_sphere (C := D.CrossingObject),
        fun h0 => FurtherProofs.Orbifold.map_plain_sphere_ne_zero h2 h4 Z'
          (ModuleCat.hom_ext (LinearMap.ext_ring h0))⟩ σ y hclose
      (hdim (hV.isPlainTheory_image hcomp hunion)) O

end FieldTheoryResults.Orbifold

end
