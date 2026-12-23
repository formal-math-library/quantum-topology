/-
The comparison from partners of the vectors of the state sum.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.DimensionBound
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Lists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Partners
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.ImageSpace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.HandlebodyAtoms

/-!
# The comparison from partners

Let every vector of the state sum at the model surfaces have a partner in the theory, so that
lists of vectors and of their partners have the same closings under connected bordisms.  If the
theory is no bigger there, every orbifold is monoidally isomorphic to it.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.listValue_eq_incl`: lists in the state sum and in its images.
* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_partners`: the comparison.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u' w

namespace FieldTheoryResults.Orbifold.IsStateSum

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
  {Z' : RTTheory k θ' r'}

/-- The product of a list of vectors of the images is that of their inclusions. -/
theorem listValue_eq_incl {I : Type w} (A : I → BordismB.ExtendedSurface)
    (σ : ∀ a, OrderedTriangulation (A a).surface)
    (p : ∀ a, hV.imageSpace (A a) × Z'.obj (DecoratedSurface.ofExtended (A a))) :
    ∀ l, hV.listValue A σ (fun a => (hV.triangulationIncl (A a) (σ a)).hom (p a).1) l =
      (hV.triangulationIncl (listSurface A l) (hV.listTriangulation A σ l)).hom
        (pairList hV.imageTensor hV.imageUnit
          (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
          A p l).1
  | .of none =>
    (congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) (hV.imageUnit_incl (hV.base _)
      (hV.dualSurface_empty _))).symm
  | .of (some _) => rfl
  | .mul l l' => by
    have h := congrArg (fun f => ModuleCat.Hom.hom f
      ((pairList hV.imageTensor hV.imageUnit
          (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
          A p l).1 ⊗ₜ[k]
        (pairList hV.imageTensor hV.imageUnit
          (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
          A p l').1))
      (hV.imageTensor_incl (listSurface A l) (listSurface A l')
        (hV.listTriangulation A σ l) (hV.listTriangulation A σ l'))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
    rw [listValue, listValue_eq_incl A σ p l, listValue_eq_incl A σ p l']
    exact h.symm

/-- The product of a list of vectors of the theory. -/
theorem listVector_eq_pairList {I : Type w} (A : I → BordismB.ExtendedSurface)
    (p : ∀ a, hV.imageSpace (A a) × Z'.obj (DecoratedSurface.ofExtended (A a))) :
    ∀ l, listVector A Z' (fun a => (p a).2) l =
      (pairList hV.imageTensor hV.imageUnit
          (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
          A p l).2
  | .of none => rfl
  | .of (some _) => rfl
  | .mul l l' => by
    rw [listVector, listVector_eq_pairList A p l, listVector_eq_pairList A p l']
    rfl

/-- **The comparison from partners.**  When every vector of the state sum at a model surface has
a partner in the theory, lists of them having the same closings under connected bordisms, a
state sum that respects gluings and unions gives that theory, provided that the theory is no bigger
at the model surfaces once its numbers of closed bordisms are those of the state sum. -/
theorem isMonoidallyIsomorphic_of_partners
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
    (hne : ∃ N : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty
        BordismB.ExtendedSurface.empty, ConnectedSpace N.toBordismB.carrier ∧
      Z'.unit.inv.hom ((Z'.map (plainBordism N)).hom (Z'.unit.hom.hom (1 : k))) ≠ (0 : k))
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (y : ∀ g, hV.imageSpace (atomSurface g) → Z'.obj (DecoratedSurface.ofExtended (atomSurface g)))
    (hclose : ∀ l (W : BordismB.ExtendedBordismB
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
            Z' (fun a => y a.1 a.2) l)))
    (hdim : (∀ X, hV.imageUnit.hom ≫ hV.imageMap X ≫ hV.imageUnit.inv =
        Z'.unit.hom ≫ Z'.map (plainBordism X) ≫ Z'.unit.inv) →
      ∀ g, Module.finrank k (Z'.obj (DecoratedSurface.ofExtended (atomSurface g))) ≤
        Module.finrank k (hV.imageSpace (atomSurface g)))
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  let A := fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1
  let p : ∀ a, hV.imageSpace (A a) × Z'.obj (DecoratedSurface.ofExtended (A a)) :=
    fun a => (a.2, y a.1 a.2)
  have H := hV.isPlainTheory_image hcomp hunion
  have H' := isPlainTheory_plainBordism Z'
  -- the number of a list in the images is the number in the state sum
  have hnum : ∀ l (W : BordismB.ExtendedBordismB (listSurface A l)
        BordismB.ExtendedSurface.empty) τ
      (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom
          ((V W (hV.listTriangulation A (fun a => σ a.1) l) τ).hom
            (hV.listValue A (fun a => σ a.1)
              (fun a => (hV.triangulationIncl (A a) (σ a.1)).hom (p a).1) l)) =
        hV.imageUnit.inv.hom ((hV.imageMap W).hom
          (pairList hV.imageTensor hV.imageUnit
            (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
            A p l).1) := fun l W τ h => by
    have hu : hV.triangulationIncl BordismB.ExtendedSurface.empty τ ≫
        eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv = hV.imageUnit.inv := by
      rw [← cancel_epi hV.imageUnit.hom, ← Category.assoc,
        hV.imageUnit_incl τ (hV.dualSurface_empty τ), Iso.hom_inv_id, Category.assoc,
        eqToHom_trans_assoc]
      simp
    rw [hV.listValue_eq_incl A (fun a => σ a.1) p l, ← hu,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      reassoc_of% (hV.imageMap_incl W (hV.listTriangulation A (fun a => σ a.1) l) τ)]
  have hall := fun l W => closing_eq_of_connected H H' A
    (fun a => inferInstanceAs (ConnectedSpace (BordismB.ClosedOrientedManifold.carrier
      (SkeinStructure.GraphBasis.Model.surface a.1)))) p
    (fun l W hW => (hnum l W (hV.base _) (hV.dualSurface_empty _)).symm.trans
      ((hclose l W hW (hV.base _) (hV.dualSurface_empty _)).trans
        (congrArg (fun x => Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom x))
          (hV.listVector_eq_pairList A p l))))
    hne l W
  have hM : ∀ S : BordismB.ExtendedSurface, ConnectedSpace S.surface.carrier → ∃ g,
      ∃ e : (atomSurface g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
        (atomSurface g).surface.orientation.Preserves S.surface.orientation e := fun S _ => by
    obtain ⟨g, e, he⟩ := SkeinStructure.GraphBasis.Model.exists_diffeomorph S.surface
    exact ⟨g, e.symm, Manifold.Orientation.Preserves.diffeomorph_symm he⟩
  refine hV.isMonoidallyIsomorphic_of_atoms (A := A) (σ := fun a => σ a.1)
    (w := fun a => (hV.triangulationIncl (A a) (σ a.1)).hom (p a).1) (v := fun a => (p a).2)
    (hcomp := hcomp) (hunion := hunion) (hfix := fun a => ?_) (hclose := fun l W τ h => ?_)
    (hconn := fun S hS => ?_) (hrangeFin := fun S τ => ?_) (hdim := fun S τ => ?_) (O := O)
  · exact congrArg (fun f => ModuleCat.Hom.hom f (p a).1)
      (hV.triangulationIncl_cylinder (A a) (σ a.1) (σ a.1))
  · exact (hnum l W τ h).trans ((hall l W).trans
      (congrArg (fun x => Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom x))
        (hV.listVector_eq_pairList A p l)).symm)
  · exact span_partners_eq_top H H' atomSurface hM y hall
      (hdim fun X => ModuleCat.hom_ext (LinearMap.ext_ring (hall (.of none) X))) S hS
  · obtain ⟨m, hm⟩ := exists_rank_eq_number k S
    have := (hm H).1
    exact Module.Finite.equiv (hV.rangeEquiv S τ)
  · exact (hV.finrank_range_cylinder S τ).trans_le
      (finrank_le_of_closings H H' atomSurface hM y hall S)

end FieldTheoryResults.Orbifold.IsStateSum

end
