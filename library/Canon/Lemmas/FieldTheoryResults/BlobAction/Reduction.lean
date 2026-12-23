/-
From retractions of translation models to the action of chains on homeomorphisms.
-/
import Canon.ChainFactorization.AInfinityDGModule
import Canon.ChainFactorization.ChainAlgebra
import Canon.Lemmas.FieldTheoryResults.BlobAction.BlobRepresentation
import Canon.Lemmas.FieldTheoryResults.BlobAction.Descent
import Canon.Lemmas.FieldTheoryResults.BlobAction.Transfer
import Canon.Lemmas.FieldTheoryResults.BlobAction.TranslationMap

/-!
# The action of chains on homeomorphisms, from retractions

If each blob complex is a deformation retract of its translation model, then chains on
homeomorphisms act on blob complexes with the action of homeomorphisms in degree zero,
compatibly with gluing and associatively up to coherent homotopy.

## Main results

* `FieldTheoryResults.BlobAction.exists_homeoChainsAction_of_retractions`: the action from retractions.
* `FieldTheoryResults.BlobAction.exists_retraction_of_isotopyInvariant`: retractions from isotopy
  invariance, acyclicity of normal chains and projectivity.
-/

open CategoryTheory MonoidalCategory DirectSum ChainFactorization BlobComplex
  BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations Simplicial
open scoped TensorProduct MonObj

universe u w

noncomputable section

namespace FieldTheoryResults.BlobAction

namespace Translation

variable {R : Type u} [CommRing R] {G : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]

/-- A point times the point at `1` is the point. -/
theorem pairing_simplexChain_oneChain (s : Simplex G 0) :
    pairing (shuffleProduct R G) (rfl : 0 + 0 = 0 + 0) (TopCat.simplexChain R s) (oneChain R G) =
      TopCat.simplexChain R s := by
  refine (shuffleProduct_apply R (rfl : 0 + 0 = 0 + 0) s (oneSimplex G 0)).trans ?_
  rw [show (Finset.range (0 + 0)).powersetCard 0 = {∅} from Finset.powersetCard_zero _,
    Finset.sum_singleton,
    show EilenbergZilber.EZ.sgn 0 ∅ = 1 by simp [EilenbergZilber.EZ.sgn], one_smul, productTerm]
  refine congrArg _ (simplex_ext fun z => ?_)
  have e : ∀ t : Simplex G 0, ∀ z z', TopCat.toSSetObjEquiv _ _ t z =
      TopCat.toSSetObjEquiv _ _ t z' := fun t z z' =>
    congrArg _ (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) z z')
  rw [simplexMul_value, TopCat.toSSetObjEquiv_naturality_apply,
    TopCat.toSSetObjEquiv_naturality_apply, e s _ z]
  exact mul_one _

variable {B : ChainComplex (ModuleCat.{u} R) ℕ} (ρ : G →* End B)

/-- A point acts on the image of `B` as the element does on `B`. -/
theorem act_point_incl {n : ℕ} (g : G) (b : B.X n) :
    actMap B ρ (zero_add n) (TopCat.simplexChain R (constSimplex 0 g)) ((incl B ρ).f n b) =
      (incl B ρ).f n ((ρ g).f n b) := by
  rw [incl_apply, incl_apply,
    actMap_clsChain B ρ (zero_add n) (zero_add n) rfl (show 0 + 0 + n = n by omega),
    pairing_simplexChain_oneChain, oneChain, clsChain_simplexChain, clsChain_simplexChain,
    show constSimplex 0 g = translate (oneSimplex G 0) g from
      simplex_ext fun _ => (one_mul g).symm,
    cls_translate]

end Translation

open Translation

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The translation model of the action on one blob complex. -/
abbrev blobModel (X : Manifold (n + 1)) (c : S.Field X.boundary) :
    ChainComplex (ModuleCat.{w} K) ℕ :=
  Translation.model (U.gluedBlobComplex X c) (blobRepresentation U X c)

/-- The inclusion of a blob complex into its translation model. -/
abbrev blobIncl (X : Manifold (n + 1)) (c : S.Field X.boundary) :
    U.gluedBlobComplex X c ⟶ blobModel U X c :=
  Translation.incl (U.gluedBlobComplex X c) (blobRepresentation U X c)

/-- If every blob complex is a deformation retract of its translation model, the chains on
homeomorphisms fixing the boundary act on blob complexes. -/
theorem exists_homeoChainsAction_of_retractions
    (H : ∀ (X : Manifold (n + 1)) (c : S.Field X.boundary), ∃ r : blobModel U X c ⟶
      U.gluedBlobComplex X c, blobIncl U X c ≫ r = 𝟙 _ ∧
        Nonempty (Homotopy (r ≫ blobIncl U X c) (𝟙 _))) :
    (∀ (X : Manifold (n + 1)) (c : S.Field X.boundary) (f g : homeoRelBoundary X),
        IsIso (U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)) ∧
          U.blobMap (f * g).1 c c (S.map_boundaryMap_eq_self _ (f * g).2 c) =
            U.blobMap g.1 c c (S.map_boundaryMap_eq_self _ g.2 c) ≫
              U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)) ∧
    ∃ e : ∀ (X : Manifold (n + 1)) (c : S.Field X.boundary),
        (chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X ⊗ U.gluedBlobComplex X c ⟶
          U.gluedBlobComplex X c,
      (∀ (X : Manifold (n + 1)) (c : S.Field X.boundary) (f : homeoRelBoundary X) (m : ℕ)
          (b : (U.gluedBlobComplex X c).X m),
        (e X c).f m ((HomologicalComplex.ιTensorObj
            (chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X
            (U.gluedBlobComplex X c) 0 m m (zero_add m)).hom
          (((TopCat.toSSet.obj (TopCat.of (ULift.{w} (homeoRelBoundary X)))).ιChainComplex
              (R := ModuleCat.of K K)
              ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{w} (homeoRelBoundary X))) _).symm
                (ContinuousMap.const _ ⟨f⟩))).hom (1 : K) ⊗ₜ[K] b)) =
          (U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)).f m b) ∧
      (∀ (X W : Manifold (n + 1)) (g : Gluing X W) (c' : S.Field X.boundary)
          (c : S.Field W.boundary) (hg : S.GluesTo g c' c),
        Nonempty (Homotopy
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{w} K)).obj
              (ModuleCat.of K K)).map
              (TopCat.ofHom
                ⟨fun f : ULift.{w} (homeoRelBoundary X) =>
                    ULift.up.{w} (homeoRelBoundary.glue g f.down),
                  continuous_uliftUp.comp
                    ((homeoRelBoundary.continuous_glue g).comp continuous_uliftDown)⟩) ⊗ₘ
            U.blobGlue g c' c hg) ≫ e W c)
          (e X c' ≫ U.blobGlue g c' c hg))) ∧
      (∀ (X : Manifold (n + 1)) (c : S.Field X.boundary),
        Nonempty (Homotopy
          (μ[(chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X] ▷ U.gluedBlobComplex X c ≫
            e X c)
          ((α_ _ _ _).hom ≫
            (chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X ◁ e X c ≫ e X c))) ∧
      ∀ (X : Manifold (n + 1)) (c : S.Field X.boundary),
        ∃ m : AInfinityModule (chainAlgebra K (ULift.{w} (homeoRelBoundary X)))
          (U.gluedBlobComplex X c),
          ∀ (p q : ℕ) (a : (chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X.X p)
            (b : (U.gluedBlobComplex X c).X q),
            m.op 1
                ![lof K ℕ (fun i => (chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X.X i) p a]
                (lof K ℕ (fun i => (U.gluedBlobComplex X c).X i) q b) =
              lof K ℕ (fun i => (U.gluedBlobComplex X c).X i) (p + q)
                ((e X c).f (p + q)
                  ((HomologicalComplex.ιTensorObj (chainAlgebra K (ULift.{w} (homeoRelBoundary
                    X))).X
                    (U.gluedBlobComplex X c) p q (p + q) rfl).hom (a ⊗ₜ[K] b))) := by
  choose r hr hh using H
  have hact : ∀ (X : Manifold (n + 1)) (c : S.Field X.boundary),
      μ[(chainAlgebra K (ULift.{w} (homeoRelBoundary X))).X] ▷ blobModel U X c ≫
          Translation.act (U.gluedBlobComplex X c) (blobRepresentation U X c) =
        (α_ _ _ _).hom ≫ _ ◁ Translation.act (U.gluedBlobComplex X c) (blobRepresentation U X c) ≫
          Translation.act (U.gluedBlobComplex X c) (blobRepresentation U X c) :=
    fun X c => Translation.act_assoc _ _
  refine ⟨fun X c f g => ⟨isIso_blobMap U X c f, blobMap_mul U X c f g⟩,
    fun X c => transferredAction (A := chainAlgebra K (ULift.{w} (homeoRelBoundary X)))
      (Translation.act (U.gluedBlobComplex X c) (blobRepresentation U X c))
      (blobIncl U X c) (r X c), fun X c f m b => ?_, fun X W g c' c hg => ?_,
    fun X c => ⟨associatorHomotopy _ (hact X c) (hh X c).some⟩,
    fun X c => exists_aInfinityModule_of_retraction _ (hact X c) (hh X c).some⟩
  · -- a point acts by its homeomorphism
    refine (pairing_transferredAction (A := chainAlgebra K (ULift.{w} (homeoRelBoundary X)))
      (Translation.act (U.gluedBlobComplex X c) (blobRepresentation U X c)) (blobIncl U X c)
      (r X c) (zero_add m) (TopCat.simplexChain K (constSimplex 0 (ULift.up f))) b).trans ?_
    refine (congrArg ((r X c).f m).hom ((pairing_act _ _ (zero_add m) _ _).trans
      (act_point_incl (blobRepresentation U X c) (ULift.up f) b))).trans ?_
    exact congr(ModuleCat.Hom.hom ($(hr X c).f m) ((blobRepresentation U X c (ULift.up f)).f m b))
  · -- compatibility with gluing
    set gl := U.blobGlue g c' c hg
    set a := Translation.mapChains (R := K) (glueMonoidHom.{w} g) (continuous_glueMonoidHom g)
    set F := Translation.modelMap (glueMonoidHom.{w} g) (continuous_glueMonoidHom g)
      (blobRepresentation U X c') (blobRepresentation U W c) gl (blobRepresentation_glue U g hg)
      with hF
    have hi : blobIncl U X c' ≫ F = gl ≫ blobIncl U W c := Translation.incl_modelMap _ _ _ _ _ _
    have ha : (a ⊗ₘ F) ≫ Translation.act _ _ = Translation.act _ _ ≫ F :=
      Translation.act_modelMap _ _ _ _ _ _
    set pre := Translation.chains K (ULift.{w} (homeoRelBoundary X)) ◁ blobIncl U X c' ≫
      Translation.act (U.gluedBlobComplex X c') (blobRepresentation U X c')
    have h1 : (a ⊗ₘ gl) ≫ (Translation.chains K (ULift.{w} (homeoRelBoundary W)) ◁ blobIncl U W c ≫
        Translation.act _ _ ≫ r W c) = pre ≫ F ≫ r W c := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← hi]
      rw [show a ⊗ₘ (blobIncl U X c' ≫ F) = (𝟙 _ ⊗ₘ blobIncl U X c') ≫ (a ⊗ₘ F) by
        rw [tensorHom_comp_tensorHom, Category.id_comp]]
      simp only [pre, id_tensorHom, Category.assoc, reassoc_of% ha]
    have h2 : pre ≫ (r X c' ≫ blobIncl U X c') ≫ F ≫ r W c = (pre ≫ r X c') ≫ gl := by
      simp only [Category.assoc, reassoc_of% hi, hr W c, Category.comp_id]
    refine ⟨(Homotopy.ofEq ?_).trans
      ((((hh X c').some.symm.compRight (F ≫ r W c)).compLeft pre).trans (Homotopy.ofEq ?_))⟩
    · exact h1.trans (by rw [Category.id_comp])
    · refine h2.trans ?_
      simp only [pre, transferredAction, Category.assoc]
      rfl

/-- A blob complex is a deformation retract of its translation model if isotopic homeomorphisms
agree on its homology, normal chains are acyclic and its modules are projective. -/
theorem exists_retraction_of_isotopyInvariant (X : Manifold (n + 1)) (c : S.Field X.boundary)
    [∀ m, Module.Projective K ((U.gluedBlobComplex X c).X m)]
    (hiso : Translation.IsIsotopyInvariant (U.gluedBlobComplex X c) (blobRepresentation U X c))
    (hac : Translation.IsAcyclicNormalChains (ULift.{w} (homeoRelBoundary X))) :
    ∃ r : blobModel U X c ⟶ U.gluedBlobComplex X c, blobIncl U X c ≫ r = 𝟙 _ ∧
      Nonempty (Homotopy (r ≫ blobIncl U X c) (𝟙 _)) :=
  Translation.exists_retraction _ _ hiso hac

end FieldTheoryResults.BlobAction

end
