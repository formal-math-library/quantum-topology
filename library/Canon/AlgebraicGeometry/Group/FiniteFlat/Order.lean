import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.CategoryTheory.Subobject.FactorThru

universe v v' u u'

open CategoryTheory Limits Opposite Polynomial

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

structure Subfunctor (F : C ⥤ D) where
  obj (X : C) : Subobject (F.obj X)
  map_factors {X Y : C} (φ : X ⟶ Y) : (obj Y).Factors ((obj X).arrow ≫ F.map φ)

namespace Subfunctor

variable {F : C ⥤ D} (Φ : F.Subfunctor)

noncomputable def toFunctor : C ⥤ D where
  obj X := (Φ.obj X : D)
  map φ := Subobject.factorThru _ _ (Φ.map_factors φ)
  map_id X := by
    rw [← cancel_mono (Φ.obj X).arrow]
    simp only [Subobject.factorThru_arrow, Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp φ ψ := by
    rw [← cancel_mono (Φ.obj _).arrow]
    simp only [Subobject.factorThru_arrow, Functor.map_comp, Category.assoc,
      Subobject.factorThru_arrow_assoc]

noncomputable def ι : Φ.toFunctor ⟶ F where
  app X := (Φ.obj X).arrow
  naturality _ _ φ := Subobject.factorThru_arrow _ _ (Φ.map_factors φ)

end Subfunctor

end CategoryTheory.Functor

namespace SymmetricAlgebra

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

noncomputable instance instHopfAlgebra : HopfAlgebra R (SymmetricAlgebra R M) :=
  HopfAlgebra.ofAlgHom (lift (-ι R M))
    (by
      ext x
      show Algebra.TensorProduct.lift (lift (-ι R M)) (AlgHom.id R _)
          (fun _ _ => Commute.all _ _) (Coalgebra.comul (ι R M x)) =
        algebraMap R _ (Coalgebra.counit (ι R M x))
      rw [comul_ι, counit_ι, map_add, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
      simp only [lift_ι_apply, LinearMap.neg_apply, AlgHom.coe_id, id_eq, mul_one, map_one, one_mul,
        neg_add_cancel, map_zero])
    (by
      ext x
      simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
        Bialgebra.comulAlgHom_apply, comul_ι, map_add, Algebra.TensorProduct.lift_tmul,
        AlgHom.coe_id, id_eq, map_one, mul_one, lift_ι_apply, LinearMap.neg_apply, mul_neg, one_mul,
        add_neg_cancel, counitAlgHom_eq, algebraMapInv_ι, map_zero])

end SymmetricAlgebra

namespace Polynomial

noncomputable def artinSchreier {R : Type u} [CommRing R] (p : ℕ) (a : R) : R[X] :=
  X ^ p - X - C a

end Polynomial

namespace AlgebraicGeometry

open Scheme

variable {S : Scheme.{u}}

noncomputable def GroupScheme.Ga (A : Type u) [CommRing A] : CommGrp (Over (Spec (.of A))) :=
  ⟨(Spec (.of (SymmetricAlgebra A A))).asOver (Spec (.of A))⟩

noncomputable def GroupScheme.constantGrpFunctor (S : Scheme.{u}) (G : Type u) [Group G] :
    (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (LocallyConstant T.unop.left G)
  map φ := GrpCat.ofHom
    (LocallyConstant.comapMonoidHom ⟨φ.unop.left, φ.unop.left.continuous⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def GroupScheme.constantGrpRepresentableBy (S : Scheme.{u}) (G : Type u) [Group G] :
    (constantGrpFunctor S G ⋙ forget _).RepresentableBy
      (Over.mk (Sigma.desc fun _ : G => 𝟙 S)) where
  homEquiv {T} :=
    { toFun g := (sigmaIndex S G).comap ⟨g.left, g.left.continuous⟩
      invFun (φ : LocallyConstant T.left G) := sigmaLift φ
      left_inv g := by
        apply Over.OverMorphism.ext
        let φ : LocallyConstant T.left G := (sigmaIndex S G).comap ⟨g.left, g.left.continuous⟩
        refine Cofan.IsColimit.hom_ext (isColimitFiberOpens φ) _ _ fun a => ?_
        have H : Set.range ((fiberOpens φ a).ι ≫ g.left) ⊆
            Set.range (Sigma.ι (fun _ : G => S) a) := by
          rintro _ ⟨y, rfl⟩
          have hy : ((sigmaMk _).symm (g.left ((fiberOpens φ a).ι y))).1 = a := y.2
          set z := (sigmaMk fun _ : G => S).symm (g.left ((fiberOpens φ a).ι y)) with hz
          have e : (⟨a, z.2⟩ : Σ _ : G, S) = z := Sigma.ext hy.symm HEq.rfl
          refine ⟨z.2, ?_⟩
          rw [← sigmaMk_mk, Scheme.Hom.comp_apply, e, hz, Homeomorph.apply_symm_apply]
        have hfac := IsOpenImmersion.lift_fac _ _ H
        have hl : IsOpenImmersion.lift _ _ H = (fiberOpens φ a).ι ≫ T.hom := by
          have := congrArg (· ≫ Sigma.desc fun _ : G => 𝟙 S) hfac
          simp only [Category.assoc, Sigma.ι_desc, Category.comp_id] at this
          rw [this]
          exact congrArg _ (Over.w g)
        simp only [sigmaLift, Over.homMk_left, cofan_mk_inj]
        rw [← hfac, hl, Category.assoc]
        exact Cofan.IsColimit.fac (isColimitFiberOpens φ) _ a
      right_inv φ := by
        change LocallyConstant T.left G at φ
        refine LocallyConstant.ext fun x => ?_
        have key : (Cofan.IsColimit.desc (isColimitFiberOpens φ)
            fun a => (fiberOpens φ a).ι ≫ T.hom ≫ Sigma.ι (fun _ : G => S) a) x =
            Sigma.ι (fun _ : G => S) (φ x) (T.hom x) :=
          congrArg (fun (f : (fiberOpens φ (φ x)).toScheme ⟶ ∐ fun _ : G => S) => f ⟨x, rfl⟩)
            (Cofan.IsColimit.fac (isColimitFiberOpens φ)
              (fun a => (fiberOpens φ a).ι ≫ T.hom ≫ Sigma.ι (fun _ : G => S) a) (φ x))
        change ((sigmaMk _).symm ((sigmaLift φ).left x)).1 = φ x
        simp only [sigmaLift, Over.homMk_left]
        rw [key, ← sigmaMk_mk, Homeomorph.symm_apply_apply] }
  homEquiv_comp _ _ := rfl

noncomputable def GroupScheme.constantGrp (S : Scheme.{u}) (G : Type u) [Group G] :
    Grp (Over S) :=
  letI := GrpObj.ofRepresentableBy _ (constantGrpFunctor S G) (constantGrpRepresentableBy S G)
  ⟨Over.mk (Sigma.desc fun _ : G => 𝟙 S)⟩

structure GroupScheme.HasOrder (G : Over S) [GrpObj G] (r : ℕ) : Prop where
  isFinite : IsFinite G.hom
  flat : Flat G.hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation G.hom
  finrank_eq (s : S) : Scheme.Hom.finrank G.hom s = r

noncomputable def GroupScheme.order (G : Over S) [GrpObj G] : ℕ :=
  sInf {r | GroupScheme.HasOrder G r}

noncomputable def artinSchreierCovering (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (α : k[X]) : Over (Spec (.of k[X])) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k[X] (AdjoinRoot (artinSchreier p α)))))

end AlgebraicGeometry
