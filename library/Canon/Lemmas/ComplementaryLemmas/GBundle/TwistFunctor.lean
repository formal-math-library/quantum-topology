import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle
import Canon.AlgebraicGeometry.Group.FiniteRepresentation
import Canon.Lemmas.ComplementaryLemmas.GBundle.GaloisTwist

/-!
# Tensor functors with twisted underlying bundles

A Galois cover `S` of `R` with finite group `Γ` and a homomorphism `c : Γ → G(F)` twist the functor
`V ↦ R ⊗ V`: a representation `V` of `G` goes to the invariants of `S ⊗ V` under `Γ`, which acts on
`V` through `c`. This is an exact symmetric monoidal functor from the finite-dimensional
representations of `G` to `φ`-modules.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas.GaloisTwist

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {Γ : Type*} [Group Γ]
  (c : Γ →* G.obj (CommAlgCat.of F F))

/-- The representation of `Γ` on a representation `V` of `G` through `c : Γ → G(F)`. -/
def pullRep (V : Rep G) : Representation F Γ V :=
  ((TensorProduct.lid F V).conjRingEquiv.toMonoidHom.comp (V.act (CommAlgCat.of F F))).comp c

theorem pullRep_apply (V : Rep G) (γ : Γ) (v : V) :
    pullRep c V γ v = TensorProduct.lid F V (V.act (CommAlgCat.of F F) (c γ) ((1 : F) ⊗ₜ v)) := rfl

/-- A morphism of representations of `G` is one of representations of `Γ`. -/
theorem pullRep_map {V W : Rep G} (f : V ⟶ W) (γ : Γ) (v : V) :
    Rep.Hom.toLinearMap f (pullRep c V γ v) = pullRep c W γ (Rep.Hom.toLinearMap f v) := by
  have hl : ∀ x : F ⊗[F] V, Rep.Hom.toLinearMap f (TensorProduct.lid F V x) =
      TensorProduct.lid F W ((Rep.Hom.toLinearMap f).baseChange F x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => simp only [lid_tmul, map_smul, LinearMap.baseChange_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (hl _).trans (congrArg (TensorProduct.lid F W)
    (LinearMap.congr_fun (f.2 (CommAlgCat.of F F) (c γ)) ((1 : F) ⊗ₜ v)).symm)

theorem lid_baseMul {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (x : F ⊗[F] V) (y : F ⊗[F] W) : TensorProduct.lid F (V ⊗[F] W) (baseMul x y) =
      TensorProduct.lid F V x ⊗ₜ TensorProduct.lid F W y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul b w => simp only [baseMul_tmul, lid_tmul, smul_tmul_smul]

/-- On a tensor product `Γ` acts through both factors. -/
theorem pullRep_tensor (V W : Rep G) (γ : Γ) (v : V) (w : W) :
    pullRep c (V ⊗ W) γ (v ⊗ₜ w) = pullRep c V γ v ⊗ₜ pullRep c W γ w := by
  have h : (1 : F) ⊗ₜ[F] (v ⊗ₜ[F] w) = baseMul ((1 : F) ⊗ₜ[F] v) ((1 : F) ⊗ₜ[F] w) := by
    rw [baseMul_tmul, one_mul]
  exact (congrArg (fun t => TensorProduct.lid F (V ⊗[F] W)
    ((V ⊗ W).act (CommAlgCat.of F F) (c γ) t)) h).trans
      ((congrArg (TensorProduct.lid F (V ⊗[F] W)) (Rep.tensorObj_act V W _ _ _ _)).trans
        (lid_baseMul _ _))

/-- `Γ` acts trivially on the unit. -/
theorem pullRep_unit (γ : Γ) : pullRep c (𝟙_ (Rep G)) γ = 1 :=
  LinearMap.ext fun v => (TensorProduct.lid_tmul v (1 : F)).trans (one_smul F v)

variable [Fintype Γ] [NeZero (Fintype.card Γ : F)] {R S : Type u} [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S] [MulSemiringAction Γ S]
  [SMulCommClass Γ R S] (hS : IsGaloisCover Γ R S) (σR : R ≃ₐ[F] R) (σS : S ≃ₐ[F] S)
  (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s)
  (hR : ∀ r, σS (algebraMap R S r) = algebraMap R S (σR r))

/-- The `φ`-module of a finite-dimensional representation. -/
def twistObj (V : FinRep G) : PhiBundle σR :=
  have : FiniteDimensional F V.obj := V.property.1
  .of (twist R S (pullRep c V.obj))
    { finite := (hS.finite_projective_twist _).1
      projective := (hS.finite_projective_twist _).2
      frob := twistFrob R σS hσ (pullRep c V.obj)
      frob_smul := twistFrob_smul (σR := σR.toRingEquiv) σS hσ hR (pullRep c V.obj) }

/-- The functor `V ↦ (S ⊗ V)^Γ` from finite-dimensional representations to `φ`-modules. -/
def twistFunctor : FinRep G ⥤ PhiBundle σR where
  obj := twistObj c hS σR σS hσ hR
  map f := ⟨twistMap R S (Rep.Hom.toLinearMap f.hom) (pullRep_map c f.hom), fun x =>
    Subtype.ext (frob_lTensor σS (Rep.Hom.toLinearMap f.hom) x.1).symm⟩
  map_id _ := PhiBundle.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_id S _) x.1)
  map_comp f g := PhiBundle.hom_ext <| LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (LinearMap.lTensor_comp S (Rep.Hom.toLinearMap g.hom)
      (Rep.Hom.toLinearMap f.hom)) x.1)

/-- The isomorphism of `R` with the value at the unit. -/
def twistFunctorUnit :
    𝟙_ (PhiBundle σR) ≅ (twistFunctor c hS σR σS hσ hR).obj (𝟙_ (FinRep G)) :=
  PhiBundle.isoOfLinearEquiv (twistUnit hS (pullRep_unit c)) fun r =>
    Subtype.ext (congrArg (· ⊗ₜ[F] (1 : F)) (hR r).symm)

/-- The isomorphism of the tensor product of two values with the value at the tensor product. -/
def twistFunctorTensor (V W : FinRep G) :
    (twistFunctor c hS σR σS hσ hR).obj V ⊗ (twistFunctor c hS σR σS hσ hR).obj W ≅
      (twistFunctor c hS σR σS hσ hR).obj (V ⊗ W) :=
  PhiBundle.isoOfLinearEquiv (twistTensor hS (pullRep_tensor c V.obj W.obj))
    (PhiBundle.mem_homs_tensor fun x y => Subtype.ext (frob_prod σS x.1 y.1).symm)

omit [Group Γ] [Fintype Γ] [NeZero (Fintype.card Γ : F)] [MulSemiringAction Γ S]
  [SMulCommClass Γ R S] in
theorem lTensor_rid_prod {V : Type u} [AddCommGroup V] [Module F V] (x : S ⊗[F] V) (s : S) :
    (TensorProduct.rid F V).toLinearMap.lTensor S (prod x (s ⊗ₜ[F] (1 : F))) = s • x := by
  have h : (TensorProduct.rid F V).toLinearMap =
      (TensorProduct.lid F V).toLinearMap ∘ₗ (TensorProduct.comm F V F).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [h, LinearMap.lTensor_comp_apply, lTensor_comm_prod, lTensor_lid_prod]

instance : (twistFunctor c hS σR σS hσ hR).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := twistFunctorUnit c hS σR σS hσ hR
      μIso := twistFunctorTensor c hS σR σS hσ hR
      μIso_hom_natural_left := fun f W => PhiBundle.hom_ext <| TensorProduct.ext' fun x y => by
        have h := lTensor_map_prod (Rep.Hom.toLinearMap f.hom) (.id (M := W.obj)) x.1 y.1
        rw [LinearMap.lTensor_id] at h
        exact Subtype.ext h.symm
      μIso_hom_natural_right := fun W f => PhiBundle.hom_ext <| TensorProduct.ext' fun x y => by
        have h := lTensor_map_prod (.id (M := W.obj)) (Rep.Hom.toLinearMap f.hom) x.1 y.1
        rw [LinearMap.lTensor_id] at h
        exact Subtype.ext h.symm
      associativity := fun _ _ _ => PhiBundle.hom_ext <| TensorProduct.ext_threefold fun x y z =>
        Subtype.ext (lTensor_assoc_prod x.1 y.1 z.1)
      left_unitality := fun V => PhiBundle.hom_ext <| TensorProduct.ext' fun r x =>
        Subtype.ext ((algebraMap_smul S r x.1).symm.trans
          (lTensor_lid_prod (algebraMap R S r) x.1).symm)
      right_unitality := fun V => PhiBundle.hom_ext <| TensorProduct.ext' fun x r =>
        Subtype.ext ((algebraMap_smul S r x.1).symm.trans
          (lTensor_rid_prod x.1 (algebraMap R S r)).symm) }

instance : (twistFunctor c hS σR σS hσ hR).Braided where
  braided _ _ := PhiBundle.hom_ext <| TensorProduct.ext' fun x y =>
    Subtype.ext (lTensor_comm_prod x.1 y.1)

instance : (twistFunctor c hS σR σS hσ hR).Additive where
  map_add := PhiBundle.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_add S _ _) x.1)

instance : (twistFunctor c hS σR σS hσ hR).Linear F where
  map_smul f a := PhiBundle.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    (LinearMap.congr_fun (LinearMap.lTensor_smul S a (Rep.Hom.toLinearMap f.hom)) x.1).trans
      (algebraMap_smul R a ((Rep.Hom.toLinearMap f.hom).lTensor S x.1)).symm

/-- The functor `V ↦ (S ⊗ V)^Γ` is exact. -/
theorem twistFunctor_exact {U V W : FinRep G} (f : U ⟶ V) (g : V ⟶ W)
    (hi : Function.Injective (Rep.Hom.toLinearMap f.hom))
    (he : Function.Exact (Rep.Hom.toLinearMap f.hom) (Rep.Hom.toLinearMap g.hom))
    (hs : Function.Surjective (Rep.Hom.toLinearMap g.hom)) :
    Function.Injective
        (PhiBundle.Hom.toLinearMap ((twistFunctor c hS σR σS hσ hR).map f)) ∧
      Function.Exact (PhiBundle.Hom.toLinearMap ((twistFunctor c hS σR σS hσ hR).map f))
        (PhiBundle.Hom.toLinearMap ((twistFunctor c hS σR σS hσ hR).map g)) ∧
      Function.Surjective
        (PhiBundle.Hom.toLinearMap ((twistFunctor c hS σR σS hσ hR).map g)) :=
  twistMap_exact _ _ (pullRep_map c f.hom) (pullRep_map c g.hom) hi he hs

end ComplementaryLemmas.GaloisTwist
