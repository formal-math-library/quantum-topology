import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle
import Canon.AlgebraicGeometry.Group.FiniteRepresentation
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The bundles of a group with trivial underlying torsor

Let `G` be a group functor over `E` and `R` an `E`-algebra with an automorphism `σ`. A point `c` of
`G(R)` turns every representation `V` of `G` into the `φ`-module `R ⊗ V` with the Frobenius
`c (σ ⊗ 1)`. This is a symmetric monoidal functor from the representations of `G` to `φ`-modules.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas

variable {E : Type u} [CommRing E] {R : Type u} [CommRing R] [Algebra E R]

/-- The semilinear automorphism `σ ⊗ 1` of `R ⊗ V`. -/
def frobeniusTensor (σ : R ≃ₐ[E] R) (V : Type u) [AddCommGroup V] [Module E V] :
    R ⊗[E] V ≃+ R ⊗[E] V :=
  (TensorProduct.congr σ.toLinearEquiv (.refl E V)).toAddEquiv

variable {σ : R ≃ₐ[E] R} {V W : Type u} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

@[simp] theorem frobeniusTensor_tmul (r : R) (v : V) :
    frobeniusTensor σ V (r ⊗ₜ v) = σ r ⊗ₜ v := rfl

theorem frobeniusTensor_smul (a : R) (x : R ⊗[E] V) :
    frobeniusTensor σ V (a • x) = σ a • frobeniusTensor σ V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul r v => simp only [smul_tmul', frobeniusTensor_tmul, smul_eq_mul, map_mul]

theorem frobeniusTensor_baseChange (f : V →ₗ[E] W) (x : R ⊗[E] V) :
    frobeniusTensor σ W (f.baseChange R x) = f.baseChange R (frobeniusTensor σ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rfl

theorem frobeniusTensor_baseMul (x : R ⊗[E] V) (y : R ⊗[E] W) :
    frobeniusTensor σ (V ⊗[E] W) (baseMul x y) =
      baseMul (frobeniusTensor σ V x) (frobeniusTensor σ W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s w => simp only [baseMul_tmul, frobeniusTensor_tmul, map_mul]

variable {G : CommAlgCat.{u} E ⥤ GrpCat.{u}}

/-- The Frobenius `c (σ ⊗ 1)` on `R ⊗ V`, for a point `c` of `G(R)` and a representation `V`. -/
def pointFrobenius (σ : R ≃ₐ[E] R) (c : G.obj (CommAlgCat.of E R)) (V : Rep G) :
    R ⊗[E] V ≃+ R ⊗[E] V :=
  (frobeniusTensor σ V).trans (LinearMap.GeneralLinearGroup.toLinearEquiv
    ((V.ρ.app (CommAlgCat.of E R)).hom c)).toAddEquiv

theorem pointFrobenius_apply (c : G.obj (CommAlgCat.of E R)) (V : Rep G) (x : R ⊗[E] V) :
    pointFrobenius σ c V x = V.act (CommAlgCat.of E R) c (frobeniusTensor σ V x) := rfl

theorem pointFrobenius_baseChange (c : G.obj (CommAlgCat.of E R)) {V W : Rep G} (f : V ⟶ W)
    (x : R ⊗[E] V) : (Rep.Hom.toLinearMap f).baseChange R (pointFrobenius σ c V x) =
      pointFrobenius σ c W ((Rep.Hom.toLinearMap f).baseChange R x) := by
  rw [pointFrobenius_apply, pointFrobenius_apply, frobeniusTensor_baseChange]
  exact (LinearMap.congr_fun (f.2 (CommAlgCat.of E R) c) (frobeniusTensor σ V x)).symm

theorem pointFrobenius_baseMul (c : G.obj (CommAlgCat.of E R)) (V W : Rep G) (x : R ⊗[E] V)
    (y : R ⊗[E] W) : pointFrobenius σ c (V.tensorObj W) (baseMul x y) =
      baseMul (pointFrobenius σ c V x) (pointFrobenius σ c W y) :=
  (congrArg ((V.tensorObj W).act (CommAlgCat.of E R) c) (frobeniusTensor_baseMul x y)).trans
    (Rep.tensorObj_act V W (CommAlgCat.of E R) c _ _)

/-- The `φ`-module `R ⊗ V` with the Frobenius `c (σ ⊗ 1)`. -/
def pointObj (σ : R ≃ₐ[E] R) (c : G.obj (CommAlgCat.of E R)) (V : FinRep G) : PhiBundle σ :=
  have := V.property.1
  have := V.property.2
  .of (R ⊗[E] V.obj)
    { finite := inferInstance
      projective := inferInstance
      frob := pointFrobenius σ c V.obj
      frob_smul := fun a x => by
        rw [pointFrobenius_apply, pointFrobenius_apply, frobeniusTensor_smul, map_smul]
        rfl }

/-- The functor `V ↦ R ⊗ V` from representations to `φ`-modules, with the Frobenius
`c (σ ⊗ 1)`. -/
def pointBundle (σ : R ≃ₐ[E] R) (c : G.obj (CommAlgCat.of E R)) : FinRep G ⥤ PhiBundle σ where
  obj := pointObj σ c
  map f := ⟨(Rep.Hom.toLinearMap f.hom).baseChange R, pointFrobenius_baseChange c f.hom⟩
  map_id _ := PhiBundle.hom_ext (LinearMap.baseChange_id ..)
  map_comp _ _ := PhiBundle.hom_ext (LinearMap.baseChange_comp ..)

variable (c : G.obj (CommAlgCat.of E R))

/-- The isomorphism `R ≅ R ⊗ E` of `φ`-modules. -/
def pointBundleUnit : 𝟙_ (PhiBundle σ) ≅ (pointBundle σ c).obj (𝟙_ (FinRep G)) :=
  PhiBundle.isoOfLinearEquiv (AlgebraTensorModule.rid E R R).symm fun _ => rfl

/-- The isomorphism `(R ⊗ V) ⊗ (R ⊗ W) ≅ R ⊗ (V ⊗ W)` of `φ`-modules. -/
def pointBundleTensor (V W : FinRep G) :
    (pointBundle σ c).obj V ⊗ (pointBundle σ c).obj W ≅ (pointBundle σ c).obj (V ⊗ W) :=
  PhiBundle.isoOfLinearEquiv (AlgebraTensorModule.distribBaseChange E R V.obj W.obj).symm
    (PhiBundle.mem_homs_tensor fun x y => (pointFrobenius_baseMul c V.obj W.obj x y).symm)

instance : (pointBundle σ c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := pointBundleUnit c
      μIso := pointBundleTensor c
      μIso_hom_natural_left := fun f W => PhiBundle.hom_ext (TensorProduct.ext' fun x y => by
        have h := baseChange_map_baseMul (R := R) (Rep.Hom.toLinearMap f.hom)
          (LinearMap.id (M := W.obj)) x y
        rw [LinearMap.baseChange_id] at h
        exact h.symm)
      μIso_hom_natural_right := fun W f => PhiBundle.hom_ext (TensorProduct.ext' fun x y => by
        have h := baseChange_map_baseMul (R := R) (LinearMap.id (M := W.obj))
          (Rep.Hom.toLinearMap f.hom) x y
        rw [LinearMap.baseChange_id] at h
        exact h.symm)
      associativity := fun _ _ _ => PhiBundle.hom_ext
        (TensorProduct.ext_threefold baseChange_assoc_baseMul)
      left_unitality := fun V => PhiBundle.hom_ext (TensorProduct.ext' fun r y =>
        ((baseChange_lid_baseMul (r ⊗ₜ 1) y).trans
          (by rw [AlgebraTensorModule.rid_tmul, one_smul]; rfl)).symm)
      right_unitality := fun V => PhiBundle.hom_ext (TensorProduct.ext' fun y r =>
        ((baseChange_rid_baseMul y (r ⊗ₜ 1)).trans
          (by rw [AlgebraTensorModule.rid_tmul, one_smul]; rfl)).symm) }

instance : (pointBundle σ c).Braided where
  braided _ _ := PhiBundle.hom_ext (TensorProduct.ext' baseChange_comm_baseMul)

instance : (pointBundle σ c).Additive where
  map_add := PhiBundle.hom_ext (LinearMap.baseChange_add ..)

instance : (pointBundle σ c).Linear E where
  map_smul f a := PhiBundle.hom_ext (hom_ext_one_tmul fun v => by
    change (1 : R) ⊗ₜ[E] (a • Rep.Hom.toLinearMap f.hom v) =
      algebraMap E R a • ((1 : R) ⊗ₜ[E] Rep.Hom.toLinearMap f.hom v)
    rw [tmul_smul, algebraMap_smul])

/-- The functor `V ↦ R ⊗ V` takes short exact sequences to short exact sequences. -/
theorem pointBundle_exact {U V W : FinRep G} (f : U ⟶ V) (g : V ⟶ W)
    (hf : Function.Injective (Rep.Hom.toLinearMap f.hom))
    (hfg : Function.Exact (Rep.Hom.toLinearMap f.hom) (Rep.Hom.toLinearMap g.hom))
    (hg : Function.Surjective (Rep.Hom.toLinearMap g.hom)) :
    Function.Injective (PhiBundle.Hom.toLinearMap ((pointBundle σ c).map f)) ∧
      Function.Exact (PhiBundle.Hom.toLinearMap ((pointBundle σ c).map f))
        (PhiBundle.Hom.toLinearMap ((pointBundle σ c).map g)) ∧
      Function.Surjective (PhiBundle.Hom.toLinearMap ((pointBundle σ c).map g)) :=
  have := W.property.2
  ⟨LinearMap.lTensor_injective_of_exact_of_flat _ hg _ hf hfg R, lTensor_exact R hfg hg,
    LinearMap.lTensor_surjective R hg⟩

end ComplementaryLemmas
