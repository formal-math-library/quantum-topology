/-
Reduction to the diagonal for derived tensor products of modules.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.Balance
import Canon.Lemmas.Algebra.Homology.TensorBaseChange
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.RingHom.Flat

/-!
# Reduction to the diagonal

Let `p, q : R → T` be two ring maps, `q` flat, with a common left inverse `μ : T → R`, such as the
two inclusions into `R ⊗ R` over a field and the multiplication.  For `R`-modules `M` and `N` such
that `q^* N` is flat through `p`, the derived tensor product over `T` of `p^* M ⊗ q^* N` with `R`
is the derived tensor product of `M` and `N` over `R`.  So the derived pullback of an external
product along a diagonal is computed by a resolution of one factor.

## Main results

* `Module.Flat.tensorProduct_of_isScalarTower`
* `CochainComplex.nonempty_homology_restrictScalars_diagonal`
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

noncomputable section

/-- The tensor product over an algebra `T` of a flat `T`-module with a `T`-module flat over the
base is flat over the base. -/
theorem Module.Flat.tensorProduct_of_isScalarTower (R : Type u) {T : Type u} [CommRing R]
    [CommRing T] [Algebra R T] (X N : Type u) [AddCommGroup X] [AddCommGroup N] [Module T X]
    [Module T N] [Module R X] [IsScalarTower R T X] [Module R N] [IsScalarTower R T N]
    [Module.Flat T X] [Module.Flat R N] : Module.Flat R (X ⊗[T] N) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro P P' _ _ _ _ f hf
  let e (Q : Type u) [AddCommGroup Q] [Module R Q] :=
    TensorProduct.AlgebraTensorModule.assoc R T T X N Q
  let g := TensorProduct.AlgebraTensorModule.lTensor T N f
  have hg : Function.Injective g := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h (x : (X ⊗[T] N) ⊗[R] P) : e P' (f.lTensor _ x) = g.lTensor X (e P x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul xn p =>
      induction xn using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x n => rfl
  intro x y hxy
  exact (e P).injective (Module.Flat.lTensor_preserves_injective_linearMap g hg
    ((h x).symm.trans ((congrArg _ hxy).trans (h y))))

namespace CochainComplex

variable {R T : Type u} [CommRing R] [CommRing T] (p q : R →+* T) (μ : T →+* R)

/-- Restriction of scalars commutes with cohomology. -/
def homologyRestrictScalarsIso (K : CochainComplex (ModuleCat.{u} T) ℤ) (n : ℤ) :
    (((ModuleCat.restrictScalars p).mapHomologicalComplex _).obj K).homology n ≅
      (ModuleCat.restrictScalars p).obj (K.homology n) :=
  (K.sc n).mapHomologyIso (ModuleCat.restrictScalars p)

/-- `R` as a module over `T` through a left inverse, restricted along a section, is `R`. -/
def diagonalSelfEquiv (hq : μ.comp q = RingHom.id R) :
    (ModuleCat.restrictScalars q).obj ((ModuleCat.restrictScalars μ).obj (ModuleCat.of R R))
      ≃ₗ[R] R where
  toFun x := show R from x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := show μ (q r) * (show R from x) = r * (show R from x) by
    rw [show μ (q r) = r from RingHom.congr_fun hq r]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The fibre over the diagonal of `q^* N` is `N`. -/
def diagonalRestrictIso (hp : μ.comp p = RingHom.id R) (hq : μ.comp q = RingHom.id R)
    (N : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars p).obj ((ModuleCat.restrictScalars μ).obj (ModuleCat.of R R) ⊗
      (ModuleCat.extendScalars q).obj N) ≅ N :=
  let L := (ModuleCat.restrictScalars μ).obj (ModuleCat.of R R)
  let e₀ : (ModuleCat.restrictScalars q).obj L ≅ ModuleCat.of R R :=
    (diagonalSelfEquiv q μ hq).toModuleIso
  let e : (ModuleCat.restrictScalars q).obj (L ⊗ (ModuleCat.extendScalars q).obj N) ≅ N :=
    ModuleCat.tensorExtendScalarsIso q L N ≪≫ whiskerRightIso e₀ N ≪≫ λ_ N
  let L' := L ⊗ (ModuleCat.extendScalars q).obj N
  have key (r : R) (x : L') : p r • x = q r • x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, smul_add, hx, hy]
    | tmul a b =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      refine congrArg (· ⊗ₜ b) ?_
      show μ (p r) * (show R from a) = μ (q r) * (show R from a)
      rw [show μ (p r) = r from RingHom.congr_fun hp r,
        show μ (q r) = r from RingHom.congr_fun hq r]
  let E : (ModuleCat.restrictScalars p).obj L' ≃ₗ[R] (ModuleCat.restrictScalars q).obj L' :=
    { toFun := fun x => show L' from x
      invFun := fun x => show L' from x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => key r (show L' from x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  E.toModuleIso ≪≫ e

/-- The derived fibre over the diagonal of `q^* N` has cohomology only in degree zero. -/
theorem quasiIso_extendScalars_diagonal (hq : μ.comp q = RingHom.id R) (hflat : q.Flat)
    {N : ModuleCat.{u} R} {H : CochainComplex (ModuleCat.{u} T) ℤ} [H.IsStrictlyLE 0]
    (hH : ∀ i, Module.Flat T (H.X i))
    (σ : H ⟶ (single _ (ComplexShape.up ℤ) 0).obj ((ModuleCat.extendScalars q).obj N))
    [QuasiIso σ] :
    QuasiIso (((tensorRight ((ModuleCat.restrictScalars μ).obj
      (ModuleCat.of R R))).mapHomologicalComplex _).map σ) := by
  let L := (ModuleCat.restrictScalars μ).obj (ModuleCat.of R R)
  let Q := projectiveResolution N
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} q).left_adjoint_additive
  let Ψ := (ModuleCat.extendScalars.{u, u, u} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let ρ : Q.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj N := Q.π'
  have : QuasiIso ρ := inferInstanceAs (QuasiIso Q.π')
  have : (ModuleCat.extendScalars.{u, u, u} q).PreservesHomology := by
    refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
    let := q.toAlgebra
    have : Module.Flat R T := hflat
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact T hS
  let σ' : Ψ.obj Q.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj
      ((ModuleCat.extendScalars q).obj N) :=
    Ψ.map ρ ≫ (singleMapHomologicalComplex (ModuleCat.extendScalars q) _ 0).hom.app N
  have : QuasiIso (Ψ.map ρ) := quasiIso_map_of_preservesHomology ρ _
  have : QuasiIso σ' := quasiIso_comp _ _
  have hΨ (i : ℤ) : Module.Flat T ((Ψ.obj Q.cochainComplex).X i) := by
    let := q.toAlgebra
    have := flat_cochainComplex Q i
    exact inferInstanceAs (Module.Flat T (T ⊗[R] Q.cochainComplex.X i))
  refine quasiIso_tensorRight_of_resolution σ' hΨ hH σ fun n hn => ?_
  -- restricted along `q` it is the resolution of `N` tensored with a flat module
  let r := ModuleCat.restrictScalars.{u} q
  let e : ModuleCat.extendScalars.{u, u, u} q ⋙ tensorRight L ⋙ r ≅ tensorLeft (r.obj L) :=
    NatIso.ofComponents (fun X => r.mapIso (β_ _ L) ≪≫ ModuleCat.tensorExtendScalarsIso q L X)
      fun {X Y} f => by
        simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
        erw [← Functor.map_comp_assoc, BraidedCategory.braiding_naturality_left,
          Functor.map_comp_assoc]
        refine congrArg (r.map _ ≫ ·) ?_
        have h := ModuleCat.tensorExtendScalarsIso_hom_natural (φ := q) (𝟙 L) f
        rwa [id_tensorHom, CategoryTheory.Functor.map_id, id_tensorHom] at h
  have : Module.Flat R (r.obj L) := Module.Flat.of_linearEquiv (diagonalSelfEquiv q μ hq)
  have := Functor.preservesHomology_of_map_exact _
    (Module.Flat.lTensor_shortComplex_exact (r.obj L))
  have h₀ : (Q.cochainComplex.sc n).Exact := (exactAt_iff_of_quasiIsoAt ρ n).2
    (ShortComplex.exact_of_isZero_X₂ _ (isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn))
  have h₁ : (((tensorLeft (r.obj L)).mapHomologicalComplex _).obj Q.cochainComplex).ExactAt n :=
    h₀.map (tensorLeft (r.obj L))
  exact (ShortComplex.exact_map_iff_of_faithful _ r).1
    (h₁.of_iso ((NatIso.mapHomologicalComplex e _).app Q.cochainComplex).symm)

/-- **Reduction to the diagonal.** If `W = p^* M ⊗ q^* N`, a flat resolution of `W` over `T`
tensored with `R` has the cohomology of a flat resolution of `M` tensored with `N`. -/
theorem nonempty_homology_restrictScalars_diagonal (hp : μ.comp p = RingHom.id R)
    (hq : μ.comp q = RingHom.id R) (hflat : q.Flat) {M N : ModuleCat.{u} R}
    (hN : Module.Flat R ((ModuleCat.restrictScalars p).obj ((ModuleCat.extendScalars q).obj N)))
    {W : ModuleCat.{u} T}
    (eW : W ≅ (ModuleCat.extendScalars p).obj M ⊗ (ModuleCat.extendScalars q).obj N)
    {G : CochainComplex (ModuleCat.{u} T) ℤ} [G.IsStrictlyLE 0]
    (hG : ∀ i, Module.Flat T (G.X i)) (τ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj W)
    [QuasiIso τ] {F : CochainComplex (ModuleCat.{u} R) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ i, Module.Flat R (F.X i)) (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso π] (n : ℤ) :
    Nonempty ((ModuleCat.restrictScalars p).obj
        ((((tensorRight ((ModuleCat.restrictScalars μ).obj
          (ModuleCat.of R R))).mapHomologicalComplex _).obj G).homology n) ≅
      (((tensorRight N).mapHomologicalComplex _).obj F).homology n) := by
  let L := (ModuleCat.restrictScalars μ).obj (ModuleCat.of R R)
  let N' := (ModuleCat.extendScalars.{u, u, u} q).obj N
  let r := ModuleCat.restrictScalars.{u} p
  let Φ := projectiveResolution L
  have hΦ : ∀ i, Module.Flat T (Φ.cochainComplex.X i) := flat_cochainComplex Φ
  let φ : Φ.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj L := Φ.π'
  have : QuasiIso φ := inferInstanceAs (QuasiIso Φ.π')
  -- a flat resolution of `N` over `R`
  let Y : CochainComplex (ModuleCat.{u} R) ℤ := ((tensorRight N' ⋙ r).mapHomologicalComplex _).obj Φ.cochainComplex
  have hY (i : ℤ) : Module.Flat R (Y.X i) := by
    let := p.toAlgebra
    have := hΦ i
    have := hN
    let := Module.compHom (Φ.cochainComplex.X i) p
    have : IsScalarTower R T (Φ.cochainComplex.X i) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let := Module.compHom N' p
    have : IsScalarTower R T N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Flat R N' := hN
    have h := Module.Flat.tensorProduct_of_isScalarTower R (T := T) (Φ.cochainComplex.X i) N'
    exact Module.Flat.of_linearEquiv (show ↥(r.obj (Φ.cochainComplex.X i ⊗ N')) ≃ₗ[R]
        Φ.cochainComplex.X i ⊗[T] N' from
      { toFun := fun x => x
        invFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => algebraMap_smul T r (show Φ.cochainComplex.X i ⊗[T] N' from x)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  have : QuasiIso (((tensorRight N').mapHomologicalComplex _).map φ) := by
    let H := projectiveResolution N'
    let σ : H.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj N' := H.π'
    have : QuasiIso σ := inferInstanceAs (QuasiIso H.π')
    have hσ := quasiIso_extendScalars_diagonal q μ hq hflat (flat_cochainComplex H) σ
    rw [quasiIso_iff]
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · exact quasiIsoAt_zero_tensorRight φ N'
    have := hσ.quasiIsoAt m
    have h₀ : (((tensorRight L).mapHomologicalComplex _).obj H.cochainComplex).ExactAt m :=
      (exactAt_iff_of_quasiIsoAt (((tensorRight L).mapHomologicalComplex _).map σ) m).2
        (ShortComplex.exact_of_isZero_X₂ _
          ((tensorRight L).map_isZero (isZero_single_obj_X _ _ _ _ hm)))
    obtain ⟨e⟩ := nonempty_homology_tensorRight_balance hΦ (flat_cochainComplex H) φ σ m
    rw [quasiIsoAt_iff_exactAt]
    · exact ShortComplex.exact_of_isZero_X₂ _
        ((tensorRight N').map_isZero (isZero_single_obj_X _ _ _ _ hm))
    · rw [exactAt_iff_isZero_homology]
      exact ((exactAt_iff_isZero_homology _ _).1 h₀).of_iso e
  have hyp : QuasiIso (((tensorRight N' ⋙ r).mapHomologicalComplex _).map φ) :=
    quasiIso_map_of_preservesHomology (((tensorRight N').mapHomologicalComplex _).map φ) r
  let ψ : Y ⟶ (single _ (ComplexShape.up ℤ) 0).obj N :=
    ((tensorRight N' ⋙ r).mapHomologicalComplex _).map φ ≫
      (singleMapHomologicalComplex (tensorRight N' ⋙ r) _ 0).hom.app L ≫
      (single _ _ 0).map (diagonalRestrictIso p q μ hp hq N).hom
  have : Y.IsStrictlyLE 0 := (isStrictlyLE_iff _ _).2 fun i hi =>
    (tensorRight N' ⋙ r).map_isZero (Φ.cochainComplex.isZero_of_isStrictlyLE 0 i hi)
  have : QuasiIso ψ := quasiIso_comp _ _
  -- exchange the two factors
  let E : tensorRight W ⋙ r ≅ (tensorRight N' ⋙ r) ⋙ tensorRight M :=
    NatIso.ofComponents (fun X => r.mapIso (whiskerLeftIso X (eW ≪≫ β_ _ N') ≪≫ (α_ X N' _).symm) ≪≫
      ModuleCat.tensorExtendScalarsIso p (X ⊗ N') M) fun {X X'} f => by
        simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
        have h := ModuleCat.tensorExtendScalarsIso_hom_natural (φ := p) (f ▷ N') (𝟙 M)
        rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
        show r.map (f ▷ W) ≫ _ = _ ≫ _ ≫ (r.map (f ▷ N')) ▷ M
        rw [← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
        refine congrArg (r.map · ≫ _) ?_
        simp only [whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
          ← associator_inv_naturality_left, whisker_exchange_assoc]
  obtain ⟨e₁⟩ := nonempty_homology_tensorRight_balance hG hΦ τ φ n
  obtain ⟨e₂⟩ := nonempty_homology_tensorRight_balance hY hF ψ π n
  exact ⟨r.mapIso e₁ ≪≫ (homologyRestrictScalarsIso p _ n).symm ≪≫
    (homologyFunctor _ _ n).mapIso ((NatIso.mapHomologicalComplex E _).app Φ.cochainComplex) ≪≫
      e₂⟩

end CochainComplex
