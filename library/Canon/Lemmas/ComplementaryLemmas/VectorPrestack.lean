import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.ComplementaryLemmas.DoldKanSpace.Components
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.Contraction

/-!
# Vector spaces as prestacks

The tensor product of a vector space `W` in degree zero and a connective commutative dg algebra `A`
has in degree zero the elements of `W ⊗ A₀`, and these are the linear maps from the dual of `W` to
the cycles of degree zero.  The space of a complex without elements of degree at most zero is a
point.

## Main definitions and results

* `ComplementaryLemmas.isIso_ιTensorObj`: a tensor product with a single summand in some degree;
* `ComplementaryLemmas.tensorSingleIso`: the part of degree zero of a tensor product `W ⊗ K`;
* `ComplementaryLemmas.zeroPartTensorEquiv`: the elements of `W ⊗ A₀`, naturally in the algebra
  (`ComplementaryLemmas.zeroPartTensorEquiv_lTensor`);
* `ComplementaryLemmas.subsingleton_doldKanSpace`: a complex whose space is a point.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Limits HomologicalComplex Opposite Simplicial

namespace ComplementaryLemmas

/-- Writing a chain complex as a cochain complex preserves quasi-isomorphisms. -/
theorem quasiIso_cochainComplexEquivalence_map {C : Type*} [Category C] [Abelian C]
    {K L : ChainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((ChainComplex.cochainComplexEquivalence C).functor.map f) :=
  ⟨fun n => by
    rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    exact (quasiIsoAt_iff' f (-(n - 1)) (-n) (-(n + 1)) (by simp; omega) (by simp; omega)).1
      inferInstance⟩

variable {R : Type u} [CommRing R]

/-- If every other summand in total degree `n` vanishes, the inclusion of a summand is an
isomorphism. -/
theorem isIso_ιTensorObj (V K : CochainComplex (ModuleCat.{u} R) ℤ) {p q n : ℤ} (h : p + q = n)
    (h0 : ∀ i ≠ p, IsZero (V.X i ⊗ K.X (n - i))) : IsIso (ιTensorObj V K p q n h) := by
  let f : ∀ i j : ℤ, ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i, j) = n →
      (((curriedTensor (ModuleCat.{u} R)).obj (V.X i)).obj (K.X j) ⟶ V.X p ⊗ K.X q) :=
    fun i j hij => if hi : i = p then eqToHom (by
      have hij' : i + j = n := hij
      obtain rfl : j = q := by omega
      rw [hi]
      rfl) else 0
  have hf : f p q h = 𝟙 _ := dif_pos rfl
  refine ⟨mapBifunctorDesc f, (ι_mapBifunctorDesc f p q h).trans hf, ?_⟩
  refine mapBifunctor.hom_ext fun i j hij => ?_
  rw [Category.comp_id, ι_mapBifunctorDesc_assoc]
  have hij' : i + j = n := hij
  by_cases hi : i = p
  · subst hi
    obtain rfl : j = q := by omega
    rw [hf, Category.id_comp]
  · obtain rfl : j = n - i := by omega
    exact (h0 i hi).eq_of_src _ _

/-- A tensor product without summands in some degree vanishes there. -/
theorem isZero_tensorObj (V K : CochainComplex (ModuleCat.{u} R) ℤ) {n : ℤ}
    (h : ∀ i, IsZero (V.X i ⊗ K.X (n - i))) : IsZero ((HomologicalComplex.tensorObj V K).X n) :=
  have := isIso_ιTensorObj V K (add_sub_cancel 0 n) fun i _ => h i
  (h 0).of_iso (asIso (ιTensorObj V K 0 (n - 0) n (add_sub_cancel 0 n))).symm

/-- The tensor product with a module `W` in degree zero, in degree zero. -/
def tensorSingleIso (W : ModuleCat.{u} R) :
    tensorLeft ((single (ModuleCat.{u} R) (.up ℤ) 0).obj W) ⋙ HomologicalComplex.eval _ _ 0 ≅
      HomologicalComplex.eval _ _ 0 ⋙ tensorLeft W :=
  (NatIso.ofComponents (fun K =>
    whiskerRightIso (singleObjXSelf (.up ℤ) 0 W).symm (K.X 0) ≪≫
      @asIso _ _ _ _ _ (isIso_ιTensorObj ((single (ModuleCat.{u} R) (.up ℤ) 0).obj W) K
        (add_zero (0 : ℤ)) fun i hi => (tensorRight _).map_isZero (isZero_single_obj_X _ _ _ _ hi)))
    fun {K L} f => by
      have h := ι_mapBifunctorMap (𝟙 ((single (ModuleCat.{u} R) (.up ℤ) 0).obj W)) f
        (curriedTensor (ModuleCat.{u} R)) (.up ℤ) 0 0 0 (add_zero (0 : ℤ))
      rw [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      have h' : W ◁ f.f 0 ≫ (singleObjXSelf (.up ℤ) 0 W).inv ▷ L.X 0 =
        (singleObjXSelf (.up ℤ) 0 W).inv ▷ K.X 0 ≫
          ((single (ModuleCat.{u} R) (.up ℤ) 0).obj W).X 0 ◁ f.f 0 := whisker_exchange _ _
      refine ((Category.assoc _ _ _).symm.trans (h' =≫ _)).trans ((Category.assoc _ _ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm))
      exact congrArg ((singleObjXSelf (.up ℤ) 0 W).inv ▷ K.X 0 ≫ ·) h.symm).symm

/-- For a complex `K` with zero differential, `H⁰` of the tensor product with the ground ring in
degree one is the part of `K` of degree `-1`. -/
theorem nonempty_homology_single_one_iso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : ∀ i j, K.d i j = 0) :
    Nonempty ((HomologicalComplex.tensorObj
      ((single (ModuleCat.{u} R) (.up ℤ) 1).obj (𝟙_ (ModuleCat.{u} R))) K).homology 0 ≅
        K.X (-1)) := by
  let V := (single (ModuleCat.{u} R) (.up ℤ) 1).obj (𝟙_ (ModuleCat.{u} R))
  have h0 : IsIso (ιTensorObj V K 1 (-1) 0 rfl) := isIso_ιTensorObj V K _
    fun i hi => (tensorRight _).map_isZero (isZero_single_obj_X _ _ _ _ hi)
  have hd : ∀ i j, (HomologicalComplex.tensorObj V K).d i j = 0 := fun i j => by
    refine mapBifunctor.hom_ext fun p q hpq => ?_
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq' _ _ _ _ (i₁' := p + 1) rfl,
      mapBifunctor.d₂_eq' _ _ _ _ _ (i₂' := q + 1) rfl, single_obj_d, hK, Functor.map_zero,
      Functor.map_zero, zero_app, zero_comp, zero_comp, smul_zero, smul_zero, add_zero, comp_zero]
  exact ⟨(isoHomologyπ _ (-1) 0 (by simp) (hd _ _)).symm ≪≫ iCyclesIso _ 0 1 (by simp) (hd _ _) ≪≫
    (asIso (ιTensorObj V K 1 (-1) 0 rfl)).symm ≪≫
      whiskerRightIso (singleObjXSelf (.up ℤ) 1 (𝟙_ (ModuleCat.{u} R))) _ ≪≫ λ_ (K.X (-1))⟩

/-- The space of a complex without elements of degree at most zero is a point. -/
theorem subsingleton_doldKanSpace (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : ∀ i ≤ 0, IsZero (K.X i)) (n : ℕ) :
    Subsingleton ((doldKanSpace.obj K : SSet.{u}) _⦋n⦌) := by
  have hX (m : ℕ) : IsZero ((truncatedComplex K).X m) := by
    have h0 : IsZero (K.X (-(m : ℤ))) := hK _ (by omega)
    by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE m
    · exact (IsZero.of_mono (K.iCycles _) h0).of_iso
        (K.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
    · exact h0.of_iso (K.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
  refine ModuleCat.subsingleton_of_isZero
    (M := (AlgebraicTopology.DoldKan.Γ₀.obj (truncatedComplex K)).obj (op ⦋n⦌)) ?_
  rw [IsZero.iff_id_eq_zero]
  exact (AlgebraicTopology.DoldKan.Γ₀.splitting (truncatedComplex K)).hom_ext' _ _
    fun _ => (hX _).eq_of_src _ _

section Algebras

open TensorProduct CommDGAlgCat

variable {e : Type u} [Field e] (W : Type u) [AddCommGroup W] [Module e W] [FiniteDimensional e W]
  {A B : CommDGAlgCat.{u} e} (hA : ∀ n < 0, A.obj.deg n = ⊥) (hB : ∀ n < 0, B.obj.deg n = ⊥)

/-- In a connective algebra every element of degree zero is a cycle. -/
def zeroPartEquiv : A.obj.deg 0 ≃ₗ[e] zeroCycles A where
  toFun x := ⟨x.1, x.2, by
    have h := A.obj.d_mem x.2
    rw [hA _ (by decide)] at h
    exact h⟩
  invFun x := ⟨x.1, x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The elements of `W ⊗ A₀`, as linear maps from the linear functions on `W` to the cycles of
degree zero. -/
def zeroPartTensorEquiv : W ⊗[e] A.obj.deg 0 ≃ₗ[e] (Module.Dual e W →ₗ[e] zeroCycles A) :=
  TensorProduct.congr (Module.evalEquiv e W) (zeroPartEquiv hA) ≪≫ₗ
    dualTensorHomEquiv e (Module.Dual e W) _

variable {W} in
theorem coe_zeroPartTensorEquiv_tmul (w : W) (a : A.obj.deg 0) (φ : Module.Dual e W) :
    (zeroPartTensorEquiv W hA (w ⊗ₜ a) φ).1 = φ w • a.1 := by
  simp [zeroPartTensorEquiv, zeroPartEquiv]

/-- This is natural in the algebra. -/
theorem zeroPartTensorEquiv_lTensor (f : A ⟶ B) (g : A.obj.deg 0 →ₗ[e] B.obj.deg 0)
    (hg : ∀ a, (g a).1 = f.hom.toAlgHom a.1) (x : W ⊗[e] A.obj.deg 0) :
    zeroPartTensorEquiv W hB (g.lTensor W x) =
      (zeroCyclesMap f).toLinearMap ∘ₗ zeroPartTensorEquiv W hA x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero]
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]
  | tmul w a =>
    refine LinearMap.ext fun φ => Subtype.ext ?_
    rw [LinearMap.lTensor_tmul, coe_zeroPartTensorEquiv_tmul, hg]
    exact (map_smul f.hom.toAlgHom (φ w) a.1).symm.trans
      (congrArg f.hom.toAlgHom (coe_zeroPartTensorEquiv_tmul hA w a φ).symm)

end Algebras

end ComplementaryLemmas
