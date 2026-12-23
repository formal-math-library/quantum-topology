import Canon.Lemmas.ClassicalLanglands.CurveBridge.GeometricallyIntegral
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Scalar
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.Twist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackMultiplicative
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.ClassicalLanglands.WeilPairing.FamilySum

/-!
# The Weil pairing is multiplicative

For families of line bundles `E`, `M` and `N` on a smooth projective curve over a stack the Weil
pairing `W(E, M ⊗ N)` is the product of `W(E, M)` and `W(E, N)`, up to an isomorphism natural in the
points of the stack.  This is the formula for the determinant of cohomology of `(M ⊕ N) ⊗ E`, since
`M ⊕ N` has determinant `M ⊗ N`.

## Main results

* `AlgebraicGeometry.DetCohomology.BundleFamily.weilClass_tensor`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- Products of maps with a module, as a homomorphism. -/
def tensorMapHom (M M' L : X.Modules) : (M ⟶ M') →+ (tensorObj M L ⟶ tensorObj M' L) :=
  AddMonoidHom.mk' (fun φ => tensorMap φ (𝟙 L)) fun φ ψ => tensorObj_hom_ext fun U m l => by
    rw [Hom.add_app]
    refine (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _).trans ?_
    refine (add_tmul_left _ _ _).trans ?_
    exact congrArg₂ (· + ·) (ClassicalLanglands.CurveBridge.tensorMap_app_tmul φ (𝟙 L) m l).symm
      (ClassicalLanglands.CurveBridge.tensorMap_app_tmul ψ (𝟙 L) m l).symm

/-- Products of composites with a module. -/
theorem tensorMapHom_comp {M M' M'' : X.Modules} (L : X.Modules) (φ : M ⟶ M') (ψ : M' ⟶ M'') :
    tensorMapHom M M' L φ ≫ tensorMapHom M' M'' L ψ = tensorMapHom M M'' L (φ ≫ ψ) :=
  (tensorMap_comp _ _ _ _).symm.trans (congrArg (tensorMap _) (Category.comp_id _))

/-- Products of identities with a module. -/
theorem tensorMapHom_id (M L : X.Modules) : tensorMapHom M M L (𝟙 M) = 𝟙 _ :=
  tensorMap_id _ _

/-- The product of a sum with a module is a split extension. -/
def splittingTensorSum (M N L : X.Modules) : (ShortComplex.mk
    (tensorMapHom M (M ⊞ N) L biprod.inl) (tensorMapHom (M ⊞ N) N L biprod.snd)
      (by rw [tensorMapHom_comp, biprod.inl_snd, map_zero])).Splitting where
  r := tensorMapHom _ _ L biprod.fst
  s := tensorMapHom _ _ L biprod.inr
  f_r := by
    dsimp only
    rw [tensorMapHom_comp, biprod.inl_fst, tensorMapHom_id]
  s_g := by
    dsimp only
    rw [tensorMapHom_comp, biprod.inr_snd, tensorMapHom_id]
  id := (congrArg₂ (· + ·) (tensorMapHom_comp L _ _) (tensorMapHom_comp L _ _)).trans
    ((map_add (tensorMapHom (M ⊞ N) (M ⊞ N) L) _ _).symm.trans
      ((congrArg _ biprod.total).trans (tensorMapHom_id _ _)))

end Scheme.Modules

namespace DetCohomology.BundleFamily

/-- The twist formula for a bundle with classes `m`, `n` of its summands, solved for the pairing. -/
private theorem pairing_of_twist {G : Type*} [CommGroup G] {me ne o m n e mne mn : G}
    (key : me * ne * o ^ 2 = m * n * e ^ 2 * (mne * mn⁻¹ * e⁻¹ * o)) :
    mne * e⁻¹ * mn⁻¹ * o = me * e⁻¹ * m⁻¹ * o * (ne * e⁻¹ * n⁻¹ * o) := by
  have h : mne * e⁻¹ * mn⁻¹ * o * (m * n * e ^ 2) = me * ne * o ^ 2 := by
    rw [key]
    ac_rfl
  rw [← mul_right_cancel_iff (a := m * n * e ^ 2), h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  abel

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  (E M N : BundleFamily f π)

/-- A split extension of families of bundles has the product of the classes. -/
theorem detClass_eq_mul_of_splitting {F G K : BundleFamily f π} (i : ∀ y, G.obj y ⟶ F.obj y)
    (q : ∀ y, F.obj y ⟶ K.obj y) (w : ∀ y, i y ≫ q y = 0)
    (σ : ∀ y, (ShortComplex.mk (i y) (q y) (w y)).Splitting)
    (hi : ∀ {a b : Y} (g : a ⟶ b), IsPullbackSquare (totalMap f (π.map g)) (i b) (i a)
      (G.map g).hom (F.map g).hom)
    (hq : ∀ {a b : Y} (g : a ⟶ b), IsPullbackSquare (totalMap f (π.map g)) (q b) (q a)
      (F.map g).hom (K.map g).hom) :
    F.detClass (detBaseChangeData f) =
      G.detClass (detBaseChangeData f) * K.detClass (detBaseChangeData f) := by
  obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity f
  exact StackFamily.detClass_eq_mul_of_isNaturalMultiplicativity _ hμ (fun _ _ h => h)
    (fun φ _ hE _ hβ => eq_detBaseChangeData_map φ hE hβ) F G K i q w
    (fun y => (σ y).shortExact) hi hq

/-- The class of a sum of families. -/
theorem detClass_sum (h : ∀ y, (M.obj y ⊞ N.obj y).IsVectorBundle) :
    (M.sum N h).detClass (detBaseChangeData f) =
      M.detClass (detBaseChangeData f) * N.detClass (detBaseChangeData f) :=
  detClass_eq_mul_of_splitting (F := M.sum N h) (fun _ => biprod.inl) (fun _ => biprod.snd)
    (fun _ => biprod.inl_snd)
    (fun _ => ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩)
    (fun _ => map_inl_sumComparison _ _ _) fun _ => (biprod.lift_snd _ _).symm

/-- The class of a product with a sum of families. -/
theorem detClass_sum_tensor (h : ∀ y, (M.obj y ⊞ N.obj y).IsVectorBundle) :
    ((M.sum N h).tensor E).detClass (detBaseChangeData f) =
      (M.tensor E).detClass (detBaseChangeData f) *
        (N.tensor E).detClass (detBaseChangeData f) :=
  detClass_eq_mul_of_splitting (F := (M.sum N h).tensor E) (G := M.tensor E) (K := N.tensor E)
    (fun y => tensorMapHom _ _ (E.obj y) biprod.inl)
    (fun y => tensorMapHom _ _ (E.obj y) biprod.snd) _
    (fun y => splittingTensorSum (M.obj y) (N.obj y) (E.obj y))
    (fun _ => ClassicalLanglands.tensorPullback_natural_left _ _ _ _ _
      (map_inl_sumComparison _ _ _))
    fun _ => ClassicalLanglands.tensorPullback_natural_left _ _ _ _ _ (biprod.lift_snd _ _).symm

/-- The class of a product of families does not depend on the order. -/
theorem detClass_tensor_comm :
    (E.tensor M).detClass (detBaseChangeData f) = (M.tensor E).detClass (detBaseChangeData f) := by
  refine StackFamily.detClass_eq_of_square _ _ _ (fun y => tensorSwap (E.obj y) (M.obj y))
    fun {a b} g => pullback_tensor_hom_ext fun U m n => ?_
  refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
  refine (congrArg (fun z => ((M.tensor E).map g).hom.app _ (pullbackSec _ _ U z))
    (tensorSwapHom_tmul m n)).trans ?_
  refine (tensorPullback_tensorMap_pullbackSec _ _ _ n m).trans (Eq.symm ?_)
  refine (congrArg ((tensorSwap (E.obj a) (M.obj a)).hom.app _)
    (tensorPullback_tensorMap_pullbackSec _ (E.map g).hom (M.map g).hom m n)).trans ?_
  exact tensorSwapHom_tmul _ _

/-- The Weil pairing is symmetric. -/
theorem weilClass_comm : E.weilClass M = M.weilClass E := by
  rw [weilClass, weilClass, detClass_tensor_comm, mul_right_comm _ (E.detClass _)⁻¹]

/-- The Weil pairing with the trivial family is trivial. -/
theorem weilClass_unit : E.weilClass (unit f π) = 1 := by
  have h : ((unit f π).tensor E).detClass (detBaseChangeData f) =
      E.detClass (detBaseChangeData f) := by
    refine StackFamily.detClass_eq_of_square _ _ _ (fun y => tensorUnitIso (E.obj y))
      fun {a b} g => pullback_tensor_hom_ext fun U r m => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => (E.map g).hom.app _ (pullbackSec _ _ U z))
      (tensorUnitHom_tmul r m)).trans ?_
    refine (congrArg ((E.map g).hom.app _) (pullbackSec_smul _ _ _ _ _)).trans ?_
    refine ((E.map g).hom.app_smul _ _).trans (Eq.symm ?_)
    refine (congrArg ((tensorUnitHom (E.obj a)).app _) ((tensorPullback_tensorMap_pullbackSec _
      ((unit f π).map g).hom (E.map g).hom r m).trans
        (congrArg (tmul · _) (unitPullback_pullbackSec _ r)))).trans ?_
    exact tensorUnitHom_tmul _ _
  rw [weilClass, detClass_tensor_comm, h, mul_inv_cancel, one_mul, inv_mul_cancel]

variable {M N}

/-- **The Weil pairing is multiplicative.** -/
theorem weilClass_tensor [GeometricallyConnected f] (hE : ∀ y, (E.obj y).IsInvertible) (hM : ∀ y, (M.obj y).IsInvertible)
    (hN : ∀ y, (N.obj y).IsInvertible) :
    E.weilClass (M.tensor N) = E.weilClass M * E.weilClass N := by
  have hrank : ∀ y, IsLocallyFreeOfRank 2 (M.obj y ⊞ N.obj y) := fun y =>
    isLocallyFreeOfRank_biprod (hM y) (hN y)
  let F := M.sum N fun y => isVectorBundle_biprod (hM y) (hN y)
  have := ClassicalLanglands.CurveBridge.isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  have := C.nonempty_inf
  obtain ⟨_, hθ⟩ := exists_isTwistScalar_of_isDomain C fun κ _ _ =>
    isDomain_tensorProduct_functions f (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) κ
  obtain ⟨τ, hτ⟩ := exists_isNaturalTwist_of_scalar hθ
  have key := StackFamily.detClass_mul_of_isNaturalTwist (detBaseChangeData f) hτ
    (fun φ _ hE _ hβ => eq_detBaseChangeData_map φ hE hβ) 2 F E (F.tensor E) (M.tensor N)
    ((M.tensor N).tensor E) (unit f π) hrank (fun {a b} g => (hrank a).of_iso (F.map g).symm) hE
    (fun y => (F.tensor E).prop y) (fun y => (hrank y).isInvertible_det.isVectorBundle)
    (fun y => (hrank y).isInvertible_det.isVectorBundle.tensorObj (E.prop y))
    (fun y => (unit f π).prop y) (fun y => Iso.refl _) (detSumIso hM hN)
    (fun y => tensorMapIso (detSumIso hM hN y) (Iso.refl _)) (fun y => Iso.refl _)
    (fun {a b} g => by
      refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans ?_)
      exact congrArg (_ ≫ ·) (Category.comp_id _).symm)
    (fun {a b} g => (map_detSumIso hM hN g).trans (Category.assoc _ _ _))
    (fun {a b} g => map_detSumIso_tensor E hM hN g)
    (fun {a b} g => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  rw [detClass_sum_tensor, detClass_sum] at key
  rw [weilClass, weilClass, weilClass, detClass_tensor_comm E (M.tensor N),
    detClass_tensor_comm E M, detClass_tensor_comm E N]
  exact pairing_of_twist key

end DetCohomology.BundleFamily

end AlgebraicGeometry
