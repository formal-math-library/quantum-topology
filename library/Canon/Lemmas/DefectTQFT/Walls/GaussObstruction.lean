/-
Gauss sums obstruct ribbon Witt trivialisations and realisations as local modules.
-/
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.Condensation.GaussSum
import Canon.Lemmas.TensorCat.Condensation.LocalGlobalDim
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.RevBraided
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.ProdTwist
import Canon.TensorCat.SphericalFusion

/-!
# Gauss sums of Witt related ribbon categories

* `DefectTQFT.Walls.gaussSum_mul_eq_of_center`: if the centre of a spherical fusion category is
  `C ⊠ D^rev` as a ribbon category then `τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)`.
* `DefectTQFT.Walls.gaussSum_sq_mul_eq_of_localModules`: if `C` and `D` are local modules in one
  modular category then `τ⁻(C)² dim D = τ⁻(D)² dim C`.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory Limits TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u u' u''

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- If the centre of a spherical fusion category is `C ⊠ D^rev` as a ribbon category then
`τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)`. -/
theorem gaussSum_mul_eq_of_center (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    {S : Type u''} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
    [RigidCategory S] [PivotalCategoryB S] [IsSphericalFusion k S]
    (P : Preadditive (DrinfeldCenter S)) (L : Linear k (DrinfeldCenter S))
    (hI : DrinfeldCenter.IsInherited k S) (G : C × D ⥤ DrinfeldCenter S) [G.Monoidal]
    (hG : IsDeligneProduct k G) (hb : letI := reverseBraiding D; IsProdBraided G)
    (ht : IsProdTwist G θ θ'.symm
      (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality)) :
    gaussSum k θ 1 * gaussSum k θ' (-1) = gaussSum k θ (-1) * gaussSum k θ' 1 := by
  have hS : IsFusion k S := inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  obtain rfl : P = DrinfeldCenter.instPreadditive := hI.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := hI.linear_eq
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass S => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ := (DrinfeldCenter.isModular_pivotalTwist k hS hdim).1
  let T : C × RevBraided D ⥤ DrinfeldCenter S := G
  let _ : T.Monoidal := ‹G.Monoidal›
  have hD' : IsPremodular (C := RevBraided D) k (RevBraided.twist θ') :=
    RevBraided.isPremodular_twist_iff.2 hD
  have key := fun ε => gaussSum_eq_mul_of_isDeligneProduct (T := T)
    (θ' := RevBraided.twist θ') hC hD' hZ hG hb ht ε
  have h1 := key 1
  have h2 := key (-1)
  rw [DrinfeldCenter.gaussSum_pivotalTwist_one k hS hdim, RevBraided.gaussSum_twist] at h1
  rw [DrinfeldCenter.gaussSum_pivotalTwist_neg_one k hS hdim, RevBraided.gaussSum_twist,
    neg_neg] at h2
  exact h1.symm.trans h2

variable {E : Type u''} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E] [RightRigidCategory E]
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {θE : 𝟭 E ≅ 𝟭 E}

/-- A ribbon category of local modules: `τ⁻(C) d(A) = τ⁻(E)` and `dim(C) d(A)² = dim E`. -/
theorem gaussSum_mul_and_premodularDim_mul (hE : IsModular k θE) (A : E) [FrobeniusObj A]
    [IsCommMonObj A] [RightRigidCategory (LocalMod A)]
    (hA : letI := twistPivotal θE hE.1.2.1; IsDeltaSeparableSymmetric A)
    (hA₁ : Module.finrank k (𝟙_ E ⟶ A) = 1) {θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)}
    (hθA : ∀ N : LocalMod A, (θA.hom.app N).1 = θE.hom.app N.X)
    (h : IsRibbonEquivalent k θ θA) :
    gaussSum k θ (-1) * ribbonScalarDim k θE A = gaussSum k θE (-1) ∧
      premodularDim k θ * ribbonScalarDim k θE A ^ 2 = premodularDim k θE := by
  obtain ⟨hc, h0⟩ := isCondensable_and_twist_app_eq_id hE.1.2 A hA hA₁
  obtain rfl : θA = LocalMod.twistIso hE.1.2.1 h0 :=
    Iso.ext (NatTrans.ext (funext fun N => LocalMod.hom_ext (hθA N)))
  have := hE.1.1
  have hM := hasTrivialMugerCenter_of_isModular hE
  have hF := LocalMod.isFusion_of_isNondegenerate k hM hc
  have hP : IsPremodular k (LocalMod.twistIso (A := A) hE.1.2.1 h0) :=
    ⟨hF, LocalMod.isRibbon_twistIso hc hE.1.2 h0⟩
  rw [h.gaussSum_eq, h.premodularDim_eq, hP.gaussSum_eq, hE.1.gaussSum_eq,
    ← hP.2.globalDim_eq_premodularDim k, ← hE.1.2.globalDim_eq_premodularDim k]
  exact ⟨LocalMod.gaussSumAux_inv_twistIso k hE.1.2.1 hc h0 fun M =>
      LocalMod.ribbonScalarDim_twistIso_mul (k := k) hc hE.1.2.1 h0 IsTensor.unit_end M,
    LocalMod.globalDim_mul_sq_ribbonScalarDim hE.1.2 hM hc h0⟩

/-- If `C` and `D` are local modules in one modular category then
`τ⁻(C)² dim D = τ⁻(D)² dim C`. -/
theorem gaussSum_sq_mul_eq_of_localModules (hE : IsModular k θE) (A B : E) [FrobeniusObj A]
    [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] [RightRigidCategory (LocalMod A)]
    [RightRigidCategory (LocalMod B)]
    (hA : letI := twistPivotal θE hE.1.2.1; IsDeltaSeparableSymmetric A)
    (hA₁ : Module.finrank k (𝟙_ E ⟶ A) = 1)
    (hB : letI := twistPivotal θE hE.1.2.1; IsDeltaSeparableSymmetric B)
    (hB₁ : Module.finrank k (𝟙_ E ⟶ B) = 1)
    {θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)} {θB : 𝟭 (LocalMod B) ≅ 𝟭 (LocalMod B)}
    (hθA : ∀ N : LocalMod A, (θA.hom.app N).1 = θE.hom.app N.X)
    (hθB : ∀ N : LocalMod B, (θB.hom.app N).1 = θE.hom.app N.X)
    (h : IsRibbonEquivalent k θ θA) (h' : IsRibbonEquivalent k θ' θB) :
    gaussSum k θ (-1) ^ 2 * premodularDim k θ' = gaussSum k θ' (-1) ^ 2 * premodularDim k θ := by
  obtain ⟨hc, h0⟩ := isCondensable_and_twist_app_eq_id hE.1.2 A hA hA₁
  obtain ⟨hc', h0'⟩ := isCondensable_and_twist_app_eq_id hE.1.2 B hB hB₁
  obtain ⟨a₁, a₂⟩ := gaussSum_mul_and_premodularDim_mul hE A hA hA₁ hθA h
  obtain ⟨b₁, b₂⟩ := gaussSum_mul_and_premodularDim_mul hE B hB hB₁ hθB h'
  have := hE.1.1
  refine mul_right_cancel₀ (pow_ne_zero 2 (hc.ribbonScalarDim_ne_zero (θ := θE) h0)) ?_
  refine mul_right_cancel₀ (pow_ne_zero 2 (hc'.ribbonScalarDim_ne_zero (θ := θE) h0')) ?_
  linear_combination
    ((gaussSum k θ (-1) * ribbonScalarDim k θE A + gaussSum k θE (-1)) *
      (premodularDim k θ' * ribbonScalarDim k θE B ^ 2)) * a₁ +
    gaussSum k θE (-1) ^ 2 * b₂ -
    ((gaussSum k θ' (-1) * ribbonScalarDim k θE B + gaussSum k θE (-1)) *
      (premodularDim k θ * ribbonScalarDim k θE A ^ 2)) * b₁ -
    gaussSum k θE (-1) ^ 2 * a₂

end DefectTQFT.Walls

end
