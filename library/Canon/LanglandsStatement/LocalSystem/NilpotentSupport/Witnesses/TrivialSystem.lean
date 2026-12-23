import Canon.ClassicalLanglands.ConnectionFamily.Sanity
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.BundleSections
import Canon.Lemmas.LanglandsTheory.LocalSystem.NilpotentReductionCriterion
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionSections
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SectionPullback
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentSectionAtPoint

/-!
# Nilpotent sections of a trivial local system

A section of an associated bundle is horizontal if its values along a horizontal section of the
torsor are constant.  So for the trivial local system every functional on the Lie algebra gives a
horizontal section of the coadjoint bundle, which on a smooth projective curve is nilpotent exactly
if the functional is.  For `GL₂` there are nonzero nilpotent functionals, and functionals that are
not nilpotent.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite MonObj
  HopfAlgebra ClassicalLanglands ClassicalLanglands.ConnectionFamilySanity LanglandsSpectral
  TensorProduct AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionSanity
  AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace LanglandsStatement.NilpotentSupportSanity

section Values

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y N : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
  {p : N ⟶ Y} {V : FDComod.{u, u} k H}

/-- The values of an inverse image along a section that corresponds to `σ` are those along `σ`. -/
theorem valuesAlong_pullSection (m : MapOver p Q P) {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y)
    {τ : N ⟶ Q.tot} (hτ : τ ≫ Q.proj = 𝟙 N) (h : τ ≫ m.hom = p ≫ σ) {U : Y.left.Opens}
    (s : Γ(P.associatedBundle V, U)) :
    valuesAlong hτ V (p.left ⁻¹ᵁ U) (pullSection m V s) =
      (overMap p.left (Over.w _) (W := U) (W' := p.left ⁻¹ᵁ U) le_rfl).toLinearMap.rTensor V
        (valuesAlong hσ V U s) := by
  refine (LinearMap.rTensor_comp_apply V _ _ _).symm.trans
    (Eq.trans ?_ (LinearMap.rTensor_comp_apply V _ _ _))
  refine LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a => ?_)) _
  exact overMap_square (z'' := N.hom) (z₁ := Q.proj.left ≫ N.hom)
    m.hom.left (by simp only [Over.w]) τ.left (by simp only [Over.w]) σ.left
    (by simp only [Over.w]) p.left (Over.w _) (congrArg CommaMorphism.left h) _ _ _ _ a

/-- A section that is constant along `σ` has this constant as its vector at the points of `σ`. -/
theorem rTensor_totalPullback_of_valuesAlong {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y)
    {s : Γ(P.associatedBundle V, ⊤)} {v : V} (hs : valuesAlong hσ V ⊤ s = 1 ⊗ₜ v) :
    (totalPullback Y.hom _ P.proj.left (σ.left ≫ P.proj.left) (𝟙 _) (Category.id_comp _) σ.left
      (Category.comp_id _).symm ⊤).toLinearMap.rTensor V (show equivariantSections Y.hom P.proj.left
        P.schemeAct P.schemeAct_proj V ⊤ from s).1 = 1 ⊗ₜ v := by
  let e : overSections Y.hom ⊤ →ₐ[k]
      totalSections Y.hom (σ.left ≫ P.proj.left) ((𝟙 Y.left) ⁻¹ᵁ ⊤) :=
    overMap (𝟙 _) (by rw [← Over.comp_left, hσ]; rfl) le_top
  refine Eq.trans ?_ ((congrArg (e.toLinearMap.rTensor V) hs).trans ((LinearMap.rTensor_tmul _ _ _
    _).trans (congrArg (· ⊗ₜ v) (map_one e))))
  refine Eq.trans ?_ (LinearMap.rTensor_comp_apply V _ _ _)
  refine LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a => ?_)) _
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, totalPullback, alongSection]
  exact (overMap_congr (Category.id_comp _).symm _ _ _ _ a).trans (overMap_comp _ _ _ _ _ _ a).symm

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {σ : X ⊗ S ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 _)
  {τ : firstOver X ⊗ S ⟶ (P.pullback (firstFst X ▷ S)).tot}
  (hτ : τ ≫ (P.pullback (firstFst X ▷ S)).proj = 𝟙 _)
  (h₁ : τ ≫ (MapOver.ofPullback P (firstFst X ▷ S)).hom = firstFst X ▷ S ≫ σ)
  (h₂ : τ ≫ c.transport.hom = firstSnd X ▷ S ≫ σ) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)

include hτ h₁ h₂ in
/-- A section of a bundle is horizontal if it is constant along a horizontal section `σ` of the
torsor, one that the connection carries to itself. -/
theorem derivativeApp_eq_zero_of_valuesAlong {s : Γ(P.associatedBundle V, ⊤)} {v : V}
    (hs : valuesAlong hσ V ⊤ s = 1 ⊗ₜ v) : c.derivativeApp sA V ⊤ s = 0 := by
  refine (c.derivativeApp_eq_zero_iff sA s).2 ((bijective_valuesAlong hτ V _).1 ?_)
  have e₁ := valuesAlong_pullSection (MapOver.ofPullback P (firstFst X ▷ S)) hσ hτ h₁ s
  have e₂ := valuesAlong_pullSection c.transport hσ hτ h₂ s
  rw [hs, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at e₁ e₂
  refine Eq.trans ?_ e₁.symm
  refine (valuesAlong_res hτ V (preimage_firstSnd_whisker ⊤) _).trans ((congrArg _ e₂).trans ?_)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

include hτ h₁ h₂ in
/-- Every vector of a representation gives a section of its bundle with zero covariant derivative,
constant along a horizontal section of the torsor. -/
theorem exists_covariantDerivative_eq_zero (v : V) :
    ∃ s : ((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op ⊤),
      ((c.covariantDerivative sA V).hom.app (op ⊤)).hom s = 0 ∧
        valuesAlong hσ V ⊤ (ofConstantScalars s) = 1 ⊗ₜ v := by
  obtain ⟨s, hs⟩ := (bijective_valuesAlong hσ V ⊤).2 (1 ⊗ₜ v)
  exact ⟨s, (covariantDerivative_app_eq_zero_iff c sA V ⊤ s).2
    (derivativeApp_eq_zero_of_valuesAlong c hσ hτ h₁ h₂ sA hs), hs⟩

end Values

section Trivial

variable {B : Scheme.{u}} (G : Over B) [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y N : Over B}

/-- The section of the trivial torsor at the unit. -/
abbrev unitSection (Y : Over B) : Y ⟶ (SchemeTorsor.trivial G Y).tot :=
  lift (𝟙 Y) (1 : Y ⟶ G)

theorem unitSection_proj : unitSection G Y ≫ (SchemeTorsor.trivial G Y).proj = 𝟙 Y :=
  lift_fst _ _

theorem unitSection_incl_fst (p : N ⟶ Y) :
    (unitSection G N ≫ (incl p).hom.hom) ≫ (SchemeTorsor.trivial G Y).pullbackFst p =
      p ≫ unitSection G Y := by
  refine (Category.assoc _ _ _).trans ((congrArg (unitSection G N ≫ ·) (incl_fst p)).trans ?_)
  change lift (𝟙 N) (1 : N ⟶ G) ≫ lift (fst N G ≫ p) (snd N G) = p ≫ lift (𝟙 Y) (1 : Y ⟶ G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

theorem unitSection_inv (p₂ p₁ : N ⟶ Y) :
    (unitSection G N ≫ (incl p₁).hom.hom) ≫ (inclIso p₂ p₁ (1 : N ⟶ G)).inv.hom =
      unitSection G N ≫ (incl p₂).hom.hom := by
  have hu : unitSection G N ≫ translateMap 1 = unitSection G N := by
    change lift (𝟙 N) (1 : N ⟶ G) ≫ translateMap 1 = lift (𝟙 N) (1 : N ⟶ G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [translateMap, MonObj.comp_one]
  have e : (unitSection G N ≫ (incl p₂).hom.hom) ≫ (inclIso p₂ p₁ (1 : N ⟶ G)).hom.hom =
      unitSection G N ≫ (incl p₁).hom.hom :=
    (Category.assoc _ _ _).trans ((congrArg (unitSection G N ≫ ·) (incl_inclIso p₂ p₁ 1)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (incl p₁).hom.hom) hu)))
  rw [← e, Category.assoc, ← SchemeTorsor.comp_hom, Iso.hom_inv_id, SchemeTorsor.id_hom,
    Category.comp_id]

/-- The trivial connection carries the section at the unit to itself. -/
theorem unitSection_transport {X S : Over B} [IsSeparated X.hom]
    (h : firstDiag X ▷ S ≫ (1 : firstOver X ⊗ S ⟶ G) = 1) :
    (unitSection G (firstOver X ⊗ S) ≫ (incl (firstFst X ▷ S)).hom.hom) ≫
      (ofFamilyMap 1 h).transport.hom = firstSnd X ▷ S ≫ unitSection G (X ⊗ S) := by
  rw [ConnectionAlongFst.transport_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (unitSection_inv _ _ _)).trans (unitSection_incl_fst _ _))

end Trivial

/-- A constant functional is nilpotent with coefficients in every nonzero algebra or in none. -/
theorem isNilpotentCoadjoint_one_tmul {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {R : Type*} [CommRing R] [Algebra k R] [Nontrivial R]
    (φ : Module.Dual k (PointDerivation k H)) :
    IsNilpotentCoadjoint ((1 : R) ⊗ₜ[k] φ) ↔ IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] φ) := by
  have h (p : SymmetricAlgebra k (PointDerivation k H)) :
      SymmetricAlgebra.lift (coadjointValue ((1 : R) ⊗ₜ[k] φ)) p =
        algebraMap k R (SymmetricAlgebra.lift (coadjointValue ((1 : k) ⊗ₜ[k] φ)) p) := by
    rw [← Algebra.ofId_apply, ← lift_coadjointValue_rTensor,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  simp only [IsNilpotentCoadjoint, h, map_eq_zero]

section LocalSystem

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- On a curve there is a local system over the field, the trivial one, with a horizontal section
`σ` of its torsor: the connection carries `σ` to itself. -/
theorem exists_horizontal_unit (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    [LocallyOfFinitePresentation
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] :
    ∃ (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (σ : _ ⟶ A.toBunPoint.torsor.tot)
      (τ : _ ⟶ (A.toBunPoint.torsor.pullback (firstFst X ▷ _)).tot),
      IsField A.toBunPoint.algebra ∧ σ ≫ A.toBunPoint.torsor.proj = 𝟙 _ ∧
        τ ≫ (A.toBunPoint.torsor.pullback (firstFst X ▷ _)).proj = 𝟙 _ ∧
        τ ≫ (MapOver.ofPullback A.toBunPoint.torsor (firstFst X ▷ _)).hom = firstFst X ▷ _ ≫ σ ∧
        τ ≫ A.connection.transport.hom = firstSnd X ▷ _ ≫ σ :=
  ⟨pointOf (ground k) 1 (MonObj.comp_one _), unitSection _ _,
    unitSection _ _ ≫ (incl (firstFst X ▷ _)).hom.hom, Field.toIsField k, unitSection_proj _,
    (Category.assoc _ _ _).trans ((congrArg (unitSection _ _ ≫ ·) (incl_proj _)).trans
      (lift_fst _ _)), unitSection_incl_fst _ _, unitSection_transport _ (MonObj.comp_one _)⟩

variable (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  {σ : _ ⟶ A.toBunPoint.torsor.tot} (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 _)
  {τ : _ ⟶ (A.toBunPoint.torsor.pullback (firstFst X ▷ _)).tot}
  (hτ : τ ≫ (A.toBunPoint.torsor.pullback (firstFst X ▷ _)).proj = 𝟙 _)
  (h₁ : τ ≫ (MapOver.ofPullback A.toBunPoint.torsor (firstFst X ▷ _)).hom = firstFst X ▷ _ ≫ σ)
  (h₂ : τ ≫ A.connection.transport.hom = firstSnd X ▷ _ ≫ σ)

include hτ h₁ h₂ in
/-- Every vector of a representation gives a horizontal section of its bundle, constant along a
horizontal section of the torsor. -/
theorem exists_horizontalSection (V : FDComod.{u, u} k H) (v : V) :
    ∃ s : A.horizontalSections V, valuesAlong hσ V ⊤ (ofConstantScalars s.1) = 1 ⊗ₜ v := by
  obtain ⟨s, h, hs⟩ := exists_covariantDerivative_eq_zero A.connection hσ hτ h₁ h₂
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) v
  exact ⟨⟨s, h⟩, hs⟩

variable [IsAlgClosed k] (hA : IsField A.toBunPoint.algebra)

include hA in
/-- A constant other than `0` gives a section other than `0`. -/
theorem ne_zero_of_valuesAlong {V : FDComod.{u, u} k H} {v : V} (hv : v ≠ 0)
    {s : A.horizontalSections V}
    (hs : valuesAlong hσ V ⊤ (ofConstantScalars s.1) = 1 ⊗ₜ v) : s ≠ 0 := by
  rintro rfl
  have : Nontrivial (overSections (X ⊗ (algSpec (CommRingCat.of k)).obj
    (op A.toBunPoint.algebra)).hom ⊤) := (isField_functions_curve X hA).nontrivial
  refine hv (Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := overSections
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom ⊤) V ?_)
  exact hs.symm.trans ((map_zero _).trans (TensorProduct.tmul_zero _ _).symm)

include hA in
/-- A horizontal section of the coadjoint bundle that is a constant functional along a section of
the torsor is nilpotent exactly if the functional is. -/
theorem isNilpotentSection_iff_of_valuesAlong [CharZero k] [Algebra.FiniteType k H]
    {φ : Module.Dual k (PointDerivation k H)} {s : A.horizontalSections (coadjointComodule k H)}
    (hs : valuesAlong hσ (coadjointComodule k H) ⊤ (ofConstantScalars s.1) = 1 ⊗ₜ φ) :
    A.IsNilpotentSection s ↔ IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] φ) := by
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  have hf := isField_functions_curve X hA
  have : Nonempty Y.left := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact not_subsingleton_iff_nontrivial.2 hf.nontrivial inferInstance
  have : Nontrivial (totalSections Y.hom (σ.left ≫ A.toBunPoint.torsor.proj.left)
      ((𝟙 Y.left) ⁻¹ᵁ ⊤)) := hf.nontrivial
  exact (isNilpotentSection_iff_at_point A hf σ.left s).trans ((iff_of_eq (congrArg
    (IsNilpotentCoadjoint (H := H)) (rTensor_totalPullback_of_valuesAlong hσ hs))).trans
      (isNilpotentCoadjoint_one_tmul φ))

end LocalSystem

section GLTwo

open HopfAlgebra.GLTwoBorelTorus HopfPoint WithConv PointDerivation

variable (k : Type) [Field k]

/-- The identity matrix is fixed by the adjoint action of `GL₂`. -/
theorem adjoint_ofTangent_one (g : G k →ₐ[k] k) :
    adjoint g (ofTangent (1 : Matrix (Fin 2) (Fin 2) k)) = ofTangent 1 := by
  refine ext_entry fun i j => ?_
  have hinv : ∑ l, g (1 ⊗ₜ GLTwo.x i l) * pointInv g (1 ⊗ₜ GLTwo.x l j) =
      if i = j then 1 else 0 := by
    have h := congrArg (fun f : WithConv (G k →ₐ[k] k) => f.ofConv ((1 : k) ⊗ₜ[k] GLTwo.x i j))
      (show toConv g * toConv (pointInv g) = 1 from _root_.mul_inv_cancel (toConv g))
    simp only [AlgHom.convMul_apply, AlgHom.convOne_def, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, GLTwo.comul_one_tmul_x, map_sum,
      Algebra.TensorProduct.lift_tmul] at h
    simpa [GLTwo.counit_x] using h
  have hR : ∀ (f : G k →ₐ[k] k) (a b : Fin 2), rightShift f ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      ∑ l, f (1 ⊗ₜ GLTwo.x l b) • ((1 : k) ⊗ₜ[k] GLTwo.x a l) := by
    intro f a b
    rw [rightShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      GLTwo.comul_one_tmul_x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by simp
  have hL : ∀ (f : G k →ₐ[k] k) (a b : Fin 2), leftShift f ((1 : k) ⊗ₜ[k] GLTwo.x a b) =
      ∑ l, f (1 ⊗ₜ GLTwo.x a l) • ((1 : k) ⊗ₜ[k] GLTwo.x l b) := by
    intro f a b
    rw [leftShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      GLTwo.comul_one_tmul_x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by simp
  have h1 : ∀ a b, toForm k (G k) (ofTangent (1 : Matrix (Fin 2) (Fin 2) k))
      ((1 : k) ⊗ₜ[k] GLTwo.x a b) = (1 : Matrix (Fin 2) (Fin 2) k) a b := entry_ofTangent 1
  rw [entry_ofTangent, entry, adjoint_apply, pointConjugation, AlgHom.comp_apply, hR,
    Matrix.one_apply, ← hinv]
  simp only [Fin.sum_univ_two, map_add, map_smul, hL, h1, smul_eq_mul]
  simp [mul_comm]

/-- The first entry on the diagonal. -/
abbrev diagonalForm : Module.Dual k (PointDerivation k (G k)) :=
  LinearMap.applyₗ ((1 : k) ⊗ₜ[k] GLTwo.x 0 0) ∘ₗ toForm k (G k)

/-- The first entry on the diagonal is not nilpotent: it is not zero at the identity matrix. -/
theorem not_isNilpotentCoadjoint_diagonalForm [IsAlgClosed k] [CharZero k] :
    ¬ IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] diagonalForm k) := by
  intro h
  have h1 := isNilpotentCoadjoint_iff_points.1 h 1 one_pos
    (SymmetricAlgebra.ι k _ (ofTangent 1)) (by simp) fun g => by
    rw [adjointOnPolynomials, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      lieAdjointRepresentation_apply, adjoint_ofTangent_one]
  rw [SymmetricAlgebra.lift_ι_apply] at h1
  exact one_ne_zero ((entry_ofTangent (1 : Matrix (Fin 2) (Fin 2) k) 0 0).symm.trans
    ((_root_.mul_one _).symm.trans h1))

/-- On every smooth projective curve there is a local system of `GL₂`, the trivial one, with a
nonzero nilpotent section of the coadjoint bundle and a section that is not nilpotent. -/
theorem exists_isNilpotentSection_glTwo [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ A : LocalSystemPoint X ((Spec (CommRingCat.of (G k))).asOver (Spec (CommRingCat.of k))),
      IsField A.toBunPoint.algebra ∧ (∃ s, s ≠ 0 ∧ A.IsNilpotentSection s) ∧
        ∃ s, ¬ A.IsNilpotentSection s := by
  have : LocallyOfFinitePresentation
      ((Spec (CommRingCat.of (G k))).asOver (Spec (CommRingCat.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  obtain ⟨φ, h0, hφ, -⟩ := LanglandsTheory.exists_functional_zero_on_borel_glTwo k
  obtain ⟨A, σ, τ, hA, hσ, hτ, h₁, h₂⟩ := exists_horizontal_unit (H := G k) X
  obtain ⟨s, hs⟩ := exists_horizontalSection A hσ hτ h₁ h₂ (coadjointComodule k (G k)) φ
  obtain ⟨t, ht⟩ := exists_horizontalSection A hσ hτ h₁ h₂ (coadjointComodule k (G k))
    (diagonalForm k)
  exact ⟨A, hA, ⟨s, ne_zero_of_valuesAlong A hσ hA h0 hs,
    (isNilpotentSection_iff_of_valuesAlong A hσ hA hs).2 hφ⟩, t, fun h =>
      not_isNilpotentCoadjoint_diagonalForm k
        ((isNilpotentSection_iff_of_valuesAlong A hσ hA ht).1 h)⟩

end GLTwo

end LanglandsStatement.NilpotentSupportSanity

end
