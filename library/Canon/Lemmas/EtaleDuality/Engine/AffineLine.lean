import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed
import Canon.Lemmas.EtaleDuality.Engine.UnitPull
import Canon.Lemmas.EtaleDuality.Engine.Vanishing
import Canon.Lemmas.EtaleDuality.SectionUnit
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The affine line over a geometric point

Let `κ` be a finite field of characteristic `ℓ`, and let `Ω` be a separably closed field over an
algebraically closed field in which `ℓ` is invertible. Then every complex `K` of étale sheaves of
vector spaces over `κ` on `Ω` is the derived direct image `h_* h^* K`, where `h` is the projection
of the affine line over `Ω` (`EtaleDuality.isIso_unit_affineSpace_of_isSepClosed`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial TensorProduct
open StatementNotions StatementNotions.EtaleCohomology

noncomputable section

/-- The line over a strictly local ring has no torsion cohomology. -/
theorem StatementNotions.EtaleCohomology.UnitsResolution.isTorsionAcyclic_tensor_polynomial
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    (J : UnitsResolution.{u, u} k) {N : ℕ} (hN : (N : k) ≠ 0) (B : Type u) [CommRing B]
    [Algebra A B] [HasEtaleSections B] :
    (J.restrictScalars A).IsTorsionAcyclic N (B ⊗[A] A[X]) := by
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' rfl
  have h₁ : (J.restrictScalars A).IsTorsionEquiv N (CAlgHom : B →ₐ[A] B[X]) :=
    FlasqueComplex.isTorsionEquiv_restrictScalars_iff.2 (J.isTorsionEquiv_CAlgHom hN B)
  have h₂ := (FlasqueComplex.isTorsionEquiv_algEquiv (polyEquivTensor A B)).comp h₁
  exact fun n x hx hdx ↦ h₂.isTorsionBoundary (fun y ↦
    (J.restrictScalars A).isTorsionAcyclic_of_hasEtaleSections (fun h ↦ hN (by simp [h]))
      (by simpa using hN.isUnit.map (algebraMap k B)) n y) hx hdx

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] [Finite κ] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) κ]

/-- The sheaf of the maps to the units has no higher direct images along the projection of a
line. -/
theorem isPushAcyclic_polynomial {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    (A : Type u) [CommRing A] [Algebra k A] :
    IsPushAcyclic (EtaleSheaf.pull κ (specMap A A[X])) (affineFreeSheaves κ _) 0
      (unitSheaf κ (Spec (.of A[X]))) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  exact isPushAcyclic_unitSheaf κ (by simpa using hℓ.isUnit.map (algebraMap k A))
    (J.restrictScalars A) fun n B _ _ hB ↦
      have := hB.hasEtaleSections
      J.isTorsionAcyclic_tensor_polynomial hℓ B n

omit [Finite κ] in
/-- The additive maps to the units of a reduced ring are those to the units of the polynomials. -/
theorem isIso_unitFunctor_map_C (R : Type u) [CommRing R] [IsReduced R] :
    IsIso ((unitFunctor κ).map (CommRingCat.ofHom (C : R →+* R[X]))) := by
  let φ : Additive Rˣ →+ Additive R[X]ˣ :=
    MonoidHom.toAdditive (Units.map ((C : R →+* R[X]) : R →* R[X]))
  have hφ : Function.Injective φ := Units.map_injective C_injective
  have hφ' (u : Additive R[X]ˣ) : ∃ a, φ a = u := by
    obtain ⟨h, h'⟩ := isUnit_iff_coeff_isUnit_isNilpotent.1 u.toMul.isUnit
    refine ⟨.ofMul h.unit, congrArg Additive.ofMul (Units.ext (Polynomial.ext fun n ↦ ?_))⟩
    obtain rfl | hn := eq_or_ne n 0
    · exact coeff_C_zero
    · exact (coeff_C_of_ne_zero hn).trans (h' n hn).eq_zero.symm
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ HomModule.ext fun a ↦ hφ
    (congrArg (fun z : HomModule κ (Additive R[X]ˣ) ↦ z a) h), fun x ↦
      HomModule.exists_map_eq hφ x fun a ↦ hφ' _⟩

/-- A functor inverts the map of global sections of a morphism of affine schemes if it inverts the
map of rings. -/
theorem isIso_map_Γ {D : Type*} [Category* D] (F : CommRingCat.{u} ⥤ D) {R S : CommRingCat.{u}}
    {φ : R ⟶ S} [IsIso (F.map φ)] {Z : Scheme.{u}} {i : Z ⟶ Spec S} [IsIso i] {g : Z ⟶ Spec R}
    (h : i ≫ Spec.map φ = g) : IsIso (F.map (Scheme.Γ.map g.op)) := by
  have : IsIso (F.map (Scheme.Γ.map (Spec.map φ).op)) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight Scheme.SpecΓIdentity F) φ).2 ‹_›
  rw [← h, op_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

omit [Finite κ] in
/-- The maps to the units of an étale scheme over a field and of the line over it are the same. -/
theorem isIso_unitFunctor_map_pullback (K : Type u) [Field K] (V : (Spec (.of K)).AffineEtale) :
    IsIso ((unitFunctor κ).map (Scheme.Γ.map (pullback.fst V.hom (specMap K K[X])).op)) := by
  let := functionAlgebra (𝟙 _) V
  let R := AffineEtale.ring V
  have := etale_functionAlgebra V
  have : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field K R
  have := isIso_unitFunctor_map_C κ R
  let e := (polyEquivTensor K R).toRingEquiv.toCommRingCatIso
  let φ : R ⟶ .of (R ⊗[K] K[X]) := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have hφ : φ = CommRingCat.ofHom C ≫ e.hom := by
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    exact ((polyEquivTensor_apply K R _).trans (eval₂_C _ _)).symm
  have : IsIso ((unitFunctor κ).map φ) := by
    rw [hφ, Functor.map_comp]
    infer_instance
  exact isIso_map_Γ _ (isPullback_tensorRing K[X] V).isoPullback_inv_fst

omit [Finite κ] in
/-- The restriction of the maps to the units from a field to the line over it is an isomorphism. -/
theorem isIso_unitRestriction (K : Type u) [Field K] :
    IsIso (unitRestriction κ (specMap K K[X])) := by
  let G := (Scheme.AffineEtale.sheafEquiv (Spec (.of K)) (ModuleCat.{u} κ)).inverse ⋙
    sheafToPresheaf _ _
  have (V : (Spec (.of K)).AffineEtaleᵒᵖ) :
      IsIso ((G.map (unitRestriction κ (specMap K K[X]))).app V) :=
    isIso_unitFunctor_map_pullback κ K V.unop
  have := NatIso.isIso_of_isIso_app (G.map (unitRestriction κ (specMap K K[X])))
  exact isIso_of_reflects_iso _ G

/-- The free sheaves on affine étale schemes over a noetherian scheme are noetherian. -/
theorem affineFreeSheaves_le (X : Scheme.{u}) [IsLocallyNoetherian X] :
    affineFreeSheaves κ X ≤ isNoetherianObject := by
  rintro _ ⟨V⟩
  have : CompactSpace ((Scheme.AffineEtale.Spec X).obj V).left :=
    inferInstanceAs (CompactSpace (Spec (AffineEtale.ring V)))
  exact isNoetherianObject.prop_of_is _

/-- The sheaf of the maps to the units on a field over `k` is the derived direct image of its
inverse image on the line. -/
theorem unitProperty_line {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    (K : Type u) [Field K] [Algebra k K] :
    unitProperty (specMap K K[X]) (affineFreeSheaves κ _) (unitSheaf κ (Spec (.of K))) := by
  let adj := EtaleSheaf.pullPushAdj κ (specMap K K[X])
  let ν := (adj.homEquiv _ _).symm (unitRestriction κ (specMap K K[X]))
  have : IsIso ν := isIso_homEquiv_symm_unitRestriction κ hℓ (specMap k K) _
  refine ⟨(isPushAcyclic_polynomial κ hℓ K).of_iso (asIso ν).symm, ?_⟩
  have h : adj.unit.app _ ≫ (EtaleSheaf.push κ _).map ν = unitRestriction κ (specMap K K[X]) :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have := isIso_unitRestriction κ K
  rw [← h] at this
  exact IsIso.of_isIso_comp_right _ ((EtaleSheaf.push κ _).map ν)

omit [Finite κ] in
/-- Complexes that are the direct images of their inverse images along a morphism have this property
for isomorphic morphisms. -/
theorem isIso_unit_app_of_isIso {X Y Z : Scheme.{u}} {f : Y ⟶ X} {f' : Z ⟶ X} {i : Z ⟶ Y} [IsIso i]
    (h : i ≫ f = f') (hf : ∀ N, IsIso ((EtaleComplex.pullPushAdj κ f).unit.app N))
    (N : EtaleComplex κ X) : IsIso ((EtaleComplex.pullPushAdj κ f').unit.app N) := by
  have sq : IsPullback i f' f (𝟙 X) := .of_horiz_isIso ⟨by rw [h, Category.comp_id]⟩
  have := EtaleComplex.isIso_baseChange_of_etale sq ((EtaleComplex.pull κ f).obj N)
  have := (EtaleComplex.isIso_map_unit_iff sq.w N).1 inferInstance
  let e := ((EtaleComplex.pullPushAdj κ (𝟙 X)).ofNatIsoRight
    (EtaleComplex.pushId κ)).leftAdjointUniq Adjunction.id
  exact (NatTrans.isIso_app_iff_of_iso _ (e.app N)).1 this

/-- The affine line over a ring is the spectrum of its polynomials. -/
theorem exists_affineSpace_iso (R : Type u) [CommRing R] :
    ∃ i : 𝔸(PUnit.{u + 1}; Spec (.of R)) ⟶ Spec (.of R[X]), IsIso i ∧
      i ≫ specMap R R[X] = 𝔸(PUnit.{u + 1}; Spec (.of R)) ↘ Spec (.of R) := by
  let e := (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}).symm
  refine ⟨(AffineSpace.SpecIso PUnit.{u + 1} (.of R)).hom ≫
    Spec.map e.toRingEquiv.toCommRingCatIso.hom, inferInstance, ?_⟩
  rw [Category.assoc, ← Spec.map_comp, ← Iso.eq_inv_comp, AffineSpace.SpecIso_inv_over]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
  exact e.commutes r

/-- The sheaf of the maps to the units on a nonempty scheme over `k` is not zero. -/
theorem not_isZero_unitSheaf [Nontrivial κ] {k : Type u} [Field k] [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}} [Nonempty X] (p : X ⟶ Spec (.of k)) :
    ¬ IsZero (unitSheaf κ X) := by
  intro h
  have : NeZero ((Monoid.exponent (Multiplicative κ) : ℕ) : k) := by
    have : CharP κ ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) κ).injective ℓ
    obtain ⟨m, hm⟩ := Monoid.exponent_dvd_of_forall_pow_eq_one (G := Multiplicative κ) (n := ℓ)
      fun a ↦ Multiplicative.toAdd.injective (by simp)
    exact ⟨fun h ↦ hℓ (by rw [hm, Nat.cast_mul, h, zero_mul])⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative κ) k
    (a := .ofAdd 1) (ofAdd_eq_one.not.2 one_ne_zero)
  let x : HomModule κ (Additive kˣ) := MonoidHom.toAdditiveRight φ
  have h₁ := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj
    (op (Scheme.Etale.mk (𝟙 X)))).map_isZero h
  have : Subsingleton (HomModule κ (Additive Γ(X, ⊤)ˣ)) := ModuleCat.subsingleton_of_isZero h₁
  have h₂ : x = 0 := injective_unitConst κ p (Subsingleton.elim (α := HomModule κ _) _ _)
  exact hφ (congrArg Additive.toMul congr($h₂ 1))

/-- Every complex on a separably closed field over `k` is the direct image of its inverse image on
the affine line. -/
theorem isIso_unit_affineSpace_of_isSepClosed {κ : Type u} [Field κ] [Finite κ]
    [Algebra (ZMod ℓ) κ] {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {K : Type u}
    [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Spec (.of k))
    (N : EtaleComplex κ (Spec (.of K))) : IsIso ((EtaleComplex.pullPushAdj κ
      (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K))).unit.app N) := by
  let : Algebra k K := (Spec.preimage s).hom.toAlgebra
  obtain ⟨i, _, hi⟩ := exists_affineSpace_iso K
  refine isIso_unit_app_of_isIso κ hi (fun N ↦ ?_) N
  refine isIso_unit_app _ _ isSeparating_affineFreeSheaves (fun I _ ↦ ?_) N
  obtain ⟨J, ⟨r⟩⟩ := exists_retract_sigma_of_isSepClosed (not_isZero_unitSheaf κ hℓ s) I
  exact unitProperty_of_retract _ _ r (unitProperty_sigma _ _ (affineFreeSheaves_le κ _) fun _ ↦
    unitProperty_line κ hℓ K)

end EtaleDuality
