import Canon.AlgebraicGeometry.Hitchin.Fibration
import Canon.NT.Witnesses.AlgebraicGeometry.Curve.Fermat
import Canon.NumberTheory.FunctionField.LocalField.Sanity
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.KrullDimension.PID

noncomputable section

universe u

open CategoryTheory Limits Order

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The degree of `n·[w]` is `n [κ(w) : k]` (weighted by the residue degree). -/
theorem AlgebraicCycle.degree_single [DecidableEq X] (π : X ⟶ Spec (.of k)) (w : X) (n : ℤ) :
    AlgebraicCycle.degree π (Function.locallyFinsuppWithin.single w n) =
      π.residueDegree w * n := by
  unfold AlgebraicCycle.degree
  rw [finsum_eq_single _ w (fun z hz => by
    simp only [Function.locallyFinsuppWithin.single_apply, hz, ↓reduceIte, mul_zero])]
  simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte]

private theorem ord_one' [IsIntegral X] [IsLocallyNoetherian X] (z : X) :
    Scheme.ord (1 : X.functionField) z = 0 := by
  have h := Scheme.ord_mul (x := z) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [one_mul] at h
  omega

/-- Every admissible `D` has `deg D > 2g`, `g = p_a(X)`. -/
theorem HitchinLineBundle.two_mul_genus_lt_degree [X.Over (Spec (.of k))] [IsIntegral X]
    [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    {v : X} {r N δ : ℕ}
    {δBad : AlgebraicCycle X ℤ → ℕ} (D : HitchinLineBundle k v r N δ δBad) :
    (2 * Scheme.arithmeticGenus k X : ℤ) <
      AlgebraicCycle.degree (X ↘ Spec (.of k)) D.divisor := by
  have h := D.degree_gt
  have h0 : (0 : ℤ) ≤ r * N := by positivity
  push_cast at h
  linarith

/-- For `r = N = 0`, `O_X(2(g + 1)·w)` with `w ≠ v` a closed point of positive residue degree is
admissible (once `δ < δ^bad(2(g + 1)·w)`). -/
theorem HitchinLineBundle.nonempty_two_points [X.Over (Spec (.of k))] [IsIntegral X]
    [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    [DecidableEq X] {v w : X}
    (hw : coheight w = 1) (hvw : v ≠ w) (hdeg : 0 < (X ↘ Spec (.of k)).residueDegree w)
    (δ : ℕ)
    (δBad : AlgebraicCycle X ℤ → ℕ) (hδ : δ < δBad (Function.locallyFinsuppWithin.single w
      (2 * ((Scheme.arithmeticGenus k X : ℤ) + 1)))) :
    Nonempty (HitchinLineBundle k v 0 0 δ δBad) :=
  ⟨{ divisor :=
       Function.locallyFinsuppWithin.single w (2 * ((Scheme.arithmeticGenus k X : ℤ) + 1))
     coheight_eq_one := fun z hz => by
       rw [Function.locallyFinsuppWithin.single_apply] at hz
       split_ifs at hz with h
       · exact h ▸ hw
       · exact absurd rfl hz
     exists_sqrt :=
      ⟨Function.locallyFinsuppWithin.single w ((Scheme.arithmeticGenus k X : ℤ) + 1),
       1, one_ne_zero, fun z => by
       rw [ord_one', Function.locallyFinsuppWithin.single_apply,
         Function.locallyFinsuppWithin.single_apply]
       split_ifs <;> ring⟩
     exists_section := ⟨1, one_ne_zero, fun z => by
       rw [ord_one', Function.locallyFinsuppWithin.single_apply]
       split_ifs <;> omega, by
       rw [ord_one', Function.locallyFinsuppWithin.single_apply, if_neg hvw]; rfl⟩
     degree_gt := by
       rw [AlgebraicCycle.degree_single]
       have h1 : (1 : ℤ) ≤ (X ↘ Spec (.of k)).residueDegree w := by exact_mod_cast hdeg
       push_cast
       nlinarith
     delta_lt := hδ }⟩

namespace Scheme.IdealSheafData

/-- The empty discrepancy divisor (`R = ⊤`) has local degree `0` everywhere. -/
theorem pullbackLocalDegree_top {C : Scheme.{u}} (aH : X ⟶ C) (v : X) :
    pullbackLocalDegree (⊤ : C.IdealSheafData) aH v = 0 := by
  unfold pullbackLocalDegree multiplicityAt
  rw [comap_top]
  refine le_antisymm (iSup₂_le fun U h => ?_) bot_le
  rw [ideal_top, Pi.top_apply, _root_.Ideal.map_top]
  exact le_of_eq (Module.length_eq_zero_iff.mpr (_root_.Ideal.Quotient.subsingleton_iff.mpr rfl))

/-- The whole space (`I = ⊥`) has multiplicity the length of the local ring `O_{X,v}`. -/
theorem multiplicityAt_bot (v : X) :
    multiplicityAt (⊥ : X.IdealSheafData) v =
      Module.length (X.presheaf.stalk v) (X.presheaf.stalk v) := by
  obtain ⟨U, hU, hvU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show v ∈ (⊤ : X.Opens) from trivial)
  have key : ∀ (U : X.affineOpens) (h : v ∈ U.1), Module.length (X.presheaf.stalk v)
      (X.presheaf.stalk v ⧸
        ((⊥ : X.IdealSheafData).ideal U).map (X.presheaf.germ U.1 v h).hom) =
      Module.length (X.presheaf.stalk v) (X.presheaf.stalk v) := fun U h =>
    (Submodule.quotEquivOfEqBot _ (by rw [ideal_bot]; exact _root_.Ideal.map_bot)).length_eq
  unfold multiplicityAt
  exact le_antisymm (iSup₂_le fun U h => (key U h).le)
    (le_iSup₂_of_le ⟨U, hU⟩ hvU (key _ _).ge)

end Scheme.IdealSheafData

/-- Over the empty curve there is no auxiliary group (`U` must be nonempty). -/
theorem AuxiliaryGroupScheme.isEmpty_of_isEmpty [IsEmpty X] (J : Over X) [GrpObj J] :
    IsEmpty (AuxiliaryGroupScheme J) :=
  ⟨fun A => A.opens_ne_bot (Subsingleton.elim _ _)⟩

/-- `J_a` itself, with `U = X`, is an auxiliary group when smooth, commutative, of finite type. -/
theorem AuxiliaryGroupScheme.nonempty_self [Nonempty X] (J : Over X) [GrpObj J] [IsCommMonObj J]
    [Smooth J.hom] [LocallyOfFiniteType J.hom] [QuasiCompact J.hom] :
    Nonempty (AuxiliaryGroupScheme J) :=
  ⟨{ grp := J
     smooth := inferInstance
     locallyOfFiniteType := inferInstance
     quasiCompact := inferInstance
     hom := 𝟙 J
     opens := ⊤
     opens_ne_bot := top_ne_bot
     isIso_restrict := inferInstance }⟩

end AlgebraicGeometry

namespace CategoryTheory

variable {L : Type*} [Field L] {C : Type*} [Category* C] [Preadditive C] [Linear L C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] {K : C}

/-- `e_κ ∘ ρ(γ) = κ(γ) e_κ`: `e_κ` projects onto the part where `Γ` acts by `κ`. -/
theorem comp_isotypicProjector (ρ : Γ →* Aut K) (κ : Γ →* Lˣ) (γ : Γ) :
    (ρ γ).hom ≫ isotypicProjector ρ κ = ((κ γ : Lˣ) : L) • isotypicProjector ρ κ := by
  have hmul : ∀ δ, (ρ γ).hom ≫ (ρ δ).hom = (ρ (δ * γ)).hom := fun δ => by
    rw [map_mul]; rfl
  simp only [isotypicProjector, Linear.comp_smul, Preadditive.comp_sum, hmul, Finset.smul_sum,
    smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => ?_
  have hs : ((κ γ : Lˣ) : L) * ((κ (δ * γ)⁻¹ : Lˣ) : L) = ((κ δ⁻¹ : Lˣ) : L) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight]
  congr 1
  rw [← hs]
  ring

/-- For the trivial action and `κ ≠ 1`, `e_κ = 0` (orthogonality of characters). -/
theorem isotypicProjector_one_of_ne_one (κ : Γ →* Lˣ) (hκ : κ ≠ 1) :
    isotypicProjector (1 : Γ →* Aut K) κ = 0 := by
  have h1 : ∀ γ : Γ, ((1 : Γ →* Aut K) γ).hom = 𝟙 K := fun _ => rfl
  have hf : (Units.coeHom L).comp κ ≠ 1 := fun h =>
    hκ (MonoidHom.ext fun γ => Units.ext (DFunLike.congr_fun h γ))
  have hsum : ∑ γ : Γ, ((κ γ⁻¹ : Lˣ) : L) = 0 := by
    rw [← sum_hom_units_eq_zero _ hf]
    exact Fintype.sum_equiv (Equiv.inv Γ) _ _ fun γ => rfl
  simp only [isotypicProjector, h1, ← Finset.sum_smul, hsum, zero_smul, smul_zero]

private theorem isotypicProjector_one_one [CharZero L] :
    isotypicProjector (1 : Γ →* Aut K) (1 : Γ →* Lˣ) = 𝟙 K := by
  have h1 : (1 : Aut K).hom = 𝟙 K := rfl
  have hc : (Fintype.card Γ : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold isotypicProjector
  simp only [h1, MonoidHom.one_apply, Units.val_one, one_smul, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul L, smul_smul, inv_mul_cancel₀ hc]

/-- In characteristic zero, the stable part of a trivial action is the whole object. -/
theorem isotypicImage_one_one [CharZero L] [HasImages C] :
    Nonempty (isotypicImage (1 : Γ →* Aut K) (1 : Γ →* Lˣ) ≅ K) := by
  have key : ∀ f : K ⟶ K, f = 𝟙 K → Nonempty (image f ≅ K) := by
    rintro f rfl
    exact ⟨imageMonoIsoSource (𝟙 K)⟩
  exact key _ isotypicProjector_one_one

/-- In characteristic zero `e_κ` is idempotent. -/
theorem isotypicProjector_comp_self [CharZero L] (ρ : Γ →* Aut K) (κ : Γ →* Lˣ) :
    isotypicProjector ρ κ ≫ isotypicProjector ρ κ = isotypicProjector ρ κ := by
  have hc : (Fintype.card Γ : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ γ : Γ, (((κ γ⁻¹ : Lˣ) : L) • (ρ γ).hom) ≫ isotypicProjector ρ κ =
      isotypicProjector ρ κ := fun γ => by
    rw [Linear.smul_comp, comp_isotypicProjector, smul_smul, ← Units.val_mul, ← map_mul,
      inv_mul_cancel, map_one, Units.val_one, one_smul]
  conv_lhs => enter [1]; rw [isotypicProjector]
  rw [Linear.smul_comp, Preadditive.sum_comp, Finset.sum_congr rfl fun γ _ => h1 γ,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul L, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

/-- In characteristic zero `K_κ` is a direct summand of `K`. -/
def isotypicImageRetract [CharZero L] [HasImages C] [HasEqualizers C] (ρ : Γ →* Aut K)
    (κ : Γ →* Lˣ) : Retract (isotypicImage ρ κ) K where
  i := image.ι (isotypicProjector ρ κ)
  r := factorThruImage (isotypicProjector ρ κ)
  retract := by
    change image.ι (isotypicProjector ρ κ) ≫ factorThruImage _ = 𝟙 (image (isotypicProjector ρ κ))
    rw [← cancel_epi (factorThruImage (isotypicProjector ρ κ)),
      ← cancel_mono (image.ι (isotypicProjector ρ κ))]
    simp [isotypicProjector_comp_self]

namespace Triangulated.TStructure

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C) [HasImages t.heart.FullSubcategory]

/-- In characteristic zero, for the trivial action, `K^n_{H,st}` is the `(-r)`-twist of the whole
of `ᵖH^{n-2r} F` (stable part of a trivial action everything). -/
theorem perverseStableSheaf_one [CharZero L] (tate : ℤ → C ⥤ C) (F : C) (r : ℕ) (n : ℤ) :
    Nonempty (t.perverseStableSheaf (L := L) tate F (fun _ => (1 : Γ →* Aut _)) r n ≅
      (tate (-(r : ℤ))).obj ((t.homology (n - 2 * r)).obj F).obj) := by
  obtain ⟨e⟩ := isotypicImage_one_one (L := L) (Γ := Γ) (K := (t.homology (n - 2 * r)).obj F)
  exact ⟨(tate (-(r : ℤ))).mapIso (t.heart.ι.mapIso e)⟩

/-- `K^n_{H,st}` is pure of weight `n` (§8.5.2), for any notion `P w` of purity of weight `w` that
passes to direct summands: if `ᵖH^m F` is pure of weight `m` for every `m`, and the twist `(m)`
lowers weights by `2m`. -/
theorem perverseStableSheaf_pure [CharZero L] [HasEqualizers t.heart.FullSubcategory]
    (P : ℤ → ObjectProperty C) [∀ w, (P w).IsStableUnderRetracts] {tate : ℤ → C ⥤ C}
    (htate : ∀ (m w : ℤ) (X : C), P w X → P (w - 2 * m) ((tate m).obj X)) {F : C}
    (hF : ∀ m : ℤ, P m ((t.homology m).obj F).obj)
    (ρ : ∀ n : ℤ, Γ →* Aut ((t.homology n).obj F)) (r : ℕ) (n : ℤ) :
    P n (t.perverseStableSheaf (L := L) tate F ρ r n) := by
  have h : P (n - 2 * r) (t.isotypicPerverseCohomology F (n - 2 * r) (ρ (n - 2 * r))
      (1 : Γ →* Lˣ)) :=
    (P _).prop_of_retract ((isotypicImageRetract (ρ (n - 2 * r)) 1).map t.heart.ι) (hF _)
  have h' := htate (-(r : ℤ)) _ _ h
  rwa [show n - 2 * (r : ℤ) - 2 * -(r : ℤ) = n by ring] at h'

end Triangulated.TStructure

end CategoryTheory

namespace AlgebraicGeometry.HitchinAffineLine

open CategoryTheory Order Polynomial

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev line : Scheme.{0} := Spec (.of ℚ[X])

/-- The rational point `t = a` of `𝔸¹_ℚ`, i.e. the prime `(t - a)`. -/
def pt (a : ℚ) : line :=
  ⟨Ideal.span {X - C a}, (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)⟩

theorem pt_isMaximal (a : ℚ) : (pt a).asIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)

theorem mem_pt_iff (a : ℚ) (p : ℚ[X]) : p ∈ (pt a).asIdeal ↔ p.IsRoot a := by
  change p ∈ Ideal.span {X - C a} ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot]

theorem pt_ne_pt {a b : ℚ} (h : a ≠ b) : pt a ≠ pt b := by
  intro e
  have : (X - C a) ∈ (pt b).asIdeal := e ▸ Ideal.subset_span rfl
  rw [mem_pt_iff] at this
  exact h (by simpa [sub_eq_zero, eq_comm] using this)

/-- The rational points of `𝔸¹_ℚ` have codimension one. -/
theorem coheight_pt (a : ℚ) : coheight (pt a) = 1 := by
  rw [← idealHeight_eq_coheight]
  have := pt_isMaximal a
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal (R := ℚ[X]) _ (Polynomial.not_isField ℚ)

/-- `κ(t = a)` is finite over `ℚ` for any `𝔸¹_ℚ → Spec ℚ` locally of finite type
(Jacobson). -/
theorem finite_residueFieldMap_pt (f : line ⟶ Spec (.of ℚ)) [LocallyOfFiniteType f] (a : ℚ) :
    (f.residueFieldMap (pt a)).hom.Finite := by
  have hv : IsClosed {pt a} :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (pt a)).mpr (pt_isMaximal a)
  rw [isClosed_singleton_iff_isClosedImmersion] at hv
  have h1 : IsFinite (line.fromSpecResidueField (pt a) ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at h1
  have h2 := IsFinite.of_comp (Spec.map (f.residueFieldMap (pt a)))
    (Scheme.fromSpecResidueField _ _)
  exact (IsFinite.SpecMap_iff _).mp h2

section Ga

open Limits
open scoped TensorProduct

/-- `ℚ[t][S] = Sym_{ℚ[t]}(ℚ[t])`, the coordinate ring of `𝔾_a` over `𝔸¹_ℚ`. -/
abbrev gaAlg : Type := SymmetricAlgebra ℚ[X] ℚ[X]

/-- `𝔾_a = Spec ℚ[t][S]` over `𝔸¹_ℚ`. -/
abbrev ga : Over line := (Spec (.of gaAlg)).asOver line

/-- `ℚ[t][S] ≅ ℚ[t][S]` as a polynomial ring in one variable. -/
def gaEquiv : gaAlg ≃ₐ[ℚ[X]] MvPolynomial Unit ℚ[X] :=
  SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit ℚ[X])

instance : Algebra.Smooth ℚ[X] gaAlg where
  formallySmooth := .of_equiv gaEquiv.symm
  finitePresentation := .equiv gaEquiv.symm

instance : Smooth ga.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] gaAlg)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance : LocallyOfFiniteType ga.hom := by
  change LocallyOfFiniteType (Spec (.of gaAlg) ↘ line)
  infer_instance

instance : QuasiCompact ga.hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] gaAlg)))
  infer_instance

/-- `S ↦ tS` on `ℚ[t][S]`. -/
def scaleAlgHom : gaAlg →ₐ[ℚ[X]] gaAlg :=
  SymmetricAlgebra.lift
    (SymmetricAlgebra.ι ℚ[X] ℚ[X] ∘ₗ LinearMap.mulLeft ℚ[X] (X : ℚ[X]))

lemma scaleAlgHom_ι (x : ℚ[X]) :
    scaleAlgHom (SymmetricAlgebra.ι _ _ x) = SymmetricAlgebra.ι ℚ[X] ℚ[X] (X * x) := by
  simp only [scaleAlgHom, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply]

/-- `S ↦ tS` is a map of bialgebras (`S` primitive). -/
def scaleBialgHom : gaAlg →ₐc[ℚ[X]] gaAlg :=
  BialgHom.ofAlgHom scaleAlgHom
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by
      simp only [SymmetricAlgebra.counitAlgHom_eq, LinearMap.coe_comp, LinearMap.coe_coe,
          AlgHom.coe_comp, Function.comp_apply, scaleAlgHom_ι, SymmetricAlgebra.algebraMapInv_ι]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by simp only [LinearMap.coe_comp,
        LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply,
        SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul, scaleAlgHom_ι,
        map_one]))

/-- `𝔾_a → 𝔾_a`, `T ↦ tS`. -/
def gaHom : ga ⟶ ga := (Spec.map (CommRingCat.ofHom scaleAlgHom.toRingHom)).asOver line

instance : IsMonHom gaHom :=
  inferInstanceAs
    (IsMonHom ((bialgSpec (.of ℚ[X])).map (CommBialgCat.ofHom scaleBialgHom).op).hom)

abbrev Rt : Type := Localization.Away (X : ℚ[X])

lemma tmul_invSelf (x : ℚ[X]) :
    SymmetricAlgebra.ι ℚ[X] ℚ[X] (X * x) ⊗ₜ[ℚ[X]]
      (IsLocalization.Away.invSelf (S := Rt) (X : ℚ[X])) =
      SymmetricAlgebra.ι ℚ[X] ℚ[X] x ⊗ₜ[ℚ[X]] (1 : Rt) := by
  rw [← smul_eq_mul, map_smul, TensorProduct.smul_tmul, Algebra.smul_def,
    IsLocalization.Away.mul_invSelf]

/-- `S ↦ t⁻¹ S` on `ℚ[t][S] ⊗ ℚ[t, t⁻¹]`. -/
def scaleInv : gaAlg ⊗[ℚ[X]] Rt →ₐ[ℚ[X]] gaAlg ⊗[ℚ[X]] Rt :=
  Algebra.TensorProduct.lift (SymmetricAlgebra.lift
    ((TensorProduct.mk ℚ[X] gaAlg Rt).flip (IsLocalization.Away.invSelf (X : ℚ[X])) ∘ₗ
      SymmetricAlgebra.ι ℚ[X] ℚ[X])) Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)

/-- The base change of `S ↦ tS` to `ℚ[t, t⁻¹]`, an isomorphism. -/
def scaleEquiv : gaAlg ⊗[ℚ[X]] Rt ≃ₐ[ℚ[X]] gaAlg ⊗[ℚ[X]] Rt :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.map scaleAlgHom (AlgHom.id ℚ[X] Rt)) scaleInv
    (by
      refine Algebra.TensorProduct.ext ?_
        ((IsLocalization.algHom_subsingleton (Submonoid.powers (X : ℚ[X]))).elim _ _)
      ext
      simpa only [scaleInv, LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp,
          Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.lift_tmul, SymmetricAlgebra.lift_ι_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.map_tmul,
          scaleAlgHom_ι, AlgHom.coe_id, id_eq, AlgHom.id_comp] using tmul_invSelf 1)
    (by
      refine Algebra.TensorProduct.ext ?_
        ((IsLocalization.algHom_subsingleton (Submonoid.powers (X : ℚ[X]))).elim _ _)
      ext
      simpa only [scaleInv, LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp,
          Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.map_tmul, scaleAlgHom_ι, mul_one, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lift_tmul, SymmetricAlgebra.lift_ι_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, AlgHom.id_comp] using tmul_invSelf 1)

/-- `𝔸¹_ℚ − {0} = Spec ℚ[t, t⁻¹] → 𝔸¹_ℚ`. -/
abbrev gRt : Spec (.of Rt) ⟶ line := Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] Rt))

/-- `𝔾_a → 𝔸¹_ℚ` as `Spec` of the structure map. -/
abbrev gGa : Spec (.of gaAlg) ⟶ line := Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] gaAlg))

theorem isIso_baseChange : IsIso ((Over.pullback gRt).map gaHom) := by
  refine (isIso_iff_of_reflects_iso _ (Over.forget _)).mp ?_
  have key : ((Over.pullback gRt).map gaHom).left = (pullbackSpecIso ℚ[X] gaAlg Rt).hom ≫
      Spec.map (CommRingCat.ofHom scaleEquiv.toRingEquiv.toRingHom) ≫
        (pullbackSpecIso ℚ[X] gaAlg Rt).inv := by
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, pullback.lift_fst]
      show pullback.fst gGa gRt ≫ Spec.map (CommRingCat.ofHom scaleAlgHom.toRingHom) =
        _ ≫ pullback.fst gGa gRt
      rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← pullbackSpecIso_hom_fst]
      simp only [Category.assoc, ← Spec.map_comp]
      congr 2
    · simp only [Over.pullback_map_left, pullback.lift_snd]
      show pullback.snd gGa gRt = _ ≫ pullback.snd gGa gRt
      rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← pullbackSpecIso_hom_snd]
      simp only [← Spec.map_comp]
      congr 2
      ext x
      simp only [ConcreteCategory.hom_ofHom, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, scaleEquiv, RingEquiv.toRingHom_eq_coe,
          AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp, RingHom.coe_comp,
          Function.comp_apply, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul, map_one,
          AlgHom.coe_id, id_eq]
  rw [Over.forget_map, key]
  refine IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' ?_ (Iso.isIso_inv _))
  refine ⟨⟨Spec.map (CommRingCat.ofHom scaleEquiv.symm.toRingEquiv.toRingHom), ?_, ?_⟩⟩ <;>
  · rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => by simp only [AlgEquiv.symm_toRingEquiv,
        RingEquiv.symm_mk, AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp,
        ConcreteCategory.hom_ofHom, RingHom.coe_comp, RingHom.coe_coe, RingEquiv.coe_mk,
        EquivLike.coe_coe, Function.comp_apply, AlgEquiv.apply_symm_apply, CommRingCat.hom_id,
        RingHom.id_apply, AlgEquiv.symm_apply_apply])

theorem isIso_restrict :
    IsIso ((Over.pullback (Scheme.Opens.ι (X := Spec (.of ℚ[X]))
      (PrimeSpectrum.basicOpen (R := CommRingCat.of ℚ[X]) X))).map gaHom) := by
  erw [← basicOpenIsoSpecAway_hom_SpecMap]
  rw [NatIso.isIso_map_iff (Over.pullbackComp _ _),
    Functor.comp_map]
  have := isIso_baseChange
  infer_instance

end Ga

end AlgebraicGeometry.HitchinAffineLine

namespace AlgebraicGeometry.HitchinProjectiveLine

open CategoryTheory Order HitchinAffineLine NT.Witnesses.AlgebraicGeometry.Curve.Fermat

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]`. -/
abbrev P1 : Scheme.{0} := projectiveLine ℚ

instance : P1.Over (Spec (.of ℚ)) := ⟨projectiveLineHom ℚ⟩

instance : IsProper (P1 ↘ Spec (.of ℚ)) := inferInstanceAs (IsProper (projectiveLineHom ℚ))

instance : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℚ)) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (ProjectiveLineModel.projectiveLineHom ℚ))

instance : IsLocallyNoetherian P1 := LocallyOfFiniteType.isLocallyNoetherian (P1 ↘ Spec (.of ℚ))

section GeometricallyConnected

open scoped TensorProduct

variable (F : Type u) [Field F]

/-- `F[t]` is geometrically connected over `F`: `F[t] ⊗_F K ≅ K[t]` is a domain. -/
theorem geometricallyConnected_polynomial :
    GeometricallyConnected
      (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial Unit F)))) := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : MvPolynomial Unit F ⊗[F] K ≃ₐ[F] MvPolynomial Unit K :=
    (Algebra.TensorProduct.comm F _ _).trans
      ((MvPolynomial.algebraTensorAlgEquiv F K).restrictScalars F)
  have : IsDomain (MvPolynomial Unit F ⊗[F] K) := MulEquiv.isDomain _ e.toMulEquiv
  have : ConnectedSpace (Spec (.of (MvPolynomial Unit F ⊗[F] K))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum _))
  exact ObjectProperty.prop_of_iso (fun X : Scheme.{u} ↦ ConnectedSpace X)
    (pullbackSpecIso F _ K).symm this

/-- The generic point of `ℙ¹_F` lies in both charts `D₊(X₀)` and `D₊(X₁)`. -/
theorem genericPt_mem_range_chart (i : Fin 2) :
    (genericPt F : projectiveLine F) ∈ Set.range (chart F i) := by
  have : (genericPt F : projectiveLine F) ∈ Proj.basicOpen (grading F) (MvPolynomial.X i) := by
    show MvPolynomial.X i ∉ (genericPt F).asHomogeneousIdeal
    intro h
    change MvPolynomial.X i ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact MvPolynomial.X_ne_zero _ h
  rw [← Proj.opensRange_awayι _ _ (X_mem F i) one_pos] at this
  exact this

/-- `ℙ¹_F` is geometrically connected over `F`: after any base change to a field `K` it is the
union of the two connected charts `K[t]`, which meet over the generic point of `ℙ¹_F`. -/
theorem geometricallyConnected_projectiveLineHom :
    GeometricallyConnected (projectiveLineHom F) := by
  rw [geometricallyConnected_iff]
  intro K _ g Y fst snd h
  have hi (i : Fin 2) : GeometricallyConnected (chart F i ≫ projectiveLineHom F) := by
    have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [chart_comp']
    exact MorphismProperty.RespectsIso.precomp _ _ _ (geometricallyConnected_polynomial F)
  have hc (i : Fin 2) : _root_.IsConnected (Set.range (pullback.snd (chart F i) fst)) := by
    have : ConnectedSpace ↥(Limits.pullback (chart F i) fst) :=
      (hi i).geometrically_connectedSpace g _ _ ((IsPullback.of_hasPullback _ _).paste_vert h)
    exact isConnected_range (pullback.snd (chart F i) fst).continuous
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := projectiveLineHom F)
    (g := g) (genericPt F) (Nonempty.some (inferInstance : Nonempty (Spec (.of K))))
    (Subsingleton.elim _ _)
  have hy : fst (h.isoPullback.inv z) = genericPt F := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz]
  have hmem (i : Fin 2) : h.isoPullback.inv z ∈ Set.range (pullback.snd (chart F i) fst) := by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, hy]
    exact genericPt_mem_range_chart F i
  have hU : Set.range (pullback.snd (chart F 0) fst) ∪
      Set.range (pullback.snd (chart F 1) fst) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨i, w, hw⟩ := exists_chart F (fst y)
    rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd]
    fin_cases i
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨w, hw⟩
  rw [connectedSpace_iff_univ, ← hU]
  exact (hc 0).union ⟨_, hmem 0, hmem 1⟩ (hc 1)

end GeometricallyConnected

instance : GeometricallyConnected (P1 ↘ Spec (.of ℚ)) :=
  geometricallyConnected_projectiveLineHom ℚ

/-- `ℚ[t] ≅ (ℚ[X₀, X₁]_{X₀})₀`, `t ↦ X₁/X₀`. -/
def chartRingEquiv :
    Polynomial ℚ ≃+* HomogeneousLocalization.Away (grading ℚ) (MvPolynomial.X 0) :=
  (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.toRingEquiv.trans (chartEquiv (F := ℚ) 0)

/-- The chart `𝔸¹_ℚ ≅ D₊(X₀) ⊆ ℙ¹_ℚ`. -/
def lineChart : line ⟶ P1 := Spec.map chartRingEquiv.toCommRingCatIso.inv ≫ chart ℚ 0

instance : IsOpenImmersion lineChart := by unfold lineChart; infer_instance

/-- The point `t = a` of the chart `D₊(X₀)` of `ℙ¹_ℚ`. -/
def ptP (a : ℚ) : P1 := lineChart (pt a)

theorem coheight_ptP (a : ℚ) : coheight (ptP a) = 1 := by
  rw [ptP, coheight_eq_of_isOpenImmersion]
  exact coheight_pt a

theorem ptP_ne_ptP {a b : ℚ} (h : a ≠ b) : ptP a ≠ ptP b :=
  fun e => pt_ne_pt h (lineChart.isOpenEmbedding.injective e)

/-- `[κ(t = a) : ℚ] ≥ 1` on `ℙ¹_ℚ`: `κ(t = a)` is that of `𝔸¹_ℚ`, finite
over `ℚ`. -/
theorem residueDegree_ptP_pos (a : ℚ) : 0 < (P1 ↘ Spec (.of ℚ)).residueDegree (ptP a) := by
  show 0 < (P1 ↘ Spec (.of ℚ)).residueDegree (lineChart (pt a))
  have h3 := finite_residueFieldMap_pt (lineChart ≫ (P1 ↘ Spec (.of ℚ))) a
  rw [Scheme.residueFieldMap_comp] at h3
  have h4 : ((P1 ↘ Spec (.of ℚ)).residueFieldMap (lineChart (pt a))).hom.Finite := by
    have e : ((P1 ↘ Spec (.of ℚ)).residueFieldMap (lineChart (pt a))).hom =
        (inv (lineChart.residueFieldMap (pt a))).hom.comp
          ((P1 ↘ Spec (.of ℚ)).residueFieldMap (lineChart (pt a)) ≫
            lineChart.residueFieldMap (pt a)).hom := by
      rw [← CommRingCat.hom_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [e]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (asIso (inv (lineChart.residueFieldMap (pt a)))).commRingCatIsoToRingEquiv.surjective) h3
  let _ := ((P1 ↘ Spec (.of ℚ)).residueFieldMap (lineChart (pt a))).hom.toAlgebra
  have : Module.Finite ((Spec (.of ℚ)).residueField ((P1 ↘ Spec (.of ℚ)) (lineChart (pt a))))
    (P1.residueField (lineChart (pt a))) := h4
  exact Module.finrank_pos

/-- The arithmetic genus `g = p_a(ℙ¹_ℚ)` (`0`; not computed here). -/
abbrev genus : ℕ := Scheme.arithmeticGenus ℚ P1

open Classical in
/-- `δ^bad(E) = deg E`, a bound growing with `deg D` as in §5.7.2. -/
def deltaBad (E : AlgebraicCycle P1 ℤ) : ℕ :=
  (AlgebraicCycle.degree (P1 ↘ Spec (.of ℚ)) E).toNat

end AlgebraicGeometry.HitchinProjectiveLine

namespace AlgebraicGeometry

open HitchinAffineLine

open HitchinProjectiveLine in
open Classical in
/-- The Hitchin line bundle `D = O(2m·[t = 1]) = O(m·[t = 1])^{⊗2}` on the proper smooth
geometrically connected curve `ℙ¹_ℚ` at `v = [t = 0]`: rank `r = 2`, `N = 1`,
`m = rN + g + 1 = g + 3` with `g = p_a(ℙ¹_ℚ)`, `δ_H(a_H) = 1`, `δ^bad(E) = deg E`; its
section `1` does not vanish at `v`, and `deg D ≥ 2m > rN + 2g`. -/
def HitchinLineBundle.projectiveLine : HitchinLineBundle ℚ (ptP 0) 2 1 1 deltaBad where
  divisor := Function.locallyFinsuppWithin.single (ptP 1) (2 * ((genus : ℤ) + 3))
  coheight_eq_one z hz := by
    rw [Function.locallyFinsuppWithin.single_apply] at hz
    split_ifs at hz with h
    · exact h ▸ coheight_ptP 1
    · exact absurd rfl hz
  exists_sqrt := ⟨Function.locallyFinsuppWithin.single (ptP 1) ((genus : ℤ) + 3), 1,
    one_ne_zero, fun z => by
      rw [ord_one', Function.locallyFinsuppWithin.single_apply,
        Function.locallyFinsuppWithin.single_apply]
      split_ifs <;> ring⟩
  exists_section := ⟨1, one_ne_zero, fun z => by
    rw [ord_one', Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> omega, by
    rw [ord_one', Function.locallyFinsuppWithin.single_apply, if_neg (ptP_ne_ptP zero_ne_one)]
    rfl⟩
  degree_gt := by
    have h1 : (1 : ℤ) ≤ (P1 ↘ Spec (.of ℚ)).residueDegree (ptP 1) := by
      exact_mod_cast residueDegree_ptP_pos 1
    rw [AlgebraicCycle.degree_single]
    push_cast
    nlinarith
  delta_lt := by
    have h1 : (1 : ℤ) ≤ (P1 ↘ Spec (.of ℚ)).residueDegree (ptP 1) := by
      exact_mod_cast residueDegree_ptP_pos 1
    rw [deltaBad, AlgebraicCycle.degree_single, Int.lt_toNat]
    push_cast
    nlinarith

open Polynomial in
/-- `J̆_a = J_a = 𝔾_a = Spec ℚ[t][S]` over `𝔸¹_ℚ`, with `J̆_a → J_a` the homomorphism
`T ↦ tS`: not an isomorphism (at `t = 0` it is zero), but one over
`U = 𝔸¹_ℚ − {0} = D(t)`;
at `v = (t)`, `J̆_a(O_v) = O_v → J_a(O_v)` has image the compact open subgroup `t O_v`. -/
def AuxiliaryGroupScheme.ga : AuxiliaryGroupScheme HitchinAffineLine.ga where
  grp := HitchinAffineLine.ga
  smooth := inferInstance
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  hom := gaHom
  opens := PrimeSpectrum.basicOpen (R := CommRingCat.of ℚ[X]) X
  opens_ne_bot h := X_ne_zero ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp h).eq_zero
  isIso_restrict := HitchinAffineLine.isIso_restrict

end AlgebraicGeometry

