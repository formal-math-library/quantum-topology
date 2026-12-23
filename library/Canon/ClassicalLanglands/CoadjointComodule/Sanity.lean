import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.ClassicalLanglands.CoadjointComodule
import Canon.ClassicalLanglands.Representation.Regular.Sanity
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.NilpotentAtPoint
import Canon.Lemmas.FurtherNotions.CoadjointInvariants
import Canon.Lemmas.FurtherNotions.CoadjointNilpotents
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the coadjoint representation and its nilpotent vectors

A point `g` moves a functional `φ` to `ξ ↦ φ (Ad g⁻¹ ξ)`.  For a commutative group the
representation is trivial and zero is the only nilpotent vector.  For `SL₂` over any field the
functional reading the upper entry is nilpotent and the one reading the first diagonal entry is not;
in characteristic zero the nilpotent vectors are the zeros of the quadratic Casimir.  The nilpotent
vectors are those that the Chevalley map to the spectrum of `(Sym 𝔤)ᴳ` sends to the point `0`.  Over
an algebraically closed field of characteristic zero the points of the group tell which polynomials
are invariant, and for a connected reductive group the nilpotent vectors are the maps to the dual of
the Lie algebra that hit the image of the nilpotent elements.
-/

noncomputable section

open TensorProduct Coalgebra WithConv

universe u w

namespace HopfAlgebra.CoadjointComoduleSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A point moves a functional by the transpose of the adjoint action of its inverse. -/
theorem coadjointComodule_point (g : WithConv (H →ₐ[k] k))
    (φ : Module.Dual k (PointDerivation k H)) (ξ : PointDerivation k H) :
    (show Module.Dual k (PointDerivation k H) from
        FDComod.act g.ofConv.toLinearMap (coadjointComodule k H) φ) ξ =
      φ (lieAdjointRepresentation k H g⁻¹ ξ) :=
  (RegularRepresentationTests.dual_apply_point (adjointComodule k H) g.ofConv.toLinearMap φ
    ξ).trans (congrArg φ (AdjointComoduleSanity.adjointComodule_point g⁻¹ ξ))

/-- The pairing with the Lie algebra is invariant. -/
theorem coadjointComodule_pairing (g : WithConv (H →ₐ[k] k))
    (φ : Module.Dual k (PointDerivation k H)) (ξ : PointDerivation k H) :
    (show Module.Dual k (PointDerivation k H) from
        FDComod.act g.ofConv.toLinearMap (coadjointComodule k H) φ)
      (lieAdjointRepresentation k H g ξ) = φ ξ := by
  rw [coadjointComodule_point, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

omit [Algebra.FiniteType k H] in
/-- The dual of a trivial representation is trivial. -/
theorem dualCoact_of_trivial (M : FDComod k H) (h : ∀ v, M.coact v = v ⊗ₜ[k] (1 : H))
    (φ : Module.Dual k M) : FDComod.dualCoact M φ = φ ⊗ₜ[k] (1 : H) := by
  refine (LinearEquiv.symm_apply_eq (dualTensorHomEquiv k M H)).2 (LinearMap.ext fun v => ?_)
  change HopfAlgebra.antipode k (TensorProduct.lid k H (φ.rTensor H (M.coact v))) = _
  simp [h]

omit [Algebra.FiniteType k H] in
/-- A point fixes a vector with trivial coaction. -/
theorem act_of_coact_trivial (M : FDComod k H) (g : H →ₐ[k] k) (v : M)
    (h : M.coact v = v ⊗ₜ[k] (1 : H)) : FDComod.act g.toLinearMap M v = v := by
  simp [FDComod.act_apply, h]

/-- For a commutative group the coadjoint representation is trivial. -/
theorem coadjointComodule_cocommutative [IsCocomm k H]
    (φ : Module.Dual k (PointDerivation k H)) :
    (coadjointComodule k H).coact φ = φ ⊗ₜ[k] (1 : H) :=
  dualCoact_of_trivial (adjointComodule k H) AdjointComoduleSanity.adjointComodule_cocommutative φ

variable {A : Type w} [CommRing A] [Algebra k A]

omit [Algebra.FiniteType k H] in
/-- The linear form of a pure tensor. -/
theorem coadjointValue_tmul (a : A) (φ : Module.Dual k (PointDerivation k H))
    (ξ : PointDerivation k H) : coadjointValue (a ⊗ₜ[k] φ) ξ = φ ξ • a :=
  rfl

omit [Algebra.FiniteType k H] in
/-- The linear form of the zero vector. -/
theorem coadjointValue_zero :
    coadjointValue (0 : A ⊗[k] Module.Dual k (PointDerivation k H)) = 0 :=
  map_zero _

omit [Algebra.FiniteType k H] in
/-- The linear form is additive. -/
theorem coadjointValue_add (s t : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    coadjointValue (s + t) = coadjointValue s + coadjointValue t :=
  map_add _ s t

/-- A coadjoint vector is determined by its linear form. -/
theorem coadjointValue_injective {s : A ⊗[k] Module.Dual k (PointDerivation k H)}
    (h : coadjointValue s = 0) : s = 0 := by
  have hs : ∀ t : A ⊗[k] Module.Dual k (PointDerivation k H),
      dualTensorHom k (PointDerivation k H) A (TensorProduct.comm k _ _ t) = coadjointValue t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [coadjointValue_zero]; simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]; exact (map_add _ x y).symm
    | tmul a φ => exact LinearMap.ext fun ξ => rfl
  apply (TensorProduct.comm k A (Module.Dual k (PointDerivation k H))).injective
  apply (dualTensorHomEquiv k (PointDerivation k H) A).injective
  rw [map_zero, map_zero]
  exact (hs s).trans h

omit [Algebra.FiniteType k H] in
/-- A point acts on a linear polynomial through the adjoint action. -/
theorem adjointOnPolynomials_ι (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    adjointOnPolynomials g (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ (lieAdjointRepresentation k H g ξ) :=
  SymmetricAlgebra.lift_ι_apply _ _

omit [Algebra.FiniteType k H] in
/-- The value of a translated polynomial is the value at the translated form. -/
theorem lift_adjointOnPolynomials (g : WithConv (H →ₐ[k] k))
    (v : PointDerivation k H →ₗ[k] A) (f : SymmetricAlgebra k (PointDerivation k H)) :
    SymmetricAlgebra.lift v (adjointOnPolynomials g f) =
      SymmetricAlgebra.lift (v ∘ₗ lieAdjointRepresentation k H g) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  ext ξ
  simp [adjointOnPolynomials_ι]

omit [Algebra.FiniteType k H] in
/-- A homogeneous polynomial of degree `n` scales by the `n`-th power. -/
theorem lift_smul_of_mem_pow (c : A) (v : PointDerivation k H →ₗ[k] A) {n : ℕ}
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : f ∈ (LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H))) ^ n) :
    SymmetricAlgebra.lift (c • v) f = c ^ n * SymmetricAlgebra.lift v f := by
  refine Submodule.pow_induction_on_left' _
    (C := fun n f _ => SymmetricAlgebra.lift (c • v) f = c ^ n * SymmetricAlgebra.lift v f)
    ?_ ?_ ?_ hf
  · intro r; simp
  · intro x y i _ _ hx hy; simp [hx, hy, mul_add]
  · rintro _ ⟨ξ, rfl⟩ i x _ hx
    rw [map_mul, map_mul, hx, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply,
      LinearMap.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- Zero is nilpotent. -/
theorem isNilpotentCoadjoint_zero :
    IsNilpotentCoadjoint (0 : A ⊗[k] Module.Dual k (PointDerivation k H)) := by
  intro n hn f hf _
  rw [coadjointValue_zero, ← zero_smul A (0 : PointDerivation k H →ₗ[k] A),
    lift_smul_of_mem_pow 0 _ hf, zero_pow hn.ne', zero_mul]

/-- Nilpotent vectors form a cone. -/
theorem isNilpotentCoadjoint_smul {s : A ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : IsNilpotentCoadjoint s) (c : k) : IsNilpotentCoadjoint (c • s) := by
  intro n hn f hf hinv
  have h : coadjointValue (c • s) = algebraMap k A c • coadjointValue s :=
    (map_smul _ c s).trans (algebraMap_smul A c (coadjointValue s)).symm
  rw [h, lift_smul_of_mem_pow _ _ hf, hs n hn f hf hinv, mul_zero]

omit [Algebra.FiniteType k H] in
/-- The values of polynomials after an extension of coefficients. -/
theorem lift_coadjointValue_map {B : Type*} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    (s : A ⊗[k] Module.Dual k (PointDerivation k H))
    (f : SymmetricAlgebra k (PointDerivation k H)) :
    SymmetricAlgebra.lift
        (coadjointValue (ψ.toLinearMap.rTensor (Module.Dual k (PointDerivation k H)) s)) f =
      ψ (SymmetricAlgebra.lift (coadjointValue s) f) := by
  have hv : coadjointValue (ψ.toLinearMap.rTensor (Module.Dual k (PointDerivation k H)) s) =
      ψ.toLinearMap ∘ₗ coadjointValue s := by
    refine LinearMap.ext fun ξ => ?_
    induction s using TensorProduct.induction_on with
    | zero => simp [coadjointValue_zero]
    | add x y hx hy => simp_all [coadjointValue_add]
    | tmul a φ => simp [coadjointValue_tmul]
  have h : SymmetricAlgebra.lift (ψ.toLinearMap ∘ₗ coadjointValue s) =
      ψ.comp (SymmetricAlgebra.lift (coadjointValue s)) := by
    ext ξ
    simp
  rw [hv, h, AlgHom.comp_apply]

/-- Nilpotent vectors stay nilpotent under extension of coefficients. -/
theorem isNilpotentCoadjoint_map {B : Type*} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)} (hs : IsNilpotentCoadjoint s) :
    IsNilpotentCoadjoint (ψ.toLinearMap.rTensor (Module.Dual k (PointDerivation k H)) s) :=
  fun n hn f hf hinv => by rw [lift_coadjointValue_map, hs n hn f hf hinv, map_zero]

/-- Nilpotent vectors are stable under the group. -/
theorem isNilpotentCoadjoint_act (g : WithConv (H →ₐ[k] k))
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)} (hs : IsNilpotentCoadjoint s) :
    IsNilpotentCoadjoint ((show Module.Dual k (PointDerivation k H) →ₗ[k]
        Module.Dual k (PointDerivation k H) from
          FDComod.act g.ofConv.toLinearMap (coadjointComodule k H)).lTensor A s) := by
  intro n hn f hf hinv
  have hv : coadjointValue ((show Module.Dual k (PointDerivation k H) →ₗ[k]
      Module.Dual k (PointDerivation k H) from
        FDComod.act g.ofConv.toLinearMap (coadjointComodule k H)).lTensor A s) =
      coadjointValue s ∘ₗ lieAdjointRepresentation k H g⁻¹ := by
    clear hs
    refine LinearMap.ext fun ξ => ?_
    induction s using TensorProduct.induction_on with
    | zero => simp [coadjointValue_zero]
    | add x y hx hy => simp_all [coadjointValue_add]
    | tmul a φ =>
      simp only [LinearMap.comp_apply, coadjointValue_tmul]
      exact congrArg (· • a) (coadjointComodule_point g φ ξ)
  rw [hv, ← lift_adjointOnPolynomials, adjointOnPolynomials_eq_self hinv, hs n hn f hf hinv]

/-- For a commutative group the only nilpotent vector is zero. -/
theorem isNilpotentCoadjoint_cocommutative_iff [IsCocomm k H]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) : IsNilpotentCoadjoint s ↔ s = 0 := by
  refine ⟨fun hs => coadjointValue_injective (LinearMap.ext fun ξ => ?_),
    fun h => h ▸ isNilpotentCoadjoint_zero⟩
  have h := hs 1 Nat.one_pos (SymmetricAlgebra.ι k _ ξ) (by simp)
    ((SymmetricAlgebra.lift_ι_apply _ _).trans (congrArg
      ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H)
        (AdjointComoduleSanity.adjointComodule_cocommutative ξ)))
  simpa using h

/-- Property. A vector is nilpotent exactly when the Chevalley map sends it to the point `0`: every
invariant polynomial takes at it its value at the origin. -/
theorem isNilpotentCoadjoint_iff_chevalley
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    IsNilpotentCoadjoint s ↔ ∀ f : SymmetricAlgebra k (PointDerivation k H),
      adjointPolynomialCoact k H f = f ⊗ₜ[k] (1 : H) →
        SymmetricAlgebra.lift (coadjointValue s) f =
          algebraMap k A (SymmetricAlgebra.algebraMapInv f) :=
  FurtherNotions.isNilpotentCoadjoint_iff_factors s

/-- An invariant polynomial does not change its value when a point `g` of the group with
coefficients in `A` moves the linear form `v` to `ξ ↦ v (Ad g ξ)`. -/
theorem lift_conjugate {v w : PointDerivation k H →ₗ[k] A} (g : H →ₐ[k] A)
    (hw : w = LinearMap.mul' k A ∘ₗ TensorProduct.map v g.toLinearMap ∘ₗ
      (adjointComodule k H).coact)
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : adjointPolynomialCoact k H f = f ⊗ₜ[k] (1 : H)) :
    SymmetricAlgebra.lift w f = SymmetricAlgebra.lift v f := by
  let ψ := Algebra.TensorProduct.lift (SymmetricAlgebra.lift v) g fun _ _ => Commute.all _ _
  have hψ (z : PointDerivation k H ⊗[k] H) :
      LinearMap.mul' k A (TensorProduct.map v g.toLinearMap z) =
        ψ ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul η a => simp [ψ]
  have h : SymmetricAlgebra.lift w = ψ.comp (adjointPolynomialCoact k H) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by
      change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ) =
        ψ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ))
      rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, hw]
      exact hψ _)
  rw [h, AlgHom.comp_apply, hf]
  simp [ψ]

/-- Property. Nilpotency does not depend on the trivialisation of a bundle: a point `g` of the group
with coefficients in `A` carries a nilpotent vector `s` to one, `ξ ↦ ⟨s, Ad g ξ⟩`. -/
theorem isNilpotentCoadjoint_of_conjugate (g : H →ₐ[k] A)
    {s t : A ⊗[k] Module.Dual k (PointDerivation k H)} (hs : IsNilpotentCoadjoint s)
    (ht : coadjointValue t = LinearMap.mul' k A ∘ₗ
      TensorProduct.map (coadjointValue s) g.toLinearMap ∘ₗ (adjointComodule k H).coact) :
    IsNilpotentCoadjoint t :=
  fun n hn f hf hinv => (lift_conjugate g ht hinv).trans (hs n hn f hf hinv)

section GroupScheme

variable [IsAlgClosed k] [CharZero k]

/-- Property. Over a field as in the source nilpotency can be tested on the polynomials that every
`k`-point of the group fixes. -/
theorem isNilpotentCoadjoint_iff_points (s : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    IsNilpotentCoadjoint s ↔ ∀ n : ℕ, 0 < n →
      ∀ f ∈ (LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H))) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
          SymmetricAlgebra.lift (coadjointValue s) f = 0 :=
  HopfAlgebra.isNilpotentCoadjoint_iff_points

/-- Property. For a connected reductive group some invariant form identifies the Lie algebra with
its dual, and under any such identification a map `s` from a variety `Spec A` to the dual is
nilpotent exactly when it hits the image of the nilpotent elements of the Lie algebra. -/
theorem isNilpotentCoadjoint_iff_mem_nilpotentCone [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) [Algebra.FiniteType k A] [IsReduced A]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    let IsInvariant (κ : PointDerivation k H ≃ₗ[k] Module.Dual k (PointDerivation k H)) : Prop :=
      ∀ (g : WithConv (H →ₐ[k] k)) ξ η,
        κ (lieAdjointRepresentation k H g ξ) (lieAdjointRepresentation k H g η) = κ ξ η
    (∃ κ, IsInvariant κ) ∧ ∀ κ, IsInvariant κ → (IsNilpotentCoadjoint s ↔
      ∀ x : A →ₐ[k] k, ∃ ξ ∈ nilpotentCone k H, x.toLinearMap.rTensor _ s = 1 ⊗ₜ κ ξ) := by
  refine ⟨FurtherNotions.exists_invariant_equiv_dual hH,
    fun κ hκ => ⟨fun hs x => ?_, fun h n hn f hf hinv => ?_⟩⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ, x.toLinearMap.rTensor _ s = (1 : k) ⊗ₜ[k] φ :=
      ⟨_, ((TensorProduct.lid k _).symm_apply_apply _).symm⟩
    obtain ⟨ξ, rfl⟩ := κ.surjective φ
    exact ⟨ξ, (FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone hH κ hκ ξ).1
      (hφ ▸ isNilpotentCoadjoint_map x hs), hφ⟩
  · refine IsNilpotent.eq_zero
      (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun x => ?_)
    obtain ⟨ξ, hξ, hx⟩ := h x
    have h1 := (FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone hH κ hκ ξ).2 hξ n hn f hf hinv
    rwa [← hx, lift_coadjointValue_map] at h1

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands in
/-- Property. On a smooth projective curve a horizontal section of the coadjoint bundle is nilpotent
exactly when its value at one point of the curve is. -/
theorem isNilpotentCoadjoint_iff_at_point {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    (P : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (s : P.horizontalSections (coadjointComodule k H)) :
    IsNilpotentCoadjoint s.1.1 ↔ IsNilpotentCoadjoint (P.valueAt x s.1).1 :=
  P.isNilpotentSection_iff_at_point x s

end GroupScheme

section SpecialLinear

open SpecialLinearFunctions PointDerivationSanity

/-- The functions on `SL₂` over the rational numbers. -/
abbrev SL2 : Type := SpecialLinearFunctions ℚ 2

variable {k : Type} [Field k]

/-- The functional reading the entry in place `(i, j)` of a tangent vector of `SL₂`. -/
def entryForm (i j : Fin 2) : Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2)) :=
  LinearMap.applyₗ (entry k 2 i j) ∘ₗ PointDerivation.toForm k (SpecialLinearFunctions k 2)

theorem entryForm_apply (i j : Fin 2) (ξ : PointDerivation k (SpecialLinearFunctions k 2)) :
    entryForm i j ξ = toMatrix ξ i j :=
  rfl

theorem entryForm_upper_ne_zero : entryForm (k := k) 0 1 ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := k) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  intro h
  have := entryForm_apply 0 1 ξ
  rw [h, hξ] at this
  simp at this

/-- Conjugation by `diag(2, 1/2)` multiplies the upper functional by `4`. -/
theorem exists_point_upper [CharZero k] : ∃ g : WithConv (SpecialLinearFunctions k 2 →ₐ[k] k),
    entryForm 0 1 ∘ₗ lieAdjointRepresentation k (SpecialLinearFunctions k 2) g =
      (4 : k) • entryForm 0 1 := by
  refine ⟨toConv (SpecialLinearFunctions.lift !![(2 : k), 0; 0, 1 / 2]
    (by simp [Matrix.det_fin_two])), LinearMap.ext fun ξ => ?_⟩
  simp only [LinearMap.comp_apply, lieAdjointRepresentation_apply,
    LinearMap.smul_apply, entryForm_apply, toMatrix_adjoint]
  simp [pointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, lift_entry]
  ring

/-- The coadjoint representation of `SL₂` is not trivial. -/
theorem coadjointComodule_specialLinear_ne_trivial [CharZero k] :
    ¬ ∀ φ, (coadjointComodule k (SpecialLinearFunctions k 2)).coact φ =
      φ ⊗ₜ[k] (1 : SpecialLinearFunctions k 2) := by
  intro h
  obtain ⟨g, hg⟩ := exists_point_upper (k := k)
  obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := k) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  have e : (show Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2)) from
      FDComod.act g.ofConv.toLinearMap (coadjointComodule k (SpecialLinearFunctions k 2))
        (entryForm 0 1)) = entryForm 0 1 :=
    act_of_coact_trivial _ g.ofConv _ (h _)
  have h1 := coadjointComodule_pairing g (entryForm 0 1) ξ
  have h4 := LinearMap.congr_fun hg ξ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h4
  have h5 := ((LinearMap.congr_fun e _).symm.trans h1).symm.trans h4
  simp [entryForm_apply, hξ] at h5

/-- A point `g` of `SL₂` with coefficients moves the functional of an entry to `ξ ↦ (g ξ g⁻¹)ᵢⱼ`. -/
theorem eq_conjugate_entryForm {R : Type} [CommRing R] [Algebra k R] (a : R) (i j : Fin 2)
    (g : SpecialLinearFunctions k 2 →ₐ[k] R)
    {w : PointDerivation k (SpecialLinearFunctions k 2) →ₗ[k] R}
    (hw : ∀ ξ, w ξ = a * (g.mapMatrix (generic k 2) * (toMatrix ξ).map (algebraMap k R) *
      (g.mapMatrix (generic k 2)).adjugate) i j) :
    w = LinearMap.mul' k R ∘ₗ
      TensorProduct.map (coadjointValue (a ⊗ₜ[k] entryForm i j)) g.toLinearMap ∘ₗ
        (adjointComodule k (SpecialLinearFunctions k 2)).coact := by
  have h (z : PointDerivation k (SpecialLinearFunctions k 2) ⊗[k] SpecialLinearFunctions k 2) :
      LinearMap.mul' k R (TensorProduct.map (coadjointValue (a ⊗ₜ[k] entryForm i j))
        g.toLinearMap z) = a * g (evalTensor k _ _ z (entry k 2 i j)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_apply, mul_add]
    | tmul η x => simp [coadjointValue_tmul, entryForm, mul_comm]
  refine LinearMap.ext fun ξ => (hw ξ).trans (((h _).trans (congrArg (a * ·) ((congrArg g
    (AdjointComoduleSanity.adjointComodule_specialLinear_entry k 2 ξ i j)).trans ?_))).symm)
  rw [← AlgHom.map_adjugate]
  simp [Matrix.mul_apply, Matrix.map_apply]

open LaurentPolynomial in
/-- The upper functional is nilpotent over every field, with coefficients in any algebra: the point
`diag(T, T⁻¹)` multiplies it by `T²`. -/
theorem isNilpotentCoadjoint_upper {R : Type} [CommRing R] [Algebra k R] (a : R) :
    IsNilpotentCoadjoint (a ⊗ₜ[k] entryForm 0 1) := by
  intro n hn f hf hinv
  let ι : R →ₐ[k] R[T;T⁻¹] := IsScalarTower.toAlgHom k R R[T;T⁻¹]
  have hdet : (!![T 1, 0; 0, T (-1)] : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]).det = 1 := by
    rw [Matrix.det_fin_two_of, ← T_add]
    simp
  let g : SpecialLinearFunctions k 2 →ₐ[k] R[T;T⁻¹] := SpecialLinearFunctions.lift _ hdet
  have hg : g.mapMatrix (generic k 2) = !![T 1, 0; 0, T (-1)] :=
    Matrix.ext fun i j => lift_entry _ hdet i j
  have hM (t u : R[T;T⁻¹]) (M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) :
      (!![t, 0; 0, u] * M * !![u, -0; -0, t]) 0 1 = t * M 0 1 * t := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have h := lift_conjugate (w := (T 2 : R[T;T⁻¹]) • coadjointValue (ι a ⊗ₜ[k] entryForm 0 1)) g
    (eq_conjugate_entryForm (ι a) 0 1 g fun ξ => by
      rw [hg, Matrix.adjugate_fin_two_of, hM, Matrix.map_apply, LinearMap.smul_apply,
        coadjointValue_tmul, smul_eq_mul, Algebra.smul_def, entryForm_apply,
        show (T 2 : R[T;T⁻¹]) = T 1 * T 1 from T_add 1 1]
      ring) hinv
  rw [lift_smul_of_mem_pow _ _ hf] at h
  have h1 := lift_coadjointValue_map ι (a ⊗ₜ[k] entryForm 0 1) f
  rw [LinearMap.rTensor_tmul] at h1
  change SymmetricAlgebra.lift (coadjointValue (ι a ⊗ₜ[k] entryForm 0 1)) f =
    C (SymmetricAlgebra.lift (coadjointValue (a ⊗ₜ[k] entryForm 0 1)) f) at h1
  rw [h1, T_pow, mul_comm, ← single_eq_C_mul_T, ← single_eq_C] at h
  have h2 := congrArg (fun z => z.coeff 0) h
  simpa [hn.ne', -LaurentPolynomial.single_eq_C_mul_T] using h2.symm

/-- `SL₂` has a nonzero nilpotent coadjoint vector. -/
theorem exists_isNilpotentCoadjoint_ne_zero :
    ∃ φ : Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2)), φ ≠ 0 ∧
      IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] φ) :=
  ⟨_, entryForm_upper_ne_zero, isNilpotentCoadjoint_upper 1⟩

/-- With two parameters `x` and `y` the vector `ξ ↦ x² ξ₀₁ - 2 x y ξ₀₀ - y² ξ₁₀` is nilpotent:
these are the vectors conjugate to the upper one. -/
theorem isNilpotentCoadjoint_of_value {R : Type} [CommRing R] [Algebra k R] (x y : R)
    (s : R ⊗[k] Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2)))
    (hs : ∀ ξ, coadjointValue s ξ = toMatrix ξ 0 1 • (x * x) - (2 * toMatrix ξ 0 0) • (x * y) -
      toMatrix ξ 1 0 • (y * y)) : IsNilpotentCoadjoint s := by
  intro n hn f hf hinv
  let P := MvPolynomial (Fin 2) k
  let X (i : Fin 2) : P := MvPolynomial.X i
  let θ : PointDerivation k (SpecialLinearFunctions k 2) →ₗ[k] P :=
    (entryForm 0 1).smulRight (X 0 * X 0) - (2 • entryForm 0 0).smulRight (X 0 * X 1) -
      (entryForm 1 0).smulRight (X 1 * X 1)
  have hθ : ∀ ξ, θ ξ = toMatrix ξ 0 1 • (X 0 * X 0) - (2 * toMatrix ξ 0 0) • (X 0 * X 1) -
      toMatrix ξ 1 0 • (X 1 * X 1) := fun ξ => by
    simp [θ, entryForm_apply]
  have hfac : SymmetricAlgebra.lift (coadjointValue s) =
      (MvPolynomial.aeval ![x, y]).comp (SymmetricAlgebra.lift θ) := by
    ext ξ
    simp [hθ, hs, X]
  -- over the field of fractions the generic vector is conjugate to the upper one
  let j : P →ₐ[k] FractionRing P := IsScalarTower.toAlgHom k P (FractionRing P)
  have hj : Function.Injective j := IsFractionRing.injective P (FractionRing P)
  have h0 : j (X 0) ≠ 0 := (map_ne_zero_iff j hj).2 (MvPolynomial.X_ne_zero 0)
  have hdet : (!![j (X 0), j (X 1); 0, (j (X 0))⁻¹]).det = 1 := by
    rw [Matrix.det_fin_two_of, mul_inv_cancel₀ h0, mul_zero, sub_zero]
  let g : SpecialLinearFunctions k 2 →ₐ[k] FractionRing P := SpecialLinearFunctions.lift _ hdet
  have hg : g.mapMatrix (generic k 2) = !![j (X 0), j (X 1); 0, (j (X 0))⁻¹] :=
    Matrix.ext fun i j => lift_entry _ hdet i j
  have h := lift_conjugate (w := j.toLinearMap ∘ₗ θ) g
    (eq_conjugate_entryForm 1 0 1 g fun ξ => by
      have htr := congrArg (algebraMap k (FractionRing P)) (trace_toMatrix ξ)
      rw [Matrix.trace_fin_two, map_add, map_zero] at htr
      rw [hg, Matrix.adjugate_fin_two_of, LinearMap.comp_apply, hθ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      simp [Algebra.smul_def, map_ofNat]
      linear_combination (-(j (X 0) * j (X 1))) * htr) hinv
  rw [isNilpotentCoadjoint_upper 1 n hn f hf hinv] at h
  have h1 : SymmetricAlgebra.lift (j.toLinearMap ∘ₗ θ) = j.comp (SymmetricAlgebra.lift θ) := by
    ext ξ
    simp
  rw [h1, AlgHom.comp_apply, map_eq_zero_iff j hj] at h
  rw [hfac, AlgHom.comp_apply, h, map_zero]

section Casimir

variable {e f h : PointDerivation k (SpecialLinearFunctions k 2)}

/-- A tangent vector of `SL₂` in the basis `e`, `f`, `h`. -/
theorem eq_add_smul (he : toMatrix e = !![0, 1; 0, 0]) (hf : toMatrix f = !![0, 0; 1, 0])
    (hh : toMatrix h = !![1, 0; 0, -1]) (ξ : PointDerivation k (SpecialLinearFunctions k 2)) :
    ξ = toMatrix ξ 0 1 • e + toMatrix ξ 1 0 • f + toMatrix ξ 0 0 • h := by
  have hlin : ∀ a b c : k, toMatrix (a • e + b • f + c • h) =
      a • toMatrix e + b • toMatrix f + c • toMatrix h := fun a b c => by
    ext i j
    simp [toMatrix]
  have htr := trace_toMatrix ξ
  rw [Matrix.trace_fin_two] at htr
  refine toMatrix_injective ?_
  rw [hlin, he, hf, hh]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination htr

/-- The coaction of `SL₂` on a linear polynomial `ξ` has the entries of `g ξ g⁻¹` as
coefficients. -/
theorem adjointPolynomialCoact_ι (he : toMatrix e = !![0, 1; 0, 0])
    (hf : toMatrix f = !![0, 0; 1, 0]) (hh : toMatrix h = !![1, 0; 0, -1])
    (ξ : PointDerivation k (SpecialLinearFunctions k 2)) :
    let M := generic k 2 * (toMatrix ξ).map (algebraMap k (SpecialLinearFunctions k 2)) *
      (generic k 2).adjugate
    adjointPolynomialCoact k (SpecialLinearFunctions k 2) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ e ⊗ₜ[k] M 0 1 + SymmetricAlgebra.ι k _ f ⊗ₜ[k] M 1 0 +
        SymmetricAlgebra.ι k _ h ⊗ₜ[k] M 0 0 := by
  have key (z : PointDerivation k (SpecialLinearFunctions k 2) ⊗[k] SpecialLinearFunctions k 2) :
      (SymmetricAlgebra.ι k (PointDerivation k (SpecialLinearFunctions k 2))).rTensor _ z =
        SymmetricAlgebra.ι k _ e ⊗ₜ[k] evalTensor k _ _ z (entry k 2 0 1) +
          SymmetricAlgebra.ι k _ f ⊗ₜ[k] evalTensor k _ _ z (entry k 2 1 0) +
            SymmetricAlgebra.ι k _ h ⊗ₜ[k] evalTensor k _ _ z (entry k 2 0 0) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, LinearMap.add_apply, TensorProduct.tmul_add]
      abel
    | tmul η a =>
      rw [LinearMap.rTensor_tmul]
      conv_lhs => rw [eq_add_smul he hf hh η]
      simp only [map_add, map_smul, TensorProduct.add_tmul, evalTensor_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
  intro M
  have hM (i j) : evalTensor k _ _ ((adjointComodule k (SpecialLinearFunctions k 2)).coact ξ)
      (entry k 2 i j) = M i j :=
    AdjointComoduleSanity.adjointComodule_specialLinear_entry k 2 ξ i j
  rw [← hM, ← hM, ← hM]
  exact (SymmetricAlgebra.lift_ι_apply _ _).trans (key _)

/-- The Casimir `h² + 4ef` is invariant, so it vanishes at the nilpotent vectors. -/
theorem casimir_eq_zero (he : toMatrix e = !![0, 1; 0, 0]) (hf : toMatrix f = !![0, 0; 1, 0])
    (hh : toMatrix h = !![1, 0; 0, -1]) {R : Type} [CommRing R] [Algebra k R]
    {s : R ⊗[k] Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2))}
    (hs : IsNilpotentCoadjoint s) :
    coadjointValue s h ^ 2 + 4 * (coadjointValue s e * coadjointValue s f) = 0 := by
  let ι := SymmetricAlgebra.ι k (PointDerivation k (SpecialLinearFunctions k 2))
  have hmem : ι h * ι h + 4 * (ι e * ι f) ∈ (LinearMap.range ι) ^ 2 := by
    rw [pow_two, ← map_ofNat (algebraMap k _) 4, ← Algebra.smul_def]
    exact add_mem (Submodule.mul_mem_mul ⟨h, rfl⟩ ⟨h, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mul_mem_mul ⟨e, rfl⟩ ⟨f, rfl⟩))
  have h2 := hs 2 two_pos _ hmem (by
    obtain ⟨p, q, r, s, hP⟩ : ∃ p q r s, generic k 2 = !![p, q; r, s] :=
      ⟨_, _, _, _, Matrix.eta_fin_two _⟩
    have hd := det_generic k 2
    rw [hP, Matrix.det_fin_two_of] at hd
    let l : SymmetricAlgebra k (PointDerivation k (SpecialLinearFunctions k 2)) →ₐ[k]
      SymmetricAlgebra k (PointDerivation k (SpecialLinearFunctions k 2)) ⊗[k]
        SpecialLinearFunctions k 2 := Algebra.TensorProduct.includeLeft
    let c : SpecialLinearFunctions k 2 →ₐ[k]
      SymmetricAlgebra k (PointDerivation k (SpecialLinearFunctions k 2)) ⊗[k]
        SpecialLinearFunctions k 2 := Algebra.TensorProduct.includeRight
    have ht (x) (y) : x ⊗ₜ[k] y = l x * c y := by simp [l, c]
    have hd' : c p * c s - c q * c r = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, hd, map_one]
    simp only [ι, map_add, map_mul, map_ofNat, adjointPolynomialCoact_ι he hf hh, he, hf, hh, hP,
      Matrix.adjugate_fin_two_of, ht]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linear_combination (l (SymmetricAlgebra.ι k _ h) * l (SymmetricAlgebra.ι k _ h) +
      4 * (l (SymmetricAlgebra.ι k _ e) * l (SymmetricAlgebra.ι k _ f))) *
        (c p * c s - c q * c r + 1) * hd')
  simpa [ι, pow_two, map_ofNat] using h2

/-- The functional reading the first diagonal entry is not nilpotent. -/
theorem diagonal_not_isNilpotentCoadjoint :
    ¬ IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] entryForm 0 0) := by
  obtain ⟨e, he⟩ := exists_toMatrix_eq (k := k) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  obtain ⟨f, hf⟩ := exists_toMatrix_eq (k := k) !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
  obtain ⟨h, hh⟩ := exists_toMatrix_eq (k := k) !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])
  intro hs
  simpa [coadjointValue_tmul, entryForm_apply, he, hf, hh] using casimir_eq_zero he hf hh hs

open Polynomial in
/-- Division of a polynomial by `X² - d`. -/
theorem exists_eq_mul_add {P : Type*} [CommRing P] [Nontrivial P] (d : P) (F : P[X]) :
    ∃ (Q : P[X]) (a b : P), F = (X ^ 2 - C d) * Q + (C a * X + C b) := by
  have hm : (X ^ 2 - C d).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h2 : (X ^ 2 - C d).natDegree = 2 := natDegree_X_pow_sub_C
  obtain ⟨a, b, hab⟩ : ∃ a b, F %ₘ (X ^ 2 - C d) = C a * X + C b :=
    exists_eq_X_add_C_of_natDegree_le_one
      (Nat.lt_succ_iff.1 (h2 ▸ natDegree_modByMonic_lt F hm fun h1 => by simp [h1] at h2))
  exact ⟨F /ₘ (X ^ 2 - C d), a, b, by rw [← hab, add_comm, modByMonic_add_div]⟩

/-- The polynomial `2xy a(x², y²) + b(x², y²)` vanishes only for `a = b = 0`. -/
theorem eq_zero_of_expand [CharZero k] {a b : MvPolynomial (Fin 2) k}
    (h : MvPolynomial.expand 2 a * (2 * (MvPolynomial.X 0 * MvPolynomial.X 1)) +
      MvPolynomial.expand 2 b = 0) : a = 0 ∧ b = 0 := by
  let τ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]
  have hτ (c : MvPolynomial (Fin 2) k) : τ (MvPolynomial.expand 2 c) = MvPolynomial.expand 2 c := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext i : 1
    fin_cases i <;> simp [τ]
  have h2 : τ (2 * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      -(2 * (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    rw [map_mul, map_ofNat, map_mul]
    simp [τ]
  have h1 := congrArg τ h
  rw [map_add, map_mul, hτ, hτ, h2, map_zero] at h1
  have hb : MvPolynomial.expand 2 b = 0 :=
    (mul_eq_zero.1 (by linear_combination h + h1 :
      (2 : MvPolynomial (Fin 2) k) * MvPolynomial.expand 2 b = 0)).resolve_left two_ne_zero
  rw [hb, add_zero] at h
  have ha := (mul_eq_zero.1 h).resolve_right (mul_ne_zero two_ne_zero
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))
  exact ⟨MvPolynomial.expand_injective two_pos (by rw [ha, map_zero]),
    MvPolynomial.expand_injective two_pos (by rw [hb, map_zero])⟩

/-- The nilpotent vectors of `SL₂`, with coefficients in any algebra, are the zeros of the
Casimir. -/
theorem isNilpotentCoadjoint_specialLinear_iff [CharZero k] (he : toMatrix e = !![0, 1; 0, 0])
    (hf : toMatrix f = !![0, 0; 1, 0]) (hh : toMatrix h = !![1, 0; 0, -1])
    {R : Type} [CommRing R] [Algebra k R]
    (s : R ⊗[k] Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2))) :
    IsNilpotentCoadjoint s ↔
      coadjointValue s h ^ 2 + 4 * (coadjointValue s e * coadjointValue s f) = 0 := by
  refine ⟨casimir_eq_zero he hf hh, fun hs n hn p hp hinv => ?_⟩
  let x : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let θ : PointDerivation k (SpecialLinearFunctions k 2) →ₗ[k]
      Polynomial (MvPolynomial (Fin 2) k) :=
    (entryForm 0 1).smulRight (Polynomial.C x) - (entryForm 1 0).smulRight (Polynomial.C y) +
      (entryForm 0 0).smulRight Polynomial.X
  -- the values of `p` are those of a polynomial in `h` over the polynomials in `e` and `-f`
  have hθ {B : Type} [CommRing B] [Algebra k B] (v : PointDerivation k _ →ₗ[k] B)
      (φ : Polynomial (MvPolynomial (Fin 2) k) →ₐ[k] B) (h₁ : φ (Polynomial.C x) = v e)
      (h₂ : φ (Polynomial.C y) = -v f) (h₃ : φ Polynomial.X = v h) :
      SymmetricAlgebra.lift v p = φ (SymmetricAlgebra.lift θ p) := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext ξ : 2
    have h₄ : θ ξ = toMatrix ξ 0 1 • Polynomial.C x - toMatrix ξ 1 0 • Polynomial.C y +
        toMatrix ξ 0 0 • Polynomial.X := rfl
    have h₅ : φ (θ ξ) = v ξ := by
      conv_rhs => rw [eq_add_smul he hf hh ξ]
      simp only [h₄, map_add, map_sub, map_smul, h₁, h₂, h₃]
      module
    simpa using h₅.symm
  obtain ⟨Q, a, b, hF⟩ := exists_eq_mul_add (4 * (x * y)) (SymmetricAlgebra.lift θ p)
  -- the remainder vanishes, as `p` does at the vectors with parameters `x` and `-y`
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
    let t : MvPolynomial (Fin 2) k ⊗[k]
        Module.Dual k (PointDerivation k (SpecialLinearFunctions k 2)) :=
      (x * x) ⊗ₜ entryForm 0 1 + (2 * (x * y)) ⊗ₜ entryForm 0 0 - (y * y) ⊗ₜ entryForm 1 0
    have ht (ξ) : coadjointValue t ξ = toMatrix ξ 0 1 • (x * x) +
        toMatrix ξ 0 0 • (2 * (x * y)) - toMatrix ξ 1 0 • (y * y) := by
      simp only [t, coadjointValue, map_add, map_sub]
      rfl
    let σ : Polynomial (MvPolynomial (Fin 2) k) →ₐ[k] MvPolynomial (Fin 2) k :=
      Polynomial.eval₂AlgHom (MvPolynomial.expand 2) (2 * (x * y)) fun _ => Commute.all _ _
    have h₀ := isNilpotentCoadjoint_of_value x (-y) t (fun ξ => by
      rw [ht, two_mul, mul_neg, mul_neg, neg_mul, neg_neg]
      module) n hn p hp hinv
    have h₁ := hθ (coadjointValue t) σ (by simp [σ, ht, he, x, pow_two])
      (by simp [σ, ht, hf, y, pow_two]) (by simp [σ, ht, hh])
    have h₂ : σ (Polynomial.X ^ 2 - Polynomial.C (4 * (x * y))) = 0 := by
      have h4 : MvPolynomial.expand 2 (4 : MvPolynomial (Fin 2) k) = 4 := map_ofNat _ 4
      simp [σ, x, y, h4]
      ring
    rw [h₀, hF, map_add, map_mul, h₂, zero_mul, zero_add] at h₁
    exact eq_zero_of_expand (by simpa [σ] using h₁.symm)
  let ρ : Polynomial (MvPolynomial (Fin 2) k) →ₐ[k] R :=
    Polynomial.eval₂AlgHom (MvPolynomial.aeval ![coadjointValue s e, -coadjointValue s f])
      (coadjointValue s h) fun _ => Commute.all _ _
  have hx : ρ (Polynomial.C x) = coadjointValue s e := by simp [ρ, x]
  have hy : ρ (Polynomial.C y) = -coadjointValue s f := by simp [ρ, y]
  have hX : ρ Polynomial.X = coadjointValue s h := by simp [ρ]
  have h₀ : ρ (Polynomial.X ^ 2 - Polynomial.C (4 * (x * y))) = 0 := by
    rw [map_sub, map_pow, hX, Polynomial.C_mul, Polynomial.C_mul, map_mul, map_mul, hx, hy,
      map_ofNat, map_ofNat]
    linear_combination hs
  rw [hθ _ ρ hx hy hX, hF, map_add, map_mul, h₀]
  simp

end Casimir

end SpecialLinear

section Torus

/-- Zero is a nilpotent vector of a torus. -/
theorem isNilpotentCoadjoint_zero_torus :
    IsNilpotentCoadjoint (0 : ℚ ⊗[ℚ] Module.Dual ℚ (PointDerivation ℚ (AddMonoidAlgebra ℚ ℤ))) :=
  isNilpotentCoadjoint_zero

/-- A one-dimensional torus has a coadjoint vector that is not nilpotent. -/
theorem exists_not_isNilpotentCoadjoint :
    ∃ φ : Module.Dual ℚ (PointDerivation ℚ (AddMonoidAlgebra ℚ ℤ)),
      ¬ IsNilpotentCoadjoint ((1 : ℚ) ⊗ₜ[ℚ] φ) := by
  let D := (Finsupp.linearCombination ℚ fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ : AddMonoidAlgebra ℚ ℤ ≃ₗ[ℚ] ℤ →₀ ℚ).toLinearMap
  have hD : ∀ a b, D (a * b) = counit a * D b + D a * counit b := fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | single m c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | single n d =>
        simp [D, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.counit_single,
          -LaurentPolynomial.single_eq_C_mul_T]
        ring
  refine ⟨LinearMap.applyₗ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) ∘ₗ
    PointDerivation.toForm ℚ (AddMonoidAlgebra ℚ ℤ), fun h => ?_⟩
  have h0 := LinearMap.congr_fun (congrArg coadjointValue
    ((isNilpotentCoadjoint_cocommutative_iff _).1 h)) (PointDerivation.mk D hD)
  simp [coadjointValue_tmul, coadjointValue_zero, D, PointDerivation.toForm_mk,
    -LaurentPolynomial.single_eq_C_mul_T] at h0

end Torus

end HopfAlgebra.CoadjointComoduleSanity

end
