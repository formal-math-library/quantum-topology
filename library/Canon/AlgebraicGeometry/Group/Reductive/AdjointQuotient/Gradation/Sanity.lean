import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Gradation
import Canon.AlgebraicGeometry.GIT.Quotient
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Finiteness.Basic

open CategoryTheory AlgebraicGeometry

namespace AdjointQuotientGradationSanity

/-- `Sym ℚ* = ℚ[X]`. -/
abbrev S := SymmetricAlgebra ℚ (Module.Dual ℚ ℚ)

/-- The coordinate `X` on the line. -/
def X : Module.Dual ℚ ℚ := LinearMap.id

/-- Evaluation `ℚ[X] → ℚ` at `c`. -/
noncomputable def ev (c : ℚ) : S →ₐ[ℚ] ℚ := SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ c)

/-- `ev c (ι f) = f c`. -/
lemma ev_ι (c : ℚ) (f : Module.Dual ℚ ℚ) : ev c (SymmetricAlgebra.ι ℚ _ f) = f c := by
  simp [ev]

/-- `X ≠ 0` in `ℚ[X]`. -/
lemma ι_X_ne_zero : SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ) X ≠ 0 := fun h => by
  simpa [ev_ι, X] using congrArg (ev 1) h

/-- The sign representation of `ℤˣ` on the line. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp; ring

/-- `u • x = u x` for the sign action. -/
lemma signRep_apply (u : ℤˣ) (x : ℚ) : signRep u x = (u : ℤ) * x := by
  simp [signRep]

/-- The contragredient sign action on `ℚ[X]` is `X ↦ ±X`. -/
lemma act_ι_X (u : ℤˣ) :
    SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ _ ∘ₗ (signRep u⁻¹).dualMap)
      (SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ) X) = ((u : ℤ) : ℚ) • SymmetricAlgebra.ι ℚ _ X := by
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← map_smul]
  congr 1
  ext
  simp [X, signRep_apply, Int.units_inv_eq_self]

/-- `X²`. -/
noncomputable def Xsq : S := SymmetricAlgebra.ι ℚ _ X * SymmetricAlgebra.ι ℚ _ X

/-- The point `c` of the line, `ker (ev c)`. -/
noncomputable def pt (c : ℚ) : PrimeSpectrum S := ⟨RingHom.ker (ev c), RingHom.ker_isPrime _⟩

/-- The generic point `(0)` of the line. -/
def generic : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩

/-- `X` is not invariant under `W = ℤ/2` acting by sign. Catalogue: rt-def-adjoint-quotient-2. -/
theorem X_not_mem_polynomialFunctionInvariants_sign :
    SymmetricAlgebra.ι ℚ _ X ∉ signRep.polynomialFunctionInvariants := fun h => by
  have h1 := (Algebra.mem_iInf.mp h (-1) : _)
  simp only [AlgHom.mem_equalizer, AlgHom.id_apply, Representation.polynomialFunctionAction,
    act_ι_X] at h1
  have h2 := congrArg (ev 1) h1
  norm_num [ev_ι, X] at h2

/-- `X²` is invariant under the sign action (`W\𝔥 = A¹` via squaring). Catalogue:
rt-def-adjoint-quotient-2. -/
theorem Xsq_mem_polynomialFunctionInvariants_sign : Xsq ∈ signRep.polynomialFunctionInvariants := by
  refine Algebra.mem_iInf.mpr fun u => ?_
  simp only [AlgHom.mem_equalizer, AlgHom.id_apply, Representation.polynomialFunctionAction, Xsq,
    map_mul, act_ι_X]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- For the trivial action every polynomial is invariant. Catalogue: rt-def-adjoint-quotient-2. -/
theorem polynomialFunctionInvariants_trivial (G V : Type*) [Group G] [AddCommGroup V] [Module ℚ V] :
    (Representation.trivial ℚ G V).polynomialFunctionInvariants = ⊤ := by
  refine eq_top_iff.mpr fun p _ => Algebra.mem_iInf.mpr fun g => ?_
  simp only [AlgHom.mem_equalizer, Representation.polynomialFunctionAction]
  have hid : SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ (Module.Dual ℚ V) ∘ₗ
      (Representation.trivial ℚ G V g⁻¹).dualMap) = AlgHom.id ℚ _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun f => by simp)
  exact DFunLike.congr_fun hid p

/-- The quotient map sends the generic point of `A¹` to the generic point of `W\A¹` (it is
dominant). Catalogue: rt-def-adjoint-quotient-2. -/
theorem quotientMap_sign_generic : ((signRep.quotientMap.base generic).asIdeal) = ⊥ := by
  show Ideal.comap signRep.polynomialFunctionInvariants.val.toRingHom ⊥ = ⊥
  exact Ideal.comap_bot_of_injective _ Subtype.val_injective

/-- The quotient map `A¹ → W\A¹` identifies the distinct points `1` and `-1`. Catalogue:
rt-def-adjoint-quotient-2. -/
theorem quotientMap_sign_one_neg_one :
    pt 1 ≠ pt (-1) ∧ signRep.quotientMap.base (pt 1) = signRep.quotientMap.base (pt (-1)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hm : SymmetricAlgebra.ι ℚ _ X - 1 ∈ (pt 1).asIdeal := by
      simp [pt, RingHom.mem_ker, ev_ι, X]
    rw [h] at hm
    norm_num [pt, RingHom.mem_ker, ev_ι, X] at hm
  · have hev : ev (-1) = (ev 1).comp (signRep.polynomialFunctionAction (-1)) := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun f => ?_)
      simp [Representation.polynomialFunctionAction, ev_ι, signRep_apply]
    show PrimeSpectrum.comap signRep.polynomialFunctionInvariants.val.toRingHom (pt 1) =
      PrimeSpectrum.comap signRep.polynomialFunctionInvariants.val.toRingHom (pt (-1))
    ext f
    have hf := Algebra.mem_iInf.mp f.2 (-1)
    simp only [AlgHom.mem_equalizer, AlgHom.id_apply] at hf
    simp [pt, RingHom.mem_ker, hev, hf]

/-- `C = W\A¹` is not the line itself: the coordinate `X` of `A¹` is not a global function on `C`
(read in `Γ(Spec ℚ[X]) = ℚ[X]`), since `Γ(C)` consists of sign-invariant polynomials. Catalogue:
rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem X_not_mem_range_Γ_adjointQuotient_sign :
    SymmetricAlgebra.ι ℚ _ X ∉
      Set.range fun p : Γ(signRep.adjointQuotient, ⊤) => ((Scheme.ΓSpecIso _).hom p : S) := by
  rintro ⟨p, hp⟩
  exact X_not_mem_polynomialFunctionInvariants_sign (hp ▸ ((Scheme.ΓSpecIso _).hom p).2)

/-- For the trivial action `C` is the line itself: `Γ(C) ≅ ℚ[X]`. Catalogue:
rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem adjointQuotient_trivial_Γ :
    Nonempty (Γ((Representation.trivial ℚ ℤˣ ℚ).adjointQuotient, ⊤) ≅ CommRingCat.of S) :=
  ⟨Scheme.ΓSpecIso _ ≪≫
    ((Subalgebra.equivOfEq _ _ (polynomialFunctionInvariants_trivial ℤˣ ℚ)).trans
      Subalgebra.topEquiv).toRingEquiv.toCommRingCatIso⟩

section Agreement

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- `Inv(V) = symInvariants (ρ.dual)`. Catalogue: rt-def-adjoint-quotient-2. -/
theorem symInvariants_dual :
    symInvariants (Representation.dual ρ) = ρ.polynomialFunctionInvariants :=
  rfl

/-- `C = characteristicVariety (ρ.dual)`. Catalogue:
rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem adjointQuotient_eq_characteristicVariety :
    ρ.adjointQuotient = characteristicVariety (Representation.dual ρ) :=
  rfl

/-- `quotientMap = chevalleyMap (ρ.dual)`. Catalogue: rt-def-adjoint-quotient-2. -/
theorem quotientMap_eq_chevalleyMap : ρ.quotientMap = chevalleyMap (Representation.dual ρ) :=
  rfl

end Agreement

/-- Restricting `X²` to `𝔥 = ℚ` (all of it) gives a nonzero polynomial. Catalogue:
rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem chevalleyRestriction_top_ne_zero :
    signRep.chevalleyRestriction ⊤ ⟨Xsq, Xsq_mem_polynomialFunctionInvariants_sign⟩ ≠ 0 :=
  fun h => by
  have := congrArg (SymmetricAlgebra.lift
    (Module.Dual.eval ℚ (⊤ : Submodule ℚ ℚ) ⟨1, Submodule.mem_top⟩)) h
  simp [Representation.chevalleyRestriction, Xsq, X] at this

/-- Restricting `X²` to `𝔥 = 0` gives `0`. Catalogue:
rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem chevalleyRestriction_bot :
    signRep.chevalleyRestriction ⊥ ⟨Xsq, Xsq_mem_polynomialFunctionInvariants_sign⟩ = 0 := by
  have h0 : (⊥ : Submodule ℚ ℚ).subtype.dualMap X = 0 := by
    ext ⟨x, hx⟩
    simp [(Submodule.mem_bot ℚ).mp hx]
  simp [Representation.chevalleyRestriction, Xsq, h0]

/-- `sl₂(ℚ)`, the traceless `2 × 2` matrices. -/
abbrev sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

/-- A traceless `2 × 2` matrix has `A₁₁ = -A₀₀`. -/
lemma sl2_apply_one_one (A : sl2) : A.val 1 1 = -A.val 0 0 := by
  have h : Matrix.trace A.val = 0 := A.2
  rw [Matrix.trace_fin_two] at h
  linarith

/-- The adjoint action `A ↦ g A g⁻¹` of `SL₂(ℚ)` on `sl₂(ℚ)`. -/
noncomputable def slConj : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) sl2 where
  toFun g :=
    { toFun A := ⟨g.val * A.val * (g⁻¹).val, by
        show Matrix.trace (g.val * A.val * (g⁻¹).val) = 0
        rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
        exact A.2⟩
      map_add' A B := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' c A := Subtype.ext (by simp) }
  map_one' := by ext A : 2; simp
  map_mul' g h := by
    ext A : 2
    simp [Matrix.mul_assoc]

/-- The entry `(i, j)` of `A ∈ sl₂` as a linear form (`a, b, c` for `[[a, b], [c, -a]]`). -/
def coord (i j : Fin 2) : Module.Dual ℚ sl2 where
  toFun A := A.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `coord i j A = A i j`. -/
lemma coord_apply (i j : Fin 2) (A : sl2) : coord i j A = A.val i j :=
  rfl

/-- The determinant `-a² - bc` of `[[a, b], [c, -a]]`, a polynomial function on `sl₂`. -/
noncomputable def detPoly : SymmetricAlgebra ℚ (Module.Dual ℚ sl2) :=
  -(SymmetricAlgebra.ι ℚ _ (coord 0 0) * SymmetricAlgebra.ι ℚ _ (coord 0 0)) -
    SymmetricAlgebra.ι ℚ _ (coord 0 1) * SymmetricAlgebra.ι ℚ _ (coord 1 0)

/-- `slConj g A = g A adj(g)`. -/
lemma slConj_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) (A : sl2) :
    (slConj g A).val = g.val * A.val * Matrix.adjugate g.val := by
  simp [slConj, Matrix.SpecialLinearGroup.coe_inv]

/-- `a ∘ Ad(g)` for `g = [[p, q], [r, s]]`. -/
lemma coord00_comp (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    coord 0 0 ∘ₗ slConj g = (g 0 0 * g 1 1 + g 0 1 * g 1 0) • coord 0 0 -
      (g 0 0 * g 1 0) • coord 0 1 + (g 0 1 * g 1 1) • coord 1 0 := by
  ext A
  simp only [LinearMap.comp_apply, coord_apply, slConj_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sl2_apply_one_one A]
  ring

/-- `b ∘ Ad(g)` for `g = [[p, q], [r, s]]`. -/
lemma coord01_comp (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    coord 0 1 ∘ₗ slConj g = (-2 * g 0 0 * g 0 1) • coord 0 0 +
      (g 0 0 * g 0 0) • coord 0 1 - (g 0 1 * g 0 1) • coord 1 0 := by
  ext A
  simp only [LinearMap.comp_apply, coord_apply, slConj_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sl2_apply_one_one A]
  ring

/-- `c ∘ Ad(g)` for `g = [[p, q], [r, s]]`. -/
lemma coord10_comp (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    coord 1 0 ∘ₗ slConj g = (2 * g 1 0 * g 1 1) • coord 0 0 -
      (g 1 0 * g 1 0) • coord 0 1 + (g 1 1 * g 1 1) • coord 1 0 := by
  ext A
  simp only [LinearMap.comp_apply, coord_apply, slConj_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sl2_apply_one_one A]
  ring

/-- The determinant is `SL₂`-invariant (`det(g⁻¹ A g) = det(g)⁻¹ det(A) det(g)`). -/
lemma detPoly_mem : detPoly ∈ Representation.polynomialFunctionInvariants slConj := by
  refine Algebra.mem_iInf.mpr fun g => ?_
  simp only [AlgHom.mem_equalizer, AlgHom.id_apply, Representation.polynomialFunctionAction]
  have hdet : g⁻¹ 0 0 * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0 = 1 := by
    have := (g⁻¹).2
    rwa [Matrix.det_fin_two] at this
  simp only [detPoly, map_sub, map_neg, map_mul, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, LinearMap.dualMap_apply', coord00_comp, coord01_comp, coord10_comp,
    map_add, map_sub, map_smul, Algebra.smul_def, map_mul, map_neg, map_ofNat]
  have hd := congrArg (algebraMap ℚ (SymmetricAlgebra ℚ (Module.Dual ℚ sl2))) hdet
  simp only [map_sub, map_mul, map_one] at hd
  linear_combination
    (algebraMap ℚ _ (g⁻¹ 0 0) * algebraMap ℚ _ (g⁻¹ 1 1) -
      algebraMap ℚ _ (g⁻¹ 0 1) * algebraMap ℚ _ (g⁻¹ 1 0) + 1) *
      (-(SymmetricAlgebra.ι ℚ _ (coord 0 0) * SymmetricAlgebra.ι ℚ _ (coord 0 0)) -
        SymmetricAlgebra.ι ℚ _ (coord 0 1) * SymmetricAlgebra.ι ℚ _ (coord 1 0)) * hd

/-- The diagonal Cartan `𝔥 = {A ∈ sl₂ | b = c = 0}`. -/
def cartan : Submodule ℚ sl2 := LinearMap.ker (coord 0 1) ⊓ LinearMap.ker (coord 1 0)

/-- The coordinate `X = a|𝔥` on the diagonal Cartan. -/
def cartanX : Module.Dual ℚ cartan := coord 0 0 ∘ₗ cartan.subtype

/-- `H = diag(1, -1) ∈ 𝔥`. -/
def diagH : cartan := ⟨⟨(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ), by
  show Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) = 0
  simp [Matrix.trace_fin_two]⟩, by simp [cartan, coord_apply]⟩

/-- For `𝔤 = sl₂` with `SL₂(ℚ)` acting by conjugation, the determinant `-a² - bc` is an invariant
polynomial, and its Chevalley restriction to the diagonal Cartan is `-X²` (`X = a|𝔥`), which is
nonzero. Catalogue: rt-def-chevalley-restriction-theorem-adjoint-quotient. -/
theorem chevalleyRestriction_sl2_det :
    Representation.chevalleyRestriction slConj cartan ⟨detPoly, detPoly_mem⟩ =
        -(SymmetricAlgebra.ι ℚ _ cartanX * SymmetricAlgebra.ι ℚ _ cartanX) ∧
      Representation.chevalleyRestriction slConj cartan ⟨detPoly, detPoly_mem⟩ ≠ 0 := by
  have hb : cartan.subtype.dualMap (coord 0 1) = 0 := LinearMap.ext fun x => x.2.1
  have h : Representation.chevalleyRestriction slConj cartan ⟨detPoly, detPoly_mem⟩ =
      -(SymmetricAlgebra.ι ℚ _ cartanX * SymmetricAlgebra.ι ℚ _ cartanX) := by
    simp [Representation.chevalleyRestriction, detPoly, hb, cartanX, LinearMap.dualMap_apply']
  refine ⟨h, fun h0 => ?_⟩
  have := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ cartan diagH)) (h.symm.trans h0)
  simp [cartanX, diagH, coord_apply] at this

/-- For the trivial action `Inv = Sym`, so the inclusion is onto. -/
lemma val_surjective_trivial :
    Function.Surjective
      (Representation.trivial ℚ Unit ℚ).polynomialFunctionInvariants.val.toRingHom :=
  fun p => ⟨⟨p, by rw [polynomialFunctionInvariants_trivial]; trivial⟩, rfl⟩

/-- `M = T`: the origin of `𝔱 = ℚ` (where the root `X` vanishes) is not in `a°_T`. Catalogue:
rt-def-regular-locus-am. -/
theorem origin_not_mem_leviRegularLocus :
    PrimeSpectrum.comap (Representation.trivial ℚ Unit ℚ).polynomialFunctionInvariants.val.toRingHom
      (pt 0) ∉ (Representation.trivial ℚ Unit ℚ).leviRegularLocus (fun _ : Unit => X) ∅ := by
  rintro ⟨x, hx, hxe⟩
  obtain rfl := PrimeSpectrum.comap_injective_of_surjective _ val_surjective_trivial hxe
  exact hx () (Set.notMem_empty ()) (by simp [pt, RingHom.mem_ker, ev_ι, X])

/-- `M = T`: the generic point of `𝔱` lies in `a°_T` (the classical regular locus is nonempty).
Catalogue: rt-def-regular-locus-am. -/
theorem generic_mem_leviRegularLocus :
    PrimeSpectrum.comap (Representation.trivial ℚ Unit ℚ).polynomialFunctionInvariants.val.toRingHom
      generic ∈ (Representation.trivial ℚ Unit ℚ).leviRegularLocus (fun _ : Unit => X) ∅ :=
  ⟨generic, fun _ _ h => ι_X_ne_zero ((Submodule.mem_bot ℚ).mp h), rfl⟩

/-- `M = G` (every root is a root of `M`): `𝔱°_G` is everything. Catalogue:
rt-def-regular-locus-am. -/
theorem rootRegularLocus_univ {ι : Type*} (α : ι → Module.Dual ℚ ℚ) :
    Representation.rootRegularLocus α Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ i hi => (hi (Set.mem_univ i)).elim

/-- `ℚ` in degree `0`, `0` in the other degrees. -/
def single0 : GradedObject ℕ (ModuleCat.{0} ℚ)
  | 0 => ModuleCat.of ℚ ℚ
  | _ + 1 => ModuleCat.of ℚ PUnit

/-- `ℚ` in every degree `ν ∈ ℕ` is not a finitely generated graded module. Catalogue:
rt-not-category-x-graded-k-modules-functor-f. -/
theorem not_isFinitelyGenerated_const :
    ¬ GradedObject.IsFinitelyGenerated.{0, 0, 0} ℚ ℕ (fun _ => ModuleCat.of ℚ ℚ) := fun h => by
  have : {ν : ℕ | Nontrivial (ModuleCat.of ℚ ℚ)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => (inferInstance : Nontrivial ℚ)
  exact Set.infinite_univ (this ▸ h.1)

/-- `ℚ` in degree `0` (and `0` elsewhere) is a finitely generated graded module. Catalogue:
rt-not-category-x-graded-k-modules-functor-f. -/
theorem isFinitelyGenerated_single :
    GradedObject.IsFinitelyGenerated.{0, 0, 0} ℚ ℕ single0 := by
  refine ⟨(Set.finite_singleton 0).subset fun n hn => ?_, fun n => ?_⟩
  · rcases n with _ | n
    · exact Set.mem_singleton 0
    · exact (not_nontrivial PUnit hn).elim
  · rcases n with _ | n
    · exact (inferInstance : Module.Finite ℚ ℚ)
    · exact (inferInstance : Module.Finite ℚ PUnit)

/-- No object of `Mod_ℚ(ℕ)` is nonzero in every degree. Catalogue:
rt-not-category-x-graded-k-modules-functor-f. -/
theorem gradedFGModuleCat_exists_subsingleton (M : GradedObject.GradedFGModuleCat.{0, 0, 0} ℚ ℕ) :
    ∃ ν, Subsingleton (M.obj ν) := by
  by_contra h
  simp only [not_exists, not_subsingleton_iff_nontrivial] at h
  have : {ν | Nontrivial (M.obj ν)} = Set.univ := Set.eq_univ_of_forall h
  exact Set.infinite_univ (this ▸ M.property.1)

/-- Assembling the pieces `M ↦ M_ν` of graded modules gives back the identity of `Mod_k(Λ)`.
Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
theorem gradedFunctor_eval (k : Type) [CommRing k] (Λ : Type) :
    GradedObject.gradedFunctor (fun ν => (GradedObject.IsFinitelyGenerated.{0, 0, 0} k Λ).ι ⋙
      GradedObject.eval ν) (fun M => M.2) = 𝟭 _ :=
  rfl

/-- Finite-dimensional `ℚ`-vector spaces. -/
abbrev FinQ := ObjectProperty.FullSubcategory fun M : ModuleCat.{0} ℚ => Module.Finite ℚ M

/-- `F_0` the inclusion of finite-dimensional spaces, `F_ν = 0` for `ν ≠ 0`. -/
noncomputable def incl0 : ℕ → FinQ ⥤ ModuleCat.{0} ℚ
  | 0 => ObjectProperty.ι _
  | _ + 1 => (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- Every value of the family `incl0` is a finitely generated graded module. -/
lemma incl0_isFinitelyGenerated (X : FinQ) :
    GradedObject.IsFinitelyGenerated.{0, 0, 0} ℚ ℕ (fun ν => (incl0 ν).obj X) := by
  refine ⟨(Set.finite_singleton 0).subset fun n hn => ?_, fun n => ?_⟩
  · rcases n with _ | n
    · exact Set.mem_singleton 0
    · exact (not_nontrivial PUnit hn).elim
  · rcases n with _ | n
    · exact X.2
    · exact (inferInstance : Module.Finite ℚ PUnit)

/-- With `F_0` the inclusion of finite-dimensional spaces and `F_ν = 0` for `ν ≠ 0`, the value of
`F = ⊕_ν F_ν` on `ℚ` is nonzero exactly in degree `0`. Catalogue:
rt-not-category-x-graded-k-modules-functor-f. -/
theorem gradedFunctor_incl0_support :
    {ν | Nontrivial (((GradedObject.gradedFunctor incl0 incl0_isFinitelyGenerated).obj
      ⟨ModuleCat.of ℚ ℚ, inferInstance⟩).obj ν)} = {0} := by
  ext ν
  rcases ν with _ | ν
  · exact iff_of_true (inferInstance : Nontrivial ℚ) rfl
  · exact iff_of_false (not_nontrivial PUnit) (Nat.succ_ne_zero ν)

section Tensor

open MonoidalCategory Limits

/-- `ℚ` in degree `n` and `0` elsewhere, as `ℚ^{[m = n]}`. -/
def lineAt (n : ℕ) : GradedObject ℕ (ModuleCat.{0} ℚ) := fun m =>
  ModuleCat.of ℚ (PLift (m = n) → ℚ)

/-- `lineAt n` is nonzero exactly in degree `n`. -/
lemma nontrivial_lineAt_iff (n m : ℕ) : Nontrivial (lineAt n m) ↔ m = n := by
  refine ⟨fun h => by_contra fun hm => ?_, fun hm => ?_⟩
  · have : Subsingleton (PLift (m = n) → ℚ) := ⟨fun f g => funext fun h => absurd h.down hm⟩
    exact not_nontrivial (PLift (m = n) → ℚ) h
  · subst hm
    exact ⟨⟨fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨rfl⟩)⟩⟩

/-- `ℚ` in degree `n` as an object of `Mod_ℚ(ℕ)`. -/
def objAt (n : ℕ) : GradedObject.GradedFGModuleCat.{0, 0, 0} ℚ ℕ :=
  ⟨lineAt n, (Set.finite_singleton n).subset fun m hm => (nontrivial_lineAt_iff n m).mp hm,
    fun m => inferInstanceAs (Module.Finite ℚ (PLift (m = n) → ℚ))⟩

/-- The coordinate `ℚ^{[i = n]} → ℚ`. -/
def coordAt (n i : ℕ) : (PLift (i = n) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := if h : i = n then f ⟨h⟩ else 0
  map_add' f g := by split_ifs <;> simp
  map_smul' c f := by split_ifs <;> simp

/-- A graded piece of a tensor product is `0` when every summand has a zero factor. -/
lemma subsingleton_tensorObj {X Y : GradedObject ℕ (ModuleCat.{0} ℚ)} (ν : ℕ)
    (h : ∀ i j, i + j = ν → Subsingleton (X i) ∨ Subsingleton (Y j)) :
    Subsingleton ((X ⊗ Y) ν) := by
  refine ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).mpr ?_)
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
  ext x
  have hx : (x : TensorProduct ℚ (X i) (Y j)) = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      rcases h i j hij with hs | hs
      · rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      · rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  simp only [ModuleCat.hom_comp, hx, map_zero]

/-- In `Mod_ℚ(ℕ)`, `ℚ` in degree `1` tensored with `ℚ` in degree `2` is nonzero exactly in degree
`3`, and the unit is `ℚ` concentrated in degree `0`. Catalogue:
rt-not-category-x-graded-k-modules-functor-f. -/
theorem tensor_objAt_one_two_support :
    {ν | Nontrivial ((objAt 1 ⊗ objAt 2).obj ν)} = {3} ∧
      {ν | Nontrivial ((𝟙_ (GradedObject.GradedFGModuleCat.{0, 0, 0} ℚ ℕ)).obj ν)} = {0} := by
  refine ⟨Set.ext fun ν => ⟨fun hν => by_contra fun h3 => ?_, fun h3 => ?_⟩,
    Set.ext fun ν => ⟨fun hν => by_contra fun h0 => ?_, fun h0 => ?_⟩⟩
  · have := subsingleton_tensorObj (X := lineAt 1) (Y := lineAt 2) ν fun i j hij => by
      by_cases hi : i = 1
      · refine .inr (not_nontrivial_iff_subsingleton.mp fun hj => h3 ?_)
        rw [nontrivial_lineAt_iff] at hj
        simp [← hij, hi, hj]
      · exact .inl (not_nontrivial_iff_subsingleton.mp fun hi' =>
          hi ((nontrivial_lineAt_iff 1 i).mp hi'))
    have : Subsingleton ((objAt 1 ⊗ objAt 2).obj ν) := this
    exact not_nontrivial _ hν
  · rw [Set.mem_singleton_iff] at h3
    subst h3
    let r : (lineAt 1 ⊗ lineAt 2) 3 ⟶ ModuleCat.of ℚ ℚ :=
      GradedObject.Monoidal.tensorObjDesc fun i j _ =>
        ModuleCat.ofHom (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (coordAt 1 i)
          (coordAt 2 j)))
    let x := GradedObject.Monoidal.ιTensorObj (lineAt 1) (lineAt 2) 1 2 3 rfl
      (TensorProduct.tmul ℚ (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ)) : TensorProduct ℚ _ _)
    have hx : r.hom x = 1 := by
      change (GradedObject.Monoidal.ιTensorObj (lineAt 1) (lineAt 2) 1 2 3 rfl ≫ r).hom _ = 1
      rw [GradedObject.Monoidal.ι_tensorObjDesc, ModuleCat.hom_ofHom]
      erw [TensorProduct.lift.tmul]
      exact mul_one (1 : ℚ)
    have hnt : Nontrivial ((lineAt 1 ⊗ lineAt 2) 3) :=
      ⟨⟨x, 0, fun h =>
        zero_ne_one ((map_zero r.hom).symm.trans ((congrArg r.hom h).symm.trans hx))⟩⟩
    exact hnt
  · have := ModuleCat.subsingleton_of_isZero
      (GradedObject.Monoidal.isInitialTensorUnitApply (C := ModuleCat.{0} ℚ) ν h0).isZero
    exact not_nontrivial _ hν
  · rw [Set.mem_singleton_iff] at h0
    subst h0
    have : Nontrivial (𝟙_ (ModuleCat.{0} ℚ)) := inferInstanceAs (Nontrivial ℚ)
    exact
      (GradedObject.Monoidal.tensorUnit₀ (C := ModuleCat.{0} ℚ)).toLinearEquiv.toEquiv.nontrivial

/-- `Mod_ℚ(ℕ)` is symmetric monoidal: in degree `3` the braiding
`ℚ[1] ⊗ ℚ[2] ≅ ℚ[2] ⊗ ℚ[1]` sends the summand `a ⊗ b` of `(1, 2)` to `b ⊗ a` in the summand of
`(2, 1)`, with no sign. Catalogue: rt-not-category-x-graded-k-modules-functor-f. -/
theorem braiding_objAt_one_two_tmul (a : lineAt 1 1) (b : lineAt 2 2) :
    ((β_ (objAt 1) (objAt 2)).hom.hom 3).hom
        (GradedObject.Monoidal.ιTensorObj (lineAt 1) (lineAt 2) 1 2 3 rfl
          (TensorProduct.tmul ℚ a b : TensorProduct ℚ _ _)) =
      GradedObject.Monoidal.ιTensorObj (lineAt 2) (lineAt 1) 2 1 3 rfl
        (TensorProduct.tmul ℚ b a : TensorProduct ℚ _ _) := by
  change (GradedObject.Monoidal.ιTensorObj (lineAt 1) (lineAt 2) 1 2 3 rfl ≫
    (GradedObject.Monoidal.braiding (lineAt 1) (lineAt 2)).hom 3).hom _ = _
  rw [GradedObject.Monoidal.braiding, GradedObject.Monoidal.ι_tensorObjDesc]
  rfl

end Tensor

section Generic

variable {k : Type} [CommRing k] {R : Type*} [Category R] {ω : R ⥤ ModuleCat.{0} k}
  {P : Type*} [Category P] (D : Rep.SatakeFiberData ω P) (V : R)

/-- Distinct degrees of the topological gradation meet in `0`. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem topologicalGradation_inf_eq_bot {i j : ℤ} (hij : i ≠ j) :
    D.topologicalGradation V i ⊓ D.topologicalGradation V j = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  simp only [Submodule.mem_inf, Rep.SatakeFiberData.topologicalGradation, Submodule.mem_comap,
    LinearMap.mem_range, LinearEquiv.coe_coe] at hx
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hx
  have hy0 : y = 0 := by
    have := congrArg (fun s => s i) (hy.trans hz.symm)
    simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij] using this
  rw [hy0, map_zero, eq_comm, LinearEquiv.map_eq_zero_iff] at hy
  simp [hy]

/-- The topological gradation exhausts `V`. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem iSup_topologicalGradation : ⨆ i, D.topologicalGradation V i = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← (D.fiberIso V).symm_apply_apply x]
  induction D.fiberIso V x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    refine Submodule.mem_iSup_of_mem i ?_
    simp only [Rep.SatakeFiberData.topologicalGradation, Submodule.mem_comap,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact ⟨a, rfl⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- Every morphism of representations `f : V ⟶ W` maps `V^top(i)` into `W^top(i)`. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem map_mem_topologicalGradation {V W : R} (f : V ⟶ W) {i : ℤ} {x : ω.obj V}
    (hx : x ∈ D.topologicalGradation V i) : (ω.map f).hom x ∈ D.topologicalGradation W i := by
  obtain ⟨y, hy⟩ := hx
  rw [LinearEquiv.coe_coe] at hy
  refine ⟨(D.hyper.map (D.sat.map f) i).hom y, ?_⟩
  change _ = D.fiberIso W ((ω.map f).hom x)
  rw [D.fiberIso_natural f x, ← hy, DirectSum.lmap_lof]

/-- `V = ⊕_i V^top(i)` is an internal direct sum. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem isInternal_topologicalGradation : DirectSum.IsInternal (D.topologicalGradation V) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨fun i => ?_, iSup_topologicalGradation D V⟩
  have hle : ⨆ (j) (_ : j ≠ i), D.topologicalGradation V j ≤
      LinearMap.ker (DirectSum.component k ℤ _ i ∘ₗ (D.fiberIso V).toLinearMap) :=
    iSup₂_le fun j hj y ⟨z, hz⟩ => by
      change DirectSum.component k ℤ _ i (D.fiberIso V y) = 0
      rw [LinearEquiv.coe_coe] at hz
      rw [← hz, DirectSum.component.of, dif_neg hj]
  refine Submodule.disjoint_def.mpr fun x ⟨y, hy⟩ hx' => ?_
  rw [LinearEquiv.coe_coe] at hy
  have h0 : DirectSum.component k ℤ _ i (D.fiberIso V x) = 0 := hle hx'
  rw [← hy, DirectSum.component.lof_self] at h0
  rw [← (D.fiberIso V).map_eq_zero_iff, ← hy, h0, map_zero]

/-- Every object `X` of `P` carries the topological gradation of some representation:
`V^top(i) ≅ H^i(X)` for all `i` (`sat` is essentially surjective). Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem exists_topologicalGradation_iso (X : P) :
    ∃ V : R, ∀ i, Nonempty (D.topologicalGradation V i ≃ₗ[k] D.hyper.obj X i) := by
  have := D.isEquivalence
  set W := D.sat.objPreimage X
  refine ⟨W, fun i => ⟨?_⟩⟩
  let ι := DirectSum.lof k ℤ (fun j => D.hyper.obj (D.sat.obj W) j) i
  have e₁ : D.topologicalGradation W i ≃ₗ[k] LinearMap.range ι :=
    (D.fiberIso W).ofSubmodules _ _
      (Submodule.map_comap_eq_of_surjective (D.fiberIso W).surjective _)
  have e₂ : LinearMap.range ι ≃ₗ[k] D.hyper.obj (D.sat.obj W) i :=
    (LinearEquiv.ofInjective ι (DirectSum.of_injective i)).symm
  exact e₁.trans (e₂.trans
    (Pi.isoApp (D.hyper.mapIso (D.sat.objObjPreimageIso X)) i).toLinearEquiv)

/-- If the fibre functor takes finite values (`R = FDRep k G^∨`), every object of `P` has
finite-dimensional total hypercohomology `⊕_i H^i(X)`, as for `P(Gr)`. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem finite_hyper_of_finite (hω : ∀ V : R, Module.Finite k (ω.obj V)) (X : P) :
    Module.Finite k (DirectSum ℤ fun i => D.hyper.obj X i) := by
  have := D.isEquivalence
  set W := D.sat.objPreimage X
  have e := D.hyper.mapIso (D.sat.objObjPreimageIso X)
  have := hω W
  exact Module.Finite.equiv ((D.fiberIso W).trans
    (DFinsupp.mapRange.linearEquiv fun i => (Pi.isoApp e i).toLinearEquiv))

end Generic

section Parity

/-- The sign `(-1)^e` of `e ∈ ℤ/2`. -/
def sgn (e : ZMod 2) : ℚ := if e = 0 then 1 else -1

/-- `ℤ/2 = {0, 1}`. -/
lemma zmod_two_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

/-- `sgn 0 = 1`. -/
lemma sgn_zero : sgn 0 = 1 := if_pos rfl

/-- `sgn 1 = -1`. -/
lemma sgn_one : sgn 1 = -1 := if_neg (by decide)

/-- `sgn e ^ 2 = 1`. -/
lemma sgn_mul_self (e : ZMod 2) : sgn e * sgn e = 1 := by
  rcases zmod_two_cases e with rfl | rfl <;> norm_num [sgn_zero, sgn_one]

/-- Distinct signs multiply to `-1`. -/
lemma sgn_mul_of_ne {e e' : ZMod 2} (h : e' ≠ e) : sgn e' * sgn e = -1 := by
  rcases zmod_two_cases e with rfl | rfl <;> rcases zmod_two_cases e' with rfl | rfl <;>
    simp_all [sgn_zero, sgn_one]

variable (V : Rep.{0} ℚ ℤˣ)

/-- `ρ(-1)` is an involution. -/
lemma ρ_neg_one_ρ_neg_one (v : V) : V.ρ (-1) (V.ρ (-1) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

/-- The `sgn e`-eigenspace of `ρ(-1)` (`V⁺` for `e = 0`, `V⁻` for `e = 1`). -/
abbrev eig (e : ZMod 2) : Submodule ℚ V := Module.End.eigenspace (V.ρ (-1)) (sgn e)

/-- Membership in `eig V e`. -/
lemma mem_eig {e : ZMod 2} {x : V} : x ∈ eig V e ↔ V.ρ (-1) x = sgn e • x :=
  Module.End.mem_eigenspace_iff

/-- The projection `v ↦ (v + sgn e · ρ(-1) v) / 2` onto the `sgn e`-eigenspace. -/
noncomputable def proj (e : ZMod 2) : V →ₗ[ℚ] eig V e where
  toFun v := ⟨(1 / 2 : ℚ) • (v + sgn e • V.ρ (-1) v), by
    rw [mem_eig, map_smul, map_add, map_smul, ρ_neg_one_ρ_neg_one]
    rcases zmod_two_cases e with rfl | rfl <;> simp only [sgn_zero, sgn_one] <;> module⟩
  map_add' x y := by ext; simp only [map_add, Submodule.coe_add]; module
  map_smul' c x := by ext; simp only [map_smul, SetLike.val_smul, RingHom.id_apply]; module

/-- The formula for `proj`. -/
lemma proj_apply (e : ZMod 2) (v : V) :
    (proj V e v : V) = (1 / 2 : ℚ) • (v + sgn e • V.ρ (-1) v) := rfl

/-- `proj` is the identity on its eigenspace. -/
lemma proj_of_mem {e : ZMod 2} {x : V} (hx : x ∈ eig V e) : proj V e x = ⟨x, hx⟩ := by
  ext
  rw [proj_apply, (mem_eig V).mp hx, smul_smul, sgn_mul_self, one_smul, ← two_smul ℚ x, smul_smul]
  norm_num

/-- `proj` kills the other eigenspace. -/
lemma proj_of_mem_ne {e e' : ZMod 2} {x : V} (hx : x ∈ eig V e) (h : e' ≠ e) :
    proj V e' x = 0 := by
  ext
  rw [proj_apply, (mem_eig V).mp hx, smul_smul, sgn_mul_of_ne h]
  simp

/-- `v = v⁺ + v⁻`. -/
lemma proj_add (v : V) : (proj V 0 v : V) + proj V 1 v = v := by
  rw [proj_apply, proj_apply, ← smul_add]
  rw [sgn_zero, sgn_one, one_smul, neg_one_smul]
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℚ v, smul_smul]
  norm_num

/-- `proj` commutes with `ρ(-1)` up to the sign. -/
lemma proj_ρ (e : ZMod 2) (v : V) : proj V e (V.ρ (-1) v) = sgn e • proj V e v := by
  ext
  simp only [proj_apply, ρ_neg_one_ρ_neg_one, SetLike.val_smul]
  rcases zmod_two_cases e with rfl | rfl <;> simp only [sgn_zero, sgn_one] <;> module

variable {V} in
/-- Morphisms of representations preserve the eigenspaces. -/
lemma hom_mem_eig {W : Rep.{0} ℚ ℤˣ} (f : V ⟶ W) {e : ZMod 2} {x : V} (hx : x ∈ eig V e) :
    f.hom x ∈ eig W e := by
  rw [mem_eig, ← Rep.hom_comm_apply, (mem_eig V).mp hx, map_smul]

/-- Morphisms of representations commute with `proj`. -/
lemma proj_hom {W : Rep.{0} ℚ ℤˣ} (f : V ⟶ W) (e : ZMod 2) (v : V) :
    (proj W e (f.hom v) : W) = f.hom (proj V e v) := by
  rw [proj_apply, proj_apply, map_smul, map_add, map_smul, Rep.hom_comm_apply]

/-- The eigenspace decomposition `Rep ℚ ℤˣ ⥤ (ℤ/2)`-graded `ℚ`-modules,
`V ↦ (V⁺, V⁻)`, the parity shadow of the Satake functor for `PGL₂`. -/
noncomputable abbrev paritySat : Rep.{0} ℚ ℤˣ ⥤ GradedObject (ZMod 2) (ModuleCat.{0} ℚ) where
  obj V e := ModuleCat.of ℚ (eig V e)
  map f e := ModuleCat.ofHom (f.hom.toLinearMap.restrict fun _ hx => hom_mem_eig f hx)
  map_id V := by funext e; ext x; rfl
  map_comp f g := by funext e; ext x; rfl

instance : paritySat.Faithful where
  map_injective {V W f g} h := by
    refine Rep.hom_injective (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    have h0 := congrArg (fun φ => Subtype.val ((φ 0).hom (proj V 0 v) : eig W 0)) h
    have h1 := congrArg (fun φ => Subtype.val ((φ 1).hom (proj V 1 v) : eig W 1)) h
    change f.hom (proj V 0 v : V) = g.hom (proj V 0 v : V) at h0
    change f.hom (proj V 1 v : V) = g.hom (proj V 1 v : V) at h1
    change f.hom v = g.hom v
    rw [← proj_add V v, map_add, map_add, h0, h1]

instance : paritySat.Full where
  map_surjective {V W} φ := by
    let ψ : V →ₗ[ℚ] W := (eig W 0).subtype ∘ₗ (φ 0).hom ∘ₗ proj V 0 +
      (eig W 1).subtype ∘ₗ (φ 1).hom ∘ₗ proj V 1
    have hψ : ∀ (u : ℤˣ) (v : V), ψ (V.ρ u v) = W.ρ u (ψ v) := by
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, proj_ρ,
          map_smul, map_add]
        rw [(mem_eig W).mp ((φ 0).hom (proj V 0 v)).2, (mem_eig W).mp ((φ 1).hom (proj V 1 v)).2]
    refine ⟨Rep.ofHom (ψ.intertwiningMap_of_isIntertwiningMap V.ρ W.ρ hψ), ?_⟩
    funext e
    ext x
    change ψ x.val = ((φ e).hom x).val
    rcases zmod_two_cases e with rfl | rfl
    · simp [ψ, proj_of_mem V x.2, proj_of_mem_ne V x.2 (by decide : (1 : ZMod 2) ≠ 0)]
    · simp [ψ, proj_of_mem V x.2, proj_of_mem_ne V x.2 (by decide : (0 : ZMod 2) ≠ 1)]

/-- `y = -y` forces `y = 0` over `ℚ`. -/
lemma eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℚ M] {y : M} (h : y = -y) :
    y = 0 := by
  have h2 : (2 : ℚ) • y = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel y
  simpa using h2

/-- `ℤˣ` acting on `M 0 × M 1` trivially on `M 0` and by the sign on `M 1`. -/
noncomputable def repOf (M : GradedObject (ZMod 2) (ModuleCat.{0} ℚ)) :
    Representation ℚ ℤˣ ((e : ZMod 2) → M e) where
  toFun u :=
    { toFun m e := (if e = 0 then (1 : ℚ) else ((u : ℤ) : ℚ)) • m e
      map_add' _ _ := funext fun _ => smul_add _ _ _
      map_smul' _ _ := funext fun _ => smul_comm _ _ _ }
  map_one' := LinearMap.ext fun m => funext fun e => by simp
  map_mul' u v := LinearMap.ext fun m => funext fun e => by
    change (if e = 0 then (1 : ℚ) else (((u * v : ℤˣ) : ℤ) : ℚ)) • m e =
      (if e = 0 then (1 : ℚ) else ((u : ℤ) : ℚ)) • (if e = 0 then (1 : ℚ) else ((v : ℤ) : ℚ)) • m e
    split_ifs <;> simp [mul_smul]

/-- `-1` acts on `M e` by `sgn e`. -/
lemma repOf_neg_one (M : GradedObject (ZMod 2) (ModuleCat.{0} ℚ)) (m : (e : ZMod 2) → M e)
    (e : ZMod 2) : repOf M (-1) m e = sgn e • m e := by
  change (if e = 0 then (1 : ℚ) else (((-1 : ℤˣ) : ℤ) : ℚ)) • m e = sgn e • m e
  simp [sgn]

/-- The `sgn e`-eigenspace of `M 0 × M 1` is `M e`. -/
noncomputable def eigIso (M : GradedObject (ZMod 2) (ModuleCat.{0} ℚ)) (e : ZMod 2) :
    eig (Rep.of (repOf M)) e ≃ₗ[ℚ] M e where
  toFun x := x.1 e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨Pi.single e y, by
    refine (mem_eig _).mpr (funext fun e' => ?_)
    rw [Rep.of_ρ, repOf_neg_one]
    by_cases h : e' = e
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]⟩
  left_inv x := by
    refine Subtype.ext (funext fun e' => ?_)
    by_cases h : e' = e
    · subst h; simp
    · have hx := congr_fun ((mem_eig _).mp x.2) e'
      rw [Rep.of_ρ, repOf_neg_one, Pi.smul_apply] at hx
      have hx' := congrArg (sgn e' • ·) hx
      simp only [smul_smul, sgn_mul_self, one_smul, sgn_mul_of_ne h, neg_one_smul] at hx'
      simp [Pi.single_eq_of_ne h, eq_zero_of_eq_neg hx']
  right_inv y := by simp

instance : paritySat.EssSurj where
  mem_essImage M := ⟨Rep.of (repOf M), ⟨GradedObject.isoMk _ _ fun e => (eigIso M e).toModuleIso⟩⟩

/-- The degree-`i` piece `M 0` (if `i = 0`) `× M 1` (if `i = 1`). -/
abbrev Piece (A B : Type) (i : ℤ) : Type := (PLift (i = 0) → A) × (PLift (i = 1) → B)

/-- Hypercohomology of the parity model, `M 0` in degree `0` and `M 1` in degree `1`. -/
noncomputable abbrev parityHyper :
    GradedObject (ZMod 2) (ModuleCat.{0} ℚ) ⥤ GradedObject ℤ (ModuleCat.{0} ℚ) where
  obj M i := ModuleCat.of ℚ (Piece (M 0) (M 1) i)
  map φ i := ModuleCat.ofHom
    ((LinearMap.compLeft (φ 0).hom _).prodMap (LinearMap.compLeft (φ 1).hom _))
  map_id M := by funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  map_comp φ ψ := by funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

/-- The fibre identification `V ≅ V⁺ ⊕ V⁻`, `V⁺` in degree `0` and `V⁻` in degree `1`. -/
noncomputable def parityIso : V ≃ₗ[ℚ] DirectSum ℤ (Piece (eig V 0) (eig V 1)) :=
  LinearEquiv.ofLinearMap
    (DirectSum.lof ℚ ℤ (Piece (eig V 0) (eig V 1)) 0 ∘ₗ
        (LinearMap.pi fun _ => proj V 0).prod 0 +
      DirectSum.lof ℚ ℤ (Piece (eig V 0) (eig V 1)) 1 ∘ₗ
        (0 : V →ₗ[ℚ] _).prod (LinearMap.pi fun _ => proj V 1))
    ((eig V 0).subtype ∘ₗ LinearMap.proj ⟨rfl⟩ ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ
        DirectSum.component ℚ ℤ (Piece (eig V 0) (eig V 1)) 0 +
      (eig V 1).subtype ∘ₗ LinearMap.proj ⟨rfl⟩ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ
        DirectSum.component ℚ ℤ (Piece (eig V 0) (eig V 1)) 1)
    (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun ⟨a, b⟩ => by
      by_cases h0 : i = 0
      · subst h0
        obtain rfl : b = 0 := funext fun h => absurd h.down (by decide)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
          DirectSum.component.lof_self, DirectSum.component.of]
        simp
        have e1 : (LinearMap.pi fun (_ : PLift ((0 : ℤ) = 0)) => proj V 0) ((a ⟨rfl⟩ : V)) = a := by
          funext h; rw [LinearMap.pi_apply, proj_of_mem V (a ⟨rfl⟩).2]
        have e2 : (LinearMap.pi fun (_ : PLift ((1 : ℤ) = 1)) => proj V 1) ((a ⟨rfl⟩ : V)) = 0 := by
          funext h
          rw [LinearMap.pi_apply, proj_of_mem_ne V (a ⟨rfl⟩).2 (by decide : (1 : ZMod 2) ≠ 0)]
          rfl
        rw [e1, e2, Prod.mk_zero_zero, map_zero, add_zero]
      by_cases h1 : i = 1
      · subst h1
        obtain rfl : a = 0 := funext fun h => absurd h.down (by decide)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
          DirectSum.component.lof_self, DirectSum.component.of]
        simp
        have e1 : (LinearMap.pi fun (_ : PLift ((1 : ℤ) = 1)) => proj V 1) ((b ⟨rfl⟩ : V)) = b := by
          funext h; rw [LinearMap.pi_apply, proj_of_mem V (b ⟨rfl⟩).2]
        have e2 : (LinearMap.pi fun (_ : PLift ((0 : ℤ) = 0)) => proj V 0) ((b ⟨rfl⟩ : V)) = 0 := by
          funext h
          rw [LinearMap.pi_apply, proj_of_mem_ne V (b ⟨rfl⟩).2 (by decide : (0 : ZMod 2) ≠ 1)]
          rfl
        rw [e1, e2, Prod.mk_zero_zero, map_zero, zero_add]
      have hab : ((a, b) : Piece (eig V 0) (eig V 1) i) = 0 :=
        Prod.ext (funext fun h => absurd h.down h0) (funext fun h => absurd h.down h1)
      rw [hab, map_zero, map_zero])
    (LinearMap.ext fun v => by
      simp [DirectSum.component.of]
      exact proj_add V v)

/-- The formula for `parityIso`. -/
lemma parityIso_apply (v : V) :
    parityIso V v = DirectSum.lof ℚ ℤ (Piece (eig V 0) (eig V 1)) 0 (fun _ => proj V 0 v, 0) +
      DirectSum.lof ℚ ℤ (Piece (eig V 0) (eig V 1)) 1 (0, fun _ => proj V 1 v) :=
  rfl

/-- `parityIso` is natural in morphisms of representations. -/
lemma parityIso_natural {W : Rep.{0} ℚ ℤˣ} (f : V ⟶ W) (x : V) :
    parityIso W (f.hom x) = DirectSum.lmap
      (fun i => (parityHyper.map (paritySat.map f) i).hom) (parityIso V x) := by
  rw [parityIso_apply, parityIso_apply, map_add, DirectSum.lmap_lof, DirectSum.lmap_lof]
  have k0 : (parityHyper.map (paritySat.map f) 0).hom (fun _ => proj V 0 x, 0) =
      (fun _ => proj W 0 (f.hom x), 0) :=
    Prod.ext (funext fun _ => Subtype.ext (proj_hom V f 0 x).symm)
      (funext fun h => absurd h.down (by decide))
  have k1 : (parityHyper.map (paritySat.map f) 1).hom (0, fun _ => proj V 1 x) =
      (0, fun _ => proj W 1 (f.hom x)) :=
    Prod.ext (funext fun h => absurd h.down (by decide))
      (funext fun _ => Subtype.ext (proj_hom V f 1 x).symm)
  rw [k0, k1]

/-- The forgetful functor `FDRep ℚ ℤˣ ⥤ Rep ℚ ℤˣ`. -/
noncomputable abbrev fdForget : FDRep ℚ ℤˣ ⥤ Rep.{0} ℚ ℤˣ := forget₂ (FDRep ℚ ℤˣ) (Rep ℚ ℤˣ)

/-- The fibre functor `FDRep ℚ ℤˣ ⥤ Mod_ℚ` (the underlying vector space). -/
noncomputable abbrev fdFiber : FDRep ℚ ℤˣ ⥤ ModuleCat.{0} ℚ :=
  fdForget ⋙ forget₂ (Rep ℚ ℤˣ) (ModuleCat ℚ)

/-- `P` = the finite-dimensional `(ℤ/2)`-graded `ℚ`-modules. -/
abbrev FinGraded : Type 1 := GradedObject.GradedFGModuleCat.{0, 0, 0} ℚ (ZMod 2)

/-- The underlying space of a finite-dimensional representation is finite. -/
instance (V : FDRep ℚ ℤˣ) : Module.Finite ℚ (fdForget.obj V) :=
  inferInstanceAs (Module.Finite ℚ V)

/-- The eigenspaces of a finite-dimensional representation are finite-dimensional. -/
lemma isFinitelyGenerated_paritySat (V : FDRep ℚ ℤˣ) :
    GradedObject.IsFinitelyGenerated ℚ (ZMod 2) ((fdForget ⋙ paritySat).obj V) :=
  ⟨Set.toFinite _, fun e =>
    Module.Finite.of_injective (eig (fdForget.obj V) e).subtype Subtype.val_injective⟩

/-- The eigenspace decomposition `FDRep ℚ ℤˣ ⥤ P`, `V ↦ (V⁺, V⁻)`. -/
noncomputable abbrev paritySatFD : FDRep ℚ ℤˣ ⥤ FinGraded :=
  (GradedObject.IsFinitelyGenerated ℚ (ZMod 2)).lift (fdForget ⋙ paritySat)
    isFinitelyGenerated_paritySat

instance : paritySatFD.EssSurj where
  mem_essImage M := by
    have := M.property.2
    exact ⟨FDRep.of (repOf M.obj), ⟨ObjectProperty.isoMk _
      (GradedObject.isoMk _ _ fun e => (eigIso M.obj e).toModuleIso)⟩⟩

/-- The parity model of Satake data: `G^∨ = ℤˣ` (the centre `μ₂` of `SL₂ = PGL₂^∨`),
`R = FDRep ℚ ℤˣ` with its forgetful fibre functor, `P` the finite-dimensional `(ℤ/2)`-graded
`ℚ`-modules (`π₀(Gr_{PGL₂}) = ℤ/2`), `sat` the `±1`-eigenspace decomposition `V ↦ (V⁺, V⁻)` (an
equivalence in characteristic `0`, not an identity), and hypercohomology placing `V⁺` in degree
`0` and `V⁻` in degree `1`: the parity shadow of the topological gradation `⟨2ρ, λ⟩ = λ` on
`Rep(SL₂)`, where `-1 ∈ Z(SL₂)` acts on weight `λ` by `(-1)^λ`.
Catalogue: rt-def-topological-gradation-representations-g. -/
noncomputable def paritySatakeFiberData : Rep.SatakeFiberData fdFiber FinGraded where
  sat := paritySatFD
  isEquivalence := { }
  hyper := ObjectProperty.ι _ ⋙ parityHyper
  fiberIso V := parityIso (fdForget.obj V)
  fiberIso_natural f x := parityIso_natural _ (fdForget.map f) x

/-- Satake data with finite-dimensional hypercohomology, as for `P(Gr)`, are admissible: the parity
model has `⊕_i H^i(X)` finite-dimensional for every `X`. Catalogue:
rt-def-topological-gradation-representations-g. -/
theorem exists_satakeFiberData_finite_hyper :
    ∃ D : Rep.SatakeFiberData fdFiber FinGraded,
      ∀ X, Module.Finite ℚ (DirectSum ℤ fun i => D.hyper.obj X i) :=
  ⟨paritySatakeFiberData, finite_hyper_of_finite _ fun V =>
    inferInstanceAs (Module.Finite ℚ (fdForget.obj V))⟩

/-- In the parity model the gradation is nontrivial: the trivial representation is concentrated
in degree `0`, and the sign representation in degree `1` (`V^top(1) = V`, `V^top(0) = 0`).
Catalogue: rt-def-topological-gradation-representations-g. -/
theorem parity_topologicalGradation :
    paritySatakeFiberData.topologicalGradation (FDRep.of (Representation.trivial ℚ ℤˣ ℚ)) 0 = ⊤ ∧
      paritySatakeFiberData.topologicalGradation (FDRep.of signRep) 1 = ⊤ ∧
      paritySatakeFiberData.topologicalGradation (FDRep.of signRep) 0 = ⊥ := by
  have ht : ∀ x : ℚ, x ∈ eig (fdForget.obj (FDRep.of (Representation.trivial ℚ ℤˣ ℚ))) 0 :=
    fun x => (mem_eig _).mpr (by
      rw [FDRep.forget₂_ρ, FDRep.of_ρ']
      change Representation.trivial ℚ ℤˣ ℚ (-1) (x : ℚ) = sgn 0 • (x : ℚ)
      simp [sgn_zero])
  have hs : ∀ x : ℚ, x ∈ eig (fdForget.obj (FDRep.of signRep)) 1 := fun x =>
    (mem_eig _).mpr (by
      rw [FDRep.forget₂_ρ, FDRep.of_ρ']
      change signRep (-1) (x : ℚ) = sgn 1 • (x : ℚ)
      rw [signRep_apply]; simp [sgn_one])
  have h0 : paritySatakeFiberData.topologicalGradation
      (FDRep.of (Representation.trivial ℚ ℤˣ ℚ)) 0 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ⟨(fun _ => proj _ 0 x, 0), ?_⟩
    change _ = parityIso _ x
    rw [parityIso_apply, proj_of_mem_ne _ (ht x) (by decide : (1 : ZMod 2) ≠ 0)]
    rw [show ((0, fun _ => 0) : Piece (eig (fdForget.obj
      (FDRep.of (Representation.trivial ℚ ℤˣ ℚ))) 0) (eig _ 1) 1) = 0 from rfl, map_zero, add_zero]
    rfl
  have h1 : paritySatakeFiberData.topologicalGradation (FDRep.of signRep) 1 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ⟨(0, fun _ => proj _ 1 x), ?_⟩
    change _ = parityIso _ x
    rw [parityIso_apply, proj_of_mem_ne _ (hs x) (by decide : (0 : ZMod 2) ≠ 1)]
    rw [show ((fun _ => 0, 0) : Piece (eig (fdForget.obj (FDRep.of signRep)) 0) (eig _ 1) 0) = 0
      from rfl, map_zero, zero_add]
    rfl
  refine ⟨h0, h1, ?_⟩
  have := topologicalGradation_inf_eq_bot paritySatakeFiberData (FDRep.of signRep)
    (by decide : (0 : ℤ) ≠ 1)
  rwa [h1, inf_top_eq] at this

end Parity

end AdjointQuotientGradationSanity
