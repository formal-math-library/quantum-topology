import Canon.AlgebraicGeometry.Group.Reductive.InnerForm
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Units
import Canon.Lemmas.ComplementaryLemmas.InnerTwist.Quaternion
import Canon.Lemmas.ComplementaryLemmas.InnerTwist.SpecialLinear

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- `toLin'` and the algebra equivalence `toLinAlgEquiv'` agree on `2 × 2` rational matrices. -/
theorem Matrix.toLin'_eq_toLinAlgEquiv'_fin_two (M : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix.toLin' M = Matrix.toLinAlgEquiv' M :=
  LinearMap.ext fun _ => rfl

/-- `toLin'` of the scalar matrix `c` is the scalar endomorphism `c`. -/
theorem Matrix.toLin'_algebraMap_fin_two (c : ℚ) :
    Matrix.toLin' (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) c) =
      algebraMap ℚ (Module.End ℚ (Fin 2 → ℚ)) c := by
  rw [Matrix.toLin'_eq_toLinAlgEquiv'_fin_two, AlgEquiv.commutes]

/-- `f(c ≫ e) = f_R(e)` for the comorphism `c` of `f : H → G` and `e : O(H) → R`. -/
theorem AlgebraicGeometry.AffineGroupScheme.comorphism_comp_homEquiv {k : Type} [CommRing k]
    {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    [(G ⋙ forget GrpCat).IsCorepresentable] (f : H ⟶ G) {R : CommAlgCat.{0} k}
    (e : (H ⋙ forget GrpCat).coreprX ⟶ R) :
    comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ e =
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
        ((f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv e)) := by
  have h1 : (H ⋙ forget GrpCat).corepresentableBy.homEquiv e =
      (H ⋙ forget GrpCat).map e (H ⋙ forget GrpCat).coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
  rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_comp, h1]
  congr 1
  exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) e _).symm

/-- A closed embedding `f : H → G` is injective on `R`-points. -/
theorem AlgebraicGeometry.AffineGroupScheme.injective_app_of_isClosedEmbedding {k : Type}
    [CommRing k] {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    [(G ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (R : CommAlgCat.{0} k) : Function.Injective (f.app R).hom := by
  intro x y hxy
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  have h : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ cH.homEquiv.symm x =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ cH.homEquiv.symm y := by
    rw [comorphism_comp_homEquiv, comorphism_comp_homEquiv, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact congrArg _ hxy
  have h' : cH.homEquiv.symm x = cH.homEquiv.symm y := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := hf a
    exact congrArg (fun φ => φ.hom b) h
  exact cH.homEquiv.symm.injective h'

/-- `𝔽₃ˣ` has two elements. -/
theorem ZMod.card_units_three : Fintype.card (ZMod 3)ˣ = 2 := by
  rw [ZMod.card_units_eq_totient]
  rfl

/-- A `ℂ`-algebra map commutes with conjugation by the image of `g ∈ GL₂(ℂ)`. -/
theorem Matrix.GeneralLinearGroup.map_conj_algebraMap {R S : CommAlgCat.{0} ℂ} (f : R ⟶ S)
    (g : GL (Fin 2) ℂ) (x : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.map (algebraMap ℂ S) g *
        Matrix.GeneralLinearGroup.map (f.hom : R →+* S) x *
        (Matrix.GeneralLinearGroup.map (algebraMap ℂ S) g)⁻¹ =
      Matrix.GeneralLinearGroup.map (f.hom : R →+* S)
        (Matrix.GeneralLinearGroup.map (algebraMap ℂ R) g * x *
          (Matrix.GeneralLinearGroup.map (algebraMap ℂ R) g)⁻¹) := by
  have h : Matrix.GeneralLinearGroup.map (f.hom : R →+* S)
      (Matrix.GeneralLinearGroup.map (algebraMap ℂ R) g) =
      Matrix.GeneralLinearGroup.map (algebraMap ℂ S) g := by
    ext i j
    exact f.hom.commutes _
  rw [map_mul, map_mul, map_inv, h]

namespace ComplementaryLemmas.InnerForm

open AlgebraicGroup ComplementaryLemmas.InnerTwist

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsSeparable F Ω]
  {H G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- An inner twist over an algebraic closure that is separable is an inner form. -/
def ofIsInnerTwist {ψ : AffineGroupScheme.restrictBase Ω H ≅ AffineGroupScheme.restrictBase Ω G}
    (h : IsInnerTwist ψ) : InnerForm Ω H G where
  iso := ψ
  isInner τ := by
    obtain ⟨g, hg⟩ := h τ
    exact ⟨pointMap G _ g, fun y => by rw [hg, map_mul, map_mul, map_inv]⟩

/-- Conversely, if `Ω` is algebraically closed, as over a perfect field, then `ψ ∘ τ(ψ)⁻¹` is
conjugation by a point of `G` over `Ω`: an inner form is an inner twist. -/
theorem isInnerTwist_iso (φ : InnerForm Ω H G) : IsInnerTwist φ.iso := by
  intro τ
  obtain ⟨g, hg⟩ := φ.isInner τ
  let e : Ω ≃ₐ[Ω] AlgebraicClosure Ω := AlgEquiv.ofBijective (Algebra.ofId _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let q := (G.map ((CommAlgCat.restrictScalarsAlgebraMap F Ω).map
    (CommAlgCat.ofHom e.symm.toAlgHom))).hom
  have hq (y : G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) :
      q (pointMap G (.of Ω (AlgebraicClosure Ω)) y) = y := by
    change (G.map _ ≫ G.map _).hom y = y
    rw [← G.map_comp, ← Functor.map_comp, ← CommAlgCat.ofHom_comp,
      show e.symm.toAlgHom.comp (Algebra.ofId Ω (AlgebraicClosure Ω)) = AlgHom.id Ω Ω from
        Subsingleton.elim _ _]
    simp
  refine ⟨q g, fun y => ?_⟩
  have h := congrArg q (hg y)
  rwa [hq, map_mul, map_mul, map_inv, hq] at h

section Examples

open AffineGroupScheme

/-- For every unit `a` of `Ω`, conjugation by `diag(a, 1)` makes `SL₂` an inner form of itself: it
differs from its conjugate by `τ` by conjugation by `diag(a / τ a, 1)`, and `a / τ a` has a square
root in an algebraic closure. -/
def specialLinear (F : Type u) [Field F] {Ω : Type u} [Field Ω] [Algebra F Ω] [IsSepClosed Ω]
    [Algebra.IsSeparable F Ω] (a : Ωˣ) : InnerForm Ω (SL2.functor F) (SL2.functor F) where
  iso := diagConjIso F a
  isInner τ := by
    let c := a / Units.map τ.toAlgHom.toRingHom.toMonoidHom a
    let R : CommAlgCat.{u} Ω := .of Ω (AlgebraicClosure Ω)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (algebraMap Ω (AlgebraicClosure Ω) c)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact c.ne_zero ((map_eq_zero _).1 (hs.trans (mul_zero 0)))
    obtain ⟨g, hg⟩ := exists_conj_of_isSquare F c R ⟨Units.mk0 s hs0, Units.ext hs⟩
    refine ⟨g, fun y => ?_⟩
    rw [diagConjIso_twist]
    exact (congrArg (fun f => f.hom y) ((diagConjIso F c).hom.naturality
      (CommAlgCat.ofHom (Algebra.ofId Ω (AlgebraicClosure Ω))))).symm.trans (hg _)

/-- Over the rational functions in one variable over the field with two elements some inner form of
`SL₂` is not given by points of `SL₂` over the separable closure: an algebraic closure is needed.
-/
theorem exists_not_conj {Ω : Type} [Field Ω] [Algebra (RatFunc (ZMod 2)) Ω] [IsSepClosed Ω]
    [Algebra.IsSeparable (RatFunc (ZMod 2)) Ω] :
    ∃ (φ : InnerForm Ω (SL2.functor (RatFunc (ZMod 2))) (SL2.functor (RatFunc (ZMod 2))))
      (τ : Ω ≃ₐ[RatFunc (ZMod 2)] Ω), ¬ ∃ g : (SL2.functor (RatFunc (ZMod 2))).obj
        ((CommAlgCat.restrictScalarsAlgebraMap (RatFunc (ZMod 2)) Ω).obj (.of Ω Ω)), ∀ y,
      (φ.iso.hom.app (.of Ω Ω)).hom (((SL2.functor (RatFunc (ZMod 2))).map (galoisEnd Ω τ)).hom
        ((φ.iso.inv.app (.of Ω Ω)).hom
          (((SL2.functor (RatFunc (ZMod 2))).map (galoisEnd Ω τ.symm)).hom y))) = g * y * g⁻¹ := by
  obtain ⟨a, τ, h⟩ := exists_twist_not_conj_ratFunc (Ω := Ω) (ZMod 2)
  exact ⟨specialLinear _ a, τ, h⟩

/-- The group of invertible quaternions is an inner form of `GL(2)` over the real numbers. -/
def quaternion : InnerForm ℂ (quaternionGroup ℝ) (generalLinear ℝ 2) :=
  ofIsInnerTwist isInnerTwist_quaternionIso

end Examples

end ComplementaryLemmas.InnerForm

namespace AlgebraicGroup

/-- The additive group `𝔾_a(R) = (R, +)` over `ℝ`, written multiplicatively. -/
def Ga : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The scaling `ψ_c : y ↦ c y` of `(𝔾_a)_ℂ` by `c ∈ ℂˣ`. -/
def gaScale (c : ℂˣ) : AffineGroupScheme.restrictBase ℂ Ga ≅ AffineGroupScheme.restrictBase ℂ Ga :=
  NatIso.ofComponents (fun X => MulEquiv.toGrpIso (AddEquiv.toMultiplicative
    (DistribMulAction.toAddEquiv (A := X) c))) fun {X Y} f => by
      ext x
      change Multiplicative.ofAdd (α := Y) (c • f.hom (Multiplicative.toAdd (α := X) x)) =
        Multiplicative.ofAdd (α := Y) (f.hom (c • Multiplicative.toAdd (α := X) x))
      rw [Units.smul_def, Units.smul_def, map_smul f.hom]

/-- The unit `2 ∈ ℂˣ`. -/
def twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

/-- The unit `i ∈ ℂˣ`. -/
def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- `ψ_c ∘ τ(ψ_c)⁻¹` on `𝔾_a(ℂ)` is `y ↦ c τ(c⁻¹ τ⁻¹(y))`. -/
theorem gaScale_twist (c : ℂˣ) (τ : ℂ ≃ₐ[ℝ] ℂ)
    (y : Ga.obj ((CommAlgCat.restrictScalarsAlgebraMap ℝ ℂ).obj (.of ℂ ℂ))) :
    ((gaScale c).hom.app (.of ℂ ℂ)).hom ((Ga.map (galoisEnd ℂ τ)).hom
      (((gaScale c).inv.app (.of ℂ ℂ)).hom ((Ga.map (galoisEnd ℂ τ.symm)).hom y))) =
    Multiplicative.ofAdd ((c : ℂ) * τ (((c⁻¹ : ℂˣ) : ℂ) * τ.symm (Multiplicative.toAdd y))) :=
  rfl

/-- `𝔾_a(ℂ)` is commutative: every inner automorphism is trivial. -/
theorem ga_conj_eq (g y : Ga.obj ((CommAlgCat.restrictScalarsAlgebraMap ℝ ℂ).obj (.of ℂ ℂ))) :
    g * y * g⁻¹ = y :=
  calc g * y * g⁻¹ = y * g * g⁻¹ := congrArg (· * g⁻¹) (@mul_comm (Multiplicative ℂ) _ g y)
    _ = y := mul_inv_cancel_right y g

/-- Scaling by the real number `2` is an inner twist of `𝔾_a`: `2 / τ(2) = 1`. -/
theorem gaScale_two_isInnerTwist : IsInnerTwist (gaScale twoUnit) := by
  intro τ
  refine ⟨1, fun y => (gaScale_twist twoUnit τ y).trans ?_⟩
  rw [one_mul, inv_one, mul_one]
  have h2 : τ (2 : ℂ) = 2 := map_ofNat τ 2
  simp only [Functor.comp_obj, twoUnit, Units.val_mk0, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
    h2, AlgEquiv.apply_symm_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_inv_cancel_left₀]
  rfl

/-- The inner form `(𝔾_a, ψ_2)` of `𝔾_a` (degenerate: `ψ_2` is defined over `ℝ`, `a(τ) = 1`). -/
def gaInnerFormTwo : InnerForm ℂ Ga Ga :=
  ComplementaryLemmas.InnerForm.ofIsInnerTwist gaScale_two_isInnerTwist

/-- The trivial inner twist `(G, id)` of `G`. -/
def innerFormRefl (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω]
    [Algebra.IsSeparable F Ω] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) : InnerForm Ω G G where
  iso := Iso.refl _
  isInner := by
    intro τ
    refine ⟨1, fun y => ?_⟩
    rw [one_mul, inv_one, mul_one]
    refine congrArg (pointMap G _) ?_
    change (G.map (galoisEnd Ω τ)).hom ((G.map (galoisEnd Ω τ.symm)).hom y) = y
    rw [← GrpCat.comp_apply, ← G.map_comp,
      show galoisEnd Ω τ.symm ≫ galoisEnd Ω τ = 𝟙 _ by ext; exact τ.apply_symm_apply _,
      G.map_id, GrpCat.id_apply]

/-- The general linear group `GL₂(R)` over `ℝ`, a split reductive group. -/
def GL2Real : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin 2) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (φ.hom : _ →+* _))

/-- The group `GL₂(ℂ)` of `ℂ`-points of `GL2Real`, on which `Aut(ℂ/ℝ)` acts. -/
abbrev GLC : Type := GL2Real.obj ((CommAlgCat.restrictScalarsAlgebraMap ℝ ℂ).obj (.of ℂ ℂ))

/-- The inner automorphism `ψ_g = Int(g) : x ↦ g x g⁻¹` of `(GL₂)_ℂ`, for `g ∈ GL₂(ℂ)`. -/
def glConj (g : GL (Fin 2) ℂ) :
    AffineGroupScheme.restrictBase ℂ GL2Real ≅ AffineGroupScheme.restrictBase ℂ GL2Real :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    (MulAut.conj (Matrix.GeneralLinearGroup.map (algebraMap ℂ R) g : GL (Fin 2) R)))
    fun f => GrpCat.ext fun x => Matrix.GeneralLinearGroup.map_conj_algebraMap f g x

/-- `ψ_g` on `ℂ`-points is `z ↦ g z g⁻¹`. -/
theorem glConj_hom_app (g z : GLC) : ((glConj g).hom.app (.of ℂ ℂ)).hom z = g * z * g⁻¹ := rfl

/-- `ψ_g⁻¹` on `ℂ`-points is `z ↦ g⁻¹ z g`. -/
theorem glConj_inv_app (g z : GLC) : ((glConj g).inv.app (.of ℂ ℂ)).hom z = g⁻¹ * z * g :=
  MulAut.conj_symm_apply (G := GLC) g z

/-- `ψ_g ∘ τ(ψ_g)⁻¹ = Int(g τ(g)⁻¹)` on `GL₂(ℂ)`. -/
theorem glConj_twist (g : GLC) (τ : ℂ ≃ₐ[ℝ] ℂ) (y : GLC) :
    ((glConj g).hom.app (.of ℂ ℂ)).hom ((GL2Real.map (galoisEnd ℂ τ)).hom
      (((glConj g).inv.app (.of ℂ ℂ)).hom ((GL2Real.map (galoisEnd ℂ τ.symm)).hom y))) =
    (g * (τ • g)⁻¹) * y * (g * (τ • g)⁻¹)⁻¹ := by
  have hτ : (GL2Real.map (galoisEnd ℂ τ)).hom ((GL2Real.map (galoisEnd ℂ τ.symm)).hom y) = y := by
    rw [← GrpCat.comp_apply, ← GL2Real.map_comp,
      show galoisEnd ℂ τ.symm ≫ galoisEnd ℂ τ = 𝟙 _ by ext; exact τ.apply_symm_apply _,
      GL2Real.map_id, GrpCat.id_apply]
  rw [glConj_inv_app, glConj_hom_app, map_mul, map_mul, hτ, map_inv]
  change g * ((τ • g)⁻¹ * y * τ • g) * g⁻¹ = _
  group

/-- The coboundary `τ ↦ g τ(g)⁻¹ : Aut(ℂ/ℝ) → GL₂(ℂ)`, a continuous crossed homomorphism. -/
def glCocycle (g : GLC) : ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) GLC where
  toFun τ := g * (τ • g)⁻¹
  map_mul' σ τ := by
    rw [smul_mul', smul_inv', mul_smul]
    group
  isLocallyConstant' := IsLocallyConstant.of_discrete _

/-- The element `diag(i, 1) ∈ GL₂(ℂ)`. -/
def diagI : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![Complex.I, 0; 0, 1] (by
    rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact Complex.I_ne_zero)

/-- The element `diag(-1, 1) ∈ GL₂(ℂ)`. -/
def diagNegOne : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]
    norm_num)

/-- The unipotent element `[[1, 1], [0, 1]] ∈ GL₂(ℂ)`. -/
def upperUnipotent : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by
    rw [Matrix.det_fin_two_of]
    norm_num)

/-- `a(conj) = diag(i, 1) · conj(diag(i, 1))⁻¹ = diag(-1, 1)`. -/
theorem glCocycle_diagI_conjAe :
    (glCocycle diagI).toFun Complex.conjAe = show GLC from diagNegOne := by
  show (diagI * (Matrix.GeneralLinearGroup.map (Complex.conjAe : ℂ →+* ℂ) diagI)⁻¹ :
    GL (Fin 2) ℂ) = diagNegOne
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagI, diagNegOne, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Units.val_mul,
      Matrix.GeneralLinearGroup.map_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, RingHom.coe_coe,
      Complex.conjAe_coe, Complex.conj_I, map_zero, map_one, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]

/-- `diag(-1, 1) [[1, 1], [0, 1]] diag(-1, 1)⁻¹ = [[1, -1], [0, 1]]`. -/
theorem diagNegOne_conj_upperUnipotent :
    diagNegOne * upperUnipotent * diagNegOne⁻¹ = upperUnipotent⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [upperUnipotent, diagNegOne, Fin.zero_eta, Fin.isValue, Fin.mk_one, Units.val_mul,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, neg_smul, one_smul, Matrix.neg_cons,
      Matrix.neg_empty, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, zero_add,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_neg,
      mul_one, mul_zero, neg_zero, neg_add_cancel]

/-- `[[1, 1], [0, 1]]` is not an involution. -/
theorem upperUnipotent_inv_ne : upperUnipotent⁻¹ ≠ upperUnipotent := by
  intro h
  have h1 : upperUnipotent * upperUnipotent = 1 := by
    simpa only [h] using inv_mul_cancel upperUnipotent
  have h2 := congrArg (fun x : GL (Fin 2) ℂ => (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
  simp only [upperUnipotent, Fin.isValue, Units.val_mul,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_one, Units.val_one, ne_eq,
    zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, add_self_eq_zero, one_ne_zero] at h2

/-- Non-instance: scaling by `i` is not an inner twist of `𝔾_a`, since
`ψ_i ∘ conj(ψ_i)⁻¹ = i · conj(i)⁻¹ = -1 ≠ 1` while `𝔾_a` has no nontrivial inner automorphism. -/
theorem not_exists_innerForm_gaScale_iUnit :
    ¬ ∃ φ : InnerForm ℂ Ga Ga, φ.iso = gaScale iUnit := by
  rintro ⟨φ, hφ⟩
  obtain ⟨g, hg⟩ := ComplementaryLemmas.InnerForm.isInnerTwist_iso φ Complex.conjAe
  rw [hφ] at hg
  have h := ((gaScale_twist iUnit Complex.conjAe (Multiplicative.ofAdd (α := ℂ) 1)).symm.trans
    (hg (Multiplicative.ofAdd (α := ℂ) 1))).trans (ga_conj_eq g _)
  have h' : Complex.I * Complex.conjAe (Complex.I⁻¹ * Complex.conjAe.symm 1) = 1 :=
    congrArg Multiplicative.toAdd h
  norm_num [Complex.conjAe_coe, map_inv₀, Complex.conj_I, Complex.inv_I] at h'

/-- The inner form `(GL₂, Int(diag(i, 1)))` of `GL₂` over `ℝ`, with `Ω = ℂ`: `ψ` is not defined
over `ℝ`, and `ψ ∘ conj(ψ)⁻¹ = Int(a(conj))` with `a(conj) = diag(-1, 1)` not central. -/
def glInnerForm : InnerForm ℂ GL2Real GL2Real :=
  ComplementaryLemmas.InnerForm.ofIsInnerTwist fun τ =>
    ⟨(glCocycle diagI).toFun τ, glConj_twist diagI τ⟩

/-- `ψ ∘ conj(ψ)⁻¹ = Int(diag(-1, 1))` for `ψ = Int(diag(i, 1))` on `GL₂(ℂ)`. -/
theorem glInnerForm_twist_conjAe (y : GLC) :
    (glInnerForm.iso.hom.app (.of ℂ ℂ)).hom ((GL2Real.map (galoisEnd ℂ Complex.conjAe)).hom
      ((glInnerForm.iso.inv.app (.of ℂ ℂ)).hom
        ((GL2Real.map (galoisEnd ℂ Complex.conjAe.symm)).hom y))) =
    (show GLC from diagNegOne) * y * (show GLC from diagNegOne)⁻¹ := by
  rw [← glCocycle_diagI_conjAe]
  exact glConj_twist diagI _ y

/-- The twist `ψ ∘ conj(ψ)⁻¹` of the model sends `[[1, 1], [0, 1]]` to its inverse
`[[1, -1], [0, 1]]`, not to itself: `ψ` is not defined over `ℝ` (unlike `ψ_2` on `𝔾_a`), and
the inner automorphism `Int(a(conj))` is not the identity. -/
theorem glInnerForm_twist_conjAe_upperUnipotent :
    (glInnerForm.iso.hom.app (.of ℂ ℂ)).hom ((GL2Real.map (galoisEnd ℂ Complex.conjAe)).hom
      ((glInnerForm.iso.inv.app (.of ℂ ℂ)).hom
        ((GL2Real.map (galoisEnd ℂ Complex.conjAe.symm)).hom (show GLC from upperUnipotent)))) =
    (show GLC from upperUnipotent)⁻¹ ∧
      (show GLC from upperUnipotent)⁻¹ ≠ show GLC from upperUnipotent := by
  rw [glInnerForm_twist_conjAe]
  exact ⟨diagNegOne_conj_upperUnipotent, upperUnipotent_inv_ne⟩

/-- The inner form `(𝔾_a, ψ_2)` exists: scaling by a real number is inner. -/
theorem exists_innerForm_gaScale_two : ∃ φ : InnerForm ℂ Ga Ga, φ.iso = gaScale twoUnit :=
  ⟨gaInnerFormTwo, rfl⟩

/-- The strong inner form `(𝔾_a, ψ_2, ξ = 1)` of `𝔾_a` (degenerate: `ξ` is trivial). -/
def gaStrongInnerFormTwo : StrongInnerForm ℂ Ga Ga where
  iso := gaScale twoUnit
  cocycle := 1
  conj_eq τ y := by
    obtain ⟨g, hg⟩ := gaScale_two_isInnerTwist τ
    rw [hg y, ga_conj_eq, ga_conj_eq]

/-- The strong inner form `(GL₂, Int(diag(i, 1)), ξ)` of `GL₂` over `ℝ`, `Ω = ℂ`, with the
cocycle `ξ(τ) = diag(i, 1) τ(diag(i, 1))⁻¹`, so `ξ(conj) = diag(-1, 1)`. -/
def glStrongInnerForm : StrongInnerForm ℂ GL2Real GL2Real where
  iso := glConj diagI
  cocycle := glCocycle diagI
  conj_eq := glConj_twist diagI

/-- The cocycle of the model is not trivial: `ξ(conj) = diag(-1, 1)`, which does not
commute with `[[1, 1], [0, 1]]` (it is not central in `GL₂(ℂ)`). -/
theorem glStrongInnerForm_cocycle_conjAe :
    glStrongInnerForm.cocycle.toFun Complex.conjAe = (show GLC from diagNegOne) ∧
      ¬ ∀ y : GLC, glStrongInnerForm.cocycle.toFun Complex.conjAe * y =
        y * glStrongInnerForm.cocycle.toFun Complex.conjAe := by
  refine ⟨glCocycle_diagI_conjAe, fun h => upperUnipotent_inv_ne ?_⟩
  have hc : diagNegOne * upperUnipotent = upperUnipotent * diagNegOne :=
    glCocycle_diagI_conjAe ▸ h upperUnipotent
  rw [← diagNegOne_conj_upperUnipotent, hc, mul_inv_cancel_right]

/-- The inner form underlying the model strong inner form is the model inner form. -/
theorem glStrongInnerForm_toInnerForm : glStrongInnerForm.toInnerForm = glInnerForm := rfl

/-- Non-instance: no cocycle `ξ` makes `(𝔾_a, ψ_i, ξ)` a strong inner form. -/
theorem not_exists_strongInnerForm_gaScale_iUnit :
    ¬ ∃ S : StrongInnerForm ℂ Ga Ga, S.iso = gaScale iUnit := by
  rintro ⟨S, hS⟩
  exact not_exists_innerForm_gaScale_iUnit ⟨S.toInnerForm, hS⟩

/-- The cocycle of a strong inner form is a crossed homomorphism, so `ξ(1) = 1`. -/
theorem StrongInnerForm.cocycle_one {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    [IsSepClosed Ω] [Algebra.IsSeparable F Ω] {H G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (S : StrongInnerForm Ω H G) : S.cocycle.toFun 1 = 1 := by
  have h := S.cocycle.map_mul' 1 1
  rw [one_mul, one_smul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- The strong inner form `(𝔾_a, ψ_2, 1)` has underlying inner twist `ψ_2`. -/
theorem exists_strongInnerForm_gaScale_two :
    ∃ S : StrongInnerForm ℂ Ga Ga, S.iso = gaScale twoUnit :=
  ⟨gaStrongInnerFormTwo, rfl⟩

end AlgebraicGroup

namespace AlgebraicGeometry.AffineGroupScheme

/-- A closed subgroup `T ≅ 𝔾_m^n` of `G` gives `n ≤ rk_K G`, when the ranks of such subgroups are
bounded (as they are for an algebraic group). -/
theorem le_splitRank {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (T : ClosedSubgroup G) {n : ℕ}
    (e : T.group ≅ splitTorus K n)
    (hb : BddAbove {m | ∃ T : ClosedSubgroup G, Nonempty (T.group ≅ splitTorus K m)}) :
    n ≤ splitRank G :=
  le_csSup hb ⟨T, ⟨e⟩⟩

/-- A closed subgroup `T ≅ 𝔾_m^m` of `𝔾_m^n` over `𝔽₃` has `m ≤ n`: it is injective on
`𝔽₃`-points, and `|(𝔽₃ˣ)^m| = 2^m`. -/
theorem le_of_closedSubgroup_splitTorus_zmodThree {n m : ℕ}
    (T : ClosedSubgroup (splitTorus (ZMod 3) n)) (e : T.group ≅ splitTorus (ZMod 3) m) :
    m ≤ n := by
  let R : CommAlgCat.{0} (ZMod 3) := .of (ZMod 3) (ZMod 3)
  let f : (Fin m → (ZMod 3)ˣ) → (Fin n → (ZMod 3)ˣ) :=
    fun x => (T.ι.app R).hom ((e.inv.app R).hom x)
  have he : Function.Injective (e.inv.app R).hom := fun x y hxy => by
    have := congrArg (e.hom.app R).hom hxy
    rwa [← GrpCat.comp_apply, ← GrpCat.comp_apply, Iso.inv_hom_id_app, GrpCat.id_apply,
      GrpCat.id_apply] at this
  have hf : Function.Injective f :=
    (T.isClosedEmbedding.injective_app R).comp he
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card_units_three] at hc
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hc

/-- The split torus `𝔾_m^n` over `𝔽₃` has split rank `n`. -/
theorem splitRank_splitTorus_zmodThree (n : ℕ) : splitRank (splitTorus (ZMod 3) n) = n := by
  have hmem : n ∈ {m | ∃ T : ClosedSubgroup (splitTorus (ZMod 3) n),
      Nonempty (T.group ≅ splitTorus (ZMod 3) m)} :=
    ⟨⟨splitTorus (ZMod 3) n, 𝟙 _, isClosedEmbedding_id _⟩, ⟨Iso.refl _⟩⟩
  have hub : ∀ m ∈ {m | ∃ T : ClosedSubgroup (splitTorus (ZMod 3) n),
      Nonempty (T.group ≅ splitTorus (ZMod 3) m)}, m ≤ n := by
    rintro m ⟨T, ⟨e⟩⟩
    exact le_of_closedSubgroup_splitTorus_zmodThree T e
  exact le_antisymm (csSup_le ⟨n, hmem⟩ hub) (le_csSup ⟨n, hub⟩ hmem)

/-- `rk_{𝔽₃} 𝔾_m^2 = 2`. -/
theorem splitRank_splitTorus_zmodThree_two : splitRank (splitTorus (ZMod 3) 2) = 2 :=
  splitRank_splitTorus_zmodThree 2

open IsDedekindDomain NumberField in
/-- `v ∈ S_ram(G)` exactly when `G_{F_v}` is not unramified over `𝒪_v`. -/
theorem mem_ramifiedPlaces_iff {F : Type u} [Field F] [NumberField F]
    (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ ramifiedPlaces G ↔
      ¬ IsUnramified (restrictBase (v.adicCompletion F) G) (v.adicCompletionIntegers F) :=
  Iff.rfl

open IsDedekindDomain NumberField in
/-- `v ∈ S_ram(G)` when `G_{F_v}` has no Borel subgroup over `F_v` (is not quasi-split). -/
theorem mem_ramifiedPlaces_of_forall_not_isBorel {F : Type u} [Field F] [NumberField F]
    (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (v : HeightOneSpectrum (𝓞 F))
    (h : ∀ B : ClosedSubgroup (restrictBase (v.adicCompletion F) G), ¬ B.IsBorel) :
    v ∈ ramifiedPlaces G :=
  (mem_ramifiedPlaces_iff G v).mpr fun hu => hu.1.elim h

open IsDedekindDomain NumberField in
/-- At a place `v ∉ S_ram(G)`, `G_{F_v}` is quasi-split: it has a Borel subgroup over `F_v`. -/
theorem exists_isBorel_of_not_mem_ramifiedPlaces {F : Type u} [Field F] [NumberField F]
    (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ ramifiedPlaces G) :
    ∃ B : ClosedSubgroup (restrictBase (v.adicCompletion F) G), B.IsBorel :=
  (not_not.mp fun h => hv ((mem_ramifiedPlaces_iff G v).mpr h)).1

/-- `S_ram(1) = ∅` over `ℚ`: the trivial group is unramified at every finite place (its own
Borel subgroup, split over `ℚ_p` itself). Not `Set.univ`, and not the unramified places. -/
theorem ramifiedPlaces_trivialGroup_rat : ramifiedPlaces (Example.trivialGroup ℚ) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hv =>
    hv (TorusExample.isUnramified_trivialGroup _ _)

end AlgebraicGeometry.AffineGroupScheme

namespace AlgebraicGroup.InnerForm

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable F Ω]

/-- Along the trivial twist, `M* = M_Ω`. -/
theorem mapSubgroup_refl (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (M : ∀ R : CommAlgCat.{u} F, Subgroup (G.obj R)) (R : CommAlgCat.{u} Ω) :
    (innerFormRefl F Ω G).mapSubgroup M R =
      M ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj R) :=
  Subgroup.map_id _

/-- The subgroup `ℤ · 1 ⊆ 𝔾_a(R)`. -/
def gaIntegers (R : CommAlgCat.{0} ℝ) : Subgroup (Ga.obj R) :=
  Subgroup.zpowers (G := Ga.obj R) (Multiplicative.ofAdd (α := R) 1)

/-- `ψ_2` carries `ℤ · 1` to a subgroup containing `2` (it is `ℤ · 2`). -/
theorem ofAdd_two_mem_mapSubgroup_gaInnerFormTwo :
    Multiplicative.ofAdd (α := ℂ) 2 ∈ gaInnerFormTwo.mapSubgroup gaIntegers (.of ℂ ℂ) := by
  refine Subgroup.mem_map.mpr ⟨Multiplicative.ofAdd (α := ℂ) 1, ?_, ?_⟩
  · unfold gaIntegers
    exact Subgroup.mem_zpowers _
  · show Multiplicative.ofAdd (α := ℂ) (2 * 1) = Multiplicative.ofAdd (α := ℂ) 2
    rw [mul_one]

/-- `1 ∉ ψ_2(ℤ · 1) = ℤ · 2`, so `M*` is the image of `M` under `ψ` (not `M_Ω`, and not
the image under `ψ⁻¹`, which is `ℤ · ½ ∋ 1`). -/
theorem ofAdd_one_not_mem_mapSubgroup_gaInnerFormTwo :
    Multiplicative.ofAdd (α := ℂ) 1 ∉ gaInnerFormTwo.mapSubgroup gaIntegers (.of ℂ ℂ) := by
  intro hmem
  obtain ⟨x, hx, h⟩ := Subgroup.mem_map.mp hmem
  unfold gaIntegers at hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h' := congrArg (Multiplicative.toAdd (α := ℂ)) h
  change (2 : ℂ) * Multiplicative.toAdd ((Multiplicative.ofAdd (α := ℂ) 1) ^ k) = 1 at h'
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_one] at h'
  have hk : (2 * k : ℤ) = 1 := by exact_mod_cast h'
  omega

end AlgebraicGroup.InnerForm

namespace ComplementaryLemmas.InnerForm

open AlgebraicGroup ComplementaryLemmas.InnerTwist AffineGroupScheme

/-- Over a field in which `2` is not zero the diagonal matrices are a maximal split torus of
`GL(n)`. -/
theorem splitRank_generalLinear {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    splitRank (generalLinear K n) = n := by
  have hn : n ∈ {m | ∃ T : ClosedSubgroup (generalLinear K n),
      Nonempty (T.group ≅ splitTorus K m)} :=
    ⟨⟨splitTorus K n, diagonalHom K n, isClosedEmbedding_diagonalHom K n⟩, ⟨Iso.refl _⟩⟩
  have hub : ∀ m ∈ {m | ∃ T : ClosedSubgroup (generalLinear K n),
      Nonempty (T.group ≅ splitTorus K m)}, m ≤ n := fun _ ⟨T, ⟨e⟩⟩ =>
    le_of_closedSubgroup_generalLinear h2 T e
  exact le_antisymm (csSup_le ⟨n, hn⟩ hub) (le_csSup ⟨n, hub⟩ hn)

/-- The scalars are a maximal split torus of the group of invertible real quaternions. -/
theorem splitRank_quaternionGroup : splitRank (quaternionGroup ℝ) = 1 := by
  have h1 : 1 ∈ {m | ∃ T : ClosedSubgroup (quaternionGroup ℝ),
      Nonempty (T.group ≅ splitTorus ℝ m)} :=
    ⟨⟨splitTorus ℝ 1, scalarHom ℝ, isClosedEmbedding_scalarHom ℝ⟩, ⟨Iso.refl _⟩⟩
  have hub : ∀ m ∈ {m | ∃ T : ClosedSubgroup (quaternionGroup ℝ),
      Nonempty (T.group ≅ splitTorus ℝ m)}, m ≤ 1 := fun _ ⟨T, ⟨e⟩⟩ =>
    le_one_of_closedSubgroup_quaternionGroup T e
  exact le_antisymm (csSup_le ⟨1, h1⟩ hub) (le_csSup ⟨1, hub⟩ h1)

/-- The sign of `GL(n)` itself is `1`. -/
theorem kottwitzSign_generalLinear {F : Type u} [Field F] {Ω : Type u} [Field Ω] [Algebra F Ω]
    [IsSepClosed Ω] [Algebra.IsSeparable F Ω] [TopologicalSpace F] [IsLocalField F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (φ : InnerForm Ω (generalLinear F n) (generalLinear F n)) :
    φ.kottwitzSign = 1 := by
  rw [InnerForm.kottwitzSign, splitRank_generalLinear h2, sub_self, zpow_zero]

/-- The sign of `GL(n)` over the real numbers is `1`. -/
theorem kottwitzSign_realGeneralLinear (n : ℕ)
    (φ : InnerForm ℂ (generalLinear ℝ n) (generalLinear ℝ n)) : φ.kottwitzSign = 1 :=
  kottwitzSign_generalLinear two_ne_zero φ

/-- The sign of the group of invertible real quaternions is `-1`. The symmetric space of `GL(2)` has
dimension two more than that of the quaternions, so half the difference is odd, too. -/
theorem kottwitzSign_quaternionGroup (φ : InnerForm ℂ (quaternionGroup ℝ) (generalLinear ℝ 2)) :
    φ.kottwitzSign = -1 := by
  rw [InnerForm.kottwitzSign, splitRank_quaternionGroup]
  rfl

end ComplementaryLemmas.InnerForm

namespace Matrix

/-- The trivial cocycle `a = 1`: the split form `GL₂` over `ℚ` (`Ω = ℚ`). -/
def trivialCocycle : (ℚ ≃ₐ[ℚ] ℚ) → GL (Fin 2) ℚ := fun _ => 1

/-- The scalar `c ∈ G(ℚ) = (twistedForm 1)ˣ`. -/
def twistedScalar (c : ℚˣ) : (twistedForm trivialCocycle)ˣ :=
  Units.map (algebraMap ℚ (twistedForm trivialCocycle)).toMonoidHom c

/-- The scalar matrix `c ∈ GL₂(ℚ)`. -/
def scalarGL (c : ℚˣ) : GL (Fin 2) ℚ :=
  Units.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom c

/-- The unit `2 ∈ ℚˣ`. -/
def twoQ : ℚˣ := Units.mk0 2 two_ne_zero

/-- The unit `3 ∈ ℚˣ`. -/
def threeQ : ℚˣ := Units.mk0 3 three_ne_zero

/-- The Jordan block `[[2, 1], [0, 2]] ∈ GL₂(ℚ)`. -/
def jordanGL : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 1; 0, 2] (by rw [det_fin_two_of]; norm_num)

/-- `2* ∋ 2`: the scalar `2` is semisimple with characteristic polynomial `(X - 2)²`. -/
theorem scalarGL_two_mem_semisimpleTransfer :
    scalarGL twoQ ∈ semisimpleTransfer trivialCocycle (twistedScalar twoQ) := by
  refine ⟨?_, ?_⟩
  · show Module.End.IsSemisimple (toLin' (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2))
    rw [toLin'_algebraMap_fin_two]
    exact (Module.End.isSemisimple_sub_algebraMap_iff (μ := 2)).mp
      (by rw [sub_self]; exact Module.End.isSemisimple_zero)
  · show (charpoly (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2)).map (algebraMap ℚ ℚ) =
      charpoly (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2)
    rw [Algebra.algebraMap_self, Polynomial.map_id]

/-- Non-instance: the Jordan block has the characteristic polynomial `(X - 2)²` of `2` but is
not semisimple, so it is not in `2*`. -/
theorem jordanGL_not_mem_semisimpleTransfer :
    jordanGL ∉ semisimpleTransfer trivialCocycle (twistedScalar twoQ) := by
  rintro ⟨hss, -⟩
  have hJ : (jordanGL : Matrix (Fin 2) (Fin 2) ℚ) =
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 + !![0, 1; 0, 0] := by
    show !![2, 1; 0, 2] = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 + !![0, 1; 0, 0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, add_apply, algebraMap_matrix_apply, ↓reduceIte,
        Algebra.algebraMap_self, eq_ratCast, Rat.cast_ofNat, add_zero, zero_add, zero_ne_one,
        one_ne_zero]
  have hN : IsNilpotent (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
    refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, sq, mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_one, mul_zero,
        add_zero, zero_apply]
  have hss' : Module.End.IsSemisimple (toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) := by
    have e : toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
        toLin' (jordanGL : Matrix (Fin 2) (Fin 2) ℚ) -
          algebraMap ℚ (Module.End ℚ (Fin 2 → ℚ)) 2 := by
      rw [hJ, map_add, toLin'_algebraMap_fin_two]
      abel
    rw [e]
    exact Module.End.isSemisimple_sub_algebraMap_iff.mpr hss
  have hN' : IsNilpotent (toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [toLin'_eq_toLinAlgEquiv'_fin_two]
    exact hN.map toLinAlgEquiv'
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hN' hss'
  rw [LinearEquiv.map_eq_zero_iff] at h0
  have := congrFun (congrFun h0 0) 1
  simp only [Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    zero_apply, one_ne_zero] at this

/-- Non-instance: `3` is semisimple but has characteristic polynomial `(X - 3)² ≠ (X - 2)²`. -/
theorem scalarGL_three_not_mem_semisimpleTransfer :
    scalarGL threeQ ∉ semisimpleTransfer trivialCocycle (twistedScalar twoQ) := by
  rintro ⟨-, h⟩
  have h' : (charpoly (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3)).map (algebraMap ℚ ℚ) =
      charpoly (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2) := h
  rw [Algebra.algebraMap_self, Polynomial.map_id, algebraMap_eq_diagonal, algebraMap_eq_diagonal,
    charpoly_diagonal, charpoly_diagonal] at h'
  have := congrArg (Polynomial.eval 2) h'
  norm_num [Fin.prod_univ_two, Polynomial.eval_prod] at this

end Matrix
