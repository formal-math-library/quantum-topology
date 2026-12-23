/-
The Euler characteristic of a bundle with trivial determinant on a curve.
-/
import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Bundles with trivial determinant on a curve

A lattice family on a curve field with determinants of order zero everywhere has Euler
characteristic `n (1 - g)`.

## Main results

* `CurveField.chi_eq_of_forall_ord_eq_zero`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Module

noncomputable section

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- An element invertible in the ring of a place has order zero there. -/
theorem ord_eq_zero_of_mem (x : Place k K) {f : K} (hf : f ≠ 0) (h₁ : f ∈ x.ring)
    (h₂ : f⁻¹ ∈ x.ring) : ord x f = 0 := by
  have h₁' := (mem_ring_iff x hf).1 h₁
  have h₂' := (mem_ring_iff x (inv_ne_zero hf)).1 h₂
  rw [ord_inv] at h₂'
  omega

/-- A family with local bases of volume of order zero, for one volume form, has the Euler
characteristic of the standard family. -/
theorem chi_eq_of_forall_ord_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) (b : Basis ι K V)
    (ω : V [⋀^ι]→ₗ[K] K) (hω : ω ≠ 0) (bx : Place k K → Basis ι K V)
    (hbx : ∀ x, L x = basisLattice (bx x) x) (hord : ∀ x, ord x (ω (bx x)) = 0) :
    chi L = Fintype.card ι * (1 - genus k K : ℤ) := by
  have hωb : ω b ≠ 0 := fun h ↦ hω (by rw [ω.eq_smul_basis_det b, h, zero_smul])
  have h : ∀ x, ord x (b.det (bx x)) = -ord x (ω b) := fun x => by
    have hmul : ω (bx x) = ω b * b.det (bx x) := by
      conv_lhs => rw [ω.eq_smul_basis_det b]
      rfl
    have := hord x
    rw [hmul, ord_mul x hωb (b.isUnit_det (bx x)).ne_zero] at this
    omega
  rw [(chi_eq b bx hbx (hL.finite_setOf_ne b)).2.2, finsum_congr h, finsum_neg_distrib,
    finsum_ord_eq_zero k (ω b)]
  simp

end CurveField

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {M : X.Modules}

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X]
  [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] in
/-- The function one is a frame of the structure sheaf. -/
theorem isFrame_unit :
    IsFrame (SheafOfModules.unit X.ringCatSheaf : X.Modules) (U := ⊤)
      fun _ : Fin 1 ↦ (1 : Γ(X, ⊤)) := fun V h ↦ by
  have hone : ∀ a : Γ(X, V),
      frameMap (SheafOfModules.unit X.ringCatSheaf : X.Modules) (U := ⊤)
        (fun _ : Fin 1 ↦ (1 : Γ(X, ⊤))) h (fun _ ↦ a) = a := fun a ↦ by
    refine (Fin.sum_univ_one _).trans ?_
    exact (congrArg (a * ·) (map_one (X.presheaf.map (homOfLE h).op).hom)).trans (mul_one a)
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ⟨fun _ ↦ s, hone s⟩⟩
  obtain ⟨a, rfl⟩ : ∃ c, a = fun _ ↦ c := ⟨a 0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = fun _ ↦ c := ⟨b 0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  rw [hone, hone] at hab
  rw [hab]

/-- The genus of the function field is the dimension of `H¹(X, O)`. -/
theorem genus_eq_finrank_cohomology_one [NoetherianSpace X] :
    letI := functionFieldAlgebra f
    CurveField.genus k X.functionField =
      finrank k (Scheme.Modules.cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hO : HasFrames O := fun x ↦ ⟨⊤, trivial, 1, _, isFrame_unit⟩
  let _ := fibreModule f O
  have := fibreModule_isScalarTower f O
  let b : Basis (Fin 1) X.functionField (GenericFibre O) := (isFrame_unit (X := X)).fibreBasis
  have hL : lattice f O = fun P ↦ CurveField.basisLattice b P := by
    funext P
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    exact lattice_eq_basisLattice f isFrame_unit x trivial
  let e : GenericFibre O ≃ₗ[k] X.functionField :=
    (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) X.functionField X.functionField)).restrictScalars k
  have hreg : (fun P ↦ (lattice f O P).map e.toLinearMap) = CurveField.regular := by
    funext P
    ext z
    rw [Submodule.mem_map_equiv, hL, CurveField.mem_basisLattice, CurveField.mem_regular,
      Fin.forall_fin_one]
    change b.repr (e.symm z) 0 ∈ P.ring ↔ _
    rw [show b.repr (e.symm z) 0 = e (e.symm z) from rfl, e.apply_symm_apply]
  have hfin := (CurveField.chi_basisLattice (k := k) b).1
  rw [← hL] at hfin
  obtain ⟨-, hchi⟩ := CurveField.isFiniteFamily_map e hfin
  rw [hreg] at hchi
  have : Nonempty (Place k X.functionField) :=
    let ⟨x, hx⟩ := exists_isClosed_singleton f
    ⟨toPlace f ⟨x, hx⟩⟩
  have h0 : finrank k (CurveField.H0 (lattice f O)) = 1 := by
    rw [← CurveField.finrank_H0_regular (k := k) (K := X.functionField), ← hreg]
    exact ((e.submoduleMap (CurveField.H0 (lattice f O))).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_iInf _ e.injective))).finrank_eq
  rw [CurveField.chi, CurveField.chi, CurveField.finrank_H0_regular, h0] at hchi
  rw [← (cohomologyOneEquiv f hO).finrank_eq, CurveField.genus]
  omega

end ClassicalLanglands.CurveBridge
