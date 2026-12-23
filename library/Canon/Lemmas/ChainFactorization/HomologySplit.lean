/-
The Künneth map of two complexes of vector spaces.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Homology of a tensor product over a field

Over a field a complex retracts onto its homology by a chain homotopy, and the tensor product of
two such retractions is one.  So the tensor product of homologies maps to the tensor product of
complexes by a quasi-isomorphism.

* `ChainFactorization.exists_retraction`: the retraction.
* `ChainFactorization.degreeSign_d`: the degree sign anticommutes with the differential.
* `ChainFactorization.exists_kunneth`: the quasi-isomorphism `H ⊗ H' → M ⊗ M'`.
-/

universe w v

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

section Signs

variable {R : Type w} [CommRing R] {ι : Type*} (M : ComplexFamily.{w, v} R ι)

/-- The sign map squares to the identity. -/
theorem degreeSign_degreeSign (a : ι) (x : M.obj a) : degreeSign M a (degreeSign M a x) = x := by
  let := M.decomposition a
  induction x using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous n g =>
    rw [degreeSign_apply M g.2, Units.smul_def, map_zsmul, degreeSign_apply M g.2,
      Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The sign map anticommutes with the differential. -/
theorem degreeSign_d (a : ι) (x : M.obj a) :
    degreeSign M a (M.d a x) = -M.d a (degreeSign M a x) := by
  let := M.decomposition a
  induction x using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | @homogeneous n g =>
    rw [degreeSign_apply M g.2, degreeSign_apply M (M.d_mem g.2)]
    simp [Units.smul_def, Int.negOnePow_sub]

end Signs

variable {R : Type w} [Field R]

section Module

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The homology of a map of square zero. -/
abbrev totalHomology (d : M →ₗ[R] M) : Type v :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- A complex of vector spaces retracts onto its homology by a chain homotopy, with classes
represented by cycles in their class. -/
theorem exists_retraction (d : M →ₗ[R] M) (hd : d ∘ₗ d = 0) :
    ∃ (ι : totalHomology d →ₗ[R] M) (π : M →ₗ[R] totalHomology d) (h : M →ₗ[R] M),
      d ∘ₗ ι = 0 ∧ π ∘ₗ d = 0 ∧ π ∘ₗ ι = LinearMap.id ∧
        ι ∘ₗ π = LinearMap.id + d ∘ₗ h + h ∘ₗ d ∧
          ∀ x : LinearMap.ker d, π (x : M) = Submodule.Quotient.mk x := by
  let B := (LinearMap.range d).comap (LinearMap.ker d).subtype
  obtain ⟨s, hs⟩ := B.mkQ.exists_rightInverse_of_surjective B.range_mkQ
  obtain ⟨p, hp⟩ := (LinearMap.ker d).subtype.exists_leftInverse_of_injective
    (LinearMap.ker d).ker_subtype
  obtain ⟨k, hk⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  have hdd : ∀ x, d (d x) = 0 := fun x => LinearMap.congr_fun hd x
  have hp' : ∀ (x : M) (hx : d x = 0), p x = ⟨x, hx⟩ := fun x hx =>
    LinearMap.congr_fun hp ⟨x, hx⟩
  have hdk : ∀ b : LinearMap.range d, d (k b) = b := fun b =>
    congrArg Subtype.val (LinearMap.congr_fun hk b)
  let e : M →ₗ[R] LinearMap.range d :=
    ((LinearMap.ker d).subtype ∘ₗ (LinearMap.id - s ∘ₗ B.mkQ) ∘ₗ p).codRestrict _ fun x => by
      have : p x - s (B.mkQ (p x)) ∈ B := by
        refine (Submodule.Quotient.eq B).1 ?_
        exact (LinearMap.congr_fun hs (B.mkQ (p x))).symm
      exact this
  let k' : LinearMap.range d →ₗ[R] M := k - (LinearMap.ker d).subtype ∘ₗ p ∘ₗ k
  have hdk' : ∀ b, d (k' b) = b := fun b => by
    simp only [k', LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hdk]
    rw [show d ((LinearMap.ker d).subtype (p (k b))) = 0 from (p (k b)).2, sub_zero]
  refine ⟨(LinearMap.ker d).subtype ∘ₗ s, B.mkQ ∘ₗ p, -(k' ∘ₗ e),
    LinearMap.ext fun q => (s q).2, LinearMap.ext fun x => ?_, LinearMap.ext fun q => ?_,
    LinearMap.ext fun x => ?_,
    fun x => congrArg B.mkQ (LinearMap.congr_fun hp x)⟩
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply, hp' _ (hdd x)]
    exact (Submodule.Quotient.mk_eq_zero B).2 ⟨x, rfl⟩
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [Submodule.subtype_apply, hp' _ (s q).2]
    exact LinearMap.congr_fun hs q
  · have he : ∀ y, (e y : M) = (p y : M) - (s (B.mkQ (p y)) : M) := fun y => rfl
    have he' : (e (d x) : M) = d x := by
      rw [he, hp' _ (hdd x), show B.mkQ ⟨d x, hdd x⟩ = 0 from
        (Submodule.Quotient.mk_eq_zero B).2 ⟨x, rfl⟩, map_zero]
      simp
    have hw : k' (e (d x)) = x - (p x : M) := by
      have h0 : d (k' (e (d x)) - (x - (p x : M))) = 0 := by
        rw [map_sub, hdk', map_sub, he', show d (p x : M) = 0 from (p x).2, sub_zero, sub_self]
      have h1 : p (k' (e (d x)) - (x - (p x : M))) = 0 := by
        simp only [k', LinearMap.sub_apply, map_sub, LinearMap.comp_apply]
        rw [show ∀ y : LinearMap.ker d, p ((LinearMap.ker d).subtype y) = y from
          fun y => LinearMap.congr_fun hp y, show p (p x : M) = p x from
            LinearMap.congr_fun hp (p x)]
        simp
      rw [hp' _ h0] at h1
      exact sub_eq_zero.1 (congrArg Subtype.val h1)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.neg_apply, map_neg, hdk', hw, he]
    simp only [Submodule.subtype_apply]
    abel

end Module

variable {ι : Type*} {κ : Type*} (M : ComplexFamily.{w, v} R ι) (N : ComplexFamily.{w, v} R κ)

/-- **Künneth over a field**: homology classes are represented so that their tensor products give
a quasi-isomorphism from the tensor product of the homologies. -/
theorem exists_kunneth (a : ι) (b : κ) :
    ∃ (i : totalHomology (M.d a) →ₗ[R] M.obj a) (i' : totalHomology (N.d b) →ₗ[R] N.obj b),
      (∀ x : LinearMap.ker (M.d a), ∃ u, (x : M.obj a) - i (Submodule.Quotient.mk x) = M.d a u) ∧
      (∀ y : LinearMap.ker (N.d b), ∃ u, (y : N.obj b) - i' (Submodule.Quotient.mk y) = N.d b u) ∧
      (∀ q, M.d a (i q) = 0) ∧ (∀ q, N.d b (i' q) = 0) ∧
      IsHomologyIso 0 (tensorD M N a b) (TensorProduct.map i i') := by
  obtain ⟨i, π, h, hi, hπ, hπi, hh, hmk⟩ :=
    exists_retraction (M.d a) (LinearMap.ext (M.d_d (a := a)))
  obtain ⟨i', π', h', hi', hπ', hπi', hh', hmk'⟩ :=
    exists_retraction (N.d b) (LinearMap.ext (N.d_d (a := b)))
  have hi₀ : ∀ q, M.d a (i q) = 0 := LinearMap.congr_fun hi
  have hi₀' : ∀ q, N.d b (i' q) = 0 := LinearMap.congr_fun hi'
  refine ⟨i, i', fun x => ⟨-h x, ?_⟩, fun y => ⟨-h' y, ?_⟩, hi₀, hi₀', ?_⟩
  · rw [← hmk, ← LinearMap.comp_apply i π, hh]
    simp [LinearMap.mem_ker.1 x.2]
  · rw [← hmk', ← LinearMap.comp_apply i' π', hh']
    simp [LinearMap.mem_ker.1 y.2]
  let σ := degreeSign M a
  let K : M.obj a ⊗[R] N.obj b →ₗ[R] M.obj a ⊗[R] N.obj b :=
    TensorProduct.map h (i' ∘ₗ π') + TensorProduct.map σ h'
  have hK : ∀ t, TensorProduct.map i i' (TensorProduct.map π π' t) =
      t + tensorD M N a b (K t) + K (tensorD M N a b t) := by
    refine LinearMap.congr_fun (f := TensorProduct.map i i' ∘ₗ TensorProduct.map π π')
      (g := LinearMap.id + tensorD M N a b ∘ₗ K + K ∘ₗ tensorD M N a b)
      (TensorProduct.ext' fun x y => ?_)
    have e := LinearMap.congr_fun hh x
    have e' := LinearMap.congr_fun hh' y
    have z' : π' (N.d b y) = 0 := LinearMap.congr_fun hπ' y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at e e'
    simp only [K, tensorD, σ, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      TensorProduct.map_tmul, map_add, hi₀', z', map_zero, TensorProduct.tmul_zero, add_zero,
      degreeSign_degreeSign, degreeSign_d, TensorProduct.neg_tmul]
    rw [e, TensorProduct.add_tmul, TensorProduct.add_tmul, e', TensorProduct.tmul_add,
      TensorProduct.tmul_add]
    abel
  refine ⟨TensorProduct.ext' fun p q => ?_, fun t _ ⟨u, hu⟩ => ?_, fun z hz => ?_⟩
  · simp [tensorD, hi₀, hi₀']
  · have hzero : ∀ u, TensorProduct.map π π' (tensorD M N a b u) = 0 := fun u =>
      LinearMap.congr_fun (f := TensorProduct.map π π' ∘ₗ tensorD M N a b) (g := 0)
        (TensorProduct.ext' fun x y => by
          have z : π (M.d a x) = 0 := LinearMap.congr_fun hπ x
          have z' : π' (N.d b y) = 0 := LinearMap.congr_fun hπ' y
          simp [tensorD, z, z']) u
    have ht : TensorProduct.map π π' (TensorProduct.map i i' t) = t := by
      rw [← LinearMap.comp_apply (TensorProduct.map π π'), ← TensorProduct.map_comp, hπi, hπi',
        TensorProduct.map_id, LinearMap.id_apply]
    exact ⟨0, by rw [← ht, ← hu, hzero, LinearMap.zero_apply]⟩
  · exact ⟨TensorProduct.map π π' z, LinearMap.zero_apply _, -K z, by
      rw [hK, hz, map_zero, add_zero, map_neg]; abel⟩

end ChainFactorization

end
