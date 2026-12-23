/-
Spin-c structures of oriented Riemannian three-manifolds, by spinor bundles and Clifford
multiplication, and the vector fields that belong to them.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Spin-c structures in dimension three

A spin-c structure of an oriented Riemannian three-manifold is a Hermitian bundle of rank two, the
spinors, with a Clifford multiplication of tangent vectors.  Two of them are equivalent when their
bundles are isomorphic.

A vector field `u` without zeros belongs to such a structure when a spinor field `ψ` without zeros
satisfies `c(u) ψ = -i |u| ψ`.  The vectors orthogonal to `u` then correspond to the spinors
orthogonal to `ψ`, with the orientation of the complex structure, so that the first Chern class of
the spinor bundle is that of the planes orthogonal to `u`.

`Canon/Lemmas/Checks/SeibergWitten/Proofs/SpincFields.lean` proves that this is a bijection from
equivalence classes of spin-c structures to classes of vector fields.

## Main definitions and results

* `Checks.SeibergWitten.SpincStructure g o`: spin-c structures.
* `Checks.SeibergWitten.SpincStructure.IsEquivalent`: their equivalence.
* `Checks.SeibergWitten.SpincStructure.IsConjugate`: conjugate structures.
* `Checks.SeibergWitten.SpincStructure.reverse S`: the same spinors for the opposite orientation.
* `Checks.SeibergWitten.SpincStructure.HasField S u`: the field `u` belongs to `S`.
* `Checks.SeibergWitten.SpincStructure.clifford_smul_I`: the planes orthogonal to the field.
-/

open Bundle Module Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A **spin-c structure** of the three-manifold `M` with Riemannian metric `g` and orientation
`o`: a smooth Hermitian vector bundle of rank two with a smooth Clifford multiplication, in which
vectors act by skew-Hermitian maps of square `-|v|²` and the volume element acts by `-1`.

Kronheimer and Mrowka let the volume element act by `1`.  Their multiplication is the negative of
this one, with the same bundles and the same equivalences. -/
structure SpincStructure
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) where
  /-- The spinors at a point. -/
  Spinor : M → Type
  /-- Their norm. -/
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (Spinor x)]
  /-- Their Hermitian product. -/
  [innerProductSpace : ∀ x, InnerProductSpace ℂ (Spinor x)]
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin 2)) Spinor)]
  /-- The local trivialisations. -/
  [fiberBundle : FiberBundle (EuclideanSpace ℂ (Fin 2)) Spinor]
  /-- They are complex linear. -/
  [vectorBundle : VectorBundle ℂ (EuclideanSpace ℂ (Fin 2)) Spinor]
  /-- In particular, they are real linear. -/
  [realVectorBundle : VectorBundle ℝ (EuclideanSpace ℂ (Fin 2)) Spinor]
  /-- They are smooth. -/
  [contMDiffVectorBundle : ContMDiffVectorBundle ∞ (EuclideanSpace ℂ (Fin 2)) Spinor (𝓡 3)]
  /-- Clifford multiplication. -/
  clifford : ∀ x : M, TangentSpace (𝓡 3) x →ₗ[ℝ] Spinor x →ₗ[ℂ] Spinor x
  /-- The Hermitian metric is smooth. -/
  contMDiff_inner : ∀ s t : (x : M) → Spinor x,
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ (fun x =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (s x)) →
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ (fun x =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (t x)) →
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => ⟪s x, t x⟫_ℂ
  /-- Clifford multiplication is smooth. -/
  contMDiff_clifford : ∀ (X : (x : M) → TangentSpace (𝓡 3) x) (s : (x : M) → Spinor x),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ (fun x =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (s x)) →
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ fun x =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (clifford x (X x) (s x))
  /-- Vectors have minus the square of their length as square. -/
  clifford_clifford : ∀ x v s, clifford x v (clifford x v s) = -(g.inner x v v) • s
  /-- Vectors act by skew-Hermitian maps. -/
  inner_clifford : ∀ x v s t, ⟪clifford x v s, t⟫_ℂ = -⟪s, clifford x v t⟫_ℂ
  /-- The volume element acts by `-1`. -/
  clifford_volume : ∀ (x : M) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)),
    (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        ∀ s, clifford x (b 0) (clifford x (b 1) (clifford x (b 2) s)) = -s

namespace SpincStructure

variable {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

instance (S : SpincStructure g o) (x : M) : NormedAddCommGroup (S.Spinor x) :=
  S.normedAddCommGroup x

instance (S : SpincStructure g o) (x : M) : InnerProductSpace ℂ (S.Spinor x) :=
  S.innerProductSpace x

instance (S : SpincStructure g o) :
    TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin 2)) S.Spinor) := S.topologicalSpace

instance (S : SpincStructure g o) : FiberBundle (EuclideanSpace ℂ (Fin 2)) S.Spinor :=
  S.fiberBundle

instance (S : SpincStructure g o) : VectorBundle ℂ (EuclideanSpace ℂ (Fin 2)) S.Spinor :=
  S.vectorBundle

instance (S : SpincStructure g o) : VectorBundle ℝ (EuclideanSpace ℂ (Fin 2)) S.Spinor :=
  S.realVectorBundle

instance (S : SpincStructure g o) :
    ContMDiffVectorBundle ∞ (EuclideanSpace ℂ (Fin 2)) S.Spinor (𝓡 3) := S.contMDiffVectorBundle

/-- The spinor field `s` is smooth. -/
def IsSmooth (S : SpincStructure g o) (s : (x : M) → S.Spinor x) : Prop :=
  ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞ fun x =>
    TotalSpace.mk' (EuclideanSpace ℂ (Fin 2)) x (s x)

/-- Two spin-c structures are **equivalent** when a smooth isomorphism of their Hermitian bundles
carries the Clifford multiplication of the first to that of the second. -/
def IsEquivalent (S T : SpincStructure g o) : Prop :=
  ∃ Φ : (x : M) → S.Spinor x ≃ₗᵢ[ℂ] T.Spinor x,
    (∀ x v s, Φ x (S.clifford x v s) = T.clifford x v (Φ x s)) ∧
      ∀ s, S.IsSmooth s ↔ T.IsSmooth fun x => Φ x (s x)

variable (g o) in
/-- The equivalence relation of spin-c structures. -/
def setoid : Setoid (SpincStructure g o) where
  r := IsEquivalent
  iseqv :=
    { refl := fun S => ⟨fun x => .refl ℂ (S.Spinor x), fun _ _ _ => rfl, fun _ => Iff.rfl⟩
      symm := fun ⟨Φ, hc, hs⟩ => ⟨fun x => (Φ x).symm, fun x v s => by
        rw [LinearIsometryEquiv.symm_apply_eq, hc, LinearIsometryEquiv.apply_symm_apply],
        fun s => by simp [hs]⟩
      trans := fun ⟨Φ, hc, hs⟩ ⟨Ψ, hc', hs'⟩ => ⟨fun x => (Φ x).trans (Ψ x), fun x v s => by
        simp [hc, hc'], fun s => (hs s).trans (hs' _)⟩ }

/-- Two spin-c structures are **conjugate** when a smooth conjugate linear isomorphism of their
Hermitian bundles carries the Clifford multiplication of the first to that of the second. -/
def IsConjugate (S T : SpincStructure g o) : Prop :=
  ∃ Φ : (x : M) → S.Spinor x ≃ₗᵢ⋆[ℂ] T.Spinor x,
    (∀ x v s, Φ x (S.clifford x v s) = T.clifford x v (Φ x s)) ∧
      ∀ s, S.IsSmooth s ↔ T.IsSmooth fun x => Φ x (s x)

/-- The vector field `u` **belongs** to the spin-c structure: some smooth spinor field `ψ` without
zeros satisfies `c(u) ψ = -i |u| ψ`.  With the multiplication `-c` of Kronheimer and Mrowka this is
the eigenvalue `i |u|`. -/
def HasField (S : SpincStructure g o) (u : (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∃ ψ : (x : M) → S.Spinor x, S.IsSmooth ψ ∧ ∀ x, ψ x ≠ 0 ∧
    S.clifford x (u x) (ψ x) = -(Complex.I * √(g.inner x (u x) (u x))) • ψ x

/-- **The planes orthogonal to the field.**  Let the first vector of a positive orthonormal basis
act on the spinor `ψ` as `-i`.  The other two carry `ψ` to the complex line orthogonal to `ψ`, the
last to `i` times the middle one. -/
theorem clifford_smul_I (S : SpincStructure g o) {x : M}
    {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hbo : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {ψ : S.Spinor x} (hψ : S.clifford x (b 0) ψ = -Complex.I • ψ) :
    S.clifford x (b 2) ψ = Complex.I • S.clifford x (b 1) ψ ∧
      ⟪ψ, S.clifford x (b 1) ψ⟫_ℂ = 0 := by
  have hsq : ∀ i s, S.clifford x (b i) (S.clifford x (b i) s) = -s := fun i s => by
    rw [S.clifford_clifford, hb, if_pos rfl, neg_one_smul]
  have h1 : S.clifford x (b 1) (S.clifford x (b 2) ψ) = -Complex.I • ψ := by
    have h := congrArg (S.clifford x (b 0)) (S.clifford_volume x b hb hbo ψ)
    rw [hsq, map_neg, neg_inj] at h
    exact h.trans hψ
  have h2 : S.clifford x (b 2) ψ = Complex.I • S.clifford x (b 1) ψ := by
    have h := congrArg (S.clifford x (b 1)) h1
    rw [hsq, map_smul, neg_smul, neg_inj] at h
    exact h
  refine ⟨h2, ?_⟩
  have h3 := S.inner_clifford x (b 1) ψ ψ
  have h4 := S.inner_clifford x (b 2) ψ ψ
  rw [h2, inner_smul_left, inner_smul_right, h3, Complex.conj_I] at h4
  have h5 : 2 * Complex.I * ⟪ψ, S.clifford x (b 1) ψ⟫_ℂ = 0 := by linear_combination h4
  simpa using h5

/-- Equivalent spin-c structures have the same fields. -/
theorem HasField.of_isEquivalent {S T : SpincStructure g o} {u : (x : M) → TangentSpace (𝓡 3) x}
    (h : S.HasField u) (hST : S.IsEquivalent T) : T.HasField u := by
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨Φ, hΦ, hs⟩ := hST
  refine ⟨fun x => Φ x (ψ x), (hs ψ).1 hψ, fun x => ⟨by simpa using (h x).1, ?_⟩⟩
  rw [← hΦ, (h x).2, map_smul]

/-- Conjugate structures have opposite fields. -/
theorem HasField.neg_of_isConjugate {S T : SpincStructure g o}
    {u : (x : M) → TangentSpace (𝓡 3) x} (h : S.HasField u) (hST : S.IsConjugate T) :
    T.HasField fun x => -u x := by
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨Φ, hΦ, hs⟩ := hST
  refine ⟨fun x => Φ x (ψ x), (hs ψ).1 hψ, fun x => ⟨by simpa using (h x).1, ?_⟩⟩
  rw [map_neg, LinearMap.neg_apply, ← hΦ, (h x).2, LinearIsometryEquiv.map_smulₛₗ]
  simp

/-- The spin-c structure of the opposite orientation with the same spinors, on which vectors act
with the other sign.  So the first Chern class stays the same.  The structure of the opposite
orientation with the same vector fields is the conjugate of this one. -/
def reverse (S : SpincStructure g o) : SpincStructure g (-o) where
  Spinor := S.Spinor
  clifford x := -S.clifford x
  contMDiff_inner := S.contMDiff_inner
  contMDiff_clifford X s hX hs := (S.contMDiff_clifford X s hX hs).neg_section
  clifford_clifford x v s := by simp [S.clifford_clifford]
  inner_clifford x v s t := by simp [S.inner_clifford]
  clifford_volume x b hb hbo s := by
    have hv : ∀ i, b.unitsSMul (fun _ => -1) i = -b i := fun i => by
      rw [Basis.unitsSMul_apply, Units.neg_smul, one_smul]
    have h := S.clifford_volume x (b.unitsSMul fun _ => -1) (fun i j => by simp [hv, hb]) ?_ s
    · simpa [hv] using h
    · rw [Basis.orientation_reindex, Basis.orientation_unitsSMul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Odd.neg_one_pow (by decide), inv_neg, inv_one,
        Module.Ray.neg_units_smul, one_smul, _root_.Orientation.reindex_neg,
        ← Basis.orientation_reindex, hbo]
      exact neg_neg (o.toFun x)

/-- Its fields are the opposite ones. -/
theorem HasField.reverse {S : SpincStructure g o} {u : (x : M) → TangentSpace (𝓡 3) x}
    (h : S.HasField u) : S.reverse.HasField fun x => -u x := by
  obtain ⟨ψ, hψ, h⟩ := h
  refine ⟨ψ, hψ, fun x => ⟨(h x).1, ?_⟩⟩
  have h1 : g.inner x (-u x) (-u x) = g.inner x (u x) (u x) := by simp
  have h2 : -S.clifford x (-u x) (ψ x) = S.clifford x (u x) (ψ x) := by simp
  rw [h1]
  exact h2.trans (h x).2

/-- A smooth spinor field without zeros, divided by its length, is smooth. -/
theorem isSmooth_normalize (S : SpincStructure g o) {s : (x : M) → S.Spinor x} (hs : S.IsSmooth s)
    (h0 : ∀ x, s x ≠ 0) : S.IsSmooth fun x => ‖s x‖⁻¹ • s x := by
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (⟪s x, s x⟫_ℂ).re :=
    Complex.reCLM.contMDiff.comp (S.contMDiff_inner s s hs hs)
  have hpos : ∀ x, (⟪s x, s x⟫_ℂ).re = ‖s x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (s x)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => ‖s x‖⁻¹ := fun x => by
    have hx : (⟪s x, s x⟫_ℂ).re ≠ 0 := by
      rw [hpos]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 x))
    have h2 : √(⟪s x, s x⟫_ℂ).re ≠ 0 := by
      rw [hpos, Real.sqrt_sq (norm_nonneg _)]
      exact norm_ne_zero_iff.2 (h0 x)
    refine (ContDiffAt.comp_contMDiffAt (g := fun r => (√r)⁻¹)
      (f := fun x => (⟪s x, s x⟫_ℂ).re) ((Real.contDiffAt_sqrt hx).inv h2)
        (hr x)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    show ‖s y‖⁻¹ = (√(⟪s y, s y⟫_ℂ).re)⁻¹
    rw [hpos, Real.sqrt_sq (norm_nonneg _)]
  exact h1.smul_section hs

/-- A vector is determined by its product with a spinor. -/
theorem eq_of_clifford_eq (S : SpincStructure g o) {x : M} {v w : TangentSpace (𝓡 3) x}
    {s : S.Spinor x} (hs : s ≠ 0) (h : S.clifford x v s = S.clifford x w s) : v = w := by
  rw [← sub_eq_zero]
  by_contra hne
  have h1 := S.clifford_clifford x (v - w) s
  have h2 : S.clifford x (v - w) s = 0 := by rw [map_sub, LinearMap.sub_apply, h, sub_self]
  rw [h2, map_zero, eq_comm, smul_eq_zero, neg_eq_zero] at h1
  exact h1.elim (g.pos x _ hne).ne' hs

end SpincStructure

end Checks.SeibergWitten
