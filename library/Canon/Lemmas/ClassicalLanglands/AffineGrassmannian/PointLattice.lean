/-
The lattices of points of the group over the punctured base, and points of torsor orders.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Admissible
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.OrderProperties
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Lattices of points

For a pair `S → K` a point `g` of `G = Spec H` over `K` moves the standard lattice to an
admissible lattice, and this gives the cosets of `G(S)` in `G(K)`. A lattice comes from a point
as soon as its torsor order has a point over the base.

## Main definitions

* `HopfAlgebra.pointMatrix`: the matrix of a point.
* `HopfAlgebra.inversePoint`: the inverse point, composition with the antipode.
* `HopfAlgebra.pointLattice`: the translate of the standard lattice by a point.

## Main results

* `HopfAlgebra.isAdmissible_pointLattice`: it is admissible.
* `HopfAlgebra.pointLattice_eq_iff`: two points give one lattice exactly when they differ by an
  integral point.
* `HopfAlgebra.mapLattice_pointLattice`: naturality.
* `HopfAlgebra.IsTorsorOrder.exists_mapLattice_eq_pointLattice`: a point of a torsor order over
  a base makes the lattice there that of a point.
-/

noncomputable section

open TensorProduct Matrix WithConv RightComodule

namespace HopfAlgebra

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type*} [CommRing K]
  [Algebra k K] {S : Type*} [CommRing S] [Algebra S K] {n : ℕ} (c : Fin n → Fin n → H)

/-- The matrix of a point in the representation given by a matrix of coefficients. -/
def pointMatrix (g : H →ₐ[k] K) : Matrix (Fin n) (Fin n) K :=
  (Matrix.of c).map g

/-- The inverse point. -/
def inversePoint (g : H →ₐ[k] K) : H →ₐ[k] K :=
  g.comp (antipodeAlgHom k H)

variable (S) in
/-- The translate of the standard lattice `Sⁿ` by a point. -/
def pointLattice (g : H →ₐ[k] K) : Submodule S (Fin n → K) where
  carrier := {w | ∀ i, (pointMatrix c (inversePoint g) *ᵥ w) i ∈ (algebraMap S K).range}
  add_mem' ha hb i := by rw [mulVec_add, Pi.add_apply]; exact add_mem (ha i) (hb i)
  zero_mem' i := by rw [mulVec_zero]; exact zero_mem _
  smul_mem' s w hw i := by
    rw [mulVec_smul, Pi.smul_apply, Algebra.smul_def]
    exact mul_mem ⟨s, rfl⟩ (hw i)

variable {c}

/-- Membership in the lattice of a point. -/
theorem mem_pointLattice {g : H →ₐ[k] K} {w : Fin n → K} :
    w ∈ pointLattice S c g ↔ ∀ i, (pointMatrix c (inversePoint g) *ᵥ w) i ∈ (algebraMap S K).range :=
  Iff.rfl

variable (hc : FDComod.IsComatrix (k := k) c)
include hc

/-- The matrix of the inverse point is the inverse matrix. -/
theorem pointMatrix_inv_mul (g : H →ₐ[k] K) :
    pointMatrix c (inversePoint g) * pointMatrix c g = 1 := by
  ext i j
  simp [pointMatrix, inversePoint, Matrix.mul_apply, Matrix.one_apply, ← map_mul, ← map_sum,
    hc.sum_antipode_mul, apply_ite g]

/-- The matrix of a point times that of its inverse. -/
theorem pointMatrix_mul_inv (g : H →ₐ[k] K) :
    pointMatrix c g * pointMatrix c (inversePoint g) = 1 := by
  ext i j
  simp [pointMatrix, inversePoint, Matrix.mul_apply, Matrix.one_apply, ← map_mul, ← map_sum,
    hc.sum_mul_antipode, apply_ite g]

/-- The matrix of a product of points. -/
theorem pointMatrix_mul (a b : H →ₐ[k] K) :
    pointMatrix c (toConv a * toConv b).ofConv = pointMatrix c a * pointMatrix c b :=
  map_comatrix_convMul hc (toConv a) (toConv b)

/-- The columns of the matrix of a point lie in its lattice. -/
theorem col_mem_pointLattice (g : H →ₐ[k] K) (a : Fin n) :
    (fun i ↦ pointMatrix c g i a) ∈ pointLattice S c g := fun i ↦ by
  have h : (pointMatrix c (inversePoint g) *ᵥ fun i ↦ pointMatrix c g i a) i =
      (pointMatrix c (inversePoint g) * pointMatrix c g) i a := rfl
  rw [h, pointMatrix_inv_mul hc, Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

omit hc in
/-- The rows of the inverse matrix are integral on the lattice of a point. -/
theorem row_mem_dualFrame_pointLattice (g : H →ₐ[k] K) (a : Fin n) :
    pointMatrix c (inversePoint g) a ∈ dualFrame S (pointLattice S c g) :=
  fun _ hw ↦ hw a

/-- The columns and rows of a point resolve the identity. -/
theorem sum_vecMulVec_point (g : H →ₐ[k] K) :
    ∑ a, vecMulVec (fun i ↦ pointMatrix c g i a) (pointMatrix c (inversePoint g) a) = 1 := by
  rw [← pointMatrix_mul_inv hc g]
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]

/-- The lattice of a point is a lattice. -/
theorem isFrameLattice_pointLattice (g : H →ₐ[k] K) :
    IsFrameLattice (pointLattice S c g) :=
  ⟨n, _, _, col_mem_pointLattice hc g, row_mem_dualFrame_pointLattice g,
    sum_vecMulVec_point hc g⟩

/-- The criterion for two points to give the same lattice: the quotient is integral. -/
theorem pointLattice_eq_iff [Algebra k S] [IsScalarTower k S K]
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {g g' : H →ₐ[k] K} :
    pointLattice S c g = pointLattice S c g' ↔
      ∀ x, (toConv (inversePoint g) * toConv g').ofConv x ∈ (algebraMap S K).range := by
  set d : H →ₐ[k] K := (toConv (inversePoint g) * toConv g').ofConv
  have hd : pointMatrix c d = pointMatrix c (inversePoint g) * pointMatrix c g' :=
    pointMatrix_mul hc _ _
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) :=
      hgen ▸ Algebra.mem_top
    suffices H' : x ∈ (IsScalarTower.toAlgHom k S K).range.comap d from H'
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hj : (fun l ↦ pointMatrix c g' l j) ∈ pointLattice S c g :=
      h ▸ col_mem_pointLattice hc g' j
    obtain ⟨s, hs⟩ := hj i
    exact ⟨s, hs.trans (congrFun (congrFun hd i) j).symm⟩
  · have hd' : pointMatrix c (inversePoint g') * pointMatrix c g = pointMatrix c (inversePoint d) := by
      calc pointMatrix c (inversePoint g') * pointMatrix c g
          = pointMatrix c (inversePoint d) * pointMatrix c d *
              (pointMatrix c (inversePoint g') * pointMatrix c g) := by
            rw [pointMatrix_inv_mul hc, Matrix.one_mul]
        _ = pointMatrix c (inversePoint d) * (pointMatrix c (inversePoint g) *
              (pointMatrix c g' * pointMatrix c (inversePoint g') * pointMatrix c g)) := by
            simp only [hd, Matrix.mul_assoc]
        _ = pointMatrix c (inversePoint d) := by
            rw [pointMatrix_mul_inv hc, Matrix.one_mul, pointMatrix_inv_mul hc, Matrix.mul_one]
    refine le_antisymm (fun w hw i ↦ ?_) fun w hw i ↦ ?_
    · rw [← one_mulVec w, ← pointMatrix_mul_inv hc g, mulVec_mulVec, ← Matrix.mul_assoc,
        ← mulVec_mulVec, hd']
      change ∑ l, pointMatrix c (inversePoint d) i l * (pointMatrix c (inversePoint g) *ᵥ w) l ∈ _
      exact sum_mem fun l _ ↦ mul_mem (h _) (hw l)
    · rw [← one_mulVec w, ← pointMatrix_mul_inv hc g', mulVec_mulVec, ← Matrix.mul_assoc,
        ← mulVec_mulVec, ← hd]
      change ∑ l, pointMatrix c d i l * (pointMatrix c (inversePoint g') *ᵥ w) l ∈ _
      exact sum_mem fun l _ ↦ mul_mem (h _) (hw l)

omit hc

variable {K' : Type*} [CommRing K'] [Algebra k K'] {S' : Type*} [CommRing S'] [Algebra S' K']
  (ψ : K →ₐ[k] K')

/-- The coordinates of a vector at a point. -/
theorem productMap_colCoord (g : H →ₐ[k] K') (v : Fin n → K) (i : Fin n) :
    Algebra.TensorProduct.productMap ψ g (colCoord k c v i) =
      (pointMatrix c (inversePoint g) *ᵥ (ψ ∘ v)) i := by
  simp only [colCoord, mulVec, dotProduct, map_sum, map_mul, groupMatrixInv, of_apply,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one]
  rfl

/-- The coordinates of a covector at a point. -/
theorem productMap_rowCoord (g : H →ₐ[k] K') (φ : Fin n → K) (j : Fin n) :
    Algebra.TensorProduct.productMap ψ g (rowCoord k c φ j) =
      ((ψ ∘ φ) ᵥ* pointMatrix c g) j := by
  simp only [rowCoord, vecMul, dotProduct, map_sum, map_mul, groupMatrix, of_apply,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one]
  rfl

section Admissible

variable [Algebra k S] [IsScalarTower k S K]
include hc

/-- **The lattice of a point is admissible.** -/
theorem isAdmissible_pointLattice (g : H →ₐ[k] K) :
    IsAdmissible k c (pointLattice S c g) := fun x hx ↦ by
  -- evaluation at the point is integral on the algebra of the lattice
  suffices h : ∀ t ∈ coordAlgebra k c (pointLattice S c g),
      Algebra.TensorProduct.productMap (AlgHom.id k K) g t ∈ (algebraMap S K).range by
    simpa using h _ hx
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨v, hv, i, rfl⟩ | ⟨φ, hφ, j, rfl⟩
    · rw [productMap_colCoord]
      exact hv i
    · rw [productMap_rowCoord]
      exact hφ _ (col_mem_pointLattice hc g j)
  | algebraMap s =>
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

end Admissible

include hc

/-- **Naturality**: the image of the lattice of a point is that of the image of the point. -/
theorem mapLattice_pointLattice (hψ : ∀ s : S, ψ (algebraMap S K s) ∈ (algebraMap S' K').range)
    (g : H →ₐ[k] K) :
    mapLattice S' ψ (pointLattice S c g) =
      pointLattice S' c (ψ.comp g) := by
  set g' : H →ₐ[k] K' := ψ.comp g
  have hM : ∀ w, pointMatrix c (inversePoint g') *ᵥ (ψ ∘ w) = ψ ∘ (pointMatrix c (inversePoint g) *ᵥ w) := fun w ↦ by
    ext i
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]
    rfl
  refine le_antisymm (Submodule.span_le.mpr ?_) fun w hw ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩ i
    rw [hM]
    obtain ⟨s, hs⟩ := hw i
    change ψ ((pointMatrix c (inversePoint g) *ᵥ w) i) ∈ _
    exact hs ▸ hψ s
  · have hcomb : w = ∑ a, (pointMatrix c (inversePoint g') *ᵥ w) a • fun i ↦ pointMatrix c g' i a := by
      conv_lhs => rw [← one_mulVec w, ← pointMatrix_mul_inv hc g', ← mulVec_mulVec]
      ext i
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hcomb]
    refine sum_mem fun a _ ↦ ?_
    obtain ⟨s, hs⟩ := hw a
    rw [← hs, algebraMap_smul]
    exact Submodule.smul_mem _ _ (comp_mem_mapLattice ψ (col_mem_pointLattice hc g a))

omit hc

variable [Algebra k S] [IsScalarTower k S K] {T : Subalgebra S (K ⊗[k] H)}
  (hT : IsTorsorOrder T)
include hT

omit hc in
/-- A point of a torsor order over a base in which the parameter is invertible extends to the
trivial torsor: it is evaluation at a point of the group. -/
theorem IsTorsorOrder.exists_point (f : S) [IsLocalization.Away f K]
    (q : T.restrictScalars k →ₐ[k] K')
    (hq : ∀ s, q ⟨algebraMap S (K ⊗[k] H) s, T.algebraMap_mem s⟩ = ψ (algebraMap S K s)) :
    ∃ g : H →ₐ[k] K', ∀ t, Algebra.TensorProduct.productMap ψ g t.1 = q t := by
  let F : T.restrictScalars k := ⟨algebraMap S (K ⊗[k] H) f, T.algebraMap_mem f⟩
  have hunit : IsUnit (algebraMap S (K ⊗[k] H) f) := by
    rw [IsScalarTower.algebraMap_apply S K]
    exact (IsLocalization.Away.algebraMap_isUnit f).map _
  have : IsLocalization.Away F (K ⊗[k] H) := by
    refine (isLocalization_iff _ _).mpr ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ?_⟩
    · rintro ⟨_, N, rfl⟩
      exact (map_pow (algebraMap (T.restrictScalars k) (K ⊗[k] H)) F N).symm ▸ hunit.pow N
    · obtain ⟨N, hN⟩ := hT.exists_mul_mem f z
      refine ⟨⟨⟨_, hN⟩, ⟨F ^ N, N, rfl⟩⟩, ?_⟩
      exact (congrArg (z * ·) (map_pow (algebraMap (T.restrictScalars k) (K ⊗[k] H)) F N)).trans
        (mul_comm _ _)
    · exact ⟨1, congrArg (_ * ·) (Subtype.ext h)⟩
  have hu : ∀ y : Submonoid.powers F, IsUnit (q y) := by
    rintro ⟨_, N, rfl⟩
    change IsUnit (q (F ^ N))
    rw [map_pow, hq]
    exact ((IsLocalization.Away.algebraMap_isUnit f).map ψ).pow N
  let Q : K ⊗[k] H →ₐ[k] K' := IsLocalization.liftAlgHom hu
  have hQ : ∀ t, Q t.1 = q t := fun t ↦ IsLocalization.lift_eq hu t
  have hleft : Q.comp Algebra.TensorProduct.includeLeft = ψ := by
    refine IsLocalization.algHom_ext (Submonoid.powers f) (AlgHom.ext fun s ↦ ?_)
    change Q (algebraMap S K s ⊗ₜ 1) = ψ (algebraMap S K s)
    rw [← Algebra.TensorProduct.algebraMap_apply (S := S)]
    exact (hQ ⟨_, T.algebraMap_mem s⟩).trans (hq s)
  refine ⟨Q.comp Algebra.TensorProduct.includeRight, fun t ↦ ?_⟩
  have hfac : Algebra.TensorProduct.productMap ψ (Q.comp Algebra.TensorProduct.includeRight) =
      Q := by
    refine Algebra.TensorProduct.ext' fun x h ↦ ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, ← hleft, AlgHom.comp_apply,
      AlgHom.comp_apply, ← map_mul]
    simp
  rw [hfac]
  exact hQ t

include hc in
/-- **A lattice whose torsor has a point over a base is there the lattice of a point**: if
`q` is a point of the torsor order with values in `S'`, lying over `ψ`, then the image of the
lattice is that of a point of the group over `K'`. -/
theorem IsTorsorOrder.exists_mapLattice_eq_pointLattice {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (f : S) [IsLocalization.Away f K]
    (q : T.restrictScalars k →ₐ[k] K') (hqS : ∀ t, q t ∈ (algebraMap S' K').range)
    (hq : ∀ s, q ⟨algebraMap S (K ⊗[k] H) s, T.algebraMap_mem s⟩ = ψ (algebraMap S K s)) :
    ∃ g : H →ₐ[k] K',
      mapLattice S' ψ (latticeOf k c T) = pointLattice S' c g := by
  obtain ⟨g, hg⟩ := hT.exists_point ψ f q hq
  refine ⟨g, le_antisymm (Submodule.span_le.mpr ?_) fun w hw ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ i
    rw [← productMap_colCoord ψ g v i, hg ⟨_, hv i⟩]
    exact hqS _
  · obtain ⟨-, m, v, φ, hv, hφ, hres⟩ := hT.isFrameLattice hμ hc
    have hres' := sum_vecMulVec_comp (ψ := ψ) hres
    have hcomb : w = ∑ a, ((ψ ∘ φ a) ⬝ᵥ w) • (ψ ∘ v a) := by
      conv_lhs => rw [← one_mulVec w, ← hres', sum_mulVec]
      simp [vecMulVec_mulVec]
    rw [hcomb]
    refine sum_mem fun a _ ↦ ?_
    suffices h : (ψ ∘ φ a) ⬝ᵥ w ∈ (algebraMap S' K').range by
      obtain ⟨s, hs⟩ := h
      rw [← hs, algebraMap_smul]
      exact Submodule.smul_mem _ s (comp_mem_mapLattice ψ fun i ↦ hv a i)
    rw [← one_mulVec w, ← pointMatrix_mul_inv hc g, ← mulVec_mulVec, dotProduct_mulVec]
    refine sum_mem fun j _ ↦ mul_mem ?_ (hw j)
    rw [← productMap_rowCoord ψ g (φ a) j, hg ⟨_, hφ a j⟩]
    exact hqS _

end HopfAlgebra

end
