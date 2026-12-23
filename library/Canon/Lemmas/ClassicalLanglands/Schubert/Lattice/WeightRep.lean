/-
Representations with a weight basis, and the lattices of loops in them.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.Comodule.TorusIso
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Band
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Cartan
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weight representations and lattices

A faithful representation of an affine group with a split torus has a basis of weight vectors.
A loop `g` moves the standard lattice of `k((t))^n` to the lattice of the vectors `v` such that
`g⁻¹ v` has no polar part; this lattice determines the class of `g` modulo arcs.

## Main definitions

* `HopfAlgebra.WeightRep`: a faithful representation with a weight basis.
* `HopfAlgebra.WeightRep.lattice`: the lattice of a loop.
* `HopfAlgebra.WeightRep.degree`: the order of the determinant.

## Main results

* `HopfAlgebra.exists_weightRep_conjugate`: a generating matrix of coefficients is conjugate to one
  with a weight basis.
* `HopfAlgebra.exists_weightRep`: faithful representations with a weight basis exist, and their
  coefficients generate.
* `HopfAlgebra.WeightRep.lattice_eq_iff`: lattices classify loops modulo arcs.
-/

noncomputable section

open WithConv
open scoped Matrix TensorProduct
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace HopfAlgebra

/-- A faithful representation with a basis of weight vectors of a torus. -/
structure WeightRep {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X : Type*}
    [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) (n : ℕ) where
  /-- The matrix of coefficients. -/
  c : Fin n → Fin n → H
  /-- The weights. -/
  χ : Fin n → X
  isComatrix : FDComod.IsComatrix (k := k) c
  adjoin_eq_top : Algebra.adjoin k ((Set.range fun p : Fin n × Fin n => c p.1 p.2) ∪
    Set.range fun p : Fin n × Fin n => HopfAlgebra.antipode k (c p.1 p.2)) = ⊤
  torus_c : ∀ i j, T (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0

/-- A generating matrix of coefficients has a conjugate with a weight basis of a torus. -/
theorem exists_weightRep_conjugate {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {X : Type*} [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤) :
    ∃ (V : WeightRep T n) (B : (Matrix (Fin n) (Fin n) k)ˣ),
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ ∧
        Matrix.of c = (B : Matrix (Fin n) (Fin n) k).map (algebraMap k H) * Matrix.of V.c *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) k).map (algebraMap k H) := by
  classical
  let M := FDComod.ofMatrix c hc
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace T M) (FDComod.iSup_weightSpace T M)
  let b₀ := hint.collectedBasis fun χ => Module.finBasis k _
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T M χ)))
  let e : (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T M χ))) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis b₀, Module.finrank_pi, Fintype.card_fin])
  let b : Module.Basis (Fin n) k M := b₀.reindex e
  -- the change of basis
  let P : Matrix (Fin n) (Fin n) k := (Pi.basisFun k (Fin n)).toMatrix (b : Fin n → Fin n → k)
  have hP : ∀ i j, P i j = (b j : Fin n → k) i := fun i j => by
    simp [P, Module.Basis.toMatrix_apply]
  let Q : Matrix (Fin n) (Fin n) k :=
    (b : Module.Basis (Fin n) k (Fin n → k)).toMatrix (Pi.basisFun k (Fin n))
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  let coef : Matrix (Fin n) (Fin n) H := Matrix.of (FDComod.coeff M b)
  have key : P.map (algebraMap k H) * coef = Matrix.of c * P.map (algebraMap k H) := by
    ext l j
    have h : (b j : M) = ∑ i, (b j : Fin n → k) i • (Pi.single i (1 : k) : M) :=
      pi_eq_sum_univ' (b j : Fin n → k)
    have h' := congrArg M.coact h
    rw [FDComod.coact_basis M b, map_sum] at h'
    have h'' := congrArg (FDComod.coordTensor (Pi.basisFun k (Fin n)) H l) h'
    rw [map_sum, map_sum] at h''
    simp only [Matrix.mul_apply, Matrix.map_apply, hP, Matrix.of_apply, coef]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h''.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    · refine ((FDComod.coordTensor_tmul (M := M) _ l (b i) _).trans ?_).symm
      rw [Algebra.smul_def]
      rfl
    · rw [map_smul, map_smul, show M.coact (Pi.single i (1 : k)) =
        ∑ q, ((Pi.basisFun k (Fin n) : Module.Basis (Fin n) k M) q) ⊗ₜ[k] c q i from
        (FDComod.ofMatrix_coact_single c hc i).trans (Finset.sum_congr rfl fun q _ =>
          congrArg (fun v : Fin n → k => v ⊗ₜ[k] c q i) (Pi.basisFun_apply k (Fin n) q).symm),
        map_sum, Finset.sum_congr rfl fun q _ =>
          FDComod.coordTensor_basis_tmul (M := M) _ l q (c q i),
        Finset.sum_ite_eq, if_pos (Finset.mem_univ l), Algebra.smul_def, mul_comm]
  have heq : Matrix.of c = P.map (algebraMap k H) * coef * Q.map (algebraMap k H) := by
    rw [key, Matrix.mul_assoc, ← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one]
  have hgen : Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => FDComod.coeff M b p.1 p.2) = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change Matrix.of c i j ∈ _
    rw [heq]
    simp only [Matrix.mul_apply, Matrix.map_apply]
    exact sum_mem fun l _ => mul_mem (sum_mem fun q _ => mul_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨(q, l), rfl⟩)) (Subalgebra.algebraMap_mem _ _)
  refine ⟨⟨FDComod.coeff M b, fun i => (e.symm i).1, FDComod.isComatrix_coeff M b,
    top_le_iff.1 (hgen.ge.trans (Algebra.adjoin_mono Set.subset_union_left)), ?_⟩,
    ⟨P, Q, hPQ, hQP⟩, hgen, heq⟩
  intro i j
  have hmem : b j ∈ FDComod.weightSpace T M (e.symm j).1 := by
    rw [Module.Basis.reindex_apply]
    exact hint.collectedBasis_mem _ (e.symm j)
  rw [FDComod.mem_weightSpace, FDComod.coact_basis M b] at hmem
  have h := congrArg (FDComod.coordTensor b (AddMonoidAlgebra k X) i) hmem
  simp only [map_sum, LinearMap.lTensor_tmul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  change T.toCoalgHom (FDComod.coeff M b i j) = _
  split_ifs with hij
  · subst hij
    simpa using h
  · simpa [hij] using h

/-- A representation whose coefficients generate gives one with a weight basis whose coefficients
generate. -/
theorem exists_weightRep {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Type*} [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) :
    ∃ n, 0 < n ∧ ∃ V : WeightRep T n,
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ := by
  classical
  obtain ⟨n₀, c₀, hc₀, htop₀⟩ := exists_comatrix_adjoin_eq_top k H
  -- enlarge by a trivial summand when the representation is zero
  obtain ⟨n, hn, c, hc, htop⟩ : ∃ n, 0 < n ∧ ∃ c : Fin n → Fin n → H,
      FDComod.IsComatrix (k := k) c ∧
        Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤ := by
    rcases Nat.eq_zero_or_pos n₀ with rfl | h
    · refine ⟨1, one_pos, fun _ _ => 1, ⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
      · simp [Algebra.TensorProduct.one_def]
      · simp [Subsingleton.elim i j]
      · rw [eq_top_iff, ← htop₀]
        exact Algebra.adjoin_le fun x ⟨p, _⟩ => p.1.elim0
    · exact ⟨n₀, h, c₀, hc₀, htop₀⟩
  obtain ⟨V, -, hV, -⟩ := exists_weightRep_conjugate T hc htop
  exact ⟨n, hn, V, hV⟩

namespace WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {R : Type*} [CommRing R] [Algebra k R]

/-- The matrix of a point. -/
def mat (g : Points k H R) : Matrix (Fin n) (Fin n) R := (Matrix.of V.c).map g.val.ofConv

/-- The entries of the matrix of a point. -/
theorem mat_apply (g : Points k H R) (i j : Fin n) : V.mat g i j = g.val.ofConv (V.c i j) :=
  rfl

/-- The matrix is multiplicative. -/
theorem mat_mul (g h : Points k H R) : V.mat (g * h) = V.mat g * V.mat h :=
  map_comatrix_convMul V.isComatrix g.val h.val

/-- The matrix of the unit. -/
theorem mat_one : V.mat (1 : Points k H R) = 1 :=
  map_comatrix_convOne V.isComatrix

/-- The matrix of the inverse, on the left. -/
theorem mat_inv_mul (g : Points k H R) : V.mat g⁻¹ * V.mat g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

/-- The matrix of the inverse, on the right. -/
theorem mat_mul_inv (g : Points k H R) : V.mat g * V.mat g⁻¹ = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

/-- The matrix is natural. -/
theorem map_mat {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (g : Points k H R) :
    V.mat (pointsMap k H φ g) = (V.mat g).map φ :=
  rfl

/-- The coefficients of the inverse are those of the antipode. -/
theorem mat_inv_apply (g : Points k H R) (i j : Fin n) :
    V.mat g⁻¹ i j = g.val.ofConv (HopfAlgebra.antipode k (V.c i j)) := by
  have h : V.mat g * Matrix.of (fun i j => g.val.ofConv (HopfAlgebra.antipode k (V.c i j))) =
      1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, mat_apply, ← map_mul, ← map_sum,
      V.isComatrix.sum_mul_antipode, apply_ite g.val.ofConv]
  have h2 : V.mat g⁻¹ = _ := left_inv_eq_right_inv (V.mat_inv_mul g) h
  rw [h2]
  rfl

/-- A loop whose matrix and inverse matrix have no polar part is an arc. -/
theorem mem_range_toLoopGroup {g : LoopGroup k H k} (h : ∀ i j, V.mat g i j ∈ degreeGE 0)
    (h' : ∀ i j, V.mat g⁻¹ i j ∈ degreeGE 0) : g ∈ (ArcGroup.toLoopGroup k H k).range := by
  let ψ := LaurentSeries.ofPowerSeriesAlgHom k k
  have hle : Algebra.adjoin k ((Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ∪
      Set.range fun p : Fin n × Fin n => HopfAlgebra.antipode k (V.c p.1 p.2)) ≤
        ψ.range.comap g.val.ofConv := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact mem_degreeGE_zero_iff.1 (h i j)
    · exact mem_degreeGE_zero_iff.1 (V.mat_inv_apply g i j ▸ h' i j)
  rw [V.adjoin_eq_top] at hle
  exact CellDatum.mem_range_of_forall_degreeGE fun a =>
    mem_degreeGE_zero_iff.2 (hle (Algebra.mem_top (x := a)))

/-- Arcs have no polar part. -/
theorem mat_toLoopGroup_mem (h : ArcGroup k H k) (i j : Fin n) :
    V.mat (ArcGroup.toLoopGroup k H k h) i j ∈ degreeGE 0 :=
  mem_degreeGE_zero_iff.2 ⟨_, rfl⟩

/-- The lattice of a loop: the vectors that its inverse maps to vectors without polar part. -/
def lattice (g : LoopGroup k H k) : Submodule k (Fin n → LaurentSeries k) :=
  (bound 0).comap (mulVecLinear (V.mat g⁻¹))

/-- Membership in a lattice. -/
theorem mem_lattice {g : LoopGroup k H k} {v : Fin n → LaurentSeries k} :
    v ∈ V.lattice g ↔ V.mat g⁻¹ *ᵥ v ∈ bound 0 :=
  Iff.rfl

/-- Left translation pulls lattices back along the inverse matrix. -/
theorem lattice_mul (h g : LoopGroup k H k) :
    V.lattice (h * g) = (V.lattice g).comap (mulVecLinear (V.mat h⁻¹)) := by
  ext v
  rw [Submodule.mem_comap, mulVecLinear_apply, mem_lattice, mem_lattice, mul_inv_rev, mat_mul,
    Matrix.mulVec_mulVec]

/-- Lattices are stable under multiplication by `t`. -/
theorem lattice_le_comap_shift (g : LoopGroup k H k) :
    V.lattice g ≤ (V.lattice g).comap shift := fun v hv => by
  rw [Submodule.mem_comap, lattice, Submodule.mem_comap, mulVecLinear_shift]
  exact bound_anti (by omega) (shift_mem_bound hv)

/-- Two loops have the same lattice exactly when they agree modulo arcs. -/
theorem lattice_eq_iff {g g' : LoopGroup k H k} :
    V.lattice g = V.lattice g' ↔ g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  have key : ∀ {g g' : LoopGroup k H k}, V.lattice g' ≤ V.lattice g →
      ∀ i j, V.mat (g⁻¹ * g') i j ∈ degreeGE 0 := by
    intro g g' h i j
    have hv : V.mat g' *ᵥ Pi.single j 1 ∈ V.lattice g' := by
      rw [mem_lattice, Matrix.mulVec_mulVec, mat_inv_mul, Matrix.one_mulVec]
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using algebraMap_mem_degreeGE (1 : k)
      · simp [hl, zero_mem]
    have h2 := h hv i
    rwa [mulVecLinear_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← mat_mul] at h2
  refine ⟨fun h => V.mem_range_toLoopGroup (key h.ge) ?_, fun h => ?_⟩
  · rw [mul_inv_rev, inv_inv]
    exact key h.le
  · obtain ⟨a, ha⟩ := h
    have hg : g' = g * ArcGroup.toLoopGroup k H k a := by rw [ha, mul_inv_cancel_left]
    have h0 : V.lattice (ArcGroup.toLoopGroup k H k a) = V.lattice 1 := by
      ext v
      simp only [mem_lattice, inv_one, mat_one, Matrix.one_mulVec]
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · have h1 := mulVec_mem_bound (q := 0) (V.mat_toLoopGroup_mem a) (by omega) hv
        rwa [Matrix.mulVec_mulVec, mat_mul_inv, Matrix.one_mulVec] at h1
      · rw [← map_inv]
        exact mulVec_mem_bound (V.mat_toLoopGroup_mem a⁻¹) (by omega) hv
    rw [hg, lattice_mul, h0, ← lattice_mul, mul_one]

/-- The matrices of a loop and of its inverse have bounded poles. -/
theorem exists_poles_le (g : LoopGroup k H k) : ∃ M : ℕ,
    ∀ i j, V.mat g i j ∈ degreeGE (-M : ℤ) ∧ V.mat g⁻¹ i j ∈ degreeGE (-M : ℤ) := by
  have h : ∀ r : LaurentSeries k, ∃ M : ℕ, r ∈ degreeGE (-M : ℤ) := fun r => by
    refine ⟨(-r.order).toNat, fun m hm => ?_⟩
    by_contra hne
    have := HahnSeries.order_le_of_coeff_ne_zero hne
    omega
  choose f hf using h
  refine ⟨Finset.univ.sup fun p : Fin n × Fin n =>
      max (f (V.mat g p.1 p.2)) (f (V.mat g⁻¹ p.1 p.2)),
    fun i j => ?_⟩
  have hle := Finset.le_sup (f := fun p : Fin n × Fin n =>
    max (f (V.mat g p.1 p.2)) (f (V.mat g⁻¹ p.1 p.2))) (Finset.mem_univ (i, j))
  simp only at hle
  exact ⟨degreeGE_anti (by omega) (hf _), degreeGE_anti (by omega) (hf _)⟩

/-- The standard lattice. -/
theorem lattice_one : V.lattice 1 = bound 0 := by
  ext v
  rw [mem_lattice, inv_one, mat_one, Matrix.one_mulVec]

/-- Every lattice lies in a band. -/
theorem exists_inBand (g : LoopGroup k H k) : ∃ N : ℕ, InBand N (V.lattice g) := by
  obtain ⟨M, hM⟩ := V.exists_poles_le g
  have h0 : InBand 0 (bound 0 : Submodule k (Fin n → LaurentSeries k)) :=
    ⟨bound_anti (by simp), bound_anti (by simp)⟩
  exact ⟨0 + M, h0.comap (fun i j => (hM i j).2) (fun i j => (hM i j).1) (V.mat_mul_inv g)⟩

/-- The order of the determinant. -/
def degree (g : LoopGroup k H k) : ℤ := (V.mat g).det.order

/-- The degree is additive. -/
theorem degree_mul (g h : LoopGroup k H k) : V.degree (g * h) = V.degree g + V.degree h := by
  have hne : ∀ g : LoopGroup k H k, (V.mat g).det ≠ 0 := fun g h0 => by
    simpa [h0] using congrArg Matrix.det (V.mat_mul_inv g)
  rw [degree, mat_mul, Matrix.det_mul, HahnSeries.order_mul (hne g) (hne h)]
  rfl

/-- The degree of an arc is zero. -/
theorem degree_toLoopGroup (h : ArcGroup k H k) :
    V.degree (ArcGroup.toLoopGroup k H k h) = 0 := by
  have hnn : ∀ a : ArcGroup k H k, 0 ≤ V.degree (ArcGroup.toLoopGroup k H k a) := fun a => by
    have hne : (V.mat (ArcGroup.toLoopGroup k H k a)).det ≠ 0 := fun h0 => by
      simpa [h0] using congrArg Matrix.det (V.mat_mul_inv (ArcGroup.toLoopGroup k H k a))
    have hmem : (V.mat (ArcGroup.toLoopGroup k H k a)).det ∈ degreeGE 0 := by
      rw [mem_degreeGE_zero_iff, ArcGroup.toLoopGroup, map_mat]
      exact ⟨_, AlgHom.map_det _ _⟩
    by_contra hlt
    exact HahnSeries.coeff_order_eq_zero.not.2 hne (hmem _ (not_le.1 hlt))
  have h1 := V.degree_mul (ArcGroup.toLoopGroup k H k h) (ArcGroup.toLoopGroup k H k h⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, degree, mat_one, Matrix.det_one,
    HahnSeries.order_one] at h1
  have h2 := hnn h
  have h3 := hnn h⁻¹
  omega

end WeightRep

end HopfAlgebra
